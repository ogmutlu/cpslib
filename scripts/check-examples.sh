#!/usr/bin/env bash
# Judge the example proofs with Lean Comparator.
#
#   scripts/check-examples.sh                         every config.json under CPSLib/Examples
#   scripts/check-examples.sh CPSLib/Examples/FM11    every config.json under that directory
#   scripts/check-examples.sh PATH/config.json ...    those configs
#
# Each config names a Challenge module, a Proof module and the theorems to compare.
# Comparator accepts a config when every named theorem of the proof states what the
# challenge states, uses only the permitted axioms, and passes the kernel.
#
# Options:
#   -v    print Comparator's whole output, also for accepted configs
#
# Exit code: 0 if every config is accepted, 1 if one is rejected, 2 if Comparator
# could not start (no bwrap, no manifest, unreadable config) or nothing was found.

set -uo pipefail

verbose=false
while getopts "vh" option; do
  case "$option" in
    v) verbose=true ;;
    h) sed -n '2,16p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) exit 2 ;;
  esac
done
shift $((OPTIND - 1))

caller_dir="$PWD"
repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root" || exit 2

# Resolve an argument given relative to the caller's directory or to the repository root.
resolve() {
  local path="$1"
  if [[ "$path" != /* && -e "$caller_dir/$path" ]]; then
    path="$caller_dir/$path"
  fi
  realpath --relative-to="$repo_root" -- "$path" 2>/dev/null || printf '%s\n' "$1"
}

configs=()
if [[ $# -eq 0 ]]; then
  set -- CPSLib/Examples
fi
for argument in "$@"; do
  target="$(resolve "$argument")"
  if [[ -d "$target" ]]; then
    found=()
    mapfile -t found < <(find "$target" -name config.json | sort)
    if [[ ${#found[@]} -eq 0 ]]; then
      echo "no config.json under $argument" >&2
      exit 2
    fi
    configs+=("${found[@]}")
  elif [[ -f "$target" ]]; then
    configs+=("$target")
  else
    echo "not a directory or config file: $argument" >&2
    exit 2
  fi
done

log="$(mktemp)"
trap 'rm -f "$log"' EXIT

accepted=0
rejected=()
unstarted=()
for config in "${configs[@]}"; do
  printf '%-62s ' "$config"
  start=$SECONDS
  lake comparator --config="$config" >"$log" 2>&1
  status=$?
  elapsed=$((SECONDS - start))
  case $status in
    0) echo "accepted (${elapsed}s)"; accepted=$((accepted + 1)) ;;
    1) echo "REJECTED (${elapsed}s)"; rejected+=("$config") ;;
    *) echo "DID NOT START (exit $status)"; unstarted+=("$config") ;;
  esac
  if $verbose; then
    sed 's/^/    /' "$log"
  elif [[ $status -ne 0 ]]; then
    # Leave out Lake's replayed build steps and their warnings; -v prints everything.
    grep -Ev '^(⚠|✔|ℹ) \[[0-9]+/[0-9]+\]|^warning: ' "$log" | sed 's/^/    /'
  fi
done

echo
echo "$accepted of ${#configs[@]} accepted"
if [[ ${#unstarted[@]} -gt 0 ]]; then
  printf 'did not start: %s\n' "${unstarted[@]}"
fi
if [[ ${#rejected[@]} -gt 0 ]]; then
  printf 'rejected: %s\n' "${rejected[@]}"
fi

if [[ ${#unstarted[@]} -gt 0 ]]; then
  exit 2
elif [[ ${#rejected[@]} -gt 0 ]]; then
  exit 1
fi
