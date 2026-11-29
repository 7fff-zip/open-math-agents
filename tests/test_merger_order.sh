#!/usr/bin/env bash
# An unknown predecessor holds both candidates. Once it publishes its path, an
# unrelated writer can proceed. If it dies the kernel releases the lease.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/tools/merger_order.sh"
ORDER_DIR=$(mktemp -d); ORDER_SEQ=0
trap 'rm -rf "$ORDER_DIR"' EXIT
ORDER_ROWS="$ORDER_DIR/rows"; mkdir "$ORDER_ROWS"
reserve_merger_turn "fixture" 1.1
first=$OMA_ORDER_TICKET
verdict() { read -r _ < "$ORDER_DIR/release"; }
mkfifo "$ORDER_DIR/release"
OMA_ORDER_MODE=use; ordered_verdict 1 fake 1 & owner=$!
exec {ORDER_FD}>&-
reserve_merger_turn "fixture" 2.1
second=$OMA_ORDER_TICKET
wait_for_turn() { python3 -I "$root/tools/merger_turn.py" use "$second" "$1"; }
wait_for_turn proofs/other.lean & independent=$!
wait_for_turn proofs/one.lean & competing=$!
sleep 0.3
kill -0 "$independent"; kill -0 "$competing"
printf 'proofs/one.lean\n' > "$first.path.tmp"; mv "$first.path.tmp" "$first.path"
await_exit() {
  for _ in {1..60}; do if ! kill -0 "$1" 2>/dev/null; then wait "$1"; return; fi; sleep 0.1; done
  return 1
}
await_exit "$independent"
kill -0 "$competing"
kill -KILL "$owner"; wait "$owner" 2>/dev/null || true
await_exit "$competing"
exec {ORDER_FD}>&-
# Check the actual control reader through a warm transition and expiry.
ROOT=$ORDER_DIR; mkdir -p "$ROOT/base/.github" "$ROOT/done" "$ROOT/spool"
NOW=1900000000; declare -A SPID=() SLOT_TICKET=()
control="$ROOT/base/.github/merger-review-order"
review_order_mode; [[ $OMA_ORDER_MODE = off ]]
echo 'use nonsense' > "$control"; review_order_mode; [[ $OMA_ORDER_MODE = off ]]
echo observe > "$control"; review_order_mode; [[ $OMA_ORDER_MODE = observe ]]
echo 'use 1900000030' > "$control"; SPID[1]=$$
review_order_mode; [[ $OMA_ORDER_MODE = observe ]]
SLOT_TICKET[1]=$first; review_order_mode; [[ $OMA_ORDER_MODE = use ]]
NOW=1900000030; review_order_mode; [[ $OMA_ORDER_MODE = off ]]
declare -A SLOT_FAST=([1]=1)
finish_trial_mode; [[ $OMA_ORDER_MODE = settle ]]
unset 'SLOT_FAST[1]'; review_order_mode; finish_trial_mode; [[ $OMA_ORDER_MODE = off ]]

# Recover the confirmed and provisional markers from an interrupted snapshot.
ORDER_ROWS="$ROOT/review-rows"; mkdir "$ORDER_ROWS" "$ROOT/snapshot"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
row=$(printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #12' 123 "$head")
echo "$row" > "$ORDER_ROWS/123.1"; printf '123.1\nother.1\n' > "$ROOT/snapshot/done.list"
echo another > "$ROOT/snapshot/queue.tsv"
python3 -I "$root/tools/merger_turn.py" checkpoint "$ORDER_ROWS" "$ROOT/snapshot"
[[ $(head -1 "$ROOT/snapshot/queue.tsv") = "$row" && $(cat "$ROOT/snapshot/done.list") = other.1 ]]
python3 -I "$root/tools/merger_turn.py" checkpoint "$ORDER_ROWS" "$ROOT/snapshot"
[[ $(wc -l < "$ROOT/snapshot/queue.tsv") -eq 2 ]]
touch "$ROOT/done/123.1"; touch -t 202001010000 "$ORDER_ROWS/123.1"
now=$(date +%s)
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now" 123.1
[[ -f "$ROOT/done/123.1" ]]
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ ! -e "$ROOT/done/123.1" && $(cat "$ROOT"/spool/c.*) = "$row" && -s "$ORDER_ROWS/123.1" ]]
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ $(ls "$ROOT"/spool/c.* | wc -l) -eq 1 ]]
touch "$ROOT/done/pr.12.$head"
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ -s "$ORDER_ROWS/123.1" ]]
# Only the trusted worker can acknowledge this row, including an already-done head.
verdict() { return 0; }
reserve_merger_turn "$row" 123.1
ordered_verdict 123 fake 1 & ack=$!
exec {ORDER_FD}>&-
wait "$ack"; [[ ! -e "$ORDER_ROWS/123.1" ]]
# Keep all failed attempts eligible. Each must get a retry even when the
# earliest run IDs have already failed again by the next sweep.
rm -f "$ROOT"/spool/c.*
for n in {101..124}; do
  printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #%s\n' "$n" "$head" "$n" > "$ORDER_ROWS/$n.1"
  touch -t 202001010000 "$ORDER_ROWS/$n.1"
done
for pass in 1 2 3; do
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
  retries=("$ROOT"/spool/c.*)
  [[ ${#retries[@]} -eq 8 ]]
  for retry in "${retries[@]}"; do
    n=$(cut -f1 "$retry")
    echo "$n" >> "$ROOT/rotation"
    touch -t 202001020000 "$ORDER_ROWS/$n.1"
    rm "$retry"
  done
done
[[ $(sort -u "$ROOT/rotation" | wc -l) -eq 24 ]]

# Observe the lease at the first PR read in the real worker. A closed PR
# lets the worker finish through its normal path without touching GitHub.
(
  cd "$ROOT"
  mkdir -p work_2/artifact
  cd work_2
  echo 12 > artifact/pr.txt
  export OMA_ORDER_TICKET="$first" OMA_ORDER_MODE=use GITHUB_WORKSPACE="$ROOT" REPO=owner/repo
  gh() {
    [[ $# == 2 && $1 == api && $2 == repos/owner/repo/pulls/12 ]] || return 1
    if [[ -f $OMA_ORDER_TICKET.path ]]; then cat "$OMA_ORDER_TICKET.path"; else echo waiting; fi > observed
    echo '{"state":"closed"}'
  }
  export -f gh
  policy="$ROOT/base/.github/merger-early-rejections"
  check_early() {
    rm -f "$OMA_ORDER_TICKET.path" observed
    printf '%s\n' "$1" > artifact/verdict.json
    bash "$root/tools/verdict_one.sh" >/dev/null
    [[ $(cat observed) == "$2" ]]
  }
  rejection='{"verdict":"rejected"}'
  check_early "$rejection" waiting
  echo 'use 2 4102444800' > "$policy"
  check_early "$rejection" none
  for artifact in '{"verdict":"accepted"}' '{"verdict":"fault"}' '{}' 'broken' $'{}\n{"verdict":"rejected"}'; do
    check_early "$artifact" waiting
  done
  OMA_ORDER_MODE=observe check_early "$rejection" waiting
  for setting in 'use 1 4102444800' 'use 2 1000000000' 'use 2 4102444800 extra'; do
    echo "$setting" > "$policy"
    check_early "$rejection" waiting
  done
)
echo 'Verified ordering, observation, trial expiry, and recovery of an interrupted review.'
