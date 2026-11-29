# A contributor can restore an earlier head without creating another check run.
# Only retire ordinary checks for the same PR, full head and conclusion.
load_sorted_merger_queue() {
  local -a ready=()
  : > dupes.txt || return 1
  sort -t$'\t' -k2,2n -k3,3nr next.tsv |
    awk -F'\t' -v D="$ROOT/done" '
      $10 != "" || $9 !~ /^check-proof #[1-9][0-9]*$/ || length($4) != 40 || $4 ~ /[^0-9a-f]/ {print; next}
      !seen[$9, $4, $8]++ {print; next}
      {print D "/" $3 "." $5 > "dupes.txt"}' > next_u.tsv || return 1
  # Bash can buffer mapfile reads from a regular file. A pipe makes this step
  # dominate dispatch time on a large queue and hides failures in the producer.
  sort -t$'\t' -k1,1n -k2,2n -k3,3n next_u.tsv | cut -f3- > ordered.tsv || return 1
  mapfile -t ready < ordered.tsv || return 1
  if [[ -s dupes.txt ]]; then
    xargs -r touch < dupes.txt || return 1
    DROPPED=$((DROPPED + $(wc -l < dupes.txt)))
  fi
  QL=("${ready[@]}"); QI=0
  xargs -r rm -f < spool.list || echo "queue: some incoming files will be retried" >&2
}

# Maintainers may defer a specific, diagnosed batch rejection while an
# independent check reviews the same revision. Keep the entire original row.
declare -A HELD_BATCH_ROWS=()
load_held_batch_rows() {
  local file="$ROOT/base/.github/merger-held-batch.tsv" row id sha attempt url updated conclusion title mode extra pr run
  HELD_BATCH_ROWS=()
  [[ -r $file ]] || return 0
  while IFS= read -r row || [[ -n $row ]]; do
    IFS=$'\t' read -r id sha attempt url updated conclusion title mode extra <<< "$row"
    [[ $attempt == 3 && $mode == batch && $conclusion == failure && -z $extra &&
       $sha =~ ^[0-9a-f]{40}$ && $title =~ ^batch\ #([1-9][0-9]*)$ ]] || continue
    pr=${BASH_REMATCH[1]}
    [[ $id == "b$pr-${sha:0:12}" || $id =~ ^b$pr-${sha:0:12}-r[1-9][0-9]*$ ]] || continue
    run=${url#"https://github.com/$REPO/actions/runs/"}; run=${run%%#*}
    [[ $run =~ ^[1-9][0-9]*$ && $url == "https://github.com/$REPO/actions/runs/$run#pr-$pr-${sha:0:12}" ]] || continue
    HELD_BATCH_ROWS[$id]=$row
  done < "$file"
}

# Select one queue row without dispatching a second green check for a busy PR revision.
# QL[QI:] stays checkpointable. Only the selected row advances past the cursor.
pick_merger_row() {
  local pos index row id sha attempt url updated conclusion title mode number active
  local limit=$(( QI + 2 * SLOTS + 1 + ${#HELD_BATCH_ROWS[@]} ))
  for ((pos=QI; pos<${#QL[@]} && pos<limit; pos++)); do
    IFS=$'\t' read -r id sha attempt url updated conclusion title mode <<< "${QL[pos]}"
    PICKED_HEAD=""; PICKED_SETTLED=0
    if [[ $mode == batch && $conclusion == failure && -n $id && ${HELD_BATCH_ROWS[$id]:-} == "${QL[pos]}" ]]; then
      number=${title#batch #}
      [[ -f "$ROOT/done/pr.$number.$sha" ]] || continue
      PICKED_SETTLED=1
    fi
    if [[ ${OMA_ORDER_MODE:-use} == use && $conclusion == success && $sha =~ ^[a-f0-9]{40}$ ]]; then
      if [[ -z $mode && $id =~ ^[0-9]+$ && $title =~ ^check-proof\ \#([0-9]+)$ ]]; then
        PICKED_HEAD="${BASH_REMATCH[1]}.$sha"
      elif [[ $mode == batch && $title =~ ^batch\ \#([0-9]+)$ ]]; then
        number=${BASH_REMATCH[1]}
        if [[ $id == "b$number-${sha:0:12}" || $id =~ ^b$number-${sha:0:12}-r[0-9]+$ ]]; then
          PICKED_HEAD="$number.$sha"
        fi
      fi
    fi
    if [[ -n $PICKED_HEAD ]]; then
      for active in "${SLOT_HEADS[@]}"; do
        [[ $active == "$PICKED_HEAD" ]] && continue 2
      done
    fi
    # Move the selected item to the cursor. Deferred items retain their order,
    # their run IDs and their original completion markers (if any).
    row=${QL[pos]}
    for ((index=pos; index>QI; index--)); do QL[index]=${QL[index-1]}; done
    QL[QI]=$row
    return 0
  done
  return 1
}

# A partial result is discarded by the caller. The usual sort, deduplication
# and completion markers stay with the dispatcher on both paths.
rank_ordinary_review_rows() {
  local control="$ROOT/base/.github/merger-queue-rank" mode expiry extra
  [[ -r $control && ! -s pending.txt ]] || return 1
  read -r mode expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( NOW < expiry )) || return 1
  python3 -I "$ROOT/base/tools/merger_rank.py" > next.tsv && [[ ! -s pending.txt ]]
}

rank_merger_queue() {
  rank_ordinary_review_rows && return 0
  local ID SHA ATT URL UPD CONC TITLE MODE N P
  : > next.tsv || return 1
  while IFS=$'\t' read -r ID SHA ATT URL UPD CONC TITLE MODE; do
    [ -n "$ID" ] || continue
    [ -n "$CONC" ] || { echo "$ID" >> watch.txt; continue; }   # not finished yet
    [ "$CONC" = skipped ] && continue   # check-proof switched off (vars.OMA_CHECK_PROOF): the batch checker answers
    # a fork's first run waiting for approval never runs (no artifact, no verdict): the batch checker answers it
    [ "$CONC" = action_required ] && { touch "done/$ID.$ATT"; continue; }
    [ -e "done/$ID.$ATT" ] && continue
    [ -s pending.txt ] && grep -qx "$SHA" pending.txt 2>/dev/null && { touch "done/$ID.$ATT"; continue; }   # an old verdict job reports it
    N=999999; [[ "$TITLE" =~ ([0-9]+)$ ]] && N=${BASH_REMATCH[1]}
    # rejections and faults first: they merge nothing, so the filing order does not apply to them, and their authors
    # should hear at once; accepted runs stay oldest pull request first
    P=1; [ "$CONC" = success ] || [ -n "${MODE:-}" ] || P=0
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$P" "$N" "$ID" "$SHA" "$ATT" "$URL" "$UPD" "$CONC" "$TITLE" "${MODE:-}" >> next.tsv || return 1
  done < all.tsv
}
