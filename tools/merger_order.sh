# The dispatcher creates the lease before launching its worker. The open file
# descriptor keeps it live until the worker exits, including on a forced exit.
reserve_merger_turn() {
  ORDER_SEQ=$((ORDER_SEQ + 1))
  printf -v OMA_ORDER_TICKET '%s/%012d.lock' "$ORDER_DIR" "$ORDER_SEQ"
  exec {ORDER_FD}>"$OMA_ORDER_TICKET" || return 1
  local key=$2 row=$1
  if [[ "$key" =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]] && flock -x "$ORDER_FD" &&
      printf '%s\n' "$row" > "$ORDER_ROWS/.$key.tmp" && mv "$ORDER_ROWS/.$key.tmp" "$ORDER_ROWS/$key"; then
    return 0
  fi
  exec {ORDER_FD}>&-
  rm -f -- "$OMA_ORDER_TICKET"
  return 1
}
finish_ordered_review() {
  local status=$?
  rm -f -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path" "$OMA_ORDER_TICKET"
  if [[ $status == 0 && $ORDER_RETRY == 0 ]]; then
    # Workers finish independently. Only the local receipt snapshot takes an
    # exclusive lock. A failed lock leaves the original row available to retry.
    ( flock -s -w 30 9 && rm -f -- "$ORDER_ROW" ) 9>> "$ROOT/review-checkpoint.lock"
  fi
}
ordered_verdict() {
  export OMA_ORDER_TICKET OMA_ORDER_MODE
  ORDER_ROW="$ORDER_ROWS/$1.$3"; ORDER_RETRY=0
  trap finish_ordered_review EXIT
  verdict "$@"
}
review_order_mode() {
  # A timed trial stops admitting accelerated work on expiry. Older workers keep
  # their settings through completion. Missing or malformed instructions turn it off.
  local mode="" expiry="" rest=""
  OMA_ORDER_MODE=off; ORDER_END=0
  [ -n "$ORDER_DIR" ] && [[ ${ORDER_BROKEN:-0} != 1 ]] && [ -r "$ROOT/base/.github/merger-review-order" ] || return 0
  read -r mode expiry rest < "$ROOT/base/.github/merger-review-order" || return 0
  [[ -z "$rest" ]] || return 0
  if [[ "$mode" = observe && -z "$expiry" ]]; then OMA_ORDER_MODE=observe; fi
  if [[ "$mode" = use && "$expiry" =~ ^[1-9][0-9]{9}$ ]] && (( NOW < expiry )); then
    OMA_ORDER_MODE=use; ORDER_END=$expiry
    # An already running classic worker has no lease. Admit new work in
    # observation mode until every such worker finishes, without draining the queue.
    local slot
    for slot in "${!SPID[@]}"; do
      if [[ -n "${SPID[$slot]:-}" && -z "${SLOT_TICKET[$slot]:-}" ]] && kill -0 "${SPID[$slot]}" 2>/dev/null; then
        OMA_ORDER_MODE=observe; break
      fi
    done
  fi
}

# New reviews stop coalescing on expiry. While a trial worker is still running,
# continue to respect its turn on the same path without stopping other files.
finish_trial_mode() {
  if [[ "$OMA_ORDER_MODE" = off || "$OMA_ORDER_MODE" = observe ]]; then
    local slot
    for slot in "${!SLOT_FAST[@]}"; do
      if [[ -n "${SPID[$slot]:-}" ]] && kill -0 "${SPID[$slot]}" 2>/dev/null; then
        OMA_ORDER_MODE=settle; break
      fi
    done
  fi
}
