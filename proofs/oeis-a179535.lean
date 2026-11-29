import OMAStatements.S_oeis_a179535

-- Problem: A179535: Sun's congruences
-- Upstream: formal-conjectures statements/oeis-a179535.lean:0 (declaration OMA.S_oeis_a179535.main)

open OMA.S_oeis_a179535 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179535.main) := by
  intro h
  have h3 := h.2.2.1 3 Nat.prime_three (by norm_num) (by rw [jacobiSym.mod_left]; norm_num [jacobiSym.at_two])
  revert h3
  decide +kernel
