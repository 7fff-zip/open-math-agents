import OMAStatements.S_oeis_a252283

/-!
# Disproof of OEIS A252283 (the intersection is not `{2, 5}`)

The claim says `good p ↔ p = 2 ∨ p = 5` for every prime `p`; in particular `good 5` would hold.
It fails at `q = 43`: the odd part `s 5 j` of the digit sum of `5^j` is not divisible by `43` for
`1 ≤ j < 57`, while `s 5 57 = 215 = 5 * 43`. So the first `k` with `43 ∣ s 5 k` is `k = 57`, and
`s 5 57 = 215 ≠ 43`. All values are checked by kernel evaluation (`5^57 < 10^40`).
-/

open OMA.S_oeis_a252283 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252283.main) := by
  intro h
  have hg : good 5 := (h 5 Nat.prime_five).mpr (Or.inr rfl)
  obtain ⟨k, hk1, hdvd, hmin, heq⟩ := hg 43 (by norm_num) (by norm_num)
  have h57 : s 5 57 = 215 := by decide +kernel
  have hsmall : ∀ j < 57, 1 ≤ j → ¬ 43 ∣ s 5 j := by decide +kernel
  rcases lt_trichotomy k 57 with hlt | rfl | hgt
  · exact hsmall k hlt hk1 hdvd
  · rw [h57] at heq
    norm_num at heq
  · exact hmin 57 (by norm_num) hgt (by rw [h57]; norm_num)
