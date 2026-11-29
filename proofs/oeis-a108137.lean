import OMAStatements.S_oeis_a108137
import Mathlib

/-!
Every prime `p ≡ 4 (mod 5)` is defiant: `6^k ≡ 1 (mod 5)`, so `5 ∣ p + 6^k > 5`. The prime `3` is
defiant: `3 + 6^0 = 4`, and `3 ∣ 3 + 6^k > 3` for `k ≥ 1`. These are exactly the listed terms. Every
other prime `p ≤ 929` has an explicit `k ≤ 10` with `p + 6^k` prime (the largest needed is
`547 + 6^10 = 60466723`), checked by `norm_num`.
-/

namespace OMA.A108137Proof

open OMA.S_oeis_a108137

theorem mod5 (p : ℕ) (h5 : p % 5 = 4) (h19 : 19 ≤ p) (k : ℕ) : ¬ (p + 6 ^ k).Prime := by
  intro hq
  have h6 : 6 ^ k % 5 = 1 := by
    rw [Nat.pow_mod]; norm_num
  generalize 6 ^ k = t at hq h6
  have hd : 5 ∣ p + t := by omega
  rcases hq.eq_one_or_self_of_dvd 5 hd with h | h <;> omega

theorem three (k : ℕ) : ¬ (3 + 6 ^ k).Prime := by
  intro hq
  rcases k with _ | k
  · norm_num at hq
  · have hs : 6 ^ (k + 1) = 6 ^ k * 6 := pow_succ 6 k
    have h6 : 1 ≤ 6 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hd : 3 ∣ 3 + 6 ^ (k + 1) := by
      rw [hs]; omega
    rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

theorem data_prime : ∀ q ∈ data, q.Prime := by
  simp only [data, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

theorem data_form : ∀ q ∈ data, q = 3 ∨ (q % 5 = 4 ∧ 19 ≤ q) := by
  intro q hq
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hq
  omega

end OMA.A108137Proof

open OMA.S_oeis_a108137 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108137.main := by
  intro p hp
  constructor
  · rintro ⟨hpr, hk⟩
    interval_cases p
    all_goals first
      | decide
      | (exfalso; norm_num at hpr; done)
      | (refine ((hk 0) ?_).elim; norm_num; done)
      | (refine ((hk 1) ?_).elim; norm_num; done)
      | (refine ((hk 2) ?_).elim; norm_num; done)
      | (refine ((hk 3) ?_).elim; norm_num; done)
      | (refine ((hk 4) ?_).elim; norm_num; done)
      | (refine ((hk 5) ?_).elim; norm_num; done)
      | (refine ((hk 6) ?_).elim; norm_num; done)
      | (refine ((hk 7) ?_).elim; norm_num; done)
      | (refine ((hk 8) ?_).elim; norm_num; done)
      | (refine ((hk 9) ?_).elim; norm_num; done)
      | (refine ((hk 10) ?_).elim; norm_num; done)
  · intro h
    refine ⟨OMA.A108137Proof.data_prime p h, ?_⟩
    rcases OMA.A108137Proof.data_form p h with h3 | ⟨h5, h19⟩
    · subst h3; exact OMA.A108137Proof.three
    · exact OMA.A108137Proof.mod5 p h5 h19
