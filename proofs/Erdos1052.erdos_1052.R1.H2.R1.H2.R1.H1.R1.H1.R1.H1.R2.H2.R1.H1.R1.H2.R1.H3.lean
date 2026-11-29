import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Sources of 31, 223 and 607. If s is one of these primes and s divides the unitary perfect
number n, then s divides 2n, the product of the factors 1 + b^(e_b) over the primes b of n
(engine `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` on the import chain), so s divides
one factor. That factor does not come from b = 2: s is 7 modulo 8, so 2 is a square modulo s,
and 1 + 2^e = 0 would make -1 a square, which fails because s is 3 modulo 4. It does not come
from a small odd prime b of n: such b is not in S, so e_b = 1, and none of 4, 6, 8, 20, 32,
224, 608 is divisible by 31, 223 or 607. Every other prime of n is at least 2100.
-/

namespace Erdos1052SourcesOf31

/-- A prime s that is 7 modulo 8 never divides 1 + 2^e: 2 is a square modulo s, so
1 + 2^e = 0 would make -1 a square, and s is 3 modulo 4. -/
theorem not_dvd_one_add_two_pow {s : ℕ} (hs : s.Prime) (h8 : s % 8 = 7) (e : ℕ) :
    ¬ s ∣ 1 + 2 ^ e := by
  intro hd
  have : Fact s.Prime := ⟨hs⟩
  have s2 : s ≠ 2 := by omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff s2).mpr (Or.inr h8)
  have h0 : ((1 + 2 ^ e : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ s).mpr hd
  push_cast at h0
  rw [hy] at h0
  have neg : (y ^ e) ^ 2 = -1 := by linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one neg (by omega)

end Erdos1052SourcesOf31

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro n hn S hS big excl s hs sn
  have n0 : n ≠ 0 := hn.2.ne'
  have hs' : s = 31 ∨ s = 223 ∨ s = 607 := by simpa using hs
  have sp : s.Prime := by rcases hs' with rfl | rfl | rfl <;> norm_num
  have s8 : s % 8 = 7 := by rcases hs' with rfl | rfl | rfl <;> rfl
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have sd : s ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    prod ▸ dvd_mul_of_dvd_right sn 2
  obtain ⟨b, bm, hb⟩ := (Prime.dvd_finsetProd_iff sp.prime _).mp sd
  refine ⟨b, bm, ?_, hb⟩
  by_contra hlt
  push Not at hlt
  have bp := Nat.prime_of_mem_primeFactors bm
  have bn := Nat.dvd_of_mem_primeFactors bm
  have bset := excl b bp bn hlt
  by_cases b2 : b = 2
  · subst b2
    exact Erdos1052SourcesOf31.not_dvd_one_add_two_pow sp s8 _ hb
  · have nS : b ∉ S := fun h => absurd (big b h) (by omega)
    have nsq : ¬ b ^ 2 ∣ n := fun h => nS ((hS b).mpr ⟨bp, b2, h⟩)
    have e1 : n.factorization b = 1 := by
      have pos := bp.factorization_pos_of_dvd n0 bn
      have hi : ¬ 2 ≤ n.factorization b := fun e => nsq ((bp.pow_dvd_iff_le_factorization n0).mpr e)
      omega
    rw [e1, pow_one] at hb
    have hb' : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 19 ∨ b = 31 ∨ b = 223 ∨ b = 607 := by
      simp at bset; omega
    rcases hs' with rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hb
