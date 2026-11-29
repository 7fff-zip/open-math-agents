import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1 (seed purity).
-- Same proof as the accepted PR 68846 for the byte-identical H1 of the sibling reduction
-- ...R2.H2.R1.H2.R1.H2.R1, with the import, namespace and target renamed.
-- Let a = v2(n) and let p be an odd prime with n.factorization p = 1 and p | 2^a + 1.
-- If p | a, write a = p * m. Fermat gives p | 2^m + 1, and lifting the exponent
-- (padicValNat.pow_add_pow) gives v_p(2^a + 1) = v_p(2^m + 1) + 1 >= 2.
-- The seed 2^a + 1 divides n (a > 0 since p does not divide 2), so p^2 | n, a contradiction.

namespace Desk5SeedPurityH1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

-- The seed lemma below is copied from the reduction file of this step
-- (reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.lean, by sarrazola).
theorem seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pos : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have prod := prod_eq_two_mul h
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat pos, h.2.ne'⟩
  have d : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    prod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at d
  have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
  have cop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right even).mp h2
      omega)).symm
  exact cop.dvd_of_dvd_mul_left d

/-- Lifting the exponent: an odd prime dividing `2^(p*m)+1` has its square dividing it. -/
theorem sq_dvd_seed {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ (p * m) + 1) :
    p ^ 2 ∣ 2 ^ (p * m) + 1 := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have not2 : ¬ p ∣ 2 ^ m := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  -- Fermat: p divides 2^m + 1.
  have base : p ∣ 2 ^ m + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    rw [mul_comm, pow_mul, ZMod.pow_card] at hd
    exact hd
  have lte := padicValNat.pow_add_pow (x := 2 ^ m) (y := 1) hodd (by simpa using base) not2 hodd
  rw [one_pow, ← pow_mul, mul_comm m p] at lte
  have v1 : 1 ≤ padicValNat p (2 ^ m + 1) := one_le_padicValNat_of_dvd (by positivity) base
  have vp : padicValNat p p = 1 := padicValNat_self
  have two : 2 ≤ padicValNat p (2 ^ (p * m) + 1) := by omega
  exact (pow_dvd_pow p two).trans pow_padicValNat_dvd

theorem seed_purity :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n p hn hp hp2 h1 hd ha
  have n0 : n ≠ 0 := hn.2.ne'
  have pos : 0 < padicValNat 2 n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨m, hm⟩ := ha
  have sq : p ^ 2 ∣ n := by
    have := sq_dvd_seed hp hp2 (hm ▸ hd)
    rw [← hm] at this
    exact this.trans (seed_dvd hn pos)
  have := (hp.pow_dvd_iff_le_factorization n0).mp sq
  omega

end Desk5SeedPurityH1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 :=
  Desk5SeedPurityH1.seed_purity
