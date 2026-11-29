import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H2
-- Credit: @proxical

/-!
A seed prime with odd valuation needs a second odd valuation to make its
exponent in the number even. The cases distinguish the source component.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem not_dvd_own_successor {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    ¬ p ∣ 1 + p ^ e := fun hd =>
  hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow_self p he)).mp hd))

/-- The odd part of a unitary factorization accounts for the seed valuation
whenever the valuation in the whole number is even. -/
private theorem odd_source {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2n : 2 ∣ n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hev : Even (n.factorization z))
    (hseed : Odd ((2 ^ padicValNat 2 n + 1).factorization z)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
      Odd ((1 + p ^ n.factorization p).factorization z) := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have balance := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two, add_comm 1 (2 ^ padicValNat 2 n)] at balance
  have hval := congrArg (fun x : ℕ => x.factorization z) balance
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply] at hval
  have hzero : (2 : ℕ).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd))
  rw [hzero, zero_add] at hval
  have hodd : Odd (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization z) := by
    rw [Nat.odd_iff] at hseed ⊢
    rw [Nat.even_iff] at hev
    omega
  obtain ⟨p, hp, hpodd⟩ :
      ∃ p ∈ n.primeFactors.erase 2, Odd ((1 + p ^ n.factorization p).factorization z) := by
    by_contra! hall
    exact (Nat.not_even_iff_odd.mpr hodd) <| Finset.even_sum _
      fun p hp => Nat.not_odd_iff_even.mp (hall p hp)
  have hpF := Finset.mem_of_mem_erase hp
  refine ⟨p, hpF, Finset.ne_of_mem_erase hp, ?_, hpodd⟩
  rintro rfl
  have hdiv : p ∣ 1 + p ^ n.factorization p :=
    Nat.dvd_of_factorization_pos (fun h => by simp [h] at hpodd)
  have hle := (hz.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hpF)
  exact not_dvd_own_successor hz (by omega) hdiv

-- Adapted from the parity argument in the merged Erdős 1052 reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.
private theorem odd_factor_two_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ z ∈ m.primeFactors, z % 3 = 2 ∧ Odd (m.factorization z) := by
  by_contra! hnone
  have hm0 : m ≠ 0 := by omega
  have hunit (p : ℕ) (hp : p ∈ m.primeFactors) :
      p ^ m.factorization p % 3 = 1 := by
    have hn3 : p % 3 ≠ 0 := by
      intro hp3
      have hd := (Nat.dvd_of_mod_eq_zero hp3).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3
    · rw [Nat.pow_mod, hp3, one_pow]; rfl
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (hnone p hp hp3)
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 3, hp3]
      norm_num
  have hprod (T : Finset ℕ) (hT : T ⊆ m.primeFactors) :
      (∏ p ∈ T, p ^ m.factorization p) % 3 = 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp, Nat.mul_mod, hunit p (hT (Finset.mem_insert_self p T)),
        ih (fun q hq => hT (Finset.mem_insert_of_mem hq))]
  have h := hprod m.primeFactors Finset.Subset.rfl
  rw [prod_primeFactors_pow_self hm0] at h
  omega

/-- A residue-two seed has an odd valuation at some residue-two prime.
The single factor of three in n rules out that seed prime occurring simply. -/
private theorem seed_with_source {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ p ∈ S, 128 ≤ p)
    (hparity : ∀ p ∈ S, p % 3 = 2 → Even (n.factorization p))
    (h2n : 2 ∣ n) (h5 : 5 ∣ n) (ha : 16384 ∣ padicValNat 2 n) (ha48 : 48 ≤ padicValNat 2 n) :
    ∃ z ∈ S, 3604481 ≤ z ∧ z % 3 = 2 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
        Odd ((1 + p ^ n.factorization p).factorization z) := by
  let a := padicValNat 2 n
  have hmod : (2 ^ a + 1) % 3 = 2 := by
    have ha2 : a % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 16384).trans ha)
    have hae : a = 2 * (a / 2) := by omega
    rw [hae, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨z, hzF, hz3, hzodd⟩ := odd_factor_two_mod_three hmod
  have hz := Nat.prime_of_mem_primeFactors hzF
  have hzd := Nat.dvd_of_mem_primeFactors hzF
  have hz2 : z ≠ 2 := by
    rintro rfl
    have hapos : a ≠ 0 := by change 48 ≤ a at ha48; omega
    have h2d := dvd_pow_self (2 : ℕ) hapos
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_right h2d).mp hzd)
  have hzbig := Thick1052Seed.residueTwoSeedLowerBound hz hz2 hz3 ha hzd
  have hzS : z ∈ S := by
    obtain ⟨K, K', P, hP, hK, _, _, balance, hmem⟩ :=
      setup7 hn hS h2n
    obtain ⟨_, seed, uniqueParent, _⟩ := facts hP hK balance
    have h3S : 3 ∉ S := fun h => by have := hsize 3 h; omega
    have h5S : 5 ∉ S := fun h => by have := hsize 5 h; omega
    have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, h5S⟩
    by_contra hzS
    have heq := uniqueParent 3 Nat.prime_three (by decide) h3S
      z (seed z hz hz2 hzS hzd) 5 h5P (by omega) (by decide)
    omega
  exact ⟨z, hzS, hzbig, hz3, hzodd, odd_source hn h2n hz hz2 (hparity z hzS hz3) hzodd⟩

/-- A simple source of the odd valuation has successor twice the seed prime
times an integer congruent to two modulo three. -/
private theorem simple_source {n p z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ p ∈ S, 128 ≤ p) (h2n : 2 ∣ n) (h5 : 5 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S)
    (hz : z.Prime) (hzbig : 3604481 ≤ z) (hz3 : z % 3 = 2)
    (hodd : Odd ((1 + p ^ n.factorization p).factorization z)) :
    Odd ((p + 1).factorization z) ∧ ∃ k : ℕ, p + 1 = 2 * z * (3 * k + 2) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hle := (hpp.dvd_iff_one_le_factorization hn.2.ne').mp hpd
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have hexp : n.factorization p = 1 := by omega
  rw [hexp, pow_one, add_comm] at hodd
  have hzd : z ∣ p + 1 := Nat.dvd_of_factorization_pos (by have := Nat.odd_iff.mp hodd; omega)
  have hmin := Nat.le_of_dvd (Nat.succ_pos p) hzd
  have hp3 : p % 3 = 1 := by
    obtain ⟨K, K', P, hP, hK, _, _, balance, hmem⟩ :=
      setup7 hn hS h2n
    obtain ⟨_, _, uniqueParent, _⟩ := facts hP hK balance
    have h3S : 3 ∉ S := fun h => by have := hsize 3 h; omega
    have h5S : 5 ∉ S := fun h => by have := hsize 5 h; omega
    have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, h5S⟩
    have hpP := (hmem p).mpr ⟨hpp, hp2, hpd, hpS⟩
    have hp3a : p % 3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp3b : p % 3 ≠ 2 := by
      intro h
      have he := uniqueParent 3 Nat.prime_three (by decide) h3S
        p hpP 5 h5P (by omega) (by decide)
      omega
    omega
  have hz2 : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h | h
    · omega
    · exact h
  have h2d : 2 ∣ p + 1 := by
    have h := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    omega
  obtain ⟨m, hm⟩ := hzd
  have hm2 : m % 2 = 0 := by
    have h := Nat.mod_eq_zero_of_dvd h2d
    rw [hm, Nat.mul_mod, hz2] at h
    simpa using h
  have hm3 : m % 3 = 1 := by
    have h : (p + 1) % 3 = 2 := by omega
    rw [hm, Nat.mul_mod, hz3] at h
    omega
  refine ⟨hodd, m / 6, ?_⟩
  have hform : m = 2 * (3 * (m / 6) + 2) := by omega
  calc
    p + 1 = z * m := hm
    _ = z * (2 * (3 * (m / 6) + 2)) := congrArg (z * ·) hform
    _ = _ := by ring

/-- A repeated odd prime power supplies the second odd valuation. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
    (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    (∃ z ∈ S, 3604481 ≤ z ∧ z % 3 = 2 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ p ∈ S, p ≠ z ∧ Odd ((1 + p ^ n.factorization p).factorization z)) →
    padicValNat 2 n ≤ A

/-- All second sources are simple, and at least one has a restricted successor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
    (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ z ∈ S, z % 3 = 2 → Odd ((2 ^ padicValNat 2 n + 1).factorization z) →
      ∀ p ∈ S, Even ((1 + p ^ n.factorization p).factorization z)) →
    (∃ z ∈ S, 3604481 ≤ z ∧ z % 3 = 2 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ∉ S ∧ Odd ((p + 1).factorization z) ∧
        ∃ k : ℕ, p + 1 = 2 * z * (3 * k + 2)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
    hlow h223 h991 h1783 h48 hthick htwo high hc hkernel
  have hsmall : ∀ p ∈ S, 128 ≤ p := fun p hp => (hsize p hp).1
  have hparity := (hres S Finset.Subset.rfl
    (fun p hp => ⟨((hS p).mp hp).1, hsize p hp⟩) hupper).2
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have hsources := seed_with_source hn hS hsmall hparity h2n h5 high h48
  by_cases hrepeated : ∃ z ∈ S, 3604481 ≤ z ∧ z % 3 = 2 ∧
      Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ p ∈ S, p ≠ z ∧ Odd ((1 + p ^ n.factorization p).factorization z)
  · exact (hB n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hrepeated).trans (le_max_left B C)
  · have hno : ∀ z ∈ S, z % 3 = 2 → Odd ((2 ^ padicValNat 2 n + 1).factorization z) →
        ∀ p ∈ S, Even ((1 + p ^ n.factorization p).factorization z) := by
      intro z hz hz3 hzodd p hp
      apply Nat.not_odd_iff_even.mp
      intro hpodd
      have hzd : z ∣ 2 ^ padicValNat 2 n + 1 :=
        Nat.dvd_of_factorization_pos (fun h => by simp [h] at hzodd)
      obtain ⟨hzp, hz2, _⟩ := (hS z).mp hz
      have hzbig := Thick1052Seed.residueTwoSeedLowerBound hzp hz2 hz3 high hzd
      have hpz : p ≠ z := by
        rintro rfl
        have hpow : 2 ≤ n.factorization p :=
          (((hS p).mp hp).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).mp hp).2.2
        have hd : p ∣ 1 + p ^ n.factorization p :=
          Nat.dvd_of_factorization_pos (fun h => by simp [h] at hpodd)
        exact not_dvd_own_successor hzp (Nat.ne_of_gt ((by decide : 0 < 2).trans_le hpow)) hd
      exact hrepeated ⟨z, hz, hzbig, hz3, hzodd, p, hp, hpz, hpodd⟩
    obtain ⟨z, hzS, hzbig, hz3, hzodd, p, hp, hp2, hpz, hpodd⟩ := hsources
    have hpS : p ∉ S := fun hpS => hrepeated ⟨z, hzS, hzbig, hz3, hzodd, p, hpS, hpz, hpodd⟩
    have hsimple := simple_source hn hS hsmall h2n h5 hp hp2 hpS ((hS z).mp hzS).1 hzbig hz3 hpodd
    exact (hC n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hno
      ⟨z, hzS, hzbig, hz3, hzodd, p, hp, hp2, hpS, hsimple⟩).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R2
