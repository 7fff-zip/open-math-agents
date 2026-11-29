import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R1.H2.R1.H2: few u have n - i divisible by the
-- square of a prime p > B, where n = M (u + 1) - 1 and M = B! ^ (k + 1). Since p does not divide M,
-- the u below T with p ^ 2 dividing M (u + 1) - 1 - i form one residue class modulo p ^ 2, so there
-- are at most T / p ^ 2 + 1 of them, and only primes with p ^ 2 <= M T occur. Summing over i <= k
-- and over the primes in (B, sqrt (M T)] bounds the count by (k + 1) (2 T / (B + 1) + sqrt (M T)),
-- using the sum of 1 / m ^ 2 over m > B. Taking B >= 4 C (k + 1) and T >= (2 C (k + 1)) ^ 2 M
-- makes C times the count at most T.

namespace OMAStepE396SqCount

open Finset

theorem card_class (M T i p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (hM : i + 1 < M) :
    ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  have hcop : Nat.Coprime (p ^ 2) M :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  have key : ∀ u, p ^ 2 ∣ M * (u + 1) - 1 - i →
      ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) * ((u : ℤ) + 1) - 1 - i := by
    intro u hu
    have h1 : 1 + i ≤ M * (u + 1) := by nlinarith
    have hz := Int.natCast_dvd_natCast.mpr hu
    have e : ((M * (u + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * ((u : ℤ) + 1) - 1 - i := by
      rw [Nat.sub_sub, Nat.cast_sub h1]
      push_cast
      ring
    rw [e] at hz
    exact hz
  have hinj : Set.InjOn (fun u => u / p ^ 2)
      ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i) : Set ℕ) := by
    intro u hu v hv huv
    have huv' : u / p ^ 2 = v / p ^ 2 := huv
    simp only [coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_range] at hu hv
    have hd : ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) * ((v : ℤ) - u) := by
      have h := dvd_sub (key v hv.2) (key u hu.2)
      have e : (M : ℤ) * ((v : ℤ) + 1) - 1 - i - ((M : ℤ) * ((u : ℤ) + 1) - 1 - i) =
          (M : ℤ) * ((v : ℤ) - u) := by ring
      rwa [e] at h
    have hc : IsCoprime ((p ^ 2 : ℕ) : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (v : ℤ) - u := hc.dvd_of_dvd_mul_left hd
    have hmod : u % p ^ 2 = v % p ^ 2 := Nat.modEq_iff_dvd.mpr hd2
    calc u = p ^ 2 * (u / p ^ 2) + u % p ^ 2 := (Nat.div_add_mod u _).symm
      _ = p ^ 2 * (v / p ^ 2) + v % p ^ 2 := by rw [huv', hmod]
      _ = v := Nat.div_add_mod v _
  calc ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card
      ≤ (range (T / p ^ 2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun u => u / p ^ 2) _ hinj
        intro u hu
        simp only [coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_range, coe_range,
          Set.mem_Iio] at hu ⊢
        have := Nat.div_le_div_right (c := p ^ 2) hu.1.le
        omega
    _ = T / p ^ 2 + 1 := card_range _

theorem sum_inv_sq (B s T : ℕ) (P : Finset ℕ) (hP : P ⊆ Ioc B s) :
    (∑ p ∈ P, T / p ^ 2) * (B + 1) ≤ 2 * T := by
  have hR : ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) * (2 / ((B : ℝ) + 1)) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ P, ((T / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ P, (T : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro p _
          have h := Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ 2)
          rw [Nat.cast_pow, div_eq_mul_inv] at h
          exact h
      _ ≤ ∑ p ∈ Ioo B (s + 1), (T : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have h := mem_Ioc.mp (hP hp)
            rw [mem_Ioo]
            omega
          · intro p _ _
            positivity
      _ = (T : ℝ) * ∑ p ∈ Ioo B (s + 1), ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ (T : ℝ) * (2 / ((B : ℝ) + 1)) := by
          gcongr
          exact sum_Ioo_inv_sq_le B (s + 1)
  have hB0 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have h2 : ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) * ((B : ℝ) + 1) ≤ 2 * (T : ℝ) := by
    calc ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) * ((B : ℝ) + 1)
        ≤ (T : ℝ) * (2 / ((B : ℝ) + 1)) * ((B : ℝ) + 1) := by gcongr
      _ = 2 * (T : ℝ) := by field_simp
  exact_mod_cast h2

open scoped Classical in
theorem count (k C : ℕ) (hk : 1 ≤ k) : ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
    C * ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - 1 - i)).card ≤ T := by
  refine ⟨4 * C * (k + 1), fun B hB => ?_⟩
  have hB1 : 4 * C * (k + 1) ≤ B := le_trans (le_max_left _ _) hB
  have hB2 : k + 1 ≤ B := le_trans (le_max_right _ _) hB
  have hM : k + 2 ≤ B.factorial ^ (k + 1) := by
    have hBf : B ≤ B.factorial := Nat.self_le_factorial B
    have hf1 : 1 ≤ B.factorial := Nat.factorial_pos B
    have h2 : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_right hf1 (by omega)
    have h3 : B * B ≤ B.factorial ^ 2 := by rw [sq]; exact Nat.mul_le_mul hBf hBf
    nlinarith
  set M := B.factorial ^ (k + 1) with hMdef
  refine ⟨(2 * C * (k + 1)) ^ 2 * M + 1, fun T hT => ?_⟩
  set s := Nat.sqrt (M * T) with hs
  set P := (Ioc B s).filter Nat.Prime with hP
  have hpM : ∀ p ∈ P, ¬ p ∣ M := by
    intro p hp h
    have hp' := mem_filter.mp hp
    have h1 := (Nat.Prime.dvd_factorial hp'.2).mp (hp'.2.dvd_of_dvd_pow h)
    have h2 := (mem_Ioc.mp hp'.1).1
    omega
  have hcover : (range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ M * (u + 1) - 1 - i) ⊆ (range (k + 1)).biUnion (fun i => P.biUnion
        (fun p => (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))) := by
    intro u hu
    obtain ⟨huT, i, hi, p, hp, hBp, hdvd⟩ := mem_filter.mp hu
    have huT' := mem_range.mp huT
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
    have hMT : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hpos : 0 < M * (u + 1) - 1 - i := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    have hps : p ≤ s := by
      rw [hs, Nat.le_sqrt]
      rw [sq] at hle
      omega
    rw [mem_biUnion]
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hps⟩, hp⟩, ?_⟩
    exact mem_filter.mpr ⟨huT, hdvd⟩
  set S1 := ∑ p ∈ P, T / p ^ 2 with hS1def
  have hcard : ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ (k + 1) * (S1 + s) := by
    calc ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
          p ^ 2 ∣ M * (u + 1) - 1 - i)).card
        ≤ ((range (k + 1)).biUnion (fun i => P.biUnion
          (fun p => (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)))).card :=
          card_le_card hcover
      _ ≤ ∑ i ∈ range (k + 1), (P.biUnion
          (fun p => (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card :=
          card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P,
          ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card := by
          apply sum_le_sum
          intro i _
          exact card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P, (T / p ^ 2 + 1) := by
          apply sum_le_sum
          intro i hi
          apply sum_le_sum
          intro p hp
          have hi' := mem_range.mp hi
          exact card_class M T i p (mem_filter.mp hp).2 (hpM p hp) (by omega)
      _ = (k + 1) * (S1 + P.card) := by
          rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul,
            mul_one]
      _ ≤ (k + 1) * (S1 + s) := by
          have hPc : P.card ≤ s := by
            calc P.card ≤ (Ioc B s).card := card_le_card (filter_subset _ _)
              _ = s - B := Nat.card_Ioc B s
              _ ≤ s := Nat.sub_le s B
          gcongr
  have hsum : S1 * (B + 1) ≤ 2 * T := sum_inv_sq B s T P (filter_subset _ _)
  have hS1 : 2 * C * (k + 1) * S1 ≤ T := by
    have h4 : 4 * C * (k + 1) ≤ B + 1 := by omega
    have h5 := Nat.mul_le_mul_right S1 h4
    nlinarith
  have hsq : 2 * C * (k + 1) * s ≤ T := by
    have hss : s * s ≤ M * T := Nat.sqrt_le (M * T)
    have hT1 : (2 * C * (k + 1)) ^ 2 * M ≤ T := by omega
    have h : (2 * C * (k + 1) * s) * (2 * C * (k + 1) * s) ≤ T * T := by
      calc (2 * C * (k + 1) * s) * (2 * C * (k + 1) * s)
          = (2 * C * (k + 1)) ^ 2 * (s * s) := by ring
        _ ≤ (2 * C * (k + 1)) ^ 2 * (M * T) := Nat.mul_le_mul_left _ hss
        _ = ((2 * C * (k + 1)) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hT1
    exact Nat.mul_self_le_mul_self_iff.mp h
  calc C * ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
        p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ C * ((k + 1) * (S1 + s)) :=
        Nat.mul_le_mul_left C hcard
    _ ≤ T := by nlinarith

end OMAStepE396SqCount

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1.H2 := by
  intro k hk C hC
  obtain ⟨B₀, hB₀⟩ := OMAStepE396SqCount.count k C (by omega)
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hB₀ B (le_trans (max_le_max (le_refl B₀) (by omega)) hB)
  refine ⟨T₀, fun T hT => ?_⟩
  have h := hT₀ T hT
  convert h using 4
