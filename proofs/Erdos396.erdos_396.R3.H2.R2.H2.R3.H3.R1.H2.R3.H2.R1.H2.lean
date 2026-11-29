import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1.H2: an explicit count of the u < U for
-- which some n - i with i <= k, where n = M (u + 1) - 1 and M = B! ^ (k + 1), is divisible by p ^ 2
-- for a prime p > B. Since p does not divide M, for each i and p these u form one residue class
-- modulo p ^ 2, so there are at most U / p ^ 2 + 1 of them, and only primes with p ^ 2 <= M U occur,
-- of which there are at most sqrt (M U) above B. The telescoping bound 1 / m ^ 2 <= 1 / (m - 1) - 1 / m
-- gives the sum of U / p ^ 2 over p > B at most U / B, which yields (k + 1) (U / B + sqrt (M U)).

namespace OMAStepE396SqCountX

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

theorem tail_le (B : ℕ) (hB : 1 ≤ B) (N : ℕ) (hN : B ≤ N) :
    ∑ m ∈ Ioc B N, ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (B : ℝ) - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hBN ih =>
    rw [sum_Ioc_succ_top hBN]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have e : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      rw [div_sub_div _ _ (ne_of_gt hN0) (by positivity)]
      ring
    have key : (((N : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
      rw [e, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    push_cast
    linarith

theorem tail_le' (B : ℕ) (hB : 1 ≤ B) (N : ℕ) :
    ∑ m ∈ Ioc B N, ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (B : ℝ) := by
  rcases le_or_gt B N with h | h
  · have h1 := tail_le B hB N h
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Ioc_eq_empty_of_le h.le, sum_empty]
    positivity

theorem sum_div_sq (B s U : ℕ) (hB : 1 ≤ B) (P : Finset ℕ) (hP : P ⊆ Ioc B s) :
    ∑ p ∈ P, U / p ^ 2 ≤ U / B := by
  have hR : ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) ≤ (U : ℝ) * (1 / (B : ℝ)) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ P, ((U / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ P, (U : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro p _
          have h := Nat.cast_div_le (α := ℝ) (m := U) (n := p ^ 2)
          rw [Nat.cast_pow, div_eq_mul_inv] at h
          exact h
      _ ≤ ∑ p ∈ Ioc B s, (U : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hP
          intro p _ _
          positivity
      _ = (U : ℝ) * ∑ p ∈ Ioc B s, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ (U : ℝ) * (1 / (B : ℝ)) := by
          gcongr
          exact tail_le' B hB s
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have h2 : ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (U : ℝ) := by
    calc ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (U : ℝ) * (1 / (B : ℝ)) * (B : ℝ) := by
          gcongr
      _ = (U : ℝ) := by field_simp
  have h3 : (∑ p ∈ P, U / p ^ 2) * B ≤ U := by exact_mod_cast h2
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h3

open scoped Classical in
theorem count (k B U : ℕ) (hB : k + 2 ≤ B) :
    ((range U).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - 1 - i)).card ≤
      (k + 1) * (U / B + Nat.sqrt (B.factorial ^ (k + 1) * U)) := by
  have hM : k + 2 ≤ B.factorial ^ (k + 1) := by
    have hBf : B ≤ B.factorial := Nat.self_le_factorial B
    have hf1 : 1 ≤ B.factorial := Nat.factorial_pos B
    have h2 : B.factorial ^ 1 ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_right hf1 (by omega)
    rw [pow_one] at h2
    omega
  set M := B.factorial ^ (k + 1) with hMdef
  set s := Nat.sqrt (M * U) with hs
  set P := (Ioc B s).filter Nat.Prime with hP
  have hpM : ∀ p ∈ P, ¬ p ∣ M := by
    intro p hp h
    have hp' := mem_filter.mp hp
    have h1 := (Nat.Prime.dvd_factorial hp'.2).mp (hp'.2.dvd_of_dvd_pow h)
    have h2 := (mem_Ioc.mp hp'.1).1
    omega
  have hcover : (range U).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ M * (u + 1) - 1 - i) ⊆ (range (k + 1)).biUnion (fun i => P.biUnion
        (fun p => (range U).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))) := by
    intro u hu
    obtain ⟨huT, i, hi, p, hp, hBp, hdvd⟩ := mem_filter.mp hu
    have huT' := mem_range.mp huT
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
    have hMT : M * (u + 1) ≤ M * U := Nat.mul_le_mul_left M (by omega)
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
  have hPc : P.card ≤ s := by
    calc P.card ≤ (Ioc B s).card := card_le_card (filter_subset _ _)
      _ = s - B := Nat.card_Ioc B s
      _ ≤ s := Nat.sub_le s B
  have hS1 : ∑ p ∈ P, U / p ^ 2 ≤ U / B := sum_div_sq B s U (by omega) P (filter_subset _ _)
  calc ((range U).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
        p ^ 2 ∣ M * (u + 1) - 1 - i)).card
      ≤ ((range (k + 1)).biUnion (fun i => P.biUnion
        (fun p => (range U).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)))).card :=
        card_le_card hcover
    _ ≤ ∑ i ∈ range (k + 1), (P.biUnion
        (fun p => (range U).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card :=
        card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P,
        ((range U).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card := by
        apply sum_le_sum
        intro i _
        exact card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P, (U / p ^ 2 + 1) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro p hp
        have hi' := mem_range.mp hi
        exact card_class M U i p (mem_filter.mp hp).2 (hpM p hp) (by omega)
    _ = (k + 1) * (∑ p ∈ P, U / p ^ 2 + P.card) := by
        rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul,
          mul_one]
    _ ≤ (k + 1) * (U / B + s) := by
        gcongr

end OMAStepE396SqCountX

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1.H2 := by
  intro k B U hB _
  have h := OMAStepE396SqCountX.count k B U hB
  convert h using 3
