import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2

/-!
# Shorter proof of `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H2`
-/

open Finset

private lemma card_bad_le {M X p i : ℕ} (hcop : Nat.Coprime (p ^ 2) M) (hMi : i + 1 ≤ M) :
    ((range X).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card ≤ X / p ^ 2 + 1 := by
  have key : ∀ t ∈ (range X).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i,
      i + 1 ≡ M * (t + 1) [MOD p ^ 2] := fun t ht => by
    have hle : i + 1 ≤ M * (t + 1) := hMi.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
    rw [Nat.modEq_iff_dvd' hle, show M * (t + 1) - (i + 1) = M * (t + 1) - 1 - i by omega]
    exact (mem_filter.mp ht).2
  rw [← card_range (X / p ^ 2 + 1)]
  refine card_le_card_of_injOn (· / p ^ 2)
    (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ha).1).le)))
    (fun a ha b hb hab => ?_)
  have hmod : a % p ^ 2 = b % p ^ 2 :=
    Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hcop ((key a ha).symm.trans (key b hb)))
  dsimp only at hab
  rw [← Nat.div_add_mod a (p ^ 2), ← Nat.div_add_mod b (p ^ 2), hab, hmod]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro k y hk hky
  have hy : 0 < y := by omega
  set M := y.factorial ^ 2
  have hMpos : 0 < M := by positivity
  have hMbig : k + 2 ≤ M := by
    have hfy := Nat.self_le_factorial y
    have hf2 : 2 ≤ y.factorial := by simpa using Nat.factorial_le (show 2 ≤ y by omega)
    dsimp [M]; rw [sq]; nlinarith
  refine ⟨M * y ^ 2, fun X hX => ?_⟩
  set Q := Nat.sqrt (M * X)
  set P := (Ioc y Q).filter Nat.Prime
  refine ⟨(range (k + 1)).biUnion fun i => P.biUnion fun p =>
      (range X).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i, ?_, ?_⟩
  · have hyQ : y ≤ Q := Nat.le_sqrt.mpr <| by
      have h1 : y * y ≤ M * y ^ 2 := by rw [sq y]; exact Nat.le_mul_of_pos_left _ hMpos
      have h2 : X ≤ M * X := Nat.le_mul_of_pos_left _ hMpos
      omega
    have hQX : y * Q ≤ X := by
      rw [← Nat.mul_self_le_mul_self_iff]
      have hs := Nat.sqrt_le (M * X)
      calc y * Q * (y * Q) = (y * y) * (Q * Q) := by ring
        _ ≤ (y * y) * (M * X) := Nat.mul_le_mul_left _ hs
        _ = (M * y ^ 2) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ hX
    have htot : ((range (k + 1)).biUnion fun i => P.biUnion fun p =>
        (range X).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card ≤
        (k + 1) * ∑ p ∈ P, (X / p ^ 2 + 1) := by
      calc _ ≤ ∑ i ∈ range (k + 1), (P.biUnion fun p =>
            (range X).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card := card_biUnion_le
        _ ≤ ∑ _i ∈ range (k + 1), ∑ p ∈ P, (X / p ^ 2 + 1) := sum_le_sum fun i hi => by
            have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
            refine card_biUnion_le.trans (sum_le_sum fun p hpP => ?_)
            obtain ⟨hpI, hp⟩ := mem_filter.mp hpP
            have hyp : y < p := (mem_Ioc.mp hpI).1
            have hcop : Nat.Coprime (p ^ 2) M :=
              Nat.Coprime.pow 2 2 (hp.coprime_iff_not_dvd.mpr fun h => by have := hp.dvd_factorial.mp h; omega)
            exact card_bad_le hcop (by omega)
        _ = (k + 1) * ∑ p ∈ P, (X / p ^ 2 + 1) := by rw [sum_const, card_range, smul_eq_mul]
    have hsum_le : y * ∑ p ∈ P, (X / p ^ 2 + 1) ≤ 2 * X := by
      have hs : y * ∑ m ∈ Ioc y Q, X / m ^ 2 ≤ X := by
        have h1 : ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹) := by
          calc _ ≤ ∑ m ∈ Ioc y Q, (X : ℝ) * ((m : ℝ) ^ 2)⁻¹ := sum_le_sum fun m _ => by
                have h := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2)
                rw [div_eq_mul_inv] at h; push_cast at h; exact h
            _ = (X : ℝ) * ∑ m ∈ Ioc y Q, ((m : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
            _ ≤ (X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega) hyQ) (by positivity)
        have hR : (y : ℝ) * ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
          have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
          calc _ ≤ (y : ℝ) * ((X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left h1 hyR.le
            _ = (X : ℝ) - (y : ℝ) * (X : ℝ) * (Q : ℝ)⁻¹ := by field_simp
            _ ≤ (X : ℝ) := sub_le_self _ (by positivity)
        exact_mod_cast (by push_cast; exact hR : ((y * ∑ m ∈ Ioc y Q, X / m ^ 2 : ℕ) : ℝ) ≤ X)
      have hPsub : P ⊆ Ioc y Q := filter_subset _ _
      have hcard : P.card ≤ Q := by have := card_le_card hPsub; rw [Nat.card_Ioc] at this; omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, Nat.mul_add]
      have h3 := (Nat.mul_le_mul_left y (sum_le_sum_of_subset hPsub)).trans hs
      have h4 := (Nat.mul_le_mul_left y hcard).trans hQX
      omega
    calc y * _ ≤ y * ((k + 1) * ∑ p ∈ P, (X / p ^ 2 + 1)) := Nat.mul_le_mul_left y htot
      _ = (k + 1) * (y * ∑ p ∈ P, (X / p ^ 2 + 1)) := by ring
      _ ≤ (k + 1) * (2 * X) := Nat.mul_le_mul_left _ hsum_le
      _ = 2 * (k + 1) * X := by ring
  · intro t ht n p hp hyp i hi hdvd
    have hle1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hp2 : p ^ 2 ≤ M * X := by
      have h1 := Nat.le_of_dvd hpos hdvd
      have h2 : M * (t + 1) ≤ M * X := Nat.mul_le_mul_left _ (by omega)
      omega
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hyp, Nat.le_sqrt'.mpr hp2⟩, hp⟩, mem_filter.mpr ⟨mem_range.mpr ht, hdvd⟩⟩⟩
