import OMAStatements.S_arxiv_2607_19283
import Mathlib

open Filter Polynomial
open scoped BigOperators

namespace ENOTVProof

open OMA.S_arxiv_2607_19283

/-! ## Section 1: Finite Differences, Support, and Stencil Bounds -/

lemma forwardDifference_add (u v : ℤ → ℝ) :
    ∀ m i, forwardDifference (fun j => u j + v j) m i =
      forwardDifference u m i + forwardDifference v m i
  | 0, _ => rfl
  | m + 1, i => by
    simp only [forwardDifference, forwardDifference_add u v m]
    ring

lemma forwardDifference_sub (u v : ℤ → ℝ) :
    ∀ m i, forwardDifference (fun j => u j - v j) m i =
      forwardDifference u m i - forwardDifference v m i
  | 0, _ => rfl
  | m + 1, i => by
    simp only [forwardDifference, forwardDifference_sub u v m]
    ring

lemma forwardDifference_smul (c : ℝ) (u : ℤ → ℝ) :
    ∀ m i, forwardDifference (fun j => c * u j) m i = c * forwardDifference u m i
  | 0, _ => rfl
  | m + 1, i => by
    simp only [forwardDifference, forwardDifference_smul c u m]
    ring

lemma forwardDifference_const (c : ℝ) :
    ∀ m i, 1 ≤ m → forwardDifference (fun _ => c) m i = 0
  | 0, _, h => by omega
  | 1, i, _ => by simp [forwardDifference]
  | m + 2, i, _ => by
    change forwardDifference (fun _ => c) (m + 1) (i + 1) -
        forwardDifference (fun _ => c) (m + 1) i = 0
    rw [forwardDifference_const c (m + 1) (i + 1) (by omega),
      forwardDifference_const c (m + 1) i (by omega), sub_self]

lemma forwardDifference_eq_sum (u : ℤ → ℝ) :
    ∀ m i, forwardDifference u m i =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ))
  | 0, i => by simp [forwardDifference]
  | m + 1, i => by
    change forwardDifference u m (i + 1) - forwardDifference u m i = _
    rw [forwardDifference_eq_sum u m (i + 1), forwardDifference_eq_sum u m i]
    have h1 :
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + 1 + (j : ℤ)) =
        ∑ j ∈ Finset.Ico 1 (m + 2),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ)) * u (i + (j : ℤ)) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Ico]
        omega
      · intro a _ b _ h; omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : j + 1 - 1 = j := by omega
        have hadd : i + 1 + (j : ℤ) = i + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub, hsub2, hadd]
    rw [h1]
    have hsplit1 :
        ∑ j ∈ Finset.range (m + 2),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ)) * u (i + (j : ℤ)) =
        ((-1 : ℝ) ^ (m + 1) * (1 : ℝ)) * u i +
        ∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ)) * u (i + (j : ℤ)) +
        ((-1 : ℝ) ^ 0 * (1 : ℝ)) * u (i + ((m + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_zero, add_zero]
      have hico :
          ∑ k ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (k + 1)) * (Nat.choose (m + 1) (k + 1) : ℝ)) *
              u (i + ((k + 1 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.Ico 1 (m + 1),
            ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ)) * u (i + (j : ℤ)) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
        · intro a _ b _ h; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hico]; ring
    have hsplitL :
        ∑ j ∈ Finset.Ico 1 (m + 2),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ)) * u (i + (j : ℤ)) =
        (∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ)) * u (i + (j : ℤ))) +
        ((-1 : ℝ) ^ 0 * (1 : ℝ)) * u (i + ((m + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_Ico_succ_top (by omega)]
      simp
    have hsplitR :
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ)) =
        ((-1 : ℝ) ^ m * (1 : ℝ)) * u i +
        ∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero]
      have hico :
          ∑ k ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℝ)) *
              u (i + ((k + 1 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.Ico 1 (m + 1),
            ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ)) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
        · intro a _ b _ h; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hico]; ring
    rw [hsplit1, hsplitL, hsplitR]
    have hmid :
        (∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ)) * u (i + (j : ℤ))) -
        (∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ))) =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ)) * u (i + (j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
      have hch : (Nat.choose (m + 1) (r + 1) : ℝ) = (Nat.choose m r : ℝ) + (Nat.choose m (r + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m r
      have hpow : (-1 : ℝ) ^ (m + 1 - (r + 1)) = -((-1 : ℝ) ^ (m - (r + 1))) := by
        have heq : m + 1 - (r + 1) = (m - (r + 1)) + 1 := by omega
        rw [heq, pow_succ]; ring
      rw [hch]
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      ring
    have h0 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
    rw [h0]
    linarith [hmid]

lemma forwardDifference_zero_of_zero_window (u : ℤ → ℝ) (m : ℕ) (i : ℤ)
    (h : ∀ j ∈ Finset.range (m + 1), u (i + (j : ℤ)) = 0) :
    forwardDifference u m i = 0 := by
  rw [forwardDifference_eq_sum]
  exact Finset.sum_eq_zero fun j hj => by rw [h j hj, mul_zero]

lemma stencilLeft_bounds (u : ℤ → ℝ) (i : ℤ) :
    ∀ m : ℕ, i - (m : ℤ) ≤ stencilLeft u i m ∧ stencilLeft u i m ≤ i
  | 0 => by simp [stencilLeft]
  | m + 1 => by
    have ih := stencilLeft_bounds u i m
    rw [stencilLeft]
    split_ifs <;> push_cast <;> omega

lemma stencilLeft_mono (u : ℤ → ℝ) (i : ℤ) :
    ∀ m, stencilLeft u i m ≤ stencilLeft u (i + 1) m
  | 0 => by simp [stencilLeft]
  | m + 1 => by
    have ih := stencilLeft_mono u i m
    simp only [stencilLeft]
    by_cases heq : stencilLeft u i m = stencilLeft u (i + 1) m
    · rw [heq]
    · split_ifs <;> omega

lemma stencilLeft_step_cases (u : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    stencilLeft u i (m + 1) = stencilLeft u i m - 1 ∨
    stencilLeft u i (m + 1) = stencilLeft u i m := by
  simp only [stencilLeft]
  split_ifs <;> simp

lemma stencilLeft_lt_of_succ_lt (u : ℤ → ℝ) (i : ℤ) (m : ℕ)
    (h : stencilLeft u i (m + 1) < stencilLeft u (i + 1) (m + 1)) :
    stencilLeft u i m < stencilLeft u (i + 1) m := by
  by_contra hle
  have heq : stencilLeft u i m = stencilLeft u (i + 1) m :=
    le_antisymm (stencilLeft_mono u i m) (not_lt.mp hle)
  have h1 : stencilLeft u i (m + 1) = stencilLeft u (i + 1) (m + 1) := by
    simp only [stencilLeft, heq]
  omega

/-! ## Section 2: Lagrange Primitive Shift Identity, ENO Sign Property, and Localization -/

noncomputable def primPoly (k : ℕ) (u : ℤ → ℝ) (L : ℤ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (∑ s ∈ Finset.range j, u (L + (s : ℤ))) *
      ∏ m ∈ (Finset.range (k + 1)).erase j,
        Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
          (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))

lemma reconstruction_eq_primPoly_deriv (k : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    reconstruction k u i = (primPoly k u (stencilLeft u i (k - 1))).derivative := rfl

lemma primPoly_eval_nat (k : ℕ) (u : ℤ → ℝ) (L : ℤ) (t : ℕ) (ht : t < k + 1) :
    (primPoly k u L).eval ((L : ℝ) + (t : ℝ)) = ∑ s ∈ Finset.range t, u (L + (s : ℤ)) := by
  unfold primPoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single t]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod :
        ∏ m ∈ (Finset.range (k + 1)).erase t,
          (1 / ((t : ℝ) - (m : ℝ))) * ((L : ℝ) + (t : ℝ) - ((L : ℝ) + (m : ℝ))) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      have hne : (t : ℝ) - (m : ℝ) ≠ 0 := by
        have hmt : m ≠ t := (Finset.mem_erase.mp hm).1
        exact sub_ne_zero.mpr (by exact_mod_cast hmt.symm)
      have hsub : (L : ℝ) + (t : ℝ) - ((L : ℝ) + (m : ℝ)) = (t : ℝ) - (m : ℝ) := by ring
      rw [hsub]
      field_simp [hne]
    rw [hprod, mul_one]
  · intro j hj hjt
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have ht_mem : t ∈ (Finset.range (k + 1)).erase j :=
      Finset.mem_erase.mpr ⟨hjt.symm, Finset.mem_range.mpr ht⟩
    have hprod0 :
        ∏ m ∈ (Finset.range (k + 1)).erase j,
          (1 / ((j : ℝ) - (m : ℝ))) * ((L : ℝ) + (t : ℝ) - ((L : ℝ) + (m : ℝ))) = 0 := by
      refine Finset.prod_eq_zero ht_mem ?_
      ring
    rw [hprod0, mul_zero]
  · intro hnt; exact absurd (Finset.mem_range.mpr ht) hnt

lemma lagrange_basis_natDegree (k j : ℕ) (hj : j < k + 1) (L : ℤ) :
    (∏ m ∈ (Finset.range (k + 1)).erase j,
      Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
        (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree ≤ k := by
  calc
    (∏ m ∈ (Finset.range (k + 1)).erase j,
      Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
        (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree
      ≤ ∑ m ∈ (Finset.range (k + 1)).erase j,
          (Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
            (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _m ∈ (Finset.range (k + 1)).erase j, 1 := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc (Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
                (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree
            ≤ (Polynomial.C (1 / ((j : ℝ) - (m : ℝ)))).natDegree +
              (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ))).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
    _ = ((Finset.range (k + 1)).erase j).card := by simp
    _ = k := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]; omega

lemma primPoly_natDegree_le (k : ℕ) (u : ℤ → ℝ) (L : ℤ) :
    (primPoly k u L).natDegree ≤ k := by
  unfold primPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  calc (Polynomial.C (∑ s ∈ Finset.range j, u (L + (s : ℤ))) *
        ∏ m ∈ (Finset.range (k + 1)).erase j,
          Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
            (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree
      ≤ (Polynomial.C (∑ s ∈ Finset.range j, u (L + (s : ℤ)))).natDegree +
        (∏ m ∈ (Finset.range (k + 1)).erase j,
          Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
            (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + k := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (lagrange_basis_natDegree k j (Finset.mem_range.mp hj) L) 0
    _ = k := zero_add k

lemma prod_sub_range_erase (k j : ℕ) (hj : j ≤ k) :
    ∏ m ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (m : ℝ)) =
      (j.factorial : ℝ) * ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ)) := by
  have hsplit : (Finset.range (k + 1)).erase j = Finset.range j ∪ Finset.Ico (j + 1) (k + 1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (k + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hL : ∏ m ∈ Finset.range j, ((j : ℝ) - (m : ℝ)) = (j.factorial : ℝ) := by
    have hbij : ∏ m ∈ Finset.range j, ((j : ℝ) - (m : ℝ)) =
        ∏ r ∈ Finset.Icc 1 j, (r : ℝ) := by
      refine Finset.prod_bij (fun m _ => j - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb h
        simp only [Finset.mem_range] at ha hb; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr
        exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        simp only [Finset.mem_range] at hm
        rw [Nat.cast_sub (le_of_lt hm)]
    rw [hbij]
    clear hbij hsplit hdisj hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
      push_cast; ring
  have hR : ∏ m ∈ Finset.Ico (j + 1) (k + 1), ((j : ℝ) - (m : ℝ)) =
      (-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) := by
    have hbij : ∏ m ∈ Finset.Ico (j + 1) (k + 1), ((j : ℝ) - (m : ℝ)) =
        ∏ r ∈ Finset.Icc 1 (k - j), (-(r : ℝ)) := by
      refine Finset.prod_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr
        exact ⟨j + r, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        rw [Nat.cast_sub (by omega)]; ring
    rw [hbij]
    have hneg : ∏ r ∈ Finset.Icc 1 (k - j), (-(r : ℝ)) =
        (-1 : ℝ) ^ (k - j) * ∏ r ∈ Finset.Icc 1 (k - j), (r : ℝ) := by
      have : ∀ r ∈ Finset.Icc 1 (k - j), (-(r : ℝ)) = (-1 : ℝ) * (r : ℝ) := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
      simp [Nat.card_Icc]
    rw [hneg]
    congr 1
    generalize k - j = d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
      push_cast; ring
  rw [hL, hR]

lemma primPoly_coeff_k (k : ℕ) (u : ℤ → ℝ) (L : ℤ) :
    (primPoly k u L).coeff k =
      (1 / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * (∑ s ∈ Finset.range j, u (L + (s : ℤ))) := by
  unfold primPoly
  rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_C_mul]
  -- Factor out constants from the product
  have hprod_eq :
      ∏ m ∈ (Finset.range (k + 1)).erase j,
        Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
          (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ))) =
      Polynomial.C (∏ m ∈ (Finset.range (k + 1)).erase j, (1 / ((j : ℝ) - (m : ℝ)))) *
        ∏ m ∈ (Finset.range (k + 1)).erase j, (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ))) := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod_eq, Polynomial.coeff_C_mul]
  set P := ∏ m ∈ (Finset.range (k + 1)).erase j, (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  have hcoeff1 : P.coeff k = 1 := by
    rw [← hdeg]
    exact hmonic.coeff_natDegree
  rw [hcoeff1, mul_one]
  have hinv :
      ∏ m ∈ (Finset.range (k + 1)).erase j, (1 / ((j : ℝ) - (m : ℝ))) =
        1 / ((j.factorial : ℝ) * ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ))) := by
    rw [← prod_sub_range_erase k j hjk]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hinv]
  have hfact_eq : (Nat.choose k j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkjf : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hneg : ((-1 : ℝ) ^ (k - j)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hneg_ne : (-1 : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv :
      1 / ((j.factorial : ℝ) * ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ))) =
        (1 / (k.factorial : ℝ)) * ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) := by
    field_simp [hkf, hjf, hkjf, hneg_ne]
    nlinarith [hfact_eq, hneg]
  rw [hdiv]
  ring

lemma primPoly_shift_eq (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (L : ℤ) :
    primPoly k u (L + 1) - (primPoly k u L - Polynomial.C (u L)) =
      Polynomial.C (forwardDifference u k L / (k.factorial : ℝ)) *
        ∏ m ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ))) := by
  set Q := primPoly k u (L + 1) - (primPoly k u L - Polynomial.C (u L))
  set W : Polynomial ℝ := ∏ m ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))
  have hW_monic : W.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hW_deg : W.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    omega
  have hQ_deg : Q.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (primPoly_natDegree_le k u (L + 1)) ?_)
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (primPoly_natDegree_le k u L) ?_)
    simp
  have hQ_roots : ∀ m ∈ Finset.Icc 1 k, Q.eval ((L : ℝ) + (m : ℝ)) = 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have ht1 : t < k + 1 := by omega
    have ht2 : t + 1 < k + 1 := by omega
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C]
    have hcast : (L : ℝ) + ((t + 1 : ℕ) : ℝ) = ((L + 1 : ℤ) : ℝ) + (t : ℝ) := by push_cast; ring
    rw [hcast, primPoly_eval_nat k u (L + 1) t ht1, ← hcast, primPoly_eval_nat k u L (t + 1) ht2]
    rw [Finset.sum_range_succ']
    have hsum_eq :
        ∑ s ∈ Finset.range t, u (L + 1 + (s : ℤ)) =
        ∑ s ∈ Finset.range t, u (L + ((s + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; push_cast; ring
    rw [hsum_eq]
    simp only [Nat.cast_zero, add_zero]
    ring
  have hW_dvd : W ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      refine isUnit_iff_ne_zero.mpr ?_
      have hne : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
      intro heq
      apply hne
      linarith
    · intro m hm
      exact Polynomial.dvd_iff_isRoot.mpr (hQ_roots m hm)
  obtain ⟨R, hQR⟩ := hW_dvd
  have hR_deg : R.natDegree = 0 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hW0 : W ≠ 0 := hW_monic.ne_zero
      have hdeg := Polynomial.natDegree_mul hW0 hR0
      rw [← hQR, hW_deg] at hdeg
      omega
  have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hcoeff_Q : Q.coeff k = R.coeff 0 := by
    conv_lhs => rw [hQR, hR_eq, mul_comm, Polynomial.coeff_C_mul, ← hW_deg,
      hW_monic.coeff_natDegree, mul_one]
  -- Compute Q.coeff k directly
  have hQc : Q.coeff k = forwardDifference u k L / (k.factorial : ℝ) := by
    have hC0 : (Polynomial.C (u L)).coeff k = 0 := by
      rw [Polynomial.coeff_C]; simp [Nat.ne_of_gt (by omega : 0 < k)]
    simp only [Q, Polynomial.coeff_sub, hC0, sub_zero]
    rw [primPoly_coeff_k k u (L + 1), primPoly_coeff_k k u L, ← mul_sub, ← Finset.sum_sub_distrib]
    have hdiff_sum : ∀ j : ℕ,
        (∑ s ∈ Finset.range j, u (L + 1 + (s : ℤ))) - (∑ s ∈ Finset.range j, u (L + (s : ℤ))) =
          u (L + (j : ℤ)) - u L := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have heq : L + 1 + (j : ℤ) = L + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [heq]; linarith
    have hterm :
        ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * (∑ s ∈ Finset.range j, u (L + 1 + (s : ℤ))) -
           ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * (∑ s ∈ Finset.range j, u (L + (s : ℤ)))) =
        ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * u (L + (j : ℤ)) -
           ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * u L) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, hdiff_sum j]; ring
    rw [hterm, Finset.sum_sub_distrib, ← forwardDifference_eq_sum u k L]
    have hconst0 :
        ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * u L = 0 := by
      have := forwardDifference_const (u L) k L hk
      rw [forwardDifference_eq_sum] at this
      exact this
    rw [hconst0, sub_zero]
    ring
  rw [hQR, hR_eq, ← hcoeff_Q, hQc, mul_comm]

lemma deriv_prod_eval_at_root (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (L : ℤ) :
    (∏ m ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C ((L : ℝ) + (m : ℝ)))).derivative.eval
        ((L : ℝ) + (r : ℝ)) =
      ((r - 1).factorial : ℝ) * ((-1 : ℝ) ^ (k - r) * ((k - r).factorial : ℝ)) := by
  have hrmem : r ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hr1, hrk⟩
  rw [← Finset.mul_prod_erase _ _ hrmem]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
  simp only [one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub_eq :
      ∏ m ∈ (Finset.Icc 1 k).erase r, ((L : ℝ) + (r : ℝ) - ((L : ℝ) + (m : ℝ))) =
      ∏ m ∈ (Finset.range k).erase (r - 1), (((r - 1 : ℕ) : ℝ) - (m : ℝ)) := by
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_Icc] at hm
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    · intro a ha b hb h
      simp only [Finset.mem_erase, Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_range] at hb
      exact ⟨b + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_Icc] at hm
      rw [Nat.cast_sub hr1, Nat.cast_sub hm.2.1]; push_cast; ring
  rw [hsub_eq]
  have h1 : k = (k - 1) + 1 := by omega
  have hr' : r - 1 ≤ k - 1 := by omega
  have hksub : (k - 1) - (r - 1) = k - r := by omega
  conv_lhs => rw [h1]
  rw [prod_sub_range_erase (k - 1) (r - 1) hr', hksub]

lemma primPoly_deriv_shift_eval (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (u : ℤ → ℝ) (L : ℤ) :
    (primPoly k u (L + 1)).derivative.eval ((L : ℝ) + (r : ℝ)) -
      (primPoly k u L).derivative.eval ((L : ℝ) + (r : ℝ)) =
      ((-1 : ℝ) ^ (k - r) / ((k : ℝ) * (Nat.choose (k - 1) (r - 1) : ℝ))) *
        forwardDifference u k L := by
  have hk : 1 ≤ k := le_trans hr1 hrk
  have hshift := congrArg Polynomial.derivative (primPoly_shift_eq k hk u L)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_C_mul] at hshift
  have hev := congrArg (fun P => P.eval ((L : ℝ) + (r : ℝ))) hshift
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hev
  rw [hev, deriv_prod_eval_at_root k r hr1 hrk L]
  have hch : (Nat.choose (k - 1) (r - 1) : ℝ) * ((r - 1).factorial : ℝ) * ((k - r).factorial : ℝ) =
      ((k - 1).factorial : ℝ) := by
    have hsub : (k - 1) - (r - 1) = k - r := by omega
    rw [← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ k - 1)
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_ne : (Nat.choose (k - 1) (r - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hfact_prod :
      (k.factorial : ℝ) =
        (k : ℝ) * (Nat.choose (k - 1) (r - 1) : ℝ) *
          ((r - 1).factorial : ℝ) * ((k - r).factorial : ℝ) := by
    linear_combination hkf - (k : ℝ) * hch
  field_simp [hk_ne, hkf_ne, hch_ne]
  rw [hfact_prod]
  ring

/-! ## Section 2B: ENO Sign Invariant and Exact Dissipation Identity -/

lemma sign_same_of_lt_abs {a b : ℝ} (h : |a| < |b|) : 0 ≤ b * (b - a) := by
  have h1 : a ≤ |a| := le_abs_self a
  have h2 : -a ≤ |a| := neg_le_abs a
  have h3 : |a| * |b| ≤ |b| * |b| := mul_le_mul_of_nonneg_right (le_of_lt h) (abs_nonneg b)
  have h4 : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self (a * b)
  nlinarith [sq_abs b]

lemma sign_opp_of_le_abs {a b : ℝ} (h : |b| ≤ |a|) : 0 ≤ (-a) * (b - a) := by
  have h3 : |b| * |a| ≤ |a| * |a| := mul_le_mul_of_nonneg_right h (abs_nonneg a)
  have h4 : a * b ≤ |b| * |a| := by rw [mul_comm, ← abs_mul]; exact le_abs_self (b * a)
  nlinarith [sq_abs a]

lemma eno_sign_invariant (u : ℤ → ℝ) (i : ℤ) :
    ∀ m : ℕ, 1 ≤ m → ∀ L : ℤ,
      stencilLeft u i (m - 1) ≤ L → L < stencilLeft u (i + 1) (m - 1) →
      0 ≤ (-1 : ℝ) ^ (m - (i + 1 - L).toNat) * (u (i + 1) - u i) * forwardDifference u m L := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro L hL1 hL2
      simp only [Nat.sub_self, stencilLeft] at hL1 hL2
      have hLi : L = i := by omega
      rw [hLi]
      have hto : (i + 1 - i).toNat = 1 := by omega
      rw [hto]
      simp only [Nat.sub_self, pow_zero, one_mul, forwardDifference]
      exact mul_self_nonneg _
    | succ m =>
      -- Step from m + 1 to m + 2!
      intro L hL1 hL2
      simp only [Nat.add_sub_cancel] at hL1 hL2 ih
      have hprev_lt : stencilLeft u i m < stencilLeft u (i + 1) m :=
        stencilLeft_lt_of_succ_lt u i m (lt_of_le_of_lt hL1 hL2)
      set a := stencilLeft u i m
      set b := stencilLeft u (i + 1) m
      have ha_bnd := stencilLeft_bounds u i m
      have hb_bnd := stencilLeft_bounds u (i + 1) m
      have ha_step : stencilLeft u i (m + 1) = a - 1 ∨ stencilLeft u i (m + 1) = a :=
        stencilLeft_step_cases u i m
      have hb_step : stencilLeft u (i + 1) (m + 1) = b - 1 ∨ stencilLeft u (i + 1) (m + 1) = b :=
        stencilLeft_step_cases u (i + 1) m
      have hL_range : a - 1 ≤ L ∧ L ≤ b - 1 := by
        rcases ha_step with h1 | h1 <;> rcases hb_step with h2 | h2 <;> omega
      have hL_le_i : L ≤ i := by
        have := (stencilLeft_bounds u (i + 1) (m + 1)).2; omega
      have hL_ge : i - (m + 1 : ℤ) ≤ L := by
        have := (stencilLeft_bounds u i (m + 1)).1; omega
      -- Split into 3 cases: L = a - 1, L = b - 1, or a ≤ L ≤ b - 2
      by_cases hLa : L = a - 1
      · -- Case 1: L = a - 1, so ENO for i went LEFT at step m + 1
        have hstep_left : stencilLeft u i (m + 1) = a - 1 := by
          rcases ha_step with h | h <;> omega
        have hlt_abs : |forwardDifference u (m + 1) (a - 1)| < |forwardDifference u (m + 1) a| := by
          rw [stencilLeft] at hstep_left
          split_ifs at hstep_left with hc
          · exact hc
          · omega
        have hih := ih (by omega) a (le_refl a) hprev_lt
        have hexp : m + 2 - (i + 1 - L).toNat = m + 1 - (i + 1 - a).toNat := by omega
        rw [hexp, hLa, forwardDifference]
        dsimp only
        have hsub_eq : a - 1 + 1 = a := by ring
        rw [hsub_eq]
        have hda_ne : forwardDifference u (m + 1) a ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hlt_abs; linarith [abs_nonneg (forwardDifference u (m + 1) (a - 1))]
        have hprod := sign_same_of_lt_abs hlt_abs
        have hsq_pos : 0 < forwardDifference u (m + 1) a * forwardDifference u (m + 1) a :=
          mul_self_pos.mpr hda_ne
        nlinarith
      · by_cases hLb : L = b - 1
        · -- Case 2: L = b - 1, so ENO for i + 1 went RIGHT at step m + 1
          have hstep_right : stencilLeft u (i + 1) (m + 1) = b := by
            rcases hb_step with h | h <;> omega
          have hle_abs : |forwardDifference u (m + 1) b| ≤ |forwardDifference u (m + 1) (b - 1)| := by
            rw [stencilLeft] at hstep_right
            split_ifs at hstep_right with hc
            · omega
            · exact not_lt.mp hc
          have hih := ih (by omega) (b - 1) (by omega) (by omega)
          have hexp : m + 2 - (i + 1 - L).toNat = (m + 1 - (i + 1 - (b - 1)).toNat) + 1 := by omega
          rw [hexp, pow_succ, hLb, forwardDifference]
          dsimp only
          have hsub_eq : b - 1 + 1 = b := by ring
          rw [hsub_eq]
          by_cases hdb0 : forwardDifference u (m + 1) (b - 1) = 0
          · have hdb1 : forwardDifference u (m + 1) b = 0 := by
              rw [hdb0, abs_zero] at hle_abs; exact abs_eq_zero.mp (le_antisymm hle_abs (abs_nonneg _))
            rw [hdb0, hdb1]; norm_num
          · have hprod := sign_opp_of_le_abs hle_abs
            have hsq_pos : 0 < forwardDifference u (m + 1) (b - 1) * forwardDifference u (m + 1) (b - 1) :=
              mul_self_pos.mpr hdb0
            nlinarith
        · -- Case 3: a ≤ L ≤ b - 2 (both L and L + 1 in [a, b - 1])
          have hihL := ih (by omega) L (by omega) (by omega)
          have hihR := ih (by omega) (L + 1) (by omega) (by omega)
          have hexpR : m + 2 - (i + 1 - L).toNat = m + 1 - (i + 1 - (L + 1)).toNat := by omega
          have hexpL : m + 2 - (i + 1 - L).toNat = (m + 1 - (i + 1 - L).toNat) + 1 := by omega
          rw [forwardDifference, mul_sub]
          have h1 : 0 ≤ (-1 : ℝ) ^ (m + 2 - (i + 1 - L).toNat) * (u (i + 1) - u i) *
              forwardDifference u (m + 1) (L + 1) := by
            rw [hexpR]; exact hihR
          have h2 : 0 ≤ -((-1 : ℝ) ^ (m + 2 - (i + 1 - L).toNat) * (u (i + 1) - u i) *
              forwardDifference u (m + 1) L) := by
            rw [hexpL, pow_succ]; linarith
          linarith

lemma reconstructedJump_telescoping (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (i : ℤ) :
    reconstructedJump k u i =
      ∑ L ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)),
        ((-1 : ℝ) ^ (k - (i + 1 - L).toNat) /
          ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
          forwardDifference u k L := by
  unfold reconstructedJump
  rw [reconstruction_eq_primPoly_deriv, reconstruction_eq_primPoly_deriv]
  set a := stencilLeft u i (k - 1)
  set b := stencilLeft u (i + 1) (k - 1)
  have hab : a ≤ b := stencilLeft_mono u i (k - 1)
  have ha_bnd := stencilLeft_bounds u i (k - 1)
  have hb_bnd := stencilLeft_bounds u (i + 1) (k - 1)
  -- Telescope f b - f a = ∑ L ∈ Ico a b, (f (L + 1) - f L)
  set f : ℤ → ℝ := fun L => (primPoly k u L).derivative.eval ((i : ℝ) + 1)
  have htel : f b - f a = ∑ L ∈ Finset.Ico a b, (f (L + 1) - f L) := by
    have htel_nat : ∀ d : ℕ, f (a + (d : ℤ)) - f a =
        ∑ L ∈ Finset.Ico a (a + (d : ℤ)), (f (L + 1) - f L) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hico : Finset.Ico a (a + ((d + 1 : ℕ) : ℤ)) =
            insert (a + (d : ℤ)) (Finset.Ico a (a + (d : ℤ))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
        have hnotmem : a + (d : ℤ) ∉ Finset.Ico a (a + (d : ℤ)) := by simp
        rw [hico, Finset.sum_insert hnotmem, ← ih]
        have hstep : a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 := by push_cast; ring
        rw [hstep]; ring
    have hb_eq : b = a + ((b - a).toNat : ℤ) := by omega
    rw [hb_eq]
    exact htel_nat (b - a).toNat
  change f b - f a = _
  rw [htel]
  refine Finset.sum_congr rfl fun L hL => ?_
  simp only [Finset.mem_Ico] at hL
  set r := (i + 1 - L).toNat
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  have heval_pt : (i : ℝ) + 1 = (L : ℝ) + (r : ℝ) := by
    have : i + 1 = L + (r : ℤ) := by omega
    exact_mod_cast this
  simp only [f]
  rw [heval_pt]
  exact primPoly_deriv_shift_eval k r hr1 hrk u L

lemma du_mul_reconstructedJump_eq (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (i : ℤ) :
    (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ L ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)),
        (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
          |u (i + 1) - u i| * |forwardDifference u k L| := by
  rw [reconstructedJump_telescoping k hk u i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  simp only [Finset.mem_Ico] at hL
  have hsign := eno_sign_invariant u i k hk L hL.1 hL.2
  have hden_pos : (0 : ℝ) < (k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ) := by
    have h1 : stencilLeft u i (k - 1) ≥ i - (k - 1 : ℕ) := (stencilLeft_bounds u i (k - 1)).1
    have h2 : stencilLeft u (i + 1) (k - 1) ≤ i + 1 := (stencilLeft_bounds u (i + 1) (k - 1)).2
    have hrk : (i + 1 - L).toNat - 1 ≤ k - 1 := by omega
    positivity [Nat.choose_pos hrk]
  have habs_eq :
      (-1 : ℝ) ^ (k - (i + 1 - L).toNat) * (u (i + 1) - u i) * forwardDifference u k L =
        |u (i + 1) - u i| * |forwardDifference u k L| := by
    rw [← abs_of_nonneg hsign, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hrw :
      (u (i + 1) - u i) *
        (((-1 : ℝ) ^ (k - (i + 1 - L).toNat) /
          ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
          forwardDifference u k L) =
      (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
        ((-1 : ℝ) ^ (k - (i + 1 - L).toNat) * (u (i + 1) - u i) * forwardDifference u k L) := by ring
  rw [hrw, habs_eq]
  ring

/-! ## Section 2C: Maximum-Jump Capture Lemma (Exact Localization) -/

lemma eno_diff_bound (u : ℤ → ℝ) (i : ℤ) :
    ∀ s : ℕ, 1 ≤ s →
      stencilLeft u i s < stencilLeft u (i + 1) s →
      ∀ r : ℤ, stencilLeft u i s ≤ r → r ≤ stencilLeft u (i + 1) s →
        |forwardDifference u s r| ≤ (2 : ℝ) ^ (s - 1) * |u (i + 1) - u i| := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      intro hlt r hr1 hr2
      simp only [Nat.zero_add] at hlt hr1 hr2 ⊢
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hLi := stencilLeft_bounds u i 1
      have hLi1 := stencilLeft_bounds u (i + 1) 1
      have hcase_r : r = i - 1 ∨ r = i ∨ r = i + 1 := by omega
      rcases hcase_r with rfl | rfl | rfl
      · have hleft : stencilLeft u i 1 = i - 1 := by omega
        change (if |forwardDifference u 1 (i - 1)| < |forwardDifference u 1 i| then i - 1 else i) = i - 1 at hleft
        split_ifs at hleft with hc
        · simpa [forwardDifference] using le_of_lt hc
        · omega
      · simp [forwardDifference]
      · have hright : stencilLeft u (i + 1) 1 = i + 1 := by omega
        change (if |forwardDifference u 1 (i + 1 - 1)| < |forwardDifference u 1 (i + 1)| then i + 1 - 1 else i + 1) = i + 1 at hright
        split_ifs at hright with hc
        · omega
        · have hle := not_lt.mp hc
          have hsub : i + 1 - 1 = i := by ring
          rw [hsub] at hle
          simpa [forwardDifference] using hle
    | succ s =>
      intro hlt r hr1 hr2
      change stencilLeft u i (s + 2) < stencilLeft u (i + 1) (s + 2) at hlt
      change stencilLeft u i (s + 2) ≤ r at hr1
      change r ≤ stencilLeft u (i + 1) (s + 2) at hr2
      have hprev_lt : stencilLeft u i (s + 1) < stencilLeft u (i + 1) (s + 1) :=
        stencilLeft_lt_of_succ_lt u i (s + 1) hlt
      set a := stencilLeft u i (s + 1)
      set b := stencilLeft u (i + 1) (s + 1)
      have ha_step : stencilLeft u i (s + 2) = a - 1 ∨ stencilLeft u i (s + 2) = a :=
        stencilLeft_step_cases u i (s + 1)
      have hb_step : stencilLeft u (i + 1) (s + 2) = b - 1 ∨ stencilLeft u (i + 1) (s + 2) = b :=
        stencilLeft_step_cases u (i + 1) (s + 1)
      have hmid_bound : ∀ t : ℤ, a ≤ t → t ≤ b - 1 →
          |forwardDifference u (s + 2) t| ≤ (2 : ℝ) ^ (s + 1) * |u (i + 1) - u i| := by
        intro t ht1 ht2
        rw [forwardDifference]
        dsimp only
        have h1 := ih (by omega) hprev_lt (t + 1) (by omega) (by omega)
        have h2 := ih (by omega) hprev_lt t (by omega) (by omega)
        calc |forwardDifference u (s + 1) (t + 1) - forwardDifference u (s + 1) t|
            ≤ |forwardDifference u (s + 1) (t + 1)| + |forwardDifference u (s + 1) t| :=
              abs_sub _ _
          _ ≤ (2 : ℝ) ^ s * |u (i + 1) - u i| + (2 : ℝ) ^ s * |u (i + 1) - u i| :=
              add_le_add h1 h2
          _ = (2 : ℝ) ^ (s + 1) * |u (i + 1) - u i| := by rw [pow_succ]; ring
      have hrange : a - 1 ≤ r ∧ r ≤ b := by
        rcases ha_step with h1 | h1 <;> rcases hb_step with h2 | h2 <;> omega
      by_cases hra : r = a - 1
      · have hleft : stencilLeft u i (s + 2) = a - 1 := by
          rcases ha_step with h1 | h1 <;> omega
        have hlt_a : |forwardDifference u (s + 2) (a - 1)| < |forwardDifference u (s + 2) a| := by
          rw [stencilLeft] at hleft
          split_ifs at hleft with hc
          · exact hc
          · omega
        rw [hra]
        exact le_trans (le_of_lt hlt_a) (hmid_bound a (le_refl a) (by omega))
      · by_cases hrb : r = b
        · have hright : stencilLeft u (i + 1) (s + 2) = b := by
            rcases hb_step with h2 | h2 <;> omega
          have hle_b : |forwardDifference u (s + 2) b| ≤ |forwardDifference u (s + 2) (b - 1)| := by
            rw [stencilLeft] at hright
            split_ifs at hright with hc
            · omega
            · exact not_lt.mp hc
          rw [hrb]
          exact le_trans hle_b (hmid_bound (b - 1) (by omega) (le_refl _))
        · exact hmid_bound r (by omega) (by omega)

lemma eno_capture_all_orders (u : ℤ → ℝ) (i : ℤ) :
    ∀ s : ℕ, 1 ≤ s →
      stencilLeft u i s < stencilLeft u (i + 1) s →
      ∀ t : ℕ, 1 ≤ t → t ≤ s →
        ∀ r : ℤ, stencilLeft u i s ≤ r → r ≤ stencilLeft u (i + 1) s + ((s - t : ℕ) : ℤ) →
          |forwardDifference u t r| ≤ (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ (s - t) * |u (i + 1) - u i| := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      intro hlt t ht1 hts r hr1 hr2
      have ht_eq : t = 1 := by omega
      subst ht_eq
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, add_zero] at hr2 ⊢
      have := eno_diff_bound u i 1 (le_refl 1) hlt r hr1 hr2
      simpa using this
    | succ s =>
      intro hlt
      have hprev_lt : stencilLeft u i (s + 1) < stencilLeft u (i + 1) (s + 1) :=
        stencilLeft_lt_of_succ_lt u i (s + 1) hlt
      suffices ∀ d : ℕ, d ≤ s + 1 →
          ∀ r : ℤ, stencilLeft u i (s + 2) ≤ r → r ≤ stencilLeft u (i + 1) (s + 2) + (d : ℤ) →
            |forwardDifference u (s + 2 - d) r| ≤
              (2 : ℝ) ^ (s + 2 - d - 1) * (3 : ℝ) ^ d * |u (i + 1) - u i| by
        intro t ht1 hts r hr1 hr2
        have hd : s + 2 - t ≤ s + 1 := by omega
        have ht_eq : s + 2 - (s + 2 - t) = t := by omega
        have h := this (s + 2 - t) hd r hr1 hr2
        rwa [ht_eq] at h
      intro d hd
      induction d with
      | zero =>
        intro r hr1 hr2
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, add_zero] at hr2 ⊢
        exact eno_diff_bound u i (s + 2) (by omega) hlt r hr1 hr2
      | succ d ihd =>
        intro r hr1 hr2
        push_cast at hr2
        set t := s + 2 - (d + 1)
        have ht1 : 1 ≤ t := by omega
        have hts : t ≤ s + 1 := by omega
        have ht_succ : t + 1 = s + 2 - d := by omega
        have hd_prev : s + 1 - t = d := by omega
        set a := stencilLeft u i (s + 1)
        set b := stencilLeft u (i + 1) (s + 1)
        have ha_step : stencilLeft u i (s + 2) = a - 1 ∨ stencilLeft u i (s + 2) = a :=
          stencilLeft_step_cases u i (s + 1)
        have hb_step : stencilLeft u (i + 1) (s + 2) = b - 1 ∨ stencilLeft u (i + 1) (s + 2) = b :=
          stencilLeft_step_cases u (i + 1) (s + 1)
        have hih_prev : ∀ q : ℤ, a ≤ q → q ≤ b + (d : ℤ) →
            |forwardDifference u t q| ≤ (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ d * |u (i + 1) - u i| := by
          intro q hq1 hq2
          have := ih (by omega) hprev_lt t ht1 hts q hq1 (by rw [hd_prev]; exact hq2)
          rwa [hd_prev] at this
        have hih_up : ∀ q : ℤ, stencilLeft u i (s + 2) ≤ q → q ≤ stencilLeft u (i + 1) (s + 2) + (d : ℤ) →
            |forwardDifference u (t + 1) q| ≤ (2 : ℝ) ^ t * (3 : ℝ) ^ d * |u (i + 1) - u i| := by
          intro q hq1 hq2
          have := ihd (by omega) q hq1 hq2
          rw [← ht_succ] at this
          simpa using this
        have hcoef : (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ d * |u (i + 1) - u i| +
            (2 : ℝ) ^ t * (3 : ℝ) ^ d * |u (i + 1) - u i| =
            (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ (d + 1) * |u (i + 1) - u i| := by
          have ht2 : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
            ring
          rw [ht2, pow_succ]; ring
        have hnonneg : 0 ≤ (2 : ℝ) ^ t * (3 : ℝ) ^ d * |u (i + 1) - u i| := by positivity
        by_cases hmid : a ≤ r ∧ r ≤ b + (d : ℤ)
        · linarith [hih_prev r hmid.1 hmid.2, hcoef, hnonneg]
        · by_cases hL : r < a
          · have hra : r = a - 1 := by rcases ha_step with h | h <;> omega
            have h1 := hih_prev (r + 1) (by omega) (by omega)
            have h2 := hih_up r hr1 (by rcases hb_step with h | h <;> omega)
            have heq : forwardDifference u t r =
                forwardDifference u t (r + 1) - forwardDifference u (t + 1) r := by
              rw [forwardDifference]; dsimp only; ring
            calc |forwardDifference u t r|
                = |forwardDifference u t (r + 1) - forwardDifference u (t + 1) r| := by rw [heq]
              _ ≤ |forwardDifference u t (r + 1)| + |forwardDifference u (t + 1) r| := abs_sub _ _
              _ ≤ (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ (d + 1) * |u (i + 1) - u i| := by linarith
          · have hrb : r = b + (d : ℤ) + 1 := by rcases hb_step with h | h <;> omega
            have hb_eq : stencilLeft u (i + 1) (s + 2) = b := by rcases hb_step with h | h <;> omega
            have h1 := hih_prev (r - 1) (by omega) (by omega)
            have h2 := hih_up (r - 1) (by rcases ha_step with h | h <;> omega) (by omega)
            have heq : forwardDifference u t r =
                forwardDifference u t (r - 1) + forwardDifference u (t + 1) (r - 1) := by
              rw [forwardDifference]; dsimp only
              have h11 : r - 1 + 1 = r := by ring
              rw [h11]; ring
            calc |forwardDifference u t r|
                = |forwardDifference u t (r - 1) + forwardDifference u (t + 1) (r - 1)| := by rw [heq]
              _ ≤ |forwardDifference u t (r - 1)| + |forwardDifference u (t + 1) (r - 1)| := abs_add_le _ _
              _ ≤ (2 : ℝ) ^ (t - 1) * (3 : ℝ) ^ (d + 1) * |u (i + 1) - u i| := by linarith

lemma eno_capture_first_diff (k : ℕ) (hk : 2 ≤ k) (u : ℤ → ℝ) (i L : ℤ)
    (h1 : stencilLeft u i (k - 1) ≤ L) (h2 : L < stencilLeft u (i + 1) (k - 1))
    (r : ℕ) (hr : r < k) :
    |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| ≤ (3 : ℝ) ^ (k - 2) * |u (i + 1) - u i| := by
  have h := eno_capture_all_orders u i (k - 1) (by omega) (lt_of_le_of_lt h1 h2)
    1 (le_refl 1) (by omega) (L + (r : ℤ)) (by omega) (by omega)
  simp only [Nat.sub_self, pow_zero, one_mul, forwardDifference] at h
  have hsub : k - 1 - 1 = k - 2 := by omega
  rwa [hsub] at h

/-! ## Section 3: Finite Support, Two-Sided Localization, k = 2, and Odd k ≥ 3 -/

lemma exists_support_bound (u : ℤ →₀ ℝ) :
    ∃ B : ℕ, ∀ i : ℤ, u i ≠ 0 → -(B : ℤ) ≤ i ∧ i ≤ (B : ℤ) := by
  refine ⟨(u.support.sup (fun i : ℤ => i.natAbs) : ℕ), fun i hi => ?_⟩
  have hmem : i ∈ u.support := Finsupp.mem_support_iff.mpr hi
  have hle : i.natAbs ≤ u.support.sup (fun j : ℤ => j.natAbs) :=
    Finset.le_sup (f := fun j : ℤ => j.natAbs) hmem
  have habs : (i.natAbs : ℤ) ≤ ((u.support.sup (fun j : ℤ => j.natAbs) : ℕ) : ℤ) := by
    exact_mod_cast hle
  omega

lemma forwardDifference_eq_zero_of_outside (u : ℤ →₀ ℝ) (B m : ℕ)
    (hB : ∀ i : ℤ, u i ≠ 0 → -(B : ℤ) ≤ i ∧ i ≤ (B : ℤ)) (i : ℤ)
    (hi : i < -(B : ℤ) - (m : ℤ) ∨ (B : ℤ) < i) :
    forwardDifference u m i = 0 := by
  refine forwardDifference_zero_of_zero_window u m i fun j hj => ?_
  simp only [Finset.mem_range] at hj
  by_contra hne
  have h := hB (i + (j : ℤ)) hne
  omega

lemma tsum_eq_sum_Icc {f : ℤ → ℝ} (N : ℤ) (hN : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → f i = 0) :
    ∑' i : ℤ, f i = ∑ i ∈ Finset.Icc (-N) N, f i :=
  tsum_eq_sum hN

lemma range_abs_bddAbove (u : ℤ →₀ ℝ) : BddAbove (Set.range fun i : ℤ => |u i|) := by
  have hfin : (Set.range fun i : ℤ => |u i|).Finite := by
    refine (Set.Finite.insert 0 ((u.support.finite_toSet).image (fun i => |u i|))).subset ?_
    rintro y ⟨i, rfl⟩
    by_cases hi : u i = 0
    · left; simp [hi]
    · right; exact ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
  exact hfin.bddAbove

lemma abs_le_maxAbs (u : ℤ →₀ ℝ) (i : ℤ) :
    |u i| ≤ sSup (Set.range fun j : ℤ => |u j|) :=
  le_csSup (range_abs_bddAbove u) ⟨i, rfl⟩

lemma maxAbs_nonneg (u : ℤ →₀ ℝ) :
    0 ≤ sSup (Set.range fun j : ℤ => |u j|) :=
  le_trans (abs_nonneg (u 0)) (abs_le_maxAbs u 0)

lemma maxAbs_pos_of_ne_zero (u : ℤ →₀ ℝ) (hu : u ≠ 0) :
    0 < sSup (Set.range fun j : ℤ => |u j|) := by
  have ⟨i, hi⟩ : ∃ i : ℤ, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (Finsupp.ext hall)
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_maxAbs u i)

lemma stencilLeft_mono_le (u : ℤ → ℝ) (m : ℕ) {i j : ℤ} (hij : i ≤ j) :
    stencilLeft u i m ≤ stencilLeft u j m := by
  have hnat : ∀ d : ℕ, stencilLeft u i m ≤ stencilLeft u (i + (d : ℤ)) m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have heq : i + ((d + 1 : ℕ) : ℤ) = (i + (d : ℤ)) + 1 := by push_cast; ring
      rw [heq]
      exact le_trans ih (stencilLeft_mono u (i + (d : ℤ)) m)
  have hj : j = i + ((j - i).toNat : ℤ) := by omega
  rw [hj]
  exact hnat (j - i).toNat

lemma existsUnique_stencil_interval (u : ℤ → ℝ) (m : ℕ) (L : ℤ) :
    ∃! i : ℤ, stencilLeft u i m ≤ L ∧ L < stencilLeft u (i + 1) m := by
  let S := (Finset.Icc L (L + (m : ℤ))).filter (fun i => stencilLeft u i m ≤ L)
  have hL_mem : L ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl L, by omega⟩, (stencilLeft_bounds u L m).2⟩
  have hne : S.Nonempty := ⟨L, hL_mem⟩
  let i0 := S.max' hne
  have hi0_mem : i0 ∈ S := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi0_mem
  have hi0_lt : L < stencilLeft u (i0 + 1) m := by
    by_cases htop : i0 = L + (m : ℤ)
    · have hb := (stencilLeft_bounds u (i0 + 1) m).1
      omega
    · by_contra hle
      have hle' : stencilLeft u (i0 + 1) m ≤ L := not_lt.mp hle
      have hmem1 : i0 + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hle'⟩
      have hle_max : i0 + 1 ≤ i0 := Finset.le_max' S (i0 + 1) hmem1
      omega
  refine ⟨i0, ⟨hi0_mem.2, hi0_lt⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hgt
  · have hstep : j + 1 ≤ i0 := by omega
    have := stencilLeft_mono_le u m hstep
    omega
  · have hstep : i0 + 1 ≤ j := by omega
    have := stencilLeft_mono_le u m hstep
    omega

lemma nat_choose_le_two_pow (n r : ℕ) : (Nat.choose n r : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : Nat.choose n r ≤ 2 ^ n := by
    by_cases hr : r ≤ n
    · calc Nat.choose n r
          ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr)]; exact Nat.zero_le _
  exact_mod_cast h

/-- Exact summation-reversal identity for ENO dissipation on finitely supported data. -/
lemma dissipation_eq_sum_L (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) (B : ℕ)
    (hB : ∀ i : ℤ, u i ≠ 0 → -(B : ℤ) ≤ i ∧ i ≤ (B : ℤ)) :
    let M : ℤ := (B : ℤ) + (k : ℤ) + 2
    ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ L ∈ Finset.Icc (-M) M,
        ∑ i ∈ Finset.Icc (-(M + (k : ℤ) + 2)) (M + (k : ℤ) + 2),
          if stencilLeft u i (k - 1) ≤ L ∧ L < stencilLeft u (i + 1) (k - 1) then
            (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
              |u (i + 1) - u i| * |forwardDifference u k L|
          else 0 := by
  intro M
  set N : ℤ := M + (k : ℤ) + 2
  have htsum : ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ i ∈ Finset.Icc (-N) N, (u (i + 1) - u i) * reconstructedJump k u i := by
    refine tsum_eq_sum_Icc N fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    have hu1 : u (i + 1) = 0 := by
      by_contra hne; have := hB (i + 1) hne; omega
    have hu0 : u i = 0 := by
      by_contra hne; have := hB i hne; omega
    simp [hu1, hu0]
  rw [htsum]
  have hinner : ∀ i ∈ Finset.Icc (-N) N,
      (u (i + 1) - u i) * reconstructedJump k u i =
        ∑ L ∈ Finset.Icc (-M) M,
          if stencilLeft u i (k - 1) ≤ L ∧ L < stencilLeft u (i + 1) (k - 1) then
            (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
              |u (i + 1) - u i| * |forwardDifference u k L|
          else 0 := by
    intro i _
    rw [du_mul_reconstructedJump_eq k (by omega) u i]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_Icc] at hL
      exact Finset.mem_Ico.mpr hL.2
    · intro L hL
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hL
      have hnotM : L ∉ Finset.Icc (-M) M := by
        intro hmem; exact hL.2 ⟨Finset.mem_Icc.mp hmem, hL.1⟩
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnotM
      have hd0 : forwardDifference u k L = 0 :=
        forwardDifference_eq_zero_of_outside u B k hB L (by omega)
      simp [hd0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- Lower localization bound: any shifted `|Δ u (L + r)| * |Δ^k u L|` sum is controlled by ENO dissipation. -/
lemma localization_lower (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) (r : ℕ) (hr : r < k) :
    ∑' L : ℤ, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| * |forwardDifference u k L| ≤
      (k : ℝ) * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (k - 2) *
        ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i := by
  obtain ⟨B, hB⟩ := exists_support_bound u
  set M : ℤ := (B : ℤ) + (k : ℤ) + 2
  set N : ℤ := M + (k : ℤ) + 2
  have hLsum :
      ∑' L : ℤ, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| * |forwardDifference u k L| =
      ∑ L ∈ Finset.Icc (-M) M, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| * |forwardDifference u k L| := by
    refine tsum_eq_sum_Icc M fun L hL => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hL
    rw [forwardDifference_eq_zero_of_outside u B k hB L (by omega)]
    simp
  rw [hLsum, dissipation_eq_sum_L k hk u B hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun L hL => ?_
  simp only [Finset.mem_Icc] at hL
  obtain ⟨i0, ⟨hi1, hi2⟩, huniq⟩ := existsUnique_stencil_interval u (k - 1) L
  have hi0_bnd1 : i0 - ((k - 1 : ℕ) : ℤ) ≤ L := le_trans (stencilLeft_bounds u i0 (k - 1)).1 hi1
  have hi0_bnd2 : L < i0 + 1 := lt_of_lt_of_le hi2 (stencilLeft_bounds u (i0 + 1) (k - 1)).2
  have hi0_mem : i0 ∈ Finset.Icc (-N) N := by
    simp only [Finset.mem_Icc]; omega
  have hsingle :
      (∑ i ∈ Finset.Icc (-N) N,
        if stencilLeft u i (k - 1) ≤ L ∧ L < stencilLeft u (i + 1) (k - 1) then
          (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
            |u (i + 1) - u i| * |forwardDifference u k L|
        else 0) =
      (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ))) *
        |u (i0 + 1) - u i0| * |forwardDifference u k L| := by
    rw [Finset.sum_eq_single i0]
    · simp [hi1, hi2]
    · intro i _ hne
      rw [if_neg]
      intro hc; exact hne (huniq i hc)
    · intro hnt; exact absurd hi0_mem hnt
  rw [hsingle]
  have hcap := eno_capture_first_diff k hk u i0 L hi1 hi2 r hr
  have hch_le : (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ) ≤ (2 : ℝ) ^ (k - 1) :=
    nat_choose_le_two_pow (k - 1) _
  have hch_pos : (0 : ℝ) < (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ) := by
    have hle : (i0 + 1 - L).toNat - 1 ≤ k - 1 := by omega
    exact_mod_cast Nat.choose_pos hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcoef_ge : (1 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) *
      (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ))) := by
    rw [mul_one_div, one_le_div (mul_pos hk_pos hch_pos)]
    exact mul_le_mul_of_nonneg_left hch_le (le_of_lt hk_pos)
  calc |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| * |forwardDifference u k L|
      ≤ ((3 : ℝ) ^ (k - 2) * |u (i0 + 1) - u i0|) * |forwardDifference u k L| :=
        mul_le_mul_of_nonneg_right hcap (abs_nonneg _)
    _ = (1 : ℝ) * ((3 : ℝ) ^ (k - 2) * (|u (i0 + 1) - u i0| * |forwardDifference u k L|)) := by ring
    _ ≤ ((k : ℝ) * (2 : ℝ) ^ (k - 1) *
          (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ)))) *
          ((3 : ℝ) ^ (k - 2) * (|u (i0 + 1) - u i0| * |forwardDifference u k L|)) :=
        mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (k - 2) *
          ((1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ))) *
            |u (i0 + 1) - u i0| * |forwardDifference u k L|) := by ring

/-- Upper localization bound: ENO dissipation is bounded by local `|Δ u| * |Δ^k u|` sums. -/
lemma localization_upper (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i ≤
      ∑' L : ℤ, (∑ r ∈ Finset.range k, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))|) *
        |forwardDifference u k L| := by
  obtain ⟨B, hB⟩ := exists_support_bound u
  set M : ℤ := (B : ℤ) + (k : ℤ) + 2
  set N : ℤ := M + (k : ℤ) + 2
  have hRsum :
      ∑' L : ℤ, (∑ r ∈ Finset.range k, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))|) *
          |forwardDifference u k L| =
      ∑ L ∈ Finset.Icc (-M) M, (∑ r ∈ Finset.range k, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))|) *
          |forwardDifference u k L| := by
    refine tsum_eq_sum_Icc M fun L hL => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hL
    rw [forwardDifference_eq_zero_of_outside u B k hB L (by omega)]
    simp
  rw [dissipation_eq_sum_L k hk u B hB, hRsum]
  refine Finset.sum_le_sum fun L hL => ?_
  simp only [Finset.mem_Icc] at hL
  obtain ⟨i0, ⟨hi1, hi2⟩, huniq⟩ := existsUnique_stencil_interval u (k - 1) L
  have hi0_bnd1 : i0 - ((k - 1 : ℕ) : ℤ) ≤ L := le_trans (stencilLeft_bounds u i0 (k - 1)).1 hi1
  have hi0_bnd2 : L < i0 + 1 := lt_of_lt_of_le hi2 (stencilLeft_bounds u (i0 + 1) (k - 1)).2
  have hi0_mem : i0 ∈ Finset.Icc (-N) N := by
    simp only [Finset.mem_Icc]; omega
  have hsingle :
      (∑ i ∈ Finset.Icc (-N) N,
        if stencilLeft u i (k - 1) ≤ L ∧ L < stencilLeft u (i + 1) (k - 1) then
          (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i + 1 - L).toNat - 1) : ℝ))) *
            |u (i + 1) - u i| * |forwardDifference u k L|
        else 0) =
      (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ))) *
        |u (i0 + 1) - u i0| * |forwardDifference u k L| := by
    rw [Finset.sum_eq_single i0]
    · simp [hi1, hi2]
    · intro i _ hne
      rw [if_neg]; intro hc; exact hne (huniq i hc)
    · intro hnt; exact absurd hi0_mem hnt
  rw [hsingle]
  have hden_ge : (1 : ℝ) ≤ (k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (1 : ℝ) ≤ (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ) := by
      have hle : (i0 + 1 - L).toNat - 1 ≤ k - 1 := by omega
      exact_mod_cast Nat.choose_pos hle
    nlinarith
  have hinv_le : 1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ)) ≤ 1 :=
    div_le_one_of_le₀ hden_ge (by linarith)
  set r0 := (i0 - L).toNat
  have hr0_lt : r0 < k := by omega
  have hi0_eq : i0 = L + (r0 : ℤ) := by omega
  have hdu_le : |u (i0 + 1) - u i0| ≤
      ∑ r ∈ Finset.range k, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))| := by
    rw [hi0_eq]
    exact Finset.single_le_sum (f := fun r : ℕ => |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr0_lt)
  calc (1 / ((k : ℝ) * (Nat.choose (k - 1) ((i0 + 1 - L).toNat - 1) : ℝ))) *
          |u (i0 + 1) - u i0| * |forwardDifference u k L|
      ≤ 1 * |u (i0 + 1) - u i0| * |forwardDifference u k L| := by
        gcongr
    _ = |u (i0 + 1) - u i0| * |forwardDifference u k L| := by ring
    _ ≤ (∑ r ∈ Finset.range k, |u (L + (r : ℤ) + 1) - u (L + (r : ℤ))|) *
          |forwardDifference u k L| := by
        gcongr

/-- Nonzero compactly supported data always has strictly positive ENO scaled dissipation. -/
lemma scaledDissipation_pos_of_ne_zero (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) (hu : u ≠ 0) :
    0 < scaledDissipation k u := by
  have hsupp_ne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
  let i0 := u.support.min' hsupp_ne
  have hi0_ne : u i0 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem u.support hsupp_ne)
  have hleft_zero : ∀ j : ℤ, j < i0 → u j = 0 := by
    intro j hj
    by_contra hne
    have hle : i0 ≤ j := Finset.min'_le u.support j (Finsupp.mem_support_iff.mpr hne)
    omega
  set L0 : ℤ := i0 - (k : ℤ)
  have hd_val : forwardDifference u k L0 = u i0 := by
    rw [forwardDifference_eq_sum]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
      congr 1; omega
    · intro j hj hjk
      simp only [Finset.mem_range] at hj
      rw [hleft_zero (L0 + (j : ℤ)) (by omega), mul_zero]
    · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
  have hdu_val : u (L0 + ((k - 1 : ℕ) : ℤ) + 1) - u (L0 + ((k - 1 : ℕ) : ℤ)) = u i0 := by
    have h1 : L0 + ((k - 1 : ℕ) : ℤ) + 1 = i0 := by omega
    have h2 : L0 + ((k - 1 : ℕ) : ℤ) < i0 := by omega
    rw [h1, hleft_zero _ h2, sub_zero]
  obtain ⟨B, hB⟩ := exists_support_bound u
  set M : ℤ := (B : ℤ) + (k : ℤ) + 2
  have hL0_mem : L0 ∈ Finset.Icc (-M) M := by
    have hi0_B := hB i0 hi0_ne
    simp only [Finset.mem_Icc]; omega
  have hsum_pos : 0 < ∑' L : ℤ,
      |u (L + ((k - 1 : ℕ) : ℤ) + 1) - u (L + ((k - 1 : ℕ) : ℤ))| * |forwardDifference u k L| := by
    rw [tsum_eq_sum_Icc M (fun L hL => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hL
      rw [forwardDifference_eq_zero_of_outside u B k hB L (by omega)]; simp)]
    have hterm_pos : 0 < |u (L0 + ((k - 1 : ℕ) : ℤ) + 1) - u (L0 + ((k - 1 : ℕ) : ℤ))| *
        |forwardDifference u k L0| := by
      rw [hdu_val, hd_val]
      exact mul_pos (abs_pos.mpr hi0_ne) (abs_pos.mpr hi0_ne)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun L : ℤ => |u (L + ((k - 1 : ℕ) : ℤ) + 1) - u (L + ((k - 1 : ℕ) : ℤ))| *
          |forwardDifference u k L|)
        (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL0_mem)
  have hloc := localization_lower k hk u (k - 1) (by omega)
  have hCpos : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (k - 2) := by positivity
  have hdiss_pos : 0 < ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i := by
    nlinarith
  unfold scaledDissipation
  exact mul_pos (pow_pos (maxAbs_pos_of_ne_zero u hu) _) hdiss_pos

/-! ## Section 3B: Summation by Parts, Case k = 2, and Odd k ≥ 3 -/

lemma sum_Icc_shift_sub {f g : ℤ → ℝ} (N : ℤ)
    (hf : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → f i = 0)
    (hg : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → g i = 0) :
    ∑' i : ℤ, f i * (g (i + 1) - g i) = - ∑' i : ℤ, (f i - f (i - 1)) * g i := by
  have h1 : ∑' i : ℤ, f i * (g (i + 1) - g i) =
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * (g (i + 1) - g i) := by
    refine tsum_eq_sum_Icc (N + 1) fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rw [hf i (by simp only [Finset.mem_Icc]; omega), zero_mul]
  have h2 : ∑' i : ℤ, (f i - f (i - 1)) * g i =
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), (f i - f (i - 1)) * g i := by
    refine tsum_eq_sum_Icc (N + 1) fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rw [hg i (by simp only [Finset.mem_Icc]; omega), mul_zero]
  rw [h1, h2]
  have hshift :
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * g (i + 1) =
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f (i - 1) * g i := by
    have hL : ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * g (i + 1) =
        ∑ i ∈ Finset.Icc (-N) N, f i * g (i + 1) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun i _ hni => ?_
      rw [hf i hni, zero_mul]
    have hR : ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f (i - 1) * g i =
        ∑ i ∈ Finset.Icc (-N + 1) (N + 1), f (i - 1) * g i := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun i _ hni => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hni
      rw [hf (i - 1) (by simp only [Finset.mem_Icc]; omega), zero_mul]
    rw [hL, hR]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i _; simp
  have hsubL :
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * (g (i + 1) - g i) =
      (∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * g (i + 1)) -
      (∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * g i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsubR :
      ∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), (f i - f (i - 1)) * g i =
      (∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f i * g i) -
      (∑ i ∈ Finset.Icc (-(N + 1)) (N + 1), f (i - 1) * g i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsubL, hsubR, hshift]
  ring

lemma abs_mul_abs_sub_le (a b : ℝ) : |(|a| * a - |b| * b)| ≤ (|a| + |b|) * |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have heq : a * a - b * b = (a + b) * (a - b) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
  · push Not at hb
    rw [abs_of_nonneg ha, abs_of_neg hb]
    have h1 : 0 ≤ a * a - (-b) * b := by nlinarith
    have h2 : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    nlinarith
  · push Not at ha
    rw [abs_of_neg ha, abs_of_nonneg hb]
    have h1 : (-a) * a - b * b ≤ 0 := by nlinarith
    have h2 : a - b ≤ 0 := by linarith
    rw [abs_of_nonpos h1, abs_of_nonpos h2]
    nlinarith
  · push Not at ha hb
    rw [abs_of_neg ha, abs_of_neg hb]
    have heq : (-a) * a - (-b) * b = (-(a + b)) * (a - b) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
    ring_nf; rfl

/-- Exact bound for k = 2: `jumpPowerSum 2 u ≤ 8 * scaledDissipation 2 u`. -/
lemma bound_k_eq_two (u : ℤ →₀ ℝ) :
    jumpPowerSum 2 u ≤ 8 * scaledDissipation 2 u := by
  obtain ⟨B, hB⟩ := exists_support_bound u
  set N : ℤ := (B : ℤ) + 4
  set f : ℤ → ℝ := fun i => |u (i + 1) - u i| * (u (i + 1) - u i)
  have hf_out : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → f i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    have h1 : u (i + 1) = 0 := by by_contra h; have := hB _ h; omega
    have h2 : u i = 0 := by by_contra h; have := hB _ h; omega
    simp [f, h1, h2]
  have hu_out : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → u i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    by_contra h; have := hB _ h; omega
  have hsbp := sum_Icc_shift_sub N hf_out hu_out
  have hpow : ∀ i : ℤ, |u (i + 1) - u i| ^ (2 + 1) = f i * (u (i + 1) - u i) := by
    intro i
    simp only [f]
    calc |u (i + 1) - u i| ^ (2 + 1)
        = |u (i + 1) - u i| * |u (i + 1) - u i| ^ 2 := by ring
      _ = |u (i + 1) - u i| * (u (i + 1) - u i) ^ 2 := by rw [sq_abs]
      _ = |u (i + 1) - u i| * (u (i + 1) - u i) * (u (i + 1) - u i) := by ring
  have hjp : jumpPowerSum 2 u = - ∑' i : ℤ, (f i - f (i - 1)) * u i := by
    unfold jumpPowerSum
    simp_rw [hpow]
    exact hsbp
  set M_abs := sSup (Set.range fun i : ℤ => |u i|)
  have hM_nn : 0 ≤ M_abs := maxAbs_nonneg u
  have hstep1 :
      jumpPowerSum 2 u ≤
        M_abs * ∑ i ∈ Finset.Icc (-N) N,
          (|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)| := by
    rw [hjp]
    rw [tsum_eq_sum_Icc N (fun i hi => by rw [hu_out i hi, mul_zero])]
    rw [Finset.mul_sum]
    calc -(∑ i ∈ Finset.Icc (-N) N, (f i - f (i - 1)) * u i)
        ≤ |∑ i ∈ Finset.Icc (-N) N, (f i - f (i - 1)) * u i| := neg_le_abs _
      _ ≤ ∑ i ∈ Finset.Icc (-N) N, |(f i - f (i - 1)) * u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Icc (-N) N,
            M_abs * ((|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hfd : (u (i + 1) - u i) - (u i - u (i - 1)) = forwardDifference u 2 (i - 1) := by
            simp only [forwardDifference]
            have h1 : i - 1 + 1 = i := by ring
            rw [h1]
          have h1 : |f i - f (i - 1)| ≤
              (|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)| := by
            have := abs_mul_abs_sub_le (u (i + 1) - u i) (u i - u (i - 1))
            have hsub : i - 1 + 1 = i := by ring
            simp only [f, hsub]
            rwa [hfd] at this
          have h2 : |u i| ≤ M_abs := abs_le_maxAbs u i
          calc |f i - f (i - 1)| * |u i|
              ≤ ((|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)|) * M_abs :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = M_abs * ((|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)|) := by
                ring
  have hshift_sum :
      ∑ i ∈ Finset.Icc (-N) N,
        (|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)| =
      (∑' L : ℤ, |u (L + (1 : ℕ) + 1) - u (L + (1 : ℕ))| * |forwardDifference u 2 L|) +
      (∑' L : ℤ, |u (L + (0 : ℕ) + 1) - u (L + (0 : ℕ))| * |forwardDifference u 2 L|) := by
    have hL1 :
        ∑' L : ℤ, |u (L + (1 : ℕ) + 1) - u (L + (1 : ℕ))| * |forwardDifference u 2 L| =
        ∑ L ∈ Finset.Icc (-N - 1) (N - 1),
          |u (L + 1 + 1) - u (L + 1)| * |forwardDifference u 2 L| := by
      simp only [Nat.cast_one]
      refine tsum_eq_sum (s := Finset.Icc (-N - 1) (N - 1)) fun L hL => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hL
      rw [forwardDifference_eq_zero_of_outside u B 2 hB L (by omega)]; simp
    have hL0 :
        ∑' L : ℤ, |u (L + (0 : ℕ) + 1) - u (L + (0 : ℕ))| * |forwardDifference u 2 L| =
        ∑ L ∈ Finset.Icc (-N - 1) (N - 1),
          |u (L + 1) - u L| * |forwardDifference u 2 L| := by
      simp only [Nat.cast_zero, add_zero]
      refine tsum_eq_sum (s := Finset.Icc (-N - 1) (N - 1)) fun L hL => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hL
      rw [forwardDifference_eq_zero_of_outside u B 2 hB L (by omega)]; simp
    rw [hL1, hL0, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; omega
    · intro L hL; simp only [Finset.mem_Icc] at hL; exact ⟨L + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i _
      have h1 : i - 1 + 1 = i := by ring
      rw [h1]; ring
  have hloc1 := localization_lower 2 (le_refl 2) u 1 (by omega)
  have hloc0 := localization_lower 2 (le_refl 2) u 0 (by omega)
  norm_num at hloc1 hloc0
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hshift_sum
  have hcomb :
      ∑ i ∈ Finset.Icc (-N) N,
        (|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)| ≤
      8 * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump 2 u i := by
    rw [hshift_sum]; linarith
  calc jumpPowerSum 2 u
      ≤ M_abs * ∑ i ∈ Finset.Icc (-N) N,
          (|u (i + 1) - u i| + |u i - u (i - 1)|) * |forwardDifference u 2 (i - 1)| := hstep1
    _ ≤ M_abs * (8 * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump 2 u i) :=
        mul_le_mul_of_nonneg_left hcomb hM_nn
    _ = 8 * scaledDissipation 2 u := by
        unfold scaledDissipation; simp only [Nat.reduceSub, pow_one]; ring

/-- Hidden-square summation by parts step: shifts one difference order from left to right. -/
lemma forwardDifference_sbp_step (u : ℤ →₀ ℝ) (a b : ℕ) (c : ℤ) :
    ∑' i : ℤ, forwardDifference u (a + 1) i * forwardDifference u b (i + c) =
      - ∑' i : ℤ, forwardDifference u a i * forwardDifference u (b + 1) (i + c - 1) := by
  obtain ⟨B, hB⟩ := exists_support_bound u
  set N : ℤ := (B : ℤ) + (a : ℤ) + (b : ℤ) + |c| + 4
  have hf : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → forwardDifference u b (i + c) = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    exact forwardDifference_eq_zero_of_outside u B b hB (i + c) (by
      rcases le_abs_self c with hc1; rcases neg_le_abs c with hc2; omega)
  have hg : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → forwardDifference u a i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    exact forwardDifference_eq_zero_of_outside u B a hB i (by
      rcases abs_nonneg c with hc0; omega)
  have hs := sum_Icc_shift_sub N hf hg
  have hL : (∑' i : ℤ, forwardDifference u (a + 1) i * forwardDifference u b (i + c)) =
      ∑' i : ℤ, forwardDifference u b (i + c) * (forwardDifference u a (i + 1) - forwardDifference u a i) := by
    congr 1; ext i; simp only [forwardDifference]; ring
  have hR : (∑' i : ℤ, (forwardDifference u b (i + c) - forwardDifference u b (i - 1 + c)) *
      forwardDifference u a i) =
      ∑' i : ℤ, forwardDifference u a i * forwardDifference u (b + 1) (i + c - 1) := by
    congr 1; ext i
    simp only [forwardDifference]
    have h1 : i + c - 1 + 1 = i + c := by ring
    have h2 : i - 1 + c = i + c - 1 := by ring
    rw [h1, h2]; ring
  rw [hL, hs, hR]

/-- Hidden-square identity: `∑' (Δ^m u i)^2 ≤ ∑' L, |Δ u (L + m - 1)| * |Δ^{2m-1} u L|`. -/
lemma hidden_square_le (m : ℕ) (hm : 2 ≤ m) (u : ℤ →₀ ℝ) :
    ∑' i : ℤ, (forwardDifference u m i) ^ 2 ≤
      ∑' L : ℤ, |u (L + ((m - 1 : ℕ) : ℤ) + 1) - u (L + ((m - 1 : ℕ) : ℤ))| *
        |forwardDifference u (2 * m - 1) L| := by
  have hind : ∀ r : ℕ, r < m →
      ∑' i : ℤ, (forwardDifference u m i) ^ 2 =
        (-1 : ℝ) ^ r *
          ∑' i : ℤ, forwardDifference u (m - r) i * forwardDifference u (m + r) (i - (r : ℤ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.add_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero]
      congr 1; ext i; ring
    | succ r ih =>
      intro hr
      rw [ih (by omega)]
      have hmr : m - r = (m - (r + 1)) + 1 := by omega
      have hstep := forwardDifference_sbp_step u (m - (r + 1)) (m + r) (-(r : ℤ))
      have hL : (∑' i : ℤ, forwardDifference u (m - r) i * forwardDifference u (m + r) (i - (r : ℤ))) =
          ∑' i : ℤ, forwardDifference u ((m - (r + 1)) + 1) i * forwardDifference u (m + r) (i + (-(r : ℤ))) := by
        rw [hmr]
        simp_rw [sub_eq_add_neg]
      have hR : (∑' i : ℤ, forwardDifference u (m - (r + 1)) i *
            forwardDifference u (m + r + 1) (i + (-(r : ℤ)) - 1)) =
          ∑' i : ℤ, forwardDifference u (m - (r + 1)) i *
            forwardDifference u (m + (r + 1)) (i - ((r + 1 : ℕ) : ℤ)) := by
        congr 1; ext i
        have h1 : m + r + 1 = m + (r + 1) := by omega
        have h2 : i + (-(r : ℤ)) - 1 = i - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2]
      rw [hL, hstep, hR, pow_succ]
      ring
  have hfinal := hind (m - 1) (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have h2 : m + (m - 1) = 2 * m - 1 := by omega
  rw [h1, h2] at hfinal
  obtain ⟨B, hB⟩ := exists_support_bound u
  set N : ℤ := (B : ℤ) + (2 * m : ℤ) + 4
  have hts1 :
      ∑' i : ℤ, forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.Icc (-N) N,
        forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ)) := by
    refine tsum_eq_sum_Icc N fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rw [forwardDifference_eq_zero_of_outside u B 1 hB i (by omega), zero_mul]
  have hts2 :
      ∑' L : ℤ, |u (L + ((m - 1 : ℕ) : ℤ) + 1) - u (L + ((m - 1 : ℕ) : ℤ))| *
          |forwardDifference u (2 * m - 1) L| =
      ∑ L ∈ Finset.Icc (-N - ((m - 1 : ℕ) : ℤ)) (N - ((m - 1 : ℕ) : ℤ)),
        |u (L + ((m - 1 : ℕ) : ℤ) + 1) - u (L + ((m - 1 : ℕ) : ℤ))| *
          |forwardDifference u (2 * m - 1) L| := by
    refine tsum_eq_sum fun L hL => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hL
    rw [forwardDifference_eq_zero_of_outside u B (2 * m - 1) hB L (by omega)]; simp
  rw [hfinal, hts1, hts2]
  calc (-1 : ℝ) ^ (m - 1) * ∑ i ∈ Finset.Icc (-N) N,
          forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ))
      ≤ |(-1 : ℝ) ^ (m - 1) * ∑ i ∈ Finset.Icc (-N) N,
          forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ))| :=
        le_abs_self _
    _ = |∑ i ∈ Finset.Icc (-N) N,
          forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ))| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ i ∈ Finset.Icc (-N) N,
          |forwardDifference u 1 i * forwardDifference u (2 * m - 1) (i - ((m - 1 : ℕ) : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ L ∈ Finset.Icc (-N - ((m - 1 : ℕ) : ℤ)) (N - ((m - 1 : ℕ) : ℤ)),
          |u (L + ((m - 1 : ℕ) : ℤ) + 1) - u (L + ((m - 1 : ℕ) : ℤ))| *
            |forwardDifference u (2 * m - 1) L| := by
        refine Finset.sum_bij (fun i _ => i - ((m - 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro a _ b _ h; omega
        · intro L hL
          simp only [Finset.mem_Icc] at hL
          exact ⟨L + ((m - 1 : ℕ) : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro i _
          rw [abs_mul]
          have hadd : i - ((m - 1 : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) = i := by ring
          simp only [forwardDifference, hadd]

/-! ## Section 3C: Elementary 1D Power Difference Bound and Discrete Gagliardo–Nirenberg -/

lemma rpow_succ_sub_le {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 0 ≤ q) :
    y ^ (q + 1) - x ^ (q + 1) ≤ (q + 1) * y ^ q * (y - x) := by
  by_cases hxe : x = y
  · subst hxe; simp
  · have hlt : x < y := lt_of_le_of_ne hxy hxe
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : ℝ) ^ (q + 1) = 0 := Real.zero_rpow (by linarith)
      rw [h0, sub_zero, sub_zero, Real.rpow_add (by linarith), Real.rpow_one]
      have hyq : 0 ≤ y ^ q * y := by positivity
      nlinarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hcont : ContinuousOn (fun t : ℝ => t ^ (q + 1)) (Set.Icc x y) := by
        intro t ht
        exact (Real.continuousAt_rpow_const t (q + 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo x y,
          HasDerivAt (fun s : ℝ => s ^ (q + 1)) ((q + 1) * t ^ q) t := by
        intro t ht
        have h := Real.hasDerivAt_rpow_const (x := t) (p := q + 1) (Or.inl (by linarith [ht.1]))
        simpa [add_sub_cancel_right] using h
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
      have hcy : c ^ q ≤ y ^ q := Real.rpow_le_rpow (by linarith [hc.1]) (le_of_lt hc.2) hq
      have hdiff_pos : 0 < y - x := by linarith
      have heq : y ^ (q + 1) - x ^ (q + 1) = ((q + 1) * c ^ q) * (y - x) := by
        rw [hslope]; field_simp [ne_of_gt hdiff_pos]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcy (by linarith)) (le_of_lt hdiff_pos)

lemma abs_rpow_mul_sub_le (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) :
    |(|a| ^ q * a - |b| ^ q * b)| ≤ (q + 1) * (|a| ^ q + |b| ^ q) * |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have ha_eq : a ^ q * a = a ^ (q + 1) := by
      by_cases ha0 : a = 0
      · subst ha0; rw [mul_zero, Real.zero_rpow (by linarith)]
      · rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)), Real.rpow_one]
    have hb_eq : b ^ q * b = b ^ (q + 1) := by
      by_cases hb0 : b = 0
      · subst hb0; rw [mul_zero, Real.zero_rpow (by linarith)]
      · rw [Real.rpow_add (lt_of_le_of_ne hb (Ne.symm hb0)), Real.rpow_one]
    rw [ha_eq, hb_eq]
    rcases le_total a b with hab | hba
    · have hle : a ^ (q + 1) ≤ b ^ (q + 1) := Real.rpow_le_rpow ha hab (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      have h1 := rpow_succ_sub_le ha hab hq
      have hnn : 0 ≤ a ^ q := Real.rpow_nonneg ha q
      have h2 : (q + 1) * b ^ q * (b - a) ≤ (q + 1) * (a ^ q + b ^ q) * (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
      linarith
    · have hle : b ^ (q + 1) ≤ a ^ (q + 1) := Real.rpow_le_rpow hb hba (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have h1 := rpow_succ_sub_le hb hba hq
      have hnn : 0 ≤ b ^ q := Real.rpow_nonneg hb q
      have h2 : (q + 1) * a ^ q * (a - b) ≤ (q + 1) * (a ^ q + b ^ q) * (a - b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
      linarith
  · push Not at hb
    rw [abs_of_nonneg ha, abs_of_neg hb]
    have hnn1 : 0 ≤ a ^ q * a := mul_nonneg (Real.rpow_nonneg ha q) ha
    have hnn2 : 0 ≤ (-b) ^ q * (-b) := mul_nonneg (Real.rpow_nonneg (by linarith) q) (by linarith)
    have heq : a ^ q * a - (-b) ^ q * b = a ^ q * a + (-b) ^ q * (-b) := by ring
    rw [heq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h1 : a ^ q * a + (-b) ^ q * (-b) ≤ (a ^ q + (-b) ^ q) * (a - b) := by
      have haq : 0 ≤ a ^ q := Real.rpow_nonneg ha q
      have hbq : 0 ≤ (-b) ^ q := Real.rpow_nonneg (by linarith) q
      nlinarith
    have hnn3 : 0 ≤ (a ^ q + (-b) ^ q) * (a - b) :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg (by linarith) q)) (by linarith)
    nlinarith
  · push Not at ha
    rw [abs_of_neg ha, abs_of_nonneg hb]
    have hnn1 : 0 ≤ (-a) ^ q * (-a) := mul_nonneg (Real.rpow_nonneg (by linarith) q) (by linarith)
    have hnn2 : 0 ≤ b ^ q * b := mul_nonneg (Real.rpow_nonneg hb q) hb
    have heq : (-a) ^ q * a - b ^ q * b = -((-a) ^ q * (-a) + b ^ q * b) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h1 : (-a) ^ q * (-a) + b ^ q * b ≤ ((-a) ^ q + b ^ q) * (-(a - b)) := by
      have haq : 0 ≤ (-a) ^ q := Real.rpow_nonneg (by linarith) q
      have hbq : 0 ≤ b ^ q := Real.rpow_nonneg hb q
      nlinarith
    have hnn3 : 0 ≤ ((-a) ^ q + b ^ q) * (-(a - b)) :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) q) (Real.rpow_nonneg hb q)) (by linarith)
    nlinarith
  · push Not at ha hb
    have hneg : |(|a| ^ q * a - |b| ^ q * b)| = |(|-a| ^ q * (-a) - |-b| ^ q * (-b))| := by
      rw [abs_neg, abs_neg]
      have : |a| ^ q * (-a) - |b| ^ q * (-b) = -(|a| ^ q * a - |b| ^ q * b) := by ring
      rw [this, abs_neg]
    rw [hneg]
    have ha' : 0 ≤ -a := by linarith
    have hb' : 0 ≤ -b := by linarith
    rw [abs_of_nonneg ha', abs_of_nonneg hb']
    have ha_eq : (-a) ^ q * (-a) = (-a) ^ (q + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hb_eq : (-b) ^ q * (-b) = (-b) ^ (q + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [ha_eq, hb_eq, abs_of_neg ha, abs_of_neg hb]
    rcases le_total (-a) (-b) with hab | hba
    · have hle : (-a) ^ (q + 1) ≤ (-b) ^ (q + 1) := Real.rpow_le_rpow ha' hab (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      have h1 := rpow_succ_sub_le ha' hab hq
      have hnn : 0 ≤ (-a) ^ q := Real.rpow_nonneg ha' q
      have h2 : (q + 1) * (-b) ^ q * (-b - -a) ≤ (q + 1) * ((-a) ^ q + (-b) ^ q) * (a - b) := by
        have : -b - -a = a - b := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
      linarith
    · have hle : (-b) ^ (q + 1) ≤ (-a) ^ (q + 1) := Real.rpow_le_rpow hb' hba (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      have h1 := rpow_succ_sub_le hb' hba hq
      have hnn : 0 ≤ (-b) ^ q := Real.rpow_nonneg hb' q
      have h2 : (q + 1) * (-a) ^ q * (-a - -b) ≤ (q + 1) * ((-a) ^ q + (-b) ^ q) * -(a - b) := by
        have : -a - -b = -(a - b) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
      linarith

/-- Weighted `L^{2m/r}` norm of `Δ^r u` on `ℤ` (for `1 ≤ r ≤ m`), with `r = 0` defined as `maxAbs`. -/
noncomputable def diffNorm (m : ℕ) (u : ℤ →₀ ℝ) : ℕ → ℝ
  | 0 => sSup (Set.range fun i : ℤ => |u i|)
  | r => (∑' i : ℤ, |forwardDifference u r i| ^ ((2 * (m : ℝ)) / (r : ℝ))) ^ ((r : ℝ) / (2 * (m : ℝ)))

lemma diffNorm_nonneg (m : ℕ) (u : ℤ →₀ ℝ) (r : ℕ) : 0 ≤ diffNorm m u r := by
  cases r with
  | zero => exact maxAbs_nonneg u
  | succ r =>
    simp only [diffNorm]
    refine Real.rpow_nonneg ?_ _
    exact tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _

/-- Core interpolation step: `(diffNorm m u r)^2 ≤ (4 * m) * diffNorm m u (r - 1) * diffNorm m u (r + 1)`
    for all `1 ≤ r ≤ m - 1`. -/
lemma diffNorm_interp_step (m : ℕ) (hm : 2 ≤ m) (u : ℤ →₀ ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m - 1) :
    (diffNorm m u r) ^ 2 ≤ (4 * (m : ℝ)) * diffNorm m u (r - 1) * diffNorm m u (r + 1) := by
  obtain ⟨B, hB⟩ := exists_support_bound u
  set N : ℤ := (B : ℤ) + (m : ℤ) + 4
  set p : ℝ := (2 * (m : ℝ)) / (r : ℝ)
  set q : ℝ := p - 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hp_gt2 : 2 < p := by
    simp only [p]
    rw [lt_div_iff₀ hr_pos]
    have : (r : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : r < m)
    linarith
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  -- Summation by parts for f i = |Δ^r u i|^q * Δ^r u i and g i = Δ^{r-1} u i
  set f : ℤ → ℝ := fun i => |forwardDifference u r i| ^ q * forwardDifference u r i
  set g : ℤ → ℝ := fun i => forwardDifference u (r - 1) i
  have hf_out : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → f i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    simp only [f]
    rw [forwardDifference_eq_zero_of_outside u B r hB i (by omega)]
    simp
  have hg_out : ∀ i : ℤ, i ∉ Finset.Icc (-N) N → g i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    exact forwardDifference_eq_zero_of_outside u B (r - 1) hB i (by omega)
  have hfg : ∀ i : ℤ, |forwardDifference u r i| ^ p = f i * (g (i + 1) - g i) := by
    intro i
    have hstep : g (i + 1) - g i = forwardDifference u r i := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this]
      rfl
    rw [hstep]
    simp only [f]
    by_cases h0 : forwardDifference u r i = 0
    · rw [h0, abs_zero, Real.zero_rpow (ne_of_gt hp_pos)]; ring
    · have habs_pos : 0 < |forwardDifference u r i| := abs_pos.mpr h0
      have hpq : p = q + 2 := by simp [q]
      calc |forwardDifference u r i| ^ p
          = |forwardDifference u r i| ^ (q + 2) := by rw [hpq]
        _ = |forwardDifference u r i| ^ q * |forwardDifference u r i| ^ (2 : ℝ) :=
            Real.rpow_add habs_pos q 2
        _ = |forwardDifference u r i| ^ q * (forwardDifference u r i) ^ 2 := by
            rw [Real.rpow_two, sq_abs]
        _ = |forwardDifference u r i| ^ q * forwardDifference u r i * forwardDifference u r i := by ring
  have hsbp : ∑' i : ℤ, |forwardDifference u r i| ^ p = - ∑' i : ℤ, (f i - f (i - 1)) * g i := by
    simp_rw [hfg]
    exact sum_Icc_shift_sub N hf_out hg_out
  set S := Finset.Icc (-N) N
  have hts_r : ∑' i : ℤ, |forwardDifference u r i| ^ p = ∑ i ∈ S, |forwardDifference u r i| ^ p := by
    refine tsum_eq_sum_Icc N fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rw [forwardDifference_eq_zero_of_outside u B r hB i (by omega), abs_zero,
      Real.zero_rpow (ne_of_gt hp_pos)]
  have hmain_bound :
      ∑ i ∈ S, |forwardDifference u r i| ^ p ≤
        (p - 1) * (∑ i ∈ S, |forwardDifference u r i| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i| +
                   ∑ i ∈ S, |forwardDifference u r (i - 1)| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i|) := by
    rw [← hts_r, hsbp, tsum_eq_sum_Icc N (fun i hi => by rw [hg_out i hi, mul_zero])]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    calc -(∑ i ∈ S, (f i - f (i - 1)) * g i)
        ≤ |∑ i ∈ S, (f i - f (i - 1)) * g i| := neg_le_abs _
      _ ≤ ∑ i ∈ S, |(f i - f (i - 1)) * g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, (p - 1) * (|forwardDifference u r i| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i| +
            |forwardDifference u r (i - 1)| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hfd : forwardDifference u r i - forwardDifference u r (i - 1) =
              forwardDifference u (r + 1) (i - 1) := by
            simp only [forwardDifference]
            have h1 : i - 1 + 1 = i := by ring
            rw [h1]
          have h1 := abs_rpow_mul_sub_le q (le_of_lt hq_pos)
            (forwardDifference u r i) (forwardDifference u r (i - 1))
          rw [hfd] at h1
          have hq1 : q + 1 = p - 1 := by simp [q]; ring
          rw [hq1] at h1
          calc |f i - f (i - 1)| * |g i|
              ≤ ((p - 1) * (|forwardDifference u r i| ^ q + |forwardDifference u r (i - 1)| ^ q) *
                  |forwardDifference u (r + 1) (i - 1)|) * |g i| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (p - 1) * (|forwardDifference u r i| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i| +
                  |forwardDifference u r (i - 1)| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i|) := by
                ring
  -- Show each of the two sums is ≤ (diffNorm m u r)^q * diffNorm m u (r - 1) * diffNorm m u (r + 1)!
  set A_r := diffNorm m u r
  set A_prev := diffNorm m u (r - 1)
  set A_next := diffNorm m u (r + 1)
  have hAr_eq : A_r = (∑ i ∈ S, |forwardDifference u r i| ^ p) ^ (1 / p) := by
    have hr_ne : r ≠ 0 := by omega
    cases r with
    | zero => omega
    | succ r' =>
      simp only [A_r, diffNorm]
      have h1p : ((r' + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) = 1 / p := by
        simp only [p]; field_simp
      rw [hts_r, h1p]
  have hAr_pow_p : A_r ^ p = ∑ i ∈ S, |forwardDifference u r i| ^ p := by
    rw [hAr_eq, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
  have hAnext_eq : A_next =
      (∑ i ∈ S, |forwardDifference u (r + 1) (i - 1)| ^ ((2 * (m : ℝ)) / ((r + 1 : ℕ) : ℝ))) ^
        (((r + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) := by
    simp only [A_next, diffNorm]
    congr 1
    have hts_next :
        ∑' i : ℤ, |forwardDifference u (r + 1) i| ^ ((2 * (m : ℝ)) / ((r + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.Icc (-N - 1) (N - 1),
          |forwardDifference u (r + 1) i| ^ ((2 * (m : ℝ)) / ((r + 1 : ℕ) : ℝ)) := by
      refine tsum_eq_sum fun i hi => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      rw [forwardDifference_eq_zero_of_outside u B (r + 1) hB i (by omega), abs_zero,
        Real.zero_rpow (by positivity)]
    rw [hts_next]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [S, Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [S, Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i _; simp
  have hS_shift_r :
      ∑ i ∈ S, |forwardDifference u r (i - 1)| ^ p = ∑ i ∈ S, |forwardDifference u r i| ^ p := by
    have hL : ∑ i ∈ S, |forwardDifference u r (i - 1)| ^ p =
        ∑ i ∈ Finset.Icc (-N - 1) (N - 1), |forwardDifference u r i| ^ p := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [S, Finset.mem_Icc] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨b + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hL, ← hts_r]
    symm
    refine tsum_eq_sum fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rw [forwardDifference_eq_zero_of_outside u B r hB i (by omega), abs_zero,
      Real.zero_rpow (ne_of_gt hp_pos)]
  -- Helper: bound ∑ i ∈ S, |h i|^q * |Δ^{r+1} u (i-1)| * |g i| when ∑ |h i|^p = A_r^p
  have hholder_term : ∀ h : ℤ → ℝ,
      (∑ i ∈ S, |h i| ^ p) = ∑ i ∈ S, |forwardDifference u r i| ^ p →
      ∑ i ∈ S, |h i| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i| ≤
        A_r ^ q * A_prev * A_next := by
    intro h hh_eq
    have hconj1 : Real.HolderConjugate (p / q) (p / 2) := by
      refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
      · rw [one_lt_div hq_pos]; linarith
      · field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]; simp [q]
    have h1 := Real.inner_le_Lp_mul_Lq S
      (fun i => |h i| ^ q)
      (fun i => |forwardDifference u (r + 1) (i - 1)| * |g i|) hconj1
    have hsum_h : (∑ i ∈ S, |(|h i| ^ q)| ^ (p / q)) ^ (1 / (p / q)) = A_r ^ q := by
      have hterm : ∀ i ∈ S, |(|h i| ^ q)| ^ (p / q) = |h i| ^ p := by
        intro i _
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ p (ne_of_gt hq_pos)]
      rw [Finset.sum_congr rfl hterm, hh_eq, ← hAr_pow_p,
        ← Real.rpow_mul (diffNorm_nonneg m u r)]
      congr 1; field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
    have hrew :
        (∑ i ∈ S, |h i| ^ q * |forwardDifference u (r + 1) (i - 1)| * |g i|) =
        ∑ i ∈ S, |h i| ^ q * (|forwardDifference u (r + 1) (i - 1)| * |g i|) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    refine le_trans h1 ?_
    rw [hsum_h, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (diffNorm_nonneg m u r) q)
    -- Now bound (∑ i ∈ S, (|Δ^{r+1} u (i-1)| * |g i|)^(p/2))^(2/p) ≤ A_prev * A_next!
    have hp2_eq : p / 2 = (m : ℝ) / (r : ℝ) := by simp only [p]; ring
    have hinv_p2 : 1 / (p / 2) = (r : ℝ) / (m : ℝ) := by rw [hp2_eq]; field_simp
    by_cases hr_one : r = 1
    · -- Case r = 1: |g i| = |u i| ≤ A_prev = maxAbs, p / 2 = m
      subst hr_one
      have hAp : A_prev = sSup (Set.range fun j : ℤ => |u j|) := rfl
      have hle_sum :
          ∑ i ∈ S, |(|forwardDifference u (1 + 1) (i - 1)| * |g i|)| ^ (p / 2) ≤
          A_prev ^ (p / 2) * ∑ i ∈ S, |forwardDifference u (1 + 1) (i - 1)| ^ (p / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
        have hg_le : |g i| ≤ A_prev := abs_le_maxAbs u i
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) hg_le (by positivity))
          (Real.rpow_nonneg (abs_nonneg _) _)
      calc (∑ i ∈ S, |(|forwardDifference u (1 + 1) (i - 1)| * |g i|)| ^ (p / 2)) ^ (1 / (p / 2))
          ≤ (A_prev ^ (p / 2) * ∑ i ∈ S, |forwardDifference u (1 + 1) (i - 1)| ^ (p / 2)) ^ (1 / (p / 2)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hle_sum (by positivity)
        _ = (A_prev ^ (p / 2)) ^ (1 / (p / 2)) *
              (∑ i ∈ S, |forwardDifference u (1 + 1) (i - 1)| ^ (p / 2)) ^ (1 / (p / 2)) :=
            Real.mul_rpow (Real.rpow_nonneg (diffNorm_nonneg m u 0) _)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        _ = A_prev * A_next := by
            rw [← Real.rpow_mul (diffNorm_nonneg m u 0), mul_one_div_cancel (by positivity), Real.rpow_one]
            congr 1
            rw [hAnext_eq]
            have he1 : p / 2 = 2 * (m : ℝ) / ((1 + 1 : ℕ) : ℝ) := by
              simp only [p]; push_cast; ring
            have he2 : 1 / (p / 2) = ((1 + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) := by
              rw [he1]; field_simp
            rw [he2, he1]
    · -- Case 2 ≤ r ≤ m - 1: second Hölder with exponents 2r/(r+1) and 2r/(r-1)!
      have hr2 : 2 ≤ r := by omega
      set α : ℝ := (2 * (r : ℝ)) / ((r + 1 : ℕ) : ℝ)
      set β : ℝ := (2 * (r : ℝ)) / ((r - 1 : ℕ) : ℝ)
      have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < r - 1)
      have hrp1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hconj2 : Real.HolderConjugate α β := by
        refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
        · simp only [α]; rw [one_lt_div hrp1_pos]
          have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith
        · simp only [α, β]
          have h1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [h1, h2]
          field_simp [ne_of_gt hr_pos]
          ring
      have hrew2 :
          ∑ i ∈ S, |(|forwardDifference u (r + 1) (i - 1)| * |g i|)| ^ (p / 2) =
          ∑ i ∈ S, (|forwardDifference u (r + 1) (i - 1)| ^ (p / 2)) * (|g i| ^ (p / 2)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [hrew2]
      have h2 := Real.inner_le_Lp_mul_Lq S
        (fun i => |forwardDifference u (r + 1) (i - 1)| ^ (p / 2))
        (fun i => |g i| ^ (p / 2)) hconj2
      have hpow_next : ∀ i ∈ S,
          |(|forwardDifference u (r + 1) (i - 1)| ^ (p / 2))| ^ α =
            |forwardDifference u (r + 1) (i - 1)| ^ ((2 * (m : ℝ)) / ((r + 1 : ℕ) : ℝ)) := by
        intro i _
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; simp only [p, α]; field_simp [ne_of_gt hr_pos, ne_of_gt hrp1_pos]
      have hpow_prev : ∀ i ∈ S,
          |(|g i| ^ (p / 2))| ^ β =
            |g i| ^ ((2 * (m : ℝ)) / ((r - 1 : ℕ) : ℝ)) := by
        intro i _
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; simp only [p, β]; field_simp [ne_of_gt hr_pos, ne_of_gt hrm1_pos]
      have hAprev_eq : A_prev =
          (∑ i ∈ S, |g i| ^ ((2 * (m : ℝ)) / ((r - 1 : ℕ) : ℝ))) ^
            (((r - 1 : ℕ) : ℝ) / (2 * (m : ℝ))) := by
        have hrm1_ne : r - 1 ≠ 0 := by omega
        cases hrm1_eq : r - 1 with
        | zero => omega
        | succ r' =>
          simp only [A_prev, g, hrm1_eq, diffNorm]
          congr 1
          refine tsum_eq_sum_Icc N fun i hi => ?_
          simp only [Finset.mem_Icc, not_and_or, not_le] at hi
          have h0 : forwardDifference u (r' + 1) i = 0 := by
            rw [← hrm1_eq]; exact forwardDifference_eq_zero_of_outside u B (r - 1) hB i (by omega)
          rw [h0, abs_zero, Real.zero_rpow (by positivity)]
      calc (∑ i ∈ S, |forwardDifference u (r + 1) (i - 1)| ^ (p / 2) * |g i| ^ (p / 2)) ^ (1 / (p / 2))
          ≤ ((∑ i ∈ S, |(|forwardDifference u (r + 1) (i - 1)| ^ (p / 2))| ^ α) ^ (1 / α) *
             (∑ i ∈ S, |(|g i| ^ (p / 2))| ^ β) ^ (1 / β)) ^ (1 / (p / 2)) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _)) h2 (by positivity)
        _ = ((∑ i ∈ S, |forwardDifference u (r + 1) (i - 1)| ^ ((2 * (m : ℝ)) / ((r + 1 : ℕ) : ℝ))) ^ (1 / α)) ^ (1 / (p / 2)) *
            ((∑ i ∈ S, |g i| ^ ((2 * (m : ℝ)) / ((r - 1 : ℕ) : ℝ))) ^ (1 / β)) ^ (1 / (p / 2)) := by
            rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)]
            rw [Finset.sum_congr rfl hpow_next, Finset.sum_congr rfl hpow_prev]
        _ = A_next * A_prev := by
            rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
                hAnext_eq, hAprev_eq]
            congr 2
            · simp only [α, p]; field_simp [ne_of_gt hr_pos, ne_of_gt hm_pos, ne_of_gt hrp1_pos]
            · simp only [β, p]; field_simp [ne_of_gt hr_pos, ne_of_gt hm_pos, ne_of_gt hrm1_pos]
        _ = A_prev * A_next := mul_comm _ _
  -- Combine both sums!
  have hb1 := hholder_term (fun i => forwardDifference u r i) rfl
  have hb2 := hholder_term (fun i => forwardDifference u r (i - 1)) hS_shift_r
  have hAr_bound : A_r ^ p ≤ (4 * (m : ℝ)) * A_r ^ q * A_prev * A_next := by
    have hp1_le : 2 * (p - 1) ≤ 4 * (m : ℝ) := by
      have : p ≤ 2 * (m : ℝ) := by
        simp only [p]
        rw [div_le_iff₀ hr_pos]
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      linarith
    have hsum_comb : A_r ^ p ≤ (2 * (p - 1)) * (A_r ^ q * A_prev * A_next) := by
      rw [hAr_pow_p]
      have hnn_p1 : 0 ≤ p - 1 := by linarith
      calc ∑ i ∈ S, |forwardDifference u r i| ^ p
          ≤ (p - 1) * (A_r ^ q * A_prev * A_next + A_r ^ q * A_prev * A_next) :=
            le_trans hmain_bound (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hnn_p1)
        _ = (2 * (p - 1)) * (A_r ^ q * A_prev * A_next) := by ring
    have hnn_rhs : 0 ≤ A_r ^ q * A_prev * A_next :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (diffNorm_nonneg m u r) q)
        (diffNorm_nonneg m u (r - 1))) (diffNorm_nonneg m u (r + 1))
    calc A_r ^ p
        ≤ (2 * (p - 1)) * (A_r ^ q * A_prev * A_next) := hsum_comb
      _ ≤ (4 * (m : ℝ)) * (A_r ^ q * A_prev * A_next) :=
          mul_le_mul_of_nonneg_right hp1_le hnn_rhs
      _ = (4 * (m : ℝ)) * A_r ^ q * A_prev * A_next := by ring
  -- Cancel A_r ^ q to get A_r ^ 2 ≤ (4 * m) * A_prev * A_next!
  by_cases hAr0 : A_r = 0
  · rw [hAr0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (mul_nonneg (by positivity) (diffNorm_nonneg m u (r - 1))) (diffNorm_nonneg m u (r + 1))
  · have hAr_pos : 0 < A_r := lt_of_le_of_ne (diffNorm_nonneg m u r) (Ne.symm hAr0)
    have hsplit : A_r ^ p = A_r ^ q * A_r ^ 2 := by
      have hpq : p = q + 2 := by simp [q]
      rw [hpq, Real.rpow_add hAr_pos, Real.rpow_two]
    rw [hsplit] at hAr_bound
    have hArq_pos : 0 < A_r ^ q := Real.rpow_pos_of_pos hAr_pos q
    have hrew : (4 * (m : ℝ)) * A_r ^ q * A_prev * A_next =
        A_r ^ q * ((4 * (m : ℝ)) * A_prev * A_next) := by ring
    rw [hrew] at hAr_bound
    exact le_of_mul_le_mul_left hAr_bound hArq_pos

/-- Algebraic chain lemma with explicit constant `K ^ (m * m * m)` independent of `A`. -/
lemma chain_interp_explicit (A : ℕ → ℝ) (K : ℝ) (hA : ∀ r, 0 ≤ A r) (hK1 : 1 ≤ K)
    (m : ℕ) (hm : 2 ≤ m)
    (hstep : ∀ r, 1 ≤ r → r ≤ m - 1 → A r ^ 2 ≤ K * A (r - 1) * A (r + 1)) :
    A 1 ^ m ≤ K ^ (m * m * m) * A 0 ^ (m - 1) * A m := by
  have hfwd : ∀ r, 1 ≤ r → r ≤ m - 1 → A r ^ (r + 1) ≤ K ^ (r * r) * A 0 * A (r + 1) ^ r := by
    intro r hr1
    induction r with
    | zero => omega
    | succ r ih =>
      intro hrm
      cases r with
      | zero =>
        have h := hstep 1 (le_refl 1) hrm
        simpa using h
      | succ r =>
        have hih := ih (by omega) (by omega)
        have hs : A (r + 2) ^ 2 ≤ K * A (r + 1) * A (r + 3) := hstep (r + 2) (by omega) hrm
        have hpow := pow_le_pow_left₀ (sq_nonneg (A (r + 2))) hs (r + 2)
        have hK_le : K ^ (r + 2 + (r + 1) * (r + 1)) ≤ K ^ ((r + 2) * (r + 2)) :=
          pow_le_pow_right₀ hK1 (by nlinarith)
        have hcomb :
            A (r + 2) ^ (2 * (r + 2)) ≤
              K ^ ((r + 2) * (r + 2)) * A 0 * A (r + 2) ^ (r + 1) * A (r + 3) ^ (r + 2) := by
          calc A (r + 2) ^ (2 * (r + 2))
              = (A (r + 2) ^ 2) ^ (r + 2) := by rw [pow_mul]
            _ ≤ (K * A (r + 1) * A (r + 3)) ^ (r + 2) := hpow
            _ = K ^ (r + 2) * A (r + 1) ^ (r + 2) * A (r + 3) ^ (r + 2) := by ring
            _ ≤ K ^ (r + 2) * (K ^ ((r + 1) * (r + 1)) * A 0 * A (r + 2) ^ (r + 1)) * A (r + 3) ^ (r + 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hih (by positivity)) (pow_nonneg (hA _) _)
            _ = K ^ (r + 2 + (r + 1) * (r + 1)) * (A 0 * A (r + 2) ^ (r + 1) * A (r + 3) ^ (r + 2)) := by
                rw [pow_add]; ring
            _ ≤ K ^ ((r + 2) * (r + 2)) * (A 0 * A (r + 2) ^ (r + 1) * A (r + 3) ^ (r + 2)) :=
                mul_le_mul_of_nonneg_right hK_le
                  (mul_nonneg (mul_nonneg (hA 0) (pow_nonneg (hA _) _)) (pow_nonneg (hA _) _))
            _ = K ^ ((r + 2) * (r + 2)) * A 0 * A (r + 2) ^ (r + 1) * A (r + 3) ^ (r + 2) := by ring
        by_cases h0 : A (r + 2) = 0
        · rw [h0, zero_pow (by omega)]
          exact mul_nonneg (mul_nonneg (by positivity) (hA 0)) (pow_nonneg (hA _) _)
        · have hpos : 0 < A (r + 2) ^ (r + 1) :=
            pow_pos (lt_of_le_of_ne (hA _) (Ne.symm h0)) _
          have hsplit : A (r + 2) ^ (2 * (r + 2)) = A (r + 2) ^ (r + 1) * A (r + 2) ^ (r + 3) := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit] at hcomb
          have hrew : K ^ ((r + 2) * (r + 2)) * A 0 * A (r + 2) ^ (r + 1) * A (r + 3) ^ (r + 2) =
              A (r + 2) ^ (r + 1) * (K ^ ((r + 2) * (r + 2)) * A 0 * A (r + 3) ^ (r + 2)) := by ring
          rw [hrew] at hcomb
          exact le_of_mul_le_mul_left hcomb hpos
  have hbwd : ∀ d : ℕ, d ≤ m - 1 → A (m - d) ^ m ≤ K ^ (m * m * m) * A 0 ^ d * A m ^ (m - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ K ^ (m * m * m) := one_le_pow₀ hK1
      calc A m ^ m = 1 * A m ^ m := (one_mul _).symm
        _ ≤ K ^ (m * m * m) * A m ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg (hA m) m)
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      set r := m - (d + 1)
      have hr1 : 1 ≤ r := by omega
      have hrm : r ≤ m - 1 := by omega
      have hr_succ : r + 1 = m - d := by omega
      have hfr : A r ^ (r + 1) ≤ K ^ (r * r) * A 0 * A (m - d) ^ r := by
        simpa [hr_succ] using hfwd r hr1 hrm
      have hpow1 := pow_le_pow_left₀ (pow_nonneg (hA r) _) hfr m
      have hpow2 := pow_le_pow_left₀ (pow_nonneg (hA (m - d)) _) hih r
      refine le_of_pow_le_pow_left₀ (by omega : r + 1 ≠ 0)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hA 0) _)) (pow_nonneg (hA m) _)) ?_
      have hexp0 : m + d * r = (d + 1) * (r + 1) := by
        have hmd : m = r + (d + 1) := by omega
        nlinarith
      have hexpm : (m - d) * r = r * (r + 1) := by rw [← hr_succ]; ring
      have hexpK : r * r * m + m * m * m * r ≤ m * m * m * (r + 1) := by
        have hrr : r * r ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        have hrrm : r * r * m ≤ m * m * m := Nat.mul_le_mul_right m hrr
        linarith
      have hK_le : K ^ (r * r * m + m * m * m * r) ≤ K ^ (m * m * m * (r + 1)) :=
        pow_le_pow_right₀ hK1 hexpK
      calc (A r ^ m) ^ (r + 1)
          = (A r ^ (r + 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (K ^ (r * r) * A 0 * A (m - d) ^ r) ^ m := hpow1
        _ = K ^ (r * r * m) * A 0 ^ m * (A (m - d) ^ m) ^ r := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r m]
        _ ≤ K ^ (r * r * m) * A 0 ^ m * (K ^ (m * m * m) * A 0 ^ d * A m ^ (m - d)) ^ r :=
            mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (by positivity) (pow_nonneg (hA 0) _))
        _ = K ^ (r * r * m + m * m * m * r) * (A 0 ^ (m + d * r) * A m ^ ((m - d) * r)) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]
            ring
        _ ≤ K ^ (m * m * m * (r + 1)) * (A 0 ^ (m + d * r) * A m ^ ((m - d) * r)) :=
            mul_le_mul_of_nonneg_right hK_le
              (mul_nonneg (pow_nonneg (hA 0) _) (pow_nonneg (hA m) _))
        _ = K ^ (m * m * m * (r + 1)) * (A 0 ^ ((d + 1) * (r + 1)) * A m ^ (r * (r + 1))) := by
            rw [hexp0, hexpm]
        _ = (K ^ (m * m * m) * A 0 ^ (d + 1) * A m ^ r) ^ (r + 1) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            ring
  have hres := hbwd (m - 1) (le_refl _)
  have hsub : m - (m - 1) = 1 := by omega
  rwa [hsub, pow_one] at hres

/-- Full odd-order `k = 2m - 1 ≥ 3` uniform inequality. -/
lemma bound_odd_k (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℤ →₀ ℝ, jumpPowerSum k u ≤ C * scaledDissipation k u := by
  obtain ⟨t, ht⟩ := hodd
  set m := t + 1
  have hm : 2 ≤ m := by omega
  have hk_eq : k = 2 * m - 1 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  set C_gn : ℝ := ((4 * (m : ℝ)) ^ (m * m * m)) ^ 2
  set C_loc : ℝ := (k : ℝ) * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (k - 2)
  refine ⟨C_gn * C_loc, by positivity, fun u => ?_⟩
  have hchain := chain_interp_explicit (diffNorm m u) (4 * (m : ℝ))
    (diffNorm_nonneg m u) hK1 m hm (fun r hr1 hrm => diffNorm_interp_step m hm u r hr1 hrm)
  have h1 := pow_le_pow_left₀ (pow_nonneg (diffNorm_nonneg m u 1) m) hchain 2
  have hA1_pow : ((diffNorm m u 1) ^ m) ^ 2 = jumpPowerSum k u := by
    rw [← pow_mul]
    simp only [diffNorm, Nat.cast_one, div_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have hexp : (1 : ℝ) / (2 * (m : ℝ)) * ((m * 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ne_of_gt hm_pos]
    rw [hexp, Real.rpow_one]
    unfold jumpPowerSum
    congr 1; ext i
    have hk1 : k + 1 = 2 * m := by omega
    rw [hk1]
    have h2m : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [h2m, Real.rpow_natCast]
    simp only [forwardDifference]
  have hAm_sq : (diffNorm m u m) ^ 2 = ∑' i : ℤ, (forwardDifference u m i) ^ 2 := by
    cases hm_eq : m with
    | zero => omega
    | succ m' =>
      simp only [diffNorm]
      have hdiv1 : (2 * ((m' + 1 : ℕ) : ℝ)) / ((m' + 1 : ℕ) : ℝ) = 2 := by
        have hne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hdiv2 : ((m' + 1 : ℕ) : ℝ) / (2 * ((m' + 1 : ℕ) : ℝ)) = 1 / 2 := by
        have hne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [hdiv1, hdiv2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      norm_num
  have hA0_pow : ((diffNorm m u 0) ^ (m - 1)) ^ 2 =
      (sSup (Set.range fun i : ℤ => |u i|)) ^ (k - 1) := by
    rw [← pow_mul]
    have hexp : (m - 1) * 2 = k - 1 := by omega
    rw [hexp]; rfl
  have hsq_le : ∑' i : ℤ, (forwardDifference u m i) ^ 2 ≤
      C_loc * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i := by
    have hhs := hidden_square_le m hm u
    rw [← hk_eq] at hhs
    exact le_trans hhs (localization_lower k hk u (m - 1) (by omega))
  calc jumpPowerSum k u
      = ((diffNorm m u 1) ^ m) ^ 2 := hA1_pow.symm
    _ ≤ (((4 * (m : ℝ)) ^ (m * m * m)) * (diffNorm m u 0) ^ (m - 1) * diffNorm m u m) ^ 2 := h1
    _ = C_gn * ((diffNorm m u 0) ^ (m - 1)) ^ 2 * (diffNorm m u m) ^ 2 := by
        simp only [C_gn]; ring
    _ = C_gn * (sSup (Set.range fun i : ℤ => |u i|)) ^ (k - 1) *
          ∑' i : ℤ, (forwardDifference u m i) ^ 2 := by
        rw [hA0_pow, hAm_sq]
    _ ≤ C_gn * (sSup (Set.range fun i : ℤ => |u i|)) ^ (k - 1) *
          (C_loc * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i) :=
        mul_le_mul_of_nonneg_left hsq_le
          (mul_nonneg (by positivity) (pow_nonneg (maxAbs_nonneg u) _))
    _ = (C_gn * C_loc) * scaledDissipation k u := by
        unfold scaledDissipation; ring

/-! ## Section 4: Even-Order `k ≥ 4` Blow-Up via Pure-Polynomial Euler Splines -/

lemma scaledDissipation_nonneg (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    0 ≤ scaledDissipation k u := by
  unfold scaledDissipation
  refine mul_nonneg (pow_nonneg (maxAbs_nonneg u) _) ?_
  refine tsum_nonneg fun i => ?_
  rw [du_mul_reconstructedJump_eq k (by omega) u i]
  refine Finset.sum_nonneg fun L _ => ?_
  positivity

noncomputable def polyIntegral (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)

lemma polyIntegral_eval_zero (P : Polynomial ℝ) : (polyIntegral P).eval 0 = 0 := by
  unfold polyIntegral
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero j)]

lemma polyIntegral_derivative (P : Polynomial ℝ) : (polyIntegral P).derivative = P := by
  unfold polyIntegral
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      (Polynomial.C (P.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)).derivative =
        Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    intro j _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [← mul_assoc, ← map_mul]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow P).symm

lemma poly_eq_of_deriv_eq_and_eval_zero {P Q : Polynomial ℝ}
    (hd : P.derivative = Q.derivative) (h0 : P.eval 0 = Q.eval 0) : P = Q := by
  have hd0 : (P - Q).derivative = 0 := by rw [Polynomial.derivative_sub, hd, sub_self]
  have hC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
  have hc0 : (P - Q).coeff 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) hC
    simp only [Polynomial.eval_sub, Polynomial.eval_C, h0, sub_self] at hev
    exact hev.symm
  rw [hc0, map_zero] at hC
  exact sub_eq_zero.mp hC

lemma forwardDifference_shift_step (f : ℤ → ℝ) :
    ∀ k L, forwardDifference f (k + 1) L = forwardDifference (fun i => f (i + 1) - f i) k L
  | 0, _ => rfl
  | k + 1, L => by
    change forwardDifference f (k + 1) (L + 1) - forwardDifference f (k + 1) L =
      forwardDifference (fun i => f (i + 1) - f i) k (L + 1) -
        forwardDifference (fun i => f (i + 1) - f i) k L
    rw [forwardDifference_shift_step f k (L + 1), forwardDifference_shift_step f k L]

lemma poly_comp_X_add_C_sub_natDegree_lt (P : Polynomial ℝ) (h : ℝ) (k : ℕ)
    (hdeg : P.natDegree ≤ k) :
    (P.comp (Polynomial.X + Polynomial.C h) - P).natDegree < k ∨
      P.comp (Polynomial.X + Polynomial.C h) - P = 0 := by
  by_cases h0 : P.comp (Polynomial.X + Polynomial.C h) - P = 0
  · exact Or.inr h0
  · left
    suffices hcoeff : ∀ m : ℕ, k ≤ m → (P.comp (Polynomial.X + Polynomial.C h) - P).coeff m = 0 by
      by_contra hge
      push Not at hge
      have hlc : (P.comp (Polynomial.X + Polynomial.C h) - P).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hlc (hcoeff _ hge)
    intro m hm
    have hP : P = ∑ j ∈ Finset.range (k + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      refine Finset.sum_subset (f := fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j)
        (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j hj hnj => ?_
      simp only [Finset.mem_range] at hj hnj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub,
      Polynomial.coeff_C_mul]
    suffices hmon : ((Polynomial.X + Polynomial.C h) ^ j - Polynomial.X ^ j).coeff m = 0 by
      rw [hmon, mul_zero]
    rw [Polynomial.coeff_sub, add_pow, Polynomial.finsetSum_coeff]
    have hterm_deg : ∀ r : ℕ,
        (Polynomial.X ^ r * Polynomial.C h ^ (j - r) * ((j.choose r : ℕ) : Polynomial ℝ)).natDegree ≤ r := by
      intro r
      have h1 : (Polynomial.X ^ r * Polynomial.C h ^ (j - r) * ((j.choose r : ℕ) : Polynomial ℝ)).natDegree ≤
          (Polynomial.X ^ r * Polynomial.C h ^ (j - r)).natDegree +
            (((j.choose r : ℕ) : Polynomial ℝ)).natDegree := Polynomial.natDegree_mul_le
      have h2 : (Polynomial.X ^ r * Polynomial.C h ^ (j - r)).natDegree ≤
          (Polynomial.X ^ r).natDegree + (Polynomial.C h ^ (j - r)).natDegree :=
        Polynomial.natDegree_mul_le
      have h3 : (Polynomial.C h ^ (j - r)).natDegree = 0 := by
        rw [← map_pow, Polynomial.natDegree_C]
      have h4 : (((j.choose r : ℕ) : Polynomial ℝ)).natDegree = 0 := by
        rw [← Polynomial.C_eq_natCast, Polynomial.natDegree_C]
      simp only [Polynomial.natDegree_X_pow] at h2
      omega
    have hsum :
        (∑ r ∈ Finset.range (j + 1),
          (Polynomial.X ^ r * Polynomial.C h ^ (j - r) * ((j.choose r : ℕ) : Polynomial ℝ)).coeff m) =
        (Polynomial.X ^ j).coeff m := by
      by_cases hjm : j = m
      · subst hjm
        rw [Finset.sum_eq_single j]
        · simp [Polynomial.coeff_X_pow]
        · intro r hr hrj
          simp only [Finset.mem_range] at hr
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg r) (by omega))
        · intro hnt; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnt
      · rw [Polynomial.coeff_X_pow, if_neg (Ne.symm hjm)]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_range] at hr
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg r) (by omega))
    rw [hsum, sub_self]

/-- Forward difference of order `k` annihilates every polynomial of degree `< k`. -/
lemma forwardDifference_poly_eq_zero :
    ∀ k : ℕ, 1 ≤ k → ∀ (P : Polynomial ℝ) (a h : ℝ) (L : ℤ), P.natDegree < k →
      forwardDifference (fun i : ℤ => P.eval (a + (i : ℝ) * h)) k L = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ P a h L hdeg
    cases k with
    | zero =>
      have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [hP]
      simp [forwardDifference]
    | succ k =>
      rw [forwardDifference_shift_step]
      set Q := P.comp (Polynomial.X + Polynomial.C h) - P
      have heval : ∀ i : ℤ,
          P.eval (a + ((i + 1 : ℤ) : ℝ) * h) - P.eval (a + (i : ℝ) * h) =
            Q.eval (a + (i : ℝ) * h) := by
        intro i
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
        congr 1; push_cast; ring
      simp_rw [heval]
      rcases poly_comp_X_add_C_sub_natDegree_lt P h (k + 1) (by omega) with hQdeg | hQ0
      · exact ih (by omega) Q a h L hQdeg
      · have hQ0' : Q = 0 := hQ0
        rw [hQ0']
        simp only [Polynomial.eval_zero]
        exact forwardDifference_const 0 (k + 1) L (by omega)

/-- Recursive Euler polynomials `E_n`. -/
noncomputable def eulerPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    let Q := Polynomial.C ((n + 1 : ℕ) : ℝ) * polyIntegral (eulerPoly n)
    Q - Polynomial.C (Q.eval 1 / 2)

lemma eulerPoly_deriv (n : ℕ) :
    (eulerPoly (n + 1)).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * eulerPoly n := by
  simp only [eulerPoly, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_C_mul, polyIntegral_derivative]

lemma eulerPoly_monic_and_deg :
    ∀ n : ℕ, (eulerPoly n).natDegree = n ∧ (eulerPoly n).coeff n = 1 := by
  intro n
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih =>
    have h1 : (eulerPoly (n + 1)).coeff (n + 1) = 1 := by
      have hd := congrArg (fun P => P.coeff n) (eulerPoly_deriv n)
      rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, ih.2, mul_one] at hd
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : (eulerPoly (n + 1)).coeff (n + 1) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hd
      exact (mul_eq_right₀ hne).mp heq
    have h2 : ∀ m : ℕ, n + 1 < m → (eulerPoly (n + 1)).coeff m = 0 := by
      intro m hm
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hd := congrArg (fun P => P.coeff r) (eulerPoly_deriv n)
      rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at hd
      have hr0 : (eulerPoly n).coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hr0, mul_zero] at hd
      have hne : ((r : ℝ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hd).resolve_right hne
    have hdeg_le : (eulerPoly (n + 1)).natDegree ≤ n + 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h2
    have hdeg_ge : n + 1 ≤ (eulerPoly (n + 1)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [h1]; norm_num)
    exact ⟨le_antisymm hdeg_le hdeg_ge, h1⟩

/-- Fundamental functional equation of Euler polynomials: `E_n(x + 1) + E_n(x) = 2 x^n`. -/
lemma eulerPoly_add_shift :
    ∀ n : ℕ, (eulerPoly n).comp (Polynomial.X + 1) + eulerPoly n =
      Polynomial.C 2 * Polynomial.X ^ n := by
  intro n
  induction n with
  | zero =>
    simp only [eulerPoly, Polynomial.one_comp, pow_zero, mul_one]
    ext k; simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C]
    split_ifs <;> norm_num
  | succ n ih =>
    refine poly_eq_of_deriv_eq_and_eval_zero ?_ ?_
    · rw [Polynomial.derivative_add, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero, one_mul,
        eulerPoly_deriv, Polynomial.mul_comp, Polynomial.C_comp, ← mul_add, ih,
        Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
      congr 2; ring
    · simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, zero_add,
        zero_pow (Nat.succ_ne_zero n), mul_zero]
      simp only [eulerPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        polyIntegral_eval_zero, mul_zero]
      ring

/-- Reflection symmetry of Euler polynomials: `E_n(1 - x) = (-1)^n E_n(x)`. -/
lemma eulerPoly_symm :
    ∀ n : ℕ, (eulerPoly n).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * eulerPoly n := by
  intro n
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih =>
    set P := (eulerPoly (n + 1)).comp (1 - Polynomial.X)
    set R := Polynomial.C ((-1 : ℝ) ^ (n + 1)) * eulerPoly (n + 1)
    have hderiv : P.derivative = R.derivative := by
      simp only [P, R]
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub, eulerPoly_deriv, Polynomial.mul_comp, Polynomial.C_comp,
        ih, Polynomial.derivative_C_mul, eulerPoly_deriv]
      rw [pow_succ]
      simp only [map_mul, map_neg, map_one]
      ring
    have hd0 : (P - R).derivative = 0 := by rw [Polynomial.derivative_sub, hderiv, sub_self]
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
    set c := (P - R).coeff 0
    have hev0 : (eulerPoly (n + 1)).eval 1 - (-1 : ℝ) ^ (n + 1) * (eulerPoly (n + 1)).eval 0 = c := by
      have := congrArg (Polynomial.eval 0) hconst
      simpa [P, R, c] using this
    have hev1 : (eulerPoly (n + 1)).eval 0 - (-1 : ℝ) ^ (n + 1) * (eulerPoly (n + 1)).eval 1 = c := by
      have := congrArg (Polynomial.eval 1) hconst
      simpa [P, R, c] using this
    have hc0 : c = 0 := by
      rcases Nat.even_or_odd (n + 1) with hev | hodd
      · rw [Even.neg_one_pow hev] at hev0 hev1; linarith
      · rw [Odd.neg_one_pow hodd] at hev0
        have hadd := congrArg (Polynomial.eval 0) (eulerPoly_add_shift (n + 1))
        simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, zero_add,
          zero_pow (Nat.succ_ne_zero n), mul_zero] at hadd
        linarith
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst

lemma eulerPoly_even_eval_zero (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    (eulerPoly d).eval 0 = 0 := by
  have h1 := congrArg (Polynomial.eval 0) (eulerPoly_add_shift d)
  have h2 := congrArg (Polynomial.eval 0) (eulerPoly_symm d)
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    zero_add, sub_zero, zero_pow (by omega : d ≠ 0), mul_zero, Even.neg_one_pow heven, one_mul] at h1 h2
  linarith

/-- For even `k ≥ 4`, `E_{k-1}` has zero linear coefficient (`coeff 1 = 0`). -/
lemma eulerPoly_pred_coeff_one_eq_zero (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    (eulerPoly (k - 1)).coeff 1 = 0 := by
  have hk2_even : Even (k - 2) := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  have h0 := eulerPoly_even_eval_zero (k - 2) (by omega) hk2_even
  have hstep : k - 1 = (k - 2) + 1 := by omega
  have hd := congrArg (Polynomial.eval 0) (eulerPoly_deriv (k - 2))
  rw [← hstep] at hd
  simp only [Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero] at hd
  have hc : (eulerPoly (k - 1)).derivative.eval 0 = (eulerPoly (k - 1)).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  linarith

/-- Pure-polynomial difference bound for `P = E_{k-1}` near `0`:
    if `|x|, |y| ≤ r ≤ 1`, then `|P(x) - P(y)| ≤ C * r * |x - y|`. -/
lemma poly_sub_le_quad (P : Polynomial ℝ) (h1 : P.coeff 1 = 0) {x y r : ℝ}
    (hr1 : r ≤ 1) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |P.eval x - P.eval y| ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), (j : ℝ) * |P.coeff j|) * r * |x - y| := by
  have hP := Polynomial.as_sum_range_C_mul_X_pow P
  conv_lhs => rw [hP]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  calc |∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j * x ^ j - P.coeff j * y ^ j)|
      ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * x ^ j - P.coeff j * y ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), (j : ℝ) * |P.coeff j| * r * |x - y| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub, abs_mul]
        cases j with
        | zero => simp
        | succ j =>
          cases j with
          | zero => simp [h1]
          | succ j =>
            have hr0 : 0 ≤ r := le_trans (abs_nonneg x) hx
            have hpow_sub : |x ^ (j + 2) - y ^ (j + 2)| ≤ ((j + 2 : ℕ) : ℝ) * r * |x - y| := by
              have hgeom : x ^ (j + 2) - y ^ (j + 2) =
                  (x - y) * ∑ t ∈ Finset.range (j + 2), x ^ t * y ^ (j + 1 - t) := by
                rw [← geom_sum₂_mul x y (j + 2), mul_comm]
                rfl
              rw [hgeom, abs_mul]
              have hsum_le : |∑ t ∈ Finset.range (j + 2), x ^ t * y ^ (j + 1 - t)| ≤
                  ((j + 2 : ℕ) : ℝ) * r := by
                calc |∑ t ∈ Finset.range (j + 2), x ^ t * y ^ (j + 1 - t)|
                    ≤ ∑ t ∈ Finset.range (j + 2), |x ^ t * y ^ (j + 1 - t)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _t ∈ Finset.range (j + 2), r := by
                      refine Finset.sum_le_sum fun t ht => ?_
                      simp only [Finset.mem_range] at ht
                      rw [abs_mul, abs_pow, abs_pow]
                      have h1 : |x| ^ t * |y| ^ (j + 1 - t) ≤ r ^ t * r ^ (j + 1 - t) :=
                        mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx t)
                          (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_nonneg (abs_nonneg y) _)
                          (pow_nonneg hr0 _)
                      rw [← pow_add] at h1
                      have hexp : t + (j + 1 - t) = j + 1 := by omega
                      rw [hexp] at h1
                      have hr_pow : r ^ (j + 1) ≤ r ^ 1 :=
                        pow_le_pow_of_le_one hr0 hr1 (by omega)
                      simpa using le_trans h1 hr_pow
                  _ = ((j + 2 : ℕ) : ℝ) * r := by simp
              calc |x - y| * |∑ t ∈ Finset.range (j + 2), x ^ t * y ^ (j + 1 - t)|
                  ≤ |x - y| * (((j + 2 : ℕ) : ℝ) * r) :=
                    mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
                _ = ((j + 2 : ℕ) : ℝ) * r * |x - y| := by ring
            calc |P.coeff (j + 2)| * |x ^ (j + 2) - y ^ (j + 2)|
                ≤ |P.coeff (j + 2)| * (((j + 2 : ℕ) : ℝ) * r * |x - y|) :=
                  mul_le_mul_of_nonneg_left hpow_sub (abs_nonneg _)
              _ = ((j + 2 : ℕ) : ℝ) * |P.coeff (j + 2)| * r * |x - y| := by ring

/-- Non-constant polynomial takes two distinct values in `(0, 1)`. -/
lemma exists_distinct_eval_in_Ioo (P : Polynomial ℝ) (hdeg : 1 ≤ P.natDegree) :
    ∃ x1 x2 : ℝ, 0 < x1 ∧ x1 < x2 ∧ x2 < 1 ∧ P.eval x1 ≠ P.eval x2 := by
  have hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, P.eval x ≠ P.eval (1 / 2) := by
    by_contra hall
    push Not at hall
    set Q := P - Polynomial.C (P.eval (1 / 2))
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (Q.roots.toFinset : Set ℝ) := by
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne,
          Polynomial.IsRoot, Q, Polynomial.eval_sub, Polynomial.eval_C]
        exact sub_eq_zero.mpr (hall x hx)
      have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
      exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
    have hPeq : P = Polynomial.C (P.eval (1 / 2)) := sub_eq_zero.mp hQ0
    rw [hPeq, Polynomial.natDegree_C] at hdeg
    omega
  obtain ⟨x, hx, hne_val⟩ := hne
  have hx_ne : x ≠ 1 / 2 := fun h => hne_val (by rw [h])
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · exact ⟨x, 1 / 2, hx.1, hlt, by norm_num, hne_val⟩
  · exact ⟨1 / 2, x, by norm_num, hgt, hx.2, hne_val.symm⟩

/-- Alternating Euler-spline test data on `M * L'` cells. -/
noncomputable def eulerSplineData (k L : ℕ) : ℤ →₀ ℝ :=
  let L' : ℕ := L + 2 * k
  let M : ℕ := L' ^ (k + 2)
  Finsupp.onFinset (Finset.Ico (0 : ℤ) ((M * L' : ℕ) : ℤ))
    (fun i =>
      if 0 ≤ i ∧ i < ((M * L' : ℕ) : ℤ) then
        let b : ℕ := i.toNat / L'
        let j : ℕ := i.toNat % L'
        (-1 : ℝ) ^ b * (eulerPoly (k - 1)).eval (((j : ℝ) + 1 / 2) / (L' : ℝ))
      else 0)
    (fun i hi => by
      simp only [Finset.mem_Ico]
      by_contra hnot
      exact hi (if_neg hnot))

lemma eulerSplineData_in (k L b j : ℕ) (_hk : 4 ≤ k)
    (hb : b < (L + 2 * k) ^ (k + 2)) (hj : j < L + 2 * k) :
    eulerSplineData k L ((b * (L + 2 * k) + j : ℕ) : ℤ) =
      (-1 : ℝ) ^ b * (eulerPoly (k - 1)).eval (((j : ℝ) + 1 / 2) / ((L + 2 * k : ℕ) : ℝ)) := by
  set L' : ℕ := L + 2 * k
  set M : ℕ := L' ^ (k + 2)
  have hlt : b * L' + j < M * L' := by
    have h1 : (b + 1) * L' ≤ M * L' := Nat.mul_le_mul_right L' (by omega)
    nlinarith
  have hcond : (0 : ℤ) ≤ ((b * L' + j : ℕ) : ℤ) ∧ ((b * L' + j : ℕ) : ℤ) < ((M * L' : ℕ) : ℤ) :=
    ⟨by positivity, by exact_mod_cast hlt⟩
  simp only [eulerSplineData, Finsupp.onFinset_apply]
  rw [if_pos hcond, Int.toNat_natCast]
  have hdiv : (b * L' + j) / L' = b := by
    rw [mul_comm b L', Nat.mul_add_div (by omega : 0 < L'), Nat.div_eq_of_lt hj, add_zero]
  have hmod : (b * L' + j) % L' = j := by
    rw [mul_comm b L', Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

lemma eulerSplineData_out (k L : ℕ) (i : ℤ)
    (hi : i < 0 ∨ (((L + 2 * k) ^ (k + 2) * (L + 2 * k) : ℕ) : ℤ) ≤ i) :
    eulerSplineData k L i = 0 := by
  simp only [eulerSplineData, Finsupp.onFinset_apply]
  rw [if_neg (by omega)]

lemma eulerPoly_bound_Icc (k : ℕ) (hk : 4 ≤ k) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(eulerPoly (k - 1)).eval x| ≤ (∑ j ∈ Finset.range k, |(eulerPoly (k - 1)).coeff j|) + 1 := by
  set P := eulerPoly (k - 1)
  have hP_deg : P.natDegree = k - 1 := (eulerPoly_monic_and_deg (k - 1)).1
  have hPeq := Polynomial.as_sum_range_C_mul_X_pow P
  have hrng : P.natDegree + 1 = k := by omega
  conv_lhs => rw [hPeq, hrng]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  calc |∑ j ∈ Finset.range k, P.coeff j * x ^ j|
      ≤ ∑ j ∈ Finset.range k, |P.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, |P.coeff j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
        have hxp : x ^ j ≤ 1 := pow_le_one₀ hx0 hx1
        nlinarith [abs_nonneg (P.coeff j)]
    _ ≤ (∑ j ∈ Finset.range k, |P.coeff j|) + 1 := by linarith

lemma eulerSplineData_abs_le (k L : ℕ) (hk : 4 ≤ k) (i : ℤ) :
    |eulerSplineData k L i| ≤ (∑ j ∈ Finset.range k, |(eulerPoly (k - 1)).coeff j|) + 1 := by
  set L' : ℕ := L + 2 * k
  set M : ℕ := L' ^ (k + 2)
  set B_P : ℝ := (∑ j ∈ Finset.range k, |(eulerPoly (k - 1)).coeff j|) + 1
  have hBP_pos : 0 < B_P := by
    have : 0 ≤ ∑ j ∈ Finset.range k, |(eulerPoly (k - 1)).coeff j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  by_cases hin : 0 ≤ i ∧ i < ((M * L' : ℕ) : ℤ)
  · have hi_eq : i = ((i.toNat : ℕ) : ℤ) := by omega
    have hlt : i.toNat < M * L' := by omega
    set b := i.toNat / L'
    set j := i.toNat % L'
    have hj : j < L' := Nat.mod_lt _ (by omega)
    have hb : b < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hbj : b * L' + j = i.toNat := by simpa [b, j, mul_comm] using Nat.div_add_mod i.toNat L'
    rw [hi_eq, ← hbj, eulerSplineData_in k L b j hk hb hj, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
    refine eulerPoly_bound_Icc k hk _ (by positivity) ?_
    rw [div_le_one hL'_pos]
    have : (j : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L')
    linarith
  · have hout : i < 0 ∨ (((L + 2 * k) ^ (k + 2) * (L + 2 * k) : ℕ) : ℤ) ≤ i := by
      simp only [M, L'] at hin; omega
    rw [eulerSplineData_out k L i hout, abs_zero]; exact le_of_lt hBP_pos

lemma eulerSplineData_knot_formula (k L b : ℕ) (hk : 4 ≤ k)
    (hb1 : 1 ≤ b) (hbM : b < (L + 2 * k) ^ (k + 2))
    (t : ℤ) (ht1 : -((L + 2 * k : ℕ) : ℤ) ≤ t) (ht2 : t < ((L + 2 * k : ℕ) : ℤ)) :
    let L' : ℕ := L + 2 * k
    eulerSplineData k L (((b * L' : ℕ) : ℤ) + t) =
      (-1 : ℝ) ^ b *
        ((eulerPoly (k - 1)).eval (((t : ℝ) + 1 / 2) / (L' : ℝ)) -
          if t < 0 then 2 * (((t : ℝ) + 1 / 2) / (L' : ℝ)) ^ (k - 1) else 0) := by
  intro L'
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  by_cases ht0 : t < 0
  · rw [if_pos ht0]
    set j := (t + (L' : ℤ)).toNat
    have hj_lt : j < L' := by omega
    have hidx : ((b * L' : ℕ) : ℤ) + t = (((b - 1) * L' + j : ℕ) : ℤ) := by
      have h1 : b * L' = (b - 1) * L' + L' := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        ring
      have h2 : (j : ℤ) = t + (L' : ℤ) := by omega
      rw [h1]; push_cast; linarith
    rw [hidx, eulerSplineData_in k L (b - 1) j hk (by omega) hj_lt]
    have harg : ((j : ℝ) + 1 / 2) / (L' : ℝ) = (((t : ℝ) + 1 / 2) / (L' : ℝ)) + 1 := by
      have hj_cast : (j : ℝ) = (t : ℝ) + (L' : ℝ) := by exact_mod_cast (by omega : (j : ℤ) = t + (L' : ℤ))
      rw [hj_cast]; field_simp [ne_of_gt hL'_pos]; ring
    rw [harg]
    have hshift := congrArg (Polynomial.eval (((t : ℝ) + 1 / 2) / (L' : ℝ))) (eulerPoly_add_shift (k - 1))
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hshift
    have hneg : (-1 : ℝ) ^ (b - 1) = -((-1 : ℝ) ^ b) := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    rw [hneg]
    have hP1 : (eulerPoly (k - 1)).eval ((((t : ℝ) + 1 / 2) / (L' : ℝ)) + 1) =
        2 * (((t : ℝ) + 1 / 2) / (L' : ℝ)) ^ (k - 1) -
          (eulerPoly (k - 1)).eval (((t : ℝ) + 1 / 2) / (L' : ℝ)) := by linarith
    rw [hP1]; ring
  · rw [if_neg ht0, sub_zero]
    set j := t.toNat
    have hj_lt : j < L' := by omega
    have hidx : ((b * L' : ℕ) : ℤ) + t = ((b * L' + j : ℕ) : ℤ) := by
      have : (j : ℤ) = t := by omega
      push_cast; linarith
    rw [hidx, eulerSplineData_in k L b j hk hbM hj_lt]
    have hj_cast : (j : ℝ) = (t : ℝ) := by exact_mod_cast (by omega : (j : ℤ) = t)
    rw [hj_cast]

lemma eulerSplineData_knot_dk (k L b : ℕ) (hk : 4 ≤ k)
    (hb1 : 1 ≤ b) (hbM : b < (L + 2 * k) ^ (k + 2))
    (t : ℤ) (ht1 : -(k : ℤ) ≤ t) (ht2 : t < 0) :
    let L' : ℕ := L + 2 * k
    |forwardDifference (eulerSplineData k L) k (((b * L' : ℕ) : ℤ) + t)| ≤
      (2 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k - 1)) / (L' : ℝ) ^ (k - 1) := by
  intro L'
  set P := eulerPoly (k - 1)
  have hP_deg : P.natDegree = k - 1 := (eulerPoly_monic_and_deg (k - 1)).1
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  set g1 : ℤ → ℝ := fun s => P.eval (((s : ℝ) + 1 / 2) / (L' : ℝ))
  set g2 : ℤ → ℝ := fun s => if s < 0 then 2 * (((s : ℝ) + 1 / 2) / (L' : ℝ)) ^ (k - 1) else 0
  have hmatch : ∀ j ∈ Finset.range (k + 1),
      eulerSplineData k L ((((b * L' : ℕ) : ℤ) + t) + (j : ℤ)) =
        (-1 : ℝ) ^ b * (g1 (t + (j : ℤ)) - g2 (t + (j : ℤ))) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hassoc : (((b * L' : ℕ) : ℤ) + t) + (j : ℤ) = ((b * L' : ℕ) : ℤ) + (t + (j : ℤ)) := by ring
    rw [hassoc]
    exact eulerSplineData_knot_formula k L b hk hb1 hbM (t + (j : ℤ)) (by omega) (by omega)
  have hfd_eq : forwardDifference (eulerSplineData k L) k (((b * L' : ℕ) : ℤ) + t) =
      (-1 : ℝ) ^ b * (forwardDifference g1 k t - forwardDifference g2 k t) := by
    rw [forwardDifference_eq_sum, forwardDifference_eq_sum, forwardDifference_eq_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmatch j hj]; ring
  have hg1_zero : forwardDifference g1 k t = 0 := by
    have hg1_rew : g1 = fun s : ℤ => P.eval ((1 / (2 * (L' : ℝ))) + (s : ℝ) * (1 / (L' : ℝ))) := by
      ext s; simp only [g1]; congr 1; field_simp [ne_of_gt hL'_pos]; ring
    rw [hg1_rew]
    exact forwardDifference_poly_eq_zero k (by omega) P _ _ t (by omega)
  rw [hfd_eq, hg1_zero, zero_sub, mul_neg, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, forwardDifference_eq_sum]
  calc |∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * g2 (t + (j : ℤ))|
      ≤ ∑ j ∈ Finset.range (k + 1), |((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * g2 (t + (j : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (2 * (((k : ℝ) + 1) / (L' : ℝ)) ^ (k - 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_range] at hj
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [g2]
        split_ifs with hlt
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ (k - 1)
          rw [abs_div, abs_of_pos hL'_pos]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hL'_pos)
          rw [abs_le]
          have hlo : -((k : ℝ)) ≤ ((t + (j : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (by omega : -(k : ℤ) ≤ t + (j : ℤ))
          have hhi : ((t + (j : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by omega : t + (j : ℤ) ≤ (k : ℤ))
          constructor <;> linarith
        · rw [abs_zero]; positivity
    _ = (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ)) * (2 * (((k : ℝ) + 1) / (L' : ℝ)) ^ (k - 1)) := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ k * (2 * (((k : ℝ) + 1) / (L' : ℝ)) ^ (k - 1)) := by
        have : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [this]
    _ = (2 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k - 1)) / (L' : ℝ) ^ (k - 1) := by
        rw [div_pow]; ring

lemma eulerSplineData_knot_du (k L b : ℕ) (hk : 4 ≤ k) (heven : Even k)
    (hb1 : 1 ≤ b) (hbM : b < (L + 2 * k) ^ (k + 2))
    (s : ℤ) (hs1 : -(k : ℤ) ≤ s) (hs2 : s ≤ (k : ℤ)) :
    let L' : ℕ := L + 2 * k
    let C_P : ℝ := ∑ j ∈ Finset.range ((eulerPoly (k - 1)).natDegree + 1),
      (j : ℝ) * |(eulerPoly (k - 1)).coeff j|
    |eulerSplineData k L ((((b * L' : ℕ) : ℤ) + s) + 1) -
      eulerSplineData k L (((b * L' : ℕ) : ℤ) + s)| ≤
      (C_P * ((k : ℝ) + 2) + 4 * ((k : ℝ) + 2) ^ (k - 1)) / (L' : ℝ) ^ 2 := by
  intro L' C_P
  set P := eulerPoly (k - 1)
  have hP_c1 : P.coeff 1 = 0 := eulerPoly_pred_coeff_one_eq_zero k hk heven
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  have hassoc : (((b * L' : ℕ) : ℤ) + s) + 1 = ((b * L' : ℕ) : ℤ) + (s + 1) := by ring
  rw [hassoc, eulerSplineData_knot_formula k L b hk hb1 hbM (s + 1) (by omega) (by omega),
    eulerSplineData_knot_formula k L b hk hb1 hbM s (by omega) (by omega),
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set x := (((s + 1 : ℤ) : ℝ) + 1 / 2) / (L' : ℝ)
  set y := ((s : ℝ) + 1 / 2) / (L' : ℝ)
  set r : ℝ := ((k : ℝ) + 2) / (L' : ℝ)
  have hr_le1 : r ≤ 1 := by
    simp only [r]; rw [div_le_one hL'_pos]
    have : (k : ℝ) + 2 ≤ (L' : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ L')
    linarith
  have hx_le : |x| ≤ r := by
    simp only [x, r]; rw [abs_div, abs_of_pos hL'_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hL'_pos)
    rw [abs_le]
    have h1 : -((k : ℝ)) ≤ (s : ℝ) := by exact_mod_cast hs1
    have h2 : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs2
    push_cast; constructor <;> linarith
  have hy_le : |y| ≤ r := by
    simp only [y, r]; rw [abs_div, abs_of_pos hL'_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hL'_pos)
    rw [abs_le]
    have h1 : -((k : ℝ)) ≤ (s : ℝ) := by exact_mod_cast hs1
    have h2 : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs2
    constructor <;> linarith
  have hxy : |x - y| = 1 / (L' : ℝ) := by
    have : x - y = 1 / (L' : ℝ) := by
      simp only [x, y]; push_cast; field_simp [ne_of_gt hL'_pos]; ring
    rw [this, abs_of_pos (by positivity)]
  have hPsub := poly_sub_le_quad P hP_c1 hr_le1 hx_le hy_le
  rw [hxy] at hPsub
  set t1 : ℝ := if s + 1 < 0 then 2 * x ^ (k - 1) else 0
  set t2 : ℝ := if s < 0 then 2 * y ^ (k - 1) else 0
  have ht1_le : |t1| ≤ 2 * r ^ (k - 1) := by
    simp only [t1]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le _) (by norm_num)
    · rw [abs_zero]; positivity
  have ht2_le : |t2| ≤ 2 * r ^ (k - 1) := by
    simp only [t2]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_le _) (by norm_num)
    · rw [abs_zero]; positivity
  have hrew : (P.eval x - t1) - (P.eval y - t2) = (P.eval x - P.eval y) - (t1 - t2) := by ring
  change |(P.eval x - t1) - (P.eval y - t2)| ≤ _
  rw [hrew]
  have hpow_le : r ^ (k - 1) ≤ ((k : ℝ) + 2) ^ (k - 1) / (L' : ℝ) ^ 2 := by
    simp only [r]; rw [div_pow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hL1 : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (by omega : 1 ≤ L')
    exact pow_le_pow_right₀ hL1 (by omega : 2 ≤ k - 1)
  calc |(P.eval x - P.eval y) - (t1 - t2)|
      ≤ |P.eval x - P.eval y| + |t1 - t2| := abs_sub _ _
    _ ≤ |P.eval x - P.eval y| + (|t1| + |t2|) := add_le_add (le_refl _) (abs_sub _ _)
    _ ≤ C_P * r * (1 / (L' : ℝ)) + (2 * r ^ (k - 1) + 2 * r ^ (k - 1)) := by linarith
    _ ≤ C_P * (((k : ℝ) + 2) / (L' : ℝ)) * (1 / (L' : ℝ)) +
          4 * (((k : ℝ) + 2) ^ (k - 1) / (L' : ℝ) ^ 2) := by linarith
    _ = (C_P * ((k : ℝ) + 2) + 4 * ((k : ℝ) + 2) ^ (k - 1)) / (L' : ℝ) ^ 2 := by ring

/-- Upper bound `scaledDissipation k (eulerSplineData k L) ≤ C_up * (L + 2 * k)`. -/
lemma eulerSplineData_dissipation_upper (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ L : ℕ,
      scaledDissipation k (eulerSplineData k L) ≤ C_up * ((L + 2 * k : ℕ) : ℝ) := by
  set P := eulerPoly (k - 1)
  have hP_deg : P.natDegree = k - 1 := (eulerPoly_monic_and_deg (k - 1)).1
  set B_P : ℝ := (∑ j ∈ Finset.range k, |P.coeff j|) + 1
  have hBP_pos : 0 < B_P := by
    have : 0 ≤ ∑ j ∈ Finset.range k, |P.coeff j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set C_P : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), (j : ℝ) * |P.coeff j|
  have hCP_nn : 0 ≤ C_P := Finset.sum_nonneg fun _ _ => by positivity
  set C_dk : ℝ := 2 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k - 1)
  set C_du : ℝ := C_P * ((k : ℝ) + 2) + 4 * ((k : ℝ) + 2) ^ (k - 1)
  set C_bdry : ℝ := 2 * (k : ℝ) * ((k : ℝ) * (2 * B_P)) * ((2 : ℝ) ^ k * B_P)
  set C_up : ℝ := B_P ^ (k - 1) * ((k : ℝ) * ((k : ℝ) * C_du) * C_dk + C_bdry)
  refine ⟨C_up, by positivity, fun L => ?_⟩
  set L' : ℕ := L + 2 * k
  set M : ℕ := L' ^ (k + 2)
  set u := eulerSplineData k L
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  have hmaxAbs_le : sSup (Set.range fun i : ℤ => |u i|) ≤ B_P := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact eulerSplineData_abs_le k L hk i
  set G : ℤ → ℝ := fun i =>
    (∑ r ∈ Finset.range k, |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))|) * |forwardDifference u k i|
  have hG_nn : ∀ i : ℤ, 0 ≤ G i := fun i =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hG_tsum : ∑' i : ℤ, G i = ∑ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ), G i := by
    refine tsum_eq_sum (s := Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ)) fun i hi => ?_
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
    have hfd0 : forwardDifference u k i = 0 := by
      refine forwardDifference_zero_of_zero_window u k i fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hout : i + (j : ℤ) < 0 ∨ (((L + 2 * k) ^ (k + 2) * (L + 2 * k) : ℕ) : ℤ) ≤ i + (j : ℤ) := by
        simp only [M, L'] at hi; omega
      exact eulerSplineData_out k L (i + (j : ℤ)) hout
    simp [G, hfd0]
  set S_bdry : Finset ℤ :=
    Finset.Ico (-(k : ℤ)) 0 ∪ Finset.Ico (((M * L' : ℕ) : ℤ) - (k : ℤ)) ((M * L' : ℕ) : ℤ)
  set S_knots : Finset ℤ :=
    (Finset.Ico 1 M).biUnion (fun b => Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ))
  have hG_zero_outside : ∀ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ),
      i ∉ S_bdry → i ∉ S_knots → G i = 0 := by
    intro i hi hnb hnk
    simp only [Finset.mem_Ico] at hi
    simp only [S_bdry, Finset.mem_union, Finset.mem_Ico, not_or, not_and_or, not_le, not_lt] at hnb
    have hi0 : 0 ≤ i := by omega
    have hi_top : i < ((M * L' : ℕ) : ℤ) - (k : ℤ) := by omega
    set b := i.toNat / L'
    set j := i.toNat % L'
    have hj_lt : j < L' := Nat.mod_lt _ (by omega)
    have hb_lt : b < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hbj : b * L' + j = i.toNat := by simpa [b, j, mul_comm] using Nat.div_add_mod i.toNat L'
    have hjk : j + k < L' := by
      by_contra hge
      push Not at hge
      by_cases hlast : b + 1 = M
      · have : M * L' ≤ i.toNat + k := by rw [← hlast]; nlinarith
        omega
      · have hb1_lt : b + 1 < M := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hb_lt) hlast
        have hb1_mem : b + 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨Nat.succ_pos b, hb1_lt⟩
        have hi_mem : i ∈ S_knots := by
          refine Finset.mem_biUnion.mpr ⟨b + 1, hb1_mem, Finset.mem_Ico.mpr ?_⟩
          have hi_nat : (i.toNat : ℤ) = i := by omega
          have h1 : (((b + 1) * L' : ℕ) : ℤ) = ((b * L' : ℕ) : ℤ) + (L' : ℤ) := by push_cast; ring
          have hbj_z : ((b * L' : ℕ) : ℤ) + (j : ℤ) = i := by
            rw [← Nat.cast_add, hbj, hi_nat]
          omega
        exact hnk hi_mem
    have hfd0 : forwardDifference u k i = 0 := by
      have hmatch : ∀ s ∈ Finset.range (k + 1),
          u (i + (s : ℤ)) =
            ((-1 : ℝ) ^ b) * P.eval ((1 / (2 * (L' : ℝ))) + ((j + s : ℕ) : ℝ) * (1 / (L' : ℝ))) := by
        intro s hs
        simp only [Finset.mem_range] at hs
        have hidx : i + (s : ℤ) = ((b * L' + (j + s) : ℕ) : ℤ) := by
          have : (i.toNat : ℤ) = i := by omega
          push_cast; linarith
        rw [hidx, eulerSplineData_in k L b (j + s) hk hb_lt (by omega)]
        have hL'_eq : ((L + 2 * k : ℕ) : ℝ) = (L' : ℝ) := rfl
        rw [hL'_eq]
        congr 2; push_cast; field_simp [ne_of_gt hL'_pos]; ring
      rw [forwardDifference_eq_sum]
      have hrew :
          ∑ s ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ (k - s) * (Nat.choose k s : ℝ)) * u (i + (s : ℤ)) =
          (-1 : ℝ) ^ b *
            forwardDifference (fun t : ℤ => P.eval ((1 / (2 * (L' : ℝ))) + (t : ℝ) * (1 / (L' : ℝ)))) k (j : ℤ) := by
        rw [forwardDifference_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hmatch s hs]
        have hcast : (((j : ℤ) + (s : ℤ) : ℤ) : ℝ) = ((j + s : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; ring
      rw [hrew, forwardDifference_poly_eq_zero k (by omega) P _ _ (j : ℤ) (by omega), mul_zero]
    simp [G, hfd0]
  have hsum_union_le : ∀ A B : Finset ℤ, ∑ i ∈ A ∪ B, G i ≤ (∑ i ∈ A, G i) + (∑ i ∈ B, G i) := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := G)
    have hnn : 0 ≤ ∑ i ∈ A ∩ B, G i := Finset.sum_nonneg fun i _ => hG_nn i
    linarith
  have hG_sum_le : ∑ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ), G i ≤
      (∑ i ∈ S_knots, G i) + (∑ i ∈ S_bdry, G i) := by
    have h1 : ∑ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ), G i ≤
        ∑ i ∈ S_knots ∪ S_bdry, G i := by
      have hsub : (Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ)).filter (fun i => i ∈ S_knots ∪ S_bdry) ⊆
          S_knots ∪ S_bdry := fun i hi => (Finset.mem_filter.mp hi).2
      have heq : ∑ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ), G i =
          ∑ i ∈ (Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ)).filter (fun i => i ∈ S_knots ∪ S_bdry), G i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
        simp only [Finset.mem_filter, Finset.mem_union, not_and, not_or] at hni
        exact hG_zero_outside i hi (hni hi).2 (hni hi).1
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hG_nn i)
    exact le_trans h1 (hsum_union_le S_knots S_bdry)
  have hknots_le : ∑ i ∈ S_knots, G i ≤ (k : ℝ) * ((k : ℝ) * C_du) * C_dk * (L' : ℝ) := by
    have hbu : ∀ S : Finset ℕ,
        ∑ i ∈ S.biUnion (fun b => Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ)), G i ≤
        ∑ b ∈ S, ∑ i ∈ Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ), G i := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact le_trans (hsum_union_le _ _) (add_le_add (le_refl _) ih)
    refine le_trans (hbu (Finset.Ico 1 M)) ?_
    have hper_b : ∀ b ∈ Finset.Ico 1 M,
        ∑ i ∈ Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ), G i ≤
          (k : ℝ) * (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1))) := by
      intro b hb
      simp only [Finset.mem_Ico] at hb
      have hcard : (Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ)).card = k := by
        simp [Int.card_Ico]
      calc ∑ i ∈ Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ), G i
          ≤ ∑ _i ∈ Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ),
              (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [Finset.mem_Ico] at hi
            set t := i - ((b * L' : ℕ) : ℤ)
            have hi_eq : i = ((b * L' : ℕ) : ℤ) + t := by omega
            simp only [G]
            have hdk : |forwardDifference u k i| ≤ C_dk / (L' : ℝ) ^ (k - 1) := by
              rw [hi_eq]; exact eulerSplineData_knot_dk k L b hk hb.1 hb.2 t (by omega) (by omega)
            have hdu : ∑ r ∈ Finset.range k, |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))| ≤
                (k : ℝ) * C_du / (L' : ℝ) ^ 2 := by
              calc ∑ r ∈ Finset.range k, |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))|
                  ≤ ∑ _r ∈ Finset.range k, (C_du / (L' : ℝ) ^ 2) := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    simp only [Finset.mem_range] at hr
                    have hidx : i + (r : ℤ) = ((b * L' : ℕ) : ℤ) + (t + (r : ℤ)) := by omega
                    rw [hidx]
                    exact eulerSplineData_knot_du k L b hk heven hb.1 hb.2 (t + (r : ℤ)) (by omega) (by omega)
                _ = (k : ℝ) * C_du / (L' : ℝ) ^ 2 := by
                    simp [Finset.sum_const, Finset.card_range, mul_div_assoc]
            exact mul_le_mul hdu hdk (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1))) := by
            simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    calc ∑ b ∈ Finset.Ico 1 M,
            ∑ i ∈ Finset.Ico (((b * L' : ℕ) : ℤ) - (k : ℤ)) ((b * L' : ℕ) : ℤ), G i
        ≤ ∑ _b ∈ Finset.Ico 1 M,
            ((k : ℝ) * (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1)))) :=
          Finset.sum_le_sum hper_b
      _ = ((M - 1 : ℕ) : ℝ) * ((k : ℝ) * (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1)))) := by
          simp [Finset.sum_const, Nat.card_Ico]
      _ ≤ (M : ℝ) * ((k : ℝ) * (((k : ℝ) * C_du / (L' : ℝ) ^ 2) * (C_dk / (L' : ℝ) ^ (k - 1)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le M 1
      _ = (k : ℝ) * ((k : ℝ) * C_du) * C_dk * (L' : ℝ) := by
          have hM_cast : (M : ℝ) = (L' : ℝ) ^ (k + 2) := by exact_mod_cast rfl
          have hpow : (L' : ℝ) ^ (k + 2) = (L' : ℝ) ^ 2 * (L' : ℝ) ^ (k - 1) * (L' : ℝ) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hM_cast, hpow]
          field_simp [ne_of_gt hL'_pos]
  have hbdry_le : ∑ i ∈ S_bdry, G i ≤ C_bdry := by
    have hpt : ∀ i : ℤ, G i ≤ ((k : ℝ) * (2 * B_P)) * ((2 : ℝ) ^ k * B_P) := by
      intro i
      simp only [G]
      have h1 : ∑ r ∈ Finset.range k, |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))| ≤ (k : ℝ) * (2 * B_P) := by
        calc ∑ r ∈ Finset.range k, |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))|
            ≤ ∑ _r ∈ Finset.range k, (2 * B_P) := by
              refine Finset.sum_le_sum fun r _ => ?_
              calc |u (i + (r : ℤ) + 1) - u (i + (r : ℤ))|
                  ≤ |u (i + (r : ℤ) + 1)| + |u (i + (r : ℤ))| := abs_sub _ _
                _ ≤ B_P + B_P := add_le_add (eulerSplineData_abs_le k L hk _) (eulerSplineData_abs_le k L hk _)
                _ = 2 * B_P := by ring
          _ = (k : ℝ) * (2 * B_P) := by simp
      have h2 : |forwardDifference u k i| ≤ (2 : ℝ) ^ k * B_P := by
        rw [forwardDifference_eq_sum]
        calc |∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * u (i + (j : ℤ))|
            ≤ ∑ j ∈ Finset.range (k + 1), |((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * u (i + (j : ℤ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * B_P := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (eulerSplineData_abs_le k L hk _) (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ k * B_P := by
              rw [← Finset.sum_mul]
              have : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ)) = (2 : ℝ) ^ k := by
                exact_mod_cast Nat.sum_range_choose k
              rw [this]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hcard_le : (S_bdry.card : ℝ) ≤ 2 * (k : ℝ) := by
      have h1 : S_bdry.card ≤
          (Finset.Ico (-(k : ℤ)) 0).card +
          (Finset.Ico (((M * L' : ℕ) : ℤ) - (k : ℤ)) ((M * L' : ℕ) : ℤ)).card :=
        Finset.card_union_le _ _
      have hc1 : (Finset.Ico (-(k : ℤ)) 0).card = k := by simp [Int.card_Ico]
      have hc2 : (Finset.Ico (((M * L' : ℕ) : ℤ) - (k : ℤ)) ((M * L' : ℕ) : ℤ)).card = k := by
        simp [Int.card_Ico]
      have : S_bdry.card ≤ 2 * k := by omega
      exact_mod_cast this
    calc ∑ i ∈ S_bdry, G i
        ≤ ∑ _i ∈ S_bdry, (((k : ℝ) * (2 * B_P)) * ((2 : ℝ) ^ k * B_P)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (S_bdry.card : ℝ) * (((k : ℝ) * (2 * B_P)) * ((2 : ℝ) ^ k * B_P)) := by simp
      _ ≤ (2 * (k : ℝ)) * (((k : ℝ) * (2 * B_P)) * ((2 : ℝ) ^ k * B_P)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_bdry := by simp only [C_bdry]; ring
  have hloc := localization_upper k (by omega) u
  have hsum_up : ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i ≤
      ((k : ℝ) * ((k : ℝ) * C_du) * C_dk + C_bdry) * (L' : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (by omega : 1 ≤ L')
    have hbdry_L' : C_bdry ≤ C_bdry * (L' : ℝ) := by nlinarith [show 0 ≤ C_bdry by positivity]
    calc ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i
        ≤ ∑' i : ℤ, G i := hloc
      _ = ∑ i ∈ Finset.Ico (-(k : ℤ)) ((M * L' : ℕ) : ℤ), G i := hG_tsum
      _ ≤ (∑ i ∈ S_knots, G i) + (∑ i ∈ S_bdry, G i) := hG_sum_le
      _ ≤ (k : ℝ) * ((k : ℝ) * C_du) * C_dk * (L' : ℝ) + C_bdry := add_le_add hknots_le hbdry_le
      _ ≤ ((k : ℝ) * ((k : ℝ) * C_du) * C_dk + C_bdry) * (L' : ℝ) := by linarith
  unfold scaledDissipation
  calc (sSup (Set.range fun i : ℤ => |u i|)) ^ (k - 1) *
          ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i
      ≤ B_P ^ (k - 1) * (((k : ℝ) * ((k : ℝ) * C_du) * C_dk + C_bdry) * (L' : ℝ)) := by
        refine mul_le_mul (pow_le_pow_left₀ (maxAbs_nonneg u) hmaxAbs_le (k - 1)) hsum_up ?_ (by positivity)
        exact tsum_nonneg fun i => by
          rw [du_mul_reconstructedJump_eq k (by omega) u i]
          exact Finset.sum_nonneg fun _ _ => by positivity
    _ = C_up * (L' : ℝ) := by simp only [C_up]; ring

/-- Lower bound `jumpPowerSum k (eulerSplineData k L) ≥ c_lo * (L + 2 * k)^2` and `u ≠ 0` for large `L`. -/
lemma eulerSplineData_jumpPowerSum_lower (k : ℕ) (hk : 4 ≤ k) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      eulerSplineData k L ≠ 0 ∧ c_lo * ((L + 2 * k : ℕ) : ℝ) ^ 2 ≤ jumpPowerSum k (eulerSplineData k L) := by
  set P := eulerPoly (k - 1)
  have hP_deg : P.natDegree = k - 1 := (eulerPoly_monic_and_deg (k - 1)).1
  obtain ⟨x1, x2, hx1_pos, hx12, hx2_lt1, hPne⟩ := exists_distinct_eval_in_Ioo P (by omega)
  set δ : ℝ := |P.eval x2 - P.eval x1|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hPne.symm)
  have hcont : Continuous (fun x : ℝ => P.eval x) := P.continuous
  obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x1)) (δ / 4) (by linarith)
  obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x2)) (δ / 4) (by linarith)
  set ε : ℝ := min ε1 ε2
  have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 / ε)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / (x2 - x1))
  set c_lo : ℝ := (δ / 2) ^ (k + 1)
  refine ⟨c_lo, by positivity, max N1 N2, fun L hL => ?_⟩
  set L' : ℕ := L + 2 * k
  set M : ℕ := L' ^ (k + 2)
  set u := eulerSplineData k L
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  set j1 : ℕ := Nat.floor (x1 * (L' : ℝ))
  set j2 : ℕ := Nat.floor (x2 * (L' : ℝ))
  have hL'_gt_N1 : (N1 : ℝ) ≤ (L' : ℝ) := by
    exact_mod_cast (le_trans (le_max_left N1 N2) (le_trans hL (by omega : L ≤ L')))
  have hL'_gt_N2 : (N2 : ℝ) ≤ (L' : ℝ) := by
    exact_mod_cast (le_trans (le_max_right N1 N2) (le_trans hL (by omega : L ≤ L')))
  have hinv_lt_eps : 1 / (L' : ℝ) < ε := by
    have h2 : 2 / ε < (L' : ℝ) := lt_of_lt_of_le hN1 hL'_gt_N1
    rw [div_lt_iff₀ hL'_pos]
    have := (div_lt_iff₀ hε_pos).mp h2
    linarith
  have hj1_lt_j2 : j1 < j2 := by
    have hgap : 2 < (x2 - x1) * (L' : ℝ) := by
      have h2 : 2 / (x2 - x1) < (L' : ℝ) := lt_of_lt_of_le hN2 hL'_gt_N2
      have h3 := (div_lt_iff₀ (by linarith : 0 < x2 - x1)).mp h2
      linarith
    have h1 : (j1 : ℝ) ≤ x1 * (L' : ℝ) := Nat.floor_le (by positivity)
    have h2 : x2 * (L' : ℝ) - 1 < (j2 : ℝ) := by
      have := Nat.lt_floor_add_one (x2 * (L' : ℝ)); linarith
    have : (j1 : ℝ) < (j2 : ℝ) := by linarith
    exact_mod_cast this
  have hj2_lt_L' : j2 < L' := by
    have : (j2 : ℝ) ≤ x2 * (L' : ℝ) := Nat.floor_le (by nlinarith)
    have : (j2 : ℝ) < (L' : ℝ) := by nlinarith
    exact_mod_cast this
  have hP_diff_ge : δ / 2 ≤
      |P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ))| := by
    have hdist_floor : ∀ (x : ℝ), 0 ≤ x →
        |((Nat.floor (x * (L' : ℝ)) : ℝ) + 1 / 2) / (L' : ℝ) - x| ≤ 1 / (L' : ℝ) := by
      intro x hx
      have hlo : x * (L' : ℝ) - 1 < (Nat.floor (x * (L' : ℝ)) : ℝ) := by
        have := Nat.lt_floor_add_one (x * (L' : ℝ)); linarith
      have hhi : (Nat.floor (x * (L' : ℝ)) : ℝ) ≤ x * (L' : ℝ) := Nat.floor_le (by positivity)
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hL'_pos]
        have : (-(1 / (L' : ℝ)) + x) * (L' : ℝ) = x * (L' : ℝ) - 1 := by
          field_simp [ne_of_gt hL'_pos]; ring
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hL'_pos]
        have : (1 / (L' : ℝ) + x) * (L' : ℝ) = x * (L' : ℝ) + 1 := by
          field_simp [ne_of_gt hL'_pos]; ring
        linarith
    have hd1 : dist (((j1 : ℝ) + 1 / 2) / (L' : ℝ)) x1 < ε1 := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hdist_floor x1 (le_of_lt hx1_pos)) (lt_of_lt_of_le hinv_lt_eps (min_le_left _ _))
    have hd2 : dist (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) x2 < ε2 := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hdist_floor x2 (by linarith)) (lt_of_lt_of_le hinv_lt_eps (min_le_right _ _))
    have h1 := hε1 hd1
    have h2 := hε2 hd2
    rw [Real.dist_eq] at h1 h2
    have h2' : |P.eval x2 - P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ))| < δ / 4 := by
      rwa [abs_sub_comm]
    have htri : |P.eval x2 - P.eval x1| ≤
        |P.eval x2 - P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ))| +
        |P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ))| +
        |P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval x1| := by
      have heq : P.eval x2 - P.eval x1 =
          ((P.eval x2 - P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ))) +
           (P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)))) +
          (P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval x1) := by ring
      calc |P.eval x2 - P.eval x1|
          = |((P.eval x2 - P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ))) +
              (P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)))) +
              (P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval x1)| := by rw [heq]
        _ ≤ |(P.eval x2 - P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ))) +
              (P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)))| +
              |P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval x1| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) (le_refl _)
    linarith
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 : u ((0 * L' + j1 : ℕ) : ℤ) = 0 := by rw [hu0]; rfl
    have h2 : u ((0 * L' + j2 : ℕ) : ℤ) = 0 := by rw [hu0]; rfl
    have hM0 : 0 < (L + 2 * k) ^ (k + 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    rw [eulerSplineData_in k L 0 j1 hk hM0 (by omega), pow_zero, one_mul] at h1
    rw [eulerSplineData_in k L 0 j2 hk hM0 hj2_lt_L', pow_zero, one_mul] at h2
    rw [h1, h2, sub_self, abs_zero] at hP_diff_ge
    linarith
  refine ⟨hu_ne, ?_⟩
  have hblock_lo : ∀ b : ℕ, b < M →
      c_lo / (L' : ℝ) ^ k ≤
        ∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1) := by
    intro b hb
    have htel :
        u ((b * L' + j2 : ℕ) : ℤ) - u ((b * L' + j1 : ℕ) : ℤ) =
        ∑ j ∈ Finset.Ico j1 j2, (u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)) := by
      have hnat : ∀ d : ℕ,
          u ((b * L' + (j1 + d) : ℕ) : ℤ) - u ((b * L' + j1 : ℕ) : ℤ) =
          ∑ j ∈ Finset.Ico j1 (j1 + d), (u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show j1 + (d + 1) = (j1 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih]
          have hstep : ((b * L' + (j1 + d + 1) : ℕ) : ℤ) = ((b * L' + (j1 + d) : ℕ) : ℤ) + 1 := by
            push_cast; ring
          rw [hstep]; ring
      have := hnat (j2 - j1)
      have hj2_eq : j1 + (j2 - j1) = j2 := by omega
      rwa [hj2_eq] at this
    have hsum_ge : δ / 2 ≤
        ∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| := by
      calc δ / 2
          ≤ |P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ))| := hP_diff_ge
        _ = |(-1 : ℝ) ^ b * (P.eval (((j2 : ℝ) + 1 / 2) / (L' : ℝ)) - P.eval (((j1 : ℝ) + 1 / 2) / (L' : ℝ)))| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ = |u ((b * L' + j2 : ℕ) : ℤ) - u ((b * L' + j1 : ℕ) : ℤ)| := by
            rw [eulerSplineData_in k L b j2 hk hb hj2_lt_L',
              eulerSplineData_in k L b j1 hk hb (by omega), mul_sub]
        _ = |∑ j ∈ Finset.Ico j1 j2, (u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ))| := by
            rw [htel]
        _ ≤ ∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
    have hconj : Real.HolderConjugate ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
      · exact_mod_cast (by omega : 1 < k + 1)
      · have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk1_ne, hk_ne]; push_cast; ring
    have hhol := Real.inner_le_Lp_mul_Lq (Finset.Ico j1 j2)
      (fun j => |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)|)
      (fun _ => (1 : ℝ)) hconj
    simp only [mul_one, abs_abs, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Ico, Real.rpow_natCast] at hhol
    have hpow_hol := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ δ / 2) (le_trans hsum_ge hhol) (k + 1)
    have hcard_le : ((j2 - j1 : ℕ) : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (by omega : j2 - j1 ≤ L')
    have hpow_rhs :
        ((∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1)) ^
          (1 / ((k + 1 : ℕ) : ℝ)) *
         ((j2 - j1 : ℕ) : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) / (k : ℝ)))) ^ (k + 1) =
        (∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1)) *
        ((j2 - j1 : ℕ) : ℝ) ^ k := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ))]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      rw [one_div_mul_cancel hk1_ne, Real.rpow_one]
      have hexp : 1 / (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
        field_simp [hk1_ne, hk_ne]
      rw [hexp, Real.rpow_natCast]
    rw [hpow_rhs] at hpow_hol
    have hle_L' :
        (∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1)) *
          ((j2 - j1 : ℕ) : ℝ) ^ k ≤
        (∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1)) *
          (L' : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard_le k)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
    rw [div_le_iff₀ (pow_pos hL'_pos k)]
    exact le_trans hpow_hol hle_L'
  unfold jumpPowerSum
  have hts : ∑' i : ℤ, |u (i + 1) - u i| ^ (k + 1) =
      ∑ i ∈ Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2), |u (i + 1) - u i| ^ (k + 1) := by
    refine tsum_eq_sum (s := Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2)) fun i hi => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    have hout1 : i + 1 < 0 ∨ (((L + 2 * k) ^ (k + 2) * (L + 2 * k) : ℕ) : ℤ) ≤ i + 1 := by
      simp only [M, L'] at hi; omega
    have hout0 : i < 0 ∨ (((L + 2 * k) ^ (k + 2) * (L + 2 * k) : ℕ) : ℤ) ≤ i := by
      simp only [M, L'] at hi; omega
    rw [eulerSplineData_out k L (i + 1) hout1, eulerSplineData_out k L i hout0,
      sub_self, abs_zero, zero_pow (by omega)]
  rw [hts]
  have hsum_blocks :
      ∑ b ∈ Finset.range M,
        ∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1) ≤
      ∑ i ∈ Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2), |u (i + 1) - u i| ^ (k + 1) := by
    rw [← Finset.sum_product']
    set φ : ℕ × ℕ → ℤ := fun p => ((p.1 * L' + p.2 : ℕ) : ℤ)
    have hinj : Set.InjOn φ ((Finset.range M ×ˢ Finset.Ico j1 j2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨b1, j1'⟩ h1 ⟨b2, j2'⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
      simp only [φ] at heq
      have hnat : b1 * L' + j1' = b2 * L' + j2' := by exact_mod_cast heq
      have hdiv1 : (b1 * L' + j1') / L' = b1 := by
        rw [mul_comm b1 L', Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hdiv2 : (b2 * L' + j2') / L' = b2 := by
        rw [mul_comm b2 L', Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hb : b1 = b2 := by rw [← hdiv1, hnat, hdiv2]
      have hj : j1' = j2' := by nlinarith
      exact Prod.ext hb hj
    have hsub : (Finset.range M ×ˢ Finset.Ico j1 j2).image φ ⊆
        Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2) := by
      intro i hi
      obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hbj
      simp only [Finset.mem_Icc, φ]
      have hlt : b * L' + j < M * L' := by
        have : (b + 1) * L' ≤ M * L' := Nat.mul_le_mul_right L' (by omega)
        nlinarith
      have hle : ((b * L' + j : ℕ) : ℤ) ≤ ((M * L' : ℕ) : ℤ) := by exact_mod_cast le_of_lt hlt
      exact ⟨by omega, by omega⟩
    calc ∑ p ∈ Finset.range M ×ˢ Finset.Ico j1 j2, |u (φ p + 1) - u (φ p)| ^ (k + 1)
        = ∑ i ∈ (Finset.range M ×ˢ Finset.Ico j1 j2).image φ, |u (i + 1) - u i| ^ (k + 1) :=
          (Finset.sum_image (f := fun i : ℤ => |u (i + 1) - u i| ^ (k + 1))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ i ∈ Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2), |u (i + 1) - u i| ^ (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (abs_nonneg _) _)
  have hM_eq : (M : ℝ) * (c_lo / (L' : ℝ) ^ k) = c_lo * (L' : ℝ) ^ 2 := by
    have hM_cast : (M : ℝ) = (L' : ℝ) ^ (k + 2) := by exact_mod_cast rfl
    rw [hM_cast, pow_add]
    field_simp [ne_of_gt hL'_pos]
  calc c_lo * (L' : ℝ) ^ 2
      = ∑ _b ∈ Finset.range M, (c_lo / (L' : ℝ) ^ k) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM_eq]
    _ ≤ ∑ b ∈ Finset.range M,
          ∑ j ∈ Finset.Ico j1 j2, |u (((b * L' + j : ℕ) : ℤ) + 1) - u ((b * L' + j : ℕ) : ℤ)| ^ (k + 1) :=
        Finset.sum_le_sum fun b hb => hblock_lo b (Finset.mem_range.mp hb)
    _ ≤ ∑ i ∈ Finset.Icc (-2 : ℤ) (((M * L' : ℕ) : ℤ) + 2), |u (i + 1) - u i| ^ (k + 1) := hsum_blocks

/-- Main blow-up theorem for even `k ≥ 4`: `jumpPowerSum / scaledDissipation → +∞`. -/
lemma even_k_blowup (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ data : ℕ → (ℤ →₀ ℝ),
      Tendsto (fun L : ℕ => jumpPowerSum k (data L) / scaledDissipation k (data L))
        atTop atTop := by
  obtain ⟨C_up, hCup_pos, hup⟩ := eulerSplineData_dissipation_upper k hk heven
  obtain ⟨c_lo, hclo_pos, L0, hlo⟩ := eulerSplineData_jumpPowerSum_lower k hk
  refine ⟨eulerSplineData k, ?_⟩
  have hlim : Tendsto (fun L : ℕ => (c_lo / C_up) * ((L + 2 * k : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun L : ℕ => ((L + 2 * k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (2 * k))
    exact Filter.Tendsto.const_mul_atTop (div_pos hclo_pos hCup_pos) h1
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop L0] with L hL
  obtain ⟨hu_ne, hjp⟩ := hlo L hL
  have hdiss_pos : 0 < scaledDissipation k (eulerSplineData k L) :=
    scaledDissipation_pos_of_ne_zero k (by omega) _ hu_ne
  rw [le_div_iff₀ hdiss_pos]
  calc (c_lo / C_up) * ((L + 2 * k : ℕ) : ℝ) * scaledDissipation k (eulerSplineData k L)
      ≤ (c_lo / C_up) * ((L + 2 * k : ℕ) : ℝ) * (C_up * ((L + 2 * k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hup L) (by positivity)
    _ = c_lo * ((L + 2 * k : ℕ) : ℝ) ^ 2 := by field_simp [ne_of_gt hCup_pos]
    _ ≤ jumpPowerSum k (eulerSplineData k L) := hjp

end ENOTVProof

/-! ## Section 5: Final Theorem Matching `OMA.S_arxiv_2607_19283.main` -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19283.main := by
  refine ⟨?_, fun k hk heven => ENOTVProof.even_k_blowup k hk heven⟩
  intro k hk
  constructor
  · rintro ⟨C, hC, hbound⟩
    by_contra hnot
    push Not at hnot
    have heven : Even k := (Nat.even_or_odd k).resolve_right hnot.2
    have hk4 : 4 ≤ k := by
      obtain ⟨t, ht⟩ := heven
      omega
    obtain ⟨data, htend⟩ := ENOTVProof.even_k_blowup k hk4 heven
    have hev := (Filter.tendsto_atTop.mp htend) (C + 1)
    obtain ⟨L, hL⟩ := hev.exists
    have hratio : OMA.S_arxiv_2607_19283.jumpPowerSum k (data L) /
        OMA.S_arxiv_2607_19283.scaledDissipation k (data L) ≤ C := by
      have hd_nn := ENOTVProof.scaledDissipation_nonneg k hk (data L)
      rcases eq_or_lt_of_le hd_nn with h0 | hpos
      · rw [← h0, div_zero]; exact le_of_lt hC
      · exact (div_le_iff₀ hpos).mpr (hbound (data L))
    linarith
  · rintro (rfl | hodd)
    · exact ⟨8, by norm_num, ENOTVProof.bound_k_eq_two⟩
    · exact ENOTVProof.bound_odd_k k hk hodd
