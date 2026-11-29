import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R2
import Mathlib

/-!
# Extending a 4-AP-free set by a shifted extremal set

Step H3 of reduction R1.H2.R1.H1.R2.H1.R3.H2.R2 of Erdős 142 (reduction by @DPS0340): for all
large L, every 4-AP-free X ⊆ [1, L] lies in a 4-AP-free Z ⊆ [1, 4L] with
r_4(L) + |X| ≤ |Z| and 4L < |Z|^2.

Proof. Let A ⊆ [1, L] be 4-AP-free with |A| = r_4(L) and Z = X ∪ (A + 3L). A four-term
progression in Z that starts in X cannot jump over the gap (L, 3L] (its step would exceed 2L
and the next term would exceed 4L), so it stays in X; one that starts in A + 3L stays there.
So Z is 4-AP-free and |Z| = |X| + r_4(L). For the last inequality, r_4(L) is at least Mathlib's
rothNumberNat L (`roth_le_r`), which is at least L exp(-4 √(log L)) by Behrend's construction
(`Behrend.roth_lower_bound`, by Yaël Dillies and Bhavik Mehta); for L ≥ exp 81 this gives
|Z|^2 ≥ L exp 9 > 4L (`big`).

The lemmas apFree_iff and exists_maximizer are copied from reduction R3 of Erdős 142
(credit @mucoucah).
-/

namespace OMAExtend4

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

/-- Mathlib's Roth number of {0, ..., N - 1} is at most r_k(N) for k ≥ 3: shift an extremal
set by one; a k-term progression contains a three-term one. -/
theorem roth_le_r (k : ℕ) (hk : 3 ≤ k) (N : ℕ) : rothNumberNat N ≤ r k N := by
  classical
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  obtain ⟨A, hA, hAfree, hAcard⟩ := exists_maximizer (k := k) (by omega) N
  rw [hAcard]
  by_contra hlt
  push Not at hlt
  -- the shifted set is a competitor of larger size
  have hS : t.image (fun x => x + 1) ⊆ Finset.Icc 1 N := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have h := Finset.mem_range.mp (ht hx)
    rw [Finset.mem_Icc]
    omega
  have hf : ((t.image (fun x => x + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ) := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have hmem : ∀ i < k, ∃ x ∈ t, x + 1 = a + i * d := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe, Finset.mem_image] at h
      exact h
    obtain ⟨x, hx, ex⟩ := hmem 0 (by omega)
    obtain ⟨y, hy, ey⟩ := hmem 1 (by omega)
    obtain ⟨z, hz, ez⟩ := hmem 2 (by omega)
    have hxy := hfree (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz)
      (by omega)
    omega
  have hle : (t.image (fun x => x + 1)).card ≤ r k N := by
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨_, hS, hf, rfl⟩
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.add_right_cancel hxy), hcard,
    hAcard] at hle
  omega

/-- For L ≥ exp 81, Behrend's bound gives 4 L < ρ^2 for any ρ ≥ rothNumberNat L. -/
theorem big (L ρ : ℕ) (hL : Real.exp 81 ≤ (L : ℝ)) (hρ : rothNumberNat L ≤ ρ) :
    4 * L < ρ ^ 2 := by
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(Real.log (L : ℝ)) := ⟨_, rfl⟩
  have hlog : (81 : ℝ) ≤ Real.log (L : ℝ) := (Real.le_log_iff_exp_le hLpos).mpr hL
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hss : s * s = Real.log (L : ℝ) := by
    rw [hs]
    exact Real.mul_self_sqrt (by linarith)
  have hs9 : 9 ≤ s := by nlinarith
  have hb : (L : ℝ) * Real.exp (-4 * s) ≤ (rothNumberNat L : ℝ) := by
    rw [hs]
    exact Behrend.roth_lower_bound
  have hρR : (rothNumberNat L : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have h0 : (L : ℝ) * Real.exp (-4 * s) ≤ (ρ : ℝ) := le_trans hb hρR
  have hpos : 0 ≤ (L : ℝ) * Real.exp (-4 * s) := by positivity
  have hsq : ((L : ℝ) * Real.exp (-4 * s)) ^ 2 ≤ (ρ : ℝ) ^ 2 := pow_le_pow_left₀ hpos h0 2
  have hexp : Real.exp 9 ≤ (L : ℝ) * (Real.exp (-4 * s) * Real.exp (-4 * s)) := by
    have hLe : (L : ℝ) = Real.exp (s * s) := by
      rw [hss]
      exact (Real.exp_log hLpos).symm
    rw [hLe, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h10 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  have hfin : (4 : ℝ) * L < (ρ : ℝ) ^ 2 := by
    have e : ((L : ℝ) * Real.exp (-4 * s)) ^ 2
        = (L : ℝ) * ((L : ℝ) * (Real.exp (-4 * s) * Real.exp (-4 * s))) := by ring
    rw [e] at hsq
    have h1 : (L : ℝ) * Real.exp 9
        ≤ (L : ℝ) * ((L : ℝ) * (Real.exp (-4 * s) * Real.exp (-4 * s))) :=
      mul_le_mul_of_nonneg_left hexp hLpos.le
    nlinarith
  exact_mod_cast hfin

/-- Extend a 4-AP-free X ⊆ [1, L] by an extremal 4-AP-free set shifted into (3L, 4L]. -/
theorem extend (L : ℕ) (hL : Real.exp 81 ≤ (L : ℝ)) (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 L)
    (hXf : (X : Set ℕ).IsAPOfLengthFree (4 : ℕ)) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧
      r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2 := by
  classical
  obtain ⟨A, hA, hAf, hAcard⟩ := exists_maximizer (k := 4) (by norm_num) L
  have hXb : ∀ x ∈ X, 1 ≤ x ∧ x ≤ L := fun x hx => Finset.mem_Icc.mp (hX hx)
  have hAb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ L := fun x hx => Finset.mem_Icc.mp (hA hx)
  have hXno := (apFree_iff (by norm_num : 1 < 4)).mp hXf
  have hAno := (apFree_iff (by norm_num : 1 < 4)).mp hAf
  have hdisj : Disjoint X (A.image (fun y => y + 3 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx'
    obtain ⟨y, hy, e⟩ := hx'
    have h1 := hXb x hx
    have h2 := hAb y hy
    omega
  have hcard : (X ∪ A.image (fun y => y + 3 * L)).card = X.card + A.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y hxy => Nat.add_right_cancel hxy)]
  refine ⟨X ∪ A.image (fun y => y + 3 * L), Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with h | h
    · have h1 := hXb z h
      omega
    · rw [Finset.mem_image] at h
      obtain ⟨y, hy, e⟩ := h
      have h2 := hAb y hy
      omega
  · rw [apFree_iff (by norm_num : 1 < 4)]
    rintro ⟨a, d, hd, hterms⟩
    have hcase : ∀ i < 4, (a + i * d ∈ X ∧ a + i * d ≤ L) ∨
        (a + i * d - 3 * L ∈ A ∧ 3 * L + 1 ≤ a + i * d ∧ a + i * d ≤ 4 * L) := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe] at h
      rcases Finset.mem_union.mp h with h | h
      · exact Or.inl ⟨h, (hXb _ h).2⟩
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, e⟩ := h
        have h2 := hAb y hy
        refine Or.inr ⟨?_, by omega, by omega⟩
        rw [show a + i * d - 3 * L = y by omega]
        exact hy
    have c0 := hcase 0 (by norm_num)
    have c1 := hcase 1 (by norm_num)
    have c2 := hcase 2 (by norm_num)
    have c3 := hcase 3 (by norm_num)
    rcases c0 with ⟨x0, l0⟩ | ⟨y0, m0, u0⟩
    · -- first term in X: all terms are in X
      have l1 : a + 1 * d ≤ L := by
        rcases c1 with ⟨_, l⟩ | ⟨_, m, _⟩
        · exact l
        · rcases c2 with ⟨_, l2⟩ | ⟨_, m2, u2⟩ <;> omega
      have l2 : a + 2 * d ≤ L := by
        rcases c2 with ⟨_, l⟩ | ⟨_, m, _⟩
        · exact l
        · omega
      have l3 : a + 3 * d ≤ L := by
        rcases c3 with ⟨_, l⟩ | ⟨_, m, _⟩
        · exact l
        · omega
      apply hXno
      refine ⟨a, d, hd, fun i hi => ?_⟩
      have hi' := hcase i hi
      have hbound : a + i * d ≤ L := by
        interval_cases i <;> omega
      rcases hi' with ⟨x, _⟩ | ⟨_, m, _⟩
      · exact Finset.mem_coe.mpr x
      · omega
    · -- first term in the shifted copy: all terms are
      apply hAno
      refine ⟨a - 3 * L, d, hd, fun i hi => ?_⟩
      have hi' := hcase i hi
      have hbig : 3 * L + 1 ≤ a + i * d := by
        have h0 : 0 ≤ i * d := Nat.zero_le _
        omega
      rcases hi' with ⟨_, l⟩ | ⟨y, _, _⟩
      · omega
      · rw [show a - 3 * L + i * d = a + i * d - 3 * L by omega]
        exact Finset.mem_coe.mpr y
  · rw [hcard, hAcard]
    omega
  · have hρ : rothNumberNat L ≤ (X ∪ A.image (fun y => y + 3 * L)).card := by
      have h1 := roth_le_r 4 (by norm_num) L
      rw [hcard]
      omega
    exact big L _ hL hρ

end OMAExtend4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R2.H3 := by
  have hev : ∀ᶠ L : ℕ in Filter.atTop, Real.exp 81 ≤ (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈Real.exp 81⌉₊] with L hL
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  filter_upwards [hev] with L hL X hX hXf
  exact OMAExtend4.extend L hL X hX hXf
