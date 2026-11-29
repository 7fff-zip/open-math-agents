import OMAStatements.S_mo_250714
import Mathlib

-- Problem: MathOverflow 250714. Disproof in dimension 1: S is a union of balls of radius
-- 2^(-j)/8 around an enumeration of the rationals in [0, 1), so volume S ≤ 1/2. A finite union of
-- closed cubes is closed, so if it contains S it contains (0, 1), and its volume is at least 1.

namespace OMA.P250714

open MeasureTheory

noncomputable def q (j : ℕ) : ℝ := ((Int.fract (Denumerable.ofNat ℚ j) : ℚ) : ℝ)

noncomputable def r (j : ℕ) : ℝ := 1 / 8 / 2 ^ j

noncomputable def S1 : Set ℝ := ⋃ j, Metric.ball (q j) (r j)

noncomputable def e : (Fin 1 → ℝ) → ℝ := fun x => x 0

lemma r_pos (j : ℕ) : 0 < r j := by unfold r; positivity

lemma r_le (j : ℕ) : r j ≤ 1 / 8 := by
  unfold r
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma vol_S1 : volume S1 ≤ ENNReal.ofReal (1 / 2) := by
  calc volume S1 ≤ ∑' j, volume (Metric.ball (q j) (r j)) := measure_iUnion_le _
    _ = ∑' j, ENNReal.ofReal ((1 / 2) / 2 / 2 ^ j) := by
        congr 1; funext j; rw [Real.volume_ball]; congr 1; unfold r; ring
    _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2) / 2 / 2 ^ j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)]
        have := summable_geometric_two' (1 / 2 : ℝ)
        exact this
    _ = ENNReal.ofReal (1 / 2) := by rw [tsum_geometric_two']

lemma S1_bdd : S1 ⊆ Set.Icc (-1) 2 := by
  intro x hx
  simp only [S1, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hx
  obtain ⟨j, hj⟩ := hx
  have h1 := r_le j
  have hq0 : (0 : ℝ) ≤ q j := by unfold q; exact_mod_cast Int.fract_nonneg _
  have hq1 : q j < 1 := by unfold q; exact_mod_cast Int.fract_lt_one _
  rw [abs_lt] at hj
  constructor <;> linarith [hj.1, hj.2]

lemma dense_S1 (F : Set ℝ) (hF : IsClosed F) (hS : S1 ⊆ F) : Set.Ioo 0 1 ⊆ F := by
  intro x hx
  by_contra hxF
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hxF
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (lt_min (by linarith [hx.2] : x < (x + 1) / 2)
    (by linarith : x < x + δ / 2))
  have ht0 : (0 : ℚ) ≤ t := by exact_mod_cast (le_of_lt (lt_trans hx.1 ht1))
  have ht1' : t < 1 := by
    have : (t : ℝ) < 1 := lt_of_lt_of_le ht2 (le_trans (min_le_left _ _) (by linarith [hx.2]))
    exact_mod_cast this
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1'⟩
  obtain ⟨j, hj⟩ : ∃ j, Denumerable.ofNat ℚ j = t := ⟨_, Denumerable.ofNat_encode t⟩
  have hqj : q j = t := by unfold q; rw [hj, hfr]
  have hmem : (t : ℝ) ∈ S1 := by
    simp only [S1, Set.mem_iUnion]
    exact ⟨j, by rw [hqj]; exact Metric.mem_ball_self (r_pos j)⟩
  have hd : (t : ℝ) ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith
    · linarith [min_le_right ((x + 1) / 2) (x + δ / 2)]
  exact hball hd (hS hmem)

end OMA.P250714

open MeasureTheory OMA.P250714 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250714.main) := by
  intro h
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hcont : Continuous e := continuous_apply 0
  have hopen : IsOpen (e ⁻¹' S1) := by
    refine IsOpen.preimage hcont ?_
    exact isOpen_iUnion fun j => Metric.isOpen_ball
  have hbdd : Bornology.IsBounded (e ⁻¹' S1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx => ?_⟩
    have hx' : x 0 ∈ Set.Icc (-1 : ℝ) 2 := S1_bdd hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx'.1], hx'.2⟩
  obtain ⟨K, c, hsub, hvol⟩ := h 1 le_rfl (e ⁻¹' S1) hopen hbdd (1 / 4) (by norm_num)
  set F := ⋃ j, OMA.S_mo_250714.dyadicCube 1 (c j).1 (c j).2 with hFdef
  have hFc : IsClosed F := by
    refine isClosed_iUnion_of_finite fun j => ?_
    exact isClosed_set_pi fun i _ => isClosed_Icc
  have hpre : ∀ A : Set ℝ, volume (e ⁻¹' A) = volume A := fun A =>
    hmp.measure_preimage_equiv A
  -- the slice of F along the line
  have hslice : Set.Ioo (0 : ℝ) 1 ⊆ (fun t : ℝ => (fun _ : Fin 1 => t)) ⁻¹' F := by
    apply dense_S1
    · exact hFc.preimage (continuous_pi fun _ => continuous_id)
    · intro t ht
      exact hsub (show (fun _ : Fin 1 => t) ∈ e ⁻¹' S1 from ht)
  have hsub2 : e ⁻¹' Set.Ioo 0 1 ⊆ F := by
    intro x hx
    have hxe : (fun _ : Fin 1 => e x) = x := by
      funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
    have := hslice hx
    simpa [hxe] using this
  have h1 : (1 : ENNReal) ≤ volume F := by
    calc (1 : ENNReal) = volume (Set.Ioo (0 : ℝ) 1) := by simp
      _ = volume (e ⁻¹' Set.Ioo 0 1) := (hpre _).symm
      _ ≤ volume F := measure_mono hsub2
  have h2 : volume (e ⁻¹' S1) ≤ ENNReal.ofReal (1 / 2) := by rw [hpre]; exact vol_S1
  have h3 : volume F < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) :=
    lt_of_lt_of_le hvol (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h3
  have h4 : (1 : ENNReal) < ENNReal.ofReal (1 / 2 + 1 / 4) := lt_of_le_of_lt h1 h3
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at h4
  norm_num at h4
