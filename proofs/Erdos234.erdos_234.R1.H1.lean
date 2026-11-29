import OMAReductions.R_Erdos234_erdos_234_R1
import Mathlib

-- READY step Erdos234.erdos_234.R1.H1 | PR 74711 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3e234

open Filter Topology

theorem abstract (D : ℕ → ℝ → ℝ) (hmono : ∀ N x y, x ≤ y → D N x ≤ D N y)
    (h1 : ∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
      |D M (q : ℝ) - D N (q : ℝ)| ≤ 1 / (k : ℝ))
    (h2 : ∀ c : NNReal, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      D N ((c : ℝ) + 1 / (m : ℝ)) - D N (max 0 ((c : ℝ) - 1 / (m : ℝ))) ≤ 1 / (k : ℝ)) :
    ∃ f : NNReal → ℝ, Continuous f ∧
      ∀ c : NNReal, Tendsto (fun N => D N (c : ℝ)) atTop (𝓝 (f c)) := by
  have hcauchy : ∀ c : NNReal, CauchySeq (fun N => D N (c : ℝ)) := by
    intro c
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast hk0
      omega
    have hkε : 3 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      linarith
    obtain ⟨m, hm1, N0, hN0⟩ := h2 c k hk1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show (c : ℝ) - 1 / m < c by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show (c : ℝ) < c + 1 / m by linarith)
    have hc0 : (0 : ℝ) ≤ c := c.2
    have hr1nn : (0 : ℚ) ≤ max 0 q1 := le_max_left _ _
    have hq2nn : (0 : ℚ) ≤ q2 := by
      have : (0 : ℝ) ≤ q2 := le_trans hc0 hq2a.le
      exact_mod_cast this
    have hr1R : (((max 0 q1 : ℚ)) : ℝ) = max 0 (q1 : ℝ) := by push_cast; rfl
    have hlo : max 0 ((c : ℝ) - 1 / m) ≤ ((max 0 q1 : ℚ) : ℝ) := by
      rw [hr1R]; exact max_le_max le_rfl hq1a.le
    have hmid1 : ((max 0 q1 : ℚ) : ℝ) ≤ c := by rw [hr1R]; exact max_le hc0 hq1b.le
    obtain ⟨N1, hN1⟩ := h1 (max 0 q1) hr1nn k hk1
    obtain ⟨N2, hN2⟩ := h1 q2 hq2nn k hk1
    refine ⟨max N0 (max N1 N2), fun M hM N hN => ?_⟩
    have hM0 : N0 ≤ M := le_trans (le_max_left _ _) hM
    have hM1 : N1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    have hM2 : N2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
    have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have wN := hN0 N hN0'
    have a1 := abs_le.mp (hN1 M hM1 N hN1')
    have a2 := abs_le.mp (hN2 M hM2 N hN2')
    have mM1 := hmono M _ _ hmid1
    have mM2 := hmono M _ _ hq2a.le
    have mN1 := hmono N _ _ hmid1
    have mN2 := hmono N _ _ hq2a.le
    have mN3 := hmono N _ _ hq2b.le
    have mN4 := hmono N _ _ hlo
    have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have e3 : 3 / (k : ℝ) = 3 * (1 / (k : ℝ)) := by ring
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose F hF using (fun c : NNReal => cauchySeq_tendsto_of_complete (hcauchy c))
  refine ⟨F, ?_, hF⟩
  have hFmono : ∀ a b : NNReal, (a : ℝ) ≤ b → F a ≤ F b := fun a b hab =>
    le_of_tendsto_of_tendsto' (hF a) (hF b) (fun N => hmono N _ _ hab)
  rw [Metric.continuous_iff]
  intro c ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have hkε : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨m, hm1, N0, hN0⟩ := h2 c k hk1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ c := c.2
  let up : NNReal := ⟨(c : ℝ) + 1 / m, by positivity⟩
  let lo : NNReal := ⟨max 0 ((c : ℝ) - 1 / m), le_max_left _ _⟩
  have hwin : F up - F lo ≤ 1 / (k : ℝ) :=
    le_of_tendsto ((hF up).sub (hF lo)) (eventually_atTop.mpr ⟨N0, hN0⟩)
  refine ⟨1 / (m : ℝ), hinv, fun a ha => ?_⟩
  rw [NNReal.dist_eq] at ha
  rw [Real.dist_eq]
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hab := abs_lt.mp ha
  have l1 : F lo ≤ F a := hFmono lo a (max_le ha0 (by linarith))
  have l2 : F a ≤ F up := hFmono a up (show (a : ℝ) ≤ (c : ℝ) + 1 / m by linarith)
  have l3 : F lo ≤ F c := hFmono lo c (max_le hc0 (by linarith))
  have l4 : F c ≤ F up := hFmono c up (show (c : ℝ) ≤ (c : ℝ) + 1 / m by linarith)
  rw [abs_lt]
  constructor <;> linarith

end LB3e234

namespace LB3e234b

open Filter Topology

lemma ncard_Iio_eq (b : ℕ) : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  have h : ((Set.univ : Set ℕ) ∩ Set.Iio b) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext y
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

lemma ncard_S_eq (g : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    (({n : ℕ | g n < x} ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n => g n < x)).card := by
  have h : (({n : ℕ | g n < x} ∩ Set.univ) ∩ Set.Iio N) =
      (((Finset.range N).filter (fun n => g n < x) : Finset ℕ) : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, and_true, Set.mem_Iio,
      Finset.coe_filter, Finset.mem_range]
    tauto
  rw [h, Set.ncard_coe_finset]

theorem density_of (g : ℕ → ℝ) (x l : ℝ)
    (h : Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => g n < x)).card : ℝ) / (N : ℝ))
      atTop (𝓝 l)) : Set.HasDensity {n : ℕ | g n < x} l := by
  unfold Set.HasDensity
  refine h.congr (fun N => ?_)
  simp only [Set.partialDensity]
  rw [ncard_S_eq, ncard_Iio_eq]

end LB3e234b

open Filter Topology

theorem OMA.solution : OMA.R_Erdos234_erdos_234_R1.H1 := by
  rintro ⟨h1, h2⟩
  obtain ⟨f, hf, hlim⟩ := LB3e234.abstract
    (fun N x => (((Finset.range N).filter
      (fun n : ℕ => (primeGap n : ℝ) / Real.log (n : ℝ) < x)).card : ℝ) / (N : ℝ))
    (fun N x y hxy => by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card (fun n hn => by
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, lt_of_lt_of_le hn.2 hxy⟩))
    h1 h2
  exact ⟨f, hf, fun c => LB3e234b.density_of _ (c : ℝ) (f c) (hlim c)⟩
