import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2

/-!
Two projective points determine an affine chart in which their pencils become
rows and columns. At each bucket point of degree at least D there are at least
9 * D * (D - 1) ordered choices of anchors on different incident planes.
Averaging over the anchor pair leaves a linear number of bucket points.

In the resulting chart each marked point lies on a three-point row and a
three-point column. Deleting the line at infinity removes at most four
points, hence destroys at most four rich lines through each marked point.
The remaining open estimate concerns incidences at these doubly marked cells.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3

open scoped Classical Finset

-- Each star at s supplies three distinct neighbors per plane. Count ordered
-- pairs of neighbors on different planes, then average over the two anchors.
def H1 : Prop :=
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  ∀ c : ℝ, 0 < c → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V W B : Finset (Fin 3 → ℝ), ∀ D : ℕ, N ≤ V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    B ⊆ V → c * V.card ≤ (B.card : ℝ) → c * V.card ≤ (D : ℝ) →
    (∀ s ∈ B, D ≤ (W.filter (fun w => I w s)).card) →
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ ∃ S ⊆ B, η * V.card ≤ (S.card : ℝ) ∧
      ∀ s ∈ S, s ≠ a ∧ s ≠ b ∧
        ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ I w s ∧ I w a ∧ I z s ∧ I z b

-- Use the projective line ab as the line at infinity, with a and b as
-- horizontal and vertical directions. Each discarded direction costs at
-- most one plane through a surviving point.
def H2 : Prop :=
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ V W S : Finset (Fin 3 → ℝ), ∀ D : ℕ,
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (I w)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    S ⊆ V → (∀ s ∈ S, D ≤ (W.filter (fun w => I w s)).card) →
    ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
    (∀ s ∈ S, s ≠ a ∧ s ≠ b ∧
      ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ I w s ∧ I w a ∧ I z s ∧ I z b) →
    ∃ P L T : Finset (ℝ × ℝ), P.card ≤ V.card ∧ V.card ≤ P.card + 4 ∧
      T ⊆ P ∧ T.card = S.card ∧
      (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) ∧
      (∀ y : ℝ, (P.filter (fun p => p.2 = y)).card ≤ 3) ∧
      (∀ l, (P.filter (J l)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (J l)).card = 4) ∧
      ∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3 ∧
        D ≤ (L.filter (fun l => J l p)).card + 4

-- In a grid of row and column degree at most three, count incidences on
-- four-point graphs of affine functions only at cells of full degree in
-- both coordinates.
def H3 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ P L T : Finset (ℝ × ℝ), M ≤ P.card →
    (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) →
    (∀ y : ℝ, (P.filter (fun p => p.2 = y)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    T ⊆ P → (∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∑ p ∈ T, ((L.filter (fun l => J l p)).card : ℝ)) ≤ δ * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R2.H2 := by
  intro hp hchart hgrid ε c _ hc
  obtain ⟨η, hη, N, hp⟩ := hp c hc
  obtain ⟨M, hgrid⟩ := hgrid (η * c / 4) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / c)
  refine ⟨max (max N (M + 4)) K, ?_⟩
  intro V W B D hn hv hi hcap hw hj _ _ hb hB hD _ _ hdeg
  have hN := (le_max_left N (M + 4)).trans ((le_max_left _ K).trans hn)
  obtain ⟨a, ha, b, hb', hab, S, hS, hSc, hanc⟩ :=
    hp V W B D hN hv hi hw hj hb hB hD (fun s hs => (hdeg s hs).1)
  obtain ⟨P, L, T, hPV, hVP, hT, hTc, hx, hy, hfour, hL, hcell⟩ :=
    hchart V W S D hv hi hcap hw hj (hS.trans hb)
      (fun s hs => (hdeg s (hS hs)).1) a ha b hb' hab hanc
  have hM' := (le_max_right N (M + 4)).trans ((le_max_left _ K).trans hn)
  have hM : M ≤ P.card := by omega
  have upper := hgrid P L T hM hx hy hfour hL hT
    (fun p h => ⟨(hcell p h).1, (hcell p h).2.1⟩)
  let d := fun p : ℝ × ℝ => (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card
  change (∑ p ∈ T, (d p : ℝ)) ≤ _ at upper
  have hKn : (K : ℝ) ≤ V.card := by exact_mod_cast (le_max_right (max N (M + 4)) K).trans hn
  have hlarge : 8 < c * V.card := by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp (hK.trans_le hKn)
  have lower : (T.card : ℝ) * (c * V.card / 2) ≤ ∑ p ∈ T, (d p : ℝ) := by
    calc
      _ = ∑ _p ∈ T, (c * V.card / 2) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp'
        have hd : (D : ℝ) ≤ (d p : ℝ) + 4 := by exact_mod_cast (hcell p hp').2.2
        linarith
  rw [hTc] at lower
  have hm := mul_le_mul_of_nonneg_right hSc (show 0 ≤ c * V.card / 2 by positivity)
  have hsize : (P.card : ℝ) ≤ V.card := by exact_mod_cast hPV
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize 2)
    (show 0 ≤ η * c / 4 by positivity)
  have hnpos : 0 < (V.card : ℝ) := pos_of_mul_pos_right (by linarith : 0 < c * V.card) hc.le
  exfalso
  nlinarith only [hm.trans (lower.trans (upper.trans hu)),
    mul_pos (mul_pos hη hc) (sq_pos_of_pos hnpos)]

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3
