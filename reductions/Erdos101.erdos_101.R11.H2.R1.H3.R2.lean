import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1

/-! Pin two pencils of four-point lines and use them as the two coordinate
directions of an affine chart. This reduces sparsity to a question about
points with three occupied positions in both their row and their column. -/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2

open scoped Classical

/- Count ordered pairs of anchors on different four-point lines through a bucket
point. A point of degree d supplies 9d(d-1) such pairs since its incident
quadruples are disjoint off the point. Averaging pins two anchors at once. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)) (W : Finset ℂ) (D : ℕ),
      N ≤ Z.card → W ⊆ Z →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0)) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
      c * (Z.card : ℝ) ^ 2 ≤ (W.card : ℝ) * D →
      (∀ z ∈ W, D ≤ (Q.filter (fun F => z ∈ F)).card) →
      ∃ p ∈ Z, ∃ q ∈ Z, ∃ S : Finset ℂ, S ⊆ W ∧ δ * (Z.card : ℝ) ≤ S.card ∧
        ∀ z ∈ S, ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0 ∧
          (∃ F ∈ Q, p ∈ F ∧ z ∈ F) ∧ (∃ G ∈ Q, q ∈ G ∧ z ∈ G)

/- Change projective chart using pq as the line at infinity and the two anchors
as coordinate directions. At most four source points disappear. For each
surviving point they spoil at most four incident quadruples, one per lost
point. The pinned lines through each marked point retain exactly three points. -/
def H2 : Prop :=
  ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)) (p q : ℂ) (S : Finset ℂ) (D : ℕ),
    p ∈ Z → q ∈ Z → p ≠ q → S ⊆ Z →
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0)) →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
    (∀ z ∈ S, ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0 ∧
      (∃ F ∈ Q, p ∈ F ∧ z ∈ F) ∧ (∃ G ∈ Q, q ∈ G ∧ z ∈ G)) →
    (∀ z ∈ S, D ≤ (Q.filter (fun F => z ∈ F)).card) →
    ∃ P T : Finset (ℝ × ℝ), P.card ≤ Z.card ∧ Z.card ≤ P.card + 4 ∧
      T ⊆ P ∧ T.card = S.card ∧
      (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) ∧
      (∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3) ∧
      (∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4) ∧
      ∀ v ∈ T, (P.filter (fun w => w.1 = v.1)).card = 3 ∧
        (P.filter (fun w => w.2 = v.2)).card = 3 ∧
        ∃ M : Finset ℝ, D ≤ M.card + 4 ∧ ∀ m ∈ M,
          (P.filter (fun w => w.2 - v.2 = m * (w.1 - v.1))).card = 4

/- In a bipartite graph of real coordinates with degree at most three, mark
edges whose two endpoints both have degree three. Bound the minimum number
of four-point affine graphs through a marked edge in a positive-density
set of marked edges. -/
def H3 : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ,
    ∀ P T : Finset (ℝ × ℝ), N ≤ P.card → T ⊆ P → δ * (P.card : ℝ) ≤ T.card →
      (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) →
      (∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3) →
      (∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4) →
      (∀ v ∈ T, (P.filter (fun w => w.1 = v.1)).card = 3 ∧
        (P.filter (fun w => w.2 = v.2)).card = 3) →
      ∃ v ∈ T, ∀ M : Finset ℝ,
        (∀ m ∈ M, (P.filter (fun w => w.2 - v.2 = m * (w.1 - v.1))).card = 4) →
        (M.card : ℝ) < ε * P.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R11_H2_R1.H3 := by
  intro pin chart sparse η c hη hc
  obtain ⟨δ, hδ, A, hA⟩ := pin c hc
  obtain ⟨B, hB⟩ := sparse δ (c / 2) hδ (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / c)
  refine ⟨max A (max (B + 4) (K + 1)), ?_⟩
  intro Z Q W D hn h5 hQ _ hpack _ hW _ hD _ hWD hdeg
  have ha : A ≤ Z.card := le_trans (le_max_left _ _) hn
  have hb : B + 4 ≤ Z.card := by omega
  have hk : K < Z.card := by omega
  have hnpos : 0 < (Z.card : ℝ) := by exact_mod_cast (by omega : 0 < Z.card)
  have hquad := fun F hF =>
    And.intro (hQ F hF).1 (And.intro (hQ F hF).2.1 (hQ F hF).2.2.1)
  obtain ⟨p, hp, q, hq, S, hSW, hS, hpin⟩ :=
    hA Z Q W D ha hW h5 hquad hWD (fun z hz => (hdeg z hz).1)
  have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hnpos) hS
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hpq : p ≠ q := by
    intro heq
    apply (hpin z hz).1
    rw [heq, Complex.mul_im]
    simp
    ring
  obtain ⟨P, T, hP, hsize, hTP, hcard, hx, hy, hl, hT⟩ :=
    chart Z Q p q S D hp hq hpq (hSW.trans hW) h5 hquad hpin
      (fun v hv => (hdeg v (hSW hv)).1)
  have hPr : (P.card : ℝ) ≤ Z.card := by exact_mod_cast hP
  obtain ⟨v, hv, hsmall⟩ := hB P T (by omega) hTP
    (hcard ▸ (mul_le_mul_of_nonneg_left hPr hδ.le).trans hS)
    hx hy hl (fun v hv => ⟨(hT v hv).1, (hT v hv).2.1⟩)
  obtain ⟨M, hMD, hM⟩ := (hT v hv).2.2
  have hMr := hsmall M hM
  have hDr : (D : ℝ) ≤ (M.card : ℝ) + 4 := by exact_mod_cast hMD
  have hk' : (K : ℝ) < Z.card := by exact_mod_cast hk
  have hbig := (div_lt_iff₀ hc).mp (hK.trans hk')
  have hcmp := mul_le_mul_of_nonneg_left hPr hc.le
  exfalso
  nlinarith

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2
