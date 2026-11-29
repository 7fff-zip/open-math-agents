import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R2

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R2.H2
-- Credit: @proxical

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

private theorem unique_on_line {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (· ∈ L)).card = 1) :
    ∃ a ∈ W, a ∈ L ∧ ∀ p ∈ W, p ∈ L → p = a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have ha_mem : a ∈ W.filter (· ∈ L) := by simp [ha]
  obtain ⟨haW, haL⟩ := Finset.mem_filter.mp ha_mem
  refine ⟨a, haW, haL, ?_⟩
  intro p hpW hpL
  have hp : p ∈ W.filter (· ∈ L) := Finset.mem_filter.mpr ⟨hpW, hpL⟩
  simpa [ha] using hp

private theorem coordinate_parameter {a b c : ℝ} (hab : a ≠ b) :
    c = (1 - (c - a) / (b - a)) * a + (c - a) / (b - a) * b := by
  field_simp [sub_ne_zero.mpr hab.symm]
  <;> ring

private theorem parameter_unique {a b c : ℝ²} {s t : ℝ}
    (hab : a 0 ≠ b 0) (hs : c 0 = (1 - s) * a 0 + s * b 0)
    (ht : c = (1 - t) • a + t • b) : s = t := by
  have hcoord : c 0 = (1 - t) * a 0 + t * b 0 :=
    congrArg (fun p : ℝ² => p 0) ht
  have hzero : (s - t) * (b 0 - a 0) = 0 := by
    linear_combination hcoord - hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hab.symm))

private theorem three_filters {α : Type*} (A : Finset α) (f : α → ℝ) :
    (A.filter (fun a => f a < 0)).card +
      (A.filter (fun a => 0 ≤ f a ∧ f a ≤ 1)).card +
      (A.filter (fun a => 1 < f a)).card = A.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun a => f a < 0)
  simp only [not_lt] at h
  have h' := Finset.card_filter_add_card_filter_not
    (s := A.filter (fun a => 0 ≤ f a)) (fun a => f a ≤ 1)
  simp only [Finset.filter_filter, not_le] at h'
  have hupper :
      A.filter (fun a => 0 ≤ f a ∧ 1 < f a) = A.filter (fun a => 1 < f a) := by
    ext a
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => ⟨And.right, fun ha => ⟨by linarith, ha⟩⟩
  rw [hupper] at h'
  omega

/-- The first color is between the second and third on each candidate line. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ U V W Z : Finset ℝ², U ⊆ S → V ⊆ S → W ⊆ S → Z ⊆ S →
      Disjoint U V → Disjoint U W → Disjoint U Z →
      Disjoint V W → Disjoint V Z → Disjoint W Z →
      δ * S.card ≤ U.card → δ * S.card ≤ V.card →
      δ * S.card ≤ W.card → δ * S.card ≤ Z.card →
    ∀ A C : Finset (AffineSubspace ℝ ℝ²), C ⊆ A → δ * S.card^2 ≤ C.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (U.filter (· ∈ L)).card = 1 ∧ (V.filter (· ∈ L)).card = 1 ∧
        (W.filter (· ∈ L)).card = 1 ∧ (Z.filter (· ∈ L)).card = 1) →
      (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ U ∪ V ∪ W ∪ Z, δ * S.card ≤ (A.filter (p ∈ ·)).card) →
    ∀ f : AffineSubspace ℝ ℝ² → ℝ,
      (∀ L ∈ C, ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a ∈ L → b ∈ L → c ∈ L →
        c 0 = (1 - f L) * a 0 + f L * b 0) →
      (∀ L ∈ C, f L < 0) →
      ∃ B ⊆ C, η * S.card^2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
            x ∈ L₁ → y ∈ L₁ → x ∈ L₂ → z ∈ L₂ → y ∈ L₃ → z ∈ L₃ →
            ∃ u ∈ K, (u : ℝ) = (1 - f L₂) * (f L₁ / (1 - f L₁)) / f L₃

/-- The third color is between the first and second on each candidate line. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ U V W Z : Finset ℝ², U ⊆ S → V ⊆ S → W ⊆ S → Z ⊆ S →
      Disjoint U V → Disjoint U W → Disjoint U Z →
      Disjoint V W → Disjoint V Z → Disjoint W Z →
      δ * S.card ≤ U.card → δ * S.card ≤ V.card →
      δ * S.card ≤ W.card → δ * S.card ≤ Z.card →
    ∀ A C : Finset (AffineSubspace ℝ ℝ²), C ⊆ A → δ * S.card^2 ≤ C.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (U.filter (· ∈ L)).card = 1 ∧ (V.filter (· ∈ L)).card = 1 ∧
        (W.filter (· ∈ L)).card = 1 ∧ (Z.filter (· ∈ L)).card = 1) →
      (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ U ∪ V ∪ W ∪ Z, δ * S.card ≤ (A.filter (p ∈ ·)).card) →
    ∀ f : AffineSubspace ℝ ℝ² → ℝ,
      (∀ L ∈ C, ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a ∈ L → b ∈ L → c ∈ L →
        c 0 = (1 - f L) * a 0 + f L * b 0) →
      (∀ L ∈ C, 0 ≤ f L ∧ f L ≤ 1) →
      ∃ B ⊆ C, η * S.card^2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
            x ∈ L₁ → y ∈ L₁ → x ∈ L₂ → z ∈ L₂ → y ∈ L₃ → z ∈ L₃ →
            ∃ u ∈ K, (u : ℝ) = (1 - f L₂) * (f L₁ / (1 - f L₁)) / f L₃

/-- The second color is between the first and third on each candidate line. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ U V W Z : Finset ℝ², U ⊆ S → V ⊆ S → W ⊆ S → Z ⊆ S →
      Disjoint U V → Disjoint U W → Disjoint U Z →
      Disjoint V W → Disjoint V Z → Disjoint W Z →
      δ * S.card ≤ U.card → δ * S.card ≤ V.card →
      δ * S.card ≤ W.card → δ * S.card ≤ Z.card →
    ∀ A C : Finset (AffineSubspace ℝ ℝ²), C ⊆ A → δ * S.card^2 ≤ C.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (U.filter (· ∈ L)).card = 1 ∧ (V.filter (· ∈ L)).card = 1 ∧
        (W.filter (· ∈ L)).card = 1 ∧ (Z.filter (· ∈ L)).card = 1) →
      (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ U ∪ V ∪ W ∪ Z, δ * S.card ≤ (A.filter (p ∈ ·)).card) →
    ∀ f : AffineSubspace ℝ ℝ² → ℝ,
      (∀ L ∈ C, ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a ∈ L → b ∈ L → c ∈ L →
        c 0 = (1 - f L) * a 0 + f L * b 0) →
      (∀ L ∈ C, f L > 1) →
      ∃ B ⊆ C, η * S.card^2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
            x ∈ L₁ → y ∈ L₁ → x ∈ L₂ → z ∈ L₂ → y ∈ L₃ → z ∈ L₃ →
            ∃ u ∈ K, (u : ℝ) = (1 - f L₂) * (f L₁ / (1 - f L₁)) / f L₃

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R2.H2 := by
  classical
  intro hlow hmid hhigh ρ hρ
  let δ := ρ / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨k₁, η₁, hη₁, N₁, h₁⟩ := hlow δ hδ
  obtain ⟨k₂, η₂, hη₂, N₂, h₂⟩ := hmid δ hδ
  obtain ⟨k₃, η₃, hη₃, N₃, h₃⟩ := hhigh δ hδ
  let η := min η₁ (min η₂ η₃)
  refine ⟨k₁ + k₂ + k₃, η, lt_min hη₁ (lt_min hη₂ hη₃), N₁ + N₂ + N₃, ?_⟩
  intro S hN hnc hordinary U V W Z hU hV hW hZ hUV hUW hUZ hVW hVZ hWZ hUcard hVcard
    hWcard hZcard A hA hlines hcoord hdegree
  have density_le : δ * (S.card : ℝ) ≤ ρ * S.card := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [δ]
    linarith
  have coord_ne {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A)
      {a b : ℝ²} (ha : a ∈ U) (hb : b ∈ V) (haL : a ∈ L) (hbL : b ∈ L) :
      a 0 ≠ b 0 :=
    (hcoord L hL a (hU ha) b (hV hb) haL hbL (by
      intro hab
      exact Finset.disjoint_left.mp hUV ha (hab ▸ hb))).1
  have hex (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) :
      ∃ t : ℝ, ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a ∈ L → b ∈ L → c ∈ L →
        c 0 = (1 - t) * a 0 + t * b 0 := by
    obtain ⟨_, hUL, hVL, hWL, _⟩ := hlines L hL
    obtain ⟨a, ha, haL, ha'⟩ := unique_on_line hUL
    obtain ⟨b, hb, hbL, hb'⟩ := unique_on_line hVL
    obtain ⟨c, _, _, hc'⟩ := unique_on_line hWL
    refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    intro a' ha'U b' hb'V c' hc'W ha'L hb'L hc'L
    rw [ha' a' ha'U ha'L, hb' b' hb'V hb'L, hc' c' hc'W hc'L]
    exact coordinate_parameter (coord_ne hL ha hb haL hbL)
  let f (L : AffineSubspace ℝ ℝ²) : ℝ := if h : L ∈ A then (hex L h).choose else 0
  have hf (L) (hL : L ∈ A) :
      ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a ∈ L → b ∈ L → c ∈ L →
        c 0 = (1 - f L) * a 0 + f L * b 0 := by
    simpa only [f, dif_pos hL] using (hex L hL).choose_spec
  let C₁ := A.filter (fun L => f L < 0)
  let C₂ := A.filter (fun L => 0 ≤ f L ∧ f L ≤ 1)
  let C₃ := A.filter (fun L => 1 < f L)
  have hcards : (C₁.card : ℝ) + C₂.card + C₃.card = A.card := by
    exact_mod_cast three_filters A f
  have hdense :
      δ * (S.card : ℝ)^2 ≤ C₁.card ∨ δ * (S.card : ℝ)^2 ≤ C₂.card ∨
        δ * (S.card : ℝ)^2 ≤ C₃.card := by
    by_contra! h
    rcases h with ⟨h₁', h₂', h₃'⟩
    dsimp [δ] at h₁' h₂' h₃'
    linarith
  have apply_case (N : ℕ) (hN' : N ≤ S.card) :
      N ≤ S.card ∧ δ * S.card ≤ U.card ∧ δ * S.card ≤ V.card ∧
        δ * S.card ≤ W.card ∧ δ * S.card ≤ Z.card :=
    ⟨hN', density_le.trans hUcard, density_le.trans hVcard,
      density_le.trans hWcard, density_le.trans hZcard⟩
  have selected :
      ∃ (C : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ) (e : ℝ),
        C ⊆ A ∧ k ≤ k₁ + k₂ + k₃ ∧ η ≤ e ∧
        ∃ B ⊆ C, e * (S.card : ℝ)^2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
            x ∈ L₁ → y ∈ L₁ → x ∈ L₂ → z ∈ L₂ → y ∈ L₃ → z ∈ L₃ →
            ∃ u ∈ K, (u : ℝ) = (1 - f L₂) * (f L₁ / (1 - f L₁)) / f L₃ := by
    rcases hdense with hd | hd | hd
    · have hC : C₁ ⊆ A := Finset.filter_subset _ _
      obtain ⟨hn, hu, hv, hw, hz⟩ := apply_case N₁ (by omega)
      exact ⟨C₁, k₁, η₁, hC, by omega, min_le_left _ _,
        h₁ S hn hnc hordinary U V W Z hU hV hW hZ hUV hUW hUZ hVW hVZ hWZ hu hv hw hz
          A C₁ hC hd hlines hcoord (fun p hp => density_le.trans (hdegree p hp))
          f (fun L hL => hf L (hC hL)) (fun _ hL => (Finset.mem_filter.mp hL).2)⟩
    · have hC : C₂ ⊆ A := Finset.filter_subset _ _
      obtain ⟨hn, hu, hv, hw, hz⟩ := apply_case N₂ (by omega)
      exact ⟨C₂, k₂, η₂, hC, by omega, (min_le_right _ _).trans (min_le_left _ _),
        h₂ S hn hnc hordinary U V W Z hU hV hW hZ hUV hUW hUZ hVW hVZ hWZ hu hv hw hz
          A C₂ hC hd hlines hcoord (fun p hp => density_le.trans (hdegree p hp))
          f (fun L hL => hf L (hC hL)) (fun _ hL => (Finset.mem_filter.mp hL).2)⟩
    · have hC : C₃ ⊆ A := Finset.filter_subset _ _
      obtain ⟨hn, hu, hv, hw, hz⟩ := apply_case N₃ (by omega)
      exact ⟨C₃, k₃, η₃, hC, by omega, (min_le_right _ _).trans (min_le_right _ _),
        h₃ S hn hnc hordinary U V W Z hU hV hW hZ hUV hUW hUZ hVW hVZ hWZ hu hv hw hz
          A C₃ hC hd hlines hcoord (fun p hp => density_le.trans (hdegree p hp))
          f (fun L hL => hf L (hC hL)) (fun _ hL => (Finset.mem_filter.mp hL).2)⟩
  obtain ⟨C, k, e, hC, hk, he, h⟩ := selected
  obtain ⟨B, hBC, hB, K, hK, htriangle⟩ := h
  refine ⟨B, hBC.trans hC, (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hB,
    K, hK.trans hk, ?_⟩
  intro L₁ hL₁ L₂ hL₂ L₃ hL₃ x hx y hy z hz w₁ hw₁ w₂ hw₂ w₃ hw₃
    hx₁ hy₁ hw₁₁ hx₂ hw₂₂ hz₂ hw₃₃ hy₃ hz₃ t₁ t₂ t₃ ht₁ ht₂ ht₃
  have hA₁ := hC (hBC hL₁)
  have hA₂ := hC (hBC hL₂)
  have hA₃ := hC (hBC hL₃)
  rw [← parameter_unique (coord_ne hA₁ hx hy hx₁ hy₁)
        (hf L₁ hA₁ x hx y hy w₁ hw₁ hx₁ hy₁ hw₁₁) ht₁,
      ← parameter_unique (coord_ne hA₂ hx hw₂ hx₂ hw₂₂)
        (hf L₂ hA₂ x hx w₂ hw₂ z hz hx₂ hw₂₂ hz₂) ht₂,
      ← parameter_unique (coord_ne hA₃ hw₃ hy hw₃₃ hy₃)
        (hf L₃ hA₃ w₃ hw₃ y hy z hz hw₃₃ hy₃ hz₃) ht₃]
  exact htriangle L₁ hL₁ L₂ hL₂ L₃ hL₃ x hx y hy z hz hx₁ hy₁ hx₂ hz₂ hy₃ hz₃

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R2_H2_R1
