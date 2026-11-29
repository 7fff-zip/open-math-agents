import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Balanced rectangles and first-gain potentials

Represent each marked triple (x, y, z) by the edge (x, z), with its affine
gain a = (z₀ - y₀) / (x₀ - y₀). Given an anchor edge (x₀, z₀) and an
opposite edge (x, z), a balanced rectangle has edges (x₀, z) and (x, z₀)
whose gain product equals the gain product on the anchor and opposite edges.
Degenerate rectangles can contribute only O(n³) pairs. The first hypothesis
asks for a quartic lower bound on balanced rectangles. The second is a finite
graph lemma. An anchor with quadratically many opposite edges exists by
averaging. On those edges the two vertex potentials come from the bridge gains.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

/-- A dense family of marked four-point lines has a quartic number of ordered
balanced pairs of opposite edges in the first-gain graph. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T : Finset (S × S × S)) (a : (S × S × S) → ℝˣ),
      ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
          (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
      (∀ e ∈ T, (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) +
        (1 - (a e : ℝ)) • (e.2.1 : ℝ²)) →
      η * (S.card : ℝ) ^ 4 ≤ (@Finset.filter _ (fun p =>
        ∃ f ∈ T, ∃ g ∈ T,
          f.1 = p.1.1 ∧ f.2.2 = p.2.2.2 ∧ g.1 = p.2.1 ∧ g.2.2 = p.1.2.2 ∧
          a p.2 * a p.1 = a f * a g) (fun _ => Classical.propDecidable _) (T.product T)).card

/-- For a finite simple bipartite gain graph, an anchor rectangle with many
opposite edges supplies vertex potentials on all those opposite edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] (T : Finset E) (left right : E → V) (a : E → ℝˣ),
    (T : Set E).InjOn (fun e => (left e, right e)) →
    ∀ η : ℝ, 0 < η →
    η * (Fintype.card V : ℝ) ^ 4 ≤ (@Finset.filter _ (fun p =>
      ∃ f ∈ T, ∃ g ∈ T,
        left f = left p.1 ∧ right f = right p.2 ∧
        left g = left p.2 ∧ right g = right p.1 ∧ a p.2 * a p.1 = a f * a g) (fun _ => Classical.propDecidable _) (T.product T)).card →
    ∃ U ⊆ T, η * (Fintype.card V : ℝ) ^ 2 ≤ U.card ∧
      ∃ A B : V → ℝˣ, ∀ e ∈ U, A (left e) = B (right e) * a e

open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1

lemma eqvGen_preserves {S : Finset ℝ²} (U : Finset (S × S × S))
    (a : (S × S × S) → ℝˣ) (A : ℝ² → ℝˣ)
    (hA : ∀ e ∈ U, A e.1 = A e.2.2 * a e) :
    ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      ∃ e ∈ U, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
      (x, i) (x, j) → i = j := by
  let R : (ℝ² × ℝˣ) → (ℝ² × ℝˣ) → Prop := fun p q =>
    ∃ e ∈ U, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2
  let value : ℝ² × ℝˣ → ℝˣ := fun p => p.2 / A p.1
  have hstep : ∀ p q, R p q → value p = value q := by
    intro p q hpq
    obtain ⟨e, he, hp, hq, ha⟩ := hpq
    have h := hA e he
    rw [hp, hq, ha] at h
    have hd : A q.1 / A p.1 = q.2 / p.2 := (div_eq_iff_eq_mul').2 h
    exact (div_eq_div_iff_div_eq_div.1 hd.symm).symm
  have hpath : ∀ p q, Relation.EqvGen R p q → value p = value q := by
    intro p q hpq
    induction hpq with
    | rel p q h => exact hstep p q h
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  intro x i j h
  exact div_left_inj.mp (hpath (x, i) (x, j) h)

lemma unit_gain_unique {x y z : ℝ²} {a b : ℝˣ}
    (hxy : x 0 ≠ y 0)
    (ha : z = (a : ℝ) • x + (1 - (a : ℝ)) • y)
    (hb : z = (b : ℝ) • x + (1 - (b : ℝ)) • y) : a = b := by
  have hne : x ≠ y := fun heq => hxy (congrArg (fun p : ℝ² => p 0) heq)
  have hdiff : ((a : ℝ) • x + (1 - (a : ℝ)) • y) -
      ((b : ℝ) • x + (1 - (b : ℝ)) • y) = 0 := by
    rw [← ha, ← hb, sub_self]
  have hzero : ((a : ℝ) - (b : ℝ)) • (x - y) = 0 := by
    rw [← hdiff]
    module
  apply Units.ext
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne))

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro rectangles potentials ρ hρ
  obtain ⟨η, hη, N, hRect⟩ := rectangles ρ hρ
  refine ⟨η, hη, N, ?_⟩
  intro S hN hCap hOrd T hSize hLines hColor hGeom
  have hDist : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨_, hCollinear, hxy, hxz, hyz⟩ := hGeom e he
    exact ⟨fun h => hxy (congrArg (fun x : S => (x : ℝ²) 0) h),
      fun h => hxz (congrArg (fun x : S => (x : ℝ²) 0) h),
      fun h => hyz (congrArg (fun x : S => (x : ℝ²) 0) h), hCollinear⟩
  have hDisjoint := explicitDisjoint_of_injOn_line hLines hDist
  have hEdges : (T : Set (S × S × S)).InjOn (fun e => (e.1, e.2.2)) := by
    rintro ⟨x, y, z⟩ he ⟨x', y', z'⟩ hf h
    have hx : x = x' := congrArg Prod.fst h
    have hz : z = z' := congrArg Prod.snd h
    subst x'
    subst z'
    have hy : y = y' := hDisjoint.inj₁ he hf
    subst y'
    rfl
  let coeff (e : S × S × S) : ℝˣ × ℝˣ :=
    (exists_unit_coeffs (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²)).choose
  let a (e : S × S × S) : ℝˣ := (coeff e).1
  have hCoeff : ∀ e ∈ T, (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) +
      (1 - (a e : ℝ)) • (e.2.1 : ℝ²) := by
    intro e he
    obtain ⟨hxy, hxz, hyz, hz⟩ := hDist e he
    have h := (exists_unit_coeffs (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²)).choose_spec
      (Subtype.coe_ne_coe.mpr hxy) (Subtype.coe_ne_coe.mpr hxz)
      (Subtype.coe_ne_coe.mpr hyz) hz
    have hsum : (a e : ℝ) + ((coeff e).2 : ℝ) = 1 := h.1
    have hSecond : 1 - (a e : ℝ) = ((coeff e).2 : ℝ) := by linarith
    rw [hSecond]
    exact h.2
  have hCount := hRect S hN hCap hOrd T a hSize hLines hColor hGeom hCoeff
  obtain ⟨U, hU, hSizeU, A, B, hPotential⟩ :=
    potentials (↥S) (S × S × S) T (fun e => e.1) (fun e => e.2.2) a hEdges η hη
      (by simpa only [Fintype.card_coe] using hCount)
  refine ⟨U, hU, by simpa only [Fintype.card_coe] using hSizeU, ?_⟩
  obtain ⟨c, hc⟩ := hColor
  let F (x : ℝ²) : ℝˣ :=
    if hx : x ∈ S then if c x = 0 then A ⟨x, hx⟩ else B ⟨x, hx⟩ else 1
  intro b hb
  refine eqvGen_preserves U b F ?_
  intro e he
  have hb_eq : b e = a e :=
    unit_gain_unique (hGeom e (hU he)).2.2.1 (hb e he) (hCoeff e (hU he))
  obtain ⟨hx, _, hz⟩ := hc e (hU he)
  have hz0 : c (e.2.2 : ℝ²) ≠ 0 := by rw [hz]; decide
  simpa [F, e.1.property, e.2.2.property, hx, hz0, hb_eq] using hPotential e he

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
