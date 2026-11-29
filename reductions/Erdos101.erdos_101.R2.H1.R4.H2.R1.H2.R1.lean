import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1

/-! A common third vertex lets four-triple distance identities determine three
vertex potentials on a family of squared density. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Extract a dense family obeying two four-triple identities in log distances.
The triples p and q have a common third vertex. Transport from that vertex via
p and e must agree with transport via q and f whenever the routes meet. -/
def H1 : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ → ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ X Y Z : Finset ℝ², X ⊆ V → Y ⊆ V → Z ⊆ V →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z →
    ∀ T : Finset (V × V × V), ρ * (V.card : ℝ)^2 ≤ T.card →
      (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ X ∧ (e.2.1 : ℝ²) ∈ Y ∧ (e.2.2 : ℝ²) ∈ Z ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, δ * V.card ≤ ((T.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        δ * V.card ≤ ((T.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        δ * V.card ≤ ((T.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
      ∃ W ⊆ T, σ * (V.card : ℝ)^2 ≤ W.card ∧
        let L := fun e : V × V × V =>
          Real.log (dist (e.2.1 : ℝ²) e.2.2) - Real.log (dist (e.1 : ℝ²) e.2.1)
        let R := fun e : V × V × V =>
          Real.log (dist (e.1 : ℝ²) e.2.2) - Real.log (dist (e.1 : ℝ²) e.2.1)
        ∀ e ∈ W, ∀ f ∈ W, ∀ p ∈ W, ∀ q ∈ W,
          p.1 = e.1 → q.1 = f.1 → p.2.2 = q.2.2 →
          (e.2.2 = f.2.2 → L e - L p = L f - L q) ∧
          (e.2.1 = f.2.1 → L e - L p - R e = L f - L q - R f)

/-- In the bipartite graph of first and third coordinates, some third vertex
sees first coordinates incident to at least the square of the edge density
times the number of possible pairs. Averaging counts the sum of squared
first-coordinate degrees, to which Cauchy-Schwarz applies. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (W : Finset (X × X × X)),
    (W : Set (X × X × X)).InjOn (fun e => (e.1, e.2.2)) →
    ∃ z : X, ∃ U ⊆ W, W.card ^ 2 ≤ U.card * (Fintype.card X) ^ 2 ∧
      ∀ e ∈ U, ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z

/-- A label constant on the fibers of a projection of a family descends to a
vertex label. Values off the projection can be chosen arbitrarily. -/
lemma descend {E X : Type} (s : Finset E) (π : E → X) (w : E → ℝ)
    (h : ∀ e ∈ s, ∀ f ∈ s, π e = π f → w e = w f) :
    ∃ v : X → ℝ, ∀ e ∈ s, v (π e) = w e := by
  classical
  let v (x : X) := if hx : ∃ e ∈ s, π e = x then w hx.choose else 0
  refine ⟨v, ?_⟩
  intro e he
  have hx : ∃ f ∈ s, π f = π e := ⟨e, he, rfl⟩
  simpa only [v, dif_pos hx] using h hx.choose hx.choose_spec.1 e he hx.choose_spec.2

lemma log_ratios {a b c : ℝ²} (hab : a ≠ b) (ht0 : t ≠ (0 : ℝ))
    (ht1 : 1 - t ≠ 0) (ht : c = (1 - t) • a + t • b) :
    Real.log (dist b c) - Real.log (dist a b) = Real.log |1 - t| ∧
    Real.log (dist a c) - Real.log (dist a b) = Real.log |t| := by
  have hc : c = AffineMap.lineMap a b t := ht.trans (AffineMap.lineMap_apply_module a b t).symm
  rw [hc, dist_right_lineMap, dist_left_lineMap, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.log_mul (abs_ne_zero.mpr ht1) (dist_ne_zero.mpr hab),
    Real.log_mul (abs_ne_zero.mpr ht0) (dist_ne_zero.mpr hab)]
  constructor <;> ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H2 := by
  classical
  intro hgeom hcount ρ δ hρ hδ
  obtain ⟨σ, hσ, N, hW⟩ := hgeom ρ δ hρ hδ
  refine ⟨1, σ ^ 2, by positivity, max N 1, ?_⟩
  intro V hN hnc X Y Z hX hY hZ dXY dXZ dYZ T hT hinj hparts hdeg
  obtain ⟨W, hWT, hdense, hlocal⟩ :=
    hW V ((le_max_left _ _).trans hN) hnc X Y Z hX hY hZ dXY dXZ dYZ T hT hinj hparts hdeg
  have hpos : 0 < V.card := (le_max_right N 1).trans hN
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  let : Nonempty V := ⟨⟨v, hv⟩⟩
  have geom (e) (he : e ∈ W) :
      (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    obtain ⟨ha, hb, hc, _, hcol⟩ := hparts e (hWT he)
    exact ⟨fun h => Finset.disjoint_left.mp dXY (h ▸ ha) hb,
      fun h => Finset.disjoint_left.mp dXZ (h ▸ ha) hc, hcol⟩
  have hline (e) (he : e ∈ W) :
      line[ℝ, (e.1 : ℝ²), (e.2.2 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
    R_Erdos101_erdos_101_R2_H1_R4.line_eq_of_mem_line
      (geom e he).1 (geom e he).2.1 (left_mem_affineSpan_pair _ _ _) (geom e he).2.2
  have hpairs : (W : Set (V × V × V)).InjOn (fun e => (e.1, e.2.2)) := by
    intro e he f hf hef
    apply hinj (hWT he) (hWT hf)
    have hac := congrArg (fun v : V × V => line[ℝ, (v.1 : ℝ²), (v.2 : ℝ²)]) hef
    exact (hline e he).symm.trans (hac.trans (hline f hf))
  obtain ⟨z, U, hUW, hsize, hroot⟩ := hcount V W hpairs
  have hs : (W.card : ℝ)^2 ≤ U.card * (V.card : ℝ)^2 := by
    exact_mod_cast (show W.card ^ 2 ≤ U.card * V.card ^ 2 by simpa using hsize)
  have hn : (0 : ℝ) < V.card := by exact_mod_cast hpos
  have hu : σ^2 * (V.card : ℝ)^2 ≤ U.card := by
    refine le_of_mul_le_mul_right (a := (V.card : ℝ)^2) ?_ (by positivity)
    calc
      σ^2 * (V.card : ℝ)^2 * (V.card : ℝ)^2 = (σ * (V.card : ℝ)^2)^2 := by ring
      _ ≤ (W.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hdense 2
      _ ≤ _ := hs
  let L := fun e : V × V × V =>
    Real.log (dist (e.2.1 : ℝ²) e.2.2) - Real.log (dist (e.1 : ℝ²) e.2.1)
  let R := fun e : V × V × V =>
    Real.log (dist (e.1 : ℝ²) e.2.2) - Real.log (dist (e.1 : ℝ²) e.2.1)
  let anchor (x : V) := if h : ∃ p ∈ W, p.1 = x ∧ p.2.2 = z then h.choose else (x,x,z)
  have ha (e) (he : e ∈ U) :
      anchor e.1 ∈ W ∧ (anchor e.1).1 = e.1 ∧ (anchor e.1).2.2 = z := by
    have h := hroot e he
    simpa only [anchor, dif_pos h] using h.choose_spec
  let C (e : V × V × V) := L e - L (anchor e.1)
  have agree (e) (he : e ∈ U) (f) (hf : f ∈ U) :
      (e.2.2 = f.2.2 → C e = C f) ∧ (e.2.1 = f.2.1 → C e - R e = C f - R f) :=
    hlocal e (hUW he) f (hUW hf) _ (ha e he).1 _ (ha f hf).1
      (ha e he).2.1 (ha f hf).2.1 ((ha e he).2.2.trans (ha f hf).2.2.symm)
  obtain ⟨γ, hγ⟩ := descend U (fun e => e.2.2) C (fun e he f hf => (agree e he f hf).1)
  obtain ⟨β, hβ⟩ := descend U (fun e => e.2.1) (fun e => C e - R e)
    (fun e he f hf => (agree e he f hf).2)
  refine ⟨U, hUW.trans hWT, hu, fun x => -L (anchor x), β, γ, {0}, by simp, ?_⟩
  intro e he t ht
  obtain ⟨hx, hy, hz, _⟩ := hparts e (hWT (hUW he))
  obtain ⟨ht0, ht1⟩ := R_Erdos101_erdos_101_R2_H1_R4_H2_R1.barycentric_param_ne_zero_one
    dXZ dYZ hx hy hz ht
  obtain ⟨hL, hR⟩ : L e = Real.log |1 - t| ∧ R e = Real.log |t| :=
    log_ratios (geom e (hUW he)).1 ht0 ht1 ht
  simp only [Finset.mem_singleton, ← hL, ← hR, hβ e he, hγ e he, C]
  constructor <;> ring

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1
