import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4

/-!
Collisions of homogeneous differences recover barycentric weights. Two distinct
lines through the middle vertex intersect there alone. Thus a common difference
of the lifted endpoints must be a multiple of the homogeneous middle vertex.
Selecting a frequent difference above each middle vertex fixes that multiple.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R4 (line_eq_of_mem_line)

/-- Lift the first and third vertices to nonzero multiples of their homogeneous
coordinates. Count ordered pairs on different lines through the same middle
vertex for which the two lifted differences agree. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ a c : V → ℝˣ,
          let D := fun e : V × V × V =>
            ((c e.2.2 : ℝ) - (a e.1 : ℝ),
             (c e.2.2 : ℝ) • (e.2.2 : ℝ²) - (a e.1 : ℝ) • (e.1 : ℝ²))
          δ * (V.card : ℝ) ^ 3 ≤
            (T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card

/-- In each fibre of y select a most frequent label. A fibre with multiplicity
one contributes no off-diagonal pairs. In every other fibre the pair count
is at most n times the number of selected elements. -/
def H2 : Prop :=
  ∀ (E Y K : Type) [DecidableEq E] [DecidableEq Y] [DecidableEq K] [Nonempty K]
    (T : Finset E) (y : E → Y) (D : E → K) (n : ℕ),
    (∀ v, (T.filter (fun e => y e = v)).card ≤ n) →
    ∃ k : Y → K, ∃ U ⊆ T,
      (T.offDiag.filter (fun p => y p.1 = y p.2 ∧ D p.1 = D p.2)).card ≤ n * U.card ∧
      ∀ e ∈ U, D e = k (y e) ∧ ∃ f ∈ T, e ≠ f ∧ y e = y f ∧ D e = D f

/-- The lifted difference (d,v) defines the point v - d • y + y on the line.
Its affine parameter measured from y toward x is c * (1-t) - a. -/
lemma difference_point {x y z : ℝ²} {a c t : ℝ}
    (ht : z = (1-t) • x + t • y) :
    c • z - a • x - (c-a) • y + y =
      AffineMap.lineMap y x (c * (1-t) - a) := by
  rw [ht, AffineMap.lineMap_apply_module]
  module

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4.H2 := by
  classical
  intro energy popular ρ hρ
  obtain ⟨δ, hδ, N, hN⟩ := energy ρ hρ
  refine ⟨1, δ, hδ, max 1 N, ?_⟩
  intro V hn hV V0 V1 V2 h0 h1 h2 h01 h02 h12 T hd hi hm
  obtain ⟨a, c, henergy⟩ :=
    hN V ((le_max_right _ _).trans hn) hV V0 V1 V2 h0 h1 h2 h01 h02 h12 T hd hi hm
  let D := fun e : V × V × V =>
    ((c e.2.2 : ℝ) - (a e.1 : ℝ),
     (c e.2.2 : ℝ) • (e.2.2 : ℝ²) - (a e.1 : ℝ) • (e.1 : ℝ²))
  let y := fun e : V × V × V => e.2.1
  have hdeg (v : V) : (T.filter (fun e => y e = v)).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun e : V × V × V => (e.1 : ℝ²))
    · exact fun e _ => e.1.property
    · intro e he f hf h
      obtain ⟨heT, hey⟩ := Finset.mem_filter.mp he
      obtain ⟨hfT, hfy⟩ := Finset.mem_filter.mp hf
      have hy : e.2.1 = f.2.1 := hey.trans hfy.symm
      apply hi heT hfT
      change (e.1 : ℝ²) = (f.1 : ℝ²) at h
      change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
      rw [h, hy]
  obtain ⟨k, U, hUT, hpairs, hU⟩ := popular _ _ _ T y D V.card hdeg
  have hcard : δ * (V.card : ℝ) ^ 2 ≤ U.card := by
    have hnpos : 0 < (V.card : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn))
    have bound : δ * (V.card : ℝ) ^ 3 ≤ ((V.card * U.card : ℕ) : ℝ) :=
      le_trans henergy (Nat.cast_le.mpr hpairs)
    push_cast at bound
    apply le_of_mul_le_mul_right (a := (V.card : ℝ)) _ hnpos
    nlinarith only [bound]
  let b (v : V) : ℝˣ := if h : (k v).1 ≠ 0 then Units.mk0 (k v).1 h else 1
  refine ⟨U, hUT, hcard, fun v => (a v)⁻¹, fun v => (b v)⁻¹, fun v => (c v)⁻¹,
    {1}, by simp, ?_⟩
  intro e he t ht
  obtain ⟨hke, f, hf, hef, hy, hD⟩ := hU e he
  change e.2.1 = f.2.1 at hy
  have heT := hUT he
  obtain ⟨hex, hey, hez, _, _⟩ := hm e heT
  obtain ⟨_, _, _, _, hfz⟩ := hm f hf
  let w : ℝ² := (D e).2 - (D e).1 • (e.2.1 : ℝ²) + (e.2.1 : ℝ²)
  have hwe : w = AffineMap.lineMap (e.2.1 : ℝ²) (e.1 : ℝ²)
      ((c e.2.2 : ℝ) * (1-t) - (a e.1 : ℝ)) := difference_point ht
  have onLine {x y : ℝ²} (r : ℝ) : AffineMap.lineMap y x r ∈ line[ℝ, x, y] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, rfl⟩
  have hweL : w ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := hwe ▸ onLine _
  have hwfL : w ∈ line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] := by
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfz
    rw [AffineMap.lineMap_apply_module] at hs
    dsimp only [w]
    rw [hD, hy]
    change (c f.2.2 : ℝ) • (f.2.2 : ℝ²) - _ - _ + _ ∈ _
    rw [difference_point hs.symm]
    exact onLine _
  have hxy : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) :=
    fun h => Finset.disjoint_left.mp h01 hex (h ▸ hey)
  have hfxy : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) :=
    fun h => Finset.disjoint_left.mp h01 (hm f hf).1 (h ▸ (hm f hf).2.1)
  have hwy : w = (e.2.1 : ℝ²) := by
    by_contra h
    have heq := line_eq_of_mem_line hxy h hweL (right_mem_affineSpan_pair ℝ _ _)
    have hne : w ≠ (f.2.1 : ℝ²) := hy ▸ h
    have hfq := line_eq_of_mem_line hfxy hne hwfL (right_mem_affineSpan_pair ℝ _ _)
    have hbase : line[ℝ, w, (e.2.1 : ℝ²)] = line[ℝ, w, (f.2.1 : ℝ²)] := by rw [hy]
    exact hef (hi heT hf (heq.symm.trans (hbase.trans hfq)))
  have hscale : (c e.2.2 : ℝ) * (1-t) = (a e.1 : ℝ) := by
    rw [AffineMap.lineMap_apply_module', hwy] at hwe
    have hzero := (add_right_cancel (hwe.symm.trans (zero_add _).symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hxy))
  have hscalar : (k (y e)).1 = t * (c e.2.2 : ℝ) := by
    have h := congrArg Prod.fst hke
    change (c e.2.2 : ℝ) - (a e.1 : ℝ) = _ at h
    linarith
  have ht0 : t ≠ 0 := by
    intro h
    have heq : (e.2.2 : ℝ²) = (e.1 : ℝ²) := by simpa [h] using ht
    exact Finset.disjoint_left.mp h02 hex (heq ▸ hez)
  have hb0 : (k (y e)).1 ≠ 0 := hscalar ▸ mul_ne_zero ht0 (c e.2.2).ne_zero
  have hb : (b e.2.1 : ℝ) = t * (c e.2.2 : ℝ) := by
    change (b (y e) : ℝ) = _
    simp only [b, dif_pos hb0, Units.val_mk0]
    exact hscalar
  refine ⟨1, by simp, 1, by simp, ?_, ?_⟩
  · simp only [Units.val_one, Units.val_inv_eq_inv_val, inv_div_inv]
    field_simp
    linarith
  · simp only [Units.val_one, Units.val_inv_eq_inv_val, inv_div_inv]
    field_simp
    linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2
