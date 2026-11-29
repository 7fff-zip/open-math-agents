import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R8.H2.R1.H2.R2 of step Erdos101.erdos_101.R8.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/16 Density Closure, Unit-Circle Inversion Polarity, and Dyadic Near-Regular Core Bucketing

Reduces `Erdos101.erdos_101.R8.H2.R1.H2` (sparsity for four-partite rainbow minimum-degree
origin-circle cores `(W, U')` inside `Sstar ⊆ ℝ² \ {0}`) by proving unconditionally:

1. **Exact 1-point rainbow fibers (`part_fiber_eq_one`)**: every origin-circle `u ∈ U'` meets all
   four pairwise disjoint parts `W 0, W 1, W 2, W 3 ⊆ Sstar` and has total trace cardinality `4`
   in `Sstar`, forcing `((W i).filter (inc · u)).card = 1` for every `i : Fin 4`.
2. **Sharp universal `1 / 16` density closure (`card_circles_sixteen_mul_le`)**: by
   `origin_circle_unique_of_pair`, `|U'| ≤ |W i| * |W j|` for all `0 ≤ i < j ≤ 3`. Summing all six
   pairwise bounds with `|W 0| + |W 1| + |W 2| + |W 3| ≤ |Sstar|` and the variance identity gives
   `16 * |U'| ≤ |Sstar|^2`, unconditionally closing every density `1 / 16 < δ` with `N = 1`.
3. **Exact unit-circle inversion polarity (`inv_involutive`, `inc_iff_polar_line`)**: the algebraic
   involution `inv(q) = q / (q 0 ^ 2 + q 1 ^ 2)` on `ℝ² \ {0}` bijectively maps every
   origin-circle incidence `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1` to the exact affine
   polar-line incidence `u 0 * (inv q) 0 + u 1 * (inv q) 1 = 1`, transferring `(Sstar, W, U')`
   isomorphically to a 4-partite polar-line incidence core `(P, Ppart, U')` with degree cap
   `deg_{U'}(x) ≤ |P|` for every `x ∈ Ppart 0`.

For `0 < δ ≤ 1 / 16`, this splits the remaining regime into:
- `H1`: constant-factor dyadic degree bucketing on `Ppart 0`, extracting a dyadic scale
  `D ∈ [δ |P|, |P|]`, a near-regular bucket `B ⊆ Ppart 0` (`deg_{U''}(x) ∈ [D, 2 * D)`), and
  `U'' ⊆ U'` with `c |P|^2 ≤ |U''|`, `c |P|^2 ≤ |B| * D`, and `c |P| ≤ |B|`;
- `H2`: sparsity of dyadic near-regular 4-partite polar-line cores `(P, Ppart, U', B, U'', D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Constant-factor dyadic degree bucketing on 4-partite polar-line cores `u 0 * x 0 + u 1 * x 1 = 1`:
given `0 < δ ≤ 1 / 16`, there exists `c > 0` such that any 4-partite polar-line system `(P, P0, U')`
where every `u ∈ U'` meets `P0` in a unique point, every `x ∈ P0` satisfies `δ |P| ≤ deg_{U'}(x) ≤ |P|`,
and `δ |P|^2 ≤ |U'|`, admits a dyadic scale `D ∈ [δ |P|, |P|]`, a subset `B ⊆ P0`, and `U'' ⊆ U'`
with `c |P|^2 ≤ |U''|`, `c |P|^2 ≤ |B| * D`, `c |P| ≤ |B|`, every `u ∈ U''` meeting `B`, and
`D ≤ deg_{U''}(x) < 2 * D` for every `x ∈ B`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 16 → ∃ c : ℝ, 0 < c ∧
    ∀ (P P0 U' : Finset ℝ²), P0 ⊆ P →
      (∀ u ∈ U', (P0.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 1) →
      (∀ x ∈ P0, δ * (P.card : ℝ) ≤
          ((U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) ∧
        (U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card ≤ P.card) →
      δ * (P.card : ℝ) ^ 2 ≤ (U'.card : ℝ) →
      ∃ (B U'' : Finset ℝ²) (D : ℝ),
        B ⊆ P0 ∧ U'' ⊆ U' ∧
        δ * (P.card : ℝ) ≤ D ∧ D ≤ (P.card : ℝ) ∧
        c * (P.card : ℝ) ≤ (B.card : ℝ) ∧
        c * (P.card : ℝ) ^ 2 ≤ (B.card : ℝ) * D ∧
        c * (P.card : ℝ) ^ 2 ≤ (U''.card : ℝ) ∧
        (∀ u ∈ U'', ∃ x ∈ B, u 0 * x 0 + u 1 * x 1 = 1) ∧
        (∀ x ∈ B, D ≤ ((U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) ∧
          ((U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) < 2 * D)

/-- Sparsity for dyadic near-regular 4-partite polar-line cores `(P, Ppart, U', B, U'', D)`
(`u 0 * x 0 + u 1 * x 1 = 1`) for densities `0 < δ ≤ 1 / 16` and `0 < c`. -/
def H2 : Prop :=
  ∀ δ c : ℝ, 0 < δ → δ ≤ 1 / 16 → 0 < c → ∃ N : ℕ,
    ∀ (P : Finset ℝ²) (Ppart : Fin 4 → Finset ℝ²) (U' B U'' : Finset ℝ²) (D : ℝ),
      N ≤ P.card → (0 : ℝ²) ∉ P →
      (∀ u : ℝ², u ≠ 0 → (P.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card ≤ 4) →
      (∀ i : Fin 4, Ppart i ⊆ P) →
      (∀ i j : Fin 4, i ≠ j → Disjoint (Ppart i) (Ppart j)) →
      (∀ i : Fin 4, δ * (P.card : ℝ) ≤ ((Ppart i).card : ℝ)) →
      (∀ u ∈ U', u ≠ 0 ∧
        (P.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 4 ∧
        ∀ i : Fin 4, ((Ppart i).filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 1) →
      (∀ i : Fin 4, ∀ x ∈ Ppart i,
        δ * (P.card : ℝ) ≤ ((U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ)) →
      B ⊆ Ppart 0 → U'' ⊆ U' →
      δ * (P.card : ℝ) ≤ D → D ≤ (P.card : ℝ) →
      c * (P.card : ℝ) ≤ (B.card : ℝ) →
      c * (P.card : ℝ) ^ 2 ≤ (B.card : ℝ) * D →
      (∀ u ∈ U'', ∃ x ∈ B, u 0 * x 0 + u 1 * x 1 = 1) →
      (∀ x ∈ B, D ≤ ((U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) ∧
        ((U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) < 2 * D) →
      (U''.card : ℝ) < c * (P.card : ℝ) ^ 2

lemma normSq_pos_of_ne_zero {q : ℝ²} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  have hne : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

theorem circleInv_ne_zero {q : ℝ²} (hq : q ≠ 0) :
    (q 0 / (q 0 ^ 2 + q 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (q 1 / (q 0 ^ 2 + q 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ≠ 0 := by
  have hr : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hq)
  intro h0
  have c0 : q 0 / (q 0 ^ 2 + q 1 ^ 2) = 0 := by
    have := congrArg (fun x : ℝ² => x 0) h0
    simpa using this
  have c1 : q 1 / (q 0 ^ 2 + q 1 ^ 2) = 0 := by
    have := congrArg (fun x : ℝ² => x 1) h0
    simpa using this
  have hq0 : q 0 = 0 := (div_eq_zero_iff.mp c0).resolve_right hr
  have hq1 : q 1 = 0 := (div_eq_zero_iff.mp c1).resolve_right hr
  apply hq
  ext i; fin_cases i <;> [exact hq0; exact hq1]

/-- Unit-circle inversion is an involution on `ℝ² \ {0}`. -/
theorem circleInv_involutive {q : ℝ²} (hq : q ≠ 0) :
    let inv : ℝ² → ℝ² := fun x =>
      (x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    inv (inv q) = q := by
  intro inv
  have hr : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hq)
  have h0 : inv q 0 = q 0 / (q 0 ^ 2 + q 1 ^ 2) := by simp [inv]
  have h1 : inv q 1 = q 1 / (q 0 ^ 2 + q 1 ^ 2) := by simp [inv]
  have hr2 : (inv q 0) ^ 2 + (inv q 1) ^ 2 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ := by
    rw [h0, h1]
    field_simp [hr]
  have hi0 : inv (inv q) 0 = inv q 0 / ((inv q 0) ^ 2 + (inv q 1) ^ 2) := by simp [inv]
  have hi1 : inv (inv q) 1 = inv q 1 / ((inv q 0) ^ 2 + (inv q 1) ^ 2) := by simp [inv]
  ext i
  have h2 : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases h2 with rfl | rfl
  · rw [hi0, hr2, h0]
    field_simp [hr]
  · rw [hi1, hr2, h1]
    field_simp [hr]

theorem circleInv_injOn :
    Set.InjOn
      (fun x : ℝ² =>
        (x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²))
      {q : ℝ² | q ≠ 0} := by
  intro q1 hq1 q2 hq2 heq
  let inv : ℝ² → ℝ² := fun x =>
    (x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  have h := congrArg inv heq
  have hi1 : inv (inv q1) = q1 := circleInv_involutive hq1
  have hi2 : inv (inv q2) = q2 := circleInv_involutive hq2
  exact hi1.symm.trans (h.trans hi2)

/-- Exact polarity equivalence: origin-circle incidence equals polar-line incidence after inversion. -/
theorem inc_iff_polar_line {q u : ℝ²} (hq : q ≠ 0) :
    let inv : ℝ² → ℝ² := fun x =>
      (x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 ↔
      u 0 * inv q 0 + u 1 * inv q 1 = 1 := by
  intro inv
  have hr : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hq)
  have h0 : inv q 0 = q 0 / (q 0 ^ 2 + q 1 ^ 2) := by simp [inv]
  have h1 : inv q 1 = q 1 / (q 0 ^ 2 + q 1 ^ 2) := by simp [inv]
  rw [h0, h1]
  constructor
  · intro h
    field_simp [hr]
    linarith
  · intro h
    have hmul : u 0 * q 0 + u 1 * q 1 = q 0 ^ 2 + q 1 ^ 2 := by
      have h' : (u 0 * q 0 + u 1 * q 1) / (q 0 ^ 2 + q 1 ^ 2) = 1 := by
        calc
          (u 0 * q 0 + u 1 * q 1) / (q 0 ^ 2 + q 1 ^ 2)
              = u 0 * (q 0 / (q 0 ^ 2 + q 1 ^ 2)) + u 1 * (q 1 / (q 0 ^ 2 + q 1 ^ 2)) := by ring
          _ = 1 := h
      exact (div_eq_one_iff_eq hr).mp h'
    linarith

lemma part_fiber_eq_one {Sstar : Finset ℝ²} {W : Fin 4 → Finset ℝ²}
    (hWsub : ∀ i, W i ⊆ Sstar)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {u : ℝ²}
    (h4 : (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4)
    (hhit : ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) :
    ∀ i : Fin 4,
      ((W i).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 := by
  let F : Fin 4 → Finset ℝ² :=
    fun i => (W i).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  have hge1 : ∀ i : Fin 4, 1 ≤ (F i).card := by
    intro i
    obtain ⟨q, hqW, hinc⟩ := hhit i
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqW, hinc⟩⟩
  have hpd : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ (W i)) (Finset.filter_subset _ (W j))
      (hWdisj i j hij)
  have hbu_sub : Finset.univ.biUnion F ⊆
      Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
    intro q hq
    obtain ⟨i, _, hqF⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqW, hinc⟩ := Finset.mem_filter.mp hqF
    exact Finset.mem_filter.mpr ⟨hWsub i hqW, hinc⟩
  have hsum_le : ∑ i : Fin 4, (F i).card ≤ 4 := by
    calc
      ∑ i : Fin 4, (F i).card = (Finset.univ.biUnion F).card := (Finset.card_biUnion hpd).symm
      _ ≤ (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card :=
        Finset.card_le_card hbu_sub
      _ = 4 := h4
  have hsum_exp : (F 0).card + (F 1).card + (F 2).card + (F 3).card ≤ 4 := by
    simpa [Fin.sum_univ_four] using hsum_le
  have h0 := hge1 0; have h1 := hge1 1; have h2 := hge1 2; have h3 := hge1 3
  intro i
  change (F i).card = 1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl <;> omega

lemma card_circles_le_mul_parts {Sstar X Y U' : Finset ℝ²}
    (hX0 : (0 : ℝ²) ∉ X) (hY0 : (0 : ℝ²) ∉ Y) (hdXY : Disjoint X Y)
    (hX : ∀ u ∈ U', ∃ q ∈ X, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
    (hY : ∀ u ∈ U', ∃ q ∈ Y, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) :
    U'.card ≤ X.card * Y.card := by
  let fx : ℝ² → ℝ² := fun u =>
    if h : u ∈ U' then (hX u h).choose else 0
  let fy : ℝ² → ℝ² := fun u =>
    if h : u ∈ U' then (hY u h).choose else 0
  let f : ℝ² → ℝ² × ℝ² := fun u => (fx u, fy u)
  have hmem : U'.image f ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [f, fx, dif_pos hu]; exact (hX u hu).choose_spec.1
    · simp only [f, fy, dif_pos hu]; exact (hY u hu).choose_spec.1
  have hinj : Set.InjOn f (U' : Set ℝ²) := by
    intro u1 hu1 u2 hu2 heq
    have hu1' : u1 ∈ U' := Finset.mem_coe.mp hu1
    have hu2' : u2 ∈ U' := Finset.mem_coe.mp hu2
    have hx : fx u1 = fx u2 := congrArg Prod.fst heq
    have hy : fy u1 = fy u2 := congrArg Prod.snd heq
    simp only [fx, dif_pos hu1', dif_pos hu2'] at hx
    simp only [fy, dif_pos hu1', dif_pos hu2'] at hy
    set q1 := (hX u1 hu1').choose
    set q2 := (hY u1 hu1').choose
    have hq1X : q1 ∈ X := (hX u1 hu1').choose_spec.1
    have hq2Y : q2 ∈ Y := (hY u1 hu1').choose_spec.1
    have hq1ne0 : q1 ≠ 0 := fun h => hX0 (h ▸ hq1X)
    have hq2ne0 : q2 ≠ 0 := fun h => hY0 (h ▸ hq2Y)
    have hq12 : q1 ≠ q2 := fun h => Finset.disjoint_left.mp hdXY hq1X (h ▸ hq2Y)
    have h1u1 : q1 0 ^ 2 + q1 1 ^ 2 = u1 0 * q1 0 + u1 1 * q1 1 := (hX u1 hu1').choose_spec.2
    have h2u1 : q2 0 ^ 2 + q2 1 ^ 2 = u1 0 * q2 0 + u1 1 * q2 1 := (hY u1 hu1').choose_spec.2
    have h1u2 : q1 0 ^ 2 + q1 1 ^ 2 = u2 0 * q1 0 + u2 1 * q1 1 := by
      rw [hx]; exact (hX u2 hu2').choose_spec.2
    have h2u2 : q2 0 ^ 2 + q2 1 ^ 2 = u2 0 * q2 0 + u2 1 * q2 1 := by
      rw [hy]; exact (hY u2 hu2').choose_spec.2
    exact OMA.R_Erdos101_erdos_101_R8_H2_R1.origin_circle_unique_of_pair
      hq1ne0 hq2ne0 hq12 h1u1 h2u1 h1u2 h2u2
  calc
    U'.card = (U'.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hmem
    _ = X.card * Y.card := Finset.card_product X Y

/-- Sharp universal density bound: `16 * |U'| ≤ |Sstar|^2` for any 4-partite origin-circle core. -/
theorem card_circles_sixteen_mul_le {Sstar U' : Finset ℝ²} {W : Fin 4 → Finset ℝ²}
    (h0 : (0 : ℝ²) ∉ Sstar)
    (hWsub : ∀ i, W i ⊆ Sstar)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hhit : ∀ u ∈ U', ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) :
    16 * U'.card ≤ Sstar.card ^ 2 := by
  have hne0 : ∀ i : Fin 4, (0 : ℝ²) ∉ W i := fun i h => h0 (hWsub i h)
  have hpair : ∀ i j : Fin 4, i ≠ j → U'.card ≤ (W i).card * (W j).card := fun i j hij =>
    card_circles_le_mul_parts (Sstar := Sstar) (hne0 i) (hne0 j) (hWdisj i j hij)
      (fun u hu => hhit u hu i) (fun u hu => hhit u hu j)
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide)
  have h23 := hpair 2 3 (by decide)
  have hsum_le : (W 0).card + (W 1).card + (W 2).card + (W 3).card ≤ Sstar.card := by
    have hpd : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint W := fun i _ j _ hij =>
      hWdisj i j hij
    have hsub : Finset.univ.biUnion W ⊆ Sstar := by
      intro q hq
      obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
      exact hWsub i hqi
    have hle : ∑ i : Fin 4, (W i).card ≤ Sstar.card := by
      rw [← Finset.card_biUnion hpd]
      exact Finset.card_le_card hsub
    simpa [Fin.sum_univ_four] using hle
  zify at h01 h02 h03 h12 h13 h23 hsum_le ⊢
  nlinarith [sq_nonneg (((W 0).card : ℤ) - ((W 1).card : ℤ)),
    sq_nonneg (((W 0).card : ℤ) - ((W 2).card : ℤ)),
    sq_nonneg (((W 0).card : ℤ) - ((W 3).card : ℤ)),
    sq_nonneg (((W 1).card : ℤ) - ((W 2).card : ℤ)),
    sq_nonneg (((W 1).card : ℤ) - ((W 3).card : ℤ)),
    sq_nonneg (((W 2).card : ℤ) - ((W 3).card : ℤ))]

lemma degree_le_part_card {Sstar U' : Finset ℝ²} {W : Fin 4 → Finset ℝ²}
    (h0 : (0 : ℝ²) ∉ Sstar) (hWsub : ∀ i, W i ⊆ Sstar)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hhit : ∀ u ∈ U', ∀ i : Fin 4, ∃ q ∈ W i, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
    {q : ℝ²} (hq : q ∈ W 0) :
    (U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ Sstar.card := by
  set F := U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  have hle := card_circles_le_mul_parts (Sstar := Sstar) (X := ({q} : Finset ℝ²)) (Y := W 1)
    (U' := F)
    (fun h => h0 (hWsub 0 ((Finset.mem_singleton.mp h) ▸ hq)))
    (fun h => h0 (hWsub 1 h))
    (Finset.disjoint_singleton_left.mpr fun h => Finset.disjoint_left.mp (hWdisj 0 1 (by decide)) hq h)
    (fun u hu => ⟨q, Finset.mem_singleton_self q, (Finset.mem_filter.mp hu).2⟩)
    (fun u hu => hhit u (Finset.mem_filter.mp hu).1 1)
  rw [Finset.card_singleton, one_mul] at hle
  exact hle.trans (Finset.card_le_card (hWsub 1))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8_H2_R1.H2 := by
  intro h1 h2 δ hδ
  by_cases hbig : 1 / 16 < δ
  · refine ⟨1, fun Sstar hN h0 _ W hWsub hWdisj _ U' hU' _ => ?_⟩
    have h16 := card_circles_sixteen_mul_le h0 hWsub hWdisj (fun u hu => (hU' u hu).2.2)
    have h16R : (16 : ℝ) * (U'.card : ℝ) ≤ (Sstar.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hSpos : (1 : ℝ) ≤ (Sstar.card : ℝ) := by exact_mod_cast hN
    have hS2 : (0 : ℝ) < (Sstar.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hle16 : δ ≤ 1 / 16 := not_lt.mp hbig
    obtain ⟨c, hc, hbucket⟩ := h1 δ hδ hle16
    obtain ⟨N2, hN2⟩ := h2 δ c hδ hle16 hc
    refine ⟨N2, fun Sstar hN h0 hle4 W hWsub hWdisj hWcard U' hU' hdeg => ?_⟩
    by_contra hge
    push Not at hge
    have hSnz : ∀ q ∈ Sstar, q ≠ 0 := fun q hq h => h0 (h ▸ hq)
    let circleInv : ℝ² → ℝ² := fun x =>
      (x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    set P : Finset ℝ² := Sstar.image circleInv
    let Ppart : Fin 4 → Finset ℝ² := fun i => (W i).image circleInv
    have hPcard : P.card = Sstar.card :=
      Finset.card_image_of_injOn (circleInv_injOn.mono (fun q hq => hSnz q hq))
    have hPpart_card : ∀ i : Fin 4, (Ppart i).card = (W i).card := fun i =>
      Finset.card_image_of_injOn (circleInv_injOn.mono (fun q hq => hSnz q (hWsub i hq)))
    have hP0 : (0 : ℝ²) ∉ P := by
      intro hmem
      obtain ⟨q, hqS, hqe⟩ := Finset.mem_image.mp hmem
      exact circleInv_ne_zero (hSnz q hqS) hqe
    have hPpart_sub : ∀ i : Fin 4, Ppart i ⊆ P := fun i => Finset.image_subset_image (hWsub i)
    have hPpart_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (Ppart i) (Ppart j) := by
      intro i j hij
      refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
      obtain ⟨qi, hqi, rfl⟩ := Finset.mem_image.mp hxi
      obtain ⟨qj, hqj, heq⟩ := Finset.mem_image.mp hxj
      have hqeq : qi = qj :=
        circleInv_injOn (hSnz qi (hWsub i hqi)) (hSnz qj (hWsub j hqj)) heq.symm
      exact Finset.disjoint_left.mp (hWdisj i j hij) hqi (hqeq ▸ hqj)
    have hfilt_card : ∀ (A : Finset ℝ²), A ⊆ Sstar → ∀ u : ℝ²,
        ((A.image circleInv).filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card =
        (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
      intro A hAS u
      have heq : (A.image circleInv).filter (fun x => u 0 * x 0 + u 1 * x 1 = 1) =
          (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image circleInv := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨q, hqA, rfl⟩, hpol⟩
          exact ⟨q, ⟨hqA, (inc_iff_polar_line (hSnz q (hAS hqA))).mpr hpol⟩, rfl⟩
        · rintro ⟨q, ⟨hqA, hinc⟩, rfl⟩
          exact ⟨⟨q, hqA, rfl⟩, (inc_iff_polar_line (hSnz q (hAS hqA))).mp hinc⟩
      rw [heq]
      exact Finset.card_image_of_injOn
        (circleInv_injOn.mono (fun q hq => hSnz q (hAS (Finset.mem_filter.mp hq).1)))
    have hPle4 : ∀ u : ℝ², u ≠ 0 →
        (P.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card ≤ 4 := by
      intro u hu
      rw [hfilt_card Sstar Finset.Subset.rfl u]
      exact hle4 u hu
    have hU'pol : ∀ u ∈ U', u ≠ 0 ∧
        (P.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 4 ∧
        ∀ i : Fin 4, ((Ppart i).filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 1 := by
      intro u hu
      obtain ⟨hu0, h4, hhit⟩ := hU' u hu
      refine ⟨hu0, ?_, ?_⟩
      · rw [hfilt_card Sstar Finset.Subset.rfl u]; exact h4
      · intro i
        rw [hfilt_card (W i) (hWsub i) u]
        exact part_fiber_eq_one hWsub hWdisj h4 hhit i
    have hdeg_pol : ∀ i : Fin 4, ∀ x ∈ Ppart i,
        δ * (P.card : ℝ) ≤ ((U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) := by
      intro i x hx
      obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hx
      have hfeq : U'.filter (fun u => u 0 * circleInv q 0 + u 1 * circleInv q 1 = 1) =
          U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
        ext u; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => (inc_iff_polar_line (hSnz q (hWsub i hqW))).symm
      rw [hfeq, hPcard]
      exact hdeg i q hqW
    have hP0_deg : ∀ x ∈ Ppart 0,
        δ * (P.card : ℝ) ≤ ((U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card : ℝ) ∧
        (U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card ≤ P.card := by
      intro x hx
      refine ⟨hdeg_pol 0 x hx, ?_⟩
      obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hx
      have hfeq : U'.filter (fun u => u 0 * circleInv q 0 + u 1 * circleInv q 1 = 1) =
          U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
        ext u; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => (inc_iff_polar_line (hSnz q (hWsub 0 hqW))).symm
      rw [hfeq, hPcard]
      exact degree_le_part_card h0 hWsub hWdisj (fun u hu => (hU' u hu).2.2) hqW
    obtain ⟨B, U'', D, hBsub, hU''sub, hDlo, hDhi, hBcard, hBD, hU''card, hU''hit, hBdeg⟩ :=
      hbucket P (Ppart 0) U' (hPpart_sub 0)
        (fun u hu => (hU'pol u hu).2.2 0) hP0_deg (hPcard.symm ▸ hge)
    have hPpart_ge : ∀ i : Fin 4, δ * (P.card : ℝ) ≤ ((Ppart i).card : ℝ) := fun i => by
      rw [hPcard, hPpart_card i]; exact hWcard i
    have hlt := hN2 P Ppart U' B U'' D (hPcard.symm ▸ hN) hP0 hPle4 hPpart_sub hPpart_disj
      hPpart_ge hU'pol hdeg_pol hBsub hU''sub hDlo hDhi hBcard hBD hU''hit hBdeg
    linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R2
