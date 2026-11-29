import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

/-!
# Two pencils of four-point lines
Localize rich secants at two pivots and use them as the points at infinity
of the coordinate axes in a new affine chart.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1

open scoped Classical

/-- In the graph joining pairs in a common block, each block supplies an
edge-disjoint triangle. Triangle removal gives a positive density of triangles,
hence a positive density of edges with linearly many common neighbours.
Count pairs of common neighbours of these edges and average over the pair
of pivots. Each block accounts for at most six unordered edges. Deleting
four exceptional vertices then costs at most linearly many blocks by linearity. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (U : Finset α) (C : Finset β) (B : β → Finset α),
      N ≤ U.card → ε * (U.card : ℝ) ^ 2 ≤ C.card →
      (∀ n ∈ C, B n ⊆ U ∧ (B n).card = 4) →
      (∀ n ∈ C, ∀ m ∈ C, ∀ x ∈ B n, ∀ y ∈ B n,
        x ≠ y → x ∈ B m → y ∈ B m → n = m) →
      let adj := fun x y => x ≠ y ∧ ∃ n ∈ C, x ∈ B n ∧ y ∈ B n
      ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ ∀ T : Finset α, T.card ≤ 4 →
        δ * (U.card : ℝ) ^ 2 ≤
          (C.filter (fun n => Disjoint (B n) T ∧
            2 ≤ ((B n).filter (fun x => adj p x ∧ adj q x)).card)).card

/-- Change projective chart so that the line through the pivots is the line
at infinity and the pivots are the vertical and horizontal directions.
Its points in U form the exceptional set T. A rich line through either pivot
leaves three affine points. A block missing T survives with all four points
and admits a slope and intercept distinct from those of every other such block. -/
def H2 : Prop :=
  ∀ (U C : Finset (Fin 3 → ℝ)),
    let canon := fun n : Fin 3 → ℝ =>
      n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))
    let B := fun n : Fin 3 → ℝ =>
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    let adj := fun x y => x ≠ y ∧ ∃ n ∈ C, x ∈ B n ∧ y ∈ B n
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n, canon n → (B n).card ≤ 4) →
    (∀ n ∈ C, canon n ∧ (B n).card = 4) →
    ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
    ∃ (T : Finset (Fin 3 → ℝ)) (P L : Finset (ℝ × ℝ)),
      T.card ≤ 4 ∧ P.card ≤ U.card ∧ U.card ≤ P.card + 4 ∧
      (C.filter (fun n => Disjoint (B n) T ∧
        2 ≤ ((B n).filter (fun x => adj p x ∧ adj q x)).card)).card ≤ L.card ∧
      (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
        (P.filter (fun v => v.2 = a)).card ≤ 3) ∧
      (∀ a b : ℝ, (P.filter (fun v => v.2 = a * v.1 + b)).card ≤ 4) ∧
      ∀ l ∈ L,
        let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
        F.card = 4 ∧ 2 ≤ (F.filter (fun v =>
          (P.filter (fun w => w.1 = v.1)).card = 3 ∧
          (P.filter (fun w => w.2 = v.2)).card = 3)).card

/-- Sparse-grid secant estimate. Count only secants having two witnesses
which each occupy both a full three-point row and a full three-point column. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ P L : Finset (ℝ × ℝ), N ≤ P.card →
    (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
      (P.filter (fun v => v.2 = a)).card ≤ 3) →
    (∀ a b : ℝ, (P.filter (fun v => v.2 = a * v.1 + b)).card ≤ 4) →
    (∀ l ∈ L,
      let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
      F.card = 4 ∧ 2 ≤ (F.filter (fun v =>
        (P.filter (fun w => w.1 = v.1)).card = 3 ∧
        (P.filter (fun w => w.2 = v.2)).card = 3)).card) →
    (L.card : ℝ) < δ * (P.card : ℝ) ^ 2

set_option maxHeartbeats 230000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R1.H3 := by
  intro hloc hchart hgrid η c hη _
  obtain ⟨δ, hδ, N, hN⟩ := hloc η hη
  obtain ⟨M, hM⟩ := hgrid δ hδ
  refine ⟨max N (M + 4), ?_⟩
  intro U C W D hsize hsphere hcap hfour _ _ _ _ _ _ _ _ _
  apply lt_of_not_ge
  intro hdense
  let B := fun n : Fin 3 → ℝ =>
    U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
  have hB : ∀ n ∈ C, B n ⊆ U ∧ (B n).card = 4 :=
    fun n hn => ⟨Finset.filter_subset _ _, (hfour n hn).2⟩
  have inc {n x} (hx : x ∈ B n) :
      n 0 * x 0 + n 1 * x 1 + n 2 * (1 - x 2) = 0 :=
    (Finset.mem_filter.mp hx).2
  have hlin : ∀ n ∈ C, ∀ m ∈ C, ∀ x ∈ B n, ∀ y ∈ B n,
      x ≠ y → x ∈ B m → y ∈ B m → n = m := by
    intro n hn m hm x hx y hy hxy hxm hym
    exact OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts
      (hsphere x ((hB n hn).1 hx)) (hsphere y ((hB n hn).1 hy)) hxy
      (hfour n hn).1 (hfour m hm).1
      (inc hx) (inc hy) (inc hxm) (inc hym)
  obtain ⟨p, hp, q, hq, hpq, hkeep⟩ :=
    hN _ _ U C B ((le_max_left _ _).trans hsize) hdense hB hlin
  obtain ⟨T, P, L, hT, hPU, hUP, hL, haxes, hlines, hwitness⟩ :=
    hchart U C hsphere hcap hfour p hp q hq hpq
  have hlarge := (le_max_right N (M + 4)).trans hsize
  have hPM : M ≤ P.card := by omega
  have hsmall := hM P L hPM haxes hlines hwitness
  have hlower : δ * (U.card : ℝ) ^ 2 ≤ (L.card : ℝ) :=
    (hkeep T hT).trans (Nat.cast_le.mpr hL)
  have hmono : δ * (P.card : ℝ) ^ 2 ≤ δ * (U.card : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hPU) 2) hδ.le
  exact (hsmall.trans_le hmono).not_ge hlower

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1
