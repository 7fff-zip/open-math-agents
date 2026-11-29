import OMAStatements.S_arxiv_2601_03778

namespace Proof_S_arxiv_2601_03778

open OMA.S_arxiv_2601_03778

private abbrev V := Fin 28

/-- Each row lists the three neighbors of a vertex. Switching takes place in the
three cells on vertices 0–3, 4–7, and 8–11. The six vertices 12–17 each meet
two vertices in one cell, and switching replaces those two by their complement.
The two five-vertex caps start at vertices 18 and 23. -/
private def neighborhoods (switched : Bool) : Array (V × V × V) :=
  if switched then
    #[
      (4, 8, 17), (6, 9, 12), (7, 11, 12), (5, 10, 17),
      (0, 10, 15), (3, 8, 15), (1, 9, 13), (2, 11, 13),
      (0, 5, 16), (1, 6, 14), (3, 4, 16), (2, 7, 14),
      (1, 2, 18), (6, 7, 23), (9, 11, 15), (4, 5, 14),
      (8, 10, 17), (0, 3, 16), (12, 19, 20), (18, 21, 22),
      (18, 21, 22), (19, 20, 22), (19, 20, 21), (13, 24, 25),
      (23, 26, 27), (23, 26, 27), (24, 25, 27), (24, 25, 26)]
  else
    #[
      (4, 8, 12), (6, 9, 17), (7, 11, 17), (5, 10, 12),
      (0, 10, 13), (3, 8, 13), (1, 9, 15), (2, 11, 15),
      (0, 5, 14), (1, 6, 16), (3, 4, 14), (2, 7, 16),
      (0, 3, 18), (4, 5, 23), (8, 10, 15), (6, 7, 14),
      (9, 11, 17), (1, 2, 16), (12, 19, 20), (18, 21, 22),
      (18, 21, 22), (19, 20, 22), (19, 20, 21), (13, 24, 25),
      (23, 26, 27), (23, 26, 27), (24, 25, 27), (24, 25, 26)]

private def neighbors (switched : Bool) (v : V) : V × V × V :=
  (neighborhoods switched).getD v.val (0, 0, 0)

private def adjacent (switched : Bool) (v w : V) : Prop :=
  w = (neighbors switched v).1 ∨
  w = (neighbors switched v).2.1 ∨
  w = (neighbors switched v).2.2

private instance (b : Bool) (v w : V) : Decidable (adjacent b v w) :=
  inferInstanceAs (Decidable (w = (neighbors b v).1 ∨
    w = (neighbors b v).2.1 ∨ w = (neighbors b v).2.2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem adjacency_symmetric :
    ∀ (b : Bool) (v w : V), adjacent b v w → adjacent b w v := by
  decide +kernel

private theorem adjacency_irrefl : ∀ (b : Bool) (v : V), ¬ adjacent b v v := by
  decide +kernel

private def graph (b : Bool) : SimpleGraph V where
  Adj := adjacent b
  symm := ⟨adjacency_symmetric b⟩
  loopless := ⟨adjacency_irrefl b⟩

private theorem neighbors_distinct : ∀ (b : Bool) (v : V),
    (neighbors b v).1 ≠ (neighbors b v).2.1 ∧
    (neighbors b v).1 ≠ (neighbors b v).2.2 ∧
    (neighbors b v).2.1 ≠ (neighbors b v).2.2 := by
  decide +kernel

private theorem cubic (b : Bool) : Cubic (graph b) := by
  classical
  intro v
  have h : (graph b).neighborFinset v =
      {(neighbors b v).1, (neighbors b v).2.1, (neighbors b v).2.2} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rfl
  rcases neighbors_distinct b v with ⟨h₁, h₂, h₃⟩
  rw [SimpleGraph.degree, h]
  simp [h₁, h₂, h₃]

private def mateTable : V → V :=
  fun v => (#[4, 17, 7, 10, 0, 8, 9, 2, 5, 6, 3, 16, 18, 23, 15, 14, 11, 1, 12, 22, 21, 20, 19, 13, 27, 26, 25, 24] : Array V).getD v.val 0

private theorem good_matching :
    ∀ v : V, mateTable (mateTable v) = v ∧ adjacent false v (mateTable v) := by
  decide +kernel

private theorem hasMatching : HasPerfectMatching (graph false) :=
  ⟨mateTable, fun v => (good_matching v).1, fun v => (good_matching v).2⟩

/-- An odd set must contain a vertex whose mate is outside the set. -/
private theorem odd_set_escape (s : Finset V) (hs : Odd s.card) {mate : V → V}
    (hi : Function.Involutive mate) (hm : ∀ v, (graph true).Adj v (mate v)) :
    ∃ v ∈ s, mate v ∉ s := by
  classical
  by_contra! hclosed
  let M : (graph true).Subgraph :=
    { verts := ↑s
      Adj := fun v w => v ∈ s ∧ mate v = w
      adj_sub := by
        rintro v w ⟨_, rfl⟩
        exact hm v
      edge_vert := fun h => h.1
      symm := ⟨by
        rintro v w ⟨hv, rfl⟩
        exact ⟨hclosed v hv, hi v⟩⟩ }
  let inst : Fintype M.verts := inferInstanceAs (Fintype (↑s : Set V))
  have hM : M.IsMatching := by
    intro v hv
    exact ⟨mate v, ⟨hv, rfl⟩, fun _ hw => hw.2.symm⟩
  have he : Even s.card := by
    simpa [M] using @SimpleGraph.Subgraph.IsMatching.even_card _ _ _ inst hM
  exact Nat.not_even_iff_odd.mpr hs he

private def capA : Finset V := {18, 19, 20, 21, 22}
private def capB : Finset V := {23, 24, 25, 26, 27}
private def triA : Finset V := {1, 6, 9}
private def triB : Finset V := {2, 7, 11}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cap_boundary :
    ∀ v w : V, adjacent true v w →
      ((v ∈ capA → w ∉ capA → v = 18 ∧ w = 12) ∧
       (v ∈ capB → w ∉ capB → v = 23 ∧ w = 13)) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem triangle_boundary :
    ∀ v w : V, adjacent true v w →
      ((v ∈ triA → w ∉ triA → w = 12 ∨ w = 13 ∨ w = 14) ∧
       (v ∈ triB → w ∉ triB → w = 12 ∨ w = 13 ∨ w = 14)) := by
  decide +kernel

/-- The bridges to the caps force vertices 12 and 13 to be matched outside
the two triangles. Both triangles then need vertex 14. -/
private theorem noMatching : ¬ HasPerfectMatching (graph true) := by
  rintro ⟨mate, hi, hm⟩
  obtain ⟨a, ha, hma⟩ := odd_set_escape capA (by decide) hi hm
  obtain ⟨b, hb, hmb⟩ := odd_set_escape capB (by decide) hi hm
  obtain ⟨rfl, h12⟩ := (cap_boundary a (mate a) (hm a)).1 ha hma
  obtain ⟨rfl, h13⟩ := (cap_boundary b (mate b) (hm b)).2 hb hmb
  obtain ⟨c, hc, hmc⟩ := odd_set_escape triA (by decide) hi hm
  obtain ⟨d, hd, hmd⟩ := odd_set_escape triB (by decide) hi hm
  have reach (v : V) (h₁ : v ≠ 18) (h₂ : v ≠ 23)
      (h : mate v = 12 ∨ mate v = 13 ∨ mate v = 14) : mate v = 14 := by
    rcases h with h | h | h
    · exact (h₁ (hi.injective (h.trans h12.symm))).elim
    · exact (h₂ (hi.injective (h.trans h13.symm))).elim
    · exact h
  have bounds : ∀ (v : V), (v ∈ triA ∨ v ∈ triB) → v ≠ 18 ∧ v ≠ 23 := by
    decide +kernel
  have hc14 := reach c (bounds c (.inl hc)).1 (bounds c (.inl hc)).2
    ((triangle_boundary c (mate c) (hm c)).1 hc hmc)
  have hd14 := reach d (bounds d (.inr hd)).1 (bounds d (.inr hd)).2
    ((triangle_boundary d (mate d) (hm d)).2 hd hmd)
  have hdisj : ∀ v : V, v ∈ triA → v ∉ triB := by decide
  exact hdisj c hc (hi.injective (hc14.trans hd14.symm) ▸ hd)

private def adjacencyMatrix (b : Bool) : Matrix V V ℤ :=
  Matrix.of fun v w => if adjacent b v w then 1 else 0

/-- Twice the switching matrix. Its blocks on the cells are J - 2I,
and its block on the remaining vertices is 2I. -/
private def q : Matrix V V ℤ :=
  Matrix.of fun i j =>
    if i.val < 12 ∧ i.val / 4 = j.val / 4 then
      if i = j then -1 else 1
    else if i = j then 2 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem q_square_entries : ∀ i j : V, (q * q) i j = if i = j then 4 else 0 := by
  decide +kernel

private theorem sum_neighbors (b : Bool) (v : V) (f : V → ℤ) :
    (∑ w : V, if adjacent b v w then f w else 0) =
      f (neighbors b v).1 + (f (neighbors b v).2.1 + f (neighbors b v).2.2) := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (adjacent b v) =
      {(neighbors b v).1, (neighbors b v).2.1, (neighbors b v).2.2} := by
    ext w
    simp [adjacent]
  rw [h]
  rcases neighbors_distinct b v with ⟨h₁, h₂, h₃⟩
  simp [Finset.sum_insert, h₁, h₂, h₃]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem intertwine_check :
    ∀ i j : V,
      q (neighbors false i).1 j + (q (neighbors false i).2.1 j + q (neighbors false i).2.2 j) =
        q i (neighbors true j).1 + (q i (neighbors true j).2.1 + q i (neighbors true j).2.2) := by
  decide +kernel

private theorem intertwine_entries (i j : V) :
    (adjacencyMatrix false * q) i j = (q * adjacencyMatrix true) i j := by
  have hleft : (adjacencyMatrix false * q) i j =
      ∑ w : V, if adjacent false i w then q w j else 0 := by
    simp [Matrix.mul_apply, adjacencyMatrix, ite_mul]
  have hright : (q * adjacencyMatrix true) i j =
      ∑ w : V, if adjacent true j w then q i w else 0 := by
    simp only [Matrix.mul_apply, adjacencyMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact if_congr ⟨adjacency_symmetric true w j, adjacency_symmetric true j w⟩ rfl rfl
  rw [hleft, hright, sum_neighbors, sum_neighbors]
  exact intertwine_check i j

private theorem adjacency_charpoly (b : Bool) :
    adjacencyCharacteristicPolynomial (graph b) = (adjacencyMatrix b).charpoly := by
  unfold adjacencyCharacteristicPolynomial
  congr 1
  ext v w
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : adjacent b v w <;> simp [adjacencyMatrix, graph, h]

private theorem cospectral :
    adjacencyCharacteristicPolynomial (graph false) =
    adjacencyCharacteristicPolynomial (graph true) := by
  rw [adjacency_charpoly, adjacency_charpoly]
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  apply Polynomial.map_injective (f := f) (Int.cast_injective (α := ℚ))
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  let Q := q.map f
  let P := (1 / 4 : ℚ) • Q
  have hq : Q * Q = (4 : ℚ) • (1 : Matrix V V ℚ) := by
    have hsq : q * q = (4 : ℤ) • (1 : Matrix V V ℤ) := by
      ext i j
      rw [q_square_entries, Matrix.smul_apply, Matrix.one_apply]
      split <;> norm_num
    have hmap := congrArg (fun M : Matrix V V ℤ => M.map f) hsq
    rw [Matrix.map_mul] at hmap
    change Q * Q = _ at hmap
    rw [hmap]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split <;> norm_num [f]
  have hQP : Q * P = 1 := by
    rw [show P = (1 / 4 : ℚ) • Q from rfl, Matrix.mul_smul, hq, smul_smul]
    norm_num
  have hPQ : P * Q = 1 := by
    rw [show P = (1 / 4 : ℚ) • Q from rfl, Matrix.smul_mul, hq, smul_smul]
    norm_num
  have hcomm : (adjacencyMatrix false).map f * Q = Q * (adjacencyMatrix true).map f := by
    have hZ : adjacencyMatrix false * q = q * adjacencyMatrix true :=
      Matrix.ext intertwine_entries
    simpa [Q, Matrix.map_mul] using congrArg (fun M : Matrix V V ℤ => M.map f) hZ
  let A := (adjacencyMatrix false).map f
  let B := (adjacencyMatrix true).map f
  change A.charpoly = B.charpoly
  calc
    A.charpoly = (A * Q * P).charpoly := by rw [mul_assoc, hQP, mul_one]
    _ = (P * (A * Q)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = B.charpoly := by rw [show A * Q = Q * B from hcomm, ← mul_assoc, hPQ, one_mul]

end Proof_S_arxiv_2601_03778

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_03778.main := by
  exact open Proof_S_arxiv_2601_03778 in
    ⟨28, graph false, graph true, cubic false, cubic true,
      cospectral, hasMatching, noMatching⟩
