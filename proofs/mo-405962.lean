import OMAStatements.S_mo_405962
import Mathlib

/-- A permutation of `Fin 7` given by explicit tables for the map and its inverse. -/
def OMA.mkP (f g : Fin 7 → Fin 7) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 7) := ⟨f, g, h1, h2⟩

/-- The covers of the run: each is a 3-cycle together with a 4-cycle. -/
def OMA.sg : ℕ → Equiv.Perm (Fin 7)
  | 0 => OMA.mkP ![1,5,0,4,6,2,3] ![2,0,5,6,3,1,4] (by decide) (by decide)
  | 1 => OMA.mkP ![1,2,0,4,6,3,5] ![2,0,1,5,3,6,4] (by decide) (by decide)
  | 2 => OMA.mkP ![4,2,5,1,6,3,0] ![6,3,1,5,0,2,4] (by decide) (by decide)
  | 3 => OMA.mkP ![1,6,3,5,2,4,0] ![6,0,4,2,5,3,1] (by decide) (by decide)
  | 4 => OMA.mkP ![1,6,3,4,5,2,0] ![6,0,5,2,3,4,1] (by decide) (by decide)
  | 5 => OMA.mkP ![3,4,6,2,5,1,0] ![6,5,3,0,1,4,2] (by decide) (by decide)
  | 6 => OMA.mkP ![2,4,6,5,3,1,0] ![6,5,0,4,1,3,2] (by decide) (by decide)
  | 7 => OMA.mkP ![5,3,6,4,1,2,0] ![6,4,5,1,3,0,2] (by decide) (by decide)
  | 8 => OMA.mkP ![4,2,6,5,3,0,1] ![5,6,1,4,0,3,2] (by decide) (by decide)
  | 9 => OMA.mkP ![3,5,6,4,0,2,1] ![4,6,5,0,3,1,2] (by decide) (by decide)
  | _ => OMA.mkP ![3,2,6,5,0,4,1] ![4,6,1,0,5,3,2] (by decide) (by decide)

/-- The vertex `i` whose cover edge `s(i, σ k i)` is deleted at step `k`. -/
def OMA.iv : ℕ → Fin 7
  | 0 => 6
  | 1 => 6
  | 2 => 4
  | 3 => 4
  | 4 => 0
  | 5 => 3
  | 6 => 0
  | 7 => 6
  | 8 => 5
  | 9 => 5
  | _ => 0

/-- The graphs of the run. -/
def OMA.Gr : ℕ → SimpleGraph (Fin 7)
  | 0 => ⊤
  | k + 1 => (OMA.Gr k).deleteEdges {s(OMA.iv k, OMA.sg k (OMA.iv k))}

/-- Boolean adjacency of `OMA.Gr k`. -/
def OMA.adjB : ℕ → Fin 7 → Fin 7 → Bool
  | 0, a, b => decide (a ≠ b)
  | k + 1, a, b => OMA.adjB k a b &&
      !(decide (a = OMA.iv k ∧ b = OMA.sg k (OMA.iv k)) ||
        decide (a = OMA.sg k (OMA.iv k) ∧ b = OMA.iv k))

theorem OMA.adj_iff (k : ℕ) (a b : Fin 7) : (OMA.Gr k).Adj a b ↔ OMA.adjB k a b = true := by
  induction k with
  | zero => simp [OMA.Gr, OMA.adjB]
  | succ k ih =>
    simp only [OMA.Gr, OMA.adjB, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, ih,
      Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or]

theorem OMA.covers : ∀ k ≤ 10, ∀ i : Fin 7,
    OMA.sg k i ≠ i ∧ OMA.sg k (OMA.sg k i) ≠ i ∧ OMA.adjB k i (OMA.sg k i) = true := by
  decide +kernel

theorem OMA.noncyc : ∀ k ≤ 10, ∃ x y : Fin 7,
    OMA.sg k x ≠ x ∧ OMA.sg k (OMA.sg k (OMA.sg k x)) = x ∧
      OMA.sg k (OMA.sg k (OMA.sg k y)) ≠ y := by
  decide +kernel

/-- Boolean adjacency of the last graph `OMA.Gr 10` with the cover edge at `i` deleted. -/
def OMA.hB (i a b : Fin 7) : Bool :=
  OMA.adjB 10 a b &&
    !(decide (a = i ∧ b = OMA.sg 10 i) || decide (a = OMA.sg 10 i ∧ b = i))

theorem OMA.h_iff (i a b : Fin 7) :
    ((OMA.Gr 10).deleteEdges {s(i, OMA.sg 10 i)}).Adj a b ↔ OMA.hB i a b = true := by
  simp only [OMA.hB, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, OMA.adj_iff,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or]

/-- In a cover, `τ v` and `τ.symm v` are two distinct neighbours of `v`. -/
theorem OMA.nb {H : SimpleGraph (Fin 7)} {τ : Equiv.Perm (Fin 7)}
    (hτ : OMA.S_mo_405962.IsCover H τ) (v : Fin 7) :
    H.Adj v (τ v) ∧ H.Adj v (τ.symm v) ∧ τ v ≠ τ.symm v := by
  have h1 := (hτ (τ.symm v)).2.2
  have h2 := (hτ (τ.symm v)).2.1
  rw [Equiv.apply_symm_apply] at h1 h2
  exact ⟨(hτ v).2.2, h1.symm, h2⟩

/-- The vertex `u` has at most one neighbour in the last graph with the cover edge at `i`
deleted. -/
def OMA.uniq (i u : Fin 7) : Bool :=
  decide (∀ x y : Fin 7, OMA.hB i u x = true → OMA.hB i u y = true → x = y)

/-- Any two distinct neighbours of `u` in the last graph with the cover edge at `i` deleted
include the vertex `1`. -/
def OMA.hub (i u : Fin 7) : Bool :=
  decide (∀ x y : Fin 7, x ≠ y → OMA.hB i u x = true → OMA.hB i u y = true → x = 1 ∨ y = 1)

/-- Local obstructions in the last graph with the cover edge at `i` deleted: either some vertex
has at most one neighbour, or each of the vertices `2`, `6`, `5` has at most two neighbours, one
of which is the vertex `1`. -/
theorem OMA.cert : ∀ i : Fin 7, (∃ u : Fin 7, OMA.uniq i u = true) ∨
    (OMA.hub i 2 = true ∧ OMA.hub i 6 = true ∧ OMA.hub i 5 = true) := by
  decide +kernel

theorem OMA.pig : ∀ P Q : Fin 7, (2 = P ∨ 2 = Q) → (6 = P ∨ 6 = Q) → (5 = P ∨ 5 = Q) → False := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_405962.main := by
  intro h
  have hrun : OMA.S_mo_405962.IsRun 10 OMA.Gr OMA.sg := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro k hk i
      obtain ⟨h1, h2, h3⟩ := OMA.covers k hk i
      exact ⟨h1, h2, (OMA.adj_iff k _ _).2 h3⟩
    · intro k _
      exact ⟨OMA.iv k, rfl⟩
    · rintro i ⟨τ, hτ⟩
      have hN : ∀ v, OMA.hB i v (τ v) = true ∧ OMA.hB i v (τ.symm v) = true ∧
          τ v ≠ τ.symm v := by
        intro v
        obtain ⟨a, b, c⟩ := OMA.nb hτ v
        exact ⟨(OMA.h_iff i _ _).1 a, (OMA.h_iff i _ _).1 b, c⟩
      rcases OMA.cert i with ⟨u, hu⟩ | ⟨g2, g6, g5⟩
      · obtain ⟨a, b, c⟩ := hN u
        unfold OMA.uniq at hu
        rw [decide_eq_true_eq] at hu
        exact c (hu _ _ a b)
      · have key : ∀ u : Fin 7, OMA.hub i u = true → (u = τ.symm 1 ∨ u = τ 1) := by
          intro u hu
          obtain ⟨a, b, c⟩ := hN u
          unfold OMA.hub at hu
          rw [decide_eq_true_eq] at hu
          rcases hu _ _ c a b with hw | hw
          · left; rw [← hw, Equiv.symm_apply_apply]
          · right; rw [← hw, Equiv.apply_symm_apply]
        exact OMA.pig _ _ (key 2 g2) (key 6 g6) (key 5 g5)
  obtain ⟨k, hk, hc⟩ := h 7 10 OMA.Gr OMA.sg (by norm_num) hrun
  obtain ⟨x, y, hx1, hx2, hy⟩ := OMA.noncyc k hk
  have h1 : OMA.sg k ^ 3 = 1 := hc.pow_eq_one_iff.2 ⟨x, hx1, hx2⟩
  have h2 : (OMA.sg k ^ 3) y = y := by rw [h1]; rfl
  exact hy h2
