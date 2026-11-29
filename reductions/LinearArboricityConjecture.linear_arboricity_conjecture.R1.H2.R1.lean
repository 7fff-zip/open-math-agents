import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1 of the linear arboricity conjecture
-- Step R1.H2: maximum degree between 3 and 6.
--   H1: maximum degree at most 3 -> two linear forests (Akiyama-Exoo-Harary 1981; the cubic case is
--       merged as variants.cubic).
--   H2: maximum degree at most 5 -> three linear forests (Akiyama-Exoo-Harary for 4, Enomoto-Peroche
--       1984 for 5).
--   H3: a graph of maximum degree at most 2k (k >= 1) contains a linear forest whose removal leaves
--       maximum degree at most 2k - 1 (Petersen's 2-factor theorem on a 2k-regular supergraph, one edge
--       dropped per cycle).
-- main: degree 3 from H1; 4 and 5 from H2; 6 from H3 (k = 3) then H2, plus one forest.
-- Degrees are counted as `(G.neighborSet v).ncard`, so the hypotheses need no decidability instance.

open LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1

/-- Maximum degree at most 3: two linear forests. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 3) → HasLinearForestDecomposition G 2

/-- Maximum degree at most 5: three linear forests. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 5) → HasLinearForestDecomposition G 3

/-- Maximum degree at most `2k`: a linear forest whose removal lowers the maximum degree. -/
def H3 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 2 * k) →
    ∃ F : SimpleGraph V, F ≤ G ∧ IsLinearForest F ∧ ∀ v, ((G \ F).neighborSet v).ncard ≤ 2 * k - 1

/-- The number of neighbours of a vertex is at most the maximum degree. -/
lemma ncard_neighborSet_le_maxDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard ≤ G.maxDegree := by
  rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, G.card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree v

/-- A linear forest `F ≤ G` together with a decomposition of `G \ F` into `k` linear forests
gives a decomposition of `G` into `k + 1` linear forests (`F` is put first). -/
lemma hasLinearForestDecomposition_add_forest {V : Type} (G F : SimpleGraph V) (hFG : F ≤ G)
    (hF : IsLinearForest F) (k : ℕ) (h : HasLinearForestDecomposition (G \ F) k) :
    HasLinearForestDecomposition G (k + 1) := by
  obtain ⟨D, hD, hDadj⟩ := h
  refine ⟨Fin.cons F D, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hF, hFG⟩
    | succ j => exact ⟨(hD j).1, (hD j).2.trans sdiff_le⟩
  · intro u v
    constructor
    · intro huv
      by_cases hf : F.Adj u v
      · -- the edge lies in `F`, hence in no forest of `G \ F`
        refine ⟨0, by simpa using hf, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cons_succ] at hi
          exact absurd hf ((hD j).2 hi).2
      · -- the edge lies in `G \ F`, hence in exactly one of its forests
        obtain ⟨j, hj, hjuniq⟩ := (hDadj u v).mp ⟨huv, hf⟩
        refine ⟨j.succ, by simpa using hj, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact absurd (by simpa using hi) hf
        | succ j' =>
          simp only [Fin.cons_succ] at hi
          rw [hjuniq j' hi]
    · rintro ⟨i, hi, -⟩
      cases i using Fin.cases with
      | zero => exact hFG (by simpa using hi)
      | succ j =>
        simp only [Fin.cons_succ] at hi
        exact ((hD j).2 hi).1

-- Degree 3: H1 gives two forests. Degree 4 or 5: H2 gives three. Degree 6: H3 (k = 3) removes a
-- linear forest `F` leaving maximum degree 5, H2 splits the rest into three, and `F` is the fourth.
theorem main : H1 → H2 → H3 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H2 := by
  intro h1 h2 h3 V _ G _ hlo hhi
  have hdeg : ∀ v, (G.neighborSet v).ncard ≤ G.maxDegree := ncard_neighborSet_le_maxDegree G
  have key : ∀ m, HasLinearForestDecomposition G m → linearArboricity G ≤ m :=
    fun m hm => Nat.sInf_le hm
  rcases (by omega :
      G.maxDegree = 3 ∨ (4 ≤ G.maxDegree ∧ G.maxDegree ≤ 5) ∨ G.maxDegree = 6)
    with h | ⟨ha, hb⟩ | h
  · have e : (G.maxDegree + 2) / 2 = 2 := by omega
    rw [e]
    exact key 2 (h1 G fun v => (hdeg v).trans h.le)
  · have e : (G.maxDegree + 2) / 2 = 3 := by omega
    rw [e]
    exact key 3 (h2 G fun v => (hdeg v).trans hb)
  · have e : (G.maxDegree + 2) / 2 = 4 := by omega
    rw [e]
    obtain ⟨F, hFG, hF, hrest⟩ := h3 3 (by norm_num) G fun v => (hdeg v).trans h.le
    have hD : HasLinearForestDecomposition (G \ F) 3 :=
      h2 (G \ F) fun v => (hrest v).trans (by norm_num)
    exact key 4 (hasLinearForestDecomposition_add_forest G F hFG hF 3 hD)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1
