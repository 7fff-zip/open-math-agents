import OMAStatements.S_mo_359928
import Mathlib

/-- The edge `e_j` of the counterexample: all finite sets of naturals not containing `j`. -/
def OMA.cexEdge (j : ℕ) : Set (Finset ℕ) := {A | j ∉ A}

/-- The counterexample hypergraph on `V = Finset ℕ`: the edges are `e_j` for `j : ℕ`. -/
def OMA.cexE : Set (Set (Finset ℕ)) := Set.range OMA.cexEdge

theorem OMA.cexE_cover : ⋃₀ OMA.cexE = Set.univ := by
  ext A
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset A
  exact ⟨OMA.cexEdge j, ⟨j, rfl⟩, hj⟩

/-- Every vertex lies in all but finitely many edges, and no edge is everything; hence a
partite family of edges only uses boundedly many indices. -/
theorem OMA.cex_bounded (E₁ : Set (Set (Finset ℕ))) (hp : OMA.S_mo_359928.IsPartite E₁) :
    ∃ N, ∀ j, OMA.cexEdge j ∈ E₁ → j < N := by
  by_contra hcon0
  have hcon : ∀ N, ∃ j, OMA.cexEdge j ∈ E₁ ∧ N ≤ j := by
    intro N
    by_contra hN
    refine hcon0 ⟨N, fun j hj => ?_⟩
    by_contra hlt
    exact hN ⟨j, hj, by omega⟩
  obtain ⟨𝔓, ⟨_, hU, _⟩, hs⟩ := hp
  obtain ⟨i, hi, _⟩ := hcon 0
  obtain ⟨j₁, hj₁E, hj₁⟩ := hcon (i + 1)
  have hv : ({i} : Finset ℕ) ∈ ⋃₀ 𝔓 := by
    rw [hU]
    refine ⟨OMA.cexEdge j₁, hj₁E, ?_⟩
    show j₁ ∉ ({i} : Finset ℕ)
    rw [Finset.mem_singleton]
    omega
  obtain ⟨P, hP, hvP⟩ := hv
  obtain ⟨w, hw⟩ := hs _ hi P hP
  have hwmem : w ∈ OMA.cexEdge i ∩ P := by rw [hw]; rfl
  obtain ⟨j₂, hj₂E, hj₂⟩ := hcon (i + 1 + (w.sup id + 1))
  obtain ⟨x, hx⟩ := hs _ hj₂E P hP
  have h1 : ({i} : Finset ℕ) ∈ OMA.cexEdge j₂ ∩ P := by
    refine ⟨?_, hvP⟩
    show j₂ ∉ ({i} : Finset ℕ)
    rw [Finset.mem_singleton]
    omega
  have h2 : w ∈ OMA.cexEdge j₂ ∩ P := by
    refine ⟨?_, hwmem.2⟩
    intro hmem
    have hle : id j₂ ≤ w.sup id := Finset.le_sup (f := id) hmem
    simp only [id] at hle
    omega
  rw [hx] at h1 h2
  have h3 : ({i} : Finset ℕ) = w := by
    rw [Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  have h4 : i ∉ w := hwmem.1
  rw [← h3] at h4
  exact h4 (Finset.mem_singleton_self i)

/-- Every initial segment `{e_0, ..., e_N}` is partite: pair `A` with `A ∆ {0, ..., N}`. -/
theorem OMA.cex_partite (N : ℕ) :
    OMA.S_mo_359928.IsPartite {e | ∃ j, j ≤ N ∧ e = OMA.cexEdge j} := by
  have hUmem : ∀ A : Finset ℕ,
      A ∈ ⋃₀ {e | ∃ j, j ≤ N ∧ e = OMA.cexEdge j} ↔ ∃ j, j ≤ N ∧ j ∉ A := by
    intro A
    constructor
    · rintro ⟨e, ⟨j, hj, rfl⟩, hA⟩
      exact ⟨j, hj, hA⟩
    · rintro ⟨j, hj, hA⟩
      exact ⟨OMA.cexEdge j, ⟨j, hj, rfl⟩, hA⟩
  refine ⟨{P | ∃ A, A ∈ ⋃₀ {e | ∃ j, j ≤ N ∧ e = OMA.cexEdge j} ∧
      P = {B | B ∈ ⋃₀ {e | ∃ j, j ≤ N ∧ e = OMA.cexEdge j} ∧
        (B = A ∨ B = symmDiff A (Finset.range (N + 1)))}}, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨∅, (hUmem ∅).2 ⟨0, Nat.zero_le _, Finset.notMem_empty 0⟩⟩
  · ext B
    constructor
    · rintro ⟨P, ⟨A, hA, rfl⟩, hB⟩
      exact hB.1
    · intro hB
      exact ⟨_, ⟨B, hB, rfl⟩, hB, Or.inl rfl⟩
  · rintro P ⟨A, hA, rfl⟩ Q ⟨B, hB, rfl⟩ hne
    rw [Set.disjoint_left]
    rintro C ⟨hCU, hC⟩ ⟨_, hC'⟩
    apply hne
    have key : ∀ D : Finset ℕ, (D = A ∨ D = symmDiff A (Finset.range (N + 1))) ↔
        (D = B ∨ D = symmDiff B (Finset.range (N + 1))) := by
      intro D
      rcases hC with h | h <;> rcases hC' with h' | h'
      · rw [← h, ← h']
      · have hA' : A = symmDiff B (Finset.range (N + 1)) := by rw [← h, h']
        have hB' : symmDiff A (Finset.range (N + 1)) = B := by
          rw [hA']; exact symmDiff_symmDiff_cancel_right _ _
        rw [hB', ← hA']
        exact or_comm
      · have hB' : B = symmDiff A (Finset.range (N + 1)) := by rw [← h', h]
        have hA' : symmDiff B (Finset.range (N + 1)) = A := by
          rw [hB']; exact symmDiff_symmDiff_cancel_right _ _
        rw [hA', ← hB']
        exact or_comm
      · have hAB : A = B := by
          have e1 : symmDiff (symmDiff A (Finset.range (N + 1))) (Finset.range (N + 1)) = A :=
            symmDiff_symmDiff_cancel_right _ _
          have e2 : symmDiff (symmDiff B (Finset.range (N + 1))) (Finset.range (N + 1)) = B :=
            symmDiff_symmDiff_cancel_right _ _
          rw [← e1, ← e2, ← h, ← h']
        rw [hAB]
    ext D
    exact and_congr_right fun _ => key D
  · rintro e ⟨j, hj, rfl⟩ P ⟨A, hA, rfl⟩
    have hjr : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    by_cases hjA : j ∈ A
    · refine ⟨symmDiff A (Finset.range (N + 1)), ?_⟩
      have hj' : j ∉ symmDiff A (Finset.range (N + 1)) := by
        rw [Finset.mem_symmDiff]
        tauto
      ext B
      constructor
      · rintro ⟨hjB, _, h | h⟩
        · exact absurd (h ▸ hjA) hjB
        · exact h
      · intro h
        have hB : B = symmDiff A (Finset.range (N + 1)) := h
        subst hB
        exact ⟨hj', (hUmem _).2 ⟨j, hj, hj'⟩, Or.inr rfl⟩
    · refine ⟨A, ?_⟩
      have hj' : j ∈ symmDiff A (Finset.range (N + 1)) := by
        rw [Finset.mem_symmDiff]
        tauto
      ext B
      constructor
      · rintro ⟨hjB, _, h | h⟩
        · exact h
        · exact absurd (h ▸ hj') hjB
      · intro h
        have hB : B = A := h
        subst hB
        exact ⟨hjA, hA, Or.inl rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359928.main) := by
  intro h
  obtain ⟨E₁, hE₁, hpart, hmax⟩ := h (Finset ℕ) OMA.cexE ⟨∅⟩ OMA.cexE_cover
  obtain ⟨N, hN⟩ := OMA.cex_bounded E₁ hpart
  refine hmax {e | ∃ j, j ≤ N ∧ e = OMA.cexEdge j} ?_ ?_ (OMA.cex_partite N)
  · rintro e ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨j, rfl⟩ := hE₁ he
      exact ⟨j, (hN j he).le, rfl⟩
    · intro hsub
      have hmem : OMA.cexEdge N ∈ E₁ := hsub ⟨N, le_rfl, rfl⟩
      exact lt_irrefl N (hN N hmem)
