import OMAStatements.S_mo_302574
import Mathlib

-- Problem mo-302574: the condition "N-independent X inside M-spanning Y implies X is M-independent
-- and Y is N-spanning" is not equivalent to "every flat of N is a flat of M".
-- Upstream: https://mathoverflow.net/questions/302574
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Counterexample on {0, 1, 2}.  M: 0 is a coloop and 1, 2 are parallel (a set is independent iff
-- it does not contain both 1 and 2).  N: 0 and 1 are parallel and 2 is a loop (the independent
-- sets are the empty set, {0} and {1}).
-- * The condition holds: an N-independent set has at most one element, so it is M-independent;
--   an M-spanning set contains an M-base, every M-base contains the coloop 0, and {0} is an N-base.
-- * {2} = cl_N(empty) is a flat of N but not of M, since 1 lies in cl_M({2}).

namespace OMA.Proof302574

def f : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1
def g : Fin 3 → Fin 2 := fun i => if i = 2 then 1 else 0

noncomputable def M : Matroid (Fin 3) := (Matroid.freeOn (Set.univ : Set (Fin 2))).comap f
noncomputable def N : Matroid (Fin 3) :=
  (Matroid.uniqueBaseOn ({0} : Set (Fin 2)) Set.univ).comap g

theorem M_indep (I : Set (Fin 3)) : M.Indep I ↔ Set.InjOn f I := by
  unfold M
  rw [Matroid.comap_indep_iff, Matroid.freeOn_indep_iff]
  exact and_iff_right (Set.subset_univ _)

theorem N_indep (I : Set (Fin 3)) : N.Indep I ↔ (∀ x ∈ I, g x = 0) ∧ Set.InjOn g I := by
  unfold N
  rw [Matroid.comap_indep_iff, Matroid.uniqueBaseOn_indep_iff', Set.inter_univ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => h1 (Set.mem_image_of_mem g hx), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx

theorem M_ground : M.E = Set.univ := by
  unfold M
  rw [Matroid.comap_ground_eq, Matroid.freeOn_ground, Set.preimage_univ]

theorem N_ground : N.E = Set.univ := by
  unfold N
  rw [Matroid.comap_ground_eq, Matroid.uniqueBaseOn_ground, Set.preimage_univ]

theorem f_zero : ∀ b : Fin 3, f b = f 0 → b = 0 := by decide
theorem f_one_two : f 1 = f 2 := by decide
theorem g_zero : g 0 = 0 := by decide
theorem g_one : g 1 = 0 := by decide
theorem g_two : g 2 ≠ 0 := by decide

theorem condition : OMA.S_mo_302574.Condition M N := by
  intro X Y hXY hYE hNX hMY
  rw [N_indep] at hNX
  obtain ⟨hX0, hXinj⟩ := hNX
  have hXsub : X.Subsingleton :=
    fun x hx y hy => hXinj hx hy ((hX0 x hx).trans (hX0 y hy).symm)
  refine ⟨(M_indep X).mpr (hXsub.injOn f), ?_⟩
  obtain ⟨B, hB, hBY⟩ := hMY.exists_isBase_subset
  have h0B : (0 : Fin 3) ∈ B := by
    by_contra h0
    have hBinj : Set.InjOn f B := (M_indep B).mp hB.indep
    have hins : M.Indep (insert 0 B) := by
      rw [M_indep, Set.injOn_insert h0]
      refine ⟨hBinj, ?_⟩
      rintro ⟨b, hb, hfb⟩
      exact h0 (f_zero b hfb ▸ hb)
    have h1 := hB.eq_of_subset_indep hins (Set.subset_insert 0 B)
    exact h0 (h1 ▸ Set.mem_insert 0 B)
  have h0Y : (0 : Fin 3) ∈ Y := hBY h0B
  have hbase : N.IsBase {0} := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(N_indep _).mpr ⟨?_, Set.injOn_singleton _ _⟩, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact g_zero
    · intro I hI h0I
      show I ⊆ {0}
      intro x hx
      obtain ⟨hI0, hIinj⟩ := (N_indep I).mp hI
      have h0mem : (0 : Fin 3) ∈ I := h0I (Set.mem_singleton 0)
      have hx0 : x = 0 := hIinj hx h0mem ((hI0 x hx).trans (hI0 0 h0mem).symm)
      exact Set.mem_singleton_iff.mpr hx0
  exact hbase.spanning_of_superset (Set.singleton_subset_iff.mpr h0Y)
    (by rw [N_ground]; exact Set.subset_univ _)

theorem not_quotient : ¬ OMA.S_mo_302574.IsQuotient M N := by
  intro hq
  have hMF := hq _ (Matroid.isFlat_closure (M := N) ∅)
  have h2 : (2 : Fin 3) ∈ N.closure ∅ := by
    rw [N.empty_indep.mem_closure_iff]
    left
    rw [Matroid.dep_iff]
    refine ⟨?_, by rw [N_ground]; exact Set.subset_univ _⟩
    intro hind
    exact g_two (((N_indep _).mp hind).1 2 (Set.mem_insert 2 ∅))
  have h1 : (1 : Fin 3) ∉ N.closure ∅ := by
    rw [N.empty_indep.mem_closure_iff]
    rintro (hdep | hmem)
    · apply hdep.not_indep
      rw [N_indep]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx1 : x = 1 := by simpa using hx
        rw [hx1]; exact g_one
      · intro x hx y hy _
        have hx1 : x = 1 := by simpa using hx
        have hy1 : y = 1 := by simpa using hy
        rw [hx1, hy1]
    · exact hmem
  have h3 : (1 : Fin 3) ∈ M.closure (N.closure ∅) := by
    have hsub : M.closure {2} ⊆ M.closure (N.closure ∅) :=
      M.closure_subset_closure (Set.singleton_subset_iff.mpr h2)
    apply hsub
    have hind2 : M.Indep {2} := (M_indep _).mpr (Set.injOn_singleton _ _)
    rw [hind2.mem_closure_iff]
    left
    rw [Matroid.dep_iff]
    refine ⟨?_, by rw [M_ground]; exact Set.subset_univ _⟩
    intro hind
    have hinj := (M_indep _).mp hind
    have h12 : (1 : Fin 3) = 2 :=
      hinj (Set.mem_insert 1 {2}) (Set.mem_insert_of_mem 1 (Set.mem_singleton 2)) f_one_two
    exact absurd h12 (by decide)
  rw [hMF.closure] at h3
  exact h1 h3

end OMA.Proof302574

open OMA.Proof302574 in
theorem OMA.solution : type_of% @OMA.S_mo_302574.main := by
  intro h
  have h1 := h (Fin 3) M N (by rw [M_ground, N_ground]) (by rw [M_ground]; exact Set.finite_univ)
  exact not_quotient (h1.mp condition)
