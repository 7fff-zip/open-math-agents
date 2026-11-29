import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R6.H2.R2.H2: few C-free sequences force a small dominating set.
-- Suppose that for every P inside V with |P| <= m at least q points of V are dominated by no y of
-- P. Then a C-free sequence of length j < m, with image P, extends at its end by any of these at
-- least q points and stays C-free, and different extensions are different sequences, so by
-- induction there are at least q ^ j C-free sequences of length j for every j <= m, contradicting
-- the hypothesis for j = m. Hence some P with |P| <= m leaves fewer than q undominated points.

namespace OMAStepE101GreedySeq

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The `C`-free sequences of length `j` with entries in `V`. -/
def seqs (V : Finset X) (C : X → X → Prop) [DecidableRel C] (j : ℕ) : Finset (Fin j → X) :=
  Finset.univ.filter (fun f => (∀ i, f i ∈ V) ∧ ∀ i i', i < i' → ¬ C (f i) (f i'))

/-- The points of `V` dominated by no point of `P`. -/
def free (V : Finset X) (C : X → X → Prop) [DecidableRel C] (P : Finset X) : Finset X :=
  V.filter (fun x => ∀ y ∈ P, ¬ C y x)

theorem grow (V : Finset X) (C : X → X → Prop) [DecidableRel C] (m q : ℕ)
    (h : ∀ P ⊆ V, P.card ≤ m → q ≤ (free V C P).card) :
    ∀ j, j ≤ m → q ^ j ≤ (seqs V C j).card := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero]
    apply Finset.card_pos.mpr
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp only [seqs, mem_filter, mem_univ, true_and]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hsub : ((seqs V C j).sigma (fun f => free V C (Finset.univ.image f))).card ≤
        (seqs V C (j + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun p => Fin.snoc (α := fun _ => X) p.1 p.2)
      · intro p hp
        obtain ⟨hf, hx⟩ := mem_sigma.mp (mem_coe.mp hp)
        have hf' := (mem_filter.mp hf).2
        have hx' := mem_filter.mp hx
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
        · intro i
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · simp only [Fin.snoc_last]
            exact hx'.1
          · simp only [Fin.snoc_castSucc]
            exact hf'.1 i0
        · intro i i' hii'
          induction i' using Fin.lastCases with
          | last =>
            induction i using Fin.lastCases with
            | last => exact absurd hii' (lt_irrefl _)
            | cast i0 =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact hx'.2 (p.1 i0) (mem_image.mpr ⟨i0, mem_univ _, rfl⟩)
          | cast i1 =>
            induction i using Fin.lastCases with
            | last =>
              exfalso
              have := Fin.castSucc_lt_last i1
              exact absurd (hii'.trans this) (lt_irrefl _)
            | cast i0 =>
              simp only [Fin.snoc_castSucc]
              exact hf'.2 i0 i1 (Fin.castSucc_lt_castSucc_iff.mp hii')
      · intro p _ p' _ hpp
        have hpp' : Fin.snoc (α := fun _ => X) p.1 p.2 = Fin.snoc (α := fun _ => X) p'.1 p'.2 := hpp
        have h1 : p.1 = p'.1 := by
          have := congrArg Fin.init hpp'
          simpa only [Fin.init_snoc] using this
        have h2 : p.2 = p'.2 := by
          have := congrFun hpp' (Fin.last j)
          simpa only [Fin.snoc_last] using this
        exact Sigma.ext h1 (heq_of_eq h2)
    rw [card_sigma] at hsub
    have hlow : ∑ f ∈ seqs V C j, q ≤ ∑ f ∈ seqs V C j, (free V C (Finset.univ.image f)).card := by
      apply sum_le_sum
      intro f hf
      apply h
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact ((mem_filter.mp hf).2.1 i)
      · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin j)).card := card_image_le
          _ = j := by simp
          _ ≤ m := by omega
    rw [sum_const, smul_eq_mul] at hlow
    calc q ^ (j + 1) = q ^ j * q := pow_succ q j
      _ ≤ (seqs V C j).card * q := Nat.mul_le_mul_right q hprev
      _ ≤ _ := hlow
      _ ≤ _ := hsub

theorem greedy (V : Finset X) (C : X → X → Prop) [DecidableRel C] (m q : ℕ)
    (hsmall : ({f : Fin m → X | (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j)} : Set _).ncard <
      q ^ m) :
    ∃ P ⊆ V, ∃ R : Finset X, P.card ≤ m ∧ R.card < q ∧ ∀ x ∈ V, x ∉ R → ∃ y ∈ P, C y x := by
  by_contra hno
  have hfree : ∀ P ⊆ V, P.card ≤ m → q ≤ (free V C P).card := by
    intro P hP hPm
    by_contra hlt
    apply hno
    refine ⟨P, hP, free V C P, hPm, not_le.mp hlt, fun x hx hxR => ?_⟩
    by_contra hdom
    apply hxR
    refine mem_filter.mpr ⟨hx, fun y hy hC => hdom ⟨y, hy, hC⟩⟩
  have hgrow := grow V C m q hfree m le_rfl
  have hset : ({f : Fin m → X | (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j)} : Set _) =
      ((seqs V C m : Finset (Fin m → X)) : Set (Fin m → X)) := by
    ext f
    simp [seqs]
  rw [hset, Set.ncard_coe_finset] at hsmall
  omega

end OMAStepE101GreedySeq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2.H2 := by
  intro X _ V C m q h
  classical
  exact OMAStepE101GreedySeq.greedy V C m q h
