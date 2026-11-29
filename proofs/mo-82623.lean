import OMAStatements.S_mo_82623
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order

namespace OMA.P_mo_82623

/-- The points `(1/2)^k`. -/
noncomputable def p (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma p_pos (k : ℕ) : 0 < p k := by unfold p; positivity

lemma p_inj : Function.Injective p := by
  intro a b h
  unfold p at h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h

/-- `A i` omits the points `p k` with `k > i`. -/
def A (i : ℕ) : Set ℝ := {x | ∀ k, i < k → x ≠ p k}

/-- `f x` holds iff `x` is none of the points `p k` (Sierpinski space `Prop`). -/
def f (x : ℝ) : Prop := ∀ k, x ≠ p k

lemma chain (i j : ℕ) : A i ⊆ A j ∨ A j ⊆ A i := by
  rcases le_total i j with h | h
  · exact Or.inl fun x hx k hk => hx k (lt_of_le_of_lt h hk)
  · exact Or.inr fun x hx k hk => hx k (lt_of_le_of_lt h hk)

lemma cover : (⋃ i, A i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : ∃ k, x = p k
  · obtain ⟨k, rfl⟩ := hx
    exact Set.mem_iUnion.2 ⟨k, fun m hm h => (ne_of_lt hm) (p_inj h)⟩
  · push Not at hx
    exact Set.mem_iUnion.2 ⟨0, fun m _ => hx m⟩

lemma dense (i : ℕ) : Dense (A i) := by
  have h : Dense (Set.range p)ᶜ := (Set.countable_range p).dense_compl ℝ
  refine h.mono ?_
  intro x hx k _ hxk
  exact hx ⟨k, hxk.symm⟩

lemma cont (i : ℕ) : ContinuousOn f (A i) := by
  let g : ℝ → Prop := fun x => ∀ k, k ≤ i → x ≠ p k
  have hg : Continuous g := by
    rw [continuous_Prop]
    have hfin : (Set.image p (Set.Iic i)).Finite := (Set.finite_Iic i).image p
    have : {x | g x} = (Set.image p (Set.Iic i))ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_Iic, not_exists,
        not_and, g]
      constructor
      · intro h k hk hx; exact h k hk hx.symm
      · intro h k hk hx; exact h k hk hx.symm
    rw [this]
    exact hfin.isClosed.isOpen_compl
  refine hg.continuousOn.congr ?_
  intro x hx
  show (∀ k, x ≠ p k) = (∀ k, k ≤ i → x ≠ p k)
  apply propext
  constructor
  · intro h k _; exact h k
  · intro h k
    rcases le_or_gt k i with hk | hk
    · exact h k hk
    · exact hx k hk

lemma not_cont : ¬ Continuous f := by
  intro hf
  have ho : IsOpen {x | f x} := continuous_Prop.1 hf
  have h0 : (0 : ℝ) ∈ {x | f x} := fun k h => (ne_of_lt (p_pos k)) h
  have ht : Filter.Tendsto p Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := (ht.eventually (ho.mem_nhds h0)).exists
  exact hk k rfl

end OMA.P_mo_82623

open OMA.P_mo_82623 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82623.main) := by
  intro h
  exact not_cont (h ℝ Prop ℕ A f chain cover dense cont)
