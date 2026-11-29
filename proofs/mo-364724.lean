import OMAStatements.S_mo_364724
import Mathlib.Data.Fin.Init
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
The graph is a Cayley graph of the five-dimensional vector space over
`𝔽₂`. The longest distance from zero is three, uniquely attained at 25.
The Walsh character indexed by 24 has eigenvalue four and takes value one
at both zero and 25. The Walsh characters span the vertex functions, and
all the nonconstant characters have eigenvalue at most four.
-/

open scoped BigOperators
open OMA.S_mo_364724

namespace OMA.P_mo_364724

abbrev V := Fin 32

def add (a b : V) : V := a ^^^ b

private theorem add_assoc (a b c : V) : add (add a b) c = add a (add b c) :=
  Fin.xor_assoc (n := 5) rfl a b c

private theorem add_comm (a b : V) : add a b = add b a := Fin.xor_comm a b

@[simp] private theorem add_zero (a : V) : add a 0 = a := Fin.xor_zero a

@[simp] private theorem add_self (a : V) : add a a = 0 := Fin.xor_self a

@[simp] private theorem zero_add (a : V) : add 0 a = a := by rw [add_comm, add_zero]

def generators : List V := [2, 4, 5, 21, 22, 23, 24, 26, 30, 31]

def adjacent (u v : V) : Prop := add u v ∈ generators

instance : DecidableRel adjacent := fun _ _ => inferInstanceAs (Decidable (_ ∈ generators))

def graph : SimpleGraph V where
  Adj := adjacent
  symm := ⟨fun {u v} h => by simpa only [adjacent, add_comm v u] using h⟩
  loopless := ⟨fun u => by show add u u ∉ generators; simp [generators]⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacent)

private theorem translations_involutive (k u : V) : add k (add k u) = u := by
  rw [← add_assoc, add_self, zero_add]

private theorem translations_preserve (k u v : V) :
    graph.Adj (add k u) (add k v) ↔ graph.Adj u v := by
  change add (add k u) (add k v) ∈ generators ↔ add u v ∈ generators
  rw [← add_assoc (add k u) k v, add_comm (add k u) k, translations_involutive]

def translate (s : V) : graph ≃g graph where
  toEquiv :=
    { toFun := add s
      invFun := add s
      left_inv := translations_involutive s
      right_inv := translations_involutive s }
  map_rel_iff' := translations_preserve s _ _

private theorem transitive : ∀ u v, ∃ t : graph ≃g graph, t u = v := by
  intro u v
  refine ⟨translate (add u v), ?_⟩
  change add (add u v) u = v
  rw [add_comm u v, add_assoc, add_self, add_zero]

private theorem within_translate (t : graph ≃g graph) (d : ℕ) (u v : V) :
    within graph d (t u) (t v) = within graph d u v := by
  induction d generalizing u v with
  | zero => simp [within, t.injective.eq_iff]
  | succ d ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [within, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro (h | ⟨z, huz, hzv⟩)
      · exact Or.inl (t.injective h)
      · let w := t.symm z
        have hw : t w = z := t.apply_symm_apply z
        rw [← hw] at huz hzv
        exact Or.inr ⟨w, t.map_rel_iff.mp huz, (Bool.eq_iff_iff.mp (ih w v)).mp hzv⟩
    · rintro (h | ⟨w, huw, hwv⟩)
      · exact Or.inl (congrArg t h)
      · exact Or.inr ⟨t w, t.map_rel_iff.mpr huw, (Bool.eq_iff_iff.mp (ih w v)).mpr hwv⟩

set_option maxHeartbeats 2000000 in
private theorem zero_distances :
    within graph 3 0 25 = true ∧ within graph 2 0 25 = false ∧
      ∀ v : V, v ≠ 25 → within graph 2 0 v = true := by
  decide +kernel

private theorem antipodes (u : V) :
    ∃ d : ℕ, within graph (d + 1) u (translate 25 u) = true ∧
      within graph d u (translate 25 u) = false ∧
      ∀ v, v ≠ translate 25 u → within graph d u v = true := by
  have h₀ : translate u 0 = u := add_zero u
  have h₂₅ : translate u 25 = translate 25 u := add_comm u 25
  have ht (d : ℕ) : within graph d u (translate 25 u) = within graph d 0 25 := by
    simpa only [h₀, h₂₅] using within_translate (translate u) d 0 25
  refine ⟨2, (ht 3).trans zero_distances.1, (ht 2).trans zero_distances.2.1, ?_⟩
  intro v hne
  obtain ⟨w, rfl⟩ := (translate u).surjective v
  have h : within graph 2 u (translate u w) = within graph 2 0 w := by
    simpa only [h₀] using within_translate (translate u) 2 0 w
  refine h.trans (zero_distances.2.2 w ?_)
  intro hw
  exact hne (hw ▸ h₂₅)

def sign (s v : V) : ℤ :=
  if ((List.range 5).filter fun i => (s.val &&& v.val).testBit i).length % 2 = 0
    then 1 else -1

def eigen (s : V) : ℤ := ∑ v : V, if graph.Adj 0 v then sign s v else 0

def character (s v : V) : ℝ := (sign s v : ℝ)

set_option maxHeartbeats 3000000 in
private theorem orthogonal_int :
    ∀ v w : V, (∑ s : V, sign s v * sign s w) = if v = w then 32 else 0 := by
  decide +kernel

private theorem orthogonal (v w : V) :
    (∑ s : V, character s v * character s w) = if v = w then 32 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (orthogonal_int v w)
  simpa [character, Int.cast_sum, Int.cast_mul, apply_ite] using h

set_option maxHeartbeats 3000000 in
private theorem eigen_int :
    ∀ s u : V, (∑ v : V, if graph.Adj u v then sign s v else 0) = eigen s * sign s u := by
  decide +kernel

private theorem eigen_real (s u : V) :
    action graph (character s) u = (eigen s : ℝ) * character s u := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (eigen_int s u)
  simpa [action, character, Int.cast_sum, Int.cast_mul, apply_ite] using h

private theorem expansion (f : V → ℝ) (v : V) :
    (∑ s : V, (∑ w : V, f w * character s w) * character s v) = f v * 32 := by
  calc
    _ = ∑ s : V, ∑ w : V, f w * (character s w * character s v) := by
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = ∑ w : V, ∑ s : V, f w * (character s w * character s v) := Finset.sum_comm
    _ = ∑ w : V, f w * (if w = v then 32 else 0) := by
      simp_rw [← Finset.mul_sum, orthogonal]
    _ = _ := by simp [mul_ite]

private theorem symmetric_action (f : V → ℝ) (s : V) :
    (∑ u : V, action graph f u * character s u) =
      ∑ v : V, f v * action graph (character s) v := by
  unfold action
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : graph.Adj u v
  · simp [h, graph.adj_symm h]
  · have h' : ¬ graph.Adj v u := fun huv => h (graph.adj_symm huv)
    simp [h, h']

private theorem second :
    IsSecondEigenvector graph (character 24) := by
  have hval : eigen 24 = 4 := by decide +kernel
  have hzero : (∑ v : V, sign 24 v) = 0 := by decide +kernel
  have hnon : sign 24 0 = 1 := by decide
  refine ⟨4, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h := congrFun hz 0
    norm_num [character, hnon] at h
  · have h := congrArg (fun z : ℤ => (z : ℝ)) hzero
    simpa [character, Int.cast_sum] using h
  · intro v
    simpa [hval] using eigen_real 24 v
  · intro lam f hne hs he
    obtain ⟨s, hn⟩ : ∃ s : V, (∑ w : V, f w * character s w) ≠ 0 := by
      by_contra! h
      apply hne
      funext v
      have hv := expansion f v
      simp only [h, zero_mul, Finset.sum_const_zero] at hv
      exact (mul_eq_zero.mp hv.symm).resolve_right (by norm_num)
    have hsne : s ≠ 0 := by
      intro h
      subst s
      have hχ (v : V) : sign 0 v = 1 := (show ∀ v : V, sign 0 v = 1 by decide +kernel) v
      exact hn (by simpa [character, hχ] using hs)
    have hcomp : lam * (∑ w : V, f w * character s w) =
        (eigen s : ℝ) * (∑ w : V, f w * character s w) := by
      calc
        _ = ∑ w : V, action graph f w * character s w := by
          simp only [he, Finset.mul_sum, mul_assoc]
        _ = ∑ w : V, f w * action graph (character s) w := symmetric_action f s
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [eigen_real, mul_left_comm]
    have hlam : lam = (eigen s : ℝ) := mul_right_cancel₀ hn hcomp
    rw [hlam]
    exact_mod_cast (show ∀ t : V, t ≠ 0 → eigen t ≤ 4 by decide +kernel) s hsne

end OMA.P_mo_364724

open OMA.P_mo_364724 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364724.main) := by
  intro h
  have eq := h 32 graph (translate 25) transitive antipodes (character 24) second 0
  have h₀ : sign 24 0 = 1 := by decide
  have h₂₅ : sign 24 (translate 25 0) = 1 := by decide
  norm_num [character, h₀, h₂₅] at eq
