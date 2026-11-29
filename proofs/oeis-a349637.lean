import OMAStatements.S_oeis_a349637
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
Giorgos Kalogeropoulos conjectured that this greedy sequence visits every nonsquare.
The continued fraction for the square root of t²+1 has just one repeating digit, 2t.
If this nonsquare were missed, all sufficiently late terms would have to contain
that digit. Two consecutive terms cannot both contain it. Thus all t²+1 occur.
For any other nonsquare x, choose t large enough that 2t exceeds all its digits
and that t²+1 first occurs after all sequence values at most x have been used or
skipped. Its occurrence makes x eligible, contradicting the greedy choice.
-/

namespace NonsquareVisits

open OMA.S_oeis_a349637

lemma state_next (n k : ℕ) : st n (k+1) = step n (st n k) :=
  Function.iterate_succ_apply' _ _ _

lemma digit_bound {n x : ℕ} (hx : x ∈ P n) : x ≤ 2*n.sqrt := by
  obtain ⟨k,_,rfl⟩ := hx
  have inv (j : ℕ) : (st n j).1 ≤ n.sqrt ∧
      (st n j).2.1 * (st n j).2.2 ≤ n.sqrt + (st n j).1 ∧ (st n j).2.2 ≤ 2*n.sqrt := by
    induction j with
    | zero => simp [st]; omega
    | succ j ih =>
      let m := (st n j).2.1 * (st n j).2.2 - (st n j).1
      let d := (n - m^2) / (st n j).2.1
      have hm : m ≤ n.sqrt := by dsimp [m]; omega
      rw [state_next]
      change m ≤ _ ∧ d*((n.sqrt+m)/d) ≤ _ ∧ (n.sqrt+m)/d ≤ _
      exact ⟨hm, Nat.mul_div_le _ _, (Nat.div_le_self _ _).trans (by omega)⟩
  exact (inv k).2.2

lemma special {t : ℕ} (ht : 0 < t) :
    ¬ IsSquare (t^2+1) ∧ P (t^2+1) = {2*t} := by
  have root := Nat.sqrt_add_eq' t (by omega : 1 ≤ t+t)
  constructor
  · rintro ⟨r,h⟩
    have e : t = r := by rw [← root,h,Nat.sqrt_eq]
    subst r
    nlinarith [h]
  · have first : st (t^2+1) 1 = (t,1,2*t) := by simp [st,step,root,two_mul]
    have fixed : step (t^2+1) (t,1,2*t) = (t,1,2*t) := by simp [step,root,two_mul]
    have allStates (j : ℕ) : st (t^2+1) (j+1) = (t,1,2*t) := by
      induction j with
      | zero => exact first
      | succ j ih => rw [state_next,ih,fixed]
    ext x
    constructor
    · rintro ⟨k,hk,hx⟩
      obtain _ | k := k
      · omega
      rw [allStates] at hx
      exact hx.symm
    · rintro rfl
      exact ⟨1,by decide,congrArg (fun s : ℕ × ℕ × ℕ => s.2.2) first⟩

noncomputable def term (k : ℕ) := (build k).getLastD 2

def eligible (k x : ℕ) : Prop :=
  0 < x ∧ ¬ IsSquare x ∧ x ∉ build k ∧ Disjoint (P x) (P (term k))

lemma choice_exists (k : ℕ) : ∃ x, eligible k x := by
  let t := (build k).sum + (term k).sqrt + 1
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨notSq,patt⟩ := special ht
  refine ⟨t^2+1, by omega, notSq, ?_, ?_⟩
  · intro mem
    have le := List.le_sum_of_mem mem
    have : (build k).sum < t := by dsimp [t]; omega
    nlinarith
  · rw [patt]
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain rfl : z = 2*t := hz
    have := digit_bound hz'
    dsimp [t] at this
    omega

lemma next_eq (k : ℕ) : term (k+1) = sInf {x | eligible k x} := by
  simp [term,build,eligible]

lemma next_good (k : ℕ) : eligible k (term (k+1)) := next_eq k ▸ Nat.sInf_mem (choice_exists k)

lemma least_next {k x : ℕ} (h : eligible k x) : term (k+1) ≤ x := by
  rw [next_eq]
  exact Nat.sInf_le h

lemma history (k : ℕ) : build (k+1) = build k ++ [term (k+1)] := by
  rw [next_eq]; rfl

lemma history_iff {x k : ℕ} : x ∈ build k ↔ ∃ i ≤ k, term i = x := by
  induction k with
  | zero => simp [term,build,eq_comm]
  | succ k ih =>
    rw [history, List.mem_append, ih]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨i,h,e⟩ | e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨k+1,by omega,e.symm⟩
    · rintro ⟨i,h,e⟩
      by_cases h' : i ≤ k
      · exact Or.inl ⟨i,h',e⟩
      · have eq : i = k+1 := by omega
        exact Or.inr (eq ▸ e.symm)

lemma distinct {i j : ℕ} (lt : i < j) : term i ≠ term j := by
  obtain _ | j := j
  · omega
  · intro e
    exact (next_good j).2.2.1 (history_iff.mpr ⟨i, by omega, e⟩)

lemma escapes (x : ℕ) : ∃ B, ∀ j ≥ B, x < term j := by
  have avoid (v : ℕ) : ∃ K, ∀ j ≥ K, term j ≠ v := by
    by_cases h : ∃ i, term i = v
    · obtain ⟨i,rfl⟩ := h
      exact ⟨i+1,fun j hj => (distinct (by omega : i < j)).symm⟩
    · exact ⟨0,fun j _ e => h ⟨j,e⟩⟩
  induction x with
  | zero =>
    obtain ⟨K,hK⟩ := avoid 0
    exact ⟨K,fun j h => Nat.pos_of_ne_zero (hK j h)⟩
  | succ x ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨K,hK⟩ := avoid (x+1)
    exact ⟨max B K,fun j h => by have := hB j (by omega); have := hK j (by omega); omega⟩

lemma obstructed {x : ℕ} (hp : 0 < x) (hs : ¬ IsSquare x)
    (miss : ¬ ∃ i, term i = x) : ∃ B, ∀ j ≥ B, ¬ Disjoint (P x) (P (term j)) := by
  obtain ⟨B,hB⟩ := escapes x
  refine ⟨B,fun j hj dis => ?_⟩
  have absent : x ∉ build j := fun h => by
    obtain ⟨i,_,e⟩ := history_iff.mp h
    exact miss ⟨i,e⟩
  exact (Nat.not_le_of_gt (hB (j+1) (by omega))) (least_next ⟨hp,hs,absent,dis⟩)

lemma special_visited {t : ℕ} (ht : 0 < t) : ∃ i, term i = t^2+1 := by
  by_contra miss
  obtain ⟨hs,patt⟩ := special ht
  obtain ⟨B,blocks⟩ := obstructed (Nat.succ_pos _) hs miss
  rw [patt] at blocks
  have mem (j : ℕ) (hj : B ≤ j) : 2*t ∈ P (term j) := by
    by_contra h
    apply blocks j hj
    exact Set.disjoint_left.mpr (fun z hz hz' => h ((Set.mem_singleton_iff.mp hz) ▸ hz'))
  exact Set.disjoint_left.mp (next_good B).2.2.2 (mem (B+1) (by omega)) (mem B le_rfl)

lemma every {x : ℕ} (hp : 0 < x) (hs : ¬ IsSquare x) : ∃ i, term i = x := by
  by_contra miss
  obtain ⟨B,blocks⟩ := obstructed hp hs miss
  let t := (build B).sum + x.sqrt + 1
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨i,hi⟩ := special_visited ht
  have late : B ≤ i := by
    by_contra! h
    have le := List.le_sum_of_mem (history_iff.mpr ⟨i,Nat.le_of_lt h,hi⟩)
    have : (build B).sum < t := by dsimp [t]; omega
    nlinarith
  apply blocks i late
  rw [hi,(special ht).2]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have bound := digit_bound hz
  obtain rfl : z = 2*t := hz'
  dsimp [t] at bound
  omega

end NonsquareVisits

open NonsquareVisits OMA.S_oeis_a349637

theorem OMA.solution : type_of% @OMA.S_oeis_a349637.main := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain _ | n := n
    · exact False.elim ((by decide : ¬ 1 ≤ 0) hn)
    · change 0 < term n ∧ ¬ IsSquare (term n)
      obtain _ | n := n
      · change 0 < 2 ∧ ¬ IsSquare (1^2+1 : ℕ)
        exact ⟨by decide,(special (by decide : 0<1)).1⟩
      · exact ⟨(next_good n).1,(next_good n).2.1⟩
  · intro i hi j hj e
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    change term (i-1) = term (j-1) at e
    rcases lt_trichotomy (i-1) (j-1) with h|h|h
    · exact False.elim (distinct h e)
    · omega
    · exact False.elim (distinct h e.symm)
  · intro x hx
    obtain ⟨i,hi⟩ := every hx.1 hx.2
    exact ⟨i+1,by change 1 ≤ i+1; omega,hi⟩
