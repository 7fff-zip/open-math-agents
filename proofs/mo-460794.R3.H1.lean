import OMAReductions.R_mo_460794_R3
import Mathlib

-- Step mo-460794.R3.H1: hypothesis H1 of reduction mo-460794.R3
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Part 1 (namespace OMA.LemZ): the parity theorem of Cameron and Thomassen (J. Combin. Theory Ser. B
-- 143 (2020)) in the form needed here. Paths that start s, x and contain every vertex outside a set Z
-- of even vertices are moved in three ways: reverse the part after a neighbour of the last vertex,
-- append a neighbour that is not on the path, or drop the last vertex when it lies in Z. The move is
-- an involution without fixed points on pairs (path, neighbour), so these pairs cancel in ZMod 2, and
-- the number of legal neighbours of a path has the parity of whether the path closes up. Hence the
-- closing paths are even in number: beside the Hamiltonian cycle there is a second one.
-- Part 2 (namespace OMA.LemZ.Bridge): the second path is a cycle. If it misses no vertex it is a
-- second Hamiltonian cycle and has a chord. If it misses j vertices, each neighbour on C of a missed
-- vertex carries a chord of the cycle, no chord joins two such neighbours, so the cycle has at least
-- 2 j chords and weight at least n + j.
namespace OMA.LemZ

open scoped Classical

/-- `l` is a path of `G` that starts `s, x, …` and passes through every vertex outside `Z`. -/
def Good {V : Type} (G : SimpleGraph V) (Z : Set V) (s x : V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ t, l = s :: x :: t) ∧ ∀ v, v ∉ Z → v ∈ l

/-- `l` can be closed into a cycle through the edge `s x`. -/
def Closable {V : Type} (G : SimpleGraph V) (s : V) (l : List V) : Prop :=
  ∃ w, l.getLast? = some w ∧ G.Adj w s

/-- Reverse the part of a list after the first occurrence of `z`. -/
def turn {V : Type} [DecidableEq V] (z : V) : List V → List V
  | [] => []
  | a :: t => if a = z then a :: t.reverse else a :: turn z t

theorem turn_append {V : Type} [DecidableEq V] (z : V) (pre suf : List V) (h : z ∉ pre) :
    turn z (pre ++ z :: suf) = pre ++ z :: suf.reverse := by
  induction pre with
  | nil => simp [turn]
  | cons a t ih =>
    have ha : a ≠ z := fun e => h (e ▸ List.mem_cons_self)
    have ht : z ∉ t := fun e => h (List.mem_cons_of_mem _ e)
    simp [turn, ha, ih ht]

/-- The move on flags: extend by `z`, drop the last entry, or reverse the part after `z`. -/
def move {V : Type} [DecidableEq V] (l : List V) (z : V) : List V × V :=
  if z ∈ l then
    if l.dropLast.getLast? = some z then (l.dropLast, l.getLast?.getD z)
    else (turn z l, z)
  else (l ++ [z], l.getLast?.getD z)

theorem move_new {V : Type} [DecidableEq V] (i : List V) (w z : V) (h : z ∉ i ++ [w]) :
    move (i ++ [w]) z = (i ++ [w] ++ [z], w) := by
  unfold move
  rw [if_neg h, List.getLast?_concat, Option.getD_some]

theorem move_back {V : Type} [DecidableEq V] (j : List V) (z w : V) :
    move (j ++ [z] ++ [w]) z = (j ++ [z], w) := by
  unfold move
  have h1 : z ∈ j ++ [z] ++ [w] := by simp
  have h2 : (j ++ [z] ++ [w]).dropLast.getLast? = some z := by
    rw [List.dropLast_concat, List.getLast?_concat]
  rw [if_pos h1, if_pos h2, List.dropLast_concat, List.getLast?_concat, Option.getD_some]

theorem move_turn {V : Type} [DecidableEq V] (pre : List V) (z h : V) (m : List V) (w : V)
    (hpre : z ∉ pre) (hm : z ∉ h :: m) :
    move (pre ++ z :: h :: (m ++ [w])) z = (pre ++ z :: w :: (m.reverse ++ [h]), z) := by
  unfold move
  have h1 : z ∈ pre ++ z :: h :: (m ++ [w]) := by simp
  have e : pre ++ z :: h :: (m ++ [w]) = (pre ++ z :: h :: m) ++ [w] := by simp
  have h2 : ¬ (pre ++ z :: h :: (m ++ [w])).dropLast.getLast? = some z := by
    rw [e, List.dropLast_concat]
    intro hh
    have e2 : pre ++ z :: h :: m = (pre ++ [z]) ++ h :: m := by simp
    rw [e2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hh
    exact hm (List.mem_of_getLast? hh)
  rw [if_pos h1, if_neg h2, turn_append z pre _ hpre]
  simp

/-- A legal flag: `z` is a neighbour of the last entry `w`, not `s`, and not the entry before
  `w` unless `w ∈ Z`. -/
def Legal {V : Type} (G : SimpleGraph V) (Z : Set V) (s : V) (l : List V) (z : V) : Prop :=
  ∃ i w, l = i ++ [w] ∧ G.Adj w z ∧ z ≠ s ∧ ¬ (i.getLast? = some z ∧ w ∉ Z)

theorem legal_concat {V : Type} (G : SimpleGraph V) (Z : Set V) (s : V) (i : List V) (w z : V) :
    Legal G Z s (i ++ [w]) z ↔ G.Adj w z ∧ z ≠ s ∧ ¬ (i.getLast? = some z ∧ w ∉ Z) := by
  constructor
  · rintro ⟨i', w', e, h⟩
    obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    obtain rfl := (List.cons.inj e2).1
    exact h
  · intro h
    exact ⟨i, w, rfl, h⟩

theorem closable_concat {V : Type} (G : SimpleGraph V) (s : V) (i : List V) (w : V) :
    Closable G s (i ++ [w]) ↔ G.Adj w s := by
  unfold Closable
  rw [List.getLast?_concat]
  constructor
  · rintro ⟨w', e, h⟩
    obtain rfl := Option.some.inj e
    exact h
  · intro h
    exact ⟨w, rfl, h⟩

variable {V : Type} {G : SimpleGraph V} {Z : Set V} {s x : V}

/-- A good list has at least three entries. -/
theorem good_shape (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) {l : List V} (hg : Good G Z s x l) :
    ∃ t w, l = s :: x :: (t ++ [w]) := by
  obtain ⟨hnd, hch, ⟨t, rfl⟩, hall⟩ := hg
  obtain ⟨v, hvZ, hvs, hvx⟩ := hne
  have hv := hall v hvZ
  rcases List.eq_nil_or_concat t with rfl | ⟨t', w, rfl⟩
  · rcases List.mem_cons.mp hv with h | h
    · exact absurd h hvs
    · exact absurd (List.mem_singleton.mp h) hvx
  · exact ⟨t', w, by rw [List.concat_eq_append]⟩

theorem last_ne {t : List V} {w : V} (hnd : (s :: x :: (t ++ [w])).Nodup) : w ≠ s ∧ w ≠ x := by
  rw [List.nodup_cons, List.nodup_cons] at hnd
  obtain ⟨h1, h2, -⟩ := hnd
  constructor
  · rintro rfl
    exact h1 (by simp)
  · rintro rfl
    exact h2 (by simp)

theorem good_append {i : List V} {w z : V} (hg : Good G Z s x (i ++ [w]))
    (hadj : G.Adj w z) (hz : z ∉ i ++ [w]) : Good G Z s x (i ++ [w] ++ [z]) := by
  obtain ⟨hnd, hch, ⟨t, ht⟩, hall⟩ := hg
  refine ⟨?_, ?_, ⟨t ++ [z], ?_⟩, ?_⟩
  · exact (List.nodup_append_comm (l₁ := [z]) (l₂ := i ++ [w])).mp
      (List.nodup_cons.mpr ⟨hz, hnd⟩)
  · have e : i ++ [w] ++ [z] = i ++ w :: z :: [] := by simp
    rw [e]
    exact List.isChain_append_cons_cons.mpr ⟨hch, hadj, List.isChain_singleton z⟩
  · rw [ht]
    rfl
  · intro v hv
    exact List.mem_append_left _ (hall v hv)

theorem good_dropLast (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) {i : List V} {w : V}
    (hg : Good G Z s x (i ++ [w])) (hwZ : w ∈ Z) : Good G Z s x i := by
  obtain ⟨hnd, hch, ⟨t, ht⟩, hall⟩ := hg
  have hmem : ∀ v, v ∉ Z → v ∈ i := by
    intro v hv
    rcases List.mem_append.mp (hall v hv) with h | h
    · exact h
    · rw [List.mem_singleton] at h
      rw [h] at hv
      exact absurd hwZ hv
  refine ⟨hnd.of_append_left, hch.left_of_append, ?_, hmem⟩
  obtain ⟨v, hvZ, hvs, hvx⟩ := hne
  have hvi := hmem v hvZ
  rcases List.eq_nil_or_concat t with rfl | ⟨t', w', rfl⟩
  · have e : i ++ [w] = [s] ++ [x] := by rw [ht]; rfl
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    exact absurd (List.mem_singleton.mp hvi) hvs
  · have e : i ++ [w] = (s :: x :: t') ++ [w'] := by rw [ht, List.concat_eq_append]; rfl
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    exact ⟨t', rfl⟩

theorem good_turn {pre b : List V} {z w : V} (hg : Good G Z s x (pre ++ z :: (b ++ [w])))
    (hzs : z ≠ s) (hadj : G.Adj w z) : Good G Z s x (pre ++ z :: (b ++ [w]).reverse) := by
  obtain ⟨hnd, hch, ⟨t, ht⟩, hall⟩ := hg
  have hperm : (pre ++ z :: (b ++ [w]).reverse).Perm (pre ++ z :: (b ++ [w])) :=
    ((List.reverse_perm _).cons z).append_left pre
  refine ⟨hperm.nodup_iff.mpr hnd, ?_, ?_, fun v hv => hperm.mem_iff.mpr (hall v hv)⟩
  · rw [List.isChain_split] at hch ⊢
    refine ⟨hch.1, ?_⟩
    have h2 : List.IsChain G.Adj (b ++ [w]) := hch.2.of_cons
    have h3 : List.IsChain G.Adj (b ++ [w]).reverse :=
      List.isChain_reverse.mpr (h2.imp fun _ _ h => h.symm)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h3 ⊢
    exact List.IsChain.cons_cons hadj.symm h3
  · cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj ht
      exact absurd rfl hzs
    | cons a pre' =>
      obtain ⟨rfl, ht'⟩ := List.cons.inj ht
      cases pre' with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht'
        exact ⟨(b ++ [w]).reverse, rfl⟩
      | cons c pre'' =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht'
        exact ⟨pre'' ++ z :: (b ++ [w]).reverse, rfl⟩

/-- Case 1 of the move: `z` is not on the list. -/
theorem spec_new [DecidableEq V] {i : List V} {w z : V} (hg : Good G Z s x (i ++ [w]))
    (hadj : G.Adj w z) (hws : w ≠ s) (hz : z ∉ i ++ [w]) :
    Good G Z s x (move (i ++ [w]) z).1 ∧
      Legal G Z s (move (i ++ [w]) z).1 (move (i ++ [w]) z).2 ∧
      move (move (i ++ [w]) z).1 (move (i ++ [w]) z).2 = (i ++ [w], z) ∧
      (move (i ++ [w]) z).1 ≠ i ++ [w] := by
  rw [move_new i w z hz]
  refine ⟨good_append hg hadj hz, ?_, move_back i w z, ?_⟩
  · show Legal G Z s (i ++ [w] ++ [z]) w
    rw [legal_concat]
    refine ⟨hadj.symm, hws, fun h => h.2 ?_⟩
    by_contra hzZ
    exact hz (hg.2.2.2 z hzZ)
  · show i ++ [w] ++ [z] ≠ i ++ [w]
    intro h
    have h' := congrArg List.length h
    simp at h'

/-- Case 2 of the move: `z` is the entry before the last one, and the last one lies in `Z`. -/
theorem spec_back [DecidableEq V] (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) {j : List V} {z w : V}
    (hg : Good G Z s x (j ++ [z] ++ [w])) (hadj : G.Adj w z) (hws : w ≠ s) (hwZ : w ∈ Z) :
    Good G Z s x (move (j ++ [z] ++ [w]) z).1 ∧
      Legal G Z s (move (j ++ [z] ++ [w]) z).1 (move (j ++ [z] ++ [w]) z).2 ∧
      move (move (j ++ [z] ++ [w]) z).1 (move (j ++ [z] ++ [w]) z).2 = (j ++ [z] ++ [w], z) ∧
      (move (j ++ [z] ++ [w]) z).1 ≠ j ++ [z] ++ [w] := by
  rw [move_back j z w]
  have hwj : w ∉ j ++ [z] :=
    (List.nodup_cons.mp ((List.nodup_append_comm (l₁ := j ++ [z]) (l₂ := [w])).mp hg.1)).1
  refine ⟨good_dropLast hne hg hwZ, ?_, move_new j z w hwj, ?_⟩
  · show Legal G Z s (j ++ [z]) w
    rw [legal_concat]
    exact ⟨hadj.symm, hws, fun h => hwj (List.mem_append_left _ (List.mem_of_getLast? h.1))⟩
  · show j ++ [z] ≠ j ++ [z] ++ [w]
    intro h
    have h' := congrArg List.length h
    simp at h'

/-- Case 3 of the move: `z` is on the list, at least two places before the last entry. -/
theorem spec_turn [DecidableEq V] {pre : List V} {z h : V} {m : List V} {w : V}
    (hg : Good G Z s x (pre ++ z :: h :: (m ++ [w]))) (hzs : z ≠ s) (hadj : G.Adj w z) :
    Good G Z s x (move (pre ++ z :: h :: (m ++ [w])) z).1 ∧
      Legal G Z s (move (pre ++ z :: h :: (m ++ [w])) z).1
        (move (pre ++ z :: h :: (m ++ [w])) z).2 ∧
      move (move (pre ++ z :: h :: (m ++ [w])) z).1 (move (pre ++ z :: h :: (m ++ [w])) z).2 =
        (pre ++ z :: h :: (m ++ [w]), z) ∧
      (move (pre ++ z :: h :: (m ++ [w])) z).1 ≠ pre ++ z :: h :: (m ++ [w]) := by
  have hnd := hg.1
  have hmid := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  have hzpre : z ∉ pre := fun h' => hmid.1 (List.mem_append_left _ h')
  have hzsuf : z ∉ h :: (m ++ [w]) := fun h' => hmid.1 (List.mem_append_right _ h')
  have hzh : z ∉ h :: m := by
    intro h'
    apply hzsuf
    rcases List.mem_cons.mp h' with e | e
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  have hzw : z ∉ w :: m.reverse := by
    intro h'
    apply hzsuf
    rcases List.mem_cons.mp h' with e | e
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ List.mem_singleton_self _))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp e))
  have hhw : h ≠ w := by
    have h1 := (List.nodup_cons.mp (List.nodup_cons.mp hnd.of_append_right).2).1
    intro e
    exact h1 (e ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hrev : (h :: m ++ [w]).reverse = w :: (m.reverse ++ [h]) := by simp
  rw [move_turn pre z h m w hzpre hzh]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Good G Z s x (pre ++ z :: w :: (m.reverse ++ [h]))
    rw [← hrev]
    exact good_turn hg hzs hadj
  · show Legal G Z s (pre ++ z :: w :: (m.reverse ++ [h])) z
    have e : pre ++ z :: w :: (m.reverse ++ [h]) = (pre ++ z :: w :: m.reverse) ++ [h] := by simp
    rw [e, legal_concat]
    refine ⟨?_, hzs, fun h' => ?_⟩
    · exact ((List.isChain_append_cons_cons.mp hg.2.1).2.1).symm
    · have e2 : pre ++ z :: w :: m.reverse = (pre ++ [z]) ++ w :: m.reverse := by simp
      have h1 := h'.1
      rw [e2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
      exact hzw (List.mem_of_getLast? h1)
  · show move (pre ++ z :: w :: (m.reverse ++ [h])) z = (pre ++ z :: h :: (m ++ [w]), z)
    rw [move_turn pre z w m.reverse h hzpre hzw, List.reverse_reverse]
  · show pre ++ z :: w :: (m.reverse ++ [h]) ≠ pre ++ z :: h :: (m ++ [w])
    intro e
    have e1 := List.append_cancel_left e
    exact hhw (List.cons.inj (List.cons.inj e1).2).1.symm

/-- The move sends a legal flag on a good list to a different legal flag on a good list, and
  applying it twice gives the flag back. -/
theorem move_spec [DecidableEq V] (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) {l : List V} {z : V}
    (hg : Good G Z s x l) (hleg : Legal G Z s l z) :
    Good G Z s x (move l z).1 ∧ Legal G Z s (move l z).1 (move l z).2 ∧
      move (move l z).1 (move l z).2 = (l, z) ∧ (move l z).1 ≠ l := by
  obtain ⟨t, w, rfl⟩ := good_shape hne hg
  have hws := (last_ne hg.1).1
  have e : s :: x :: (t ++ [w]) = (s :: x :: t) ++ [w] := rfl
  rw [e] at hg hleg ⊢
  obtain ⟨hadj, hzs, hnot⟩ := (legal_concat G Z s _ w z).mp hleg
  by_cases hz : z ∈ (s :: x :: t) ++ [w]
  · by_cases hp : (s :: x :: t).getLast? = some z
    · obtain ⟨j, hj⟩ := List.getLast?_eq_some_iff.mp hp
      have hwZ : w ∈ Z := by
        by_contra hw
        exact hnot ⟨hp, hw⟩
      rw [hj] at hg ⊢
      exact spec_back hne hg hadj hws hwZ
    · have hzw : z ≠ w := by
        intro h
        rw [h] at hadj
        exact G.irrefl hadj
      have hzi : z ∈ s :: x :: t := by
        rcases List.mem_append.mp hz with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hzw
      obtain ⟨a, b, hab⟩ := List.append_of_mem hzi
      cases b with
      | nil =>
        rw [hab] at hp
        exact absurd List.getLast?_concat hp
      | cons h m =>
        have e2 : (s :: x :: t) ++ [w] = a ++ z :: h :: (m ++ [w]) := by rw [hab]; simp
        rw [e2] at hg ⊢
        exact spec_turn hg hzs hadj
  · exact spec_new hg hadj hws hz

/-- The flags cancel in pairs. -/
theorem flags_sum [DecidableEq V] (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x)
    (S : Finset (List V)) (U : Finset V) (hS : ∀ l, l ∈ S ↔ Good G Z s x l) (hU : ∀ v, v ∈ U) :
    (∑ a ∈ S ×ˢ U, (if Legal G Z s a.1 a.2 then (1 : ZMod 2) else 0)) = 0 := by
  have hgood : ∀ a : List V × V, a ∈ S ×ˢ U → Good G Z s x a.1 := fun a ha =>
    (hS _).mp (Finset.mem_product.mp ha).1
  refine Finset.sum_involution
    (fun a _ => if Legal G Z s a.1 a.2 then move a.1 a.2 else a) ?_ ?_ ?_ ?_
  · intro a ha
    by_cases hv : Legal G Z s a.1 a.2
    · have hv' := (move_spec hne (hgood a ha) hv).2.1
      simp only [if_pos hv, if_pos hv']
      decide
    · simp only [if_neg hv]
      simp
  · intro a ha hne'
    have hv : Legal G Z s a.1 a.2 := by
      by_contra hv
      exact hne' (if_neg hv)
    simp only [if_pos hv]
    intro heq
    exact (move_spec hne (hgood a ha) hv).2.2.2 (congrArg Prod.fst heq)
  · intro a ha
    by_cases hv : Legal G Z s a.1 a.2
    · simp only [if_pos hv]
      exact Finset.mem_product.mpr ⟨(hS _).mpr (move_spec hne (hgood a ha) hv).1, hU _⟩
    · simp only [if_neg hv]
      exact ha
  · intro a ha
    by_cases hv : Legal G Z s a.1 a.2
    · have hv' := (move_spec hne (hgood a ha) hv).2.1
      simp only [if_pos hv, if_pos hv']
      exact (move_spec hne (hgood a ha) hv).2.2.1
    · simp only [if_neg hv]

/-- The neighbours of `w`, counted modulo 2. -/
theorem deg_sum [Fintype V] (G : SimpleGraph V) (w : V) :
    (∑ z : V, (if G.Adj w z then (1 : ZMod 2) else 0)) = ((G.neighborSet w).ncard : ZMod 2) := by
  have hn : (G.neighborSet w).ncard = (Finset.univ.filter (fun v => G.Adj w v)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborSet]
  rw [hn, Finset.card_filter]
  push_cast
  rfl

/-- The legal flags on a good list, counted modulo 2, see only whether the list closes up. -/
theorem inner_sum [Fintype V]
    (hZ : ∀ v ∈ Z, Even (G.neighborSet v).ncard)
    (hO : ∀ v, v ∉ Z → v ≠ s → v ≠ x → Odd (G.neighborSet v).ncard)
    (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) {l : List V} (hg : Good G Z s x l) :
    (∑ z : V, (if Legal G Z s l z then (1 : ZMod 2) else 0)) =
      if Closable G s l then 1 else 0 := by
  obtain ⟨t, w, rfl⟩ := good_shape hne hg
  obtain ⟨hws, hwx⟩ := last_ne hg.1
  obtain ⟨j, p, hjp⟩ : ∃ j p, x :: t = j ++ [p] := by
    rcases List.eq_nil_or_concat (x :: t) with h | ⟨j, p, h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact ⟨j, p, by rw [h, List.concat_eq_append]⟩
  have hi : s :: x :: (t ++ [w]) = (s :: j ++ [p]) ++ [w] := by
    show s :: ((x :: t) ++ [w]) = _
    rw [hjp]
    rfl
  have hps : p ≠ s := by
    intro h
    have hmem : p ∈ x :: (t ++ [w]) := by
      show p ∈ (x :: t) ++ [w]
      rw [hjp]
      simp
    exact (List.nodup_cons.mp hg.1).1 (h ▸ hmem)
  rw [hi] at hg ⊢
  have hadjp : G.Adj w p := by
    have e : (s :: j ++ [p]) ++ [w] = (s :: j) ++ p :: w :: [] := by simp
    have hch := hg.2.1
    rw [e] at hch
    exact ((List.isChain_append_cons_cons.mp hch).2.1).symm
  have hL : ∀ z : V, Legal G Z s ((s :: j ++ [p]) ++ [w]) z ↔
      G.Adj w z ∧ z ≠ s ∧ ¬ (p = z ∧ w ∉ Z) := by
    intro z
    rw [legal_concat, List.getLast?_concat]
    simp
  have hdeg : (∑ z : V, (if G.Adj w z then (1 : ZMod 2) else 0)) =
      if w ∈ Z then 0 else 1 := by
    rw [deg_sum]
    by_cases hwZ : w ∈ Z
    · rw [if_pos hwZ]
      exact ZMod.natCast_eq_zero_iff_even.mpr (hZ w hwZ)
    · rw [if_neg hwZ]
      exact ZMod.natCast_eq_one_iff_odd.mpr (hO w hwZ hws hwx)
  have hpt : ∀ z : V, (if G.Adj w z then (1 : ZMod 2) else 0) =
      (if z = s then (if G.Adj w s then (1 : ZMod 2) else 0) else 0) +
      (if Legal G Z s ((s :: j ++ [p]) ++ [w]) z then (1 : ZMod 2) else 0) +
      (if z = p then (if w ∈ Z then (0 : ZMod 2) else 1) else 0) := by
    intro z
    by_cases hzs : z = s
    · have hnl : ¬ Legal G Z s ((s :: j ++ [p]) ++ [w]) z := fun h => ((hL z).mp h).2.1 hzs
      have hzp : z ≠ p := fun h => hps (h ▸ hzs)
      rw [if_neg hnl, if_neg hzp, if_pos hzs, hzs]
      simp
    · by_cases hzp : z = p
      · have hadjz : G.Adj w z := hzp ▸ hadjp
        by_cases hwZ : w ∈ Z
        · have hl : Legal G Z s ((s :: j ++ [p]) ++ [w]) z :=
            (hL z).mpr ⟨hadjz, hzs, fun h => h.2 hwZ⟩
          rw [if_pos hadjz, if_neg hzs, if_pos hl, if_pos hzp, if_pos hwZ]
          simp
        · have hnl : ¬ Legal G Z s ((s :: j ++ [p]) ++ [w]) z :=
            fun h => ((hL z).mp h).2.2 ⟨hzp.symm, hwZ⟩
          rw [if_pos hadjz, if_neg hzs, if_neg hnl, if_pos hzp, if_neg hwZ]
          simp
      · have hiff : Legal G Z s ((s :: j ++ [p]) ++ [w]) z ↔ G.Adj w z :=
          ⟨fun h => ((hL z).mp h).1, fun h => (hL z).mpr ⟨h, hzs, fun h' => hzp h'.1.symm⟩⟩
        rw [if_neg hzs, if_neg hzp, if_congr hiff rfl rfl]
        simp
  have hsum : (∑ z : V, (if G.Adj w z then (1 : ZMod 2) else 0)) =
      (if G.Adj w s then (1 : ZMod 2) else 0) +
      (∑ z : V, (if Legal G Z s ((s :: j ++ [p]) ++ [w]) z then (1 : ZMod 2) else 0)) +
      (if w ∈ Z then (0 : ZMod 2) else 1) := by
    rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  rw [hdeg] at hsum
  have hz : (if G.Adj w s then (1 : ZMod 2) else 0) +
      (∑ z : V, (if Legal G Z s ((s :: j ++ [p]) ++ [w]) z then (1 : ZMod 2) else 0)) = 0 := by
    have h2 := congrArg (fun y : ZMod 2 => y + (if w ∈ Z then (0 : ZMod 2) else 1)) hsum
    simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2
    exact h2.symm
  rw [if_congr (closable_concat G s _ w) rfl rfl]
  exact (CharTwo.add_eq_zero.mp hz).symm

theorem exists_second {V : Type} [Fintype V] (G : SimpleGraph V) (Z : Set V) (s x : V)
    (hs : s ∉ Z) (hx : x ∉ Z)
    (hZ : ∀ v ∈ Z, Even (G.neighborSet v).ncard)
    (hO : ∀ v, v ∉ Z → v ≠ s → v ≠ x → Odd (G.neighborSet v).ncard)
    (hne : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x)
    (l₀ : List V) (h₀ : Good G Z s x l₀) (hc : Closable G s l₀) :
    ∃ l₁, l₁ ≠ l₀ ∧ Good G Z s x l₁ ∧ Closable G s l₁ := by
  -- `hs` and `hx` belong to the interface; the counting below does not need them.
  have _ := hs
  have _ := hx
  obtain ⟨S, hS⟩ : ∃ S : Finset (List V), ∀ l, l ∈ S ↔ Good G Z s x l := by
    refine ⟨((Finset.univ : Finset {l : List V // l.Nodup}).map
      (Function.Embedding.subtype _)).filter (Good G Z s x), fun l => ?_⟩
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨⟨l, h.1⟩, Finset.mem_univ _, rfl⟩, h⟩
  have hT := flags_sum hne S Finset.univ hS Finset.mem_univ
  rw [Finset.sum_product] at hT
  have hT' : (∑ l ∈ S, (if Closable G s l then (1 : ZMod 2) else 0)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl (fun l hl => ?_)) hT
    exact (inner_sum hZ hO hne ((hS l).mp hl)).symm
  have hcard : ((S.filter (fun l => Closable G s l)).card : ZMod 2) = 0 := by
    rw [Finset.card_filter]
    push_cast
    exact hT'
  have heven := ZMod.natCast_eq_zero_iff_even.mp hcard
  have hmem : l₀ ∈ S.filter (fun l => Closable G s l) :=
    Finset.mem_filter.mpr ⟨(hS _).mpr h₀, hc⟩
  have hpos := Finset.card_pos.mpr ⟨l₀, hmem⟩
  have hone : 1 < (S.filter (fun l => Closable G s l)).card := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨l₁, hl₁, hne'⟩ := Finset.exists_mem_ne hone l₀
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl₁
  exact ⟨l₁, hne', (hS _).mp h1, h2⟩

end OMA.LemZ

namespace OMA.LemZ.Bridge

-- Bridge from the parity lemma exists_second to the heavy cycle.
-- The Hamiltonian cycle C is a bijection p from Fin (m + 3) with p 0 = s and p 1 = x.
-- A second good closable list is an injective cyclic arrangement d of k + 3 vertices. It is a
-- cycle walk, and its weight is k + 3 plus its number of chords. If d visits every vertex, it
-- differs from p, so some consecutive pair of d is a chord. Otherwise every missed vertex is
-- even, both of its neighbours on C are visited, and at such a neighbour d uses one chord for
-- each missed neighbour. No chord serves two such neighbours, so d has at least twice as many
-- chords as missed vertices.

-- Part 0: arithmetic in Fin (n + 3).

theorem val_one (m : ℕ) : ((1 : Fin (m + 3)) : ℕ) = 1 := rfl

theorem val_succ {m : ℕ} (i : Fin (m + 3)) (h : i.val < m + 2) : (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, val_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem fin_add_one_eq {n : ℕ} (a b : Fin (n + 3)) (h : a.val + 1 = b.val) : a + 1 = b := by
  apply Fin.ext
  rw [Fin.val_add, val_one, h]
  exact Nat.mod_eq_of_lt b.isLt

theorem last_succ (m : ℕ) : (Fin.last (m + 2) : Fin (m + 3)) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, val_one, Fin.val_last]
  simp

theorem pred_ne_succ {k : ℕ} (i : Fin (k + 3)) : i - 1 ≠ i + 1 := by
  intro h2
  have h4 : i + ((1 : Fin (k + 3)) + 1) = i + 0 := by
    rw [add_zero, ← add_assoc, ← h2, sub_add_cancel]
  have h3 : (1 : Fin (k + 3)) + 1 = 0 := add_left_cancel h4
  have h5 := congrArg Fin.val h3
  rw [val_succ 1 (by rw [val_one]; omega), val_one] at h5
  simp at h5

-- A cyclic arrangement all of whose consecutive pairs are edges of the cycle
-- parametrized by p, and which agrees with p at positions 0 and 1, equals p.
theorem eq_of_consecutive_mem {V : Type} {m : ℕ} (E : Sym2 V → Prop)
    (p q : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (hq : ∀ i : Fin (m + 3), E s(q i, q (i + 1)))
    (h0 : q 0 = p 0) (h1 : q 1 = p 1) : q = p := by
  have key : ∀ n : ℕ, ∀ i : Fin (m + 3), i.val = n → q i = p i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have h01 : n = 0 ∨ n = 1 := by omega
        rcases h01 with h | h
        · have hi0 : i = 0 := Fin.ext (by rw [hi, h, Fin.val_zero])
          rw [hi0]; exact h0
        · have hi1 : i = 1 := Fin.ext (by rw [hi, h]; exact (Fin.val_one (m + 1)).symm)
          rw [hi1]; exact h1
      · obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
        have hi2 : t + 2 < m + 3 := hi ▸ i.isLt
        obtain ⟨j, hjv⟩ : ∃ j : Fin (m + 3), j.val = t := ⟨⟨t, by omega⟩, rfl⟩
        obtain ⟨j1, hj1v⟩ : ∃ j1 : Fin (m + 3), j1.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
        have hj : j + 1 = j1 := fin_add_one_eq j j1 (by omega)
        have hj1 : j1 + 1 = i := fin_add_one_eq j1 i (by omega)
        have qj : q j = p j := ih t (by omega) j hjv
        have qj1 : q j1 = p j1 := ih (t + 1) (by omega) j1 hj1v
        have hE := hq j1
        rw [hj1, qj1] at hE
        obtain ⟨l, hl⟩ := (hp _).mp hE
        rcases Sym2.eq_iff.mp hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hl1 : j1 = l := p.injective ha
          rw [hb, ← hl1, hj1]
        · have h3 : j1 = l + 1 := p.injective ha
          have h4 : l = j := add_right_cancel (h3.symm.trans hj.symm)
          have h5 : q i = q j := by rw [hb, h4, qj]
          have h6 : i = j := q.injective h5
          have h7 : i.val = j.val := congrArg Fin.val h6
          omega
  exact Equiv.ext fun i => key i.val i rfl

-- Part 1: a Hamiltonian cycle is a bijection from Fin (m + 3) whose cyclically
-- consecutive values are exactly the cycle edges.

theorem param_of_hamCycle {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = m + 3) (G : SimpleGraph V) {v₀ : V}
    (C : G.Walk v₀ v₀) (hC : C.IsHamiltonianCycle) (x : V) :
    ∃ p : Fin (m + 3) ≃ V, p 0 = x ∧
      ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)) := by
  have hlen : C.length = m + 3 := by rw [hC.length_eq, hcard]
  have hinj : Function.Injective (fun i : Fin (m + 3) => C.getVert i.val) := by
    intro i j hij
    apply Fin.ext
    have hi : i.val ≤ C.length - 1 := by have := i.isLt; omega
    have hj : j.val ≤ C.length - 1 := by have := j.isLt; omega
    exact hC.isCycle.getVert_injOn' hi hj hij
  have hbij : Function.Bijective (fun i : Fin (m + 3) => C.getVert i.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin (m + 3) ≃ V, ∀ i : Fin (m + 3), e₀ i = C.getVert i.val :=
    ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩
  have hsucc : ∀ i : Fin (m + 3), e₀ (i + 1) = C.getVert (i.val + 1) := by
    intro i
    rw [he₀, Fin.val_add_one]
    split_ifs with h
    · have hi : i.val = m + 2 := by rw [h]; rfl
      rw [hi, show m + 2 + 1 = C.length from hlen.symm,
        SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · rfl
  have hedge : ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(e₀ i, e₀ (i + 1)) := by
    intro e
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < m + 3 := by rw [SimpleGraph.Walk.length_edges] at hk; omega
      refine ⟨⟨k, hk'⟩, ?_⟩
      rw [SimpleGraph.Walk.getElem_edges hk, hsucc, he₀]
    · rintro ⟨i, rfl⟩
      have hk : i.val < C.edges.length := by
        rw [SimpleGraph.Walk.length_edges]; have := i.isLt; omega
      refine ⟨i.val, hk, ?_⟩
      rw [SimpleGraph.Walk.getElem_edges hk, hsucc, he₀]
  refine ⟨(Equiv.addRight (e₀.symm x)).trans e₀, ?_, ?_⟩
  · simp
  · intro e
    rw [hedge]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - e₀.symm x, ?_⟩
      have h1 : i - e₀.symm x + e₀.symm x = i := sub_add_cancel i (e₀.symm x)
      have h2 : i - e₀.symm x + 1 + e₀.symm x = i + 1 := by
        rw [add_right_comm, sub_add_cancel]
      simp only [Equiv.trans_apply, Equiv.coe_addRight, h1, h2]
    · rintro ⟨i, rfl⟩
      refine ⟨i + e₀.symm x, ?_⟩
      have h2 : i + 1 + e₀.symm x = i + e₀.symm x + 1 := add_right_comm i 1 (e₀.symm x)
      simp only [Equiv.trans_apply, Equiv.coe_addRight, h2]

-- The same, oriented so that a given cycle edge s x occupies positions 0 and 1.
theorem param_two {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = m + 3) (G : SimpleGraph V) {v₀ : V}
    (C : G.Walk v₀ v₀) (hC : C.IsHamiltonianCycle) (s x : V) (hsx : s(s, x) ∈ C.edges) :
    ∃ p : Fin (m + 3) ≃ V, p 0 = s ∧ p 1 = x ∧
      ∀ e : Sym2 V, e ∈ C.edges ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)) := by
  obtain ⟨p, hp0, hp⟩ := param_of_hamCycle hcard G C hC s
  obtain ⟨i, hi⟩ := (hp _).mp hsx
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hi0 : i = 0 := p.injective (by rw [← ha, hp0])
    refine ⟨p, hp0, ?_, hp⟩
    rw [hb, hi0, zero_add]
  · have hi0 : i + 1 = 0 := p.injective (by rw [← ha, hp0])
    have hi1 : i = -1 := eq_neg_of_add_eq_zero_left hi0
    refine ⟨(Equiv.neg (Fin (m + 3))).trans p, ?_, ?_, ?_⟩
    · simp [hp0]
    · simp [hb, hi1]
    · intro e
      rw [hp]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨-(j + 1), ?_⟩
        have h1 : - -(j + 1) = j + 1 := neg_neg _
        have h2 : -(-(j + 1) + 1) = j := by abel
        simp only [Equiv.trans_apply, Equiv.neg_apply, h1, h2]
        exact Sym2.eq_swap
      · rintro ⟨j, rfl⟩
        refine ⟨-(j + 1), ?_⟩
        have h2 : -(j + 1) + 1 = -j := by abel
        simp only [Equiv.trans_apply, Equiv.neg_apply, h2]
        exact Sym2.eq_swap

-- Part 2: lists that are good and closable are the same thing as injective cyclic
-- arrangements d : Fin (k + 3) → V with d 0 = s and d 1 = x.

theorem good_ofFn {V : Type} (G : SimpleGraph V) (Z : Set V) (s x : V) {k : ℕ}
    (d : Fin (k + 3) → V) (hd : Function.Injective d) (h0 : d 0 = s) (h1 : d 1 = x)
    (hadj : ∀ i, G.Adj (d i) (d (i + 1))) (hcov : ∀ v, v ∉ Z → ∃ i, d i = v) :
    Good G Z s x (List.ofFn d) ∧ Closable G s (List.ofFn d) := by
  refine ⟨⟨List.nodup_ofFn.mpr hd, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hi' : i + 1 < k + 3 := by rw [List.length_ofFn] at hi; exact hi
    have := hadj ⟨i, by omega⟩
    rwa [fin_add_one_eq ⟨i, by omega⟩ ⟨i + 1, hi'⟩ rfl] at this
  · refine ⟨List.ofFn fun i : Fin (k + 1) => d i.succ.succ, ?_⟩
    rw [← h0, ← h1]
    exact List.ofFn_succ.trans (congrArg _ List.ofFn_succ)
  · intro v hv
    exact List.mem_ofFn.mpr (hcov v hv)
  · refine ⟨d (Fin.last (k + 2)), ?_, ?_⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
      refine ⟨by simp, ?_⟩
      rw [List.getElem_ofFn]
      exact congrArg d (Fin.ext (by simp))
    · have := hadj (Fin.last (k + 2))
      rwa [last_succ, h0] at this

theorem fn_of_good {V : Type} (G : SimpleGraph V) (Z : Set V) (s x : V) (l : List V)
    (hg : Good G Z s x l) (hc : Closable G s l) (hv : ∃ v, v ∉ Z ∧ v ≠ s ∧ v ≠ x) :
    ∃ (k : ℕ) (d : Fin (k + 3) → V), l = List.ofFn d ∧ Function.Injective d ∧ d 0 = s ∧
      d 1 = x ∧ (∀ i, G.Adj (d i) (d (i + 1))) ∧ ∀ v, v ∉ Z → ∃ i, d i = v := by
  obtain ⟨hnd, hch, ⟨t, rfl⟩, hcov⟩ := hg
  obtain ⟨v, hvZ, hvs, hvx⟩ := hv
  have hvt : v ∈ t := by
    have := hcov v hvZ
    simp only [List.mem_cons] at this
    tauto
  obtain ⟨y, t', rfl⟩ : ∃ y t', t = y :: t' :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem hvt)
  obtain ⟨w, hw, hws⟩ := hc
  have hlen : (s :: x :: y :: t').length = t'.length + 3 := rfl
  refine ⟨t'.length, fun i => (s :: x :: y :: t')[i.val]'(by rw [hlen]; exact i.isLt),
    ?_, ?_, rfl, rfl, ?_, ?_⟩
  · refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    rw [List.getElem_ofFn]
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  · intro i
    by_cases hi : i.val < t'.length + 2
    · have h1 := hch.getElem i.val (by rw [hlen]; omega)
      have h2 : (i + 1).val = i.val + 1 := val_succ i hi
      simp only [h2]
      exact h1
    · have hil : i = Fin.last (t'.length + 2) := by
        apply Fin.ext
        rw [Fin.val_last]
        have := i.isLt
        omega
      rw [hil, last_succ]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hw
      obtain ⟨hw1, hw2⟩ := hw
      rw [← hw2] at hws
      exact hws
  · intro u hu
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (hcov u hu)
    exact ⟨⟨i, by rw [← hlen]; exact hi⟩, hiu⟩

-- Part 3: an injective cyclic arrangement of adjacent vertices is a cycle walk, and
-- sums over its edge list are sums over the positions.

def cyc {V : Type} {k : ℕ} (d : Fin (k + 3) → V) (j : ℕ) : V :=
  d ⟨j % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem cyc_val {V : Type} {k : ℕ} (d : Fin (k + 3) → V) (i : Fin (k + 3)) :
    cyc d i.val = d i := by
  unfold cyc
  exact congrArg d (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem cyc_succ {V : Type} {k : ℕ} (d : Fin (k + 3) → V) (j : ℕ) :
    cyc d (j + 1) = d (⟨j % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ + 1) := by
  unfold cyc
  refine congrArg d (Fin.ext ?_)
  rw [Fin.val_add, val_one]
  exact (Nat.mod_add_mod j (k + 3) 1).symm

theorem cyc_val_succ {V : Type} {k : ℕ} (d : Fin (k + 3) → V) (i : Fin (k + 3)) :
    cyc d (i.val + 1) = d (i + 1) := by
  rw [cyc_succ]
  have : (⟨i.val % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [this]

theorem cyc_adj {V : Type} (G : SimpleGraph V) {k : ℕ} (d : Fin (k + 3) → V)
    (hadj : ∀ i, G.Adj (d i) (d (i + 1))) (j : ℕ) : G.Adj (cyc d j) (cyc d (j + 1)) := by
  rw [cyc_succ]
  exact hadj _

theorem cyc_inj {V : Type} {k : ℕ} (d : Fin (k + 3) → V) (hd : Function.Injective d)
    {a b : ℕ} (ha : a < k + 3) (hb : b < k + 3) (h : cyc d a = cyc d b) : a = b := by
  unfold cyc at h
  have := congrArg Fin.val (hd h)
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem cyc_top {V : Type} {k : ℕ} (d : Fin (k + 3) → V) : cyc d (k + 2 + 1) = cyc d 0 := by
  unfold cyc
  exact congrArg d (Fin.ext (by simp))

def nwalk {V : Type} (G : SimpleGraph V) (f : ℕ → V) (h : ∀ j, G.Adj (f j) (f (j + 1))) :
    (i : ℕ) → G.Walk (f 0) (f i)
  | 0 => SimpleGraph.Walk.nil
  | i + 1 => (nwalk G f h i).concat (h i)

theorem nwalk_support {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (h : ∀ j, G.Adj (f j) (f (j + 1))) (i : ℕ) :
    (nwalk G f h i).support = (List.range (i + 1)).map f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show ((nwalk G f h i).concat (h i)).support = _
    rw [SimpleGraph.Walk.support_concat, ih, List.range_succ (n := i + 1), List.map_append]
    rfl

theorem nwalk_edges {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (h : ∀ j, G.Adj (f j) (f (j + 1))) (i : ℕ) :
    (nwalk G f h i).edges = (List.range i).map fun j => s(f j, f (j + 1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show ((nwalk G f h i).concat (h i)).edges = _
    rw [SimpleGraph.Walk.edges_concat, ih, List.range_succ, List.map_append,
      List.concat_eq_append]
    rfl

theorem list_range_sum (h : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map h).sum = ∑ j ∈ Finset.range n, h j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem cycle_of_fn {V : Type} (G : SimpleGraph V) {k : ℕ} (d : Fin (k + 3) → V)
    (hd : Function.Injective d) (hadj : ∀ i, G.Adj (d i) (d (i + 1))) :
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      ∀ g : Sym2 V → ℕ, (D.edges.map g).sum = ∑ i : Fin (k + 3), g s(d i, d (i + 1)) := by
  have hlast : G.Adj (cyc d (k + 2)) (cyc d 0) := by
    have := cyc_adj G d hadj (k + 2)
    rwa [cyc_top] at this
  refine ⟨cyc d (k + 2),
    SimpleGraph.Walk.cons hlast (nwalk G (cyc d) (cyc_adj G d hadj) (k + 2)), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, nwalk_support]
      exact List.Nodup.map_on (fun a ha b hb hab =>
        cyc_inj d hd (List.mem_range.mp ha) (List.mem_range.mp hb) hab) List.nodup_range
    · rw [nwalk_edges]
      intro hmem
      obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
      have hj' : j < k + 2 := List.mem_range.mp hj
      rcases Sym2.eq_iff.mp hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := cyc_inj d hd (by omega) (by omega) h1
        omega
      · have e1 := cyc_inj d hd (by omega) (by omega) h1
        have e2 := cyc_inj d hd (by omega) (by omega) h2
        omega
  · intro g
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, nwalk_edges, List.map_map]
    have h1 : ∑ i : Fin (k + 3), g s(d i, d (i + 1))
        = ∑ j ∈ Finset.range (k + 3), g s(cyc d j, cyc d (j + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => g s(cyc d j, cyc d (j + 1))) (k + 3)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cyc_val, cyc_val_succ]
    rw [h1, Finset.sum_range_succ, cyc_top, ← list_range_sum]
    exact add_comm _ _

-- Part 4: the case where the second cycle visits every vertex.

theorem count_full {V : Type} [Fintype V] {m : ℕ} (E : Sym2 V → Prop) (g : Sym2 V → ℕ)
    (hg1 : ∀ e, E e → g e = 1) (hg2 : ∀ e, ¬ E e → g e = 2)
    (p : Fin (m + 3) ≃ V) (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (d : Fin (m + 3) → V) (hd : Function.Injective d) (h0 : d 0 = p 0) (h1 : d 1 = p 1)
    (hne : d ≠ p) :
    m + 3 < ∑ i : Fin (m + 3), g s(d i, d (i + 1)) := by
  have hbij : Function.Bijective d := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hd, Fintype.card_congr p⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (m + 3) ≃ V, ∀ i, q i = d i :=
    ⟨Equiv.ofBijective d hbij, fun _ => rfl⟩
  have hbad : ∃ i : Fin (m + 3), ¬ E s(d i, d (i + 1)) := by
    by_contra hcon
    have hcon' : ∀ i : Fin (m + 3), E s(d i, d (i + 1)) := fun i =>
      by_contra fun h => hcon ⟨i, h⟩
    apply hne
    have hqp : q = p := eq_of_consecutive_mem E p q hp
      (fun i => by rw [hq, hq]; exact hcon' i) (by rw [hq, h0]) (by rw [hq, h1])
    funext i
    rw [← hq, hqp]
  obtain ⟨i₀, hi₀⟩ := hbad
  have hge : ∀ e, 1 ≤ g e := by
    intro e
    by_cases he : E e
    · rw [hg1 e he]
    · rw [hg2 e he]; omega
  have hlt : ∑ _i : Fin (m + 3), 1 < ∑ i : Fin (m + 3), g s(d i, d (i + 1)) :=
    Finset.sum_lt_sum (fun i _ => hge _) ⟨i₀, Finset.mem_univ _, by rw [hg2 _ hi₀]; omega⟩
  simpa using hlt

-- Part 5: the case where the second cycle misses some vertices.

section
open scoped Classical

def nx {V : Type} {m : ℕ} (p : Fin (m + 3) ≃ V) : V ≃ V :=
  p.symm.trans ((Equiv.addRight 1).trans p)

def pv {V : Type} {m : ℕ} (p : Fin (m + 3) ≃ V) : V ≃ V :=
  p.symm.trans ((Equiv.subRight 1).trans p)

theorem nx_apply {V : Type} {m : ℕ} (p : Fin (m + 3) ≃ V) (v : V) :
    nx p v = p (p.symm v + 1) := rfl

theorem pv_apply {V : Type} {m : ℕ} (p : Fin (m + 3) ≃ V) (v : V) :
    pv p v = p (p.symm v - 1) := rfl

theorem E_nx {V : Type} {m : ℕ} (E : Sym2 V → Prop) (p : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1))) (v : V) :
    E s(v, nx p v) := by
  rw [hp]
  exact ⟨p.symm v, by rw [nx_apply, Equiv.apply_symm_apply]⟩

theorem E_pv {V : Type} {m : ℕ} (E : Sym2 V → Prop) (p : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1))) (v : V) :
    E s(v, pv p v) := by
  rw [hp]
  refine ⟨p.symm v - 1, ?_⟩
  rw [pv_apply, sub_add_cancel, Equiv.apply_symm_apply]
  exact Sym2.eq_swap

theorem E_cases {V : Type} {m : ℕ} (E : Sym2 V → Prop) (p : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1))) {v u : V}
    (h : E s(v, u)) : u = nx p v ∨ u = pv p v := by
  obtain ⟨i, hi⟩ := (hp _).mp h
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    rw [nx_apply, ha, Equiv.symm_apply_apply, hb]
  · right
    rw [pv_apply, ha, Equiv.symm_apply_apply, add_sub_cancel_right, hb]

def nin {V : Type} [DecidableEq V] (R : Finset V) (v : V) : ℕ := if v ∈ R then 0 else 1

def chi {V : Type} (E : Sym2 V → Prop) [DecidablePred E] (e : Sym2 V) : ℕ :=
  if E e then 0 else 1

def mu {V : Type} [DecidableEq V] {m : ℕ} (p : Fin (m + 3) ≃ V) (R : Finset V) (v : V) : ℕ :=
  nin R (pv p v) + nin R (nx p v)

def port {V : Type} [DecidableEq V] {m : ℕ} (p : Fin (m + 3) ≃ V) (R : Finset V) (v : V) :
    Prop :=
  pv p v ∉ R ∨ nx p v ∉ R

theorem nin_le_one {V : Type} [DecidableEq V] (R : Finset V) (u : V) : nin R u ≤ 1 := by
  unfold nin
  split_ifs <;> omega

theorem nin_of_mem {V : Type} [DecidableEq V] (R : Finset V) {u : V} (hu : u ∈ R) :
    nin R u = 0 := if_pos hu

-- At a vertex v of the second cycle with neighbours a and b on it, the number of
-- cycle-neighbours of v that are missed is at most the number of chords among a v, v b.
theorem local_bound {V : Type} [DecidableEq V] {m : ℕ} (E : Sym2 V → Prop)
    (p : Fin (m + 3) ≃ V) (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (R : Finset V) (a v b : V) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    mu p R v ≤ chi E s(a, v) + chi E s(v, b) := by
  unfold mu
  have hP := nin_le_one R (pv p v)
  have hN := nin_le_one R (nx p v)
  have key : ∀ u, u ∈ R → ∀ c : ℕ, (¬ E s(v, u) → c = 1) →
      c = 1 ∨ (u = nx p v ∧ nin R (nx p v) = 0) ∨ (u = pv p v ∧ nin R (pv p v) = 0) := by
    intro u hu c hc
    by_cases hE : E s(v, u)
    · rcases E_cases E p hp hE with h | h
      · exact Or.inr (Or.inl ⟨h, nin_of_mem R (h ▸ hu)⟩)
      · exact Or.inr (Or.inr ⟨h, nin_of_mem R (h ▸ hu)⟩)
    · exact Or.inl (hc hE)
  have ka := key a ha (chi E s(a, v)) (fun h => if_neg (by rwa [Sym2.eq_swap]))
  have kb := key b hb (chi E s(v, b)) (fun h => if_neg h)
  rcases ka with h | ⟨e, h⟩ | ⟨e, h⟩ <;> rcases kb with h' | ⟨e', h'⟩ | ⟨e', h'⟩ <;>
    first | omega | exact absurd (e.trans e'.symm) hab

theorem count_core {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ} (E : Sym2 V → Prop)
    (g : Sym2 V → ℕ) (hg1 : ∀ e, E e → g e = 1) (hg2 : ∀ e, ¬ E e → g e = 2)
    (p : Fin (m + 3) ≃ V) (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (d : Fin (k + 3) → V) (hd : Function.Injective d) (Z : Set V)
    (hcov : ∀ v, v ∉ Z → ∃ i, d i = v)
    (h5 : ∀ u v, u ∈ Z → v ∈ Z → ¬ E s(u, v))
    (h6 : ∀ (i : Fin (k + 3)) (z z' : V), ¬ E s(d i, d (i + 1)) → z ∈ Z → z' ∈ Z →
      E s(d i, z) → E s(d (i + 1), z') → False)
    (hkm : k < m) :
    m + 3 < ∑ i : Fin (k + 3), g s(d i, d (i + 1)) := by
  obtain ⟨R, hR⟩ : ∃ R : Finset V, R = Finset.univ.image d := ⟨_, rfl⟩
  have hdR : ∀ i, d i ∈ R := fun i => by
    rw [hR]; exact Finset.mem_image_of_mem d (Finset.mem_univ i)
  have hRZ : ∀ v, v ∉ R → v ∈ Z := by
    intro v hv
    by_contra hz
    obtain ⟨i, rfl⟩ := hcov v hz
    exact hv (hdR i)
  have hRcard : R.card = k + 3 := by
    rw [hR, Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card V = m + 3 := by
    rw [← Fintype.card_congr p, Fintype.card_fin]
  have himg : ∀ f : V → ℕ, ∑ v ∈ R, f v = ∑ i : Fin (k + 3), f (d i) := by
    intro f
    rw [hR]
    exact Finset.sum_image (fun a _ b _ h => hd h)
  -- the total number of missed vertices
  have hNsum : ∑ v : V, nin R v = m - k := by
    have h1 := Finset.sum_add_sum_compl R (nin R)
    have h2 : ∑ v ∈ R, nin R v = 0 := Finset.sum_eq_zero (fun v hv => if_pos hv)
    have h3 : ∑ v ∈ Rᶜ, nin R v = Rᶜ.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_compl.mp hv))
    have h4 : Rᶜ.card = Fintype.card V - R.card := Finset.card_compl R
    omega
  have hmu : ∑ v : V, mu p R v = 2 * (m - k) := by
    unfold mu
    rw [Finset.sum_add_distrib, Equiv.sum_comp (pv p) (nin R), Equiv.sum_comp (nx p) (nin R),
      hNsum]
    omega
  -- missed vertices contribute nothing
  have hmuR : ∑ v : V, mu p R v = ∑ i : Fin (k + 3), mu p R (d i) := by
    rw [← Finset.sum_add_sum_compl R (mu p R), himg]
    have hz : ∑ v ∈ Rᶜ, mu p R v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvZ : v ∈ Z := hRZ v (Finset.mem_compl.mp hv)
      have h1 : pv p v ∈ R := by
        by_contra hc
        exact h5 v (pv p v) hvZ (hRZ _ hc) (E_pv E p hp v)
      have h2 : nx p v ∈ R := by
        by_contra hc
        exact h5 v (nx p v) hvZ (hRZ _ hc) (E_nx E p hp v)
      have a1 := nin_of_mem R h1
      have a2 := nin_of_mem R h2
      unfold mu
      omega
    rw [hz, add_zero]
  have hwit : ∀ v, port p R v → ∃ z, z ∈ Z ∧ E s(v, z) := by
    intro v h
    rcases h with h | h
    · exact ⟨pv p v, hRZ _ h, E_pv E p hp v⟩
    · exact ⟨nx p v, hRZ _ h, E_nx E p hp v⟩
  have hA : ∀ i : Fin (k + 3), mu p R (d i) ≤
      (if port p R (d i) then chi E s(d (i - 1), d i) else 0) +
      (if port p R (d i) then chi E s(d i, d (i + 1)) else 0) := by
    intro i
    by_cases hport : port p R (d i)
    · rw [if_pos hport, if_pos hport]
      exact local_bound E p hp R (d (i - 1)) (d i) (d (i + 1)) (hdR _) (hdR _)
        (fun h => pred_ne_succ i (hd h))
    · rw [if_neg hport, if_neg hport]
      have a1 : nin R (pv p (d i)) = 0 :=
        nin_of_mem R (by_contra fun h => hport (Or.inl h))
      have a2 : nin R (nx p (d i)) = 0 :=
        nin_of_mem R (by_contra fun h => hport (Or.inr h))
      unfold mu
      omega
  have hB : ∀ j : Fin (k + 3),
      (if port p R (d (j + 1)) then chi E s(d j, d (j + 1)) else 0) +
      (if port p R (d j) then chi E s(d j, d (j + 1)) else 0) ≤ chi E s(d j, d (j + 1)) := by
    intro j
    by_cases hE : E s(d j, d (j + 1))
    · have c0 : chi E s(d j, d (j + 1)) = 0 := if_pos hE
      rw [c0]
      simp
    · have hnot : ¬ (port p R (d (j + 1)) ∧ port p R (d j)) := by
        rintro ⟨h1, h2⟩
        obtain ⟨z, hz, hEz⟩ := hwit _ h2
        obtain ⟨z', hz', hEz'⟩ := hwit _ h1
        exact h6 j z z' hE hz hz' hEz hEz'
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnot
      · omega
      · omega
      · omega
  have hre : ∑ i : Fin (k + 3), (if port p R (d i) then chi E s(d (i - 1), d i) else 0) =
      ∑ j : Fin (k + 3), (if port p R (d (j + 1)) then chi E s(d j, d (j + 1)) else 0) := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin (k + 3)))
      (fun j : Fin (k + 3) => if port p R (d (j + 1)) then chi E s(d j, d (j + 1)) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  have e1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hA i)
  rw [Finset.sum_add_distrib, hre] at e1
  have e2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hB j)
  rw [Finset.sum_add_distrib] at e2
  have hS : ∑ i : Fin (k + 3), g s(d i, d (i + 1)) =
      (k + 3) + ∑ i : Fin (k + 3), chi E s(d i, d (i + 1)) := by
    have hpt : ∀ i : Fin (k + 3), g s(d i, d (i + 1)) = 1 + chi E s(d i, d (i + 1)) := by
      intro i
      by_cases hE : E s(d i, d (i + 1))
      · have c0 : chi E s(d i, d (i + 1)) = 0 := if_pos hE
        rw [hg1 _ hE, c0]
      · have c1 : chi E s(d i, d (i + 1)) = 1 := if_neg hE
        rw [hg2 _ hE, c1]
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
    simp
  omega

end

end OMA.LemZ.Bridge

-- Part 3 (namespace OMA.LemZ.Arc): the forced arc. The arc s, x, L runs along C, so it is
-- p 0, p 1, ..., p (r + 1). A vertex of the arc other than its last has no chord of G', so the
-- second cycle, which agrees with p at positions 0 and 1, must continue along C at each of them:
-- it agrees with p on the whole arc. Off the arc only even vertices can be missed, and the count
-- of Part 2 applies to them.

namespace OMA.LemZ.Arc

open OMA.LemZ.Bridge

theorem fin_sub_one_eq {n : ℕ} (a b : Fin (n + 3)) (h : b.val + 1 = a.val) : a - 1 = b := by
  rw [← fin_add_one_eq b a h, add_sub_cancel_right]

theorem fin_mk_zero {n : ℕ} (h : 0 < n + 3) : (⟨0, h⟩ : Fin (n + 3)) = 0 := by
  apply Fin.ext
  simp

theorem fin_mk_one {n : ℕ} (h : 1 < n + 3) : (⟨1, h⟩ : Fin (n + 3)) = 1 := by
  apply Fin.ext
  rw [val_one]

theorem arc_eq_p {V : Type} {m : ℕ} (E : Sym2 V → Prop) (p : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (A : List V) (hnd : A.Nodup) (hch : A.IsChain (fun a b => E s(a, b)))
    (hlen : 2 ≤ A.length) (h0 : A[0] = p 0) (h1 : A[1] = p 1) :
    ∀ j (hj : j < A.length) (hjm : j < m + 3), A[j] = p ⟨j, hjm⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hjm
    rcases j with _ | _ | j
    · rw [fin_mk_zero]
      exact h0
    · rw [fin_mk_one]
      exact h1
    · have hE : E s(A[j + 1], A[j + 2]) := List.isChain_iff_getElem.mp hch (j + 1) hj
      have e1 : A[j + 1] = p ⟨j + 1, by omega⟩ := ih (j + 1) (by omega) (by omega) (by omega)
      have e0 : A[j] = p ⟨j, by omega⟩ := ih j (by omega) (by omega) (by omega)
      rw [e1] at hE
      rcases E_cases E p hp hE with h | h
      · rw [h, nx_apply, Equiv.symm_apply_apply]
        congr 1
        exact fin_add_one_eq _ _ rfl
      · exfalso
        rw [pv_apply, Equiv.symm_apply_apply, fin_sub_one_eq _ ⟨j, by omega⟩ rfl, ← e0] at h
        have := (hnd.getElem_inj_iff).mp h
        omega

theorem d_eq_p {V : Type} {m k : ℕ} (E : Sym2 V → Prop) (p : Fin (m + 3) ≃ V)
    (hp : ∀ e : Sym2 V, E e ↔ ∃ i : Fin (m + 3), e = s(p i, p (i + 1)))
    (G' : SimpleGraph V) (d : Fin (k + 3) → V) (hd : Function.Injective d)
    (hd0 : d 0 = p 0) (hd1 : d 1 = p 1) (hadj : ∀ i, G'.Adj (d i) (d (i + 1)))
    (r : ℕ) (hr : r + 1 < m + 3)
    (hfree : ∀ j (hj : j < m + 3), 1 ≤ j → j ≤ r → ∀ w, G'.Adj (p ⟨j, hj⟩) w →
      E s(p ⟨j, hj⟩, w)) :
    ∀ j, j ≤ r + 1 → ∃ (hjk : j < k + 3) (hjm : j < m + 3), d ⟨j, hjk⟩ = p ⟨j, hjm⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjr
    rcases j with _ | _ | j
    · exact ⟨by omega, by omega, by rw [fin_mk_zero, fin_mk_zero]; exact hd0⟩
    · exact ⟨by omega, by omega, by rw [fin_mk_one, fin_mk_one]; exact hd1⟩
    · obtain ⟨hik, him, ei⟩ := ih (j + 1) (by omega) (by omega)
      obtain ⟨hjk, hjm, ej⟩ := ih j (by omega) (by omega)
      have hfr := hfree (j + 1) him (by omega) (by omega)
      have hnext : j + 2 < k + 3 := by
        by_contra hcon
        have hk : j + 1 = k + 2 := by omega
        have hl : (⟨j + 1, hik⟩ : Fin (k + 3)) = Fin.last (k + 2) := Fin.ext (by simp [hk])
        have hw := hadj ⟨j + 1, hik⟩
        rw [hl, last_succ, ← hl, ei, hd0] at hw
        rcases E_cases E p hp (hfr _ hw) with h | h
        · rw [nx_apply, Equiv.symm_apply_apply, fin_add_one_eq _ ⟨j + 2, by omega⟩ rfl] at h
          have := congrArg Fin.val (p.injective h)
          simp at this
        · rw [pv_apply, Equiv.symm_apply_apply, fin_sub_one_eq _ ⟨j, by omega⟩ rfl] at h
          have := congrArg Fin.val (p.injective h)
          simp at this
          omega
      refine ⟨hnext, by omega, ?_⟩
      have hw := hadj ⟨j + 1, hik⟩
      rw [fin_add_one_eq _ ⟨j + 2, hnext⟩ rfl, ei] at hw
      rcases E_cases E p hp (hfr _ hw) with h | h
      · rw [h, nx_apply, Equiv.symm_apply_apply]
        congr 1
        exact fin_add_one_eq _ _ rfl
      · exfalso
        rw [pv_apply, Equiv.symm_apply_apply, fin_sub_one_eq _ ⟨j, by omega⟩ rfl, ← ej] at h
        have := congrArg Fin.val (hd h)
        simp at this

end OMA.LemZ.Arc

theorem OMA.LemZ.heavy_cycle_arc :
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∃ (G' : SimpleGraph V) (s x : V) (L : List V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      s(s, x) ∈ C.edges ∧ (s :: x :: L).Nodup ∧
      (x :: L).IsChain (fun a b => s(a, b) ∈ C.edges) ∧
      (∀ a ∈ (x :: L).dropLast, ∀ w, G'.Adj a w → s(a, w) ∈ C.edges) ∧
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) ∧
      (∀ u v, u ∉ s :: x :: L → v ∉ s :: x :: L → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) ∧
      (∀ a b z z', G'.Adj a b → s(a, b) ∉ C.edges →
        z ∉ s :: x :: L → z' ∉ s :: x :: L →
        ¬ Odd (G'.neighborSet z).ncard → ¬ Odd (G'.neighborSet z').ncard →
        s(a, z) ∈ C.edges → s(b, z') ∈ C.edges → False)) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum := by
  intro V _ _ G v₀ C hC hQ
  obtain ⟨G', s, x, L, hle, hsub, hsx, hnd, hch, hfree, ⟨v, hvs, hvx, hvodd⟩, h5, h6⟩ := hQ
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := by
    have h3 := hC.isCycle.three_le_length
    have hlen := hC.length_eq
    exact ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨p, hp0, hp1, hp⟩ := OMA.LemZ.Bridge.param_two hm G C hC s x hsx
  have hadj : ∀ i : Fin (m + 3), G'.Adj (p i) (p (i + 1)) := fun i =>
    (SimpleGraph.mem_edgeSet G').mp (hsub _ ((hp _).mpr ⟨i, rfl⟩))
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set V,
      Z = {v | v ≠ s ∧ v ≠ x ∧ ¬ Odd (G'.neighborSet v).ncard} := ⟨_, rfl⟩
  have hmemZ : ∀ v, v ∈ Z ↔ (v ≠ s ∧ v ≠ x ∧ ¬ Odd (G'.neighborSet v).ncard) := by
    intro v
    rw [hZdef]
    rfl
  have hsZ : s ∉ Z := fun h => ((hmemZ s).mp h).1 rfl
  have hxZ : x ∉ Z := fun h => ((hmemZ x).mp h).2.1 rfl
  have hZe : ∀ v ∈ Z, Even (G'.neighborSet v).ncard := fun v hv =>
    Nat.not_odd_iff_even.mp ((hmemZ v).mp hv).2.2
  have hO : ∀ v, v ∉ Z → v ≠ s → v ≠ x → Odd (G'.neighborSet v).ncard := by
    intro v hv h1 h2
    by_contra h3
    exact hv ((hmemZ v).mpr ⟨h1, h2, h3⟩)
  have hvZ : v ∉ Z := fun h => ((hmemZ v).mp h).2.2 hvodd
  have hgc := OMA.LemZ.Bridge.good_ofFn G' Z s x p p.injective hp0 hp1 hadj
    (fun u _ => ⟨p.symm u, p.apply_symm_apply u⟩)
  obtain ⟨l₁, hne, hg1, hc1⟩ := OMA.LemZ.exists_second G' Z s x hsZ hxZ hZe hO
    ⟨v, hvZ, hvs, hvx⟩ _ hgc.1 hgc.2
  obtain ⟨k, d, rfl, hdinj, hd0, hd1, hdadj, hdcov⟩ :=
    OMA.LemZ.Bridge.fn_of_good G' Z s x l₁ hg1 hc1 ⟨v, hvZ, hvs, hvx⟩
  -- the arc is p 0, ..., p (r + 1), and d agrees with p on it
  have hAlen : (s :: x :: L).length ≤ m + 3 := by
    have := hnd.length_le_card
    rw [hm] at this
    exact this
  have hAeq := OMA.LemZ.Arc.arc_eq_p (fun e => e ∈ C.edges) p hp (s :: x :: L) hnd
    (List.IsChain.cons_cons hsx hch) (by simp) (by simpa using hp0.symm)
    (by simpa using hp1.symm)
  have hfreeP : ∀ j (hj : j < m + 3), 1 ≤ j → j ≤ L.length → ∀ w, G'.Adj (p ⟨j, hj⟩) w →
      s(p ⟨j, hj⟩, w) ∈ C.edges := by
    intro j hj h1 h2 w hw
    have hjA : j < (s :: x :: L).length := by simp; omega
    rw [← hAeq j hjA hj] at hw ⊢
    have hmem : (s :: x :: L)[j] ∈ (x :: L).dropLast := by
      rw [List.mem_iff_getElem]
      refine ⟨j - 1, by simp; omega, ?_⟩
      rw [List.getElem_dropLast]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp
    exact hfree _ hmem w hw
  have hDp := OMA.LemZ.Arc.d_eq_p (fun e => e ∈ C.edges) p hp G' d hdinj
    (hd0.trans hp0.symm) (hd1.trans hp1.symm) hdadj L.length (by simp at hAlen; omega) hfreeP
  have hcovA : ∀ u, u ∈ s :: x :: L → ∃ i, d i = u := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨hjk, hjm, e⟩ := hDp j (by simp at hj; omega)
    exact ⟨⟨j, hjk⟩, by rw [e, hAeq j hj hjm]⟩
  obtain ⟨Z', hZ'def⟩ : ∃ Z' : Set V,
      Z' = {v | v ∉ s :: x :: L ∧ ¬ Odd (G'.neighborSet v).ncard} := ⟨_, rfl⟩
  have hmemZ' : ∀ v, v ∈ Z' ↔ (v ∉ s :: x :: L ∧ ¬ Odd (G'.neighborSet v).ncard) := by
    intro v
    rw [hZ'def]
    rfl
  have hcov' : ∀ v, v ∉ Z' → ∃ i, d i = v := by
    intro u hu
    by_cases hA : u ∈ s :: x :: L
    · exact hcovA u hA
    · have hodd : Odd (G'.neighborSet u).ncard := by
        by_contra h
        exact hu ((hmemZ' u).mpr ⟨hA, h⟩)
      refine hdcov u (fun hz => ((hmemZ u).mp hz).2.2 hodd)
  obtain ⟨w, D, hD, hsum⟩ := OMA.LemZ.Bridge.cycle_of_fn G d hdinj (fun i => hle (hdadj i))
  refine ⟨w, D, hD, ?_⟩
  rw [hsum, hm]
  have hw1 : ∀ e : Sym2 V, e ∈ C.edges → (if e ∈ C.edges then 1 else 2) = 1 :=
    fun e he => if_pos he
  have hw2 : ∀ e : Sym2 V, e ∉ C.edges → (if e ∈ C.edges then 1 else 2) = 2 :=
    fun e he => if_neg he
  have hkm : k ≤ m := by
    have := Fintype.card_le_of_injective d hdinj
    rw [Fintype.card_fin, hm] at this
    omega
  rcases Nat.lt_or_ge k m with hlt | hge
  · exact OMA.LemZ.Bridge.count_core (fun e => e ∈ C.edges)
      (fun e => if e ∈ C.edges then 1 else 2) hw1 hw2 p hp d hdinj Z' hcov'
      (fun u v hu hv => h5 u v ((hmemZ' u).mp hu).1 ((hmemZ' v).mp hv).1
        ((hmemZ' u).mp hu).2 ((hmemZ' v).mp hv).2)
      (fun i z z' hE hz hz' hEz hEz' => h6 (d i) (d (i + 1)) z z' (hdadj i) hE
        ((hmemZ' z).mp hz).1 ((hmemZ' z').mp hz').1
        ((hmemZ' z).mp hz).2 ((hmemZ' z').mp hz').2 hEz hEz')
      hlt
  · have hkm' : k = m := by omega
    subst hkm'
    exact OMA.LemZ.Bridge.count_full (fun e => e ∈ C.edges)
      (fun e => if e ∈ C.edges then 1 else 2) hw1 hw2 p hp d hdinj (hd0.trans hp0.symm)
      (hd1.trans hp1.symm) (fun h => hne (by rw [h]))

theorem OMA.solution : OMA.R_mo_460794_R3.H1 := by
  unfold OMA.R_mo_460794_R3.H1
  exact OMA.LemZ.heavy_cycle_arc
