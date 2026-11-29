import OMAStatements.S_mo_346399
import Mathlib

open SimpleGraph

namespace MatchingCycle

private abbrev ba := Fin 12
private def az : ba → ba := ![2, 3, 0, 1, 6, 11, 4, 9, 10, 7, 8, 5]
private def be : ba → ba := ![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8]
private def au (v : ba) : List ba := [v + 1, v + 11, az v, be v]

private theorem ay : ∀ v w : ba, w ∈ au v → v ∈ au w := by decide +kernel
private theorem ar : ∀ v : ba, v ∉ au v := by decide +kernel
private theorem ao : ∀ v w : ba, az v = w → az w = v := by decide +kernel
private theorem av : ∀ v w : ba, be v = w → be w = v := by decide +kernel

private def bd : SimpleGraph ba where
  Adj v w := w ∈ au v
  symm := ⟨fun {v w} => ay v w⟩
  loopless := ⟨ar⟩

private instance graphAdjDecidable : DecidableRel bd.Adj :=
  fun v w => inferInstanceAs (Decidable (w ∈ au v))

private def ae : bd.Subgraph where
  verts := Set.univ
  Adj v w := az v = w
  adj_sub := by intro v w h; change w ∈ au v; simp [au, ← h]
  edge_vert := by simp
  symm := ⟨fun {v w} => ao v w⟩

private def aj : bd.Subgraph where
  verts := Set.univ
  Adj v w := be v = w
  adj_sub := by intro v w h; change w ∈ au v; simp [au, ← h]
  edge_vert := by simp
  symm := ⟨fun {v w} => av v w⟩

private theorem ag : ae.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨az v, rfl, fun _ h => Eq.symm h⟩

private theorem am : aj.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨be v, rfl, fun _ h => Eq.symm h⟩

private def bc : bd.Walk 0 0 :=
  .cons (v := 1) (by decide +kernel) (
  .cons (v := 2) (by decide +kernel) (
  .cons (v := 3) (by decide +kernel) (
  .cons (v := 4) (by decide +kernel) (
  .cons (v := 5) (by decide +kernel) (
  .cons (v := 6) (by decide +kernel) (
  .cons (v := 7) (by decide +kernel) (
  .cons (v := 8) (by decide +kernel) (
  .cons (v := 9) (by decide +kernel) (
  .cons (v := 10) (by decide +kernel) (
  .cons (v := 11) (by decide +kernel) (
  .cons (v := 0) (by decide +kernel) .nil)))))))))))

private theorem ac : bc.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  intro h
  have hlen := congrArg Walk.length h
  exact (show bc.length ≠ (Walk.nil : bd.Walk 0 0).length from by decide +kernel) hlen

private theorem ad : Disjoint ae.edgeSet aj.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  refine e.inductionOn ?_
  change ∀ v w : ba, az v = w → be v = w → False
  decide +kernel

private theorem ai : ae.edgeSet ∪ aj.edgeSet =
    bd.edgeSet \ {e | e ∈ bc.edges} := by
  ext e
  refine e.inductionOn ?_
  change ∀ v w : ba, (az v = w ∨ be v = w) ↔
    (w ∈ au v ∧ s(v,w) ∉ bc.edges)
  decide +kernel

private def ak (mask : ℕ) (v : ba) : ℕ := mask ||| 2 ^ v.val

private def an (mask : ℕ) (v w : ba) : ℕ :=
  if az v = w then ak (ak mask v) w else mask

private theorem ab (mask : ℕ) (v w i : ba)
    (hi : mask.testBit i.val = true) : (an mask v w).testBit i.val = true := by
  by_cases h : az v = w <;> simp [an, ak, h, hi]

private theorem af (mask : ℕ) (v w i : ba)
    (he : s(i, az i) = s(v, w)) : (an mask v w).testBit i.val = true := by
  rcases Sym2.eq_iff.mp he with ⟨hv, hw⟩ | ⟨hw, hv⟩
  · have hp : az v = w := hv ▸ hw
    simp [an, ak, hp, hv, Nat.testBit_two_pow_self]
  · have hp : az v = w := (ao i v hv).trans hw
    simp [an, ak, hp, hw, Nat.testBit_two_pow_self]

private def bb (target : ba) : ℕ → ba → ℕ → ℕ → Bool
  | 0, v, _, matched => (v == target) && (List.finRange 12).all (fun i => matched.testBit i.val)
  | steps + 1, v, visited, matched => (au v).any fun w =>
      if visited.testBit w.val then false else
        bb target steps w (ak visited w) (an matched v w)

private theorem ah {v target : ba} (walk : bd.Walk v target)
    (visited matched : ℕ) (hnodup : walk.support.tail.Nodup)
    (hfresh : ∀ w ∈ walk.support.tail, visited.testBit w.val = false)
    (hpairs : ∀ i : ba, s(i, az i) ∈ walk.edges ∨ matched.testBit i.val = true) :
    bb target walk.length v visited matched = true := by
  induction walk generalizing visited matched with
  | nil =>
    simp [bb, List.all_eq_true] at *
    exact hpairs
  | @cons v w target h walk ih =>
    rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support walk] at hnodup hfresh
    have hnot := hfresh w (List.mem_cons_self ..)
    have hchild := ih (ak visited w) (an matched v w)
      (List.nodup_cons.mp hnodup).2
      (by
        intro k hk
        have hne : w.val ≠ k.val := fun he => (List.nodup_cons.mp hnodup).1 ((Fin.ext he).symm ▸ hk)
        have hprev := hfresh k (List.mem_cons_of_mem _ hk)
        simp [ak, hprev, Nat.testBit_two_pow_of_ne hne])
      (by
        intro i
        have hi := hpairs i
        simp only [Walk.edges_cons, List.mem_cons] at hi
        rcases hi with (he | ht) | hm
        · exact Or.inr (af matched v w i he)
        · exact Or.inl ht
        · exact Or.inr (ab matched v w i hm))
    rw [Walk.length_cons, bb]
    exact List.any_eq_true.mpr ⟨w, h, by simp [hnot, hchild]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem aw : bb 0 11 1 2 0 = false := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ap : bb 0 11 11 2048 0 = false := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ax : bb 0 11 2 4 5 = false := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem aq : bb 0 11 3 8 0 = false := by decide +kernel

private theorem al : bb 0 12 0 0 0 = false := by
  change (bb 0 11 1 2 0 || (bb 0 11 11 2048 0 ||
    (bb 0 11 2 4 5 || (bb 0 11 3 8 0 || false)))) = false
  rw [aw, ap, ax, aq]
  rfl

private theorem aa : ¬ ∃ v, ∃ walk : bd.Walk v v,
    walk.IsHamiltonianCycle ∧ ae.edgeSet ⊆ {e | e ∈ walk.edges} := by
  rintro ⟨v, walk, hham, hcontained⟩
  have hzero : 0 ∈ walk.support := hham.mem_support 0
  let rotated := walk.rotate 0 hzero
  have hrot : rotated.IsHamiltonianCycle := hham.rotate hzero
  have hlength : rotated.length = 12 := by simpa using hrot.length_eq
  have hpairs : ∀ i : ba, s(i, az i) ∈ rotated.edges ∨ (0 : ℕ).testBit i.val = true := by
    intro i
    have horig : s(i, az i) ∈ walk.edges :=
      hcontained (show s(i, az i) ∈ ae.edgeSet from rfl)
    exact Or.inl ((walk.rotate_edges 0 hzero).perm.mem_iff.mpr horig)
  have hsearch := ah rotated 0 0 hrot.isCycle.support_nodup (by simp) hpairs
  rw [hlength, al] at hsearch
  cases hsearch

end MatchingCycle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346399.main) := by
  intro h
  exact MatchingCycle.aa
    (h MatchingCycle.ba MatchingCycle.bd 0 MatchingCycle.bc
      MatchingCycle.ae MatchingCycle.aj MatchingCycle.ac
      MatchingCycle.ag MatchingCycle.am MatchingCycle.ad
      MatchingCycle.ai)