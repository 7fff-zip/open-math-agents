import OMAStatements.S_oeis_a291775
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CarpetCoordinates
open OMA.S_oeis_a291775

def side (n : ℕ) : ℤ := 3 ^ n

@[simp] theorem side_zero : side 0 = 1 := by simp [side]

theorem side_succ (n : ℕ) : side (n+1) = 3 * side n := by
  simp [side, pow_succ, mul_comm]

theorem side_pos (n : ℕ) : 0 < side n := by
  induction n with
  | zero => simp
  | succ n ih => rw [side_succ]; omega

theorem mem_offsets_iff {x y : ℤ} :
    (x,y) ∈ offsets ↔ 0 ≤ x ∧ x < 3 ∧ 0 ≤ y ∧ y < 3 ∧ (x ≠ 1 ∨ y ≠ 1) := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem offset_cases {o : Cell} (ho : o ∈ offsets) :
    o = (0,0) ∨ o = (1,0) ∨ o = (2,0) ∨ o = (2,1) ∨
      o = (2,2) ∨ o = (1,2) ∨ o = (0,2) ∨ o = (0,1) := by
  simpa only [offsets, Finset.mem_insert, Finset.mem_singleton] using ho

theorem refine_mem {n : ℕ} {p o : Cell} (hp : p ∈ cells n) (ho : o ∈ offsets) :
    refineCell (p,o) ∈ cells (n+1) := by
  exact Finset.mem_image.mpr ⟨(p,o), Finset.mem_product.mpr ⟨hp,ho⟩, rfl⟩

theorem cells_split {n : ℕ} {q : Cell} (hq : q ∈ cells (n+1)) :
    ∃ p ∈ cells n, ∃ o ∈ offsets, q = refineCell (p,o) := by
  obtain ⟨⟨p,o⟩, hpo, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp,ho⟩ := Finset.mem_product.mp hpo
  exact ⟨p,hp,o,ho,rfl⟩

theorem refine_div_mod {p o : Cell} (ho : o ∈ offsets) :
    ((refineCell (p,o)).1 / 3, (refineCell (p,o)).2 / 3) = p ∧
      ((refineCell (p,o)).1 % 3, (refineCell (p,o)).2 % 3) = o := by
  rcases p with ⟨x,y⟩
  rcases o with ⟨u,v⟩
  have hb := mem_offsets_iff.mp ho
  simp only [refineCell, Prod.mk.injEq]
  omega

theorem cells_succ_iff {n : ℕ} {q : Cell} :
    q ∈ cells (n+1) ↔
      (q.1 / 3, q.2 / 3) ∈ cells n ∧ (q.1 % 3, q.2 % 3) ∈ offsets := by
  constructor
  · intro hq
    obtain ⟨p,hp,o,ho,rfl⟩ := cells_split hq
    obtain ⟨hp',ho'⟩ := refine_div_mod ho (p := p)
    rw [hp',ho']
    exact ⟨hp,ho⟩
  · rintro ⟨hp,ho⟩
    have hq : refineCell ((q.1 / 3, q.2 / 3), (q.1 % 3, q.2 % 3)) = q := by
      obtain ⟨x,y⟩ := q
      simp only [refineCell, Prod.mk.injEq]
      omega
    exact hq ▸ refine_mem hp ho

theorem mem_refine {n : ℕ} {p o : Cell} (ho : o ∈ offsets) :
    refineCell (p,o) ∈ cells (n+1) ↔ p ∈ cells n := by
  rw [cells_succ_iff, (refine_div_mod ho).1, (refine_div_mod ho).2]
  simp [ho]

theorem refine_injective_of_offsets {p q : Cell × Cell} (hp : p.2 ∈ offsets)
    (hq : q.2 ∈ offsets) (he : refineCell p = refineCell q) : p = q := by
  obtain ⟨p,o⟩ := p
  obtain ⟨q,u⟩ := q
  obtain ⟨ha₁,ha₂⟩ := refine_div_mod hp (p := p)
  obtain ⟨hb₁,hb₂⟩ := refine_div_mod hq (p := q)
  rw [he, hb₁] at ha₁
  rw [he, hb₂] at ha₂
  exact Prod.ext ha₁.symm ha₂.symm

theorem cells_card (n : ℕ) : (cells n).card = 8 ^ n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    have hi : Set.InjOn refineCell ↑(cells n ×ˢ offsets) := by
      intro p hp q hq he
      exact refine_injective_of_offsets (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
        (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2 he
    have ho : offsets.card = 8 := by decide
    rw [cells, Finset.card_image_of_injOn hi, Finset.card_product, ih, ho, pow_succ]

theorem cells_bounds {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    0 ≤ p.1 ∧ p.1 < side n ∧ 0 ≤ p.2 ∧ p.2 < side n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    subst p
    simp
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := cells_split hp
    have h := ih hparent
    have ho' := mem_offsets_iff.mp ho
    rw [side_succ]
    simp only [refineCell] at h ⊢
    omega

theorem boundary_mem {n : ℕ} {p : Cell}
    (hx0 : 0 ≤ p.1) (hx1 : p.1 < side n)
    (hy0 : 0 ≤ p.2) (hy1 : p.2 < side n)
    (hb : p.1 = 0 ∨ p.1 = side n - 1 ∨ p.2 = 0 ∨ p.2 = side n - 1) :
    p ∈ cells n := by
  induction n generalizing p with
  | zero =>
    rcases p with ⟨x,y⟩
    simp only [side_zero] at hx1 hy1
    have h : (x,y) = (0,0) := by
      simp only [Prod.mk.injEq]
      dsimp at hx0 hx1 hy0 hy1
      omega
    rw [h]
    simp [cells]
  | succ n ih =>
    rcases p with ⟨x,y⟩
    rw [side_succ] at hx1 hy1 hb
    rw [cells_succ_iff, mem_offsets_iff]
    dsimp at hx0 hx1 hy0 hy1 hb ⊢
    refine ⟨ih (p := (x / 3, y / 3)) ?_ ?_ ?_ ?_ ?_, ?_⟩ <;> (try dsimp) <;> omega

theorem swap_mem {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (p.2,p.1) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h,cells]
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := cells_split hp
    have hb := mem_offsets_iff.mp ho
    exact refine_mem (ih hparent) (mem_offsets_iff.mpr (by omega) : (v,u) ∈ offsets)

theorem mirrorX_mem {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (side n - 1 - p.1,p.2) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h,cells]
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := cells_split hp
    have hb := mem_offsets_iff.mp ho
    have ho' : (2-u,v) ∈ offsets := mem_offsets_iff.mpr (by omega)
    have he : refineCell ((side n-1-x,y),(2-u,v)) =
        (side (n+1)-1-(refineCell ((x,y),(u,v))).1,(refineCell ((x,y),(u,v))).2) := by
      simp only [refineCell, side_succ, Prod.mk.injEq, and_true]
      omega
    rw [← he]
    exact refine_mem (ih hparent) ho'

theorem mirrorY_mem {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (p.1,side n - 1 - p.2) ∈ cells n :=
  swap_mem (mirrorX_mem (swap_mem hp))

theorem neNeighbor {n : ℕ} {p : Cell} (hp : p ∈ cells n)
    (hne : p ≠ (side n-1,side n-1)) :
    (p.1+1,p.2) ∈ cells n ∨ (p.1,p.2+1) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h] at hne
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hxy, ⟨u,v⟩, huv, rfl⟩ := cells_split hp
    by_cases h : (u,v) = ((2,2) : Cell)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hu,hv⟩ := h
      subst u
      subst v
      have hne' : (x,y) ≠ (side n-1,side n-1) := by
        rintro he
        apply hne
        rw [he, side_succ]
        simp only [refineCell, Prod.mk.injEq]
        omega
      rcases ih hxy hne' with hR | hU
      · left
        have he : refineCell ((x+1,y),(0,2)) =
            ((refineCell ((x,y),(2,2))).1+1,(refineCell ((x,y),(2,2))).2) := by
          simp only [refineCell, Prod.mk.injEq, and_true]
          omega
        rw [← he]
        exact refine_mem hR (by decide)
      · right
        have he : refineCell ((x,y+1),(2,0)) =
            ((refineCell ((x,y),(2,2))).1,(refineCell ((x,y),(2,2))).2+1) := by
          simp only [refineCell, Prod.mk.injEq, true_and]
          omega
        rw [← he]
        exact refine_mem hU (by decide)
    · have hlocal : (u+1,v) ∈ offsets ∨ (u,v+1) ∈ offsets := by
        simp only [Prod.mk.injEq] at h
        rw [mem_offsets_iff, mem_offsets_iff]
        have hb := mem_offsets_iff.mp huv
        omega
      rcases hlocal with hR | hU
      · left
        have he : refineCell ((x,y),(u+1,v)) =
            ((refineCell ((x,y),(u,v))).1+1,(refineCell ((x,y),(u,v))).2) := by
          simp only [refineCell, Prod.mk.injEq, and_true]
          omega
        rw [← he]
        exact refine_mem hxy hR
      · right
        have he : refineCell ((x,y),(u,v+1)) =
            ((refineCell ((x,y),(u,v))).1,(refineCell ((x,y),(u,v))).2+1) := by
          simp only [refineCell, Prod.mk.injEq, true_and]
          omega
        rw [← he]
        exact refine_mem hxy hU

theorem swNeighbor {n : ℕ} {p : Cell} (hp : p ∈ cells n) (hsw : p ≠ (0,0)) :
    (p.1-1,p.2) ∈ cells n ∨ (p.1,p.2-1) ∈ cells n := by
  let t := side n-1
  have hq : (t-p.1,t-p.2) ∈ cells n := mirrorY_mem (mirrorX_mem hp)
  have hn : ((t-p.1,t-p.2) : Cell) ≠ (t,t) := by
    intro h
    apply hsw
    rcases p with ⟨x,y⟩
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rcases neNeighbor hq hn with hR | hU
  · left
    have he : (t-(t-p.1+1),t-(t-p.2)) = (p.1-1,p.2) := by
      simp only [Prod.mk.injEq]
      omega
    rw [← he]
    exact mirrorY_mem (mirrorX_mem hR)
  · right
    have he : (t-(t-p.1),t-(t-p.2+1)) = (p.1,p.2-1) := by
      simp only [Prod.mk.injEq]
      omega
    rw [← he]
    exact mirrorY_mem (mirrorX_mem hU)

theorem adjacent_symm {p q : Cell} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at h ⊢
  omega

theorem adjacent_iff_steps {p q : Cell} : adjacent p q ↔
    q = (p.1+1,p.2) ∨ q = (p.1-1,p.2) ∨
      q = (p.1,p.2+1) ∨ q = (p.1,p.2-1) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [adjacent, Prod.mk.injEq]
  omega

end CarpetCoordinates

namespace CarpetCount
open OMA.S_oeis_a291775 Finset

def cross (p : Cell) : Finset Cell :=
  {p, (p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)}

theorem mem_cross {p q : Cell} : q ∈ cross p ↔ p = q ∨ adjacent p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [cross, mem_insert, mem_singleton, Prod.mk.injEq, adjacent]
  omega

theorem cross_comm {p q : Cell} : q ∈ cross p ↔ p ∈ cross q := by
  rw [mem_cross, mem_cross]
  unfold adjacent
  grind

def IsPort (p : Cell) : Prop :=
  (p.1%3 = 1 ∧ p.2%3 ≠ 1) ∨ (p.1%3 ≠ 1 ∧ p.2%3 = 1)

instance (p : Cell) : Decidable (IsPort p) := by unfold IsPort; infer_instance

def ports (n : ℕ) : Finset Cell := (cells n).filter IsPort
def cover (D : Finset Cell) (p : Cell) : ℕ := (D ∩ cross p).card
def cap (n : ℕ) (p : Cell) : ℕ := (ports n ∩ cross p).card
def weight (n : ℕ) (D : Finset Cell) (p : Cell) : ℕ :=
  (if p ∈ D then 2 - cap n p else 0) + (if p ∈ ports n then cover D p - 1 else 0)

theorem ports_sub (n : ℕ) : ports n ⊆ cells n := filter_subset _ _

theorem cover_pos {n : ℕ} {D : Finset Cell} (hd : dominates n D)
    {p : Cell} (hp : p ∈ cells n) : 0 < cover D p := by
  obtain ⟨q, hq, h⟩ := hd p hp
  exact card_pos.mpr ⟨q, mem_inter.mpr ⟨hq, mem_cross.mpr h⟩⟩

theorem inc_total (n : ℕ) (D : Finset Cell) :
    ∑ p ∈ D, cap n p = ∑ q ∈ ports n, cover D q := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := D) (t := ports n) (fun p q : Cell => q ∈ cross p)
  convert h using 1
  · apply sum_congr rfl
    intro p _
    unfold cap
    congr 1
  · apply sum_congr rfl
    intro q _
    unfold cover
    congr 1
    ext p
    simp [cross_comm (p := p) (q := q)]

private def stepIn (x : ℤ) : ℤ := if x%3 = 0 then 1 else -1
private def candidatePair (p : Cell) : Cell × Cell :=
  if p.1%3 = 1 then (p, (p.1,p.2-stepIn p.2))
  else if p.2%3 = 1 then (p, (p.1-stepIn p.1,p.2))
  else ((p.1+stepIn p.1,p.2), (p.1,p.2+stepIn p.2))

theorem cap_le_of_residues (n : ℕ) (p : Cell) (h : p.1%3 ≠ 1 ∨ p.2%3 ≠ 1) :
    cap n p ≤ 2 := by
  let t := candidatePair p
  have hs : ports n ∩ cross p ⊆ ({t.1,t.2} : Finset Cell) := by
    intro q hq
    obtain ⟨hq, hnear⟩ := mem_inter.mp hq
    have hport := (mem_filter.mp hq).2
    have hh := mem_cross.mp hnear
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [IsPort] at hport
    simp only [adjacent, Prod.mk.injEq] at hh
    simp only [mem_insert, mem_singleton, t, candidatePair, stepIn]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  exact (card_le_card hs).trans (card_le_two)

theorem residues_of_mem {n : ℕ} {p : Cell} (hp : p ∈ cells (n+1)) :
    p.1%3 ≠ 1 ∨ p.2%3 ≠ 1 := by
  obtain ⟨⟨⟨x,y⟩,o⟩, h, rfl⟩ := mem_image.mp hp
  have ho := (mem_product.mp h).2
  simp only [offsets, mem_insert, mem_singleton] at ho
  rcases ho with h|h|h|h|h|h|h|h <;> subst o <;> simp [refineCell]

theorem cap_le {n : ℕ} {p : Cell} (hp : p ∈ cells (n+1)) : cap (n+1) p ≤ 2 :=
  cap_le_of_residues _ _ (residues_of_mem hp)

theorem total (n : ℕ) (D : Finset Cell) (hs : D ⊆ cells (n+1)) (hd : dominates (n+1) D) :
    (∑ p ∈ cells (n+1), weight (n+1) D p) + (ports (n+1)).card = 2*D.card := by
  have h₁ : (∑ p ∈ D, (2 - cap (n+1) p)) + (∑ p ∈ D, cap (n+1) p) = 2*D.card := by
    rw [← sum_add_distrib]
    trans ∑ _p ∈ D, 2
    · exact sum_congr rfl (fun p hp => Nat.sub_add_cancel (cap_le (hs hp)))
    · simp [Nat.mul_comm]
  have h₂ : (∑ p ∈ ports (n+1), (cover D p - 1)) + (ports (n+1)).card =
      ∑ p ∈ ports (n+1), cover D p := by
    conv_lhs => rhs; rw [card_eq_sum_ones]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p hp => Nat.sub_add_cancel (cover_pos hd (ports_sub _ hp)))
  have h₃ := inc_total (n+1) D
  simp only [weight, sum_add_distrib, ← sum_filter]
  have heq (s : Finset Cell) (hs' : s ⊆ cells (n+1)) :
      ((cells (n+1)).filter (· ∈ s)) = s := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs' h,h⟩⟩
  rw [heq D hs, heq _ (ports_sub _)]
  omega

end CarpetCount

namespace CarpetUpper
open OMA.S_oeis_a291775 CarpetCoordinates

private def corners : Finset Cell := {(0,2),(2,0)}

private theorem corners_subset : corners ⊆ offsets := by decide

private def core (m : ℕ) : Finset Cell := ((cells m) ×ˢ corners).image refineCell

private def extra (m : ℕ) : Finset Cell := {(0,0),(side (m+1)-1,side (m+1)-1)}

private def chosen (m : ℕ) : Finset Cell := core m ∪ extra m

private theorem core_mem {m : ℕ} {p o : Cell} (hp : p ∈ cells m) (ho : o ∈ corners) :
    refineCell (p,o) ∈ core m :=
  Finset.mem_image.mpr ⟨(p,o),Finset.mem_product.mpr ⟨hp,ho⟩,rfl⟩

private theorem core_subset (m : ℕ) : core m ⊆ cells (m+1) := by
  intro q hq
  obtain ⟨⟨p,o⟩, h, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp,ho⟩ := Finset.mem_product.mp h
  exact refine_mem hp (corners_subset ho)

private theorem core_residue {m : ℕ} {p : Cell} (hp : p ∈ core m) :
    (p.1+p.2) % 3 = 2 := by
  obtain ⟨⟨⟨x,y⟩,o⟩,h,rfl⟩ := Finset.mem_image.mp hp
  have ho := (Finset.mem_product.mp h).2
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl <;> simp only [refineCell] <;> omega

private theorem extra_cases {m : ℕ} {p : Cell} (hp : p ∈ extra m) :
    p = (0,0) ∨ p = (side (m+1)-1,side (m+1)-1) := by
  simpa only [extra, Finset.mem_insert, Finset.mem_singleton] using hp

private theorem extra_subset (m : ℕ) : extra m ⊆ cells (m+1) := by
  intro p hp
  have hs := side_pos (m+1)
  rcases extra_cases hp with rfl | rfl
  · exact boundary_mem (by simp) (by simpa using hs) (by simp) (by simpa using hs)
      (Or.inl rfl)
  · exact boundary_mem (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (Or.inr (Or.inl rfl))

private theorem chosen_subset (m : ℕ) : chosen m ⊆ cells (m+1) :=
  Finset.union_subset (core_subset m) (extra_subset m)

private theorem core_card (m : ℕ) : (core m).card = 2 * 8^m := by
  have hi : Set.InjOn refineCell ↑(cells m ×ˢ corners) := by
    intro p hp q hq he
    apply refine_injective_of_offsets _ _ he
    · exact corners_subset (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    · exact corners_subset (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
  have hc : corners.card = 2 := by decide
  rw [core, Finset.card_image_of_injOn hi, Finset.card_product, cells_card, hc, Nat.mul_comm]

private theorem extra_card (m : ℕ) : (extra m).card = 2 := by
  have hs := side_pos m
  have he : ((0,0) : Cell) ≠ (side (m+1)-1,side (m+1)-1) := by
    intro heq
    have hx := congrArg (fun p : Cell => p.1) heq
    simp only [side_succ] at hx
    omega
  simp [extra,he]

private theorem core_extra_disjoint (m : ℕ) : Disjoint (core m) (extra m) := by
  rw [Finset.disjoint_left]
  intro p hp he
  have hmod := core_residue hp
  rcases extra_cases he with rfl | rfl <;> simp only [side_succ] at hmod <;> omega

private theorem chosen_card (m : ℕ) : (chosen m).card = 2 * 8^m + 2 := by
  rw [chosen, Finset.card_union_of_disjoint (core_extra_disjoint m), core_card, extra_card]

private theorem no_adj_extra_core {m : ℕ} {p q : Cell}
    (hp : p ∈ extra m) (hq : q ∈ core m) : ¬ adjacent p q := by
  have hmod := core_residue hq
  have hq' := cells_bounds (core_subset m hq)
  intro h
  rcases extra_cases hp with rfl | rfl
  · simp only [adjacent] at h
    omega
  · simp only [adjacent, side_succ] at h hq'
    omega

private theorem chosen_independent (m : ℕ) : independent (chosen m) := by
  intro p hp q hq h
  rcases Finset.mem_union.mp hp with hp' | hp'
  · rcases Finset.mem_union.mp hq with hq' | hq'
    · have hpmod := core_residue hp'
      have hqmod := core_residue hq'
      unfold adjacent at h
      omega
    · exact no_adj_extra_core hq' hp' (adjacent_symm h)
  · rcases Finset.mem_union.mp hq with hq' | hq'
    · exact no_adj_extra_core hp' hq' h
    · have hs := side_pos m
      rcases extra_cases hp' with rfl | rfl <;> rcases extra_cases hq' with rfl | rfl <;>
        simp only [adjacent, side_succ] at h <;> omega

private theorem chosen_core {m : ℕ} {p o : Cell} (hp : p ∈ cells m) (ho : o ∈ corners) :
    refineCell (p,o) ∈ chosen m :=
  Finset.mem_union_left _ (core_mem hp ho)

private theorem within_block {m : ℕ} {p o c : Cell}
    (hp : p ∈ cells m) (hc : c ∈ corners) (hoc : adjacent o c) :
    ∃ q ∈ chosen m, refineCell (p,o) = q ∨ adjacent (refineCell (p,o)) q := by
  refine ⟨refineCell (p,c),chosen_core hp hc,Or.inr ?_⟩
  simp only [adjacent, refineCell] at hoc ⊢
  omega

private theorem upper_corner {m : ℕ} {x y : ℤ} (hp : (x,y) ∈ cells m) :
    ∃ q ∈ chosen m, refineCell ((x,y),(2,2)) = q ∨ adjacent (refineCell ((x,y),(2,2))) q := by
  by_cases he : ((x,y) : Cell) = (side m-1,side m-1)
  · have h : refineCell ((x,y),(2,2)) = (side (m+1)-1,side (m+1)-1) := by
      rw [he, side_succ]
      simp only [refineCell, Prod.mk.injEq]
      omega
    refine ⟨_, Finset.mem_union_right _ ?_, Or.inl h⟩
    simp [extra]
  · rcases neNeighbor hp he with hR | hU
    · refine ⟨refineCell ((x+1,y),(0,2)),chosen_core hR (by decide),Or.inr ?_⟩
      refine adjacent_iff_steps.mpr (Or.inl ?_)
      simp only [refineCell, Prod.mk.injEq, and_true]
      omega
    · refine ⟨refineCell ((x,y+1),(2,0)),chosen_core hU (by decide),Or.inr ?_⟩
      refine adjacent_iff_steps.mpr (Or.inr (Or.inr (Or.inl ?_)))
      simp only [refineCell, Prod.mk.injEq, true_and]
      omega

private theorem lower_corner {m : ℕ} {x y : ℤ} (hp : (x,y) ∈ cells m) :
    ∃ q ∈ chosen m, refineCell ((x,y),(0,0)) = q ∨ adjacent (refineCell ((x,y),(0,0))) q := by
  by_cases he : ((x,y) : Cell) = (0,0)
  · have h : refineCell ((x,y),(0,0)) = (0,0) := by rw [he]; decide
    refine ⟨_, Finset.mem_union_right _ ?_, Or.inl h⟩
    simp [extra]
  · rcases swNeighbor hp he with hL | hD
    · refine ⟨refineCell ((x-1,y),(2,0)),chosen_core hL (by decide),Or.inr ?_⟩
      refine adjacent_iff_steps.mpr (Or.inr (Or.inl ?_))
      simp only [refineCell, Prod.mk.injEq, and_true]
      omega
    · refine ⟨refineCell ((x,y-1),(0,2)),chosen_core hD (by decide),Or.inr ?_⟩
      refine adjacent_iff_steps.mpr (Or.inr (Or.inr (Or.inr ?_)))
      simp only [refineCell, Prod.mk.injEq, true_and]
      omega

private theorem chosen_dominates (m : ℕ) : dominates (m+1) (chosen m) := by
  intro q hq
  obtain ⟨⟨x,y⟩, hp, o, ho, rfl⟩ := cells_split hq
  rcases offset_cases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_corner hp
  · exact within_block hp (c := (2,0)) (by decide) (by unfold adjacent; decide)
  · exact ⟨_,chosen_core hp (by decide),Or.inl rfl⟩
  · exact within_block hp (c := (2,0)) (by decide) (by unfold adjacent; decide)
  · exact upper_corner hp
  · exact within_block hp (c := (0,2)) (by decide) (by unfold adjacent; decide)
  · exact ⟨_,chosen_core hp (by decide),Or.inl rfl⟩
  · exact within_block hp (c := (0,2)) (by decide) (by unfold adjacent; decide)

/-- The two selected corners per block, together with two corners on the outside square. -/
theorem independent_dominating_succ (m : ℕ) :
    ∃ D : Finset Cell, D ⊆ cells (m+1) ∧ dominates (m+1) D ∧ independent D ∧
      D.card = 2 * 8^m + 2 :=
  ⟨chosen m,chosen_subset m,chosen_dominates m,chosen_independent m,chosen_card m⟩

theorem carpet_upper (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : Finset Cell, D ⊆ cells n ∧ dominates n D ∧ independent D ∧
      D.card = 2^(3*n-2)+2 := by
  cases n with
  | zero => omega
  | succ m =>
    have he : 3*(m+1)-2 = 3*m+1 := by omega
    have h8 : (8:ℕ)^m = 2^(3*m) := by rw [pow_mul]; rfl
    have h := independent_dominating_succ m
    rwa [he, pow_succ, Nat.mul_comm _ 2, ← h8]

end CarpetUpper

namespace CarpetSymmetry
open OMA.S_oeis_a291775 CarpetCoordinates

private theorem image_mem_of_involution {f : Cell → Cell} (hf : Function.Involutive f)
    {D : Finset Cell} {p : Cell} : p ∈ D.image f ↔ f p ∈ D := by
  constructor
  · rintro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    rw [hf q]
    exact hq
  · intro h
    exact Finset.mem_image.mpr ⟨f p,h,hf p⟩

private theorem image_dominating_set {n : ℕ} {D : Finset Cell} {f : Cell → Cell}
    (hf : Function.Involutive f)
    (hcell : ∀ {p : Cell}, p ∈ cells n → f p ∈ cells n)
    (hadj : ∀ {p q : Cell}, adjacent p q → adjacent (f p) (f q))
    (hD : D ⊆ cells n) (hd : dominates n D) :
    D.image f ⊆ cells n ∧ dominates n (D.image f) ∧ (D.image f).card = D.card := by
  refine ⟨?_, ?_, Finset.card_image_of_injective _ hf.injective⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hcell (hD hq)
  · intro p hp
    obtain ⟨q,hq,hcover⟩ := hd (f p) (hcell hp)
    refine ⟨f q, Finset.mem_image_of_mem _ hq, ?_⟩
    rcases hcover with he | ha
    · exact Or.inl ((hf p).symm.trans (congrArg f he))
    · exact Or.inr (by simpa only [hf p] using hadj ha)

private def reorient (n : ℕ) (x y : ℤ) (p : Cell) : Cell :=
  (if x = 0 then p.1 else side n-1-p.1, if y = 0 then p.2 else side n-1-p.2)

private theorem reorient_involutive (n : ℕ) (x y : ℤ) : Function.Involutive (reorient n x y) := by
  rintro ⟨u,v⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [reorient, hx, hy]

private theorem reorient_cells {n : ℕ} (x y : ℤ) {p : Cell} (hp : p ∈ cells n) :
    reorient n x y p ∈ cells n := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simpa only [reorient, hx, hy, if_true, Prod.eta] using hp
    · simpa only [reorient, hx, hy, if_true, if_false] using mirrorY_mem hp
  · by_cases hy : y = 0
    · simpa only [reorient, hx, hy, if_false, if_true] using mirrorX_mem hp
    · simpa only [reorient, hx, hy, if_false] using mirrorY_mem (mirrorX_mem hp)

private theorem reorient_adjacent {n : ℕ} (x y : ℤ) {p q : Cell} (hp : adjacent p q) :
    adjacent (reorient n x y p) (reorient n x y q) := by
  rcases p with ⟨u,v⟩
  rcases q with ⟨r,s⟩
  simp only [adjacent] at hp
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [reorient, hx, hy, adjacent] <;> omega

private theorem reorient_origin {n : ℕ} {x y : ℤ}
    (hx : x=0 ∨ x=side n-1) (hy : y=0 ∨ y=side n-1) :
    reorient n x y (0,0) = (x,y) := by
  by_cases h₁ : x=0 <;> by_cases h₂ : y=0 <;>
    simp [reorient, h₁, h₂] <;> omega

private def swap (p : Cell) : Cell := (p.2,p.1)

private theorem swap_involutive : Function.Involutive swap := fun _ => rfl

private theorem swap_adjacent {p q : Cell} (h : adjacent p q) : adjacent (swap p) (swap q) := by
  simpa only [adjacent, swap, or_comm] using h

private theorem origin_neighbor {n : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells n) (hd : dominates n D) (hmiss : ((0,0) : Cell) ∉ D) :
    ((1,0) : Cell) ∈ D ∨ ((0,1) : Cell) ∈ D := by
  have hs := side_pos n
  have hzero : ((0,0) : Cell) ∈ cells n :=
    boundary_mem (by simp) (by simpa using hs) (by simp) (by simpa using hs) (Or.inl rfl)
  obtain ⟨q,hq,he | ha⟩ := hd (0,0) hzero
  · exact (hmiss (he.symm ▸ hq)).elim
  · have hb := cells_bounds (hD hq)
    rcases adjacent_iff_steps.mp ha with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using hq)
    · exact (by omega : False).elim
    · exact Or.inr (by simpa using hq)
    · exact (by omega : False).elim

/-- Arrange an omitted outside corner at the origin and a selected neighbor on the bottom edge. -/
theorem normalize_missing_corner {n : ℕ} {D : Finset Cell} {x y : ℤ}
    (hD : D ⊆ cells n) (hd : dominates n D)
    (hx : x=0 ∨ x=side n-1) (hy : y=0 ∨ y=side n-1) (hmiss : (x,y) ∉ D) :
    ∃ E : Finset Cell, E ⊆ cells n ∧ dominates n E ∧ E.card = D.card ∧
      ((0,0) : Cell) ∉ E ∧ ((1,0) : Cell) ∈ E := by
  let f := reorient n x y
  let F := D.image f
  have hf := reorient_involutive n x y
  obtain ⟨hF,hFd,hFc⟩ :=
    image_dominating_set hf (reorient_cells x y) (reorient_adjacent x y) hD hd
  have hFmiss : ((0,0) : Cell) ∉ F := by
    intro hp
    have hp' := (image_mem_of_involution hf).mp hp
    rw [reorient_origin hx hy] at hp'
    exact hmiss hp'
  rcases origin_neighbor hF hFd hFmiss with h1 | h2
  · exact ⟨F,hF,hFd,hFc,hFmiss,h1⟩
  · obtain ⟨hE,hEd,hEc⟩ := image_dominating_set swap_involutive swap_mem swap_adjacent hF hFd
    exact ⟨F.image swap,hE,hEd,hEc.trans hFc,
      fun hp => hFmiss ((image_mem_of_involution swap_involutive).mp hp),
      (image_mem_of_involution swap_involutive).mpr h2⟩

end CarpetSymmetry

namespace CarpetLocal
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount Finset

private def portOffsets : Finset Cell := offsets.filter IsPort

theorem ports_card (n : ℕ) : (ports (n+1)).card = 4*8^n := by
  have him : ports (n+1) = ((cells n) ×ˢ portOffsets).image refineCell := by
    ext q
    constructor
    · intro hq
      obtain ⟨hc,hp⟩ := mem_filter.mp hq
      obtain ⟨p,hp',o,ho,rfl⟩ := cells_split hc
      refine mem_image.mpr ⟨(p,o),mem_product.mpr ⟨hp',mem_filter.mpr ⟨ho,?_⟩⟩,rfl⟩
      simpa [IsPort, refineCell] using hp
    · intro hq
      obtain ⟨⟨p,o⟩,h,rfl⟩ := mem_image.mp hq
      obtain ⟨hp,ho⟩ := mem_product.mp h
      obtain ⟨ho,hpo⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨refine_mem hp ho,by simpa [IsPort,refineCell] using hpo⟩
  have hi : Set.InjOn refineCell ↑(cells n ×ˢ portOffsets) := by
    intro a ha b hb he
    exact refine_injective_of_offsets (mem_filter.mp (mem_product.mp ha).2).1
      (mem_filter.mp (mem_product.mp hb).2).1 he
  have hc : portOffsets.card = 4 := by decide
  rw [him,card_image_of_injOn hi,card_product,cells_card,hc,Nat.mul_comm]

theorem zero_mem (n : ℕ) : ((0,0) : Cell) ∈ cells n :=
  boundary_mem (by decide) (side_pos _) (by decide) (side_pos _) (Or.inl rfl)

/-- Every larger carpet has exactly the same lower-left 9-by-9 corner. -/
theorem first_square (n : ℕ) (p : Cell) (hx : p.1 < 9) (hy : p.2 < 9) :
    p ∈ cells (n+2) ↔ p ∈ cells 2 := by
  by_cases hn : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rw [cells_succ_iff, cells_succ_iff (n := 1), cells_succ_iff (n := n), cells_succ_iff (n := 0)]
    have h₁ : p.1 / 3 / 3 = 0 := by omega
    have h₂ : p.2 / 3 / 3 = 0 := by omega
    simp [h₁,h₂,zero_mem]
  · constructor <;> intro h <;> obtain ⟨hx,_,hy,_⟩ := cells_bounds h <;> omega

def lowRow (n : ℕ) : Finset Cell := (cells n).filter (fun p => p.2 ≤ 3)

theorem two_le_of_low_witness {n : ℕ} {D : Finset Cell} {p q : Cell}
    (hp : p ∈ lowRow n) (hq : q ∈ lowRow n) (hne : p ≠ q)
    (hwp : 0 < weight n D p) (hwq : 0 < weight n D q) :
    2 ≤ ∑ u ∈ lowRow n, weight n D u := by
  have hs : ({p,q} : Finset Cell) ⊆ lowRow n := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hp
    · exact (mem_singleton.mp h) ▸ hq
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := weight n D) (by intros; omega)
  rw [sum_pair hne] at h
  omega

theorem near_small {p q : Cell} (hp : p.1 < 8 ∧ p.2 < 8) (hq : q ∈ cross p) :
    q.1 < 9 ∧ q.2 < 9 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  have h := mem_cross.mp hq
  simp only [Prod.mk.injEq,adjacent] at h
  omega

theorem cap_small (n : ℕ) {p : Cell} (hp : p.1 < 8 ∧ p.2 < 8) :
    cap (n+2) p = cap 2 p := by
  unfold cap
  congr 1
  ext q
  simp only [mem_inter, ports, mem_filter]
  by_cases h : q ∈ cross p
  · have hb := near_small hp h
    rw [first_square n q hb.1 hb.2]
  · simp [h]

theorem cover_pair {p a b : Cell} {D : Finset Cell} (ha : a ∈ D) (hb : b ∈ D)
    (h₁ : a ∈ cross p) (h₂ : b ∈ cross p) (hne : a ≠ b) : 2 ≤ cover D p := by
  have hs : ({a,b} : Finset Cell) ⊆ D ∩ cross p := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact mem_inter.mpr ⟨ha,h₁⟩
    · exact (mem_singleton.mp h) ▸ mem_inter.mpr ⟨hb,h₂⟩
  simpa [cover,hne] using card_le_card hs

private def inNine (p : Cell) : Prop :=
  0 ≤ p.1 ∧ p.1 < 9 ∧ 0 ≤ p.2 ∧ p.2 < 9 ∧
  (p.1%3 ≠ 1 ∨ p.2%3 ≠ 1) ∧ (p.1/3%3 ≠ 1 ∨ p.2/3%3 ≠ 1)
private instance (p : Cell) : Decidable (inNine p) := by unfold inNine; infer_instance

private theorem nine_iff (p : Cell) : p ∈ cells 2 ↔ inNine p := by
  rw [cells_succ_iff,cells_succ_iff]
  simp only [cells,mem_singleton,Prod.mk.injEq,mem_offsets_iff,inNine]
  omega

private def smallCap (p : Cell) :=
  ((cross p).filter (fun q => inNine q ∧ IsPort q)).card

private theorem eq_smallCap (p : Cell) : cap 2 p = smallCap p := by
  unfold cap smallCap
  congr 1
  ext q
  simp only [ports,mem_inter,mem_filter,nine_iff]
  tauto

private theorem choose_small {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (p : Cell) (hp : inNine p)
    (hw : p.1 < 8 ∧ p.2 < 8) (t : Finset Cell) (ht : (cross p).filter inNine = t) :
    ∃ q ∈ t, q ∈ D := by
  obtain ⟨q,hq,hnear⟩ := hd p ((first_square n _ (by omega) (by omega)).mpr ((nine_iff p).mpr hp))
  have h := mem_cross.mpr hnear
  have hsmall := near_small hw h
  exact ⟨q,ht ▸ mem_filter.mpr ⟨h,(nine_iff q).mp ((first_square n _ hsmall.1 hsmall.2).mp (hs hq))⟩,hq⟩

private def localPort (p : Cell) : Prop :=
  (inNine p ∧ IsPort p) ∧ p.1 < 8 ∧ p.2 ≤ 3

private instance (p : Cell) : Decidable (localPort p) := by unfold localPort; infer_instance

/-- A selected bottom port adjacent to a missing corner forces at least two
units in the bottom strip. Only the first two bottom blocks enter the proof. -/
theorem missing_two {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (h00 : ((0,0) : Cell) ∉ D) (h10 : ((1,0) : Cell) ∈ D) :
    2 ≤ ∑ p ∈ lowRow (n+2), weight (n+2) D p := by
  classical
  by_contra! hsmall
  let base : Cell := (1,0)
  have liftPort (p : Cell) (hp : localPort p) : p ∈ ports (n+2) ∧ p ∈ lowRow (n+2) := by
    obtain ⟨hc,ht⟩ := hp.1
    replace hc := (nine_iff p).mpr hc
    have hm := (first_square n p (by have := hp.2.1; omega) (by have := hp.2.2; omega)).mpr hc
    exact ⟨mem_filter.mpr ⟨hm,ht⟩,mem_filter.mpr ⟨hm,hp.2.2⟩⟩
  have hb : localPort base := by decide
  have cb : cap (n+2) base = 1 :=
    (cap_small n (p := base) (by decide)).trans ((eq_smallCap _).trans (by decide))
  have bw : 0 < weight (n+2) D base := by
    have hsel : base ∈ D := h10
    simp [weight,hsel,cb]
  have noOther (p : Cell) (hp : localPort p) (hne : base ≠ p) :
      weight (n+2) D p = 0 := by
    by_contra! h
    have := two_le_of_low_witness (liftPort base hb).2 (liftPort p hp).2 hne bw (Nat.pos_of_ne_zero h)
    omega
  have noSingle (p : Cell) (hp : localPort p) (hc : smallCap p = 1) (hne : base ≠ p) :
      p ∉ D := by
    intro h
    have he := noOther p hp hne
    have hw : p.1 < 8 ∧ p.2 < 8 := ⟨hp.2.1, by have := hp.2.2; omega⟩
    simp [weight,h,cap_small n hw,eq_smallCap,hc] at he
  have atMost (p : Cell) (hp : localPort p) : cover D p ≤ 1 := by
    by_cases h : base = p
    · subst p
      have hh := single_le_sum (f := weight (n+2) D) (fun _ _ => Nat.zero_le _) (liftPort base hb).2
      have hsel : base ∈ D := h10
      have hle : weight (n+2) D base ≤ 1 := by omega
      simp [weight,hsel,cb,(liftPort base hb).1] at hle
      omega
    · have hh := noOther p hp h
      simp [weight,(liftPort p hp).1] at hh
      omega
  have exclude (p a b : Cell) (hp : localPort p) (ha : a ∈ cross p) (hb' : b ∈ cross p)
      (hne : a ≠ b) : ¬ (a ∈ D ∧ b ∈ D) := by
    rintro ⟨had,hbd⟩
    have := cover_pair had hbd ha hb' hne
    have := atMost p hp
    omega
  have s01 := noSingle (0,1) (by decide) (by decide) (by decide)
  have s40 := noSingle (4,0) (by decide) (by decide) (by decide)
  have s42 := noSingle (4,2) (by decide) (by decide) (by decide)
  have d01 := choose_small hs hd (0,1) (by decide) (by decide) {(0,0),(0,1),(0,2)} (by decide)
  have d21 := choose_small hs hd (2,1) (by decide) (by decide) {(2,0),(2,1),(2,2),(3,1)} (by decide)
  have d40 := choose_small hs hd (4,0) (by decide) (by decide) {(3,0),(4,0),(5,0)} (by decide)
  have d42 := choose_small hs hd (4,2) (by decide) (by decide) {(3,2),(4,2),(5,2)} (by decide)
  simp only [exists_mem_insert, mem_singleton, exists_eq_left] at d01 d21 d40 d42
  have a := exclude (1,0) (1,0) (2,0) (by decide) (by decide) (by decide) (by decide)
  have b := exclude (1,2) (0,2) (2,2) (by decide) (by decide) (by decide) (by decide)
  have c := exclude (3,1) (2,1) (3,0) (by decide) (by decide) (by decide) (by decide)
  have d := exclude (3,1) (2,1) (3,2) (by decide) (by decide) (by decide) (by decide)
  have e := exclude (3,1) (3,1) (3,0) (by decide) (by decide) (by decide) (by decide)
  have f := exclude (3,1) (3,1) (3,2) (by decide) (by decide) (by decide) (by decide)
  have g := exclude (5,1) (5,0) (5,2) (by decide) (by decide) (by decide) (by decide)
  have h02 := (d01.resolve_left h00).resolve_left s01
  have h20 : ((2,0):Cell) ∉ D := fun h => a ⟨h10,h⟩
  have h22 : ((2,2):Cell) ∉ D := fun h => b ⟨h02,h⟩
  have hbridge : ((2,1):Cell) ∈ D ∨ ((3,1):Cell) ∈ D := by
    rcases d21.resolve_left h20 with h|h
    · exact Or.inl h
    · exact Or.inr (h.resolve_left h22)
  have h30 : ((3,0):Cell) ∉ D := fun h => hbridge.elim (fun z => c ⟨z,h⟩) (fun z => e ⟨z,h⟩)
  have h32 : ((3,2):Cell) ∉ D := fun h => hbridge.elim (fun z => d ⟨z,h⟩) (fun z => f ⟨z,h⟩)
  exact g ⟨(d40.resolve_left h30).resolve_left s40,(d42.resolve_left h32).resolve_left s42⟩

end CarpetLocal

namespace CarpetBoundary

open OMA.S_oeis_a291775
open CarpetCoordinates CarpetCount

inductive Side where
  | bottom | top | left | right
  deriving DecidableEq

instance : Fintype Side where
  elems := {.bottom, .top, .left, .right}
  complete e := by cases e <;> simp

/-- The first coordinate runs along an edge and the second points into the square. -/
def frame (e : Side) (width : ℤ) (p : Cell) : Cell :=
  match e with
  | .bottom => p
  | .top => (p.1, width - 1 - p.2)
  | .left => (p.2, p.1)
  | .right => (width - 1 - p.2, p.1)

def unframe (e : Side) (width : ℤ) (p : Cell) : Cell :=
  match e with
  | .bottom => p
  | .top => (p.1, width - 1 - p.2)
  | .left => (p.2, p.1)
  | .right => (p.2, width - 1 - p.1)

@[simp] theorem frame_unframe (e : Side) (width : ℤ) (p : Cell) :
    frame e width (unframe e width p) = p := by
  rcases p with ⟨x, y⟩
  cases e <;> simp [frame, unframe]

@[simp] theorem unframe_frame (e : Side) (width : ℤ) (p : Cell) :
    unframe e width (frame e width p) = p := by
  rcases p with ⟨x, y⟩
  cases e <;> simp [frame, unframe]

theorem frame_injective (e : Side) (width : ℤ) : Function.Injective (frame e width) := by
  intro p q h
  simpa only [unframe_frame] using congrArg (unframe e width) h

theorem frame_mem_iff (e : Side) {n : ℕ} {p : Cell} :
    frame e (side n) p ∈ cells n ↔ p ∈ cells n := by
  have forward (e : Side) {q : Cell} (hq : q ∈ cells n) : frame e (side n) q ∈ cells n := by
    cases e with
    | bottom => exact hq
    | top => exact mirrorY_mem hq
    | left => exact swap_mem hq
    | right => exact mirrorX_mem (swap_mem hq)
  refine ⟨?_, forward e⟩
  intro hp
  have hu (e : Side) {q : Cell} (hq : q ∈ cells n) : unframe e (side n) q ∈ cells n := by
    cases e with
    | bottom => exact hq
    | top => exact mirrorY_mem hq
    | left => exact swap_mem hq
    | right => exact swap_mem (mirrorX_mem hq)
  simpa only [unframe_frame] using hu e hp

theorem frame_adjacent_iff (e : Side) (width : ℤ) (p q : Cell) :
    adjacent (frame e width p) (frame e width q) ↔ adjacent p q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  cases e <;> simp only [frame, adjacent] <;> omega

def point (e : Side) (n i : ℕ) (x y : ℤ) : Cell :=
  frame e (side (n+1)) (3 * (i : ℤ) + x, y)

private lemma frame_x_congr {e : Side} {width x x' y : ℤ} (hx : x = x') :
    frame e width (x,y) = frame e width (x',y) := by rw [hx]

theorem point_mem {e : Side} {n i : ℕ} {x y : ℤ}
    (hi : i < 3^n) (hoff : (x,y) ∈ offsets) : point e n i x y ∈ cells (n+1) := by
  have hi' : (i : ℤ) < side n := by
    change (i : ℤ) < (3 : ℤ)^n
    exact_mod_cast hi
  have hb : ((i : ℤ),0) ∈ cells n :=
    boundary_mem (by positivity) hi' (by simp) (side_pos n) (Or.inr (Or.inr (Or.inl rfl)))
  apply (frame_mem_iff e).mpr
  simpa [refineCell] using refine_mem hb hoff

def covers (p q : Cell) : Prop := p = q ∨ adjacent p q

def doubled (D : Finset Cell) (p : Cell) : Prop :=
  ∃ q ∈ D, ∃ r ∈ D, q ≠ r ∧ covers p q ∧ covers p r

def sideWaste (e : Side) (n : ℕ) (D : Finset Cell) : Prop :=
  (∃ i < 3^n, point e n i 1 0 ∈ D) ∨
  (∃ i < 3^n, doubled D (point e n i 1 0)) ∨
  (∃ i, i + 1 < 3^n ∧ point e n i 2 1 ∈ D ∧ point e n (i+1) 0 1 ∈ D)

/-- An exclusive sequence that starts on the left and ends on the right switches
from left to right between consecutive indices. -/
theorem exists_transition (L R : ℕ → Prop) (k : ℕ) (hfirst : L 0) (hlast : R k)
    (hchoose : ∀ i ≤ k, (L i ∨ R i) ∧ ¬ (L i ∧ R i)) :
    ∃ i < k, L i ∧ R (i+1) := by
  induction k with
  | zero => exact ((hchoose 0 (by omega)).2 ⟨hfirst, hlast⟩).elim
  | succ k ih =>
    rcases (hchoose k (by omega)).1 with hl | hr
    · exact ⟨k, by omega, hl, hlast⟩
    · obtain ⟨i, hi, hil, hir⟩ := ih hr (fun j hj => hchoose j (by omega))
      exact ⟨i, by omega, hil, hir⟩

private lemma outer_cover_cases {e : Side} {n : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) {x : ℤ} {q : Cell} (hq : q ∈ D)
    (hc : covers (frame e (side (n+1)) (x,0)) q) :
    q = frame e (side (n+1)) (x,0) ∨ q = frame e (side (n+1)) (x+1,0) ∨
    q = frame e (side (n+1)) (x-1,0) ∨ q = frame e (side (n+1)) (x,1) := by
  let W := side (n+1)
  let q' := unframe e W q
  have hq' : frame e W q' = q := frame_unframe e W q
  have hgrid : q' ∈ cells (n+1) := (frame_mem_iff e).mp (hq'.symm ▸ hD hq)
  obtain heq | hAdj := hc
  · exact Or.inl heq.symm
  have hadj' : adjacent (x,0) q' := (frame_adjacent_iff e W _ _).mp (hq'.symm ▸ hAdj)
  rcases adjacent_iff_steps.mp hadj' with hr | hl | hu | hd
  · exact Or.inr (Or.inl (hq'.symm.trans (congrArg (frame e W) hr)))
  · exact Or.inr (Or.inr (Or.inl (hq'.symm.trans (congrArg (frame e W) hl))))
  · exact Or.inr (Or.inr (Or.inr (hq'.symm.trans (congrArg (frame e W) hu))))
  · have h := (cells_bounds hgrid).2.2.1
    rw [hd] at h
    norm_num at h

theorem middle_cover_cases {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) {q : Cell} (hq : q ∈ D) (hc : covers (point e n i 1 0) q) :
    q = point e n i 0 0 ∨ q = point e n i 1 0 ∨ q = point e n i 2 0 := by
  rcases outer_cover_cases (e := e) hD hq hc with he | hr | hl | hi
  · exact Or.inr (Or.inl he)
  · right
    right
    rw [hr, point]
    exact frame_x_congr (by omega)
  · exact Or.inl (by simpa [point] using hl)
  · have hhole : (3 * (i : ℤ) + 1, (1 : ℤ)) ∈ cells (n+1) :=
      (frame_mem_iff e).mp (hi ▸ hD hq)
    have hbad := (cells_succ_iff.mp hhole).2
    change ((3 * (i : ℤ) + 1) % 3, (1 : ℤ) % 3) ∈ offsets at hbad
    have heq : (3 * (i : ℤ) + 1) % 3 = 1 := by omega
    rw [heq] at hbad
    exact (by decide : (1, (1 : ℤ)) ∉ offsets) hbad |>.elim

private lemma seam_right_forced {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D) (hi : i < 3^n)
    (hr : point e n i 2 0 ∉ D) (hm : point e n i 1 0 ∉ D)
    (hn : point e n (i+1) 0 0 ∉ D) : point e n i 2 1 ∈ D := by
  obtain ⟨q, hq, hc⟩ := hdom _ (point_mem (e := e) hi (by decide : (2, (0 : ℤ)) ∈ offsets))
  rcases outer_cover_cases (e := e) hD hq hc with he | hx | hy | hz
  · rw [he] at hq
    exact (hr hq).elim
  · apply False.elim
    apply hn
    have eq : q = point e n (i+1) 0 0 := by
      rw [hx, point]
      apply frame_x_congr
      simp [Nat.cast_add]
      omega
    exact eq ▸ hq
  · have he : q = point e n i 1 0 := by
      rw [hy, point]
      exact frame_x_congr (by omega)
    exact (hm (he ▸ hq)).elim
  · rw [hz] at hq
    exact hq

private lemma seam_left_forced {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D) (hi : i+1 < 3^n)
    (hl : point e n (i+1) 0 0 ∉ D) (hm : point e n (i+1) 1 0 ∉ D)
    (hp : point e n i 2 0 ∉ D) : point e n (i+1) 0 1 ∈ D := by
  obtain ⟨q, hq, hc⟩ := hdom _ (point_mem (e := e) hi (by decide : (0, (0 : ℤ)) ∈ offsets))
  rcases outer_cover_cases (e := e) hD hq hc with he | hx | hy | hz
  · rw [he] at hq
    exact (hl hq).elim
  · exact (hm ((by simpa [point] using hx : q = point e n (i+1) 1 0) ▸ hq)).elim
  · apply False.elim
    apply hp
    have eq : q = point e n i 2 0 := by
      rw [hy, point]
      apply frame_x_congr
      simp [Nat.cast_add]
      omega
    exact eq ▸ hq
  · rw [hz] at hq
    exact hq

/-- Two selected global corners force a selected boundary middle, double coverage of
a middle, or selection of two opposing ports at one interior seam. -/
theorem both_corners_waste (e : Side) (n : ℕ) (D : Finset Cell)
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D)
    (hfirst : point e n 0 0 0 ∈ D) (hlast : point e n (3^n-1) 2 0 ∈ D) :
    sideWaste e n D := by
  classical
  by_contra hbad
  have hmid (i : ℕ) (hi : i < 3^n) : point e n i 1 0 ∉ D := fun h =>
    hbad (Or.inl ⟨i, hi, h⟩)
  let L (i : ℕ) : Prop := point e n i 0 0 ∈ D
  let R (i : ℕ) : Prop := point e n i 2 0 ∈ D
  have hone (i : ℕ) (hi : i < 3^n) : (L i ∨ R i) ∧ ¬ (L i ∧ R i) := by
    constructor
    · obtain ⟨q, hq, hc⟩ := hdom _ (point_mem (e := e) hi (by decide : (1, (0 : ℤ)) ∈ offsets))
      rcases middle_cover_cases (e := e) hD hq hc with hl | hm | hr
      · rw [hl] at hq
        exact Or.inl hq
      · exact ((hmid i hi) (hm ▸ hq)).elim
      · rw [hr] at hq
        exact Or.inr hq
    · rintro ⟨hl, hr⟩
      apply hbad
      refine Or.inr (Or.inl ⟨i, hi, _, hl, _, hr, ?_, ?_, ?_⟩)
      · intro eq
        have h := frame_injective e (side (n+1)) eq
        simp only [Prod.mk.injEq] at h
        omega
      · exact Or.inr ((frame_adjacent_iff e (side (n+1)) _ _).mpr (by simp [adjacent]))
      · exact Or.inr ((frame_adjacent_iff e (side (n+1)) _ _).mpr (by
          simp [adjacent]
          omega))
  have ht : 0 < (3 : ℕ)^n := by positivity
  obtain ⟨i, hi, hL, hR⟩ := exists_transition L R (3^n-1) hfirst hlast
    (fun j hj => hone j (by omega))
  have h1 : i < 3^n := by omega
  have h2 : i+1 < 3^n := by omega
  have hnR : ¬ R i := fun hr => (hone i h1).2 ⟨hL, hr⟩
  have hnL : ¬ L (i+1) := fun hl => (hone (i+1) h2).2 ⟨hl, hR⟩
  have hr := seam_right_forced hD hdom h1 hnR (hmid i h1) hnL
  have hl := seam_left_forced hD hdom h2 hnL (hmid (i+1) h2) hnR
  exact hbad (Or.inr (Or.inr ⟨i, h2, hr, hl⟩))

/-- The boundary middles and interior seam ports occupy disjoint strips on distinct sides. -/
def region (e : Side) (n : ℕ) (p : Cell) : Prop :=
  let q := unframe e (side (n+1)) p
  (q.2 = 0 ∧ 1 ≤ q.1 ∧ q.1 ≤ side (n+1)-2) ∨
    (q.2 = 1 ∧ 2 ≤ q.1 ∧ q.1 ≤ side (n+1)-3)

theorem middle_region {e : Side} {n i : ℕ} (hi : i < 3^n) :
    region e n (point e n i 1 0) := by
  have hi' : (i : ℤ) < side n := by
    change (i : ℤ) < (3 : ℤ)^n
    exact_mod_cast hi
  simp only [region, point, unframe_frame, side_succ]
  left
  exact ⟨trivial, by omega, by omega⟩

theorem seam_region {e : Side} {n i : ℕ} (hi : i+1 < 3^n) :
    region e n (point e n i 2 1) := by
  have hi' : (i : ℤ)+1 < side n := by
    change (i : ℤ)+1 < (3 : ℤ)^n
    exact_mod_cast hi
  simp only [region, point, unframe_frame, side_succ]
  right
  exact ⟨trivial, by omega, by omega⟩

theorem region_disjoint {e f : Side} {n : ℕ} {p : Cell} (hn : 1 ≤ n) (hef : e ≠ f)
    (he : region e n p) (hf : region f n p) : False := by
  have hw : 9 ≤ side (n+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [side_succ, side_succ]
    have hj := side_pos j
    omega
  rcases p with ⟨x,y⟩
  cases e <;> cases f <;> simp [region, unframe] at he hf <;> first | exact hef rfl | omega

theorem seam_adjacent (e : Side) (n i : ℕ) :
    adjacent (point e n i 2 1) (point e n (i+1) 0 1) := by
  apply (frame_adjacent_iff e (side (n+1)) _ _).mpr
  unfold adjacent
  refine Or.inl ⟨rfl, Or.inl ?_⟩
  change 3 * (i : ℤ) + 2 + 1 = 3 * ((i+1 : ℕ) : ℤ) + 0
  simp [Nat.cast_add]
  omega

@[simp] theorem first_point (e : Side) (n : ℕ) :
    point e n 0 0 0 = frame e (side (n+1)) (0,0) := by simp [point]

theorem last_point (e : Side) (n : ℕ) :
    point e n (3^n-1) 2 0 = frame e (side (n+1)) (side (n+1)-1,0) := by
  have h : 1 ≤ (3 : ℕ)^n := Nat.succ_le_of_lt (by positivity)
  unfold point
  apply frame_x_congr
  rw [Nat.cast_sub h, Nat.cast_one, Nat.cast_pow, side_succ]
  change 3 * ((3 : ℤ)^n - 1) + 2 = 3 * (3 : ℤ)^n - 1
  omega

private lemma point_isPort_iff (e : Side) (n i : ℕ) (x y : ℤ) :
    IsPort (point e n i x y) ↔ IsPort (x,y) := by
  cases e <;> simp [point, frame, IsPort, side_succ] <;> omega

private lemma middle_port {e : Side} {n i : ℕ} (hi : i < 3^n) :
    point e n i 1 0 ∈ ports (n+1) :=
  Finset.mem_filter.mpr ⟨point_mem hi (by decide), (point_isPort_iff e n i 1 0).mpr (by decide)⟩

private lemma seam_port {e : Side} {n i : ℕ} (hi : i < 3^n) :
    point e n i 2 1 ∈ ports (n+1) :=
  Finset.mem_filter.mpr ⟨point_mem hi (by decide), (point_isPort_iff e n i 2 1).mpr (by decide)⟩

theorem middle_cap {e : Side} {n i : ℕ} (hi : i < 3^n) :
    cap (n+1) (point e n i 1 0) = 1 := by
  have heq : ports (n+1) ∩ cross (point e n i 1 0) = {point e n i 1 0} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hq, hc⟩
      have hqport := (Finset.mem_filter.mp hq).2
      rcases middle_cover_cases (e := e) (ports_sub (n+1)) hq (mem_cross.mp hc) with h | h | h
      · rw [h] at hqport
        exact ((by decide : ¬ IsPort ((0,0) : Cell))
          ((point_isPort_iff e n i 0 0).mp hqport)).elim
      · exact h
      · rw [h] at hqport
        exact ((by decide : ¬ IsPort ((2,0) : Cell))
          ((point_isPort_iff e n i 2 0).mp hqport)).elim
    · rintro rfl
      exact ⟨middle_port hi, mem_cross.mpr (Or.inl rfl)⟩
  simp [cap, heq]

private lemma cover_ge_two {D : Finset Cell} {p : Cell} (h : doubled D p) : 2 ≤ cover D p := by
  obtain ⟨q, hqD, r, hrD, hne, hq, hr⟩ := h
  have hs : ({q,r} : Finset Cell) ⊆ D ∩ cross p := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_inter.mpr ⟨hqD, mem_cross.mpr hq⟩
    · obtain rfl := Finset.mem_singleton.mp hw
      exact Finset.mem_inter.mpr ⟨hrD, mem_cross.mpr hr⟩
  calc
    2 = ({q,r} : Finset Cell).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hs

private lemma positive_of_doubled {D : Finset Cell} {n : ℕ} {p : Cell}
    (hp : p ∈ ports n) (h : doubled D p) : 0 < weight n D p := by
  have hh := cover_ge_two h
  unfold weight
  rw [if_pos hp]
  omega

/-- When both corners are selected, the side contains a positive contribution to waste. -/
theorem both_corners_positive_weight (e : Side) (n : ℕ) (D : Finset Cell)
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D)
    (hfirst : point e n 0 0 0 ∈ D) (hlast : point e n (3^n-1) 2 0 ∈ D) :
    ∃ p ∈ cells (n+1), region e n p ∧ 0 < weight (n+1) D p := by
  rcases both_corners_waste e n D hD hdom hfirst hlast with h | h | h
  · obtain ⟨i, hi, hp⟩ := h
    refine ⟨point e n i 1 0, hD hp, middle_region hi, ?_⟩
    unfold weight
    rw [if_pos hp, middle_cap hi]
    omega
  · obtain ⟨i, hi, hp⟩ := h
    have hm : point e n i 1 0 ∈ ports (n+1) := middle_port hi
    exact ⟨point e n i 1 0, ports_sub (n+1) hm, middle_region hi, positive_of_doubled hm hp⟩
  · obtain ⟨i, hi, hp, hq⟩ := h
    have hadj := seam_adjacent e n i
    have hne : point e n i 2 1 ≠ point e n (i+1) 0 1 := by
      intro h
      rw [h] at hadj
      simp [adjacent] at hadj
    have hd : doubled D (point e n i 2 1) :=
      ⟨_, hp, _, hq, hne, Or.inl rfl, Or.inr hadj⟩
    have hm : point e n i 2 1 ∈ ports (n+1) := seam_port (by omega)
    exact ⟨point e n i 2 1, hD hp, seam_region hi, positive_of_doubled hm hd⟩

end CarpetBoundary

namespace CarpetLocal
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount CarpetBoundary

/-- The top side consumes at least one unit, including the case where its
endpoint is dominated by a singleton on the perpendicular side. -/
theorem top_positive {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) :
    ∃ p ∈ cells (n+2), side (n+2)-2 ≤ p.2 ∧ 0 < weight (n+2) D p := by
  let m := n+1
  let W := side (m+1)
  let k := 3^m-1
  have hpow : 0 < (3 : ℕ)^m := Nat.pow_pos (by decide)
  have hlast : k < 3^m := by dsimp [k]; omega
  have hk : (k : ℤ) + 1 = side m := by
    have h : k+1 = 3^m := by dsimp [k]; omega
    change (k:ℤ)+1 = (3:ℤ)^m
    exact_mod_cast h
  have hw : W = 3*side m := side_succ m
  have hWp : 0 < W := side_pos _
  have xy₁ : point .top m 0 0 0 = (0,W-1) := by simp [point,frame,W]
  have xy₂ : point .top m k 2 0 = (W-1,W-1) := by
    simp only [point,frame,sub_zero,Prod.mk.injEq]
    change 3*(k:ℤ)+2 = W-1 ∧ W-1 = W-1
    omega
  have capA : cap (n+2) (1,W-1) = 1 := by
    simpa [point,frame,W,m] using middle_cap (e := .top) (i := 0) (n := m) hpow
  have capB : cap (n+2) (W-2,W-1) = 1 := by
    have eq : point .top m k 1 0 = (W-2,W-1) := by
      change (3*(k:ℤ)+1,W-1-0) = (W-2,W-1)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact middle_cap hlast
  have capC : cap (n+2) (0,W-2) = 1 := by
    have eq : point .left m k 1 0 = (0,W-2) := by
      change (0,3*(k:ℤ)+1) = (0,W-2)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact middle_cap hlast
  have capF : cap (n+2) (W-1,W-2) = 1 := by
    have eq : point .right m k 1 0 = (W-1,W-2) := by
      change (W-1-0,3*(k:ℤ)+1) = (W-1,W-2)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact middle_cap hlast
  have found (p : Cell) (hp : p ∈ D) (hy : W-2 ≤ p.2) (hc : cap (n+2) p = 1) :
      ∃ q ∈ cells (n+2), side (n+2)-2 ≤ q.2 ∧ 0 < weight (n+2) D q :=
    ⟨p,hs hp,hy,by simp [weight,hp,hc]⟩
  by_cases h₁ : (0,W-1) ∈ D
  · by_cases h₂ : (W-1,W-1) ∈ D
    · obtain ⟨p,hp,hr,hpos⟩ := both_corners_positive_weight .top m D hs hd
        (xy₁ ▸ h₁) (xy₂ ▸ h₂)
      refine ⟨p,hp,?_,hpos⟩
      simp only [region,unframe] at hr
      change W-2 ≤ p.2
      change ((W-1-p.2 = 0 ∧ _) ∨ (W-1-p.2 = 1 ∧ _)) at hr
      omega
    · have hm : (W-1,W-1) ∈ cells (n+2) :=
        boundary_mem (by omega) (by change W-1 < W; omega) (by omega)
          (by change W-1 < W; omega) (Or.inr (Or.inl rfl))
      obtain ⟨⟨x,y⟩,hq,hnear⟩ := hd _ hm
      have hb := cells_bounds (hs hq)
      change 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < W at hb
      simp only [Prod.mk.injEq,adjacent] at hnear
      have he : ((x,y):Cell) = (W-1,W-1) ∨ ((x,y):Cell) = (W-2,W-1) ∨
          ((x,y):Cell) = (W-1,W-2) := by simp only [Prod.mk.injEq]; omega
      rcases he with h|h|h
      · exact (h₂ (h ▸ hq)).elim
      · exact found _ (h ▸ hq) (by dsimp; omega) capB
      · exact found _ (h ▸ hq) (by rfl) capF
  · have hm : (0,W-1) ∈ cells (n+2) :=
      boundary_mem (by change (0 : ℤ) ≤ 0; rfl) hWp (by omega)
        (by change W-1 < W; omega) (Or.inl rfl)
    obtain ⟨⟨x,y⟩,hq,hnear⟩ := hd _ hm
    have hb := cells_bounds (hs hq)
    change 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < W at hb
    simp only [Prod.mk.injEq,adjacent] at hnear
    have he : ((x,y):Cell) = (0,W-1) ∨ ((x,y):Cell) = (1,W-1) ∨
        ((x,y):Cell) = (0,W-2) := by simp only [Prod.mk.injEq]; omega
    rcases he with h|h|h
    · exact (h₁ (h ▸ hq)).elim
    · exact found _ (h ▸ hq) (by dsimp; omega) capA
    · exact found _ (h ▸ hq) (by rfl) capC

end CarpetLocal

namespace CarpetConclusion
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount CarpetBoundary CarpetLocal

private theorem side_at_least_nine (n : ℕ) : 9 ≤ side (n+2) := by
  rw [side_succ, side_succ]
  have hs := side_pos n
  omega

private theorem all_corners_waste {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D)
    (hall : ∀ x y : ℤ, (x=0 ∨ x=side (n+2)-1) → (y=0 ∨ y=side (n+2)-1) → (x,y) ∈ D) :
    3 ≤ ∑ p ∈ cells (n+2), weight (n+2) D p := by
  have hside (e : Side) : ∃ p ∈ cells (n+2), region e (n+1) p ∧ 0 < weight (n+2) D p := by
    apply both_corners_positive_weight e (n+1) D hs hd
    · rw [first_point]
      cases e <;> simp only [frame, sub_zero] <;> apply hall <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    · rw [last_point]
      cases e <;> simp only [frame, sub_zero] <;> apply hall <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨b,hb,hbr,hwB⟩ := hside .bottom
  obtain ⟨t,ht,htr,hwT⟩ := hside .top
  obtain ⟨l,hl,hlr,hwL⟩ := hside .left
  have hbt : b ≠ t := by
    intro he
    subst t
    exact region_disjoint (by omega) (by decide) hbr htr
  have hbl : b ≠ l := by
    intro he
    subst l
    exact region_disjoint (by omega) (by decide) hbr hlr
  have htl : t ≠ l := by
    intro he
    subst l
    exact region_disjoint (by omega) (by decide) htr hlr
  have hsubset : ({b,t,l} : Finset Cell) ⊆ cells (n+2) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hb
    · exact ht
    · exact hl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := weight (n+2) D)
    (by intros; omega)
  rw [Finset.sum_insert (by simp [hbt,hbl]), Finset.sum_pair htl] at hsum
  omega

private theorem low_and_top_waste {n : ℕ} {D : Finset Cell}
    (hLow : 2 ≤ ∑ p ∈ lowRow (n+2), weight (n+2) D p)
    (hTop : ∃ p ∈ cells (n+2), side (n+2)-2 ≤ p.2 ∧ 0 < weight (n+2) D p) :
    3 ≤ ∑ p ∈ cells (n+2), weight (n+2) D p := by
  obtain ⟨p,hp,hTop,hw⟩ := hTop
  have hn : p ∉ lowRow (n+2) := by
    intro h
    have hy := (Finset.mem_filter.mp h).2
    have hb := side_at_least_nine n
    omega
  have hsubset : insert p (lowRow (n+2)) ⊆ cells (n+2) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (Finset.mem_filter.mp hq).1
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := weight (n+2) D)
    (by intros; omega)
  rw [Finset.sum_insert hn] at hsum
  omega

private theorem count_lower {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (hW : 3 ≤ ∑ p ∈ cells (n+2), weight (n+2) D p) :
    2 * 8^(n+1) + 2 ≤ D.card := by
  have ht := total (n+1) D hs hd
  rw [ports_card (n+1)] at ht
  change (∑ p ∈ cells (n+2), weight (n+2) D p) + 4*8^(n+1) = 2*D.card at ht
  omega

theorem carpet_lower_succ {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) :
    2 * 8^(n+1) + 2 ≤ D.card := by
  by_cases hMiss : ∃ x y : ℤ, (x=0 ∨ x=side (n+2)-1) ∧ (y=0 ∨ y=side (n+2)-1) ∧ (x,y) ∉ D
  · obtain ⟨x,y,hx,hy,hxy⟩ := hMiss
    obtain ⟨E,hE,hEd,hCard,h00,h10⟩ := CarpetSymmetry.normalize_missing_corner hs hd hx hy hxy
    rw [← hCard]
    exact count_lower hE hEd (low_and_top_waste (missing_two hE hEd h00 h10) (top_positive hE hEd))
  · apply count_lower hs hd
    apply all_corners_waste hs hd
    intro x y hx hy
    by_contra hn
    exact hMiss ⟨x,y,hx,hy,hn⟩

private theorem target_eq (n : ℕ) :
    2^(3*(n+2)-2)+2 = 2 * 8^(n+1)+2 := by
  have he : 3*(n+2)-2 = 3*(n+1)+1 := by omega
  have h8 : (8:ℕ)^(n+1) = 2^(3*(n+1)) := by rw [pow_mul]; rfl
  rw [he, pow_succ, ← h8, Nat.mul_comm]

theorem carpet_lower (n : ℕ) (hn : 2 ≤ n) {D : Finset Cell}
    (hs : D ⊆ cells n) (hd : dominates n D) :
    2^(3*n-2)+2 ≤ D.card := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  rw [target_eq]
  exact carpet_lower_succ hs hd

theorem carpet_exact (n : ℕ) (hn : 2 ≤ n) : exactMinimum n (2^(3*n-2)+2) :=
  ⟨fun _ hs hd => carpet_lower n hn hs hd, CarpetUpper.carpet_upper n hn⟩

end CarpetConclusion

theorem OMA.solution : type_of% @OMA.S_oeis_a291775.main := CarpetConclusion.carpet_exact
