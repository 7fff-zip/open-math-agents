import OMAStatements.S_oeis_a137741

/-!
# The fourth tandem-duplication diagonal

Split each reachable word at the least boundary separating its consecutive alphabet intervals.
Projecting a duplication onto an interval either leaves the word unchanged or duplicates the
projected block. This proves that the first piece and the shifted suffix can be counted
independently. An irreducible piece with positive length gain has each of its symbols repeated,
so its width is at most its gain. For total gain four, the kernel checks the resulting finite
table of irreducible pieces. The first-piece recurrence then gives the stated polynomial.

The formula is recorded in OEIS A137741 and in M. F. Hasler's February 2008 SeqFan post.
-/

namespace TandemDuplication

/-- The same move as the registered statement, stated over an arbitrary alphabet. -/
def Step {α : Type*} (before after : List α) : Prop :=
  ∃ left block right : List α,
    block ≠ [] ∧ before = left ++ block ++ right ∧ after = left ++ block ++ block ++ right

abbrev Reach {α : Type*} := Relation.ReflTransGen (@Step α)

theorem sublist_step {α : Type*} {u v : List α} (h : Step u v) : u.Sublist v := by
  obtain ⟨left, block, right, -, rfl, rfl⟩ := h
  simp only [List.append_assoc]
  exact (List.sublist_append_right block _).append_left left

theorem length_increases {α : Type*} {u v : List α} (h : Step u v) : u.length < v.length := by
  obtain ⟨_, block, _, hb, rfl, rfl⟩ := h
  have hpos : 0 < block.length := List.length_pos_iff.mpr hb
  simp only [List.length_append]
  omega

theorem map_step {α β : Type*} (f : α → β) {u v : List α} (h : Step u v) :
    Step (u.map f) (v.map f) := by
  obtain ⟨left, block, right, hb, rfl, rfl⟩ := h
  refine ⟨left.map f, block.map f, right.map f, ?_, ?_, ?_⟩
  · simpa using hb
  · simp only [List.map_append]
  · simp only [List.map_append]

theorem map_reach {α β : Type*} (f : α → β) {u v : List α} (h : Reach u v) :
    Reach (u.map f) (v.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (map_step f hs)

theorem filter_step {α : Type*} (p : α → Bool) {u v : List α} (h : Step u v) :
    Reach (u.filter p) (v.filter p) := by
  obtain ⟨left, block, right, -, rfl, rfl⟩ := h
  by_cases hb : block.filter p = []
  · simp only [List.filter_append, hb, List.append_nil]
    exact .refl
  · simp only [List.filter_append]
    exact .single ⟨left.filter p, block.filter p, right.filter p, hb, rfl, rfl⟩

theorem filter_reach {α : Type*} (p : α → Bool) {u v : List α} (h : Reach u v) :
    Reach (u.filter p) (v.filter p) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (filter_step p hs)

theorem append_right_reach {α : Type*} {u v : List α} (h : Reach u v) (suffix : List α) :
    Reach (u ++ suffix) (v ++ suffix) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨left, block, right, hb, rfl, rfl⟩ := hs
    apply ih.tail
    exact ⟨left, block, right ++ suffix, hb, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem append_left_reach {α : Type*} {u v : List α} (pre : List α) (h : Reach u v) :
    Reach (pre ++ u) (pre ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨left, block, right, hb, rfl, rfl⟩ := hs
    apply ih.tail
    exact ⟨pre ++ left, block, right, hb, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- If both words split at a cut, reachability is exactly independent reachability on its sides. -/
theorem cut_iff {α : Type*} (p : α → Bool) {u v : List α}
    (hu : u.filter p ++ u.filter (fun a => !p a) = u)
    (hv : v.filter p ++ v.filter (fun a => !p a) = v) :
    Reach u v ↔ Reach (u.filter p) (v.filter p) ∧
      Reach (u.filter (fun a => !p a)) (v.filter (fun a => !p a)) := by
  constructor
  · intro h
    exact ⟨filter_reach p h, filter_reach _ h⟩
  · rintro ⟨h₁,h₂⟩
    have h := (append_right_reach h₁ (u.filter (fun a => !p a))).trans
      (append_left_reach (v.filter p) h₂)
    rwa [hu, hv] at h

end TandemDuplication

namespace TandemDuplication

theorem reach_length_le {α : Type*} {u v : List α} (h : Reach u v) : u.length ≤ v.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (length_increases hs).le

def duplicateAt {α : Type*} (w : List α) (i j : ℕ) : List α :=
  let mid := (w.drop i).take j
  w.take i ++ mid ++ mid ++ (w.drop i).drop j

def next {α : Type*} [DecidableEq α] (limit : ℕ) (w : List α) : Finset (List α) :=
  (((Finset.range w.length).biUnion fun i => (Finset.Icc 1 (w.length - i)).image
    (duplicateAt w i)).filter fun v => v.length ≤ limit)

theorem mem_next {α : Type*} [DecidableEq α] {limit : ℕ} {u v : List α} :
    v ∈ next limit u ↔ Step u v ∧ v.length ≤ limit := by
  classical
  constructor
  · intro hv
    obtain ⟨hv, hlimit⟩ := Finset.mem_filter.mp hv
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hj0, hjup⟩ := Finset.mem_Icc.mp hj
    refine ⟨⟨u.take i, (u.drop i).take j, (u.drop i).drop j, ?_, ?_, rfl⟩, hlimit⟩
    · intro hz
      have hh : ((u.drop i).take j).length = j := by
        simp [List.length_take, List.length_drop, Nat.min_eq_left hjup]
      rw [hz] at hh
      simp at hh
      omega
    · simp [List.append_assoc]
  · rintro ⟨⟨left, block, right, hb, rfl, rfl⟩, hbound⟩
    have hbl : 0 < block.length := List.length_pos_iff.mpr hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨left.length, ?_, Finset.mem_image.mpr ⟨block.length, ?_, ?_⟩⟩, hbound⟩
    · simp only [Finset.mem_range, List.length_append]
      omega
    · simp only [Finset.mem_Icc, List.length_append]
      omega
    · simp [duplicateAt, List.append_assoc]

def ball {α : Type*} [DecidableEq α] (limit : ℕ) (u : List α) : ℕ → Finset (List α)
  | 0 => {u}
  | steps + 1 => ball limit u steps ∪ (ball limit u steps).biUnion (next limit)

theorem ball_monotone {α : Type*} [DecidableEq α] (limit : ℕ) (u : List α) :
    Monotone (ball limit u) := monotone_nat_of_le_succ fun _ => Finset.subset_union_left

theorem ball_sound {α : Type*} [DecidableEq α] {limit k : ℕ} {u v : List α}
    (hv : v ∈ ball limit u k) : Reach u v := by
  induction k generalizing v with
  | zero =>
    have h : v = u := by simpa [ball] using hv
    subst v
    exact .refl
  | succ k ih =>
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ih hv
    · obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
      exact (ih hw).tail (mem_next.mp hv).1

theorem ball_complete {α : Type*} [DecidableEq α] {limit : ℕ} {u v : List α}
    (h : Reach u v) (hv : v.length ≤ limit) : v ∈ ball limit u (v.length - u.length) := by
  induction h with
  | refl => simp [ball]
  | @tail w v hprev hs ih =>
    have hw := length_increases hs
    have hw' := reach_length_le hprev
    have hprev_mem := ih (hw.le.trans hv)
    have hnext := mem_next.mpr ⟨hs,hv⟩
    apply ball_monotone limit u (show w.length-u.length+1 ≤ v.length-u.length by omega)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,hprev_mem,hnext⟩)

def orderedCut (d : ℕ) (w : List ℕ) : Bool :=
  (w.filter (fun a => decide (a < d)) ++ w.filter (fun a => decide (d ≤ a))) == w

def isTile (width : ℕ) (w : List ℕ) : Bool :=
  (List.range (width-1)).all (fun i => !orderedCut (i+1) w)

def tiles (width extra : ℕ) : Finset (List ℕ) :=
  (ball (width+extra) (List.range width) extra).filter
    (fun w => w.length = width+extra ∧ isTile width w)

theorem mem_tiles {width extra : ℕ} {w : List ℕ} :
    w ∈ tiles width extra ↔ Reach (List.range width) w ∧ w.length = width+extra ∧ isTile width w := by
  constructor
  · intro h
    obtain ⟨hm, hl, ht⟩ := Finset.mem_filter.mp h
    exact ⟨ball_sound hm, hl, ht⟩
  · rintro ⟨hr, hl, ht⟩
    refine Finset.mem_filter.mpr ⟨?_, hl, ht⟩
    have hm := ball_complete hr hl.le
    simpa [hl] using hm

end TandemDuplication

namespace TandemDuplication

theorem reach_sublist {α : Type*} {u v : List α} (h : Reach u v) : u.Sublist v := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ hstep ih => exact ih.trans (sublist_step hstep)

private def color (s x : ℕ) : ℕ := if x < s then 0 else if x = s then 1 else 2

private theorem color_monotone (s : ℕ) : Monotone (color s) := by
  intro a b hab
  unfold color
  split_ifs <;> omega

private theorem ordered_around_singleton_step {s : ℕ} {u v : List ℕ} (h : Step u v)
    (hs : s ∈ u) (hc : v.count s = 1)
    (hu : u.Pairwise (fun a b => color s a ≤ color s b)) :
    v.Pairwise (fun a b => color s a ≤ color s b) := by
  obtain ⟨l,b,r,-,rfl,rfl⟩ := h
  have hb : s ∉ b := by
    intro hh
    have hpos := List.count_pos_iff.mpr hh
    simp only [List.count_append] at hc
    omega
  have hside : s ∈ l ∨ s ∈ r := by
    simp only [List.mem_append, hb, or_false] at hs
    simpa only [false_or, or_false] using hs
  simp only [List.append_assoc] at hu ⊢
  obtain ⟨hl,hbr,hlab⟩ := List.pairwise_append.mp hu
  obtain ⟨hsb,hr,hbar⟩ := List.pairwise_append.mp hbr
  have hcolor_s : color s s = 1 := by simp [color]
  have hconst (a : ℕ) (ha : a ∈ b) : color s a = if s ∈ l then 2 else 0 := by
    by_cases hs : s ∈ l
    · have hsa := hlab s hs a (List.mem_append_left _ ha)
      rw [hcolor_s] at hsa
      have hne : a ≠ s := fun he => hb (he ▸ ha)
      have hg : ¬ a < s := by
        intro hsmall
        simp [color, hsmall] at hsa
      simp [hs, color, hg, hne]
    · have hsa := hbar a ha s (hside.resolve_left hs)
      rw [hcolor_s] at hsa
      have hne : a ≠ s := fun he => hb (he ▸ ha)
      have hg : a < s := by
        by_contra hlarge
        simp [color, hlarge, hne] at hsa
      simp [hs, color, hg]
  apply List.pairwise_append.mpr
  refine ⟨hl, List.pairwise_append.mpr ⟨hsb,hbr,?_⟩, ?_⟩
  · intro a ha d hd
    rcases List.mem_append.mp hd with hd | hd
    · rw [hconst a ha, hconst d hd]
    · exact hbar a ha d hd
  · intro a ha d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hlab a ha d (List.mem_append_left _ hd)
    · exact hlab a ha d hd

private theorem ordered_around_singleton {n s : ℕ} {w : List ℕ}
    (h : Reach (List.range n) w) (hs : s < n) (hc : w.count s = 1) :
    w.Pairwise (fun a b => color s a ≤ color s b) := by
  induction h with
  | refl =>
    exact List.pairwise_le_range.imp fun hab => color_monotone s hab
  | @tail pre post hprev hstep ih =>
    have hm := (reach_sublist hprev).mem (List.mem_range.mpr hs)
    have hpos := List.count_pos_iff.mpr hm
    have hp := (sublist_step hstep).count_le s
    exact ordered_around_singleton_step hstep hm hc (ih (by omega))

private theorem split_of_pairwise {α : Type*} (p : α → Bool) {w : List α}
    (h : w.Pairwise (fun a b => p b = true → p a = true)) :
    w.filter p ++ w.filter (fun a => !p a) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨hl,hw⟩ := List.pairwise_cons.mp h
    specialize ih hw
    cases hpa : p a with
    | true => simp [hpa, ih]
    | false =>
      have he : w.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx hx' => by
        have hbad := hl x hx hx'
        rw [hpa] at hbad
        contradiction
      have hr : w.filter (fun x => !p x) = w := by
        simpa only [he, List.nil_append] using ih
      simp only [List.filter_cons, hpa, Bool.false_eq_true, if_false, Bool.not_false,
        if_true, he, List.nil_append, hr]

private theorem orderedCut_of_color_lt {w : List ℕ} {s : ℕ}
    (h : w.Pairwise (fun a b => color s a ≤ color s b)) : orderedCut s w = true := by
  unfold orderedCut
  apply beq_iff_eq.mpr
  have hp : (fun a : ℕ => decide (s ≤ a)) = (fun a : ℕ => !decide (a < s)) := by
    funext a
    by_cases ha : a < s
    · simp [ha, Nat.not_le.mpr ha]
    · simp [ha, Nat.le_of_not_gt ha]
  rw [hp]
  apply split_of_pairwise
  apply h.imp
  intro a b hab hb
  have hbl : b < s := of_decide_eq_true hb
  by_cases hal : a < s
  · simp [hal]
  · by_cases he : a = s <;> simp [color, hbl, hal, he] at hab

private theorem orderedCut_of_color_le {w : List ℕ} {s : ℕ}
    (h : w.Pairwise (fun a b => color s a ≤ color s b)) : orderedCut (s+1) w = true := by
  unfold orderedCut
  apply beq_iff_eq.mpr
  have hp : (fun a : ℕ => decide (s+1 ≤ a)) = (fun a : ℕ => !decide (a < s+1)) := by
    funext a
    by_cases ha : a < s+1
    · simp [ha, Nat.not_le.mpr ha]
    · have hge : s+1 ≤ a := by omega
      simp [ha,hge]
  rw [hp]
  apply split_of_pairwise
  apply h.imp
  intro a b hab hb
  have hbl : b < s+1 := of_decide_eq_true hb
  by_cases hal : a < s+1
  · simp [hal]
  · have hsa : s < a := by omega
    have he : a ≠ s := by omega
    by_cases hbs : b < s
    · simp [color, hbs, not_lt_of_ge hsa.le, he] at hab
    · have hbEq : b = s := by omega
      simp [color, hbEq, not_lt_of_ge hsa.le, he] at hab

theorem singleton_has_cut {n s : ℕ} {w : List ℕ} (hn : 2 ≤ n) (hs : s < n)
    (h : Reach (List.range n) w) (hc : w.count s = 1) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ orderedCut d w = true := by
  have ho := ordered_around_singleton h hs hc
  by_cases hs0 : s = 0
  · exact ⟨s+1, by omega, by omega, orderedCut_of_color_le ho⟩
  · exact ⟨s, by omega, hs, orderedCut_of_color_lt ho⟩

theorem tile_width_le_extra {width extra : ℕ} {w : List ℕ} (he : 0 < extra)
    (ht : w ∈ tiles width extra) : width ≤ extra := by
  obtain ⟨hr, hl, hi⟩ := mem_tiles.mp ht
  by_cases hw : 2 ≤ width
  · have hcount (a : ℕ) (ha : a < width) : 2 ≤ w.count a := by
      have hm := (reach_sublist hr).mem (List.mem_range.mpr ha)
      have hpos := List.count_pos_iff.mpr hm
      by_contra! hsmall
      have h1 : w.count a = 1 := by omega
      obtain ⟨d, hd0, hdn, hd⟩ := singleton_has_cut hw ha hr h1
      have hb := List.all_eq_true.mp hi (d-1) (List.mem_range.mpr (by omega))
      rw [show d-1+1 = d by omega, hd] at hb
      contradiction
    have hmem : Finset.range width ⊆ w.toFinset := by
      intro a ha
      exact List.mem_toFinset.mpr ((reach_sublist hr).mem (List.mem_range.mpr (Finset.mem_range.mp ha)))
    have hc : 2*width ≤ w.length := calc
      _ = ∑ _ ∈ Finset.range width, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Finset.range width, w.count a :=
        Finset.sum_le_sum fun a ha => hcount a (Finset.mem_range.mp ha)
      _ ≤ ∑ a ∈ w.toFinset, w.count a := Finset.sum_le_sum_of_subset hmem
      _ = _ := List.sum_toFinset_count_eq_length w
    omega
  · omega

end TandemDuplication

namespace TandemDuplication

private def low (d : ℕ) (w : List ℕ) := w.filter fun x => decide (x < d)
private def high (d : ℕ) (w : List ℕ) := w.filter fun x => decide (d ≤ x)

private theorem low_range {n d : ℕ} (hd : d ≤ n) : low d (List.range n) = List.range d := by
  have he : List.range n = List.range d ++ (List.range (n-d)).map (d+·) := by
    rw [← Nat.add_sub_of_le hd, List.range_add, Nat.add_sub_cancel_left]
  unfold low
  rw [he, List.filter_append]
  have hl : (List.range d).filter (fun x => decide (x < d)) = List.range d :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (List.mem_range.mp hx)
  have hr : ((List.range (n-d)).map (d+·)).filter (fun x => decide (x < d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx hs
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    have h := of_decide_eq_true hs
    omega
  rw [hl,hr,List.append_nil]

private theorem high_range {n d : ℕ} (hd : d ≤ n) : high d (List.range n) =
    (List.range (n-d)).map (d+·) := by
  have he : List.range n = List.range d ++ (List.range (n-d)).map (d+·) := by
    rw [← Nat.add_sub_of_le hd, List.range_add, Nat.add_sub_cancel_left]
  unfold high
  nth_rw 1 [he]
  rw [List.filter_append]
  have hl : (List.range d).filter (fun x => decide (d ≤ x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx hs
    exact (Nat.not_le_of_lt (List.mem_range.mp hx)) (of_decide_eq_true hs)
  have hr : ((List.range (n-d)).map (d+·)).filter (fun x => decide (d ≤ x)) =
      (List.range (n-d)).map (d+·) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (by omega)
  rw [hl,hr,List.nil_append]

/-- The suffix uses its own interval of labels, translated to start from zero. -/
theorem interval_cut_iff {n d : ℕ} {w : List ℕ} (hd : d ≤ n) (h : orderedCut d w = true) :
    Reach (List.range n) w ↔
      Reach (List.range d) (low d w) ∧ Reach (List.range (n-d)) ((high d w).map (·-d)) := by
  have hf : (fun x : ℕ => !decide (x < d)) = (fun x : ℕ => decide (d ≤ x)) := by
    funext x
    by_cases hlt : x < d
    · simp [hlt, Nat.not_le.mpr hlt]
    · simp [hlt, Nat.le_of_not_gt hlt]
  have hz : low d (List.range n) ++ high d (List.range n) = List.range n := by
    rw [low_range hd, high_range hd, ← List.range_add, Nat.add_sub_of_le hd]
  have hs : low d w ++ high d w = w := beq_iff_eq.mp h
  have hcut := cut_iff (fun x : ℕ => decide (x < d)) (by simpa only [low,high,hf] using hz)
    (by simpa only [low,high,hf] using hs)
  rw [show (List.filter (fun x : ℕ => decide (x < d)) (List.range n)) = List.range d from low_range hd,
      hf, show List.filter (fun x : ℕ => decide (d ≤ x)) (List.range n) = _ from high_range hd] at hcut
  rw [hcut]
  apply and_congr_right
  intro _
  constructor
  · intro hr
    have ht := map_reach (·-d) hr
    simpa [List.map_map, Function.comp_def, Nat.add_sub_cancel_left, high] using ht
  · intro hr
    have ht := map_reach (d+·) hr
    have he : ((high d w).map (·-d)).map (d+·) = high d w := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (high d w)]
      apply List.map_congr_left
      intro x hx
      have hx' : d ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
      exact Nat.add_sub_of_le hx'
    change Reach ((List.range (n-d)).map (d+·)) (((high d w).map (·-d)).map (d+·)) at ht
    rw [he] at ht
    exact ht

end TandemDuplication

namespace TandemDuplication

open OMA.S_oeis_a137741 (a initialWord Duplicates)

private theorem support_step {α : Type*} {u v : List α} {x : α} (h : Step u v) :
    x ∈ v ↔ x ∈ u := by
  obtain ⟨_,_,_,-,rfl,rfl⟩ := h
  simp only [List.mem_append]
  tauto

private theorem support_reach {α : Type*} {u v : List α} {x : α} (h : Reach u v) :
    x ∈ v ↔ x ∈ u := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact (support_step hstep).trans ih

theorem registered_count_eq_raw (n : ℕ) (hn : 0 < n) :
    a n = ((ball (n+4) (List.range n) 4).filter fun w => w.length = n+4).card := by
  classical
  let f : (Fin (n+4) → Fin n) → List ℕ := fun z => (List.ofFn z).map Fin.val
  let g : ℕ → Fin n := fun j => ⟨j % n, Nat.mod_lt _ hn⟩
  have hg (i : Fin n) : g i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hinitial : (initialWord n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp [initialWord]
    · intro i _ _
      simp [initialWord]
  have hgstart : (List.range n).map g = initialWord n := by
    rw [← hinitial, List.map_map, show g ∘ Fin.val = id from funext hg, List.map_id]
  unfold a
  apply Finset.card_nbij f
  · intro z hz
    have hz' : Reach (initialWord n) (List.ofFn z) := (Finset.mem_filter.mp hz).2
    have hworker : Reach (List.range n) (f z) := hinitial ▸ map_reach Fin.val hz'
    have hlen : (f z).length = n+4 := by simp [f]
    have hball := ball_complete hworker hlen.le
    exact Finset.mem_filter.mpr ⟨by simpa [hlen] using hball, hlen⟩
  · intro z _ t _ h
    have he : List.ofFn (Fin.val ∘ z) = List.ofFn (Fin.val ∘ t) := by
      simpa only [f,List.map_ofFn] using h
    have hf := List.ofFn_injective he
    funext i
    exact Fin.ext (congrFun hf i)
  · intro w hw
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hw
    have hr : Reach (List.range n) w := ball_sound hm
    let z : Fin (n+4) → Fin n := fun i => g (w[i.val]'(by rw [hl]; exact i.isLt))
    have hword : List.ofFn z = w.map g := by
      apply List.ext_getElem
      · simp [hl]
      · intro i _ _
        simp only [List.getElem_ofFn, List.getElem_map, z]
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change Reach (initialWord n) (List.ofFn z)
      simpa only [hgstart, hword] using map_reach g hr
    · change f z = w
      dsimp only [f]
      rw [hword, List.map_map]
      conv_rhs => rw [← List.map_id w]
      apply List.map_congr_left
      intro j hj
      have hlt : j < n := List.mem_range.mp (support_reach hr |>.mp hj)
      exact Nat.mod_eq_of_lt hlt

end TandemDuplication

namespace TandemDuplication

/-- Counts for added length at most four, including the empty alphabet. -/
def countFormula (n extra : ℕ) : ℚ :=
  match extra with
  | 0 => 1
  | 1 => n
  | 2 => if n = 0 then 0 else ((n : ℚ)+1)*((n : ℚ)+2)/2-2
  | 3 => if n ≤ 1 then n else ((n : ℚ)-1)*((n : ℚ)+4)*((n : ℚ)+6)/6
  | 4 => if n ≤ 2 then (n : ℚ)^4
      else ((n : ℚ)+3)*((n : ℚ)^3+15*(n : ℚ)^2+50*(n : ℚ)-96)/24
  | _ => 0

/-- Positive-length-gain tiles, grouped by alphabet width, gain and multiplicity. -/
def tileTypes : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),(1,2,1),(1,3,1),(1,4,1),
   (2,2,1),(2,3,4),(2,4,11),(3,3,1),(3,4,7),(4,4,1)]

def firstTileSum (f : ℕ → ℕ → ℚ) (n extra : ℕ) : ℚ :=
  f (n-1) extra +
    (tileTypes.map fun (width,gain,multiplicity) =>
      if width ≤ n ∧ gain ≤ extra then multiplicity * f (n-width) (extra-gain) else 0).sum

theorem countFormula_satisfies_recurrence (n extra : ℕ) (hn : 0 < n) (he : extra ≤ 4) :
    countFormula n extra = firstTileSum countFormula n extra := by
  by_cases hsmall : n < 7
  · interval_cases n <;> interval_cases extra <;> decide +kernel
  · have h₁ : 1 ≤ n := by omega
    have h₂ : 2 ≤ n := by omega
    have h₃ : 3 ≤ n := by omega
    have h₄ : 4 ≤ n := by omega
    interval_cases extra <;>
      norm_num [firstTileSum, tileTypes, countFormula,
        h₁, h₂, h₃, h₄,
        show ¬n=0 by omega, show ¬n≤1 by omega, show ¬n≤2 by omega,
        show ¬n-1=0 by omega, show ¬n-1≤1 by omega, show ¬n-1≤2 by omega,
        show ¬n-2=0 by omega, show ¬n-2≤1 by omega, show ¬n-2≤2 by omega,
        Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃, Nat.cast_sub h₄] <;> ring

end TandemDuplication

namespace TandemDuplication

private theorem cut_append_high_iff {l r : List ℕ} {d : ℕ} (hr : ∀ x ∈ r, d ≤ x) :
    orderedCut d (l ++ r) = true ↔ orderedCut d l = true := by
  have hlow : r.filter (fun x => decide (x < d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx hp
    exact (Nat.not_lt_of_ge (hr x hx)) (of_decide_eq_true hp)
  have hhigh : r.filter (fun x => decide (d ≤ x)) = r :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hr x hx)
  simp only [orderedCut, beq_iff_eq, List.filter_append, hlow, hhigh, List.append_nil,
    ← List.append_assoc, List.append_left_inj]

/-- The first piece is cut at the least possible positive alphabet boundary. -/
theorem first_tile_exists {n e : ℕ} {w : List ℕ} (hn : 0 < n)
    (h : Reach (List.range n) w) (hw : w.length = n+e) :
    ∃ (d j : ℕ) (left right : List ℕ), 0 < d ∧ d ≤ n ∧ j ≤ e ∧
      left ∈ tiles d j ∧ Reach (List.range (n-d)) right ∧ right.length = n-d+(e-j) ∧
      w = left ++ right.map (d+·) := by
  classical
  have hs (x : ℕ) (hx : x ∈ w) : x < n :=
    List.mem_range.mp ((support_reach h).mp hx)
  have hlow : low n w = w :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hs x hx)
  have hhigh : high n w = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx hp
    exact (Nat.not_le_of_lt (hs x hx)) (of_decide_eq_true hp)
  have hfull : orderedCut n w = true := by
    apply beq_iff_eq.mpr
    change low n w ++ high n w = w
    simp [hlow, hhigh]
  let P := fun d => 0 < d ∧ d ≤ n ∧ orderedCut d w = true
  have hex : ∃ d, P d := ⟨n, hn, le_rfl, hfull⟩
  let d := Nat.find hex
  obtain ⟨hd, hdn, hcut⟩ := Nat.find_spec hex
  let l := low d w
  let r := high d w
  have hsplit : l ++ r = w := beq_iff_eq.mp hcut
  have hreaches := (interval_cut_iff hdn hcut).1 h
  have hllen : d ≤ l.length := by simpa only [List.length_range] using reach_length_le hreaches.1
  have hrlen : n-d ≤ r.length := by simpa using reach_length_le hreaches.2
  have htotal : l.length + r.length = n+e := by
    simpa only [List.length_append,hw] using congrArg List.length hsplit
  let j := l.length-d
  have hj : j ≤ e := by dsimp [j]; omega
  have hleftLen : l.length = d+j := by dsimp [j]; omega
  have hrightLen : (r.map (·-d)).length = n-d+(e-j) := by
    rw [List.length_map]
    omega
  have hrAway (x : ℕ) (hx : x ∈ r) : d ≤ x :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hi : isTile d l := by
    apply List.all_eq_true.mpr
    intro i hi
    have hil : i+1 < d := by
      have hbound := List.mem_range.mp hi
      omega
    by_cases hlocal : orderedCut (i+1) l = true
    · have habs : P (i+1) := by
        refine ⟨by omega, by omega, ?_⟩
        calc
          orderedCut (i+1) w = orderedCut (i+1) (l ++ r) := congrArg _ hsplit.symm
          _ = true := (cut_append_high_iff (fun x hx => (show i+1 ≤ d by omega).trans (hrAway x hx))).2 hlocal
      exact (Nat.find_min hex (show i+1 < Nat.find hex from hil) habs).elim
    · cases ht : orderedCut (i+1) l <;> simp [ht] at *
  refine ⟨d,j,l,r.map (·-d),hd,hdn,hj,mem_tiles.mpr ⟨hreaches.1,hleftLen,hi⟩,
    hreaches.2,hrightLen,?_⟩
  have hh : (r.map (·-d)).map (d+·) = r := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left fun x hx => Nat.add_sub_of_le (hrAway x hx)
  rw [hh]
  exact hsplit.symm

end TandemDuplication

namespace TandemDuplication

def rawWords (width extra : ℕ) : Finset (List ℕ) :=
  (ball (width+extra) (List.range width) extra).filter (fun w => w.length = width+extra)

theorem mem_rawWords {n e : ℕ} {w : List ℕ} :
    w ∈ rawWords n e ↔ Reach (List.range n) w ∧ w.length = n+e := by
  constructor
  · intro hw
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hw
    exact ⟨ball_sound hb,hc⟩
  · rintro ⟨hr,hl⟩
    refine Finset.mem_filter.mpr ⟨?_,hl⟩
    simpa [hl] using ball_complete hr hl.le

private theorem no_inner_cut {d j i : ℕ} {l : List ℕ} (h : l ∈ tiles d j)
    (hi : 0 < i) (hid : i < d) : orderedCut i l ≠ true := by
  intro hc
  have ht := List.all_eq_true.mp (mem_tiles.mp h).2.2 (i-1) (List.mem_range.mpr (by omega))
  rw [show i-1+1=i by omega,hc] at ht
  contradiction

private theorem length_preserving_reach {α : Type*} {u w : List α} (h : Reach u w)
    (hl : u.length = w.length) : w = u := by
  cases h with
  | refl => rfl
  | tail hr hs =>
    exact (((reach_length_le hr).trans_lt (length_increases hs)).ne hl).elim

private theorem zero_gain_width {d : ℕ} {l : List ℕ} (hd : 0 < d) (h : l ∈ tiles d 0) : d = 1 := by
  obtain ⟨hr,hl,-⟩ := mem_tiles.mp h
  have hw := length_preserving_reach hr (by simpa using hl.symm)
  have hc : orderedCut 1 l = true := by
    rw [hw]
    exact orderedCut_of_color_lt (List.pairwise_le_range.imp fun hle => color_monotone 1 hle)
  by_contra! hne
  exact no_inner_cut h (by decide) (by omega) hc

private theorem stitch_cut {d j : ℕ} {l r : List ℕ} (h : l ∈ tiles d j) :
    low d (l ++ r.map (d+·)) = l ∧ orderedCut d (l ++ r.map (d+·)) = true := by
  have hreach := (mem_tiles.mp h).1
  have hleft (x : ℕ) (hx : x ∈ l) : x < d :=
    List.mem_range.mp ((support_reach hreach).mp hx)
  have hright (x : ℕ) (hx : x ∈ r.map (d+·)) : d ≤ x := by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    omega
  have hl : low d (l ++ r.map (d+·)) = l := by
    unfold low
    rw [List.filter_append,
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hleft x hx)),
      List.filter_eq_nil_iff.mpr (fun x hx hbad => (Nat.not_lt_of_ge (hright x hx)) (of_decide_eq_true hbad)),
      List.append_nil]
  have hh : high d (l ++ r.map (d+·)) = r.map (d+·) := by
    unfold high
    rw [List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx hbad => (Nat.not_le_of_lt (hleft x hx)) (of_decide_eq_true hbad)),
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hright x hx)),
      List.nil_append]
  refine ⟨hl,beq_iff_eq.mpr ?_⟩
  change low d (l ++ r.map (d+·)) ++ high d (l ++ r.map (d+·)) = l ++ r.map (d+·)
  rw [hl,hh]

private theorem stitch_unique {d j d' j' : ℕ} {l r l' r' : List ℕ}
    (hd : 0 < d) (hd' : 0 < d') (h : l ∈ tiles d j) (h' : l' ∈ tiles d' j')
    (he : l ++ r.map (d+·) = l' ++ r'.map (d'+·)) :
    d = d' ∧ j = j' ∧ l = l' ∧ r = r' := by
  have least (d j q : ℕ) (l r : List ℕ) (hd : 0 < q) (hl : l ∈ tiles d j)
      (hcut : orderedCut q (l ++ r.map (d+·)) = true) : d ≤ q := by
    by_contra! hbd
    apply no_inner_cut hl hd hbd
    apply (cut_append_high_iff ?_).mp hcut
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    omega
  have hdEq : d=d' := le_antisymm
    (least d j d' l r hd' h (he.symm ▸ (stitch_cut (r := r') h').2))
    (least d' j' d l' r' hd h' (he ▸ (stitch_cut (r := r) h).2))
  subst d'
  have hlEq : l=l' := (stitch_cut (r := r) h).1.symm.trans
    ((congrArg (low d) he).trans (stitch_cut (r := r') h').1)
  subst l'
  have hjEq : j=j' := by
    have hlen := (mem_tiles.mp h).2.1
    have hlen' := (mem_tiles.mp h').2.1
    omega
  refine ⟨rfl,hjEq,rfl,?_⟩
  apply (show Function.Injective (fun x : ℕ => d+x) from fun a b heq => Nat.add_left_cancel heq).list_map
  exact List.append_cancel_left he

def firstPieces (n e : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, List ℕ × List ℕ) :=
  ((Finset.Icc 1 4).filter (· ≤ n)).sigma fun d =>
    (Finset.range (e+1)).sigma fun j => tiles d j ×ˢ rawWords (n-d) (e-j)

private theorem mem_firstPieces {n e d j : ℕ} {l r : List ℕ} :
    (⟨d,j,l,r⟩ : Σ _ : ℕ, Σ _ : ℕ, List ℕ × List ℕ) ∈ firstPieces n e ↔
      d ∈ ((Finset.Icc 1 4).filter (· ≤ n)) ∧ j ∈ Finset.range (e+1) ∧
      l ∈ tiles d j ∧ r ∈ rawWords (n-d) (e-j) := by
  simp only [firstPieces, Finset.mem_sigma, Finset.mem_product]

theorem first_piece_count (n e : ℕ) (hn : 0 < n) (he : e ≤ 4) :
    (rawWords n e).card = (firstPieces n e).card := by
  classical
  symm
  let glue : (Σ _ : ℕ, Σ _ : ℕ, List ℕ × List ℕ) → List ℕ :=
    fun x => x.2.2.1 ++ x.2.2.2.map (x.1+·)
  apply Finset.card_nbij glue
  · rintro ⟨d,j,l,r⟩ h
    obtain ⟨hd,hj,hl,hr⟩ := mem_firstPieces.mp h
    have hdn := (Finset.mem_filter.mp hd).2
    have hj' : j ≤ e := by have := Finset.mem_range.mp hj; omega
    obtain ⟨hleft,hll,-⟩ := mem_tiles.mp hl
    obtain ⟨hright,hrl⟩ := mem_rawWords.mp hr
    apply mem_rawWords.mpr
    refine ⟨?_,?_⟩
    · have hstart : List.range n = List.range d ++ (List.range (n-d)).map (d+·) :=
        (congrArg List.range (Nat.add_sub_of_le hdn).symm).trans List.range_add
      rw [hstart]
      exact (append_right_reach hleft ((List.range (n-d)).map (d+·))).trans
        (append_left_reach l (map_reach (d+·) hright))
    · change (l ++ r.map (d+·)).length = n+e
      rw [List.length_append,List.length_map,hll,hrl]
      omega
  · rintro ⟨d,j,l,r⟩ h ⟨d',j',l',r'⟩ h' heq
    obtain ⟨hd,_,hl,_⟩ := mem_firstPieces.mp h
    obtain ⟨hd',_,hl',_⟩ := mem_firstPieces.mp h'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := stitch_unique
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1)
      hl hl' heq
    rfl
  · intro w hw
    obtain ⟨hr,hl⟩ := mem_rawWords.mp hw
    obtain ⟨d,j,l,r,hd,hdn,hj,ht,hrr,hrl,hst⟩ := first_tile_exists hn hr hl
    have hd4 : d ≤ 4 := by
      by_cases hj0 : j = 0
      · subst j
        rw [zero_gain_width hd ht]
        decide
      · exact (tile_width_le_extra (by omega) ht).trans (hj.trans he)
    refine ⟨⟨d,j,l,r⟩, ?_, hst.symm⟩
    exact mem_firstPieces.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hd4⟩,hdn⟩,
      Finset.mem_range.mpr (by omega), ht, mem_rawWords.mpr ⟨hrr,hrl⟩⟩

end TandemDuplication

namespace TandemDuplication

def nextList (limit : ℕ) (w : List ℕ) : List (List ℕ) :=
  (((List.range w.length).flatMap fun i => (List.range (w.length-i)).map
    (fun j => duplicateAt w i (j+1))).filter fun v => decide (v.length ≤ limit))

theorem mem_nextList {limit : ℕ} {u v : List ℕ} :
    v ∈ nextList limit u ↔ v ∈ next limit u := by
  simp only [nextList, next, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨i,hi,j,hj,hv⟩,hh⟩
    exact ⟨⟨i,hi,j+1,⟨by omega,by omega⟩,hv⟩,hh⟩
  · rintro ⟨⟨i,hi,j,⟨hj0,hj1⟩,hv⟩,hh⟩
    exact ⟨⟨i,hi,j-1,by omega,by simpa only [show j-1+1=j by omega] using hv⟩,hh⟩

def ballList (limit : ℕ) (u : List ℕ) : ℕ → List (List ℕ)
  | 0 => [u]
  | steps + 1 =>
    let prev := ballList limit u steps
    (prev ++ prev.flatMap (nextList limit)).eraseDups

theorem mem_ballList {limit k : ℕ} {u v : List ℕ} :
    v ∈ ballList limit u k ↔ v ∈ ball limit u k := by
  induction k generalizing v with
  | zero => simp [ballList, ball]
  | succ k ih =>
    simp only [ballList, ball, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      Finset.mem_union, Finset.mem_biUnion, mem_nextList, ih]

def tilesList (width extra : ℕ) : List (List ℕ) :=
  ((ballList (width+extra) (List.range width) extra).filter fun w =>
    decide (w.length = width+extra) && isTile width w).dedup

theorem tiles_card_eq_list_length (width extra : ℕ) :
    (tiles width extra).card = (tilesList width extra).length := by
  have he : tiles width extra = (tilesList width extra).toFinset := by
    ext w
    simp [tiles, tilesList, mem_ballList]
  rw [he, List.card_toFinset]
  simp [tilesList]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem fast_tile_census :
    ((List.range 4).map fun i => (List.range 4).map fun j =>
      (tilesList (i+1) (j+1)).length) = [[1,1,1,1],[0,1,4,11],[0,0,1,7],[0,0,0,1]] := by
  decide +kernel

end TandemDuplication

namespace TandemDuplication

private def tileWeight : ℕ → ℕ → ℕ
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 2 | 3, 3 | 4, 4 => 1
  | 2, 3 => 4
  | 2, 4 => 11
  | 3, 4 => 7
  | _, _ => 0

theorem card_tiles_small {d j : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4) (hj : j ≤ 4) :
    (tiles d j).card = tileWeight d j := by
  by_cases hzero : j = 0
  · subst j
    by_cases h1 : d = 1
    · subst d
      decide +kernel
    · have hz : tiles d 0 = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        exact fun hw => h1 (zero_gain_width hd hw)
      rw [hz,Finset.card_empty]
      have hd2 : 2 ≤ d := by omega
      interval_cases d <;> decide
  · have hj1 : 1 ≤ j := by omega
    have hc := congrArg (fun l : List (List ℕ) => ((l[d-1]?).getD [])[j-1]?.getD 0)
      fast_tile_census
    rw [tiles_card_eq_list_length]
    interval_cases d <;> interval_cases j <;>
      simpa [show List.range 4 = [0,1,2,3] by decide, tileWeight] using hc

set_option maxHeartbeats 3000000 in
private theorem weighted_sum (f : ℕ → ℕ → ℚ) (n e : ℕ) (hn : 0 < n) (he : e ≤ 4) :
    (∑ d ∈ (Finset.Icc 1 4).filter (· ≤ n), ∑ j ∈ Finset.range (e+1),
      (tileWeight d j : ℚ) * f (n-d) (e-j)) = firstTileSum f n e := by
  have hset : Finset.Icc (1:ℕ) 4 = {1,2,3,4} := by decide
  rw [hset]
  by_cases h : n < 4
  · interval_cases n <;> interval_cases e <;>
      norm_num [Finset.sum_range_succ, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, firstTileSum, tileTypes, tileWeight] <;> ring
  · have h₁ : 1 ≤ n := by omega
    have h₂ : 2 ≤ n := by omega
    have h₃ : 3 ≤ n := by omega
    have h₄ : 4 ≤ n := by omega
    interval_cases e <;>
      norm_num [h₁,h₂,h₃,h₄,Finset.sum_range_succ, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton,
        firstTileSum, tileTypes, tileWeight] <;> ring

private def rawCount (n e : ℕ) : ℚ := ((rawWords n e).card : ℚ)

theorem raw_recurrence (n e : ℕ) (hn : 0 < n) (he : e ≤ 4) :
    rawCount n e = firstTileSum rawCount n e := by
  unfold rawCount at ⊢
  rw [first_piece_count n e hn he, firstPieces, Finset.card_sigma]
  simp only [Finset.card_sigma, Finset.card_product, Nat.cast_sum, Nat.cast_mul]
  change _ = firstTileSum rawCount n e
  rw [← weighted_sum rawCount n e hn he]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨h1,h4⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 4 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans he
  rw [card_tiles_small h1 h4 hj']
  rfl

private theorem no_step_nil {w : List ℕ} : ¬ Step [] w := by
  rintro ⟨l,b,r,hb,he,-⟩
  have hlen := congrArg List.length he
  simp only [List.length_nil,List.length_append] at hlen
  have hb' := List.length_pos_iff.mpr hb
  omega

private theorem reach_nil {w : List ℕ} (h : Reach [] w) : w = [] := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (no_step_nil (ih ▸ hstep)).elim

private theorem count_zero_width (e : ℕ) (he : e ≤ 4) : rawCount 0 e = countFormula 0 e := by
  by_cases h0 : e = 0
  · subst e
    have h : rawWords 0 0 = {[]} := by
      ext w
      constructor
      · intro hw
        exact Finset.mem_singleton.mpr (reach_nil (mem_rawWords.mp hw).1)
      · intro hw
        obtain rfl := Finset.mem_singleton.mp hw
        exact mem_rawWords.mpr ⟨.refl,rfl⟩
    simp [rawCount,h,countFormula]
  · have h : rawWords 0 e = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      obtain ⟨hr, hl⟩ := mem_rawWords.mp hw
      have hw' := reach_nil hr
      rw [hw'] at hl
      simp at hl
      exact h0 hl.symm
    simp [rawCount,h]
    have he1 : 1 ≤ e := by omega
    interval_cases e <;> decide

theorem raw_count_eq_formula (n e : ℕ) (he : e ≤ 4) : rawCount n e = countFormula n e := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact count_zero_width e he
    · have hp := Nat.pos_of_ne_zero hn
      rw [raw_recurrence n e hp he, countFormula_satisfies_recurrence n e hp he]
      unfold firstTileSum
      rw [ih (n-1) (by omega) e he]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨d,j,m⟩ hm
      dsimp only
      split_ifs with hd <;> try rfl
      have hp' : 0 < d := by
        simp [tileTypes] at hm
        rcases hm with h|h|h|h|h|h|h|h|h|h <;> omega
      rw [ih (n-d) (by omega) (e-j) (by omega)]

theorem conclusion (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a137741.a n : ℚ) =
      if n ≤ 2 then (n : ℚ)^4
      else ((n : ℚ)+3)*((n : ℚ)^3+15*(n : ℚ)^2+50*(n : ℚ)-96)/24 := by
  rw [registered_count_eq_raw n (by omega)]
  exact raw_count_eq_formula n 4 le_rfl

end TandemDuplication

theorem OMA.solution : type_of% @OMA.S_oeis_a137741.main :=
  TandemDuplication.conclusion
