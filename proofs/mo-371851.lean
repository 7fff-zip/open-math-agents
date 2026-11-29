import OMAStatements.S_mo_371851
import Mathlib

/-!
Proof that for every `k ≥ 1` with `k ≠ 3`, there exists a finite simple graph `G` on `Fin n`
whose maximum number of simple paths between distinct vertices is `k`:

- Sporadic small values `k ∈ {1, 5, 9, 11}` are realized by explicit graphs on `2, 4, 5, 6`
  vertices (`K_2`, `K_4`, `W_4`, and a 6-vertex graph).
- All remaining values `k ≥ 1, k ≠ 3` fall into four infinite linear families formed by
  attaching `a` twin vertices (each adjacent only to `{0, 1}`) to a fixed base graph `B` on
  `Fin b` (`b ∈ {2, 5, 6}`):
  - `2 * a` (`a ≥ 1`, realized by `K_{2, a + 1}` on `2 + (a + 1)` vertices),
  - `6 * a + 1` (`a ≥ 1`, `b = 5`),
  - `6 * a + 9` (`a ≥ 1`, `b = 6`),
  - `6 * a + 11` (`a ≥ 1`, `b = 6`).
- Because every internal twin vertex has degree `2` with neighborhood `{0, 1}`, any simple path
  contains at most one internal twin, so every pair's path count is linear in `a` (`C0 + a * C1`,
  `D0 + (a - 1) * D1`, or `E0 + 2 * (a - 2)`). Checking the finite base coefficients at `a ≤ 2`
  via a verified DFS path counter proves `pathMax = k` for all `a`.
-/

namespace Mo371851Proof

open OMA.S_mo_371851

/-! ### Verified computable simple-path counter -/

private def dfsCount {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → ℕ → Fin n → Fin n → ℕ
  | 0, _, u, v => if u = v then 1 else 0
  | rem + 1, vis, u, v =>
      if u = v then 1
      else ((List.finRange n).map fun w =>
        if adj u w && !(vis.testBit w.1) then
          dfsCount adj rem (vis ||| (1 <<< w.1)) w v
        else 0).sum

private def dfsCountMust {n : ℕ} (adj : Fin n → Fin n → Bool) (must : Fin n) :
    ℕ → ℕ → Fin n → Fin n → ℕ
  | 0, _, _, _ => 0
  | rem + 1, vis, u, v =>
      if u = v then 0
      else ((List.finRange n).map fun w =>
        if adj u w && !(vis.testBit w.1) then
          if w = must then
            dfsCount adj rem (vis ||| (1 <<< w.1)) w v
          else
            dfsCountMust adj must rem (vis ||| (1 <<< w.1)) w v
        else 0).sum

private def pathAvoiding {n : ℕ} (G : SimpleGraph (Fin n)) (vis : ℕ) (u v : Fin n) :
    Set (G.Walk u v) :=
  {w | w.IsPath ∧ ∀ x ∈ w.support.tail, vis.testBit x.1 = false}

private def pathAvoidingMust {n : ℕ} (G : SimpleGraph (Fin n)) (vis : ℕ) (must u v : Fin n) :
    Set (G.Walk u v) :=
  {w | w.IsPath ∧ (∀ x ∈ w.support.tail, vis.testBit x.1 = false) ∧ must ∈ w.support.tail}

private lemma testBit_one_shiftLeft_self {i : ℕ} : (1 <<< i).testBit i = true := by
  simp [Nat.testBit_shiftLeft]

private lemma testBit_one_shiftLeft_ne {i j : ℕ} (h : j ≠ i) :
    (1 <<< i).testBit j = false := by
  simp only [Nat.testBit_shiftLeft, ge_iff_le]
  by_cases hle : i ≤ j
  · simp only [hle, decide_true, Bool.true_and]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hle (Ne.symm h))
    rw [show j - i = k + 1 by omega, Nat.testBit_succ]
    simp
  · simp [hle]

private lemma testBit_or_self {vis : ℕ} {i : ℕ} :
    (vis ||| (1 <<< i)).testBit i = true := by
  simp [Nat.testBit_or]

private lemma testBit_or_of_ne {vis : ℕ} {i j : ℕ} (h : j ≠ i) :
    (vis ||| (1 <<< i)).testBit j = vis.testBit j := by
  simp [Nat.testBit_or, testBit_one_shiftLeft_ne h]

private lemma unvisited_card_lt {n : ℕ} (vis : ℕ) (w : Fin n) (hw : vis.testBit w.1 = false) :
    (Finset.univ.filter fun x : Fin n => (vis ||| (1 <<< w.1)).testBit x.1 = false).card <
      (Finset.univ.filter fun x : Fin n => vis.testBit x.1 = false).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨w, ?_, ?_⟩
    · simp [hw]
    · simp [Nat.testBit_or]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or,
      Bool.or_eq_false_iff] at hx ⊢
    exact hx.1

private lemma sum_subtype_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  let e : {x : α // P x} ≃ {x : α // x ∈ Finset.univ.filter P} :=
    Equiv.subtypeEquivRight (by simp)
  rw [Fintype.sum_equiv e (fun x => f x.1) (fun y => f y.1) (fun _ => rfl)]
  rw [Finset.sum_coe_sort (Finset.univ.filter P) f, Finset.sum_filter]

private lemma pathAvoiding_eq_sigma {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vis : ℕ) (u v : Fin n) (hu : vis.testBit u.1 = true) (huv : u ≠ v) :
    Nonempty (pathAvoiding G vis u v ≃
      (Σ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
        pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v)) := by
  refine ⟨⟨?toFun, ?invFun, ?left_inv, ?right_inv⟩⟩
  · rintro ⟨w, hw_path, hw_vis⟩
    rcases w with _ | @⟨_, y, _, hadj, w'⟩
    · exact False.elim (huv rfl)
    · have hy_vis : vis.testBit y.1 = false := hw_vis y (by simp)
      have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.of_cons hw_path
      refine ⟨⟨y, hadj, hy_vis⟩, w', hw'_path, ?_⟩
      intro x hx
      have hx_mem : x ∈ (SimpleGraph.Walk.cons hadj w').support.tail := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support w']
        exact List.mem_cons_of_mem y hx
      have hxy : x ≠ y := by
        intro hxeq
        subst hxeq
        have hnd := hw'_path.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support w'] at hnd
        exact (List.nodup_cons.mp hnd).1 hx
      rw [testBit_or_of_ne (Fin.val_ne_of_ne hxy)]
      exact hw_vis x hx_mem
  · rintro ⟨⟨y, hadj, hy_vis⟩, w', hw'_path, hw'_vis⟩
    refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨?_, hw'_path.support_nodup⟩
      intro hu_mem
      rw [← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at hu_mem
      rcases hu_mem with rfl | htail
      · exact G.ne_of_adj hadj rfl
      · have := hw'_vis u htail
        rw [testBit_or_of_ne (Fin.val_ne_of_ne hadj.ne), hu] at this
        contradiction
    · intro x hx
      rw [SimpleGraph.Walk.support_cons, List.tail_cons,
        ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact hy_vis
      · have := hw'_vis x htail
        by_cases hxy : x = y
        · subst hxy; exact hy_vis
        · rwa [testBit_or_of_ne (Fin.val_ne_of_ne hxy)] at this
  · rintro ⟨w, hw_path, hw_vis⟩
    cases w with
    | nil => exact False.elim (huv rfl)
    | cons hadj w' => rfl
  · rintro ⟨⟨y, hadj, hy_vis⟩, w', hw'_path, hw'_vis⟩
    rfl

private lemma pathAvoiding_finite_and_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (rem vis : ℕ) (u v : Fin n),
      vis.testBit u.1 = true →
      (Finset.univ.filter fun x : Fin n => vis.testBit x.1 = false).card ≤ rem →
      (pathAvoiding G vis u v).Finite ∧
        Set.ncard (pathAvoiding G vis u v) =
          dfsCount (fun x y => decide (G.Adj x y)) rem vis u v := by
  intro rem
  induction rem with
  | zero =>
      intro vis u v hu hcard
      have hempty_filt : (Finset.univ.filter fun x : Fin n => vis.testBit x.1 = false) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hall_true : ∀ x : Fin n, vis.testBit x.1 = true := by
        intro x
        by_contra hfalse
        have hx : x ∈ Finset.univ.filter (fun x : Fin n => vis.testBit x.1 = false) := by
          simp [Bool.eq_false_iff.mpr hfalse]
        rw [hempty_filt] at hx
        simp at hx
      by_cases huv : u = v
      · subst huv
        have hset : pathAvoiding G vis u u = {SimpleGraph.Walk.nil} := by
          ext w
          simp only [pathAvoiding, Set.mem_ofPred, Set.mem_singleton_iff]
          constructor
          · intro ⟨hw, _⟩
            cases w with
            | nil => rfl
            | cons _ _ => exact False.elim (by cases (SimpleGraph.Walk.isPath_iff_nil.mp hw))
          · rintro rfl; exact ⟨SimpleGraph.Walk.IsPath.nil, by simp⟩
        rw [hset]
        refine ⟨Set.finite_singleton _, ?_⟩
        simp [dfsCount]
      · have hset : pathAvoiding G vis u v = ∅ := by
          ext w
          simp only [pathAvoiding, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ htail
          cases w with
          | nil => exact huv rfl
          | @cons _ y _ _ _ =>
              have := htail y (by simp)
              rw [hall_true y] at this
              contradiction
        rw [hset]
        refine ⟨Set.finite_empty, ?_⟩
        simp [dfsCount, huv]
  | succ rem ih =>
      intro vis u v hu hcard
      by_cases huv : u = v
      · subst huv
        have hset : pathAvoiding G vis u u = {SimpleGraph.Walk.nil} := by
          ext w
          simp only [pathAvoiding, Set.mem_ofPred, Set.mem_singleton_iff]
          constructor
          · intro ⟨hw, _⟩
            cases w with
            | nil => rfl
            | cons _ _ => exact False.elim (by cases (SimpleGraph.Walk.isPath_iff_nil.mp hw))
          · rintro rfl; exact ⟨SimpleGraph.Walk.IsPath.nil, by simp⟩
        rw [hset]
        refine ⟨Set.finite_singleton _, ?_⟩
        simp [dfsCount]
      · obtain ⟨e⟩ := pathAvoiding_eq_sigma G vis u v hu huv
        have hih_y : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v).Finite ∧
              Set.ncard (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v) =
                dfsCount (fun x y => decide (G.Adj x y)) rem (vis ||| (1 <<< y.1.1)) y.1 v := by
          intro ⟨y, _, hy_vis⟩
          refine ih (vis ||| (1 <<< y.1)) y v testBit_or_self ?_
          have hlt := unvisited_card_lt vis y hy_vis
          omega
        let hfin_y : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Finite (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v) :=
          fun y => (hih_y y).1.to_subtype
        let : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Finite (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v) := hfin_y
        have hfin_coe : Finite (pathAvoiding G vis u v) :=
          Finite.of_equiv _ e.symm
        have hfin : (pathAvoiding G vis u v).Finite :=
          @Set.toFinite _ _ hfin_coe
        refine ⟨hfin, ?_⟩
        rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
        have hsum_eq : (∑ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Nat.card (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v)) =
            ∑ w : Fin n, if G.Adj u w ∧ vis.testBit w.1 = false then
              dfsCount (fun x y => decide (G.Adj x y)) rem (vis ||| (1 <<< w.1)) w v else 0 := by
          rw [sum_subtype_ite (fun w : Fin n => G.Adj u w ∧ vis.testBit w.1 = false)
            (fun w => Nat.card (pathAvoiding G (vis ||| (1 <<< w.1)) w v))]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with hw
          · simpa [Nat.card_coe_set_eq] using (hih_y ⟨w, hw⟩).2
          · rfl
        rw [hsum_eq]
        simp only [dfsCount, if_neg huv]
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hadj : G.Adj u w <;> by_cases hvis : vis.testBit w.1 = false <;>
          simp [hadj, hvis]

private lemma pathAvoidingMust_eq_sigma {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vis : ℕ) (must u v : Fin n) (hu : vis.testBit u.1 = true) (huv : u ≠ v) :
    Nonempty (pathAvoidingMust G vis must u v ≃
      (Σ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
        {w : G.Walk y.1 v | w ∈ pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v ∧
          (y.1 = must ∨ must ∈ w.support.tail)})) := by
  refine ⟨⟨?toFun, ?invFun, ?left_inv, ?right_inv⟩⟩
  · rintro ⟨w, hw_path, hw_vis, hw_must⟩
    match w with
    | .nil => exact False.elim (huv rfl)
    | @SimpleGraph.Walk.cons _ _ _ y _ hadj w' =>
        have hy_vis : vis.testBit y.1 = false := hw_vis y (by simp)
        have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.of_cons hw_path
        have hw'_vis : ∀ x ∈ w'.support.tail, (vis ||| (1 <<< y.1)).testBit x.1 = false := by
          intro x hx
          have hx_mem : x ∈ (SimpleGraph.Walk.cons hadj w').support.tail := by
            rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support w']
            exact List.mem_cons_of_mem y hx
          have hxy : x ≠ y := by
            intro hxeq
            subst hxeq
            have hnd := hw'_path.support_nodup
            rw [← SimpleGraph.Walk.cons_tail_support w'] at hnd
            exact (List.nodup_cons.mp hnd).1 hx
          rw [testBit_or_of_ne (Fin.val_ne_of_ne hxy)]
          exact hw_vis x hx_mem
        have hcond : y = must ∨ must ∈ w'.support.tail := by
          rw [SimpleGraph.Walk.support_cons, List.tail_cons,
            ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at hw_must
          rcases hw_must with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr hmem
        exact ⟨⟨y, hadj, hy_vis⟩, w', ⟨hw'_path, hw'_vis⟩, hcond⟩
  · rintro ⟨⟨y, hadj, hy_vis⟩, w', ⟨hw'_path, hw'_vis⟩, hcond⟩
    refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨?_, hw'_path.support_nodup⟩
      intro hu_mem
      rw [← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at hu_mem
      rcases hu_mem with rfl | htail
      · exact G.ne_of_adj hadj rfl
      · have := hw'_vis u htail
        rw [testBit_or_of_ne (Fin.val_ne_of_ne hadj.ne), hu] at this
        contradiction
    · intro x hx
      rw [SimpleGraph.Walk.support_cons, List.tail_cons,
        ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact hy_vis
      · have := hw'_vis x htail
        by_cases hxy : x = y
        · subst hxy; exact hy_vis
        · rwa [testBit_or_of_ne (Fin.val_ne_of_ne hxy)] at this
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons,
        ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons]
      rcases hcond with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
  · rintro ⟨w, hw_path, hw_vis, hw_must⟩
    cases w with
    | nil => exact False.elim (huv rfl)
    | cons hadj w' => rfl
  · rintro ⟨⟨y, hadj, hy_vis⟩, w', ⟨hw'_path, hw'_vis⟩, hcond⟩
    rfl

private lemma pathAvoidingMust_finite_and_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (must : Fin n) :
    ∀ (rem vis : ℕ) (u v : Fin n),
      vis.testBit u.1 = true →
      (Finset.univ.filter fun x : Fin n => vis.testBit x.1 = false).card ≤ rem →
      (pathAvoidingMust G vis must u v).Finite ∧
        Set.ncard (pathAvoidingMust G vis must u v) =
          dfsCountMust (fun x y => decide (G.Adj x y)) must rem vis u v := by
  intro rem
  induction rem with
  | zero =>
      intro vis u v hu hcard
      have hempty_filt : (Finset.univ.filter fun x : Fin n => vis.testBit x.1 = false) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hall_true : ∀ x : Fin n, vis.testBit x.1 = true := by
        intro x
        by_contra hfalse
        have hx : x ∈ Finset.univ.filter (fun x : Fin n => vis.testBit x.1 = false) := by
          simp [Bool.eq_false_iff.mpr hfalse]
        rw [hempty_filt] at hx
        simp at hx
      have hset : pathAvoidingMust G vis must u v = ∅ := by
        ext w
        simp only [pathAvoidingMust, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hvis hmust
        have := hvis must hmust
        rw [hall_true must] at this
        contradiction
      rw [hset]
      refine ⟨Set.finite_empty, ?_⟩
      simp [dfsCountMust]
  | succ rem ih =>
      intro vis u v hu hcard
      by_cases huv : u = v
      · subst huv
        have hset : pathAvoidingMust G vis must u u = ∅ := by
          ext w
          simp only [pathAvoidingMust, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
          intro hw _ hmust
          cases w with
          | nil => simp at hmust
          | cons _ _ => exact False.elim (by cases (SimpleGraph.Walk.isPath_iff_nil.mp hw))
        rw [hset]
        refine ⟨Set.finite_empty, ?_⟩
        simp [dfsCountMust]
      · obtain ⟨e⟩ := pathAvoidingMust_eq_sigma G vis must u v hu huv
        have hih_y : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            (if y.1 = must then
              (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v).Finite ∧
                Set.ncard (pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v) =
                  dfsCount (fun x y => decide (G.Adj x y)) rem (vis ||| (1 <<< y.1.1)) y.1 v
            else
              (pathAvoidingMust G (vis ||| (1 <<< y.1.1)) must y.1 v).Finite ∧
                Set.ncard (pathAvoidingMust G (vis ||| (1 <<< y.1.1)) must y.1 v) =
                  dfsCountMust (fun x y => decide (G.Adj x y)) must rem (vis ||| (1 <<< y.1.1)) y.1 v) := by
          intro ⟨y, _, hy_vis⟩
          have hlt := unvisited_card_lt vis y hy_vis
          by_cases hym : y = must
          · rw [if_pos hym]
            exact pathAvoiding_finite_and_ncard G rem (vis ||| (1 <<< y.1)) y v testBit_or_self (by omega)
          · rw [if_neg hym]
            exact ih (vis ||| (1 <<< y.1)) y v testBit_or_self (by omega)
        have hfiber_eq : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            {w : G.Walk y.1 v | w ∈ pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v ∧
              (y.1 = must ∨ must ∈ w.support.tail)} =
              (if y.1 = must then
                pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v
              else
                pathAvoidingMust G (vis ||| (1 <<< y.1.1)) must y.1 v) := by
          intro ⟨y, _, _⟩
          by_cases hym : y = must
          · simp [hym]
          · ext w
            simp [hym, pathAvoiding, pathAvoidingMust, and_assoc]
        let hfin_y : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Finite {w : G.Walk y.1 v | w ∈ pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v ∧
              (y.1 = must ∨ must ∈ w.support.tail)} := by
          intro y
          rw [hfiber_eq y]
          have hy := hih_y y
          split_ifs at hy ⊢ with hym
          · exact hy.1.to_subtype
          · exact hy.1.to_subtype
        let : ∀ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Finite {w : G.Walk y.1 v | w ∈ pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v ∧
              (y.1 = must ∨ must ∈ w.support.tail)} := hfin_y
        have hfin_coe : Finite (pathAvoidingMust G vis must u v) :=
          Finite.of_equiv _ e.symm
        have hfin : (pathAvoidingMust G vis must u v).Finite :=
          @Set.toFinite _ _ hfin_coe
        refine ⟨hfin, ?_⟩
        rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
        have hsum_eq : (∑ y : {y : Fin n // G.Adj u y ∧ vis.testBit y.1 = false},
            Nat.card {w : G.Walk y.1 v | w ∈ pathAvoiding G (vis ||| (1 <<< y.1.1)) y.1 v ∧
              (y.1 = must ∨ must ∈ w.support.tail)}) =
            ∑ w : Fin n, if G.Adj u w ∧ vis.testBit w.1 = false then
              (if w = must then
                dfsCount (fun x y => decide (G.Adj x y)) rem (vis ||| (1 <<< w.1)) w v
              else
                dfsCountMust (fun x y => decide (G.Adj x y)) must rem (vis ||| (1 <<< w.1)) w v) else 0 := by
          rw [sum_subtype_ite (fun w : Fin n => G.Adj u w ∧ vis.testBit w.1 = false)
            (fun w => Nat.card {p : G.Walk w v | p ∈ pathAvoiding G (vis ||| (1 <<< w.1)) w v ∧
              (w = must ∨ must ∈ p.support.tail)})]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with hw hwm
          · have hfib := hfiber_eq ⟨w, hw⟩
            rw [if_pos hwm] at hfib
            have hy := hih_y ⟨w, hw⟩
            rw [if_pos hwm] at hy
            rw [hfib]
            simpa [Nat.card_coe_set_eq] using hy.2
          · have hfib := hfiber_eq ⟨w, hw⟩
            rw [if_neg hwm] at hfib
            have hy := hih_y ⟨w, hw⟩
            rw [if_neg hwm] at hy
            rw [hfib]
            simpa [Nat.card_coe_set_eq] using hy.2
          · rfl
        rw [hsum_eq]
        simp only [dfsCountMust, if_neg huv]
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hadj : G.Adj u w <;> by_cases hvis : vis.testBit w.1 = false <;>
          by_cases hwm : w = must <;> simp [hadj, hvis, hwm]

private lemma card_unvisited_init {n : ℕ} (u : Fin n) :
    (Finset.univ.filter fun x : Fin n => (1 <<< u.1).testBit x.1 = false).card ≤ n := by
  calc (Finset.univ.filter fun x : Fin n => (1 <<< u.1).testBit x.1 = false).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

private lemma ncard_isPath_eq_dfsCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Set.ncard {w : G.Walk u v | w.IsPath} =
      dfsCount (fun x y => decide (G.Adj x y)) n (1 <<< u.1) u v := by
  have hset : {w : G.Walk u v | w.IsPath} = pathAvoiding G (1 <<< u.1) u v := by
    ext w
    simp only [pathAvoiding, Set.mem_ofPred, iff_self_and]
    intro hw x hx
    have hxu : x ≠ u := by
      intro hxeq
      subst hxeq
      have hnd := hw.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support w] at hnd
      exact (List.nodup_cons.mp hnd).1 hx
    exact testBit_one_shiftLeft_ne (Fin.val_ne_of_ne hxu)
  rw [hset]
  exact (pathAvoiding_finite_and_ncard G n (1 <<< u.1) u v
    testBit_one_shiftLeft_self (card_unvisited_init u)).2

private lemma ncard_isPath_must_eq_dfsCountMust {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (must u v : Fin n) :
    Set.ncard {w : G.Walk u v | w.IsPath ∧ must ∈ w.support.tail} =
      dfsCountMust (fun x y => decide (G.Adj x y)) must n (1 <<< u.1) u v := by
  have hset : {w : G.Walk u v | w.IsPath ∧ must ∈ w.support.tail} =
      pathAvoidingMust G (1 <<< u.1) must u v := by
    ext w
    simp only [pathAvoidingMust, Set.mem_ofPred]
    constructor
    · rintro ⟨hw, hmust⟩
      refine ⟨hw, ?_, hmust⟩
      intro x hx
      have hxu : x ≠ u := by
        intro hxeq
        subst hxeq
        have hnd := hw.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support w] at hnd
        exact (List.nodup_cons.mp hnd).1 hx
      exact testBit_one_shiftLeft_ne (Fin.val_ne_of_ne hxu)
    · rintro ⟨hw, _, hmust⟩
      exact ⟨hw, hmust⟩
  rw [hset]
  exact (pathAvoidingMust_finite_and_ncard G must n (1 <<< u.1) u v
    testBit_one_shiftLeft_self (card_unvisited_init u)).2

/-! ### Twin-extension graphs and linear path-count formulas -/

private def mkAdj (edges : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  decide (x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges))

private def mkGraph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj x y := mkAdj edges x.1 y.1 = true
  symm := ⟨fun x y h => by
    simp only [mkAdj, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by simp [mkAdj] at h⟩

private instance (n : ℕ) (edges : List (ℕ × ℕ)) : DecidableRel (mkGraph n edges).Adj :=
  fun x y => inferInstanceAs (Decidable (mkAdj edges x.1 y.1 = true))

private abbrev twinAdj {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ) (x y : Fin (b + a)) : Prop :=
  if hx : x.1 < b then
    if hy : y.1 < b then B.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
    else x.1 < 2
  else
    if y.1 < b then y.1 < 2
    else False

private def twinGraph {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ) : SimpleGraph (Fin (b + a)) where
  Adj := twinAdj B a
  symm := ⟨fun x y h => by
    by_cases hx : x.1 < b <;> by_cases hy : y.1 < b <;> simp [twinAdj, hx, hy] at h ⊢
    · exact (B.adj_comm _ _).mp h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.1 < b <;> simp [twinAdj, hx] at h⟩

private instance {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] (a : ℕ) :
    DecidableRel (twinGraph B a).Adj :=
  fun x y => inferInstanceAs (Decidable (twinAdj B a x y))

private lemma twinGraph_adj_lt2_of_ge {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ)
    {x y : Fin (b + a)} (hx : b ≤ x.1) (h : (twinGraph B a).Adj x y) : y.1 < 2 := by
  by_cases h1 : x.1 < b <;> by_cases h2 : y.1 < b <;> simp [twinGraph, twinAdj, h1, h2] at h <;>
    omega

private lemma twinGraph_adj_iff_lt_lt {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ)
    {x y : Fin (b + a)} (hx : x.1 < b) (hy : y.1 < b) :
    (twinGraph B a).Adj x y ↔ B.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  dsimp [twinGraph, twinAdj]
  simp [hx, hy]

private lemma twinGraph_adj_iff_lt_ge {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ)
    {x y : Fin (b + a)} (hx : x.1 < b) (hy : b ≤ y.1) :
    (twinGraph B a).Adj x y ↔ x.1 < 2 := by
  dsimp [twinGraph, twinAdj]
  have hny : ¬ y.1 < b := by omega
  simp [hx, hny]

private lemma twinGraph_adj_iff_ge_lt {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ)
    {x y : Fin (b + a)} (hx : b ≤ x.1) (hy : y.1 < b) :
    (twinGraph B a).Adj x y ↔ y.1 < 2 := by
  dsimp [twinGraph, twinAdj]
  have hnx : ¬ x.1 < b := by omega
  simp [hnx, hy]

private lemma twinGraph_not_adj_ge_ge {b : ℕ} (B : SimpleGraph (Fin b)) (a : ℕ)
    {x y : Fin (b + a)} (hx : b ≤ x.1) (hy : b ≤ y.1) :
    ¬ (twinGraph B a).Adj x y := by
  dsimp [twinGraph, twinAdj]
  have hnx : ¬ x.1 < b := by omega
  have hny : ¬ y.1 < b := by omega
  simp [hnx, hny]

private def pathSet {V : Type*} (G : SimpleGraph V) (u v : V) : Set (G.Walk u v) :=
  {w | w.IsPath}

private lemma pathSet_finite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (pathSet G u v).Finite := by
  have hset : pathSet G u v = pathAvoiding G (1 <<< u.1) u v := by
    ext w
    simp only [pathSet, pathAvoiding, Set.mem_ofPred, iff_self_and]
    intro hw x hx
    have hxu : x ≠ u := by
      intro hxeq
      subst hxeq
      have hnd := hw.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support w] at hnd
      exact (List.nodup_cons.mp hnd).1 hx
    exact testBit_one_shiftLeft_ne (Fin.val_ne_of_ne hxu)
  rw [hset]
  exact (pathAvoiding_finite_and_ncard G n (1 <<< u.1) u v
    testBit_one_shiftLeft_self (card_unvisited_init u)).1

private lemma pathSet_reverse_ncard {V : Type*} (G : SimpleGraph V) (u v : V) :
    Set.ncard (pathSet G u v) = Set.ncard (pathSet G v u) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun w => ⟨w.1.reverse, w.2.reverse⟩,
    fun w => ⟨w.1.reverse, w.2.reverse⟩, ?_, ?_⟩
  · intro ⟨w, hw⟩; exact Subtype.ext (SimpleGraph.Walk.reverse_reverse w)
  · intro ⟨w, hw⟩; exact Subtype.ext (SimpleGraph.Walk.reverse_reverse w)

private lemma walk_ext_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} {w₁ w₂ : G.Walk u v}, w₁.support = w₂.support → w₁ = w₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by simp at h
  | _, _, .cons _ _, .nil, h => by simp at h
  | _, _, @SimpleGraph.Walk.cons _ _ _ z₁ _ _ w₁',
          @SimpleGraph.Walk.cons _ _ _ z₂ _ _ w₂', h => by
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and] at h
      have h' := h
      rw [← SimpleGraph.Walk.cons_tail_support w₁',
        ← SimpleGraph.Walk.cons_tail_support w₂'] at h'
      have hz : z₁ = z₂ := (List.cons.inj h').1
      subst hz
      congr 1
      exact walk_ext_support h

private def mapWalkTo {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : V₁ → Prop) (toV : V₁ → V₂)
    (hadj : ∀ x y, P₁ x → P₁ y → G₁.Adj x y → G₂.Adj (toV x) (toV y)) :
    ∀ {x y : V₁} (w : G₁.Walk x y), (∀ z ∈ w.support, P₁ z) → G₂.Walk (toV x) (toV y)
  | _, _, .nil, _ => .nil
  | x, _, @SimpleGraph.Walk.cons _ _ _ z _ h w', hw =>
      .cons (hadj x z (hw x (by simp)) (hw z (by simp)) h)
        (mapWalkTo P₁ toV hadj w' fun t ht => hw t (by simp [ht]))

private lemma mapWalkTo_support {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : V₁ → Prop) (toV : V₁ → V₂)
    (hadj : ∀ x y, P₁ x → P₁ y → G₁.Adj x y → G₂.Adj (toV x) (toV y)) :
    ∀ {x y : V₁} (w : G₁.Walk x y) (hw : ∀ z ∈ w.support, P₁ z),
      (mapWalkTo P₁ toV hadj w hw).support = w.support.map toV
  | _, _, .nil, _ => by simp [mapWalkTo]
  | _, _, .cons _ w', hw => by
      simp [mapWalkTo, mapWalkTo_support P₁ toV hadj w' _]

private noncomputable def localIsoWalkEquiv
    {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : V₁ → Prop) (P₂ : V₂ → Prop)
    (toV : V₁ → V₂) (invV : V₂ → V₁)
    (htoP : ∀ x, P₁ x → P₂ (toV x))
    (hinvP : ∀ y, P₂ y → P₁ (invV y))
    (hinv_to : ∀ x, P₁ x → invV (toV x) = x)
    (hto_inv : ∀ y, P₂ y → toV (invV y) = y)
    (hadj_to : ∀ x y, P₁ x → P₁ y → G₁.Adj x y → G₂.Adj (toV x) (toV y))
    (hadj_inv : ∀ x' y', P₂ x' → P₂ y' → G₂.Adj x' y' → G₁.Adj (invV x') (invV y'))
    (u₁ v₁ : V₁) (hu₁ : P₁ u₁) (hv₁ : P₁ v₁)
    (u₂ v₂ : V₂) (hu₂ : toV u₁ = u₂) (hv₂ : toV v₁ = v₂) :
    {w : G₁.Walk u₁ v₁ | w.IsPath ∧ ∀ z ∈ w.support, P₁ z} ≃
      {w' : G₂.Walk u₂ v₂ | w'.IsPath ∧ ∀ z ∈ w'.support, P₂ z} where
  toFun := fun ⟨w, hw_path, hwP⟩ =>
    ⟨(mapWalkTo P₁ toV hadj_to w hwP).copy hu₂ hv₂, by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, mapWalkTo_support]
      exact hw_path.support_nodup.map_on fun x hx y hy hxy => by
        rw [← hinv_to x (hwP x hx), ← hinv_to y (hwP y hy), hxy],
      by
        intro z hz
        rw [SimpleGraph.Walk.support_copy, mapWalkTo_support, List.mem_map] at hz
        rcases hz with ⟨x, hx, rfl⟩
        exact htoP x (hwP x hx)⟩
  invFun := fun ⟨w', hw'_path, hw'P⟩ =>
    ⟨(mapWalkTo P₂ invV hadj_inv w' hw'P).copy
      (by rw [← hu₂, hinv_to u₁ hu₁]) (by rw [← hv₂, hinv_to v₁ hv₁]), by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, mapWalkTo_support]
      exact hw'_path.support_nodup.map_on fun x hx y hy hxy => by
        rw [← hto_inv x (hw'P x hx), ← hto_inv y (hw'P y hy), hxy],
      by
        intro z hz
        rw [SimpleGraph.Walk.support_copy, mapWalkTo_support, List.mem_map] at hz
        rcases hz with ⟨y, hy, rfl⟩
        exact hinvP y (hw'P y hy)⟩
  left_inv := by
    rintro ⟨w, hw_path, hwP⟩
    apply Subtype.ext
    apply walk_ext_support
    simp only [SimpleGraph.Walk.support_copy, mapWalkTo_support, List.map_map]
    have hmap : w.support.map (invV ∘ toV) = w.support.map id :=
      List.map_congr_left (fun x hx => hinv_to x (hwP x hx))
    simpa using hmap
  right_inv := by
    rintro ⟨w', hw'_path, hw'P⟩
    apply Subtype.ext
    apply walk_ext_support
    simp only [SimpleGraph.Walk.support_copy, mapWalkTo_support, List.map_map]
    have hmap : w'.support.map (toV ∘ invV) = w'.support.map id :=
      List.map_congr_left (fun y hy => hto_inv y (hw'P y hy))
    simpa using hmap

private lemma localIsoWalkEquiv_support
    {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : V₁ → Prop) (P₂ : V₂ → Prop)
    (toV : V₁ → V₂) (invV : V₂ → V₁)
    (htoP : ∀ x, P₁ x → P₂ (toV x))
    (hinvP : ∀ y, P₂ y → P₁ (invV y))
    (hinv_to : ∀ x, P₁ x → invV (toV x) = x)
    (hto_inv : ∀ y, P₂ y → toV (invV y) = y)
    (hadj_to : ∀ x y, P₁ x → P₁ y → G₁.Adj x y → G₂.Adj (toV x) (toV y))
    (hadj_inv : ∀ x' y', P₂ x' → P₂ y' → G₂.Adj x' y' → G₁.Adj (invV x') (invV y'))
    (u₁ v₁ : V₁) (hu₁ : P₁ u₁) (hv₁ : P₁ v₁)
    (u₂ v₂ : V₂) (hu₂ : toV u₁ = u₂) (hv₂ : toV v₁ = v₂)
    (w : {w : G₁.Walk u₁ v₁ | w.IsPath ∧ ∀ z ∈ w.support, P₁ z}) :
    (localIsoWalkEquiv P₁ P₂ toV invV htoP hinvP hinv_to hto_inv hadj_to hadj_inv
      u₁ v₁ hu₁ hv₁ u₂ v₂ hu₂ hv₂ w).1.support = w.1.support.map toV := by
  rcases w with ⟨w, hw_path, hwP⟩
  simp [localIsoWalkEquiv, mapWalkTo_support]

private lemma localIsoWalk_ncard_eq
    {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : V₁ → Prop) (P₂ : V₂ → Prop)
    (toV : V₁ → V₂) (invV : V₂ → V₁)
    (htoP : ∀ x, P₁ x → P₂ (toV x))
    (hinvP : ∀ y, P₂ y → P₁ (invV y))
    (hinv_to : ∀ x, P₁ x → invV (toV x) = x)
    (hto_inv : ∀ y, P₂ y → toV (invV y) = y)
    (hadj_to : ∀ x y, P₁ x → P₁ y → G₁.Adj x y → G₂.Adj (toV x) (toV y))
    (hadj_inv : ∀ x' y', P₂ x' → P₂ y' → G₂.Adj x' y' → G₁.Adj (invV x') (invV y'))
    (u₁ v₁ : V₁) (hu₁ : P₁ u₁) (hv₁ : P₁ v₁)
    (u₂ v₂ : V₂) (hu₂ : toV u₁ = u₂) (hv₂ : toV v₁ = v₂)
    (Q₁ : G₁.Walk u₁ v₁ → Prop) (Q₂ : G₂.Walk u₂ v₂ → Prop)
    (hQ : ∀ w : {w : G₁.Walk u₁ v₁ | w.IsPath ∧ ∀ z ∈ w.support, P₁ z},
      Q₁ w.1 ↔ Q₂ (localIsoWalkEquiv P₁ P₂ toV invV htoP hinvP hinv_to hto_inv
        hadj_to hadj_inv u₁ v₁ hu₁ hv₁ u₂ v₂ hu₂ hv₂ w).1) :
    Set.ncard {w : G₁.Walk u₁ v₁ | w.IsPath ∧ (∀ z ∈ w.support, P₁ z) ∧ Q₁ w} =
      Set.ncard {w' : G₂.Walk u₂ v₂ | w'.IsPath ∧ (∀ z ∈ w'.support, P₂ z) ∧ Q₂ w'} := by
  let e0 := localIsoWalkEquiv P₁ P₂ toV invV htoP hinvP hinv_to hto_inv
    hadj_to hadj_inv u₁ v₁ hu₁ hv₁ u₂ v₂ hu₂ hv₂
  let e1 : {w : G₁.Walk u₁ v₁ | w.IsPath ∧ (∀ z ∈ w.support, P₁ z) ∧ Q₁ w} ≃
      {w : {w : G₁.Walk u₁ v₁ | w.IsPath ∧ ∀ z ∈ w.support, P₁ z} // Q₁ w.1} :=
    ⟨fun ⟨w, h1, h2, h3⟩ => ⟨⟨w, h1, h2⟩, h3⟩,
     fun ⟨⟨w, h1, h2⟩, h3⟩ => ⟨w, h1, h2, h3⟩,
     fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  let e2 : {w' : {w' : G₂.Walk u₂ v₂ | w'.IsPath ∧ ∀ z ∈ w'.support, P₂ z} // Q₂ w'.1} ≃
      {w' : G₂.Walk u₂ v₂ | w'.IsPath ∧ (∀ z ∈ w'.support, P₂ z) ∧ Q₂ w'} :=
    ⟨fun ⟨⟨w', h1, h2⟩, h3⟩ => ⟨w', h1, h2, h3⟩,
     fun ⟨w', h1, h2, h3⟩ => ⟨⟨w', h1, h2⟩, h3⟩,
     fun ⟨⟨_, _, _⟩, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  let e12 := @Equiv.subtypeEquiv _ _ (fun w => Q₁ w.1) (fun w' => Q₂ w'.1) e0 hQ
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e1.trans (e12.trans e2))

private lemma three_lt2_false {n : ℕ} {x₁ x₂ x₃ : Fin n}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx1 : x₁.1 < 2) (hx2 : x₂.1 < 2) (hx3 : x₃.1 < 2) : False := by
  have v12 : x₁.1 ≠ x₂.1 := Fin.val_ne_of_ne h12
  have v13 : x₁.1 ≠ x₃.1 := Fin.val_ne_of_ne h13
  have v23 : x₂.1 ≠ x₃.1 := Fin.val_ne_of_ne h23
  omega

private lemma two_lt2_of_internal_twin {b a : ℕ} {B : SimpleGraph (Fin b)} :
    ∀ {x v : Fin (b + a)} (w : (twinGraph B a).Walk x v),
      w.IsPath → ∀ t ∈ w.support.tail, t ≠ v → b ≤ t.1 →
      ∃ p s : Fin (b + a), p ∈ w.support ∧ s ∈ w.support ∧ p ≠ s ∧ p.1 < 2 ∧ s.1 < 2
  | _, _, .nil, _, t, ht, _, _ => by simp at ht
  | x, v, @SimpleGraph.Walk.cons _ _ _ z _ hxz w', hw, t, ht, htv, htb => by
      rw [SimpleGraph.Walk.support_cons, List.tail_cons,
        ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at ht
      rcases ht with rfl | htail
      · cases w' with
        | nil => exact False.elim (htv rfl)
        | @cons _ s _ hts w'' =>
            have hx2 : x.1 < 2 := twinGraph_adj_lt2_of_ge B a htb hxz.symm
            have hs2 : s.1 < 2 := twinGraph_adj_lt2_of_ge B a htb hts
            have hxs : x ≠ s := by
              intro hxeq
              subst hxeq
              have hnd := hw.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (by simp)
            exact ⟨x, s, by simp, by simp, hxs, hx2, hs2⟩
      · have hw' : w'.IsPath := SimpleGraph.Walk.IsPath.of_cons hw
        obtain ⟨p, s, hp, hs, hps, hp2, hs2⟩ :=
          two_lt2_of_internal_twin w' hw' t htail htv htb
        exact ⟨p, s, by simp [hp], by simp [hs], hps, hp2, hs2⟩

private lemma twin_at_most_one_internal {b a : ℕ} (B : SimpleGraph (Fin b)) (hb : 2 ≤ b) :
    ∀ {u v : Fin (b + a)} (w : (twinGraph B a).Walk u v),
      w.IsPath →
      ∀ t₁ t₂ : Fin (b + a),
        t₁ ∈ w.support.tail → t₁ ≠ v → b ≤ t₁.1 →
        t₂ ∈ w.support.tail → t₂ ≠ v → b ≤ t₂.1 →
        t₁ = t₂
  | _, _, .nil, _, _, _, ht₁, _, _, _, _, _ => by simp at ht₁
  | u, v, @SimpleGraph.Walk.cons _ _ _ z _ huz w', hw,
      t₁, t₂, ht₁, ht₁v, ht₁b, ht₂, ht₂v, ht₂b => by
      have hw' : w'.IsPath := SimpleGraph.Walk.IsPath.of_cons hw
      rw [SimpleGraph.Walk.support_cons, List.tail_cons,
        ← SimpleGraph.Walk.cons_tail_support w', List.mem_cons] at ht₁ ht₂
      rcases ht₁ with rfl | ht₁' <;> rcases ht₂ with rfl | ht₂'
      · rfl
      · cases w' with
        | nil => exact False.elim (ht₁v rfl)
        | @cons _ y _ hzy w'' =>
            have hu2 : u.1 < 2 := twinGraph_adj_lt2_of_ge B a ht₁b huz.symm
            have hyt₂ : t₂ ≠ y := by
              intro heq
              subst heq
              have hy2 := twinGraph_adj_lt2_of_ge B a ht₁b hzy
              omega
            rw [SimpleGraph.Walk.support_cons, List.tail_cons,
              ← SimpleGraph.Walk.cons_tail_support w'', List.mem_cons] at ht₂'
            have ht₂'' : t₂ ∈ w''.support.tail := by
              rcases ht₂' with rfl | hmem
              · exact False.elim (hyt₂ rfl)
              · exact hmem
            have hw'' : w''.IsPath := SimpleGraph.Walk.IsPath.of_cons hw'
            obtain ⟨p, s, hp, hs, hps, hp2, hs2⟩ :=
              two_lt2_of_internal_twin w'' hw'' t₂ ht₂'' ht₂v ht₂b
            have hnd := hw.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            have hup : u ≠ p := by
              intro heq; subst heq
              exact hnd.1 (by simp [hp])
            have hus : u ≠ s := by
              intro heq; subst heq
              exact hnd.1 (by simp [hs])
            exact False.elim (three_lt2_false hup hus hps hu2 hp2 hs2)
      · cases w' with
        | nil => exact False.elim (ht₂v rfl)
        | @cons _ y _ hzy w'' =>
            have hu2 : u.1 < 2 := twinGraph_adj_lt2_of_ge B a ht₂b huz.symm
            have hyt₁ : t₁ ≠ y := by
              intro heq
              subst heq
              have hy2 := twinGraph_adj_lt2_of_ge B a ht₂b hzy
              omega
            rw [SimpleGraph.Walk.support_cons, List.tail_cons,
              ← SimpleGraph.Walk.cons_tail_support w'', List.mem_cons] at ht₁'
            have ht₁'' : t₁ ∈ w''.support.tail := by
              rcases ht₁' with rfl | hmem
              · exact False.elim (hyt₁ rfl)
              · exact hmem
            have hw'' : w''.IsPath := SimpleGraph.Walk.IsPath.of_cons hw'
            obtain ⟨p, s, hp, hs, hps, hp2, hs2⟩ :=
              two_lt2_of_internal_twin w'' hw'' t₁ ht₁'' ht₁v ht₁b
            have hnd := hw.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            have hup : u ≠ p := by
              intro heq; subst heq
              exact hnd.1 (by simp [hp])
            have hus : u ≠ s := by
              intro heq; subst heq
              exact hnd.1 (by simp [hs])
            exact False.elim (three_lt2_false hup hus hps hu2 hp2 hs2)
      · exact twin_at_most_one_internal B hb w' hw' t₁ t₂ ht₁' ht₁v ht₁b ht₂' ht₂v ht₂b

private lemma ncard_union_disjoint_finite {α : Type*} (s : Set α) (I : Finset ℕ) (f : ℕ → Set α)
    (hs_fin : s.Finite) (hf_fin : ∀ i ∈ I, (f i).Finite)
    (hdisj_s : ∀ i ∈ I, Disjoint s (f i))
    (hdisj_f : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    Set.ncard (s ∪ ⋃ i ∈ I, f i) = Set.ncard s + ∑ i ∈ I, Set.ncard (f i) := by
  have hbi_fin : (⋃ i ∈ I, f i).Finite := I.finite_toSet.biUnion fun i hi => hf_fin i hi
  have hdisj_top : Disjoint s (⋃ i ∈ I, f i) := by
    rw [Set.disjoint_iUnion₂_right]
    exact fun i hi => hdisj_s i hi
  rw [Set.ncard_union_eq hdisj_top hs_fin hbi_fin]
  congr 1
  clear hs_fin hdisj_s hdisj_top hbi_fin
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
      have ha_fin : (f a).Finite := hf_fin a (Finset.mem_insert_self a I)
      have hI_fin : ∀ i ∈ I, (f i).Finite := fun i hi => hf_fin i (Finset.mem_insert_of_mem hi)
      have hbi_fin : (⋃ i ∈ I, f i).Finite := I.finite_toSet.biUnion fun i hi => hI_fin i hi
      have hdisj_a : Disjoint (f a) (⋃ i ∈ I, f i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj_f a (Finset.mem_insert_self a I) i (Finset.mem_insert_of_mem hi)
          (fun heq => ha (heq ▸ hi))
      have hbi_eq : (⋃ i ∈ insert a I, f i) = f a ∪ ⋃ i ∈ I, f i := by
        ext x; simp
      rw [hbi_eq, Set.ncard_union_eq hdisj_a ha_fin hbi_fin,
        Finset.sum_insert ha, ih hI_fin (fun i hi j hj hij =>
          hdisj_f i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma twin_support_mem_tail_iff {V : Type*} {G : SimpleGraph V} {u v t : V}
    (w : G.Walk u v) (htu : t ≠ u) : t ∈ w.support.tail ↔ t ∈ w.support := by
  have h : u :: w.support.tail = w.support := SimpleGraph.Walk.cons_tail_support w
  rw [← h, List.mem_cons]
  simp [htu]

private def C0 {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] (u v : Fin b) : ℕ :=
  dfsCount (fun x y => decide ((twinGraph B 0).Adj x y)) b (1 <<< u.1)
    ⟨u.1, by omega⟩ ⟨v.1, by omega⟩

private def C1 {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] (u v : Fin b) : ℕ :=
  dfsCountMust (fun x y => decide ((twinGraph B 1).Adj x y)) ⟨b, by omega⟩ (b + 1) (1 <<< u.1)
    ⟨u.1, by omega⟩ ⟨v.1, by omega⟩

private def D0 {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] (u : Fin b) : ℕ :=
  dfsCount (fun x y => decide ((twinGraph B 1).Adj x y)) (b + 1) (1 <<< u.1)
    ⟨u.1, by omega⟩ ⟨b, by omega⟩

private def D1 {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] (u : Fin b) : ℕ :=
  dfsCountMust (fun x y => decide ((twinGraph B 2).Adj x y)) ⟨b + 1, by omega⟩ (b + 2) (1 <<< u.1)
    ⟨u.1, by omega⟩ ⟨b, by omega⟩

private def E0 {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj] : ℕ :=
  dfsCount (fun x y => decide ((twinGraph B 2).Adj x y)) (b + 2) (1 <<< b)
    ⟨b, by omega⟩ ⟨b + 1, by omega⟩

private def addEmb (b : ℕ) : ℕ ↪ ℕ :=
  ⟨fun i => b + i, fun _ _ h => Nat.add_left_cancel h⟩

@[simp]
private lemma addEmb_apply (b i : ℕ) : addEmb b i = b + i := rfl

private lemma twin_path_lt_lt {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj]
    (hb : 2 ≤ b) (a : ℕ) (u v : Fin (b + a)) (hu : u.1 < b) (hv : v.1 < b) :
    Set.ncard (pathSet (twinGraph B a) u v) =
      C0 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ + a * C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  let I : Finset ℕ := (Finset.range a).map (addEmb b)
  let S0 : Set ((twinGraph B a).Walk u v) :=
    {w | w.IsPath ∧ ∀ z ∈ w.support, z.1 < b}
  let St : ℕ → Set ((twinGraph B a).Walk u v) := fun t =>
    {w | w.IsPath ∧ ∃ htb : t < b + a, ⟨t, htb⟩ ∈ w.support.tail}
  have hunion : pathSet (twinGraph B a) u v = S0 ∪ ⋃ t ∈ I, St t := by
    ext w
    simp only [pathSet, S0, St, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred, I,
      Finset.mem_map, Finset.mem_range, addEmb_apply]
    constructor
    · intro hw
      by_cases hall : ∀ z ∈ w.support, z.1 < b
      · exact Or.inl ⟨hw, hall⟩
      · right
        push Not at hall
        rcases hall with ⟨t, ht_mem, ht_ge⟩
        have htu : t ≠ u := fun heq => by subst heq; omega
        have htb : t.1 < b + a := t.2
        refine ⟨t.1, ⟨t.1 - b, by omega, by omega⟩, hw, htb, ?_⟩
        rw [twin_support_mem_tail_iff w htu]
        simpa using ht_mem
    · rintro (⟨hw, _⟩ | ⟨t, _, hw, _⟩) <;> exact hw
  have hS0_fin : S0.Finite := (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hSt_fin : ∀ t ∈ I, (St t).Finite := fun t _ =>
    (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hdisj_s : ∀ t ∈ I, Disjoint S0 (St t) := by
    intro t ht
    simp only [I, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨i, hi, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨_, hall⟩ ⟨_, htb, hmem⟩
    have := hall ⟨b + i, htb⟩ (List.mem_of_mem_tail hmem)
    dsimp at this
    omega
  have hdisj_f : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (St t₁) (St t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [I, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, hi₁, rfl⟩
    rcases ht₂ with ⟨i₂, hi₂, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨hw, h1, hmem1⟩ ⟨_, h2, hmem2⟩
    have h1v : (⟨b + i₁, h1⟩ : Fin (b + a)) ≠ v := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    have h2v : (⟨b + i₂, h2⟩ : Fin (b + a)) ≠ v := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    have heq := twin_at_most_one_internal B hb w hw ⟨b + i₁, h1⟩ ⟨b + i₂, h2⟩
      hmem1 h1v (by simp) hmem2 h2v (by simp)
    exact hne (congrArg Fin.val heq)
  rw [hunion, ncard_union_disjoint_finite S0 I St hS0_fin hSt_fin hdisj_s hdisj_f]
  have hC0 : Set.ncard S0 = C0 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    have hS0' : S0 = {w : (twinGraph B a).Walk u v |
        w.IsPath ∧ (∀ z ∈ w.support, z.1 < b) ∧ True} := by
      ext w; simp [S0]
    have hT0 : pathSet (twinGraph B 0) ⟨u.1, hu⟩ ⟨v.1, hv⟩ =
        {w' : (twinGraph B 0).Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩ |
          w'.IsPath ∧ (∀ z ∈ w'.support, True) ∧ True} := by
      ext w'; simp [pathSet]
    rw [hS0', localIsoWalk_ncard_eq
      (fun z : Fin (b + a) => z.1 < b) (fun _ : Fin (b + 0) => True)
      (fun z => if hz : z.1 < b then ⟨z.1, hz⟩ else ⟨0, by omega⟩)
      (fun y => ⟨y.1, by omega⟩)
      (fun _ _ => trivial)
      (fun y _ => y.2)
      (fun z hz => by ext; simp [hz])
      (fun y _ => by ext; simp)
      (fun x y hx hy hadj => by
        dsimp
        rw [dif_pos hx, dif_pos hy, twinGraph_adj_iff_lt_lt B 0 hx hy]
        exact (twinGraph_adj_iff_lt_lt B a hx hy).mp hadj)
      (fun x' y' _ _ hadj => by
        dsimp
        rw [twinGraph_adj_iff_lt_lt B a x'.2 y'.2]
        exact (twinGraph_adj_iff_lt_lt B 0 x'.2 y'.2).mp hadj)
      u v hu hv ⟨u.1, hu⟩ ⟨v.1, hv⟩ (by ext; simp [hu]) (by ext; simp [hv])
      (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]
    rw [← hT0, pathSet]
    exact ncard_isPath_eq_dfsCount (twinGraph B 0) ⟨u.1, hu⟩ ⟨v.1, hv⟩
  have hCt : ∀ t ∈ I, Set.ncard (St t) = C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    intro t ht
    simp only [I, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨i, hi, rfl⟩
    let t0 : Fin (b + a) := ⟨b + i, by omega⟩
    let m1 : Fin (b + 1) := ⟨b, by omega⟩
    let toF : Fin (b + a) → Fin (b + 1) :=
      fun z => if hz : z.1 < b then ⟨z.1, by omega⟩ else m1
    let invF : Fin (b + 1) → Fin (b + a) :=
      fun y => if hy : y.1 < b then ⟨y.1, by omega⟩ else t0
    have hP1 : St (b + i) = {w : (twinGraph B a).Walk u v |
        w.IsPath ∧ (∀ z ∈ w.support, z.1 < b ∨ z = t0) ∧ t0 ∈ w.support.tail} := by
      ext w
      simp only [St, Set.mem_ofPred, t0]
      constructor
      · rintro ⟨hw, htb, hmem⟩
        refine ⟨hw, ?_, hmem⟩
        intro z hz
        by_cases hzb : z.1 < b
        · exact Or.inl hzb
        · right
          have hzt : z = ⟨b + i, htb⟩ := by
            have hzu : z ≠ u := fun heq => by subst heq; omega
            have hzv : z ≠ v := fun heq => by subst heq; omega
            have hz_tail : z ∈ w.support.tail := (twin_support_mem_tail_iff w hzu).mpr hz
            exact twin_at_most_one_internal B hb w hw z ⟨b + i, htb⟩
              hz_tail hzv (by omega) hmem (fun heq => by
                have := congrArg Fin.val heq; simp at this; omega) (by simp)
          exact hzt
      · rintro ⟨hw, _, hmem⟩
        exact ⟨hw, by omega, hmem⟩
    have hP2 : {w' : (twinGraph B 1).Walk ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ |
          w'.IsPath ∧ m1 ∈ w'.support.tail} =
        {w' : (twinGraph B 1).Walk ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ |
          w'.IsPath ∧ (∀ z ∈ w'.support, True) ∧ m1 ∈ w'.support.tail} := by
      ext w'; simp
    rw [hP1, localIsoWalk_ncard_eq
      (fun z : Fin (b + a) => z.1 < b ∨ z = t0) (fun _ : Fin (b + 1) => True)
      toF invF
      (fun _ _ => trivial)
      (fun y _ => by
        dsimp [invF]
        split_ifs with hy
        · exact Or.inl hy
        · exact Or.inr rfl)
      (fun z hz => by
        dsimp [toF, invF]
        rcases hz with hzb | hzt
        · rw [dif_pos hzb, dif_pos (by simpa using hzb)]
        · rw [hzt]
          have hn : ¬ t0.1 < b := by simp [t0]
          rw [dif_neg hn, dif_neg (by simp [m1])])
      (fun y _ => by
        dsimp [toF, invF]
        by_cases hy : y.1 < b
        · rw [dif_pos hy, dif_pos (by simpa using hy)]
        · have hyb : y.1 = b := by omega
          have hn : ¬ t0.1 < b := by simp [t0]
          rw [dif_neg hy, dif_neg hn]
          exact Fin.ext (by simp [m1, hyb]))
      (fun x y hx hy hadj => by
        dsimp [toF]
        rcases hx with hxb | hxt <;> rcases hy with hyb | hyt
        · simp only [hxb, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B 1 (by simp [hxb]) (by simp [hyb])]
          exact (twinGraph_adj_iff_lt_lt B a hxb hyb).mp hadj
        · rw [hyt] at hadj ⊢
          have hn : ¬ t0.1 < b := by simp [t0]
          simp only [hxb, hn, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_ge B 1 (by simp [hxb]) (by simp [m1])]
          exact (twinGraph_adj_iff_lt_ge B a hxb (by simp [t0])).mp hadj
        · rw [hxt] at hadj ⊢
          have hn : ¬ t0.1 < b := by simp [t0]
          simp only [hn, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_ge_lt B 1 (by simp [m1]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a (by simp [t0]) hyb).mp hadj
        · rw [hxt, hyt] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a (by simp [t0]) (by simp [t0]) hadj))
      (fun x' y' _ _ hadj => by
        dsimp [invF]
        by_cases hx' : x'.1 < b <;> by_cases hy' : y'.1 < b
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B a (by simp [hx']) (by simp [hy'])]
          exact (twinGraph_adj_iff_lt_lt B 1 hx' hy').mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) (by simp [t0])]
          exact (twinGraph_adj_iff_lt_ge B 1 hx' (by omega)).mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_ge_lt B a (by simp [t0]) (by simp [hy'])]
          exact (twinGraph_adj_iff_ge_lt B 1 (by omega) hy').mp hadj
        · exact False.elim (twinGraph_not_adj_ge_ge B 1 (by omega) (by omega) hadj))
      u v (Or.inl hu) (Or.inl hv) ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
      (by dsimp [toF]; simp [hu]) (by dsimp [toF]; simp [hv])
      (fun w => t0 ∈ w.support.tail) (fun w' => m1 ∈ w'.support.tail)
      (fun w => by
        have htu : t0 ≠ u := fun heq => by have := congrArg Fin.val heq; simp [t0] at this; omega
        have hmu : m1 ≠ ⟨u.1, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; simp [m1] at this; omega
        rw [twin_support_mem_tail_iff w.1 htu, twin_support_mem_tail_iff _ hmu,
          localIsoWalkEquiv_support, List.mem_map]
        constructor
        · intro ht0
          refine ⟨t0, ht0, ?_⟩
          dsimp [toF]; simp [t0]
        · rintro ⟨z, hz, hz_eq⟩
          by_cases hzb : z.1 < b
          · dsimp [toF] at hz_eq
            rw [dif_pos hzb] at hz_eq
            have := congrArg Fin.val hz_eq
            simp [m1] at this
            omega
          · rcases w.2.2 z hz with hzb' | rfl
            · exact False.elim (hzb hzb')
            · exact hz)]
    rw [← hP2]
    exact ncard_isPath_must_eq_dfsCountMust (twinGraph B 1) m1 ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
  rw [hC0, Finset.sum_congr rfl hCt, Finset.sum_const, smul_eq_mul]
  have hcard : I.card = a := by simp [I]
  rw [hcard]

private lemma twin_path_lt_ge {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj]
    (hb : 2 ≤ b) (a : ℕ) (u v : Fin (b + a)) (hu : u.1 < b) (hv : b ≤ v.1) :
    Set.ncard (pathSet (twinGraph B a) u v) =
      D0 B ⟨u.1, hu⟩ + (a - 1) * D1 B ⟨u.1, hu⟩ := by
  have ha1 : 1 ≤ a := by omega
  let I : Finset ℕ := ((Finset.range a).map (addEmb b)).erase v.1
  let S0 : Set ((twinGraph B a).Walk u v) :=
    {w | w.IsPath ∧ ∀ z ∈ w.support, z.1 < b ∨ z = v}
  let St : ℕ → Set ((twinGraph B a).Walk u v) := fun t =>
    {w | w.IsPath ∧ ∃ htb : t < b + a, ⟨t, htb⟩ ∈ w.support.tail}
  have hunion : pathSet (twinGraph B a) u v = S0 ∪ ⋃ t ∈ I, St t := by
    ext w
    simp only [pathSet, S0, St, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred, I,
      Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply]
    constructor
    · intro hw
      by_cases hall : ∀ z ∈ w.support, z.1 < b ∨ z = v
      · exact Or.inl ⟨hw, hall⟩
      · right
        push Not at hall
        rcases hall with ⟨t, ht_mem, ht_ge, htv⟩
        have htu : t ≠ u := fun heq => by subst heq; omega
        have htv_val : t.1 ≠ v.1 := Fin.val_ne_of_ne htv
        have htb : t.1 < b + a := t.2
        refine ⟨t.1, ⟨htv_val, t.1 - b, by omega, by omega⟩, hw, htb, ?_⟩
        rw [twin_support_mem_tail_iff w htu]
        simpa using ht_mem
    · rintro (⟨hw, _⟩ | ⟨t, _, hw, _⟩) <;> exact hw
  have hS0_fin : S0.Finite := (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hSt_fin : ∀ t ∈ I, (St t).Finite := fun t _ =>
    (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hdisj_s : ∀ t ∈ I, Disjoint S0 (St t) := by
    intro t ht
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨htv, i, hi, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨_, hall⟩ ⟨_, htb, hmem⟩
    rcases hall ⟨b + i, htb⟩ (List.mem_of_mem_tail hmem) with hlt | heq
    · dsimp at hlt; omega
    · exact htv (congrArg Fin.val heq)
  have hdisj_f : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (St t₁) (St t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht₁ ht₂
    rcases ht₁ with ⟨h1v_val, i₁, hi₁, rfl⟩
    rcases ht₂ with ⟨h2v_val, i₂, hi₂, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨hw, h1, hmem1⟩ ⟨_, h2, hmem2⟩
    have h1v : (⟨b + i₁, h1⟩ : Fin (b + a)) ≠ v := fun heq => h1v_val (congrArg Fin.val heq)
    have h2v : (⟨b + i₂, h2⟩ : Fin (b + a)) ≠ v := fun heq => h2v_val (congrArg Fin.val heq)
    have heq := twin_at_most_one_internal B hb w hw ⟨b + i₁, h1⟩ ⟨b + i₂, h2⟩
      hmem1 h1v (by simp) hmem2 h2v (by simp)
    exact hne (congrArg Fin.val heq)
  rw [hunion, ncard_union_disjoint_finite S0 I St hS0_fin hSt_fin hdisj_s hdisj_f]
  let m1 : Fin (b + 1) := ⟨b, by omega⟩
  have hD0 : Set.ncard S0 = D0 B ⟨u.1, hu⟩ := by
    let toF : Fin (b + a) → Fin (b + 1) :=
      fun z => if hz : z.1 < b then ⟨z.1, by omega⟩ else m1
    let invF : Fin (b + 1) → Fin (b + a) :=
      fun y => if hy : y.1 < b then ⟨y.1, by omega⟩ else v
    have hS0' : S0 = {w : (twinGraph B a).Walk u v |
        w.IsPath ∧ (∀ z ∈ w.support, z.1 < b ∨ z = v) ∧ True} := by
      ext w; simp [S0]
    have hT0 : pathSet (twinGraph B 1) ⟨u.1, by omega⟩ m1 =
        {w' : (twinGraph B 1).Walk ⟨u.1, by omega⟩ m1 |
          w'.IsPath ∧ (∀ z ∈ w'.support, True) ∧ True} := by
      ext w'; simp [pathSet]
    rw [hS0', localIsoWalk_ncard_eq
      (fun z : Fin (b + a) => z.1 < b ∨ z = v) (fun _ : Fin (b + 1) => True)
      toF invF
      (fun _ _ => trivial)
      (fun y _ => by
        dsimp [invF]
        split_ifs with hy
        · exact Or.inl hy
        · exact Or.inr rfl)
      (fun z hz => by
        dsimp [toF, invF]
        rcases hz with hzb | hzv
        · rw [dif_pos hzb, dif_pos (by simpa using hzb)]
        · rw [hzv]
          have hn : ¬ v.1 < b := by omega
          rw [dif_neg hn, dif_neg (by simp [m1])])
      (fun y _ => by
        dsimp [toF, invF]
        by_cases hy : y.1 < b
        · rw [dif_pos hy, dif_pos (by simpa using hy)]
        · have hn : ¬ v.1 < b := by omega
          have hyb : y.1 = b := by omega
          rw [dif_neg hy, dif_neg hn]
          exact Fin.ext (by simp [m1, hyb]))
      (fun x y hx hy hadj => by
        dsimp [toF]
        rcases hx with hxb | hxv <;> rcases hy with hyb | hyv
        · simp only [hxb, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B 1 (by simp [hxb]) (by simp [hyb])]
          exact (twinGraph_adj_iff_lt_lt B a hxb hyb).mp hadj
        · rw [hyv] at hadj ⊢
          have hn : ¬ v.1 < b := by omega
          simp only [hxb, hn, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_ge B 1 (by simp [hxb]) (by simp [m1])]
          exact (twinGraph_adj_iff_lt_ge B a hxb hv).mp hadj
        · rw [hxv] at hadj ⊢
          have hn : ¬ v.1 < b := by omega
          simp only [hn, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_ge_lt B 1 (by simp [m1]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a hv hyb).mp hadj
        · rw [hxv, hyv] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hv hv hadj))
      (fun x' y' _ _ hadj => by
        dsimp [invF]
        by_cases hx' : x'.1 < b <;> by_cases hy' : y'.1 < b
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B a (by simp [hx']) (by simp [hy'])]
          exact (twinGraph_adj_iff_lt_lt B 1 hx' hy').mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) hv]
          exact (twinGraph_adj_iff_lt_ge B 1 hx' (by omega)).mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_ge_lt B a hv (by simp [hy'])]
          exact (twinGraph_adj_iff_ge_lt B 1 (by omega) hy').mp hadj
        · exact False.elim (twinGraph_not_adj_ge_ge B 1 (by omega) (by omega) hadj))
      u v (Or.inl hu) (Or.inr rfl) ⟨u.1, by omega⟩ m1
      (by dsimp [toF]; simp [hu])
      (by dsimp [toF]; rw [dif_neg (by omega)])
      (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]
    rw [← hT0, pathSet]
    exact ncard_isPath_eq_dfsCount (twinGraph B 1) ⟨u.1, by omega⟩ m1
  have hDt : ∀ t ∈ I, Set.ncard (St t) = D1 B ⟨u.1, hu⟩ := by
    intro t ht
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨htv_val, i, hi, rfl⟩
    let t0 : Fin (b + a) := ⟨b + i, by omega⟩
    let m0 : Fin (b + 2) := ⟨b, by omega⟩
    let m1 : Fin (b + 2) := ⟨b + 1, by omega⟩
    have ht0v : t0 ≠ v := fun heq => htv_val (congrArg Fin.val heq)
    let toF : Fin (b + a) → Fin (b + 2) :=
      fun z => if hz : z.1 < b then ⟨z.1, by omega⟩ else if z = v then m0 else m1
    let invF : Fin (b + 2) → Fin (b + a) :=
      fun y => if hy : y.1 < b then ⟨y.1, by omega⟩ else if y.1 = b then v else t0
    have hP1 : St (b + i) = {w : (twinGraph B a).Walk u v |
        w.IsPath ∧ (∀ z ∈ w.support, z.1 < b ∨ z = v ∨ z = t0) ∧ t0 ∈ w.support.tail} := by
      ext w
      simp only [St, Set.mem_ofPred, t0]
      constructor
      · rintro ⟨hw, htb, hmem⟩
        refine ⟨hw, ?_, hmem⟩
        intro z hz
        by_cases hzb : z.1 < b
        · exact Or.inl hzb
        · by_cases hzv : z = v
          · exact Or.inr (Or.inl hzv)
          · right; right
            have hzu : z ≠ u := fun heq => by subst heq; omega
            have hz_tail : z ∈ w.support.tail := (twin_support_mem_tail_iff w hzu).mpr hz
            exact twin_at_most_one_internal B hb w hw z ⟨b + i, htb⟩
              hz_tail hzv (by omega) hmem ht0v (by simp)
      · rintro ⟨hw, _, hmem⟩
        exact ⟨hw, by omega, hmem⟩
    have hP2 : {w' : (twinGraph B 2).Walk ⟨u.1, by omega⟩ m0 |
          w'.IsPath ∧ m1 ∈ w'.support.tail} =
        {w' : (twinGraph B 2).Walk ⟨u.1, by omega⟩ m0 |
          w'.IsPath ∧ (∀ z ∈ w'.support, True) ∧ m1 ∈ w'.support.tail} := by
      ext w'; simp
    rw [hP1, localIsoWalk_ncard_eq
      (fun z : Fin (b + a) => z.1 < b ∨ z = v ∨ z = t0) (fun _ : Fin (b + 2) => True)
      toF invF
      (fun _ _ => trivial)
      (fun y _ => by
        dsimp [invF]
        split_ifs with hy hyb
        · exact Or.inl hy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun z hz => by
        dsimp [toF, invF]
        rcases hz with hzb | hzv | hzt
        · rw [dif_pos hzb, dif_pos (by simpa using hzb)]
        · rw [hzv]
          have hn : ¬ v.1 < b := by omega
          rw [dif_neg hn, if_pos rfl, dif_neg (by simp [m0]), if_pos rfl]
        · rw [hzt]
          have hn : ¬ t0.1 < b := by simp [t0]
          rw [dif_neg hn, if_neg ht0v, dif_neg (by simp [m1]), if_neg (by simp [m1])])
      (fun y _ => by
        dsimp [toF, invF]
        by_cases hy : y.1 < b
        · rw [dif_pos hy, dif_pos (by simpa using hy)]
        · by_cases hyb : y.1 = b
          · have hn : ¬ v.1 < b := by omega
            rw [dif_neg hy, if_pos hyb, dif_neg hn, if_pos rfl]
            exact Fin.ext (by simp [m0, hyb])
          · have hn : ¬ t0.1 < b := by simp [t0]
            have hyb1 : y.1 = b + 1 := by omega
            rw [dif_neg hy, if_neg hyb, dif_neg hn, if_neg ht0v]
            exact Fin.ext (by simp [m1, hyb1]))
      (fun x y hx hy hadj => by
        dsimp [toF]
        have hnv : ¬ v.1 < b := by omega
        have hnt0 : ¬ t0.1 < b := by simp [t0]
        rcases hx with hxb | hxv | hxt <;> rcases hy with hyb | hyv | hyt
        · simp only [hxb, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B 2 (by simp [hxb]) (by simp [hyb])]
          exact (twinGraph_adj_iff_lt_lt B a hxb hyb).mp hadj
        · rw [hyv] at hadj ⊢
          simp only [hxb, hnv, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_lt_ge B 2 (by simp [hxb]) (by simp [m0])]
          exact (twinGraph_adj_iff_lt_ge B a hxb hv).mp hadj
        · rw [hyt] at hadj ⊢
          simp only [hxb, hnt0, ht0v, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_lt_ge B 2 (by simp [hxb]) (by simp [m1])]
          exact (twinGraph_adj_iff_lt_ge B a hxb (by simp [t0])).mp hadj
        · rw [hxv] at hadj ⊢
          simp only [hnv, hyb, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_ge_lt B 2 (by simp [m0]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a hv hyb).mp hadj
        · rw [hxv, hyv] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hv hv hadj)
        · rw [hxv, hyt] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hv (by simp [t0]) hadj)
        · rw [hxt] at hadj ⊢
          simp only [hnt0, ht0v, hyb, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_ge_lt B 2 (by simp [m1]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a (by simp [t0]) hyb).mp hadj
        · rw [hxt, hyv] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a (by simp [t0]) hv hadj)
        · rw [hxt, hyt] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a (by simp [t0]) (by simp [t0]) hadj))
      (fun x' y' _ _ hadj => by
        dsimp [invF]
        by_cases hx' : x'.1 < b <;> by_cases hy' : y'.1 < b
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B a (by simp [hx']) (by simp [hy'])]
          exact (twinGraph_adj_iff_lt_lt B 2 hx' hy').mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          split_ifs
          · rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) hv]
            exact (twinGraph_adj_iff_lt_ge B 2 hx' (by omega)).mp hadj
          · rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) (by simp [t0])]
            exact (twinGraph_adj_iff_lt_ge B 2 hx' (by omega)).mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          split_ifs
          · rw [twinGraph_adj_iff_ge_lt B a hv (by simp [hy'])]
            exact (twinGraph_adj_iff_ge_lt B 2 (by omega) hy').mp hadj
          · rw [twinGraph_adj_iff_ge_lt B a (by simp [t0]) (by simp [hy'])]
            exact (twinGraph_adj_iff_ge_lt B 2 (by omega) hy').mp hadj
        · exact False.elim (twinGraph_not_adj_ge_ge B 2 (by omega) (by omega) hadj))
      u v (Or.inl hu) (Or.inr (Or.inl rfl)) ⟨u.1, by omega⟩ m0
      (by dsimp [toF]; simp [hu])
      (by dsimp [toF]; rw [dif_neg (by omega), if_pos rfl])
      (fun w => t0 ∈ w.support.tail) (fun w' => m1 ∈ w'.support.tail)
      (fun w => by
        have htu : t0 ≠ u := fun heq => by have := congrArg Fin.val heq; simp [t0] at this; omega
        have hmu : m1 ≠ ⟨u.1, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; simp [m1] at this; omega
        rw [twin_support_mem_tail_iff w.1 htu, twin_support_mem_tail_iff _ hmu,
          localIsoWalkEquiv_support, List.mem_map]
        constructor
        · intro ht0
          refine ⟨t0, ht0, ?_⟩
          have hn : ¬ t0.1 < b := by simp [t0]
          dsimp [toF]; simp [hn, ht0v]
        · rintro ⟨z, hz, hz_eq⟩
          by_cases hzb : z.1 < b
          · dsimp [toF] at hz_eq
            rw [dif_pos hzb] at hz_eq
            have := congrArg Fin.val hz_eq
            simp [m1] at this
            omega
          · rcases w.2.2 z hz with hzb' | hzv | hzt
            · exact False.elim (hzb hzb')
            · rw [hzv] at hz_eq
              dsimp [toF] at hz_eq
              have hnv : ¬ v.1 < b := by omega
              rw [dif_neg hnv, if_pos rfl] at hz_eq
              have := congrArg Fin.val hz_eq
              simp [m0, m1] at this
            · exact hzt ▸ hz)]
    rw [← hP2]
    exact ncard_isPath_must_eq_dfsCountMust (twinGraph B 2) m1 ⟨u.1, by omega⟩ m0
  rw [hD0, Finset.sum_congr rfl hDt, Finset.sum_const, smul_eq_mul]
  have hmemv : v.1 ∈ (Finset.range a).map (addEmb b) := by
    simp only [Finset.mem_map, Finset.mem_range, addEmb_apply]
    exact ⟨v.1 - b, by omega, by omega⟩
  have hcard : I.card = a - 1 := by
    dsimp [I]
    rw [Finset.card_erase_of_mem hmemv, Finset.card_map, Finset.card_range]
  rw [hcard]

private lemma exists_adj_target_of_ne {V : Type*} {G : SimpleGraph V} :
    ∀ {z v : V} (q : G.Walk z v), z ≠ v → ∃ p ∈ q.support, G.Adj p v
  | _, _, .nil, hzv => False.elim (hzv rfl)
  | z, v, @SimpleGraph.Walk.cons _ _ _ y _ hzy q', _ => by
      by_cases hyv : y = v
      · subst hyv; exact ⟨z, by simp, hzy⟩
      · obtain ⟨p, hp, hadj⟩ := exists_adj_target_of_ne q' hyv
        exact ⟨p, by simp [hp], hadj⟩

private lemma twin_e1_eq_two {b a : ℕ} (B : SimpleGraph (Fin b)) (hb : 2 ≤ b)
    (u v t : Fin (b + a)) (hu : b ≤ u.1) (hv : b ≤ v.1) (ht : b ≤ t.1)
    (huv : u ≠ v) (htu : t ≠ u) (htv : t ≠ v) :
    Set.ncard {w : (twinGraph B a).Walk u v | w.IsPath ∧ t ∈ w.support.tail} = 2 := by
  let x0 : Fin (b + a) := ⟨0, by omega⟩
  let x1 : Fin (b + a) := ⟨1, by omega⟩
  have hx0_lt : x0.1 < 2 := by simp [x0]
  have hx1_lt : x1.1 < 2 := by simp [x1]
  have hx0b : x0.1 < b := by omega
  have hx1b : x1.1 < b := by omega
  have hux0 : (twinGraph B a).Adj u x0 := (twinGraph_adj_iff_ge_lt B a hu hx0b).mpr hx0_lt
  have hx0t : (twinGraph B a).Adj x0 t := (twinGraph_adj_iff_lt_ge B a hx0b ht).mpr hx0_lt
  have htx1 : (twinGraph B a).Adj t x1 := (twinGraph_adj_iff_ge_lt B a ht hx1b).mpr hx1_lt
  have hx1v : (twinGraph B a).Adj x1 v := (twinGraph_adj_iff_lt_ge B a hx1b hv).mpr hx1_lt
  have hux1 : (twinGraph B a).Adj u x1 := (twinGraph_adj_iff_ge_lt B a hu hx1b).mpr hx1_lt
  have hx1t : (twinGraph B a).Adj x1 t := (twinGraph_adj_iff_lt_ge B a hx1b ht).mpr hx1_lt
  have htx0 : (twinGraph B a).Adj t x0 := (twinGraph_adj_iff_ge_lt B a ht hx0b).mpr hx0_lt
  have hx0v : (twinGraph B a).Adj x0 v := (twinGraph_adj_iff_lt_ge B a hx0b hv).mpr hx0_lt
  let w01 : (twinGraph B a).Walk u v :=
    .cons hux0 (.cons hx0t (.cons htx1 (.cons hx1v .nil)))
  let w10 : (twinGraph B a).Walk u v :=
    .cons hux1 (.cons hx1t (.cons htx0 (.cons hx0v .nil)))
  have hw01_path : w01.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [w01, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> have hval := congrArg Fin.val h <;>
        (try simp only [x0, x1] at hval) <;> omega
  have hw10_path : w10.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [w10, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> have hval := congrArg Fin.val h <;>
        (try simp only [x0, x1] at hval) <;> omega
  have hset : {w : (twinGraph B a).Walk u v | w.IsPath ∧ t ∈ w.support.tail} = {w01, w10} := by
    ext w
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, htw⟩
      cases w with
      | nil => exact False.elim (huv rfl)
      | @cons _ y1 _ h1 w1 =>
          have hy1_2 : y1.1 < 2 := twinGraph_adj_lt2_of_ge B a hu h1
          have hy1v : y1 ≠ v := fun heq => by subst heq; omega
          have hw1 : w1.IsPath := SimpleGraph.Walk.IsPath.of_cons hw
          cases w1 with
          | nil => exact False.elim (hy1v rfl)
          | @cons _ y2 _ h2 w2 =>
              have hy2t : y2 = t := by
                by_contra hne
                rw [SimpleGraph.Walk.support_cons, List.tail_cons,
                  SimpleGraph.Walk.support_cons, List.mem_cons] at htw
                rcases htw with h_eq | htw'
                · subst h_eq; omega
                · rw [← SimpleGraph.Walk.cons_tail_support w2, List.mem_cons] at htw'
                  rcases htw' with h_eq2 | htw2
                  · exact hne h_eq2.symm
                  · have hw2 : w2.IsPath := SimpleGraph.Walk.IsPath.of_cons hw1
                    obtain ⟨p, s, hp, hs, hps, hp2, hs2⟩ :=
                      two_lt2_of_internal_twin w2 hw2 t htw2 htv ht
                    have hnd := hw.support_nodup
                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                    have hnd1 := (List.nodup_cons.mp hnd.2).1
                    have hy1p : y1 ≠ p := fun heq => by subst heq; exact hnd1 (by simp [hp])
                    have hy1s : y1 ≠ s := fun heq => by subst heq; exact hnd1 (by simp [hs])
                    exact three_lt2_false hy1p hy1s hps hy1_2 hp2 hs2
              subst hy2t
              have hw2 : w2.IsPath := SimpleGraph.Walk.IsPath.of_cons hw1
              cases w2 with
              | nil => exact False.elim (htv rfl)
              | @cons _ y3 _ h3 w3 =>
                  have hy3_2 : y3.1 < 2 := twinGraph_adj_lt2_of_ge B a ht h3
                  have hy3v : y3 ≠ v := fun heq => by subst heq; omega
                  have hw3 : w3.IsPath := SimpleGraph.Walk.IsPath.of_cons hw2
                  have hy13 : y1 ≠ y3 := by
                    have hnd := hw1.support_nodup
                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                    intro heq; subst heq; exact hnd.1 (by simp)
                  cases w3 with
                  | nil => exact False.elim (hy3v rfl)
                  | @cons _ y4 _ h4 w4 =>
                      have hw4 : w4.IsPath := SimpleGraph.Walk.IsPath.of_cons hw3
                      have hy4v : y4 = v := by
                        by_contra hne
                        obtain ⟨p, hp, hadj⟩ := exists_adj_target_of_ne w4 hne
                        have hp2 : p.1 < 2 := twinGraph_adj_lt2_of_ge B a hv hadj.symm
                        have hy1p : y1 ≠ p := by
                          intro heq; subst heq
                          have hnd := hw1.support_nodup
                          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                          exact hnd.1 (by simp [hp])
                        have hy3p : y3 ≠ p := by
                          intro heq; subst heq
                          have hnd := hw3.support_nodup
                          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                          exact hnd.1 (by simp [hp])
                        exact three_lt2_false hy13 hy1p hy3p hy1_2 hy3_2 hp2
                      subst hy4v
                      have hw4nil : w4 = .nil := by
                        cases w4 with
                        | nil => rfl
                        | cons _ _ => exact False.elim (by cases (SimpleGraph.Walk.isPath_iff_nil.mp hw4))
                      subst hw4nil
                      have hy1_cases : y1 = x0 ∨ y1 = x1 := by
                        rcases (by omega : y1.1 = 0 ∨ y1.1 = 1) with h0 | h1
                        · left; exact Fin.ext (by simp [x0, h0])
                        · right; exact Fin.ext (by simp [x1, h1])
                      have hy3_cases : y3 = x0 ∨ y3 = x1 := by
                        rcases (by omega : y3.1 = 0 ∨ y3.1 = 1) with h0 | h1
                        · left; exact Fin.ext (by simp [x0, h0])
                        · right; exact Fin.ext (by simp [x1, h1])
                      rcases hy1_cases with rfl | rfl <;> rcases hy3_cases with rfl | rfl
                      · exact False.elim (hy13 rfl)
                      · left; apply walk_ext_support; simp [w01]
                      · right; apply walk_ext_support; simp [w10]
                      · exact False.elim (hy13 rfl)
    · rintro (rfl | rfl)
      · exact ⟨hw01_path, by simp [w01]⟩
      · exact ⟨hw10_path, by simp [w10]⟩
  rw [hset]
  refine Set.ncard_pair ?_
  intro h
  have := congrArg SimpleGraph.Walk.support h
  simp [w01, w10, x0, x1] at this

private lemma twin_path_ge_ge {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj]
    (hb : 2 ≤ b) (a : ℕ) (u v : Fin (b + a)) (hu : b ≤ u.1) (hv : b ≤ v.1) (huv : u ≠ v) :
    Set.ncard (pathSet (twinGraph B a) u v) = E0 B + (a - 2) * 2 := by
  have ha2 : 2 ≤ a := by
    have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    omega
  let I : Finset ℕ :=
    (((Finset.range a).map (addEmb b)).erase u.1).erase v.1
  let S0 : Set ((twinGraph B a).Walk u v) :=
    {w | w.IsPath ∧ ∀ z ∈ w.support, z.1 < b ∨ z = u ∨ z = v}
  let St : ℕ → Set ((twinGraph B a).Walk u v) := fun t =>
    {w | w.IsPath ∧ ∃ htb : t < b + a, ⟨t, htb⟩ ∈ w.support.tail}
  have hunion : pathSet (twinGraph B a) u v = S0 ∪ ⋃ t ∈ I, St t := by
    ext w
    simp only [pathSet, S0, St, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred, I,
      Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply]
    constructor
    · intro hw
      by_cases hall : ∀ z ∈ w.support, z.1 < b ∨ z = u ∨ z = v
      · exact Or.inl ⟨hw, hall⟩
      · right
        push Not at hall
        rcases hall with ⟨t, ht_mem, ht_ge, htu, htv⟩
        have htu_val : t.1 ≠ u.1 := Fin.val_ne_of_ne htu
        have htv_val : t.1 ≠ v.1 := Fin.val_ne_of_ne htv
        have htb : t.1 < b + a := t.2
        refine ⟨t.1, ⟨htv_val, htu_val, t.1 - b, by omega, by omega⟩, hw, htb, ?_⟩
        rw [twin_support_mem_tail_iff w htu]
        simpa using ht_mem
    · rintro (⟨hw, _⟩ | ⟨t, _, hw, _⟩) <;> exact hw
  have hS0_fin : S0.Finite := (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hSt_fin : ∀ t ∈ I, (St t).Finite := fun t _ =>
    (pathSet_finite (twinGraph B a) u v).subset (fun _ hw => hw.1)
  have hdisj_s : ∀ t ∈ I, Disjoint S0 (St t) := by
    intro t ht
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨htv, htu, i, hi, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨_, hall⟩ ⟨_, htb, hmem⟩
    rcases hall ⟨b + i, htb⟩ (List.mem_of_mem_tail hmem) with hlt | heq | heq
    · dsimp at hlt; omega
    · exact htu (congrArg Fin.val heq)
    · exact htv (congrArg Fin.val heq)
  have hdisj_f : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (St t₁) (St t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht₁ ht₂
    rcases ht₁ with ⟨h1v_val, _, i₁, hi₁, rfl⟩
    rcases ht₂ with ⟨h2v_val, _, i₂, hi₂, rfl⟩
    rw [Set.disjoint_left]
    rintro w ⟨hw, h1, hmem1⟩ ⟨_, h2, hmem2⟩
    have h1v : (⟨b + i₁, h1⟩ : Fin (b + a)) ≠ v := fun heq => h1v_val (congrArg Fin.val heq)
    have h2v : (⟨b + i₂, h2⟩ : Fin (b + a)) ≠ v := fun heq => h2v_val (congrArg Fin.val heq)
    have heq := twin_at_most_one_internal B hb w hw ⟨b + i₁, h1⟩ ⟨b + i₂, h2⟩
      hmem1 h1v (by simp) hmem2 h2v (by simp)
    exact hne (congrArg Fin.val heq)
  rw [hunion, ncard_union_disjoint_finite S0 I St hS0_fin hSt_fin hdisj_s hdisj_f]
  let m0 : Fin (b + 2) := ⟨b, by omega⟩
  let m1 : Fin (b + 2) := ⟨b + 1, by omega⟩
  have hE0 : Set.ncard S0 = E0 B := by
    let toF : Fin (b + a) → Fin (b + 2) :=
      fun z => if hz : z.1 < b then ⟨z.1, by omega⟩ else if z = u then m0 else m1
    let invF : Fin (b + 2) → Fin (b + a) :=
      fun y => if hy : y.1 < b then ⟨y.1, by omega⟩ else if y.1 = b then u else v
    have hS0' : S0 = {w : (twinGraph B a).Walk u v |
        w.IsPath ∧ (∀ z ∈ w.support, z.1 < b ∨ z = u ∨ z = v) ∧ True} := by
      ext w; simp [S0]
    have hT0 : pathSet (twinGraph B 2) m0 m1 =
        {w' : (twinGraph B 2).Walk m0 m1 |
          w'.IsPath ∧ (∀ z ∈ w'.support, True) ∧ True} := by
      ext w'; simp [pathSet]
    have hnu : ¬ u.1 < b := by omega
    have hnv : ¬ v.1 < b := by omega
    rw [hS0', localIsoWalk_ncard_eq
      (fun z : Fin (b + a) => z.1 < b ∨ z = u ∨ z = v) (fun _ : Fin (b + 2) => True)
      toF invF
      (fun _ _ => trivial)
      (fun y _ => by
        dsimp [invF]
        split_ifs with hy hyb
        · exact Or.inl hy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun z hz => by
        dsimp [toF, invF]
        rcases hz with hzb | hzu | hzv
        · rw [dif_pos hzb, dif_pos (by simpa using hzb)]
        · rw [hzu, dif_neg hnu, dif_neg (by simp [m0]), if_pos (by simp [m0])]
        · rw [hzv, dif_neg hnv, if_neg huv.symm, dif_neg (by simp [m1]), if_neg (by simp [m1])])
      (fun y _ => by
        dsimp [toF, invF]
        by_cases hy : y.1 < b
        · rw [dif_pos hy, dif_pos (by simpa using hy)]
        · by_cases hyb : y.1 = b
          · rw [dif_neg hy, if_pos hyb, dif_neg hnu]
            exact Fin.ext (by simp [m0, hyb])
          · have hyb1 : y.1 = b + 1 := by omega
            rw [dif_neg hy, if_neg hyb, dif_neg hnv, if_neg huv.symm]
            exact Fin.ext (by simp [m1, hyb1]))
      (fun x y hx hy hadj => by
        dsimp [toF]
        rcases hx with hxb | hxu | hxv <;> rcases hy with hyb | hyu | hyv
        · simp only [hxb, hyb, ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B 2 (by simp [hxb]) (by simp [hyb])]
          exact (twinGraph_adj_iff_lt_lt B a hxb hyb).mp hadj
        · rw [hyu] at hadj ⊢
          simp only [hxb, hnu, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_lt_ge B 2 (by simp [hxb]) (by simp [m0])]
          exact (twinGraph_adj_iff_lt_ge B a hxb hu).mp hadj
        · rw [hyv] at hadj ⊢
          simp only [hxb, hnv, huv.symm, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_lt_ge B 2 (by simp [hxb]) (by simp [m1])]
          exact (twinGraph_adj_iff_lt_ge B a hxb hv).mp hadj
        · rw [hxu] at hadj ⊢
          simp only [hnu, hyb, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_ge_lt B 2 (by simp [m0]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a hu hyb).mp hadj
        · rw [hxu, hyu] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hu hu hadj)
        · rw [hxu, hyv] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hu hv hadj)
        · rw [hxv] at hadj ⊢
          simp only [hnv, huv.symm, hyb, ↓reduceDIte, ↓reduceIte]
          rw [twinGraph_adj_iff_ge_lt B 2 (by simp [m1]) (by simp [hyb])]
          exact (twinGraph_adj_iff_ge_lt B a hv hyb).mp hadj
        · rw [hxv, hyu] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hv hu hadj)
        · rw [hxv, hyv] at hadj
          exact False.elim (twinGraph_not_adj_ge_ge B a hv hv hadj))
      (fun x' y' _ _ hadj => by
        dsimp [invF]
        by_cases hx' : x'.1 < b <;> by_cases hy' : y'.1 < b
        · simp only [hx', hy', ↓reduceDIte]
          rw [twinGraph_adj_iff_lt_lt B a (by simp [hx']) (by simp [hy'])]
          exact (twinGraph_adj_iff_lt_lt B 2 hx' hy').mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          split_ifs
          · rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) hu]
            exact (twinGraph_adj_iff_lt_ge B 2 hx' (by omega)).mp hadj
          · rw [twinGraph_adj_iff_lt_ge B a (by simp [hx']) hv]
            exact (twinGraph_adj_iff_lt_ge B 2 hx' (by omega)).mp hadj
        · simp only [hx', hy', ↓reduceDIte]
          split_ifs
          · rw [twinGraph_adj_iff_ge_lt B a hu (by simp [hy'])]
            exact (twinGraph_adj_iff_ge_lt B 2 (by omega) hy').mp hadj
          · rw [twinGraph_adj_iff_ge_lt B a hv (by simp [hy'])]
            exact (twinGraph_adj_iff_ge_lt B 2 (by omega) hy').mp hadj
        · exact False.elim (twinGraph_not_adj_ge_ge B 2 (by omega) (by omega) hadj))
      u v (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) m0 m1
      (by dsimp [toF]; simp [hnu]) (by dsimp [toF]; simp [hnv, huv.symm])
      (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]
    rw [← hT0, pathSet]
    exact ncard_isPath_eq_dfsCount (twinGraph B 2) m0 m1
  have hEt : ∀ t ∈ I, Set.ncard (St t) = 2 := by
    intro t ht
    simp only [I, Finset.mem_erase, Finset.mem_map, Finset.mem_range, addEmb_apply] at ht
    rcases ht with ⟨htv_val, htu_val, i, hi, rfl⟩
    let t0 : Fin (b + a) := ⟨b + i, by omega⟩
    have ht0u : t0 ≠ u := fun heq => htu_val (congrArg Fin.val heq)
    have ht0v : t0 ≠ v := fun heq => htv_val (congrArg Fin.val heq)
    have hSt_eq : St (b + i) = {w : (twinGraph B a).Walk u v | w.IsPath ∧ t0 ∈ w.support.tail} := by
      ext w
      simp only [St, Set.mem_ofPred, t0]
      constructor
      · rintro ⟨hw, _, hmem⟩; exact ⟨hw, hmem⟩
      · rintro ⟨hw, hmem⟩; exact ⟨hw, by omega, hmem⟩
    rw [hSt_eq]
    exact twin_e1_eq_two B hb u v t0 hu hv (by simp [t0]) huv ht0u ht0v
  rw [hE0, Finset.sum_congr rfl hEt, Finset.sum_const, smul_eq_mul]
  have hmemu : u.1 ∈ (Finset.range a).map (addEmb b) := by
    simp only [Finset.mem_map, Finset.mem_range, addEmb_apply]
    exact ⟨u.1 - b, by omega, by omega⟩
  have hmemv : v.1 ∈ ((Finset.range a).map (addEmb b)).erase u.1 := by
    rw [Finset.mem_erase]
    refine ⟨Fin.val_ne_of_ne huv.symm, ?_⟩
    simp only [Finset.mem_map, Finset.mem_range, addEmb_apply]
    exact ⟨v.1 - b, by omega, by omega⟩
  have hcard : I.card = a - 2 := by
    dsimp [I]
    rw [Finset.card_erase_of_mem hmemv, Finset.card_erase_of_mem hmemu,
      Finset.card_map, Finset.card_range]
    omega
  rw [hcard]

private lemma twinGraph_pathMax_le {b : ℕ} (B : SimpleGraph (Fin b)) [DecidableRel B.Adj]
    (hb : 2 ≤ b) (a a0 A0 Bs : ℕ) (ha : a0 ≤ a) (ha0 : 1 ≤ a0)
    (hC : ∀ u v : Fin b, u ≠ v → C0 B u v + a0 * C1 B u v ≤ A0 ∧ C1 B u v ≤ Bs)
    (hD : ∀ u : Fin b, D0 B u + (a0 - 1) * D1 B u ≤ A0 ∧ D1 B u ≤ Bs)
    (hE : (2 ≤ Bs) ∧ E0 B + (max a0 2 - 2) * 2 ≤ A0 + (max a0 2 - a0) * Bs) :
    pathMax (twinGraph B a) ≤ A0 + (a - a0) * Bs := by
  apply Finset.sup_le
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_offDiag] at huv
  rcases huv with ⟨_, _, huv⟩
  dsimp at huv
  change Set.ncard (pathSet (twinGraph B a) u v) ≤ A0 + (a - a0) * Bs
  by_cases hu : u.1 < b <;> by_cases hv : v.1 < b
  · rw [twin_path_lt_lt B hb a u v hu hv]
    have hne : (⟨u.1, hu⟩ : Fin b) ≠ ⟨v.1, hv⟩ := fun heq =>
      huv (Fin.ext (by simpa using congrArg Fin.val heq))
    obtain ⟨h1, h2⟩ := hC ⟨u.1, hu⟩ ⟨v.1, hv⟩ hne
    have hmul : a * C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ =
        a0 * C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ + (a - a0) * C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha]
    have hmul2 : (a - a0) * C1 B ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ (a - a0) * Bs :=
      Nat.mul_le_mul_left _ h2
    omega
  · have hv' : b ≤ v.1 := by omega
    rw [twin_path_lt_ge B hb a u v hu hv']
    obtain ⟨h1, h2⟩ := hD ⟨u.1, hu⟩
    have ha_sub : a - 1 = (a0 - 1) + (a - a0) := by omega
    rw [ha_sub, Nat.add_mul]
    have hmul2 : (a - a0) * D1 B ⟨u.1, hu⟩ ≤ (a - a0) * Bs := Nat.mul_le_mul_left _ h2
    omega
  · have hu' : b ≤ u.1 := by omega
    rw [pathSet_reverse_ncard, twin_path_lt_ge B hb a v u hv hu']
    obtain ⟨h1, h2⟩ := hD ⟨v.1, hv⟩
    have ha_sub : a - 1 = (a0 - 1) + (a - a0) := by omega
    rw [ha_sub, Nat.add_mul]
    have hmul2 : (a - a0) * D1 B ⟨v.1, hv⟩ ≤ (a - a0) * Bs := Nat.mul_le_mul_left _ h2
    omega
  · have hu' : b ≤ u.1 := by omega
    have hv' : b ≤ v.1 := by omega
    rw [twin_path_ge_ge B hb a u v hu' hv' huv]
    have ha2 : 2 ≤ a := by
      have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      omega
    have hm : max a0 2 ≤ a := max_le ha ha2
    obtain ⟨hBs, hE0⟩ := hE
    have hsub1 : a - 2 = (max a0 2 - 2) + (a - max a0 2) := by omega
    have hsub2 : a - a0 = (max a0 2 - a0) + (a - max a0 2) := by omega
    rw [hsub1, hsub2, Nat.add_mul, Nat.add_mul]
    have hmul2 : (a - max a0 2) * 2 ≤ (a - max a0 2) * Bs := Nat.mul_le_mul_left _ hBs
    omega

/-! ### Concrete witnesses and assembly -/

private lemma pathMax_eq_dfsSup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    pathMax G = (Finset.univ.offDiag : Finset (Fin n × Fin n)).sup
      (fun p => dfsCount (fun x y => decide (G.Adj x y)) n (1 <<< p.1.1) p.1 p.2) := by
  unfold pathMax
  refine Finset.sup_congr rfl fun p _ => ?_
  exact ncard_isPath_eq_dfsCount G p.1 p.2

private lemma witness_k1 : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 1 := by
  refine ⟨2, mkGraph 2 [(0, 1)], ?_⟩
  rw [pathMax_eq_dfsSup]
  decide

private lemma witness_k5 : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 5 := by
  refine ⟨4, mkGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], ?_⟩
  rw [pathMax_eq_dfsSup]
  decide

private lemma witness_k9 : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 9 := by
  refine ⟨5, mkGraph 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)], ?_⟩
  rw [pathMax_eq_dfsSup]
  decide

private lemma witness_k11 : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 11 := by
  refine ⟨6, mkGraph 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)], ?_⟩
  rw [pathMax_eq_dfsSup]
  decide +kernel

private abbrev B_even : SimpleGraph (Fin 2) := mkGraph 2 []

private lemma B_even_C : ∀ u v : Fin 2, u ≠ v →
    C0 B_even u v + 2 * C1 B_even u v ≤ 2 ∧ C1 B_even u v ≤ 2 := by
  decide +kernel

private lemma B_even_D : ∀ u : Fin 2,
    D0 B_even u + (2 - 1) * D1 B_even u ≤ 2 ∧ D1 B_even u ≤ 2 := by
  decide +kernel

private lemma B_even_E :
    2 ≤ 2 ∧ E0 B_even + (max 2 2 - 2) * 2 ≤ 2 + (max 2 2 - 2) * 2 := by
  decide +kernel

private lemma B_even_E0 : E0 B_even = 2 := by
  decide +kernel

private lemma witness_even (a : ℕ) (ha : 1 ≤ a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 2 * a := by
  refine ⟨2 + (a + 1), twinGraph B_even (a + 1), ?_⟩
  apply le_antisymm
  · have h := twinGraph_pathMax_le B_even (by omega) (a + 1) 2 2 2 (by omega) (by omega)
      B_even_C B_even_D B_even_E
    have heq : 2 + (a + 1 - 2) * 2 = 2 * a := by omega
    rwa [heq] at h
  · let u : Fin (2 + (a + 1)) := ⟨2, by omega⟩
    let v : Fin (2 + (a + 1)) := ⟨3, by omega⟩
    have huv : (u, v) ∈ (Finset.univ.offDiag : Finset (Fin (2 + (a + 1)) × Fin (2 + (a + 1)))) := by
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => ?_⟩
      have := congrArg Fin.val heq
      simp [u, v] at this
    have hval : Set.ncard {w : (twinGraph B_even (a + 1)).Walk u v | w.IsPath} = 2 * a := by
      change Set.ncard (pathSet (twinGraph B_even (a + 1)) u v) = 2 * a
      rw [twin_path_ge_ge B_even (by omega) (a + 1) u v (by simp [u]) (by simp [v])
        (fun heq => by have := congrArg Fin.val heq; simp [u, v] at this), B_even_E0]
      omega
    calc 2 * a = Set.ncard {w : (twinGraph B_even (a + 1)).Walk u v | w.IsPath} := hval.symm
      _ ≤ pathMax (twinGraph B_even (a + 1)) := by
        unfold pathMax
        exact Finset.le_sup
          (f := fun p : Fin (2 + (a + 1)) × Fin (2 + (a + 1)) =>
            Set.ncard {w : (twinGraph B_even (a + 1)).Walk p.1 p.2 | w.IsPath}) huv

private abbrev B_6a1 : SimpleGraph (Fin 5) :=
  mkGraph 5 [(0, 2), (0, 3), (1, 2), (2, 3), (2, 4), (3, 4)]

private lemma B_6a1_C : ∀ u v : Fin 5, u ≠ v →
    C0 B_6a1 u v + 1 * C1 B_6a1 u v ≤ 7 ∧ C1 B_6a1 u v ≤ 6 := by
  decide +kernel

private lemma B_6a1_D : ∀ u : Fin 5,
    D0 B_6a1 u + (1 - 1) * D1 B_6a1 u ≤ 7 ∧ D1 B_6a1 u ≤ 6 := by
  decide +kernel

private lemma B_6a1_E :
    2 ≤ 6 ∧ E0 B_6a1 + (max 1 2 - 2) * 2 ≤ 7 + (max 1 2 - 1) * 6 := by
  decide +kernel

private lemma B_6a1_wit : D0 B_6a1 4 = 7 ∧ D1 B_6a1 4 = 6 := by
  decide +kernel

private lemma witness_6a1 (a : ℕ) (ha : 1 ≤ a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 6 * a + 1 := by
  refine ⟨5 + a, twinGraph B_6a1 a, ?_⟩
  apply le_antisymm
  · have h := twinGraph_pathMax_le B_6a1 (by omega) a 1 7 6 ha (by omega)
      B_6a1_C B_6a1_D B_6a1_E
    have heq : 7 + (a - 1) * 6 = 6 * a + 1 := by omega
    rwa [heq] at h
  · let u : Fin (5 + a) := ⟨4, by omega⟩
    let v : Fin (5 + a) := ⟨5, by omega⟩
    have huv : (u, v) ∈ (Finset.univ.offDiag : Finset (Fin (5 + a) × Fin (5 + a))) := by
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => ?_⟩
      have := congrArg Fin.val heq
      simp [u, v] at this
    have hval : Set.ncard {w : (twinGraph B_6a1 a).Walk u v | w.IsPath} = 6 * a + 1 := by
      change Set.ncard (pathSet (twinGraph B_6a1 a) u v) = 6 * a + 1
      rw [twin_path_lt_ge B_6a1 (by omega) a u v (by simp [u]) (by simp [v])]
      have hu4 : (⟨u.1, by simp [u]⟩ : Fin 5) = 4 := Fin.ext (by simp [u])
      rw [hu4, B_6a1_wit.1, B_6a1_wit.2]
      omega
    calc 6 * a + 1 = Set.ncard {w : (twinGraph B_6a1 a).Walk u v | w.IsPath} := hval.symm
      _ ≤ pathMax (twinGraph B_6a1 a) := by
        unfold pathMax
        exact Finset.le_sup
          (f := fun p : Fin (5 + a) × Fin (5 + a) =>
            Set.ncard {w : (twinGraph B_6a1 a).Walk p.1 p.2 | w.IsPath}) huv

private abbrev B_6a9 : SimpleGraph (Fin 6) :=
  mkGraph 6 [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5)]

private lemma B_6a9_C : ∀ u v : Fin 6, u ≠ v →
    C0 B_6a9 u v + 1 * C1 B_6a9 u v ≤ 15 ∧ C1 B_6a9 u v ≤ 6 := by
  decide +kernel

private lemma B_6a9_D : ∀ u : Fin 6,
    D0 B_6a9 u + (1 - 1) * D1 B_6a9 u ≤ 15 ∧ D1 B_6a9 u ≤ 6 := by
  decide +kernel

private lemma B_6a9_E :
    2 ≤ 6 ∧ E0 B_6a9 + (max 1 2 - 2) * 2 ≤ 15 + (max 1 2 - 1) * 6 := by
  decide +kernel

private lemma B_6a9_wit : D0 B_6a9 4 = 15 ∧ D1 B_6a9 4 = 6 := by
  decide +kernel

private lemma witness_6a9 (a : ℕ) (ha : 1 ≤ a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 6 * a + 9 := by
  refine ⟨6 + a, twinGraph B_6a9 a, ?_⟩
  apply le_antisymm
  · have h := twinGraph_pathMax_le B_6a9 (by omega) a 1 15 6 ha (by omega)
      B_6a9_C B_6a9_D B_6a9_E
    have heq : 15 + (a - 1) * 6 = 6 * a + 9 := by omega
    rwa [heq] at h
  · let u : Fin (6 + a) := ⟨4, by omega⟩
    let v : Fin (6 + a) := ⟨6, by omega⟩
    have huv : (u, v) ∈ (Finset.univ.offDiag : Finset (Fin (6 + a) × Fin (6 + a))) := by
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => ?_⟩
      have := congrArg Fin.val heq
      simp [u, v] at this
    have hval : Set.ncard {w : (twinGraph B_6a9 a).Walk u v | w.IsPath} = 6 * a + 9 := by
      change Set.ncard (pathSet (twinGraph B_6a9 a) u v) = 6 * a + 9
      rw [twin_path_lt_ge B_6a9 (by omega) a u v (by simp [u]) (by simp [v])]
      have hu4 : (⟨u.1, by simp [u]⟩ : Fin 6) = 4 := Fin.ext (by simp [u])
      rw [hu4, B_6a9_wit.1, B_6a9_wit.2]
      omega
    calc 6 * a + 9 = Set.ncard {w : (twinGraph B_6a9 a).Walk u v | w.IsPath} := hval.symm
      _ ≤ pathMax (twinGraph B_6a9 a) := by
        unfold pathMax
        exact Finset.le_sup
          (f := fun p : Fin (6 + a) × Fin (6 + a) =>
            Set.ncard {w : (twinGraph B_6a9 a).Walk p.1 p.2 | w.IsPath}) huv

private abbrev B_6a11 : SimpleGraph (Fin 6) :=
  mkGraph 6 [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 5), (3, 4)]

private lemma B_6a11_C : ∀ u v : Fin 6, u ≠ v →
    C0 B_6a11 u v + 1 * C1 B_6a11 u v ≤ 17 ∧ C1 B_6a11 u v ≤ 6 := by
  decide +kernel

private lemma B_6a11_D : ∀ u : Fin 6,
    D0 B_6a11 u + (1 - 1) * D1 B_6a11 u ≤ 17 ∧ D1 B_6a11 u ≤ 6 := by
  decide +kernel

private lemma B_6a11_E :
    2 ≤ 6 ∧ E0 B_6a11 + (max 1 2 - 2) * 2 ≤ 17 + (max 1 2 - 1) * 6 := by
  decide +kernel

private lemma B_6a11_wit : C0 B_6a11 3 5 = 11 ∧ C1 B_6a11 3 5 = 6 := by
  decide +kernel

private lemma witness_6a11 (a : ℕ) (ha : 1 ≤ a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = 6 * a + 11 := by
  refine ⟨6 + a, twinGraph B_6a11 a, ?_⟩
  apply le_antisymm
  · have h := twinGraph_pathMax_le B_6a11 (by omega) a 1 17 6 ha (by omega)
      B_6a11_C B_6a11_D B_6a11_E
    have heq : 17 + (a - 1) * 6 = 6 * a + 11 := by omega
    rwa [heq] at h
  · let u : Fin (6 + a) := ⟨3, by omega⟩
    let v : Fin (6 + a) := ⟨5, by omega⟩
    have huv : (u, v) ∈ (Finset.univ.offDiag : Finset (Fin (6 + a) × Fin (6 + a))) := by
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => ?_⟩
      have := congrArg Fin.val heq
      simp [u, v] at this
    have hval : Set.ncard {w : (twinGraph B_6a11 a).Walk u v | w.IsPath} = 6 * a + 11 := by
      change Set.ncard (pathSet (twinGraph B_6a11 a) u v) = 6 * a + 11
      rw [twin_path_lt_lt B_6a11 (by omega) a u v (by simp [u]) (by simp [v])]
      have hu3 : (⟨u.1, by simp [u]⟩ : Fin 6) = 3 := Fin.ext (by simp [u])
      have hv5 : (⟨v.1, by simp [v]⟩ : Fin 6) = 5 := Fin.ext (by simp [v])
      rw [hu3, hv5, B_6a11_wit.1, B_6a11_wit.2]
      omega
    calc 6 * a + 11 = Set.ncard {w : (twinGraph B_6a11 a).Walk u v | w.IsPath} := hval.symm
      _ ≤ pathMax (twinGraph B_6a11 a) := by
        unfold pathMax
        exact Finset.le_sup
          (f := fun p : Fin (6 + a) × Fin (6 + a) =>
            Set.ncard {w : (twinGraph B_6a11 a).Walk p.1 p.2 | w.IsPath}) huv

theorem main_proof : ∀ k : ℕ, 1 ≤ k → k ≠ 3 →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathMax G = k := by
  intro k hk hne3
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
    omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨n, G, hG⟩ := witness_even (k / 2) (by omega)
    refine ⟨n, G, ?_⟩
    omega
  · by_cases hk1 : k = 1
    · subst hk1; exact witness_k1
    · obtain ⟨n, G, hG⟩ := witness_6a1 (k / 6) (by omega)
      refine ⟨n, G, ?_⟩
      omega
  · obtain ⟨n, G, hG⟩ := witness_even (k / 2) (by omega)
    refine ⟨n, G, ?_⟩
    omega
  · by_cases hk9 : k = 9
    · subst hk9; exact witness_k9
    · obtain ⟨n, G, hG⟩ := witness_6a9 ((k - 9) / 6) (by omega)
      refine ⟨n, G, ?_⟩
      omega
  · obtain ⟨n, G, hG⟩ := witness_even (k / 2) (by omega)
    refine ⟨n, G, ?_⟩
    omega
  · by_cases hk5 : k = 5
    · subst hk5; exact witness_k5
    · by_cases hk11 : k = 11
      · subst hk11; exact witness_k11
      · obtain ⟨n, G, hG⟩ := witness_6a11 ((k - 11) / 6) (by omega)
        refine ⟨n, G, ?_⟩
        omega

end Mo371851Proof

theorem OMA.solution : type_of% @OMA.S_mo_371851.main :=
  Mo371851Proof.main_proof
