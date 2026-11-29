import OMAStatements.S_oeis_a078698

/-!
# A078698: shoe lacings and fence ideals

Khrabrov and Kokhas, *Points on a line, shoelace and dominoes*
(arXiv:1505.06309, Theorems 3 and 8) count the same families.

A side word has alternating left and right runs, each of length one or two.
Its runs give two binary masks. Pairing consecutive vertices of the fence
gives a balanced word in three symbols. The two masks record the empty and
double pairs, respectively, with single pairs shared as delimiters.
For a fixed side word, the rows on each side are permutations with the
top row prescribed at one endpoint.
-/

namespace LaceFence

private inductive Tile
  | empty | single | double
  deriving DecidableEq

private def NoDrop : List Tile → Prop
  | [] => True
  | t :: ts => (t = .double → ts.head? ≠ some .empty) ∧ NoDrop ts

private def leftMask : List Tile → List Bool
  | [] => []
  | .empty :: ts => true :: leftMask ts
  | .single :: ts => false :: leftMask ts
  | .double :: ts => leftMask ts

private def rightMask : List Tile → List Bool
  | [] => []
  | .empty :: ts => rightMask ts
  | .single :: ts => false :: rightMask ts
  | .double :: ts => true :: rightMask ts

private theorem bool_partition (xs : List Bool) :
    xs.count false + xs.count true = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b with
      | false =>
          rw [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
            List.length_cons]
          omega
      | true =>
          rw [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self,
            List.length_cons]
          omega

private theorem tile_counts (ts : List Tile) :
    (leftMask ts).count false = ts.count .single ∧
    (rightMask ts).count false = ts.count .single ∧
    (leftMask ts).count true = ts.count .empty ∧
    (rightMask ts).count true = ts.count .double ∧
    ts.count .empty + ts.count .single + ts.count .double = ts.length := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
      rcases ih with ⟨h₁,h₂,h₃,h₄,h₅⟩
      cases t <;> simp only [leftMask, rightMask, List.count_cons, List.length_cons] <;>
        simp <;> omega

private def mergeMasks : List Bool → List Bool → List Tile
  | true :: a, b => .empty :: mergeMasks a b
  | false :: a, true :: b => .double :: mergeMasks (false :: a) b
  | false :: a, false :: b => .single :: mergeMasks a b
  | [], true :: b => .double :: mergeMasks [] b
  | _, _ => []
termination_by a b => a.length + b.length
decreasing_by all_goals simp_wf <;> omega

private theorem leftMask_head_of_empty {ts : List Tile} (h : ts.head? = some .empty) :
    (leftMask ts).head? = some true := by
  cases ts with
  | nil => contradiction
  | cons t ts => cases t <;> simp_all [leftMask]

private theorem leftMask_head_of_double {ts : List Tile}
    (hn : NoDrop ts) (hd : ts.head? = some .double) :
    (leftMask ts).head? ≠ some true := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
      cases t with
      | empty => simp at hd
      | single => simp at hd
      | double =>
          have h := hn.1 rfl
          have hn' := hn.2
          cases ts with
          | nil => decide
          | cons t ts =>
              cases t with
              | empty => exact (h rfl).elim
              | single => simp [leftMask]
              | double => exact ih hn' rfl

private theorem merge_inverts (ts : List Tile) (h : NoDrop ts) :
    mergeMasks (leftMask ts) (rightMask ts) = ts := by
  induction ts with
  | nil => simp [leftMask, rightMask, mergeMasks]
  | cons t ts ih =>
      have ht := ih h.2
      cases t with
      | empty => rw [leftMask, rightMask, mergeMasks.eq_1, ht]
      | single => rw [leftMask, rightMask, mergeMasks.eq_3, ht]
      | double =>
          have he := leftMask_head_of_double h (rfl : (Tile.double :: ts).head? = some .double)
          simp only [leftMask, rightMask] at he ⊢
          cases ha : leftMask ts with
          | nil => rw [mergeMasks.eq_4, ← ha, ht]
          | cons a as =>
              cases a with
              | false => rw [mergeMasks.eq_2, ← ha, ht]
              | true => exact (he (by simp [ha])).elim

private theorem merge_masks_spec (a b : List Bool) (h : a.count false = b.count false) :
    NoDrop (mergeMasks a b) ∧ leftMask (mergeMasks a b) = a ∧ rightMask (mergeMasks a b) = b := by
  fun_induction mergeMasks a b with
  | case1 a b ih =>
      have ht := ih (by simpa [List.count_cons] using h)
      simp [NoDrop, leftMask, rightMask, ht]
  | case2 a b ih =>
      have ht := ih (by simpa [List.count_cons] using h)
      constructor
      · exact ⟨fun _ he => by
          have hh := leftMask_head_of_empty he
          rw [ht.2.1] at hh
          simp at hh, ht.1⟩
      · simp [leftMask, rightMask, ht]
  | case3 a b ih =>
      have ht := ih (by simpa [List.count_cons] using h)
      simp [NoDrop, leftMask, rightMask, ht]
  | case4 b ih =>
      have ht := ih (by simpa [List.count_cons] using h)
      constructor
      · exact ⟨fun _ he => by
          have hh := leftMask_head_of_empty he
          rw [ht.2.1] at hh
          simp at hh, ht.1⟩
      · simp [leftMask, rightMask, ht]
  | case5 a b na nb nc nd =>
      cases a with
      | nil =>
          cases b with
          | nil => simp [NoDrop, leftMask, rightMask]
          | cons k b =>
              cases k
              · simp at h
              · exact (nd b rfl rfl).elim
      | cons k a =>
          cases k
          · cases b with
            | nil => simp at h
            | cons k b =>
                cases k
                · exact (nc a b rfl rfl).elim
                · exact (nb a b rfl rfl).elim
          · exact (na a rfl).elim

private abbrev FenceWord (n : ℕ) :=
  {w : List Tile // NoDrop w ∧ w.length = n ∧ w.count .empty = w.count .double}

private abbrev MaskPair (n : ℕ) :=
  {p : List Bool × List Bool // p.1.count false = p.2.count false ∧
    p.1.length + p.1.count true = n ∧ p.2.length + p.2.count true = n}

private def fenceMasks (n : ℕ) : FenceWord n ≃ MaskPair n where
  toFun w := ⟨(leftMask w.1, rightMask w.1), by
    rcases tile_counts w.1 with ⟨h₁,h₂,h₃,h₄,h₅⟩
    have hL := bool_partition (leftMask w.1)
    have hR := bool_partition (rightMask w.1)
    rcases w.2 with ⟨_, hw, hb⟩
    change (leftMask w.1).count false = (rightMask w.1).count false ∧
      (leftMask w.1).length + (leftMask w.1).count true = n ∧
      (rightMask w.1).length + (rightMask w.1).count true = n
    exact ⟨h₁.trans h₂.symm, by omega, by omega⟩⟩
  invFun p := ⟨mergeMasks p.1.1 p.1.2, by
    have hp := merge_masks_spec p.1.1 p.1.2 p.2.1
    rcases tile_counts (mergeMasks p.1.1 p.1.2) with ⟨h₁,h₂,h₃,h₄,h₅⟩
    rw [hp.2.1] at h₁ h₃
    rw [hp.2.2] at h₂ h₄
    have hL := bool_partition p.1.1
    have hR := bool_partition p.1.2
    rcases p.2 with ⟨hEq, hleft, hright⟩
    exact ⟨hp.1, by omega, by omega⟩⟩
  left_inv w := Subtype.ext (merge_inverts w.1 w.2.1)
  right_inv p := Subtype.ext (Prod.ext
    (merge_masks_spec p.1.1 p.1.2 p.2.1).2.1
    (merge_masks_spec p.1.1 p.1.2 p.2.1).2.2)

end LaceFence
namespace LaceFence

private def NoTriple : List Bool → Prop
  | [] => True
  | a :: xs => (xs.head? ≠ some a ∨ (xs.drop 1).head? ≠ some a) ∧ NoTriple xs

private def GoodSides (w : List Bool) : Prop :=
  w.head? ≠ some true ∧ w.getLast? ≠ some false ∧ NoTriple w

private def leftRun (b : Bool) : List Bool := if b then [false, false] else [false]
private def rightRun (b : Bool) : List Bool := if b then [true, true] else [true]

private def emitRuns : List (Bool × Bool) → List Bool
  | [] => []
  | (l, r) :: ps => leftRun l ++ rightRun r ++ emitRuns ps

private def readRuns : List Bool → List (Bool × Bool)
  | false :: false :: true :: true :: xs => (true, true) :: readRuns xs
  | false :: false :: true :: xs => (true, false) :: readRuns xs
  | false :: true :: true :: xs => (false, true) :: readRuns xs
  | false :: true :: xs => (false, false) :: readRuns xs
  | _ => []

private theorem read_emit (ps : List (Bool × Bool)) : readRuns (emitRuns ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l,r⟩
      cases l <;> cases r <;> cases ps with
      | nil => rfl
      | cons p ps =>
          rcases p with ⟨l',r'⟩
          cases l' <;> cases r' <;> simp [emitRuns, leftRun, rightRun, readRuns] at ih ⊢ <;>
            assumption

private theorem emit_good (ps : List (Bool × Bool)) : GoodSides (emitRuns ps) := by
  induction ps with
  | nil => simp [emitRuns, GoodSides, NoTriple]
  | cons p ps ih =>
      rcases p with ⟨l,r⟩
      cases l <;> cases r <;> cases ps with
      | nil => simp [emitRuns, leftRun, rightRun, GoodSides, NoTriple, List.getLast?_cons]
      | cons p ps =>
          rcases p with ⟨l',r'⟩
          cases l' <;> cases r' <;>
            simp [emitRuns, leftRun, rightRun, GoodSides, NoTriple, List.getLast?_cons] at ih ⊢ <;>
            assumption

private theorem noTriple_append_right (u w : List Bool) :
    NoTriple (u ++ w) → NoTriple w := by
  induction u with
  | nil => exact id
  | cons a u ih => exact fun hg => ih hg.2

private theorem peel_left {w : List Bool} (hw : GoodSides w) (hne : w ≠ []) :
    ∃ l t, w = leftRun l ++ true :: t := by
  cases w with
  | nil => contradiction
  | cons a w =>
      cases a with
      | true => exact (hw.1 rfl).elim
      | false =>
          cases w with
          | nil => exact (hw.2.1 rfl).elim
          | cons a w =>
              cases a with
              | true => exact ⟨false, w, rfl⟩
              | false =>
                  cases w with
                  | nil => exact (hw.2.1 rfl).elim
                  | cons a w =>
                      cases a with
                      | false => rcases hw.2.2.1 with hb | hb <;> exact (hb rfl).elim
                      | true => exact ⟨true, w, rfl⟩

private theorem peel_right (w : List Bool)
    (hn : NoTriple (true :: w)) (hl : (true :: w).getLast? ≠ some false) :
    ∃ r t, true :: w = rightRun r ++ t ∧ GoodSides t := by
  cases w with
  | nil => exact ⟨false, [], rfl, by simp [GoodSides, NoTriple]⟩
  | cons a w =>
      cases a with
      | false =>
          exact ⟨false, false :: w, rfl, by
            refine ⟨by simp, ?_, hn.2⟩
            simpa [List.getLast?_cons] using hl⟩
      | true =>
          refine ⟨true, w, rfl, ?_⟩
          cases w with
          | nil => simp [GoodSides, NoTriple]
          | cons a w =>
              refine ⟨?_, ?_, hn.2.2⟩
              · cases a with
                | true => rcases hn.1 with hf | hf <;> exact (hf rfl).elim
                | false => simp
              · simpa [List.getLast?_cons] using hl

private theorem emit_surj (w : List Bool) (hw : GoodSides w) :
    ∃ ps, emitRuns ps = w := by
  by_cases he : w = []
  · exact ⟨[], he.symm⟩
  · obtain ⟨l,t,ht⟩ := peel_left hw he
    rw [ht] at hw
    have hn := noTriple_append_right (leftRun l) (true :: t) hw.2.2
    have hl : (true :: t).getLast? ≠ some false := by
      simpa [List.getLast?_append] using hw.2.1
    obtain ⟨r,u,hu,hgood⟩ := peel_right t hn hl
    have hlt : u.length < w.length := by
      rw [ht, hu, List.length_append, List.length_append]
      cases l <;> cases r <;> simp [leftRun, rightRun] <;> omega
    obtain ⟨ps,hps⟩ := emit_surj u hgood
    refine ⟨(l,r) :: ps, ?_⟩
    calc
      emitRuns ((l,r) :: ps) = leftRun l ++ (rightRun r ++ u) := by simp [emitRuns, hps, List.append_assoc]
      _ = w := by rw [← hu, ← ht]
termination_by w.length

private theorem emit_counts (ps : List (Bool × Bool)) :
    (emitRuns ps).count false = ps.length + (ps.map Prod.fst).count true ∧
    (emitRuns ps).count true = ps.length + (ps.map Prod.snd).count true := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
      rcases p with ⟨l,r⟩
      rcases ih with ⟨h₁,h₂⟩
      cases l <;> cases r <;> simp [emitRuns, leftRun, rightRun] <;> omega

private abbrev SideWord (n : ℕ) :=
  {w : List Bool // GoodSides w ∧ w.count false = n ∧ w.count true = n}

private theorem side_emit_read {w : List Bool} (hw : GoodSides w) :
    emitRuns (readRuns w) = w := by
  obtain ⟨ps, rfl⟩ := emit_surj w hw
  rw [read_emit]

private theorem zip_projections (ps : List (Bool × Bool)) :
    (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨l,r⟩; simp [ih]

private def sideMasks (n : ℕ) : SideWord n ≃ MaskPair n where
  toFun w := ⟨((readRuns w.1).map Prod.fst, (readRuns w.1).map Prod.snd), by
    let ps := readRuns w.1
    have hC := emit_counts ps
    rw [side_emit_read w.2.1, w.2.2.1, w.2.2.2] at hC
    have hL := bool_partition (ps.map Prod.fst)
    have hR := bool_partition (ps.map Prod.snd)
    rw [List.length_map] at hL hR
    change
      (ps.map Prod.fst).count false = (ps.map Prod.snd).count false ∧
      (ps.map Prod.fst).length + (ps.map Prod.fst).count true = n ∧
      (ps.map Prod.snd).length + (ps.map Prod.snd).count true = n
    rw [List.length_map, List.length_map]
    omega⟩
  invFun p := ⟨emitRuns (p.1.1.zip p.1.2), by
    have hL := bool_partition p.1.1
    have hR := bool_partition p.1.2
    have hl : p.1.1.length = p.1.2.length := by have := p.2; omega
    have h := emit_counts (p.1.1.zip p.1.2)
    rw [List.length_zip, min_eq_left hl.le, List.map_fst_zip hl.le, List.map_snd_zip hl.ge] at h
    exact ⟨emit_good _, h.1.trans p.2.2.1, h.2.trans (by simpa only [hl] using p.2.2.2)⟩⟩
  left_inv w := Subtype.ext (by
    change emitRuns (((readRuns w.1).map Prod.fst).zip ((readRuns w.1).map Prod.snd)) = w.1
    rw [zip_projections, side_emit_read w.2.1])
  right_inv p := Subtype.ext (by
    have hL := bool_partition p.1.1
    have hR := bool_partition p.1.2
    have hl : p.1.1.length = p.1.2.length := by have := p.2; omega
    change ((readRuns (emitRuns (p.1.1.zip p.1.2))).map Prod.fst,
      (readRuns (emitRuns (p.1.1.zip p.1.2))).map Prod.snd) = p.1
    rw [read_emit, List.map_fst_zip hl.le, List.map_snd_zip hl.ge])

end LaceFence
namespace LaceFence

open OMA.S_oeis_a078698

private def firstPos (n : ℕ) : Fin (2 * (n + 1)) := ⟨0, by omega⟩
private def lastPos (n : ℕ) : Fin (2 * (n + 1)) := ⟨2 * (n + 1) - 1, by omega⟩

private def Adjacent {N : ℕ} (i j : Fin N) : Prop :=
  j.val + 1 = i.val ∨ i.val + 1 = j.val

private def SideLocal {N : ℕ} (w : Fin N → Fin 2) : Prop :=
  ∀ i : Fin N, 0 < i.val → i.val < N - 1 →
    ∃ j, Adjacent i j ∧ w j ≠ w i

private abbrev Fiber {N : ℕ} (w : Fin N → Fin 2) (b : Fin 2) := {i // w i = b}

private structure IndexedOK (n : ℕ) (w : Fin (2 * (n + 1)) → Fin 2) : Prop where
  first : w (firstPos n) = 0
  last : w (lastPos n) = 1
  localSides : SideLocal w
  balance : ∀ b, Nat.card (Fiber w b) = n + 1

private abbrev IndexedSide (n : ℕ) := {w // IndexedOK n w}

private def endPos {n : ℕ} (w : IndexedSide n) (b : Fin 2) : Fiber w.1 b := by
  by_cases h : b = 0
  · exact ⟨firstPos n, w.2.first.trans h.symm⟩
  · have hb : b = 1 := by omega
    exact ⟨lastPos n, w.2.last.trans hb.symm⟩

private theorem endPos_zero {n : ℕ} (w : IndexedSide n) :
    (endPos w 0).1 = firstPos n := by simp [endPos]

private theorem endPos_one {n : ℕ} (w : IndexedSide n) :
    (endPos w 1).1 = lastPos n := by simp [endPos]

private abbrev LaceEquiv (n : ℕ) := Fin (2 * (n + 1)) ≃ Fin 2 × Fin (n + 1)
private abbrev Lacing (n : ℕ) := {e : LaceEquiv n // IsLacing (n + 1) e}

private def fiberLabels {n : ℕ} {w : Fin (2 * (n + 1)) → Fin 2} (e : LaceEquiv n)
    (he : ∀ i, (e i).1 = w i) (b : Fin 2) : Fiber w b ≃ Fin (n + 1) where
  toFun i := (e i.1).2
  invFun j := ⟨e.symm (b, j), by rw [← he, e.apply_symm_apply]⟩
  left_inv i := Subtype.ext (by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext (i.2.symm.trans (he i.1).symm) rfl)
  right_inv j := by simp

private def combineLabels {n : ℕ} {w : Fin (2 * (n + 1)) → Fin 2}
    (g : ∀ b, Fiber w b ≃ Fin (n + 1)) : LaceEquiv n :=
  ((Equiv.sigmaFiberEquiv w).symm.trans (Equiv.sigmaCongrRight g)).trans
    (Equiv.sigmaEquivProd _ _)

private theorem combineLabels_apply {n : ℕ} {w : Fin (2 * (n + 1)) → Fin 2}
    (g : ∀ b, Fiber w b ≃ Fin (n + 1)) (i : Fin (2 * (n + 1))) :
    combineLabels g i = (w i, g (w i) ⟨i,rfl⟩) := rfl

private def sideOf {n : ℕ} (e : Lacing n) : IndexedSide n where
  val i := (e.1 i).1
  property := by
    refine ⟨(e.2 (firstPos n)).1 rfl |>.1,
      (e.2 (lastPos n)).2.1 rfl |>.1,
      fun i hi h' => (e.2 i).2.2 hi h', ?_⟩
    intro b
    rw [Nat.card_congr (fiberLabels e.1 (fun _ => rfl) b), Nat.card_fin]

private abbrev PointedLabels {n : ℕ} (w : IndexedSide n) (b : Fin 2) :=
  {g : Fiber w.1 b ≃ Fin (n + 1) // g (endPos w b) = 0}

private def laceLabels (n : ℕ) :
    Lacing n ≃ (Σ w : IndexedSide n, ∀ b, PointedLabels w b) where
  toFun e := ⟨sideOf e, fun b => ⟨fiberLabels e.1 (fun _ => rfl) b, by
    change (e.1 (endPos (sideOf e) b).1).2 = 0
    refine Fin.ext ?_
    by_cases h : b = 0
    · subst b
      rw [endPos_zero]
      exact (e.2 (firstPos n)).1 rfl |>.2
    · have hb : b = 1 := by omega
      subst b
      rw [endPos_one]
      exact (e.2 (lastPos n)).2.1 rfl |>.2⟩⟩
  invFun p := by
    rcases p with ⟨w,g⟩
    refine ⟨combineLabels (fun b => (g b).1), ?_⟩
    intro i
    simp only [combineLabels_apply]
    refine ⟨?_, ?_, fun hi hu => w.2.localSides i hi hu⟩
    · intro hi
      have he : i = firstPos n := Fin.ext hi
      subst i
      refine ⟨w.2.first, ?_⟩
      have calcRow (b : Fin 2) (he : b = 0) (hb : w.1 (firstPos n) = b) :
          ((g b).1 ⟨firstPos n,hb⟩).val = 0 := by
        cases he
        have hp : (⟨firstPos n,hb⟩ : Fiber w.1 0) = endPos w 0 :=
          Subtype.ext (endPos_zero w).symm
        rw [hp, (g 0).2]
        rfl
      exact calcRow _ w.2.first rfl
    · intro hi
      have he : i = lastPos n := Fin.ext hi
      subst i
      refine ⟨w.2.last, ?_⟩
      have calcRow (b : Fin 2) (he : b = 1) (hb : w.1 (lastPos n) = b) :
          ((g b).1 ⟨lastPos n,hb⟩).val = 0 := by
        cases he
        have hp : (⟨lastPos n,hb⟩ : Fiber w.1 1) = endPos w 1 :=
          Subtype.ext (endPos_one w).symm
        rw [hp, (g 1).2]
        rfl
      exact calcRow _ w.2.last rfl
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change combineLabels (fun b => fiberLabels e.1 (fun _ => rfl) b) i = e.1 i
    rw [combineLabels_apply]
    rfl
  right_inv p := by
    rcases p with ⟨w,g⟩
    refine Sigma.ext ?_ ?_
    · rfl
    · apply heq_of_eq
      funext b
      apply Subtype.ext
      apply Equiv.ext
      intro i
      rcases i with ⟨i,rfl⟩
      rfl

private noncomputable def pointedLabelEquiv {α : Type} {n : ℕ} (base : α ≃ Fin (n + 1))
    (a : α) (hbase : base a = 0) :
    {g : α ≃ Fin (n + 1) // g a = 0} ≃ Equiv.Perm (Fin n) where
  toFun g := (Equiv.Perm.decomposeFin (base.symm.trans g.1)).2
  invFun p := ⟨base.trans (Equiv.Perm.decomposeFin.symm (0,p)), by
    simp [hbase]⟩
  left_inv g := by
    apply Subtype.ext
    let σ := base.symm.trans g.1
    let e := (Equiv.Perm.decomposeFin : Equiv.Perm (Fin (n + 1)) ≃ _)
    have hσ : σ 0 = 0 := by simpa [σ, ← hbase] using g.2
    have h₁ : (e σ).1 = 0 := by
      calc
        (e σ).1 = e.symm ((e σ).1,(e σ).2) 0 := by
          exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
        _ = σ 0 := by simp
        _ = 0 := hσ
    have he : e.symm (0, (e σ).2) = σ := by rw [← h₁]; exact e.symm_apply_apply σ
    change base.trans (e.symm (0,(e σ).2)) = g.1
    rw [he]
    exact Equiv.ext (by intro x; simp [σ])
  right_inv p := by
    have h : base.symm.trans (base.trans (Equiv.Perm.decomposeFin.symm (0,p))) =
        Equiv.Perm.decomposeFin.symm (0,p) := Equiv.ext (by intro x; simp)
    change (Equiv.Perm.decomposeFin
      (base.symm.trans (base.trans (Equiv.Perm.decomposeFin.symm (0,p))))).2 = p
    rw [h, Equiv.apply_symm_apply]

private noncomputable def labelPerm {n : ℕ} (w : IndexedSide n) (b : Fin 2) :
    PointedLabels w b ≃ Equiv.Perm (Fin n) := by
  classical
  have h : Fintype.card (Fiber w.1 b) = Fintype.card (Fin (n + 1)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
    exact w.2.balance b
  let e := Fintype.equivOfCardEq h
  let pointed := e.trans (Equiv.swap (e (endPos w b)) 0)
  exact pointedLabelEquiv pointed (endPos w b) (by simp [pointed])

private theorem lacing_card (n : ℕ) :
    a (n + 1) = n.factorial ^ 2 * Nat.card (IndexedSide n) := by
  let e := (laceLabels n).trans
    (Equiv.sigmaEquivProdOfEquiv fun w => Equiv.piCongrRight (labelPerm w))
  change Nat.card (Lacing n) = _
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_fin]
  exact Nat.mul_comm _ _

end LaceFence
open scoped BigOperators

namespace LaceFence

private theorem list_count_sum {α : Type} [DecidableEq α] {N : ℕ}
    (w : Fin N → α) (b : α) :
    (List.ofFn w).count b = ∑ i, if w i = b then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    rw [List.count_cons]
    simp only [ih, beq_iff_eq]
    by_cases he : w 0 = b
    · simp [he, Nat.add_comm]
    · simp [he]

private theorem get_some_ofFn {α : Type} {N : ℕ} {w : Fin N → α}
    {k : ℕ} {b : α} (h : (List.ofFn w)[k]? = some b) :
    ∃ hk : k < N, w ⟨k,hk⟩ = b := by
  rw [List.getElem?_ofFn] at h
  split at h
  · exact ⟨‹k < N›, Option.some.inj h⟩
  · simp at h

private theorem get_ofFn_some {α : Type} {N : ℕ} (w : Fin N → α) {k : ℕ}
    (hk : k < N) :
    (List.ofFn w)[k]? = some (w ⟨k,hk⟩) := by
  simp [hk]

private def indexedListFn {α : Type} {N : ℕ} (w : List α) (hw : w.length = N) :
    Fin N → α := fun i => w[i.val]'(hw.symm ▸ i.isLt)

private theorem ofFn_indexedListFn {α : Type} {N : ℕ} (w : List α) (hw : w.length = N) :
    List.ofFn (indexedListFn w hw) = w := by
  subst N
  exact List.ofFn_get w

private theorem noTriple_index (w : List Bool) :
    NoTriple w ↔ ∀ k b, w[k]? = some b → w[k+1]? = some b → w[k+2]? = some b → False := by
  induction w with
  | nil => simp [NoTriple]
  | cons a w ih =>
    have hhead : (w.drop 1).head? = w[1]? := by
      rw [List.head?_eq_getElem?, List.getElem?_drop]
    constructor
    · rintro ⟨h0,ht⟩ k b h₁ h₂ h₃
      cases k with
      | zero =>
        have hb : a = b := Option.some.inj h₁
        subst b
        change w[0]? = some a at h₂
        change w[1]? = some a at h₃
        rw [List.head?_eq_getElem?, hhead] at h0
        exact h0.elim (fun h => h h₂) (fun h => h h₃)
      | succ k => exact (ih.mp ht) k b h₁ h₂ h₃
    · intro h
      constructor
      · rw [List.head?_eq_getElem?, hhead]
        by_contra! hn
        exact h 0 a rfl hn.1 hn.2
      · exact ih.mpr fun k b => h (k + 1) b

private theorem sideLocal_iff_noTriple {N : ℕ} (w : Fin N → Fin 2) :
    SideLocal w ↔ NoTriple (List.ofFn (finTwoEquiv ∘ w)) := by
  let u := finTwoEquiv ∘ w
  rw [noTriple_index]
  constructor
  · intro h k b h₀ h₁ h₂
    obtain ⟨hk₀,he₀⟩ := get_some_ofFn h₀
    obtain ⟨hk₁,he₁⟩ := get_some_ofFn h₁
    obtain ⟨hk₂,he₂⟩ := get_some_ofFn h₂
    obtain ⟨j,hj,hd⟩ := h ⟨k+1,hk₁⟩ (show 0 < k+1 by omega) (show k+1 < N-1 by omega)
    apply hd
    apply finTwoEquiv.injective
    show (finTwoEquiv ∘ w) j = (finTwoEquiv ∘ w) ⟨k+1,hk₁⟩
    rw [he₁]
    change j.val + 1 = k + 1 ∨ (k + 1) + 1 = j.val at hj
    obtain hj | hj := hj
    · have he : j = ⟨k,hk₀⟩ := Fin.ext (show j.val = k by omega)
      rwa [he]
    · have he : j = ⟨k+2,hk₂⟩ := Fin.ext (show j.val = k+2 by omega)
      rwa [he]
  · intro h i hi hlast
    let prev : Fin N := ⟨i.val - 1, by omega⟩
    let next : Fin N := ⟨i.val + 1, by omega⟩
    by_cases hp : w prev = w i
    · by_cases hn : w next = w i
      · exfalso
        have hs : i.val - 1 + 1 = i.val := by omega
        have ht : i.val - 1 + 2 = i.val + 1 := by omega
        apply h (i.val - 1) (u i)
        · have h0 := get_ofFn_some u (k := i.val-1) prev.isLt
          rwa [show u prev = u i from congrArg finTwoEquiv hp] at h0
        · rw [hs]
          exact get_ofFn_some u i.isLt
        · rw [ht]
          have h2 := get_ofFn_some u (k := i.val+1) next.isLt
          rwa [show u next = u i from congrArg finTwoEquiv hn] at h2
      · exact ⟨next, Or.inr rfl, hn⟩
    · exact ⟨prev, Or.inl (by dsimp [prev]; omega), hp⟩

private theorem fiber_count {N : ℕ} (w : Fin N → Fin 2) (b : Fin 2) :
    Nat.card (Fiber w b) = (List.ofFn (finTwoEquiv ∘ w)).count (finTwoEquiv b) := by
  rw [list_count_sum]
  have he : (∑ i, if (finTwoEquiv ∘ w) i = finTwoEquiv b then 1 else 0) =
      ∑ i, if w i = b then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [he, ← Finset.card_filter]
  exact (Nat.card_eq_fintype_card (α := Fiber w b)).trans (by
    simp [Fiber, Fintype.card_subtype])

private theorem indexed_good_iff (n : ℕ) (w : Fin (2 * (n + 1)) → Fin 2) :
    IndexedOK n w ↔
      GoodSides (List.ofFn (finTwoEquiv ∘ w)) ∧
      (List.ofFn (finTwoEquiv ∘ w)).count false = n + 1 ∧
      (List.ofFn (finTwoEquiv ∘ w)).count true = n + 1 := by
  let l := List.ofFn (finTwoEquiv ∘ w)
  have hb₀ : finTwoEquiv 0 = false := rfl
  have hb₁ : finTwoEquiv 1 = true := rfl
  have hfirst : l.head? = some (finTwoEquiv (w (firstPos n))) := by
    rw [List.head?_eq_getElem?]
    exact get_ofFn_some _ (by omega)
  have hlast : l.getLast? = some (finTwoEquiv (w (lastPos n))) := by
    rw [List.getLast?_eq_getElem?]
    change (List.ofFn _)[(List.ofFn _).length-1]? = _
    rw [List.length_ofFn]
    exact get_ofFn_some _ (by omega)
  constructor
  · intro h
    refine ⟨⟨?_, ?_, (sideLocal_iff_noTriple w).mp h.localSides⟩, ?_, ?_⟩
    · rw [hfirst, h.first, hb₀]
      decide
    · rw [hlast, h.last, hb₁]
      decide
    · rw [← hb₀, ← fiber_count]
      exact h.balance 0
    · rw [← hb₁, ← fiber_count]
      exact h.balance 1
  · rintro ⟨h, hl, hr⟩
    refine ⟨?_, ?_, (sideLocal_iff_noTriple w).mpr h.2.2, ?_⟩
    · apply finTwoEquiv.injective
      have hh := h.1
      rw [hfirst] at hh
      rw [hb₀]
      cases he : finTwoEquiv (w (firstPos n)) with
      | false => rfl
      | true => exact (hh (congrArg some he)).elim
    · apply finTwoEquiv.injective
      have hh := h.2.1
      rw [hlast] at hh
      rw [hb₁]
      cases he : finTwoEquiv (w (lastPos n)) with
      | true => rfl
      | false => exact (hh (congrArg some he)).elim
    · intro b
      rw [fiber_count]
      cases finTwoEquiv b
      · exact hl
      · exact hr

private noncomputable def indexedWords (n : ℕ) : IndexedSide n ≃ SideWord (n + 1) := by
  apply Equiv.ofBijective (fun w => ⟨List.ofFn (finTwoEquiv ∘ w.1), (indexed_good_iff n _).mp w.2⟩)
  constructor
  · intro w u he
    apply Subtype.ext
    funext i
    apply finTwoEquiv.injective
    have he' := congrArg Subtype.val he
    change List.ofFn (finTwoEquiv ∘ w.1) = List.ofFn (finTwoEquiv ∘ u.1) at he'
    exact congrFun (List.ofFn_injective he') i
  · intro w
    have hlen : w.1.length = 2 * (n + 1) := by
      have h := bool_partition w.1
      have hl := w.2.2.1
      have hr := w.2.2.2
      omega
    let u := finTwoEquiv.symm ∘ indexedListFn w.1 hlen
    have he : List.ofFn (finTwoEquiv ∘ u) = w.1 := by
      have hfun : finTwoEquiv ∘ u = indexedListFn w.1 hlen := by
        funext i
        simp [u, Function.comp_apply]
      rw [hfun, ofFn_indexedListFn]
    exact ⟨⟨u, (indexed_good_iff n u).mpr (he.symm ▸ w.2)⟩, Subtype.ext he⟩

end LaceFence
namespace LaceFence
open OMA.S_oeis_a078698

private def pairPos {n : ℕ} (i : Fin n) (j : Fin 2) : Fin (2*n) :=
  ⟨2 * i.val + j.val, by omega⟩

private def pairEnumeration (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) where
  toFun p := pairPos p.1 p.2
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv := by
    rintro ⟨i,j⟩
    apply Prod.ext
    · apply Fin.ext
      change (2 * i.val + j.val) / 2 = i.val
      omega
    · apply Fin.ext
      change (2 * i.val + j.val) % 2 = j.val
      omega
  right_inv i := Fin.ext (by
    change 2 * (i.val / 2) + i.val % 2 = i.val
    omega)

private def fenceSet {n : ℕ} (w : Fin n → Tile) : Finset (Fin (2*n)) :=
  Finset.univ.filter fun j =>
    let p := (pairEnumeration n).symm j
    if p.2 = 0 then w p.1 ≠ .empty else w p.1 = .double

private theorem mem_fenceSet {n : ℕ} (w : Fin n → Tile) (i : Fin n) (j : Fin 2) :
    pairPos i j ∈ fenceSet w ↔ if j = 0 then w i ≠ .empty else w i = .double := by
  have he : (pairEnumeration n).symm (pairPos i j) = (i,j) :=
    (pairEnumeration n).symm_apply_apply (i,j)
  simp [fenceSet, he]

private def FenceAdj {n : ℕ} (w : Fin n → Tile) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → w i = .double → w j ≠ .empty

private theorem noDrop_index (w : List Tile) :
    NoDrop w ↔ ∀ k, w[k]? = some .double → w[k+1]? ≠ some .empty := by
  induction w with
  | nil => simp [NoDrop]
  | cons a w ih =>
    constructor
    · rintro ⟨h0,ht⟩ k hd hh
      cases k with
      | zero => exact h0 (Option.some.inj hd) (List.head?_eq_getElem?.trans hh)
      | succ k => exact (ih.mp ht) k hd hh
    · intro h
      exact ⟨fun he hm => h 0 (congrArg some he) (List.head?_eq_getElem?.symm.trans hm),
        ih.mpr fun k => h (k+1)⟩

private theorem fenceAdj_iff {n : ℕ} (w : Fin n → Tile) :
    FenceAdj w ↔ NoDrop (List.ofFn w) := by
  rw [noDrop_index]
  constructor
  · intro h k h0 h1
    obtain ⟨hk,hd⟩ := get_some_ofFn h0
    obtain ⟨hk',he⟩ := get_some_ofFn h1
    exact h ⟨k,hk⟩ ⟨k+1,hk'⟩ rfl hd he
  · intro h i j hj hd he
    have hl := get_ofFn_some w i.isLt
    have hr := get_ofFn_some w j.isLt
    rw [hd] at hl
    rw [he, hj] at hr
    exact h i.val hl hr

private theorem fenceSet_ideal {n : ℕ} (w : Fin n → Tile) :
    IsFenceIdeal n (fenceSet w) ↔ FenceAdj w := by
  constructor
  · intro h i j hj hi
    have him : pairPos i 1 ∈ fenceSet w := by simpa [mem_fenceSet] using hi
    have hom : pairPos j 0 ∈ fenceSet w := h _ him (by simp [pairPos]) _
      (Or.inr (by change 2 * i.val + 1 + 1 = 2 * j.val + 0; omega))
    simpa [mem_fenceSet] using hom
  · intro h i him hi j hj
    let u : Fin n := ⟨i.val/2, by omega⟩
    let v : Fin n := ⟨j.val/2, by omega⟩
    have hui : pairPos u 1 = i := Fin.ext (by dsimp [pairPos,u]; omega)
    have hvj : pairPos v 0 = j := Fin.ext (by dsimp [pairPos,v]; omega)
    have hs : w u = .double := by rw [← hui, mem_fenceSet] at him; simpa using him
    rw [← hvj, mem_fenceSet]
    have huv : v.val = u.val ∨ v.val = u.val + 1 := by dsimp [u,v]; omega
    rcases huv with huv | huv
    · have he : v = u := Fin.ext huv
      simp [he, hs]
    · exact h _ _ huv hs

private theorem fenceSet_card {n : ℕ} (w : Fin n → Tile) :
    (fenceSet w).card =
      (List.ofFn w).count .single + 2 * (List.ofFn w).count .double := by
  classical
  have hcard : (fenceSet w).card = ∑ j : Fin (2*n), if j ∈ fenceSet w then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp
  rw [hcard, ← (pairEnumeration n).sum_comp (fun j => if j ∈ fenceSet w then 1 else 0)]
  rw [Fintype.sum_prod_type, list_count_sum, list_count_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  funext i
  rw [Fin.sum_univ_two]
  change (if pairPos i 0 ∈ fenceSet w then 1 else 0) +
      (if pairPos i 1 ∈ fenceSet w then 1 else 0) =
      (if w i = .single then 1 else 0) + 2 * (if w i = .double then 1 else 0)
  cases he : w i <;> simp [mem_fenceSet, he]

private def idealTiles {n : ℕ} (S : Finset (Fin (2*n))) (i : Fin n) : Tile :=
  if pairPos i 1 ∈ S then .double else if pairPos i 0 ∈ S then .single else .empty

private theorem idealTiles_fenceSet {n : ℕ} (w : Fin n → Tile) : idealTiles (fenceSet w) = w := by
  funext i
  cases he : w i <;> simp [idealTiles, mem_fenceSet, he]

private theorem fenceSet_idealTiles {n : ℕ} (S : Finset (Fin (2*n))) (h : IsFenceIdeal n S) :
    fenceSet (idealTiles S) = S := by
  ext x
  obtain ⟨⟨i,j⟩,rfl⟩ := (pairEnumeration n).surjective x
  change pairPos i j ∈ fenceSet (idealTiles S) ↔ pairPos i j ∈ S
  rw [mem_fenceSet]
  by_cases hj : j = 0
  · subst j
    by_cases hh : pairPos i 1 ∈ S
    · have hl : pairPos i 0 ∈ S :=
        h (pairPos i 1) hh (by simp [pairPos]) (pairPos i 0) (Or.inl rfl)
      simp [idealTiles, hh, hl]
    · by_cases hl : pairPos i 0 ∈ S <;> simp [idealTiles, hh, hl]
  · have h₁ : j = 1 := by omega
    subst j
    by_cases hh : pairPos i 1 ∈ S
    · simp [idealTiles, hh]
    · by_cases hl : pairPos i 0 ∈ S <;> simp [idealTiles, hh, hl]

private abbrev ExactIdeal (n : ℕ) := {S : Finset (Fin (2*n)) // IsFenceIdeal n S ∧ S.card = n}

private noncomputable def exactFenceWords (n : ℕ) : ExactIdeal n ≃ FenceWord n := by
  let f := fun (S : ExactIdeal n) => List.ofFn (idealTiles S.1)
  have hf (S : ExactIdeal n) : fenceSet (idealTiles S.1) = S.1 := fenceSet_idealTiles _ S.2.1
  have hgood (S : ExactIdeal n) : NoDrop (f S) ∧ (f S).length = n ∧
      (f S).count .empty = (f S).count .double := by
    have hi : IsFenceIdeal n (fenceSet (idealTiles S.1)) := by
      rw [hf S]
      exact S.2.1
    have ha := (fenceSet_ideal (idealTiles S.1)).mp hi
    have hl : (f S).length = n := List.length_ofFn
    have hc := fenceSet_card (idealTiles S.1)
    rw [hf S, S.2.2] at hc
    have hs := (tile_counts (f S)).2.2.2.2
    exact ⟨(fenceAdj_iff _).mp ha, hl, by change n = (f S).count .single + 2*(f S).count .double at hc; omega⟩
  apply Equiv.ofBijective (fun S => ⟨f S,hgood S⟩)
  constructor
  · intro S T he
    have he' : f S = f T := congrArg Subtype.val he
    have hh : idealTiles S.1 = idealTiles T.1 := List.ofFn_injective he'
    apply Subtype.ext
    rw [← hf S, ← hf T, hh]
  · intro w
    let u := indexedListFn w.1 w.2.2.1
    have hu : List.ofFn u = w.1 := ofFn_indexedListFn _ _
    have hgood : IsFenceIdeal n (fenceSet u) :=
      (fenceSet_ideal _).mpr ((fenceAdj_iff u).mpr (hu.symm ▸ w.2.1))
    have hc := fenceSet_card u
    rw [hu] at hc
    have hl := w.2.2.1
    have hb := w.2.2.2
    have hs := (tile_counts w.1).2.2.2.2
    refine ⟨⟨fenceSet u, hgood, by omega⟩, Subtype.ext ?_⟩
    change List.ofFn (idealTiles (fenceSet u)) = w.1
    rwa [idealTiles_fenceSet]

theorem exact_formula (m : ℕ) (hm : 1 ≤ m) :
    a m = (m-1).factorial ^ 2 * a051286 m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  rw [lacing_card, Nat.add_sub_cancel]
  congr 1
  change Nat.card (IndexedSide n) = Nat.card (ExactIdeal (n+1))
  exact Nat.card_congr ((indexedWords n).trans
    ((sideMasks (n+1)).trans ((fenceMasks (n+1)).symm.trans (exactFenceWords (n+1)).symm)))

end LaceFence

theorem OMA.solution : type_of% @OMA.S_oeis_a078698.main :=
  LaceFence.exact_formula
