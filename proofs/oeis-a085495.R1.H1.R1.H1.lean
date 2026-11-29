import OMAReductions.R_oeis_a085495_R1_H1_R1
import Mathlib

/-!
Rational root configurations give the required groups in dimensions two, four,
six, and eight. The group consists of the rational linear maps preserving the
roots and their Gram form. At each root of a basis, its orbit under the
preceding point stabilizers is tested by the necessary Gram equalities and
certified by words in explicitly verified involutions.

This yields the standard Weyl group orders for the hexagon, F4 and E8, and
the full root symmetry group for E6. The last dimension is the block product
of the dimension-eight and dimension-two groups.

The groups and orders are recorded in Feit's table as reproduced by
Kraft, Lötscher and Poonen, *The conjugate dimension of algebraic numbers*,
Table 1, https://math.mit.edu/~poonen/papers/conjdim.pdf.
-/


namespace RootGroupCount

variable {G X : Type*} [Group G] [MulAction G X]

/-- The pointwise stabilizer of a list of points under a group action. -/
def fixed (points : List X) : Subgroup G where
  carrier := {g | ∀ x ∈ points, g • x = x}
  one_mem' := by
    intro x _
    exact one_smul G x
  mul_mem' := by
    intro g h hg hh x hx
    rw [mul_smul, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    calc
      g⁻¹ • x = g⁻¹ • (g • x) := congrArg (fun z => g⁻¹ • z) (hg x hx).symm
      _ = x := inv_smul_smul g x

theorem mem_fixed {points : List X} {g : G} :
    g ∈ fixed points ↔ ∀ x ∈ points, g • x = x := Iff.rfl

@[simp] theorem fixed_nil : fixed (G := G) ([] : List X) = ⊤ := by
  ext g
  simp [mem_fixed]

private def stabilizerCons (points : List X) (v : X) :
    MulAction.stabilizer (fixed (G := G) points) v ≃ fixed (G := G) (v :: points) where
  toFun g := ⟨(g.1 : G), by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact g.2
    · exact g.1.2 x hx⟩
  invFun g := ⟨⟨(g : G), fun x hx => g.2 x (List.mem_cons_of_mem _ hx)⟩,
    g.2 v List.mem_cons_self⟩
  left_inv g := Subtype.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext rfl

/-- Counting a point orbit multiplies the order of the next pointwise stabilizer. -/
theorem card_step {points : List X} {v : X} (roster : Finset X)
    (h : ∀ w : X, w ∈ roster ↔ ∃ g : fixed (G := G) points, (g : G) • v = w) :
    Nat.card (fixed (G := G) points) =
      roster.card * Nat.card (fixed (G := G) (v :: points)) := by
  let H := fixed (G := G) points
  let eo : MulAction.orbit H v ≃ (↑roster : Type _) :=
    { toFun := fun w => ⟨w.1, (h w.1).mpr (MulAction.mem_orbit_iff.mp w.2)⟩
      invFun := fun w => ⟨w.1, MulAction.mem_orbit_iff.mpr ((h w.1).mp w.2)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    Nat.card H = Nat.card (MulAction.orbit H v × MulAction.stabilizer H v) :=
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H v).symm
    _ = Nat.card (MulAction.orbit H v) * Nat.card (MulAction.stabilizer H v) :=
      Nat.card_prod _ _
    _ = roster.card * Nat.card (fixed (G := G) (v :: points)) := by
      rw [Nat.card_congr eo, Nat.card_congr (stabilizerCons (G := G) points v)]
      simp [Nat.card_eq_fintype_card]

end RootGroupCount

open Matrix

namespace RootGroupCount

private def squareBlocks {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ :=
  Matrix.fromBlocks A 0 0 B

private theorem squareBlocks_mul {m n : ℕ} (A C : Matrix (Fin m) (Fin m) ℚ)
    (B D : Matrix (Fin n) (Fin n) ℚ) :
    squareBlocks A B * squareBlocks C D = squareBlocks (A*C) (B*D) := by
  simp [squareBlocks, Matrix.fromBlocks_multiply]

private def glBlocks {m n : ℕ} : GL (Fin m) ℚ × GL (Fin n) ℚ →* GL (Fin m ⊕ Fin n) ℚ where
  toFun g :=
    { val := squareBlocks (g.1 : Matrix (Fin m) (Fin m) ℚ) (g.2 : Matrix (Fin n) (Fin n) ℚ)
      inv := squareBlocks (↑(g.1⁻¹)) (↑(g.2⁻¹))
      val_inv := by
        rw [squareBlocks_mul]
        change squareBlocks (g.1.val * g.1.inv) (g.2.val * g.2.inv) = 1
        rw [g.1.val_inv, g.2.val_inv]
        exact Matrix.fromBlocks_one
      inv_val := by
        rw [squareBlocks_mul]
        change squareBlocks (g.1.inv * g.1.val) (g.2.inv * g.2.val) = 1
        rw [g.1.inv_val, g.2.inv_val]
        exact Matrix.fromBlocks_one }
  map_one' := by
    apply Units.ext
    exact Matrix.fromBlocks_one
  map_mul' g h := by
    apply Units.ext
    change squareBlocks ((g.1 * h.1 : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ)
        ((g.2 * h.2 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) =
      squareBlocks (↑g.1) (↑g.2) * squareBlocks (↑h.1) (↑h.2)
    rw [squareBlocks_mul]
    rfl

private theorem glBlocks_injective (m n : ℕ) : Function.Injective (@glBlocks m n) := by
  intro a b h
  have hm := congrArg Units.val h
  change squareBlocks a.1.val a.2.val = squareBlocks b.1.val b.2.val at hm
  apply Prod.ext
  · apply Units.ext
    simpa only [squareBlocks, Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hm
  · apply Units.ext
    simpa only [squareBlocks, Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hm

/-- Realize the product of two rational matrix groups by diagonal blocks. -/
theorem rationalBlockProduct {m n : ℕ} (A : Subgroup (GL (Fin m) ℚ))
    (B : Subgroup (GL (Fin n) ℚ)) :
    ∃ C : Subgroup (GL (Fin (m+n)) ℚ), Nat.card C = Nat.card A * Nat.card B := by
  let e := Matrix.reindexRingEquiv ℚ (finSumFinEquiv (m:=m) (n:=n))
  let re : GL (Fin m ⊕ Fin n) ℚ →* GL (Fin (m+n)) ℚ := Units.map e.toMonoidHom
  let inc : A × B →* GL (Fin m) ℚ × GL (Fin n) ℚ :=
    { toFun := fun g => (↑g.1, ↑g.2)
      map_one' := rfl
      map_mul' _ _ := rfl }
  let f := re.comp (glBlocks.comp inc)
  have hi : Function.Injective inc := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hf : Function.Injective f := (Units.map_injective e.injective).comp
    ((glBlocks_injective m n).comp hi)
  refine ⟨f.range, ?_⟩
  exact (Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans (Nat.card_prod _ _)

end RootGroupCount

namespace RootGroupCount

/-- Selecting distinct valid indices from a nodup list yields one representative per index. -/
theorem filtered_index_map_card {α : Type*} [DecidableEq α] (xs : List α)
    (nodup : xs.Nodup) (fallback : α) (p : ℕ → Bool) :
    (((List.range xs.length).filter p).map (fun i => xs[i]?.getD fallback)).toFinset.card =
      ((List.range xs.length).filter p).length := by
  have hinj : ∀ i ∈ (List.range xs.length).filter p, ∀ j ∈ (List.range xs.length).filter p,
      xs[i]?.getD fallback = xs[j]?.getD fallback → i = j := by
    intro i hi j hj he
    have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
    have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at he
    exact nodup.getElem_inj_iff.mp he
  have hn := List.Nodup.map_on hinj (List.nodup_range.filter p)
  rw [List.toFinset_card_of_nodup hn, List.length_map]

end RootGroupCount

namespace RationalRootGroups

open Matrix
open scoped Matrix

abbrev Row (n : ℕ) := Fin n → ℚ
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev GLQ (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

local instance {n : ℕ} : MulAction (GLQ n) (Row n) where
  smul g v := (g : Square n) *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul g h v := (Matrix.mulVec_mulVec v (g : Square n) (h : Square n)).symm

def form {n : ℕ} (Q : Square n) (v w : Row n) : ℚ :=
  v ⬝ᵥ (Q *ᵥ w)

def symmetries {n : ℕ} (Q : Square n) (roots : List (Row n)) : Subgroup (GLQ n) where
  carrier := {g | (∀ v w, form Q (g • v) (g • w) = form Q v w) ∧
    ∀ v, (g • v) ∈ roots ↔ v ∈ roots}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (_ ∧ _) at hg hh ⊢
    exact ⟨fun v w => by rw [mul_smul, mul_smul, hg.1, hh.1],
      fun v => by rw [mul_smul, hg.2, hh.2]⟩
  inv_mem' := by
    intro g hg
    change (_ ∧ _) at hg ⊢
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · simpa using (hg.1 (g⁻¹ • v) (g⁻¹ • w)).symm
    · simpa using (hg.2 (g⁻¹ • v)).symm

private theorem matrix_form {n : ℕ} {Q A : Square n}
    (h : Aᵀ * Q * A = Q) (v w : Row n) :
    form Q (A *ᵥ v) (A *ᵥ w) = form Q v w := by
  unfold form
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

def sparseMatrix {n : ℕ} (entries : Fin n → List (Fin n × ℚ)) : Square n :=
  fun i j => ((entries i).map fun (k, c) => if k = j then c else 0).sum

def sparseApply {n : ℕ} (entries : Fin n → List (Fin n × ℚ)) (v : Row n) : Row n :=
  fun i => ((entries i).map fun (k, c) => c * v k).sum

private theorem sparseMatrix_mulVec {n : ℕ} (entries : Fin n → List (Fin n × ℚ)) (v : Row n) :
    sparseMatrix entries *ᵥ v = sparseApply entries v := by
  funext i
  change (∑ j : Fin n, (((entries i).map fun (k,c) => if k = j then c else 0).sum) * v j) =
    ((entries i).map fun (k,c) => c * v k).sum
  induction entries i with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨k, c⟩ := p
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    rw [show (∑ j : Fin n, (if k = j then c else 0) * v j) = c * v k by
      simp [ite_mul]]

structure Move (n : ℕ) where
  entries : Fin n → List (Fin n × ℚ)
  images : Array ℕ

def Move.mat {n : ℕ} (m : Move n) : Square n := sparseMatrix m.entries

def rootAt {n : ℕ} (roots : List (Row n)) (j : ℕ) : Row n := roots[j]?.getD 0

lemma rootAt_mem {n : ℕ} {roots : List (Row n)} {i : ℕ} (hi : i < roots.length) :
    rootAt roots i ∈ roots := by
  simp [rootAt, List.getElem?_eq_getElem hi]

lemma exists_rootAt {n : ℕ} {roots : List (Row n)} {w : Row n} (hw : w ∈ roots) :
    ∃ i < roots.length, rootAt roots i = w := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
  exact ⟨i, hi, by simpa [rootAt, List.getElem?_eq_getElem hi] using he⟩

def target {n : ℕ} (roots : List (Row n)) (m : Move n) (i : ℕ) : ℕ :=
  m.images[i]?.getD roots.length

def checkMove {n : ℕ} (Q : Square n) (roots : List (Row n)) (m : Move n) : Bool :=
  decide (m.mat * m.mat = 1) && decide (m.matᵀ * Q * m.mat = Q) &&
    (List.range roots.length).all fun i =>
      decide (target roots m i < roots.length ∧
        sparseApply m.entries (rootAt roots i) = rootAt roots (target roots m i))

private theorem goodMove {n : ℕ} {Q : Square n} {roots : List (Row n)} {m : Move n}
    (hm : checkMove Q roots m = true) :
    ∃ g : symmetries Q roots, (↑(g : GLQ n) : Square n) = m.mat ∧
      ∀ i < roots.length, target roots m i < roots.length ∧
        g • rootAt roots i = rootAt roots (target roots m i) := by
  simp only [checkMove, Bool.and_eq_true_iff, decide_eq_true_eq] at hm
  obtain ⟨⟨hh, hQ⟩, hrows⟩ := hm
  let g : GLQ n := ⟨m.mat, m.mat, hh, hh⟩
  have hmap (v : Row n) (hv : v ∈ roots) : g • v ∈ roots := by
    obtain ⟨i, hi, rfl⟩ := exists_rootAt hv
    have hi' := List.all_eq_true.mp hrows i (List.mem_range.mpr hi)
    have hh' := of_decide_eq_true hi'
    change m.mat *ᵥ rootAt roots i ∈ roots
    rw [Move.mat, sparseMatrix_mulVec, hh'.2]
    exact rootAt_mem hh'.1
  have hinv (v : Row n) : g • (g • v) = v := by
    change m.mat *ᵥ (m.mat *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]
  refine ⟨⟨g, matrix_form hQ, fun v => ?_⟩, rfl, fun i hi => ?_⟩
  · exact ⟨fun hv => hinv v ▸ hmap _ hv, hmap v⟩
  · have h := of_decide_eq_true (List.all_eq_true.mp hrows i (List.mem_range.mpr hi))
    refine ⟨h.1, ?_⟩
    change m.mat *ᵥ rootAt roots i = _
    simpa only [Move.mat, sparseMatrix_mulVec] using h.2

def eligible {n : ℕ} (Q : Square n) (roots : List (Row n)) (fixed : List ℕ) (s i : ℕ) : Bool :=
  decide (form Q (rootAt roots i) (rootAt roots i) = form Q (rootAt roots s) (rootAt roots s)) &&
    fixed.all fun p => decide (form Q (rootAt roots i) (rootAt roots p) =
      form Q (rootAt roots s) (rootAt roots p))

def roster {n : ℕ} (Q : Square n) (roots : List (Row n)) (fixed : List ℕ) (s : ℕ) :
    Finset (Row n) :=
  (((List.range roots.length).filter (eligible Q roots fixed s)).map (rootAt roots)).toFinset

def rootCode {n : ℕ} (v : Row n) : ℤ :=
  (List.ofFn fun i : Fin n => (5 : ℤ) ^ i.val * (v i).num).sum

structure Witness where
  dest : ℕ
  word : List ℕ

def walk {n : ℕ} (roots : List (Row n)) (moves : List (Move n)) (fixed : List ℕ) :
    List ℕ → ℕ → Option ℕ
  | [], i => some i
  | k :: w, i =>
    match moves[k]? with
    | none => none
    | some m =>
      if fixed.all (fun p => target roots m p == p) then
        walk roots moves fixed w (target roots m i)
      else none

def checkOrbit {n : ℕ} (Q : Square n) (roots : List (Row n))
    (moves : List (Move n)) (fixed : List ℕ) (s : ℕ) (ws : List Witness) : Bool :=
  decide (ws.map Witness.dest = (List.range roots.length).filter (eligible Q roots fixed s)) &&
    ws.all fun w => walk roots moves fixed w.word s == some w.dest

private theorem walk_sound {n : ℕ} {Q : Square n} {roots : List (Row n)}
    {moves : List (Move n)} (hm : moves.all (checkMove Q roots) = true)
    {fixed : List ℕ} (hfixed : ∀ i ∈ fixed, i < roots.length)
    {word : List ℕ} {start dest : ℕ} (hstart : start < roots.length)
    (hw : walk roots moves fixed word start = some dest) :
    ∃ g : RootGroupCount.fixed (G := symmetries Q roots) (fixed.map (rootAt roots)),
      (g : symmetries Q roots) • rootAt roots start = rootAt roots dest := by
  induction word generalizing start with
  | nil =>
    have h : start = dest := Option.some.inj hw
    exact ⟨1, by simp [h]⟩
  | cons k word ih =>
    obtain ⟨m, hindex⟩ : ∃ m, moves[k]? = some m := by
      cases e : moves[k]? with
      | none => simp [walk, e] at hw
      | some m => exact ⟨m, rfl⟩
    have hgood := List.all_eq_true.mp hm m (List.mem_of_getElem? hindex)
    obtain ⟨g, -, hg⟩ := goodMove hgood
    have hb : fixed.all (fun p => target roots m p == p) = true := by
      by_contra hf
      simp [walk, hindex, hf] at hw
    have hfix : g ∈ RootGroupCount.fixed (fixed.map (rootAt roots)) := by
      apply RootGroupCount.mem_fixed.mpr
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      have he := beq_iff_eq.mp (List.all_eq_true.mp hb p hp)
      exact (hg p (hfixed p hp)).2.trans (congrArg (rootAt roots) he)
    obtain ⟨g', hg'⟩ := ih (hg start hstart).1 (by simpa [walk, hindex, hb] using hw)
    refine ⟨g' * ⟨g, hfix⟩, ?_⟩
    change (↑g' * g : symmetries Q roots) • rootAt roots start = _
    rw [mul_smul, (hg start hstart).2, hg']

theorem count_step {n : ℕ} {Q : Square n} {roots : List (Row n)}
    {moves : List (Move n)} (hm : moves.all (checkMove Q roots) = true)
    {fixed : List ℕ} (hfixed : ∀ i ∈ fixed, i < roots.length)
    {s : ℕ} (hs : s < roots.length) {ws : List Witness}
    (hc : checkOrbit Q roots moves fixed s ws = true) :
    Nat.card (RootGroupCount.fixed (G := symmetries Q roots) (fixed.map (rootAt roots))) =
      (roster Q roots fixed s).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots) ((s::fixed).map (rootAt roots))) := by
  apply RootGroupCount.card_step
  intro v
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have he := Bool.and_eq_true_iff.mp hc
    have hi' : i ∈ ws.map Witness.dest := (of_decide_eq_true he.1).symm ▸ hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi'
    exact walk_sound hm hfixed hs (beq_iff_eq.mp (List.all_eq_true.mp he.2 w hw))
  · rintro ⟨g, rfl⟩
    have hg := (g : symmetries Q roots).property
    have hfix := RootGroupCount.mem_fixed.mp g.property
    obtain ⟨i, hi, he⟩ := exists_rootAt ((hg.2 _).2 (rootAt_mem hs))
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩, he⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by rw [he]; exact hg.1 _ _), List.all_eq_true.mpr ?_⟩
    intro p hp
    apply decide_eq_true
    have hv := hfix (rootAt roots p) (List.mem_map_of_mem hp)
    rw [he]
    calc
      form Q (↑g • rootAt roots s) (rootAt roots p) =
          form Q (↑g • rootAt roots s) (↑g • rootAt roots p) :=
        congrArg (form Q (↑g • rootAt roots s)) hv.symm
      _ = form Q (rootAt roots s) (rootAt roots p) := hg.1 _ _

theorem card_final {n : ℕ} {Q : Square n} {roots : List (Row n)}
    {fixed : List ℕ} (basis : Fin n → Row n) (hb : ∀ i, basis i ∈ fixed.map (rootAt roots))
    (B : Square n) (hinv : (Matrix.of fun i j => basis j i) * B = 1) :
    Nat.card (RootGroupCount.fixed (G := symmetries Q roots) (fixed.map (rootAt roots))) = 1 := by
  classical
  let R := RootGroupCount.fixed (G := symmetries Q roots) (fixed.map (rootAt roots))
  have hu (g : R) : g = 1 := by
    have he (i : Fin n) := RootGroupCount.mem_fixed.mp g.property (basis i) (hb i)
    have hM : (↑(↑(g : symmetries Q roots) : GLQ n) : Square n) * (Matrix.of fun i j => basis j i) =
        (Matrix.of fun i j => basis j i) := by
      ext i j
      exact congrFun (he j) i
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    have h := congrArg (fun A : Square n => A * B) hM
    rwa [Matrix.mul_assoc, hinv, mul_one] at h
  let : Unique R := ⟨⟨1⟩, hu⟩
  exact Nat.card_unique

end RationalRootGroups

open Matrix RationalRootGroups

namespace RootA2

def Q : Square 2 := !![2, -1;
    -1, 2]

def roots : List (Row 2) := [
  ![-1, -1],
  ![-1, 0],
  ![0, -1],
  ![0, 1],
  ![1, 0],
  ![1, 1]
]

def rootCodes : List ℤ := [
  -6, -1, -5, 5, 1, 6
]

def move0 : Move 2 :=
  ⟨![
    [(1, 1)],
    [(0, 1)]
  ], #[
    0, 2, 1, 4, 3, 5
  ]⟩

def move1 : Move 2 :=
  ⟨![
    [(1, -1)],
    [(0, -1)]
  ], #[
    5, 3, 4, 1, 2, 0
  ]⟩

def move2 : Move 2 :=
  ⟨![
    [(0, -1), (1, 1)],
    [(1, 1)]
  ], #[
    2, 4, 0, 5, 1, 3
  ]⟩

def moves : List (Move 2) := [move0, move1, move2]

def orbit0 : List Witness := [
  ⟨0, []⟩,
  ⟨1, [2, 0]⟩,
  ⟨2, [2]⟩,
  ⟨3, [1, 2]⟩,
  ⟨4, [2, 1]⟩,
  ⟨5, [1]⟩
]

def orbit1 : List Witness := [
  ⟨1, []⟩,
  ⟨2, [0]⟩
]

def inverse : Square 2 := !![0, -1;
    -1, 1]

def basisIndices : Fin 2 → ℕ := ![0, 1]

def basis (i : Fin 2) : Row 2 := rootAt roots (basisIndices i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rootsNodup : roots.Nodup := by
  have encode : roots.map rootCode = rootCodes := by decide +kernel
  exact List.Nodup.of_map rootCode (encode.symm ▸ (by decide +kernel : rootCodes.Nodup))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move0Checked : checkMove Q roots move0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move1Checked : checkMove Q roots move1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move2Checked : checkMove Q roots move2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem movesChecked : moves.all (checkMove Q roots) = true := by
  simp only [moves, List.all_cons, List.all_nil,
    move0Checked, move1Checked, move2Checked, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit0Checked : checkOrbit Q roots moves [] 0 orbit0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster0Card : (roster Q roots [] 0).card = 6 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [] 0)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 6
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [] 0)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit1Checked : checkOrbit Q roots moves [0] 1 orbit1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster1Card : (roster Q roots [0] 1).card = 2 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [0] 1)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 2
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [0] 1)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inverseChecked : (Matrix.of fun i j => basis j i) * inverse = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem order : Nat.card (symmetries Q roots) = 12 := by
  have step0 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([].map (rootAt roots))) = (roster Q roots [] 0).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 0) ?_ (by decide +kernel) orbit0Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step1 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([0].map (rootAt roots))) = (roster Q roots [0] 1).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 1) ?_ (by decide +kernel) orbit1Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have last : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([1, 0].map (rootAt roots))) = 1 := by
    apply card_final basis ?_ inverse inverseChecked
    intro i
    exact List.mem_map_of_mem (show basisIndices i ∈ ([1, 0] : List ℕ) by
      fin_cases i <;> decide)
  have ht : Nat.card (symmetries Q roots) =
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots) ([] : List (Row 2))) := by
    rw [RootGroupCount.fixed_nil]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  rw [ht]
  change Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
    (([] : List ℕ).map (rootAt roots))) = 12
  rw [step0, step1, last,
    roster0Card, roster1Card]

end RootA2

open Matrix RationalRootGroups

namespace RootF4

def Q : Square 4 := !![1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1]

def roots : List (Row 4) := [
  ![-2, -2, 0, 0],
  ![-2, 0, -2, 0],
  ![-2, 0, 0, -2],
  ![-2, 0, 0, 0],
  ![-2, 0, 0, 2],
  ![-2, 0, 2, 0],
  ![-2, 2, 0, 0],
  ![-1, -1, -1, -1],
  ![-1, -1, -1, 1],
  ![-1, -1, 1, -1],
  ![-1, -1, 1, 1],
  ![-1, 1, -1, -1],
  ![-1, 1, -1, 1],
  ![-1, 1, 1, -1],
  ![-1, 1, 1, 1],
  ![0, -2, -2, 0],
  ![0, -2, 0, -2],
  ![0, -2, 0, 0],
  ![0, -2, 0, 2],
  ![0, -2, 2, 0],
  ![0, 0, -2, -2],
  ![0, 0, -2, 0],
  ![0, 0, -2, 2],
  ![0, 0, 0, -2],
  ![0, 0, 0, 2],
  ![0, 0, 2, -2],
  ![0, 0, 2, 0],
  ![0, 0, 2, 2],
  ![0, 2, -2, 0],
  ![0, 2, 0, -2],
  ![0, 2, 0, 0],
  ![0, 2, 0, 2],
  ![0, 2, 2, 0],
  ![1, -1, -1, -1],
  ![1, -1, -1, 1],
  ![1, -1, 1, -1],
  ![1, -1, 1, 1],
  ![1, 1, -1, -1],
  ![1, 1, -1, 1],
  ![1, 1, 1, -1],
  ![1, 1, 1, 1],
  ![2, -2, 0, 0],
  ![2, 0, -2, 0],
  ![2, 0, 0, -2],
  ![2, 0, 0, 0],
  ![2, 0, 0, 2],
  ![2, 0, 2, 0],
  ![2, 2, 0, 0]
]

def rootCodes : List ℤ := [
  -12, -52, -252, -2, 248, 48, 8, -156, 94, -106, 144, -146, 104, -96, 154, -60, -260, -10,
  240, 40, -300, -50, 200, -250, 250, -200, 50, 300, -40, -240, 10, 260, 60, -154, 96, -104,
  146, -144, 106, -94, 156, -8, -48, -248, 2, 252, 52, 12
]

def move0 : Move 4 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, -1)]
  ], #[
    0, 1, 4, 3, 2, 5, 6, 8, 7, 10, 9, 12, 11, 14, 13, 15, 18, 17, 16, 19, 22, 21, 20, 24,
    23, 27, 26, 25, 28, 31, 30, 29, 32, 34, 33, 36, 35, 38, 37, 40, 39, 41, 42, 45, 44, 43, 46, 47
  ]⟩

def move1 : Move 4 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(3, -1)],
    [(2, -1)]
  ], #[
    0, 4, 5, 3, 1, 2, 6, 10, 8, 9, 7, 14, 12, 13, 11, 18, 19, 17, 15, 16, 27, 24, 22, 26,
    21, 25, 23, 20, 31, 32, 30, 28, 29, 36, 34, 35, 33, 40, 38, 39, 37, 41, 45, 46, 44, 42, 43, 47
  ]⟩

def move2 : Move 4 :=
  ⟨![
    [(1, 1)],
    [(0, 1)],
    [(2, 1)],
    [(3, 1)]
  ], #[
    0, 15, 16, 17, 18, 19, 41, 7, 8, 9, 10, 33, 34, 35, 36, 1, 2, 3, 4, 5, 20, 21, 22, 23,
    24, 25, 26, 27, 42, 43, 44, 45, 46, 11, 12, 13, 14, 37, 38, 39, 40, 6, 28, 29, 30, 31, 32, 47
  ]⟩

def move3 : Move 4 :=
  ⟨![
    [(0, (1 / 2)), (1, (1 / 2)), (2, (-1 / 2)), (3, (-1 / 2))],
    [(0, (1 / 2)), (1, (1 / 2)), (2, (1 / 2)), (3, (1 / 2))],
    [(0, (-1 / 2)), (1, (1 / 2)), (2, (1 / 2)), (3, (-1 / 2))],
    [(0, (-1 / 2)), (1, (1 / 2)), (2, (-1 / 2)), (3, (1 / 2))]
  ], #[
    0, 18, 19, 10, 4, 5, 27, 17, 8, 9, 3, 36, 24, 26, 14, 15, 16, 7, 1, 2, 41, 34, 22, 35,
    12, 25, 13, 6, 45, 46, 40, 31, 32, 33, 21, 23, 11, 44, 38, 39, 30, 20, 42, 43, 37, 28, 29, 47
  ]⟩

def move4 : Move 4 :=
  ⟨![
    [(1, -1)],
    [(0, -1)],
    [(2, 1)],
    [(3, 1)]
  ], #[
    47, 28, 29, 30, 31, 32, 6, 37, 38, 39, 40, 11, 12, 13, 14, 42, 43, 44, 45, 46, 20, 21, 22, 23,
    24, 25, 26, 27, 1, 2, 3, 4, 5, 33, 34, 35, 36, 7, 8, 9, 10, 41, 15, 16, 17, 18, 19, 0
  ]⟩

def move5 : Move 4 :=
  ⟨![
    [(2, -1)],
    [(1, 1)],
    [(0, -1)],
    [(3, 1)]
  ], #[
    19, 46, 25, 26, 27, 5, 32, 35, 36, 9, 10, 39, 40, 13, 14, 41, 16, 17, 18, 0, 43, 44, 45, 23,
    24, 2, 3, 4, 47, 29, 30, 31, 6, 33, 34, 7, 8, 37, 38, 11, 12, 15, 42, 20, 21, 22, 1, 28
  ]⟩

def moves : List (Move 4) := [move0, move1, move2, move3, move4, move5]

def orbit0 : List Witness := [
  ⟨0, []⟩,
  ⟨1, [4, 5, 4]⟩,
  ⟨2, [5, 3]⟩,
  ⟨4, [5, 3, 0]⟩,
  ⟨5, [5, 2]⟩,
  ⟨6, [5, 2, 4, 5]⟩,
  ⟨15, [4, 5, 2, 4]⟩,
  ⟨16, [5, 1]⟩,
  ⟨18, [5, 1, 0]⟩,
  ⟨19, [5]⟩,
  ⟨20, [5, 1, 4, 5]⟩,
  ⟨22, [4, 5, 3, 5]⟩,
  ⟨25, [5, 3, 5]⟩,
  ⟨27, [5, 3, 0, 5]⟩,
  ⟨28, [4, 5]⟩,
  ⟨29, [5, 3, 4]⟩,
  ⟨31, [4, 5, 1]⟩,
  ⟨32, [5, 2, 4]⟩,
  ⟨41, [4, 5, 2, 4, 5]⟩,
  ⟨42, [4, 5, 2]⟩,
  ⟨43, [5, 1, 4]⟩,
  ⟨45, [4, 5, 3]⟩,
  ⟨46, [5, 4]⟩,
  ⟨47, [4]⟩
]

def orbit1 : List Witness := [
  ⟨3, []⟩,
  ⟨7, [2, 3]⟩,
  ⟨8, [2, 3, 0]⟩,
  ⟨9, [3, 0]⟩,
  ⟨10, [3]⟩,
  ⟨17, [2]⟩
]

def orbit2 : List Witness := [
  ⟨1, []⟩,
  ⟨2, [1, 0]⟩,
  ⟨4, [1]⟩,
  ⟨5, [1, 0, 1]⟩
]

def orbit3 : List Witness := [
  ⟨2, []⟩,
  ⟨4, [0]⟩
]

def inverse : Square 4 := !![0, (-1 / 2), 0, 0;
    (-1 / 2), (1 / 2), (1 / 2), (1 / 2);
    0, 0, (-1 / 2), 0;
    0, 0, 0, (-1 / 2)]

def basisIndices : Fin 4 → ℕ := ![0, 3, 1, 2]

def basis (i : Fin 4) : Row 4 := rootAt roots (basisIndices i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rootsNodup : roots.Nodup := by
  have encode : roots.map rootCode = rootCodes := by decide +kernel
  exact List.Nodup.of_map rootCode (encode.symm ▸ (by decide +kernel : rootCodes.Nodup))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move0Checked : checkMove Q roots move0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move1Checked : checkMove Q roots move1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move2Checked : checkMove Q roots move2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move3Checked : checkMove Q roots move3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move4Checked : checkMove Q roots move4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move5Checked : checkMove Q roots move5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem movesChecked : moves.all (checkMove Q roots) = true := by
  simp only [moves, List.all_cons, List.all_nil,
    move0Checked, move1Checked, move2Checked, move3Checked, move4Checked, move5Checked, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit0Checked : checkOrbit Q roots moves [] 0 orbit0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster0Card : (roster Q roots [] 0).card = 24 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [] 0)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 24
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [] 0)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 24 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit1Checked : checkOrbit Q roots moves [0] 3 orbit1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster1Card : (roster Q roots [0] 3).card = 6 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [0] 3)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 6
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [0] 3)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit2Checked : checkOrbit Q roots moves [3, 0] 1 orbit2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster2Card : (roster Q roots [3, 0] 1).card = 4 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [3, 0] 1)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 4
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [3, 0] 1)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit3Checked : checkOrbit Q roots moves [1, 3, 0] 2 orbit3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster3Card : (roster Q roots [1, 3, 0] 2).card = 2 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [1, 3, 0] 2)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 2
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [1, 3, 0] 2)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inverseChecked : (Matrix.of fun i j => basis j i) * inverse = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem order : Nat.card (symmetries Q roots) = 1152 := by
  have step0 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([].map (rootAt roots))) = (roster Q roots [] 0).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 0) ?_ (by decide +kernel) orbit0Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step1 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([0].map (rootAt roots))) = (roster Q roots [0] 3).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([3, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 3) ?_ (by decide +kernel) orbit1Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step2 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([3, 0].map (rootAt roots))) = (roster Q roots [3, 0] 1).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([1, 3, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 1) ?_ (by decide +kernel) orbit2Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([3, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step3 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([1, 3, 0].map (rootAt roots))) = (roster Q roots [1, 3, 0] 2).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([2, 1, 3, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 2) ?_ (by decide +kernel) orbit3Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([1, 3, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have last : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([2, 1, 3, 0].map (rootAt roots))) = 1 := by
    apply card_final basis ?_ inverse inverseChecked
    intro i
    exact List.mem_map_of_mem (show basisIndices i ∈ ([2, 1, 3, 0] : List ℕ) by
      fin_cases i <;> decide)
  have ht : Nat.card (symmetries Q roots) =
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots) ([] : List (Row 4))) := by
    rw [RootGroupCount.fixed_nil]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  rw [ht]
  change Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
    (([] : List ℕ).map (rootAt roots))) = 1152
  rw [step0, step1, step2, step3, last,
    roster0Card, roster1Card, roster2Card, roster3Card]

end RootF4

open Matrix RationalRootGroups

namespace RootE6

def Q : Square 6 := !![3, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1]

def roots : List (Row 6) := [
  ![-1, -1, -1, -1, -1, -1],
  ![-1, -1, -1, -1, 1, 1],
  ![-1, -1, -1, 1, -1, 1],
  ![-1, -1, -1, 1, 1, -1],
  ![-1, -1, 1, -1, -1, 1],
  ![-1, -1, 1, -1, 1, -1],
  ![-1, -1, 1, 1, -1, -1],
  ![-1, -1, 1, 1, 1, 1],
  ![-1, 1, -1, -1, -1, 1],
  ![-1, 1, -1, -1, 1, -1],
  ![-1, 1, -1, 1, -1, -1],
  ![-1, 1, -1, 1, 1, 1],
  ![-1, 1, 1, -1, -1, -1],
  ![-1, 1, 1, -1, 1, 1],
  ![-1, 1, 1, 1, -1, 1],
  ![-1, 1, 1, 1, 1, -1],
  ![0, -2, -2, 0, 0, 0],
  ![0, -2, 0, -2, 0, 0],
  ![0, -2, 0, 0, -2, 0],
  ![0, -2, 0, 0, 0, -2],
  ![0, -2, 0, 0, 0, 2],
  ![0, -2, 0, 0, 2, 0],
  ![0, -2, 0, 2, 0, 0],
  ![0, -2, 2, 0, 0, 0],
  ![0, 0, -2, -2, 0, 0],
  ![0, 0, -2, 0, -2, 0],
  ![0, 0, -2, 0, 0, -2],
  ![0, 0, -2, 0, 0, 2],
  ![0, 0, -2, 0, 2, 0],
  ![0, 0, -2, 2, 0, 0],
  ![0, 0, 0, -2, -2, 0],
  ![0, 0, 0, -2, 0, -2],
  ![0, 0, 0, -2, 0, 2],
  ![0, 0, 0, -2, 2, 0],
  ![0, 0, 0, 0, -2, -2],
  ![0, 0, 0, 0, -2, 2],
  ![0, 0, 0, 0, 2, -2],
  ![0, 0, 0, 0, 2, 2],
  ![0, 0, 0, 2, -2, 0],
  ![0, 0, 0, 2, 0, -2],
  ![0, 0, 0, 2, 0, 2],
  ![0, 0, 0, 2, 2, 0],
  ![0, 0, 2, -2, 0, 0],
  ![0, 0, 2, 0, -2, 0],
  ![0, 0, 2, 0, 0, -2],
  ![0, 0, 2, 0, 0, 2],
  ![0, 0, 2, 0, 2, 0],
  ![0, 0, 2, 2, 0, 0],
  ![0, 2, -2, 0, 0, 0],
  ![0, 2, 0, -2, 0, 0],
  ![0, 2, 0, 0, -2, 0],
  ![0, 2, 0, 0, 0, -2],
  ![0, 2, 0, 0, 0, 2],
  ![0, 2, 0, 0, 2, 0],
  ![0, 2, 0, 2, 0, 0],
  ![0, 2, 2, 0, 0, 0],
  ![1, -1, -1, -1, -1, 1],
  ![1, -1, -1, -1, 1, -1],
  ![1, -1, -1, 1, -1, -1],
  ![1, -1, -1, 1, 1, 1],
  ![1, -1, 1, -1, -1, -1],
  ![1, -1, 1, -1, 1, 1],
  ![1, -1, 1, 1, -1, 1],
  ![1, -1, 1, 1, 1, -1],
  ![1, 1, -1, -1, -1, -1],
  ![1, 1, -1, -1, 1, 1],
  ![1, 1, -1, 1, -1, 1],
  ![1, 1, -1, 1, 1, -1],
  ![1, 1, 1, -1, -1, 1],
  ![1, 1, 1, -1, 1, -1],
  ![1, 1, 1, 1, -1, -1],
  ![1, 1, 1, 1, 1, 1]
]

def rootCodes : List ℤ := [
  -3906, 3594, 2594, -2406, 2394, -2606, -3606, 3894, 2354, -2646, -3646, 3854, -3846, 3654, 2654, -2346, -60, -260,
  -1260, -6260, 6240, 1240, 240, 40, -300, -1300, -6300, 6200, 1200, 200, -1500, -6500, 6000, 1000, -7500, 5000,
  -5000, 7500, -1000, -6000, 6500, 1500, -200, -1200, -6200, 6300, 1300, 300, -40, -240, -1240, -6240, 6260, 1260,
  260, 60, 2346, -2654, -3654, 3846, -3854, 3646, 2646, -2354, -3894, 3606, 2606, -2394, 2406, -2594, -3594, 3906
]

def move0 : Move 6 :=
  ⟨![
    [(0, 1)],
    [(2, 1)],
    [(1, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)]
  ], #[
    0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 29, 48,
    17, 18, 19, 20, 21, 22, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 49, 50, 51, 52, 53, 54,
    23, 42, 43, 44, 45, 46, 47, 55, 56, 57, 58, 59, 64, 65, 66, 67, 60, 61, 62, 63, 68, 69, 70, 71
  ]⟩

def move1 : Move 6 :=
  ⟨![
    [(0, (1 / 2)), (1, (1 / 2))],
    [(0, (3 / 2)), (1, (-1 / 2))],
    [(2, (1 / 2)), (3, (1 / 2)), (4, (1 / 2)), (5, (-1 / 2))],
    [(2, (1 / 2)), (3, (1 / 2)), (4, (-1 / 2)), (5, (1 / 2))],
    [(2, (1 / 2)), (3, (-1 / 2)), (4, (1 / 2)), (5, (1 / 2))],
    [(2, (-1 / 2)), (3, (1 / 2)), (4, (1 / 2)), (5, (1 / 2))]
  ], #[
    0, 1, 2, 4, 3, 5, 6, 7, 16, 17, 18, 20, 19, 21, 22, 23, 8, 9, 10, 12, 11, 13, 14, 15,
    24, 25, 30, 27, 32, 35, 26, 31, 28, 33, 34, 29, 42, 37, 38, 43, 40, 45, 36, 39, 44, 41, 46, 47,
    56, 57, 58, 60, 59, 61, 62, 63, 48, 49, 50, 52, 51, 53, 54, 55, 64, 65, 66, 68, 67, 69, 70, 71
  ]⟩

def move2 : Move 6 :=
  ⟨![
    [(0, 1)],
    [(3, 1)],
    [(2, 1)],
    [(1, 1)],
    [(4, 1)],
    [(5, 1)]
  ], #[
    0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 24, 17, 30, 31, 32, 33, 49, 42,
    16, 25, 26, 27, 28, 48, 18, 19, 20, 21, 34, 35, 36, 37, 50, 51, 52, 53, 23, 43, 44, 45, 46, 55,
    29, 22, 38, 39, 40, 41, 54, 47, 56, 57, 64, 65, 60, 61, 68, 69, 58, 59, 66, 67, 62, 63, 70, 71
  ]⟩

def move3 : Move 6 :=
  ⟨![
    [(0, 1)],
    [(5, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(1, 1)]
  ], #[
    0, 9, 10, 3, 12, 5, 6, 15, 8, 1, 2, 11, 4, 13, 14, 7, 26, 31, 34, 19, 51, 36, 39, 44,
    24, 25, 16, 48, 28, 29, 30, 17, 49, 33, 18, 50, 21, 53, 38, 22, 54, 41, 42, 43, 23, 55, 46, 47,
    27, 32, 35, 20, 52, 37, 40, 45, 64, 57, 58, 67, 60, 69, 70, 63, 56, 65, 66, 59, 68, 61, 62, 71
  ]⟩

def move4 : Move 6 :=
  ⟨![
    [(0, 1)],
    [(2, -1)],
    [(1, -1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)]
  ], #[
    12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 55, 42, 43, 44, 45, 46, 47, 23,
    49, 50, 51, 52, 53, 54, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 17, 18, 19, 20, 21, 22,
    48, 24, 25, 26, 27, 28, 29, 16, 68, 69, 70, 71, 60, 61, 62, 63, 64, 65, 66, 67, 56, 57, 58, 59
  ]⟩

def moves : List (Move 6) := [move0, move1, move2, move3, move4]

def orbit0 : List Witness := [
  ⟨0, []⟩,
  ⟨1, [4, 3, 1, 2, 3]⟩,
  ⟨2, [4, 2, 0, 3]⟩,
  ⟨3, [4, 3, 1]⟩,
  ⟨4, [4, 3]⟩,
  ⟨5, [4, 3, 1, 2, 0]⟩,
  ⟨6, [4, 2]⟩,
  ⟨7, [4, 3, 1, 4, 3]⟩,
  ⟨8, [4, 3, 0]⟩,
  ⟨9, [4, 3, 1, 2]⟩,
  ⟨10, [4, 2, 0]⟩,
  ⟨11, [4, 1, 0, 4, 3, 1]⟩,
  ⟨12, [4]⟩,
  ⟨13, [4, 3, 1, 2, 3, 4]⟩,
  ⟨14, [4, 2, 0, 3, 4]⟩,
  ⟨15, [4, 3, 1, 4]⟩,
  ⟨16, [4, 1, 0, 3]⟩,
  ⟨17, [4, 1, 2, 3]⟩,
  ⟨18, [4, 2, 0, 1]⟩,
  ⟨19, [4, 1]⟩,
  ⟨20, [4, 1, 0, 4, 3]⟩,
  ⟨21, [4, 1, 2, 3, 4, 1, 3]⟩,
  ⟨22, [4, 1, 0, 4, 2, 3]⟩,
  ⟨23, [4, 1, 4, 3]⟩,
  ⟨24, [4, 1, 0, 3, 2]⟩,
  ⟨25, [4, 2, 0, 1, 0]⟩,
  ⟨26, [4, 1, 0]⟩,
  ⟨27, [4, 1, 0, 4, 3, 0]⟩,
  ⟨28, [4, 1, 0, 4, 3, 2, 1]⟩,
  ⟨29, [4, 1, 4, 3, 0, 2]⟩,
  ⟨30, [4, 1, 0, 1]⟩,
  ⟨31, [4, 1, 2]⟩,
  ⟨32, [4, 1, 0, 4, 3, 2]⟩,
  ⟨33, [4, 1, 2, 3, 4, 1, 3, 2]⟩,
  ⟨34, [4, 2, 0, 1, 3]⟩,
  ⟨35, [4, 1, 4, 3, 0, 2, 1]⟩,
  ⟨36, [4, 1, 2, 3, 4, 1]⟩,
  ⟨37, [4, 1, 0, 3, 4, 3, 1, 2, 3]⟩,
  ⟨38, [4, 2, 0, 1, 0, 4, 2]⟩,
  ⟨39, [4, 1, 0, 4, 2]⟩,
  ⟨40, [4, 1, 0, 3, 4, 2, 0, 3]⟩,
  ⟨41, [4, 1, 0, 3, 4, 3, 1]⟩,
  ⟨42, [4, 1, 2, 3, 4]⟩,
  ⟨43, [4, 2, 0, 1, 4]⟩,
  ⟨44, [4, 1, 4]⟩,
  ⟨45, [4, 1, 0, 3, 4, 3]⟩,
  ⟨46, [4, 1, 2, 3, 4, 1, 3, 4]⟩,
  ⟨47, [4, 1, 0, 3, 4, 2]⟩,
  ⟨48, [4, 1, 4, 3, 0]⟩,
  ⟨49, [4, 1, 0, 3, 2, 4]⟩,
  ⟨50, [4, 2, 0, 1, 0, 4]⟩,
  ⟨51, [4, 1, 0, 4]⟩,
  ⟨52, [4, 1, 0, 3, 4, 3, 0]⟩,
  ⟨53, [4, 1, 0, 3, 4, 3, 1, 2]⟩,
  ⟨54, [4, 1, 0, 3, 4, 2, 0]⟩,
  ⟨55, [4, 1, 0, 3, 4]⟩,
  ⟨56, [4, 1, 4, 3, 0, 1]⟩,
  ⟨57, [4, 1, 0, 3, 2, 4, 1]⟩,
  ⟨58, [4, 1, 0, 4, 1, 0, 2]⟩,
  ⟨59, [4, 1, 0, 3, 4, 1, 0, 3]⟩,
  ⟨60, [4, 1, 0, 4, 1]⟩,
  ⟨61, [4, 1, 0, 3, 4, 1, 2, 3]⟩,
  ⟨62, [4, 1, 0, 3, 4, 2, 0, 1]⟩,
  ⟨63, [4, 1, 0, 3, 4, 1]⟩,
  ⟨64, [4, 1, 0, 4, 1, 0]⟩,
  ⟨65, [4, 1, 0, 3, 4, 1, 0, 3, 2]⟩,
  ⟨66, [4, 1, 0, 3, 4, 2, 0, 1, 0]⟩,
  ⟨67, [4, 1, 0, 3, 4, 1, 0]⟩,
  ⟨68, [4, 1, 4, 3, 0, 1, 4]⟩,
  ⟨69, [4, 1, 0, 3, 4, 1, 2]⟩,
  ⟨70, [4, 1, 0, 4, 1, 0, 2, 4]⟩,
  ⟨71, [4, 1, 0, 3, 4, 1, 0, 3, 4]⟩
]

def orbit1 : List Witness := [
  ⟨1, []⟩,
  ⟨2, [3, 2, 1, 0, 2]⟩,
  ⟨3, [3, 2]⟩,
  ⟨4, [3, 2, 1]⟩,
  ⟨5, [3, 0]⟩,
  ⟨6, [3, 2, 1, 3, 2]⟩,
  ⟨8, [3, 2, 1, 0]⟩,
  ⟨9, [3]⟩,
  ⟨10, [3, 2, 1, 0, 2, 3]⟩,
  ⟨12, [3, 2, 1, 3]⟩,
  ⟨16, [3, 1, 0, 2]⟩,
  ⟨17, [3, 1]⟩,
  ⟨18, [3, 1, 0, 2, 3, 1, 2]⟩,
  ⟨19, [3, 1, 3, 2]⟩,
  ⟨24, [3, 1, 0]⟩,
  ⟨25, [3, 1, 0, 2, 3, 1, 2, 0]⟩,
  ⟨26, [3, 1, 0, 2, 3]⟩,
  ⟨30, [3, 1, 0, 2, 3, 1]⟩,
  ⟨31, [3, 1, 3]⟩,
  ⟨34, [3, 1, 0, 2, 3, 1, 2, 3]⟩
]

def orbit2 : List Witness := [
  ⟨2, []⟩,
  ⟨3, [2, 0, 1]⟩,
  ⟨4, [2, 0]⟩,
  ⟨5, [2, 0, 1, 2, 0]⟩,
  ⟨8, [2]⟩,
  ⟨9, [2, 0, 1, 2]⟩,
  ⟨16, [2, 1]⟩,
  ⟨17, [2, 1, 2, 0]⟩,
  ⟨24, [2, 1, 2]⟩
]

def orbit3 : List Witness := [
  ⟨3, []⟩,
  ⟨4, [1]⟩,
  ⟨8, [1, 0]⟩,
  ⟨16, [1, 0, 1]⟩
]

def orbit4 : List Witness := [
  ⟨12, []⟩
]

def orbit5 : List Witness := [
  ⟨4, []⟩,
  ⟨8, [0]⟩
]

def inverse : Square 6 := !![(1 / 4), (-1 / 4), (-1 / 4), (-1 / 4), (-1 / 4), (-1 / 4);
    (-1 / 4), (1 / 4), (-1 / 4), (-1 / 4), (1 / 4), (1 / 4);
    (-1 / 4), (1 / 4), (-1 / 4), (1 / 4), (-1 / 4), (1 / 4);
    (-1 / 4), (-1 / 4), (1 / 4), (1 / 4), (1 / 4), (-1 / 4);
    (-1 / 2), (1 / 2), 0, 0, 0, 0;
    0, (-1 / 2), (1 / 2), 0, 0, 0]

def basisIndices : Fin 6 → ℕ := ![0, 1, 2, 3, 12, 4]

def basis (i : Fin 6) : Row 6 := rootAt roots (basisIndices i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rootsNodup : roots.Nodup := by
  have encode : roots.map rootCode = rootCodes := by decide +kernel
  exact List.Nodup.of_map rootCode (encode.symm ▸ (by decide +kernel : rootCodes.Nodup))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move0Checked : checkMove Q roots move0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move1Checked : checkMove Q roots move1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move2Checked : checkMove Q roots move2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move3Checked : checkMove Q roots move3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move4Checked : checkMove Q roots move4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem movesChecked : moves.all (checkMove Q roots) = true := by
  simp only [moves, List.all_cons, List.all_nil,
    move0Checked, move1Checked, move2Checked, move3Checked, move4Checked, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit0Checked : checkOrbit Q roots moves [] 0 orbit0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster0Card : (roster Q roots [] 0).card = 72 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [] 0)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 72
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [] 0)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 72 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit1Checked : checkOrbit Q roots moves [0] 1 orbit1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster1Card : (roster Q roots [0] 1).card = 20 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [0] 1)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 20
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [0] 1)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 20 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit2Checked : checkOrbit Q roots moves [1, 0] 2 orbit2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster2Card : (roster Q roots [1, 0] 2).card = 9 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [1, 0] 2)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 9
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [1, 0] 2)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 9 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit3Checked : checkOrbit Q roots moves [2, 1, 0] 3 orbit3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster3Card : (roster Q roots [2, 1, 0] 3).card = 4 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [2, 1, 0] 3)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 4
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [2, 1, 0] 3)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit4Checked : checkOrbit Q roots moves [3, 2, 1, 0] 12 orbit4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster4Card : (roster Q roots [3, 2, 1, 0] 12).card = 1 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [3, 2, 1, 0] 12)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 1
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [3, 2, 1, 0] 12)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit5Checked : checkOrbit Q roots moves [12, 3, 2, 1, 0] 4 orbit5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster5Card : (roster Q roots [12, 3, 2, 1, 0] 4).card = 2 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [12, 3, 2, 1, 0] 4)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 2
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [12, 3, 2, 1, 0] 4)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inverseChecked : (Matrix.of fun i j => basis j i) * inverse = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem order : Nat.card (symmetries Q roots) = 103680 := by
  have step0 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([].map (rootAt roots))) = (roster Q roots [] 0).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 0) ?_ (by decide +kernel) orbit0Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step1 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([0].map (rootAt roots))) = (roster Q roots [0] 1).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 1) ?_ (by decide +kernel) orbit1Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step2 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([1, 0].map (rootAt roots))) = (roster Q roots [1, 0] 2).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 2) ?_ (by decide +kernel) orbit2Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step3 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([2, 1, 0].map (rootAt roots))) = (roster Q roots [2, 1, 0] 3).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([3, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 3) ?_ (by decide +kernel) orbit3Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step4 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([3, 2, 1, 0].map (rootAt roots))) = (roster Q roots [3, 2, 1, 0] 12).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([12, 3, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 12) ?_ (by decide +kernel) orbit4Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([3, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step5 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([12, 3, 2, 1, 0].map (rootAt roots))) = (roster Q roots [12, 3, 2, 1, 0] 4).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([4, 12, 3, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 4) ?_ (by decide +kernel) orbit5Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([12, 3, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have last : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([4, 12, 3, 2, 1, 0].map (rootAt roots))) = 1 := by
    apply card_final basis ?_ inverse inverseChecked
    intro i
    exact List.mem_map_of_mem (show basisIndices i ∈ ([4, 12, 3, 2, 1, 0] : List ℕ) by
      fin_cases i <;> decide)
  have ht : Nat.card (symmetries Q roots) =
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots) ([] : List (Row 6))) := by
    rw [RootGroupCount.fixed_nil]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  rw [ht]
  change Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
    (([] : List ℕ).map (rootAt roots))) = 103680
  rw [step0, step1, step2, step3, step4, step5, last,
    roster0Card, roster1Card, roster2Card, roster3Card, roster4Card, roster5Card]

end RootE6

open Matrix RationalRootGroups

namespace RootE8

def Q : Square 8 := !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def roots : List (Row 8) := [
  ![-2, -2, 0, 0, 0, 0, 0, 0],
  ![-2, 0, -2, 0, 0, 0, 0, 0],
  ![-2, 0, 0, -2, 0, 0, 0, 0],
  ![-2, 0, 0, 0, -2, 0, 0, 0],
  ![-2, 0, 0, 0, 0, -2, 0, 0],
  ![-2, 0, 0, 0, 0, 0, -2, 0],
  ![-2, 0, 0, 0, 0, 0, 0, -2],
  ![-2, 0, 0, 0, 0, 0, 0, 2],
  ![-2, 0, 0, 0, 0, 0, 2, 0],
  ![-2, 0, 0, 0, 0, 2, 0, 0],
  ![-2, 0, 0, 0, 2, 0, 0, 0],
  ![-2, 0, 0, 2, 0, 0, 0, 0],
  ![-2, 0, 2, 0, 0, 0, 0, 0],
  ![-2, 2, 0, 0, 0, 0, 0, 0],
  ![-1, -1, -1, -1, -1, -1, -1, -1],
  ![-1, -1, -1, -1, -1, -1, 1, 1],
  ![-1, -1, -1, -1, -1, 1, -1, 1],
  ![-1, -1, -1, -1, -1, 1, 1, -1],
  ![-1, -1, -1, -1, 1, -1, -1, 1],
  ![-1, -1, -1, -1, 1, -1, 1, -1],
  ![-1, -1, -1, -1, 1, 1, -1, -1],
  ![-1, -1, -1, -1, 1, 1, 1, 1],
  ![-1, -1, -1, 1, -1, -1, -1, 1],
  ![-1, -1, -1, 1, -1, -1, 1, -1],
  ![-1, -1, -1, 1, -1, 1, -1, -1],
  ![-1, -1, -1, 1, -1, 1, 1, 1],
  ![-1, -1, -1, 1, 1, -1, -1, -1],
  ![-1, -1, -1, 1, 1, -1, 1, 1],
  ![-1, -1, -1, 1, 1, 1, -1, 1],
  ![-1, -1, -1, 1, 1, 1, 1, -1],
  ![-1, -1, 1, -1, -1, -1, -1, 1],
  ![-1, -1, 1, -1, -1, -1, 1, -1],
  ![-1, -1, 1, -1, -1, 1, -1, -1],
  ![-1, -1, 1, -1, -1, 1, 1, 1],
  ![-1, -1, 1, -1, 1, -1, -1, -1],
  ![-1, -1, 1, -1, 1, -1, 1, 1],
  ![-1, -1, 1, -1, 1, 1, -1, 1],
  ![-1, -1, 1, -1, 1, 1, 1, -1],
  ![-1, -1, 1, 1, -1, -1, -1, -1],
  ![-1, -1, 1, 1, -1, -1, 1, 1],
  ![-1, -1, 1, 1, -1, 1, -1, 1],
  ![-1, -1, 1, 1, -1, 1, 1, -1],
  ![-1, -1, 1, 1, 1, -1, -1, 1],
  ![-1, -1, 1, 1, 1, -1, 1, -1],
  ![-1, -1, 1, 1, 1, 1, -1, -1],
  ![-1, -1, 1, 1, 1, 1, 1, 1],
  ![-1, 1, -1, -1, -1, -1, -1, 1],
  ![-1, 1, -1, -1, -1, -1, 1, -1],
  ![-1, 1, -1, -1, -1, 1, -1, -1],
  ![-1, 1, -1, -1, -1, 1, 1, 1],
  ![-1, 1, -1, -1, 1, -1, -1, -1],
  ![-1, 1, -1, -1, 1, -1, 1, 1],
  ![-1, 1, -1, -1, 1, 1, -1, 1],
  ![-1, 1, -1, -1, 1, 1, 1, -1],
  ![-1, 1, -1, 1, -1, -1, -1, -1],
  ![-1, 1, -1, 1, -1, -1, 1, 1],
  ![-1, 1, -1, 1, -1, 1, -1, 1],
  ![-1, 1, -1, 1, -1, 1, 1, -1],
  ![-1, 1, -1, 1, 1, -1, -1, 1],
  ![-1, 1, -1, 1, 1, -1, 1, -1],
  ![-1, 1, -1, 1, 1, 1, -1, -1],
  ![-1, 1, -1, 1, 1, 1, 1, 1],
  ![-1, 1, 1, -1, -1, -1, -1, -1],
  ![-1, 1, 1, -1, -1, -1, 1, 1],
  ![-1, 1, 1, -1, -1, 1, -1, 1],
  ![-1, 1, 1, -1, -1, 1, 1, -1],
  ![-1, 1, 1, -1, 1, -1, -1, 1],
  ![-1, 1, 1, -1, 1, -1, 1, -1],
  ![-1, 1, 1, -1, 1, 1, -1, -1],
  ![-1, 1, 1, -1, 1, 1, 1, 1],
  ![-1, 1, 1, 1, -1, -1, -1, 1],
  ![-1, 1, 1, 1, -1, -1, 1, -1],
  ![-1, 1, 1, 1, -1, 1, -1, -1],
  ![-1, 1, 1, 1, -1, 1, 1, 1],
  ![-1, 1, 1, 1, 1, -1, -1, -1],
  ![-1, 1, 1, 1, 1, -1, 1, 1],
  ![-1, 1, 1, 1, 1, 1, -1, 1],
  ![-1, 1, 1, 1, 1, 1, 1, -1],
  ![0, -2, -2, 0, 0, 0, 0, 0],
  ![0, -2, 0, -2, 0, 0, 0, 0],
  ![0, -2, 0, 0, -2, 0, 0, 0],
  ![0, -2, 0, 0, 0, -2, 0, 0],
  ![0, -2, 0, 0, 0, 0, -2, 0],
  ![0, -2, 0, 0, 0, 0, 0, -2],
  ![0, -2, 0, 0, 0, 0, 0, 2],
  ![0, -2, 0, 0, 0, 0, 2, 0],
  ![0, -2, 0, 0, 0, 2, 0, 0],
  ![0, -2, 0, 0, 2, 0, 0, 0],
  ![0, -2, 0, 2, 0, 0, 0, 0],
  ![0, -2, 2, 0, 0, 0, 0, 0],
  ![0, 0, -2, -2, 0, 0, 0, 0],
  ![0, 0, -2, 0, -2, 0, 0, 0],
  ![0, 0, -2, 0, 0, -2, 0, 0],
  ![0, 0, -2, 0, 0, 0, -2, 0],
  ![0, 0, -2, 0, 0, 0, 0, -2],
  ![0, 0, -2, 0, 0, 0, 0, 2],
  ![0, 0, -2, 0, 0, 0, 2, 0],
  ![0, 0, -2, 0, 0, 2, 0, 0],
  ![0, 0, -2, 0, 2, 0, 0, 0],
  ![0, 0, -2, 2, 0, 0, 0, 0],
  ![0, 0, 0, -2, -2, 0, 0, 0],
  ![0, 0, 0, -2, 0, -2, 0, 0],
  ![0, 0, 0, -2, 0, 0, -2, 0],
  ![0, 0, 0, -2, 0, 0, 0, -2],
  ![0, 0, 0, -2, 0, 0, 0, 2],
  ![0, 0, 0, -2, 0, 0, 2, 0],
  ![0, 0, 0, -2, 0, 2, 0, 0],
  ![0, 0, 0, -2, 2, 0, 0, 0],
  ![0, 0, 0, 0, -2, -2, 0, 0],
  ![0, 0, 0, 0, -2, 0, -2, 0],
  ![0, 0, 0, 0, -2, 0, 0, -2],
  ![0, 0, 0, 0, -2, 0, 0, 2],
  ![0, 0, 0, 0, -2, 0, 2, 0],
  ![0, 0, 0, 0, -2, 2, 0, 0],
  ![0, 0, 0, 0, 0, -2, -2, 0],
  ![0, 0, 0, 0, 0, -2, 0, -2],
  ![0, 0, 0, 0, 0, -2, 0, 2],
  ![0, 0, 0, 0, 0, -2, 2, 0],
  ![0, 0, 0, 0, 0, 0, -2, -2],
  ![0, 0, 0, 0, 0, 0, -2, 2],
  ![0, 0, 0, 0, 0, 0, 2, -2],
  ![0, 0, 0, 0, 0, 0, 2, 2],
  ![0, 0, 0, 0, 0, 2, -2, 0],
  ![0, 0, 0, 0, 0, 2, 0, -2],
  ![0, 0, 0, 0, 0, 2, 0, 2],
  ![0, 0, 0, 0, 0, 2, 2, 0],
  ![0, 0, 0, 0, 2, -2, 0, 0],
  ![0, 0, 0, 0, 2, 0, -2, 0],
  ![0, 0, 0, 0, 2, 0, 0, -2],
  ![0, 0, 0, 0, 2, 0, 0, 2],
  ![0, 0, 0, 0, 2, 0, 2, 0],
  ![0, 0, 0, 0, 2, 2, 0, 0],
  ![0, 0, 0, 2, -2, 0, 0, 0],
  ![0, 0, 0, 2, 0, -2, 0, 0],
  ![0, 0, 0, 2, 0, 0, -2, 0],
  ![0, 0, 0, 2, 0, 0, 0, -2],
  ![0, 0, 0, 2, 0, 0, 0, 2],
  ![0, 0, 0, 2, 0, 0, 2, 0],
  ![0, 0, 0, 2, 0, 2, 0, 0],
  ![0, 0, 0, 2, 2, 0, 0, 0],
  ![0, 0, 2, -2, 0, 0, 0, 0],
  ![0, 0, 2, 0, -2, 0, 0, 0],
  ![0, 0, 2, 0, 0, -2, 0, 0],
  ![0, 0, 2, 0, 0, 0, -2, 0],
  ![0, 0, 2, 0, 0, 0, 0, -2],
  ![0, 0, 2, 0, 0, 0, 0, 2],
  ![0, 0, 2, 0, 0, 0, 2, 0],
  ![0, 0, 2, 0, 0, 2, 0, 0],
  ![0, 0, 2, 0, 2, 0, 0, 0],
  ![0, 0, 2, 2, 0, 0, 0, 0],
  ![0, 2, -2, 0, 0, 0, 0, 0],
  ![0, 2, 0, -2, 0, 0, 0, 0],
  ![0, 2, 0, 0, -2, 0, 0, 0],
  ![0, 2, 0, 0, 0, -2, 0, 0],
  ![0, 2, 0, 0, 0, 0, -2, 0],
  ![0, 2, 0, 0, 0, 0, 0, -2],
  ![0, 2, 0, 0, 0, 0, 0, 2],
  ![0, 2, 0, 0, 0, 0, 2, 0],
  ![0, 2, 0, 0, 0, 2, 0, 0],
  ![0, 2, 0, 0, 2, 0, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0],
  ![0, 2, 2, 0, 0, 0, 0, 0],
  ![1, -1, -1, -1, -1, -1, -1, 1],
  ![1, -1, -1, -1, -1, -1, 1, -1],
  ![1, -1, -1, -1, -1, 1, -1, -1],
  ![1, -1, -1, -1, -1, 1, 1, 1],
  ![1, -1, -1, -1, 1, -1, -1, -1],
  ![1, -1, -1, -1, 1, -1, 1, 1],
  ![1, -1, -1, -1, 1, 1, -1, 1],
  ![1, -1, -1, -1, 1, 1, 1, -1],
  ![1, -1, -1, 1, -1, -1, -1, -1],
  ![1, -1, -1, 1, -1, -1, 1, 1],
  ![1, -1, -1, 1, -1, 1, -1, 1],
  ![1, -1, -1, 1, -1, 1, 1, -1],
  ![1, -1, -1, 1, 1, -1, -1, 1],
  ![1, -1, -1, 1, 1, -1, 1, -1],
  ![1, -1, -1, 1, 1, 1, -1, -1],
  ![1, -1, -1, 1, 1, 1, 1, 1],
  ![1, -1, 1, -1, -1, -1, -1, -1],
  ![1, -1, 1, -1, -1, -1, 1, 1],
  ![1, -1, 1, -1, -1, 1, -1, 1],
  ![1, -1, 1, -1, -1, 1, 1, -1],
  ![1, -1, 1, -1, 1, -1, -1, 1],
  ![1, -1, 1, -1, 1, -1, 1, -1],
  ![1, -1, 1, -1, 1, 1, -1, -1],
  ![1, -1, 1, -1, 1, 1, 1, 1],
  ![1, -1, 1, 1, -1, -1, -1, 1],
  ![1, -1, 1, 1, -1, -1, 1, -1],
  ![1, -1, 1, 1, -1, 1, -1, -1],
  ![1, -1, 1, 1, -1, 1, 1, 1],
  ![1, -1, 1, 1, 1, -1, -1, -1],
  ![1, -1, 1, 1, 1, -1, 1, 1],
  ![1, -1, 1, 1, 1, 1, -1, 1],
  ![1, -1, 1, 1, 1, 1, 1, -1],
  ![1, 1, -1, -1, -1, -1, -1, -1],
  ![1, 1, -1, -1, -1, -1, 1, 1],
  ![1, 1, -1, -1, -1, 1, -1, 1],
  ![1, 1, -1, -1, -1, 1, 1, -1],
  ![1, 1, -1, -1, 1, -1, -1, 1],
  ![1, 1, -1, -1, 1, -1, 1, -1],
  ![1, 1, -1, -1, 1, 1, -1, -1],
  ![1, 1, -1, -1, 1, 1, 1, 1],
  ![1, 1, -1, 1, -1, -1, -1, 1],
  ![1, 1, -1, 1, -1, -1, 1, -1],
  ![1, 1, -1, 1, -1, 1, -1, -1],
  ![1, 1, -1, 1, -1, 1, 1, 1],
  ![1, 1, -1, 1, 1, -1, -1, -1],
  ![1, 1, -1, 1, 1, -1, 1, 1],
  ![1, 1, -1, 1, 1, 1, -1, 1],
  ![1, 1, -1, 1, 1, 1, 1, -1],
  ![1, 1, 1, -1, -1, -1, -1, 1],
  ![1, 1, 1, -1, -1, -1, 1, -1],
  ![1, 1, 1, -1, -1, 1, -1, -1],
  ![1, 1, 1, -1, -1, 1, 1, 1],
  ![1, 1, 1, -1, 1, -1, -1, -1],
  ![1, 1, 1, -1, 1, -1, 1, 1],
  ![1, 1, 1, -1, 1, 1, -1, 1],
  ![1, 1, 1, -1, 1, 1, 1, -1],
  ![1, 1, 1, 1, -1, -1, -1, -1],
  ![1, 1, 1, 1, -1, -1, 1, 1],
  ![1, 1, 1, 1, -1, 1, -1, 1],
  ![1, 1, 1, 1, -1, 1, 1, -1],
  ![1, 1, 1, 1, 1, -1, -1, 1],
  ![1, 1, 1, 1, 1, -1, 1, -1],
  ![1, 1, 1, 1, 1, 1, -1, -1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![2, -2, 0, 0, 0, 0, 0, 0],
  ![2, 0, -2, 0, 0, 0, 0, 0],
  ![2, 0, 0, -2, 0, 0, 0, 0],
  ![2, 0, 0, 0, -2, 0, 0, 0],
  ![2, 0, 0, 0, 0, -2, 0, 0],
  ![2, 0, 0, 0, 0, 0, -2, 0],
  ![2, 0, 0, 0, 0, 0, 0, -2],
  ![2, 0, 0, 0, 0, 0, 0, 2],
  ![2, 0, 0, 0, 0, 0, 2, 0],
  ![2, 0, 0, 0, 0, 2, 0, 0],
  ![2, 0, 0, 0, 2, 0, 0, 0],
  ![2, 0, 0, 2, 0, 0, 0, 0],
  ![2, 0, 2, 0, 0, 0, 0, 0],
  ![2, 2, 0, 0, 0, 0, 0, 0]
]

def rootCodes : List ℤ := [
  -12, -52, -252, -1252, -6252, -31252, -156252, 156248, 31248, 6248, 1248, 248, 48, 8, -97656, 89844, 64844, -60156,
  59844, -65156, -90156, 97344, 58844, -66156, -91156, 96344, -96156, 91344, 66344, -58656, 58644, -66356, -91356, 96144, -96356, 91144,
  66144, -58856, -97356, 90144, 65144, -59856, 60144, -64856, -89856, 97644, 58604, -66396, -91396, 96104, -96396, 91104, 66104, -58896,
  -97396, 90104, 65104, -59896, 60104, -64896, -89896, 97604, -97596, 89904, 64904, -60096, 59904, -65096, -90096, 97404, 58904, -66096,
  -91096, 96404, -96096, 91404, 66404, -58596, -60, -260, -1260, -6260, -31260, -156260, 156240, 31240, 6240, 1240, 240, 40,
  -300, -1300, -6300, -31300, -156300, 156200, 31200, 6200, 1200, 200, -1500, -6500, -31500, -156500, 156000, 31000, 6000, 1000,
  -7500, -32500, -157500, 155000, 30000, 5000, -37500, -162500, 150000, 25000, -187500, 125000, -125000, 187500, -25000, -150000, 162500, 37500,
  -5000, -30000, -155000, 157500, 32500, 7500, -1000, -6000, -31000, -156000, 156500, 31500, 6500, 1500, -200, -1200, -6200, -31200,
  -156200, 156300, 31300, 6300, 1300, 300, -40, -240, -1240, -6240, -31240, -156240, 156260, 31260, 6260, 1260, 260, 60,
  58596, -66404, -91404, 96096, -96404, 91096, 66096, -58904, -97404, 90096, 65096, -59904, 60096, -64904, -89904, 97596, -97604, 89896,
  64896, -60104, 59896, -65104, -90104, 97396, 58896, -66104, -91104, 96396, -96104, 91396, 66396, -58604, -97644, 89856, 64856, -60144,
  59856, -65144, -90144, 97356, 58856, -66144, -91144, 96356, -96144, 91356, 66356, -58644, 58656, -66344, -91344, 96156, -96344, 91156,
  66156, -58844, -97344, 90156, 65156, -59844, 60156, -64844, -89844, 97656, -8, -48, -248, -1248, -6248, -31248, -156248, 156252,
  31252, 6252, 1252, 252, 52, 12
]

def move0 : Move 8 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(7, 1)],
    [(6, 1)]
  ], #[
    0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12, 13, 14, 15, 17, 16, 19, 18, 20, 21, 23, 22,
    24, 25, 26, 27, 29, 28, 31, 30, 32, 33, 34, 35, 37, 36, 38, 39, 41, 40, 43, 42, 44, 45, 47, 46,
    48, 49, 50, 51, 53, 52, 54, 55, 57, 56, 59, 58, 60, 61, 62, 63, 65, 64, 67, 66, 68, 69, 71, 70,
    72, 73, 74, 75, 77, 76, 78, 79, 80, 81, 83, 82, 85, 84, 86, 87, 88, 89, 90, 91, 92, 94, 93, 96,
    95, 97, 98, 99, 100, 101, 103, 102, 105, 104, 106, 107, 108, 110, 109, 112, 111, 113, 115, 114, 117, 116, 118, 120,
    119, 121, 123, 122, 125, 124, 126, 128, 127, 130, 129, 131, 132, 133, 135, 134, 137, 136, 138, 139, 140, 141, 142, 144,
    143, 146, 145, 147, 148, 149, 150, 151, 152, 153, 155, 154, 157, 156, 158, 159, 160, 161, 163, 162, 164, 165, 166, 167,
    169, 168, 170, 171, 173, 172, 175, 174, 176, 177, 178, 179, 181, 180, 183, 182, 184, 185, 187, 186, 188, 189, 190, 191,
    193, 192, 194, 195, 197, 196, 199, 198, 200, 201, 203, 202, 204, 205, 206, 207, 209, 208, 211, 210, 212, 213, 214, 215,
    217, 216, 218, 219, 221, 220, 223, 222, 224, 225, 226, 227, 228, 229, 230, 232, 231, 234, 233, 235, 236, 237, 238, 239
  ]⟩

def move1 : Move 8 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(7, 1)],
    [(6, 1)],
    [(5, 1)]
  ], #[
    0, 1, 2, 3, 6, 5, 4, 9, 8, 7, 10, 11, 12, 13, 14, 17, 16, 15, 20, 19, 18, 21, 24, 23,
    22, 25, 26, 29, 28, 27, 32, 31, 30, 33, 34, 37, 36, 35, 38, 41, 40, 39, 44, 43, 42, 45, 48, 47,
    46, 49, 50, 53, 52, 51, 54, 57, 56, 55, 60, 59, 58, 61, 62, 65, 64, 63, 68, 67, 66, 69, 72, 71,
    70, 73, 74, 77, 76, 75, 78, 79, 80, 83, 82, 81, 86, 85, 84, 87, 88, 89, 90, 91, 94, 93, 92, 97,
    96, 95, 98, 99, 100, 103, 102, 101, 106, 105, 104, 107, 110, 109, 108, 113, 112, 111, 118, 115, 123, 120, 114, 122,
    117, 125, 119, 116, 124, 121, 128, 127, 126, 131, 130, 129, 132, 135, 134, 133, 138, 137, 136, 139, 140, 141, 144, 143,
    142, 147, 146, 145, 148, 149, 150, 151, 152, 155, 154, 153, 158, 157, 156, 159, 160, 161, 164, 163, 162, 165, 166, 169,
    168, 167, 170, 173, 172, 171, 176, 175, 174, 177, 178, 181, 180, 179, 184, 183, 182, 185, 188, 187, 186, 189, 190, 193,
    192, 191, 194, 197, 196, 195, 200, 199, 198, 201, 204, 203, 202, 205, 206, 209, 208, 207, 212, 211, 210, 213, 214, 217,
    216, 215, 218, 221, 220, 219, 224, 223, 222, 225, 226, 227, 228, 229, 232, 231, 230, 235, 234, 233, 236, 237, 238, 239
  ]⟩

def move2 : Move 8 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(6, -1)],
    [(5, -1)],
    [(7, 1)]
  ], #[
    0, 1, 2, 3, 8, 9, 6, 7, 4, 5, 10, 11, 12, 13, 17, 15, 16, 14, 21, 19, 20, 18, 25, 23,
    24, 22, 29, 27, 28, 26, 33, 31, 32, 30, 37, 35, 36, 34, 41, 39, 40, 38, 45, 43, 44, 42, 49, 47,
    48, 46, 53, 51, 52, 50, 57, 55, 56, 54, 61, 59, 60, 58, 65, 63, 64, 62, 69, 67, 68, 66, 73, 71,
    72, 70, 77, 75, 76, 74, 78, 79, 80, 85, 86, 83, 84, 81, 82, 87, 88, 89, 90, 91, 96, 97, 94, 95,
    92, 93, 98, 99, 100, 105, 106, 103, 104, 101, 102, 107, 112, 113, 110, 111, 108, 109, 125, 120, 121, 117, 123, 124,
    115, 116, 122, 118, 119, 114, 130, 131, 128, 129, 126, 127, 132, 137, 138, 135, 136, 133, 134, 139, 140, 141, 146, 147,
    144, 145, 142, 143, 148, 149, 150, 151, 152, 157, 158, 155, 156, 153, 154, 159, 160, 161, 165, 163, 164, 162, 169, 167,
    168, 166, 173, 171, 172, 170, 177, 175, 176, 174, 181, 179, 180, 178, 185, 183, 184, 182, 189, 187, 188, 186, 193, 191,
    192, 190, 197, 195, 196, 194, 201, 199, 200, 198, 205, 203, 204, 202, 209, 207, 208, 206, 213, 211, 212, 210, 217, 215,
    216, 214, 221, 219, 220, 218, 225, 223, 224, 222, 226, 227, 228, 229, 234, 235, 232, 233, 230, 231, 236, 237, 238, 239
  ]⟩

def move3 : Move 8 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(5, -1)],
    [(4, -1)],
    [(6, 1)],
    [(7, 1)]
  ], #[
    0, 1, 2, 9, 10, 5, 6, 7, 8, 3, 4, 11, 12, 13, 20, 21, 16, 17, 18, 19, 14, 15, 28, 29,
    24, 25, 26, 27, 22, 23, 36, 37, 32, 33, 34, 35, 30, 31, 44, 45, 40, 41, 42, 43, 38, 39, 52, 53,
    48, 49, 50, 51, 46, 47, 60, 61, 56, 57, 58, 59, 54, 55, 68, 69, 64, 65, 66, 67, 62, 63, 76, 77,
    72, 73, 74, 75, 70, 71, 78, 79, 86, 87, 82, 83, 84, 85, 80, 81, 88, 89, 90, 97, 98, 93, 94, 95,
    96, 91, 92, 99, 106, 107, 102, 103, 104, 105, 100, 101, 131, 122, 123, 124, 125, 113, 127, 128, 129, 130, 118, 119,
    120, 121, 109, 110, 111, 112, 126, 114, 115, 116, 117, 108, 138, 139, 134, 135, 136, 137, 132, 133, 140, 147, 148, 143,
    144, 145, 146, 141, 142, 149, 150, 151, 158, 159, 154, 155, 156, 157, 152, 153, 160, 161, 168, 169, 164, 165, 166, 167,
    162, 163, 176, 177, 172, 173, 174, 175, 170, 171, 184, 185, 180, 181, 182, 183, 178, 179, 192, 193, 188, 189, 190, 191,
    186, 187, 200, 201, 196, 197, 198, 199, 194, 195, 208, 209, 204, 205, 206, 207, 202, 203, 216, 217, 212, 213, 214, 215,
    210, 211, 224, 225, 220, 221, 222, 223, 218, 219, 226, 227, 228, 235, 236, 231, 232, 233, 234, 229, 230, 237, 238, 239
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def move4 : Move 8 :=
  ⟨![
    [(0, (3 / 4)), (1, (1 / 4)), (2, (1 / 4)), (3, (1 / 4)), (4, (-1 / 4)), (5, (-1 / 4)), (6, (-1 / 4)), (7, (1 / 4))],
    [(0, (1 / 4)), (1, (3 / 4)), (2, (-1 / 4)), (3, (-1 / 4)), (4, (1 / 4)), (5, (1 / 4)), (6, (1 / 4)), (7, (-1 / 4))],
    [(0, (1 / 4)), (1, (-1 / 4)), (2, (3 / 4)), (3, (-1 / 4)), (4, (1 / 4)), (5, (1 / 4)), (6, (1 / 4)), (7, (-1 / 4))],
    [(0, (1 / 4)), (1, (-1 / 4)), (2, (-1 / 4)), (3, (3 / 4)), (4, (1 / 4)), (5, (1 / 4)), (6, (1 / 4)), (7, (-1 / 4))],
    [(0, (-1 / 4)), (1, (1 / 4)), (2, (1 / 4)), (3, (1 / 4)), (4, (3 / 4)), (5, (-1 / 4)), (6, (-1 / 4)), (7, (1 / 4))],
    [(0, (-1 / 4)), (1, (1 / 4)), (2, (1 / 4)), (3, (1 / 4)), (4, (-1 / 4)), (5, (3 / 4)), (6, (-1 / 4)), (7, (1 / 4))],
    [(0, (-1 / 4)), (1, (1 / 4)), (2, (1 / 4)), (3, (1 / 4)), (4, (-1 / 4)), (5, (-1 / 4)), (6, (3 / 4)), (7, (1 / 4))],
    [(0, (1 / 4)), (1, (-1 / 4)), (2, (-1 / 4)), (3, (-1 / 4)), (4, (1 / 4)), (5, (1 / 4)), (6, (1 / 4)), (7, (3 / 4))]
  ], #[
    0, 1, 2, 17, 19, 20, 6, 21, 8, 9, 10, 29, 37, 53, 14, 15, 16, 3, 18, 4, 5, 7, 78, 23,
    24, 25, 26, 27, 28, 11, 79, 31, 32, 33, 34, 35, 36, 12, 83, 85, 86, 41, 87, 43, 44, 45, 90, 47,
    48, 49, 50, 51, 52, 13, 94, 96, 97, 57, 98, 59, 60, 61, 103, 105, 106, 65, 107, 67, 68, 69, 169, 120,
    123, 125, 128, 130, 131, 77, 22, 30, 80, 81, 82, 38, 84, 39, 40, 42, 88, 89, 46, 91, 92, 93, 54, 95,
    55, 56, 58, 99, 100, 101, 102, 62, 104, 63, 64, 66, 163, 164, 110, 165, 112, 113, 166, 115, 167, 117, 118, 168,
    71, 121, 122, 72, 124, 73, 126, 127, 74, 129, 75, 76, 173, 175, 176, 135, 177, 137, 138, 139, 140, 181, 183, 184,
    144, 185, 146, 147, 148, 193, 150, 151, 197, 199, 200, 155, 201, 157, 158, 159, 209, 217, 162, 108, 109, 111, 114, 116,
    119, 70, 170, 171, 172, 132, 174, 133, 134, 136, 178, 179, 180, 141, 182, 142, 143, 145, 226, 187, 188, 189, 190, 191,
    192, 149, 194, 195, 196, 152, 198, 153, 154, 156, 227, 203, 204, 205, 206, 207, 208, 160, 228, 211, 212, 213, 214, 215,
    216, 161, 232, 234, 235, 221, 236, 223, 224, 225, 186, 202, 210, 229, 230, 231, 218, 233, 219, 220, 222, 237, 238, 239
  ]⟩

def move5 : Move 8 :=
  ⟨![
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(4, -1)],
    [(3, -1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)]
  ], #[
    0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2, 3, 12, 13, 26, 27, 28, 29, 18, 19, 20, 21, 22, 23,
    24, 25, 14, 15, 16, 17, 42, 43, 44, 45, 34, 35, 36, 37, 38, 39, 40, 41, 30, 31, 32, 33, 58, 59,
    60, 61, 50, 51, 52, 53, 54, 55, 56, 57, 46, 47, 48, 49, 74, 75, 76, 77, 66, 67, 68, 69, 70, 71,
    72, 73, 62, 63, 64, 65, 78, 87, 88, 81, 82, 83, 84, 85, 86, 79, 80, 89, 98, 99, 92, 93, 94, 95,
    96, 97, 90, 91, 139, 126, 127, 128, 129, 130, 131, 107, 133, 134, 135, 136, 137, 138, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 101, 102, 103, 104, 105, 106, 132, 108, 109, 110, 111, 112, 113, 100, 148, 149, 142, 143,
    144, 145, 146, 147, 140, 141, 150, 159, 160, 153, 154, 155, 156, 157, 158, 151, 152, 161, 174, 175, 176, 177, 166, 167,
    168, 169, 170, 171, 172, 173, 162, 163, 164, 165, 190, 191, 192, 193, 182, 183, 184, 185, 186, 187, 188, 189, 178, 179,
    180, 181, 206, 207, 208, 209, 198, 199, 200, 201, 202, 203, 204, 205, 194, 195, 196, 197, 222, 223, 224, 225, 214, 215,
    216, 217, 218, 219, 220, 221, 210, 211, 212, 213, 226, 227, 236, 237, 230, 231, 232, 233, 234, 235, 228, 229, 238, 239
  ]⟩

def move6 : Move 8 :=
  ⟨![
    [(1, 1)],
    [(0, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)]
  ], #[
    0, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 226, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 162, 163,
    164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 189, 190, 191, 192, 193, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 148, 149, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 46, 47, 48, 49, 50, 51,
    52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
    76, 77, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215,
    216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 13, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 239
  ]⟩

def move7 : Move 8 :=
  ⟨![
    [(1, -1)],
    [(0, -1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)]
  ], #[
    239, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 13, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203,
    204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
    72, 73, 74, 75, 76, 77, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 148, 149, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 162, 163, 164, 165, 166, 167,
    168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
    192, 193, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
    36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 226, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 0
  ]⟩

def move8 : Move 8 :=
  ⟨![
    [(2, -1)],
    [(1, 1)],
    [(0, -1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)]
  ], #[
    89, 238, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 12, 161, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 189, 190, 191, 192, 193, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 210, 211,
    212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
    72, 73, 74, 75, 76, 77, 226, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 0, 228, 229, 230, 231, 232, 233,
    234, 235, 236, 237, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 11, 239, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 13, 162, 163, 164, 165, 166, 167,
    168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 46, 47, 48, 49, 50, 51,
    52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 78, 227, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 1, 150
  ]⟩

def moves : List (Move 8) := [move0, move1, move2, move3, move4, move5, move6, move7, move8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def orbit0 : List Witness := [
  ⟨0, []⟩,
  ⟨1, [7, 8, 7]⟩,
  ⟨2, [8, 6, 4, 0, 3, 4, 6]⟩,
  ⟨3, [7, 8, 6, 4, 0, 3, 4, 5, 7]⟩,
  ⟨4, [8, 6, 4, 0, 3, 4, 5, 3, 6]⟩,
  ⟨5, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4, 7]⟩,
  ⟨6, [8, 6, 4, 0, 3, 1, 5, 3, 4, 6]⟩,
  ⟨7, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4, 7]⟩,
  ⟨8, [8, 6, 4, 0, 3, 2, 5, 3, 4, 6]⟩,
  ⟨9, [7, 8, 6, 4, 0, 3, 4, 5, 3, 7]⟩,
  ⟨10, [8, 6, 4, 0, 3, 4, 5, 6]⟩,
  ⟨11, [7, 8, 6, 4, 0, 3, 4, 7]⟩,
  ⟨12, [8, 6]⟩,
  ⟨13, [8, 6, 7, 8]⟩,
  ⟨14, [7, 8, 6, 4, 0, 3, 2, 5, 7]⟩,
  ⟨15, [7, 8, 6, 4, 0, 3, 1, 5, 7]⟩,
  ⟨16, [7, 8, 6, 4, 3, 5, 7]⟩,
  ⟨17, [7, 8, 6, 4, 0, 3, 5, 7]⟩,
  ⟨18, [7, 8, 6, 4, 0, 3, 1, 5, 3, 2, 7]⟩,
  ⟨19, [8, 6, 4, 0, 3, 4, 5, 3, 6, 4]⟩,
  ⟨20, [7, 8, 6, 4, 0, 3, 2, 5, 3, 7]⟩,
  ⟨21, [7, 8, 6, 4, 0, 3, 1, 5, 3, 7]⟩,
  ⟨22, [7, 8, 6, 4, 7]⟩,
  ⟨23, [7, 8, 6, 4, 0, 7]⟩,
  ⟨24, [7, 8, 6, 4, 1, 7]⟩,
  ⟨25, [7, 8, 6, 4, 2, 7]⟩,
  ⟨26, [7, 8, 6, 4, 0, 3, 2, 7]⟩,
  ⟨27, [7, 8, 6, 4, 0, 3, 1, 7]⟩,
  ⟨28, [7, 8, 6, 4, 3, 7]⟩,
  ⟨29, [7, 8, 6, 4, 0, 3, 7]⟩,
  ⟨30, [8, 6, 4, 0, 3]⟩,
  ⟨31, [8, 6, 4, 3]⟩,
  ⟨32, [8, 6, 4, 0, 3, 1]⟩,
  ⟨33, [8, 6, 4, 0, 3, 2]⟩,
  ⟨34, [8, 6, 4, 2]⟩,
  ⟨35, [8, 6, 4, 1]⟩,
  ⟨36, [8, 6, 4, 0]⟩,
  ⟨37, [8, 6, 4]⟩,
  ⟨38, [8, 6, 4, 0, 3, 1, 5, 3]⟩,
  ⟨39, [8, 6, 4, 0, 3, 2, 5, 3]⟩,
  ⟨40, [8, 6, 4, 0, 3, 1, 5, 3, 2, 0]⟩,
  ⟨41, [8, 6, 4, 0, 3, 1, 5, 3, 2]⟩,
  ⟨42, [8, 6, 4, 0, 3, 5]⟩,
  ⟨43, [8, 6, 4, 3, 5]⟩,
  ⟨44, [8, 6, 4, 0, 3, 1, 5]⟩,
  ⟨45, [8, 6, 4, 0, 3, 2, 5]⟩,
  ⟨46, [8, 6, 4, 0, 3, 7, 8]⟩,
  ⟨47, [8, 6, 4, 3, 7, 8]⟩,
  ⟨48, [8, 6, 4, 0, 3, 1, 7, 8]⟩,
  ⟨49, [8, 6, 4, 0, 3, 2, 7, 8]⟩,
  ⟨50, [8, 6, 4, 2, 7, 8]⟩,
  ⟨51, [8, 6, 4, 1, 7, 8]⟩,
  ⟨52, [8, 6, 4, 0, 7, 8]⟩,
  ⟨53, [8, 6, 4, 7, 8]⟩,
  ⟨54, [8, 6, 4, 0, 3, 1, 5, 3, 7, 8]⟩,
  ⟨55, [8, 6, 4, 0, 3, 2, 5, 3, 7, 8]⟩,
  ⟨56, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6, 4, 8]⟩,
  ⟨57, [8, 6, 4, 0, 3, 1, 5, 3, 2, 7, 8]⟩,
  ⟨58, [8, 6, 4, 0, 3, 5, 7, 8]⟩,
  ⟨59, [8, 6, 4, 3, 5, 7, 8]⟩,
  ⟨60, [8, 6, 4, 0, 3, 1, 5, 7, 8]⟩,
  ⟨61, [8, 6, 4, 0, 3, 2, 5, 7, 8]⟩,
  ⟨62, [7, 8, 6, 4, 0, 3, 2, 5, 7, 8, 6]⟩,
  ⟨63, [7, 8, 6, 4, 0, 3, 1, 5, 7, 8, 6]⟩,
  ⟨64, [7, 8, 6, 4, 3, 5, 7, 8, 6]⟩,
  ⟨65, [7, 8, 6, 4, 0, 3, 5, 7, 8, 6]⟩,
  ⟨66, [7, 8, 6, 4, 0, 3, 1, 5, 3, 2, 7, 8, 6]⟩,
  ⟨67, [8, 6, 4, 0, 3, 4, 5, 3, 6, 4, 8, 6]⟩,
  ⟨68, [7, 8, 6, 4, 0, 3, 2, 5, 3, 7, 8, 6]⟩,
  ⟨69, [7, 8, 6, 4, 0, 3, 1, 5, 3, 7, 8, 6]⟩,
  ⟨70, [7, 8, 6, 4, 7, 8, 6]⟩,
  ⟨71, [7, 8, 6, 4, 0, 7, 8, 6]⟩,
  ⟨72, [7, 8, 6, 4, 1, 7, 8, 6]⟩,
  ⟨73, [7, 8, 6, 4, 2, 7, 8, 6]⟩,
  ⟨74, [7, 8, 6, 4, 0, 3, 2, 7, 8, 6]⟩,
  ⟨75, [7, 8, 6, 4, 0, 3, 1, 7, 8, 6]⟩,
  ⟨76, [7, 8, 6, 4, 3, 7, 8, 6]⟩,
  ⟨77, [7, 8, 6, 4, 0, 3, 7, 8, 6]⟩,
  ⟨78, [7, 8, 6, 7]⟩,
  ⟨79, [8, 6, 4, 0, 3, 4]⟩,
  ⟨80, [7, 8, 6, 4, 0, 3, 4, 5, 6, 7]⟩,
  ⟨81, [8, 6, 4, 0, 3, 4, 5, 3]⟩,
  ⟨82, [8, 6, 4, 0, 3, 1, 5, 3, 4, 0]⟩,
  ⟨83, [8, 6, 4, 0, 3, 1, 5, 3, 4]⟩,
  ⟨84, [8, 6, 4, 0, 3, 2, 5, 3, 4, 0]⟩,
  ⟨85, [8, 6, 4, 0, 3, 2, 5, 3, 4]⟩,
  ⟨86, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6, 7]⟩,
  ⟨87, [8, 6, 4, 0, 3, 4, 5]⟩,
  ⟨88, [7, 8, 6, 4, 0, 3, 4, 6, 7]⟩,
  ⟨89, [8]⟩,
  ⟨90, [8, 6, 4, 0, 3, 4, 7, 8]⟩,
  ⟨91, [7, 8, 6, 4, 0, 3, 4, 5, 6, 8]⟩,
  ⟨92, [8, 6, 4, 0, 3, 4, 5, 3, 7, 8]⟩,
  ⟨93, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4, 6, 8]⟩,
  ⟨94, [8, 6, 4, 0, 3, 1, 5, 3, 4, 7, 8]⟩,
  ⟨95, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4, 6, 8]⟩,
  ⟨96, [8, 6, 4, 0, 3, 2, 5, 3, 4, 7, 8]⟩,
  ⟨97, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6, 8]⟩,
  ⟨98, [8, 6, 4, 0, 3, 4, 5, 7, 8]⟩,
  ⟨99, [7, 8, 6, 4, 0, 3, 4, 6, 8]⟩,
  ⟨100, [7, 8, 6, 4, 3, 5, 7, 8, 6, 4, 3]⟩,
  ⟨101, [8, 6, 4, 1, 7, 8, 6, 4, 0, 3, 2, 5]⟩,
  ⟨102, [8, 6, 4, 2, 7, 8, 6, 4, 3, 5]⟩,
  ⟨103, [8, 6, 4, 2, 7, 8, 6, 4, 0, 3, 5]⟩,
  ⟨104, [8, 6, 4, 1, 7, 8, 6, 4, 3, 5]⟩,
  ⟨105, [8, 6, 4, 1, 7, 8, 6, 4, 0, 3, 5]⟩,
  ⟨106, [7, 8, 6, 4, 3, 5, 7, 8, 6, 4]⟩,
  ⟨107, [8, 6, 4, 1, 7, 8, 6, 4, 0, 3, 2, 5, 3]⟩,
  ⟨108, [8, 6, 4, 3, 7, 8, 6, 4]⟩,
  ⟨109, [8, 6, 4, 0, 3, 1, 7, 8, 6, 4]⟩,
  ⟨110, [8, 6, 4, 3, 7, 8, 6, 4, 1]⟩,
  ⟨111, [8, 6, 4, 0, 3, 2, 7, 8, 6, 4]⟩,
  ⟨112, [8, 6, 4, 3, 7, 8, 6, 4, 2]⟩,
  ⟨113, [8, 6, 4, 0, 3, 1, 7, 8, 6, 4, 2]⟩,
  ⟨114, [8, 6, 4, 2, 7, 8, 6, 4]⟩,
  ⟨115, [8, 6, 4, 2, 7, 8, 6, 4, 0]⟩,
  ⟨116, [8, 6, 4, 1, 7, 8, 6, 4]⟩,
  ⟨117, [8, 6, 4, 1, 7, 8, 6, 4, 0]⟩,
  ⟨118, [8, 6, 4, 2, 7, 8, 6, 4, 1]⟩,
  ⟨119, [8, 6, 4, 0, 7, 8, 6, 4]⟩,
  ⟨120, [7, 8, 6, 4, 0, 7, 8, 6, 4]⟩,
  ⟨121, [8, 6, 4, 1, 7, 8, 6, 4, 2]⟩,
  ⟨122, [8, 6, 4, 0, 7, 8, 6, 4, 1]⟩,
  ⟨123, [7, 8, 6, 4, 1, 7, 8, 6, 4]⟩,
  ⟨124, [8, 6, 4, 0, 7, 8, 6, 4, 2]⟩,
  ⟨125, [7, 8, 6, 4, 2, 7, 8, 6, 4]⟩,
  ⟨126, [8, 6, 4, 1, 7, 8, 6, 4, 0, 3, 2]⟩,
  ⟨127, [8, 6, 4, 2, 7, 8, 6, 4, 3]⟩,
  ⟨128, [8, 6, 4, 2, 7, 8, 6, 4, 0, 3]⟩,
  ⟨129, [8, 6, 4, 1, 7, 8, 6, 4, 3]⟩,
  ⟨130, [8, 6, 4, 1, 7, 8, 6, 4, 0, 3]⟩,
  ⟨131, [7, 8, 6, 4, 3, 7, 8, 6, 4]⟩,
  ⟨132, [8, 6, 4, 0, 3, 1, 5, 3, 2, 7, 8, 6, 4]⟩,
  ⟨133, [8, 6, 4, 3, 5, 7, 8, 6, 4]⟩,
  ⟨134, [8, 6, 4, 0, 3, 1, 5, 7, 8, 6, 4]⟩,
  ⟨135, [8, 6, 4, 3, 5, 7, 8, 6, 4, 1]⟩,
  ⟨136, [8, 6, 4, 0, 3, 2, 5, 7, 8, 6, 4]⟩,
  ⟨137, [8, 6, 4, 3, 5, 7, 8, 6, 4, 2]⟩,
  ⟨138, [8, 6, 4, 0, 3, 1, 5, 7, 8, 6, 4, 2]⟩,
  ⟨139, [8, 6, 4, 3, 5, 7, 8, 6, 4, 3]⟩,
  ⟨140, [8, 6, 4, 0, 3, 4, 6, 8]⟩,
  ⟨141, [7, 8, 6, 4, 0, 3, 4, 5, 7, 8]⟩,
  ⟨142, [8, 6, 4, 0, 3, 4, 5, 3, 6, 8]⟩,
  ⟨143, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4, 7, 8]⟩,
  ⟨144, [8, 6, 4, 0, 3, 1, 5, 3, 4, 6, 8]⟩,
  ⟨145, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4, 7, 8]⟩,
  ⟨146, [8, 6, 4, 0, 3, 2, 5, 3, 4, 6, 8]⟩,
  ⟨147, [7, 8, 6, 4, 0, 3, 4, 5, 3, 7, 8]⟩,
  ⟨148, [8, 6, 4, 0, 3, 4, 5, 6, 8]⟩,
  ⟨149, [7, 8, 6, 4, 0, 3, 4, 7, 8]⟩,
  ⟨150, [7, 8]⟩,
  ⟨151, [8, 6, 4, 0, 3, 4, 6, 7]⟩,
  ⟨152, [7, 8, 6, 4, 0, 3, 4, 5]⟩,
  ⟨153, [8, 6, 4, 0, 3, 4, 5, 3, 6, 7]⟩,
  ⟨154, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4]⟩,
  ⟨155, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4, 0]⟩,
  ⟨156, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4]⟩,
  ⟨157, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4, 0]⟩,
  ⟨158, [7, 8, 6, 4, 0, 3, 4, 5, 3]⟩,
  ⟨159, [8, 6, 4, 0, 3, 4, 5, 6, 7]⟩,
  ⟨160, [7, 8, 6, 4, 0, 3, 4]⟩,
  ⟨161, [8, 6, 7]⟩,
  ⟨162, [8, 6, 4, 0, 3, 7, 8, 6]⟩,
  ⟨163, [8, 6, 4, 3, 7, 8, 6]⟩,
  ⟨164, [8, 6, 4, 0, 3, 1, 7, 8, 6]⟩,
  ⟨165, [8, 6, 4, 0, 3, 2, 7, 8, 6]⟩,
  ⟨166, [8, 6, 4, 2, 7, 8, 6]⟩,
  ⟨167, [8, 6, 4, 1, 7, 8, 6]⟩,
  ⟨168, [8, 6, 4, 0, 7, 8, 6]⟩,
  ⟨169, [8, 6, 4, 7, 8, 6]⟩,
  ⟨170, [8, 6, 4, 0, 3, 1, 5, 3, 7, 8, 6]⟩,
  ⟨171, [8, 6, 4, 0, 3, 2, 5, 3, 7, 8, 6]⟩,
  ⟨172, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6, 4, 8, 6]⟩,
  ⟨173, [8, 6, 4, 0, 3, 1, 5, 3, 2, 7, 8, 6]⟩,
  ⟨174, [8, 6, 4, 0, 3, 5, 7, 8, 6]⟩,
  ⟨175, [8, 6, 4, 3, 5, 7, 8, 6]⟩,
  ⟨176, [8, 6, 4, 0, 3, 1, 5, 7, 8, 6]⟩,
  ⟨177, [8, 6, 4, 0, 3, 2, 5, 7, 8, 6]⟩,
  ⟨178, [7, 8, 6, 4, 0, 3, 2, 5, 7, 8]⟩,
  ⟨179, [7, 8, 6, 4, 0, 3, 1, 5, 7, 8]⟩,
  ⟨180, [7, 8, 6, 4, 3, 5, 7, 8]⟩,
  ⟨181, [7, 8, 6, 4, 0, 3, 5, 7, 8]⟩,
  ⟨182, [7, 8, 6, 4, 0, 3, 1, 5, 3, 2, 7, 8]⟩,
  ⟨183, [8, 6, 4, 0, 3, 4, 5, 3, 6, 4, 8]⟩,
  ⟨184, [7, 8, 6, 4, 0, 3, 2, 5, 3, 7, 8]⟩,
  ⟨185, [7, 8, 6, 4, 0, 3, 1, 5, 3, 7, 8]⟩,
  ⟨186, [7, 8, 6, 4, 7, 8]⟩,
  ⟨187, [7, 8, 6, 4, 0, 7, 8]⟩,
  ⟨188, [7, 8, 6, 4, 1, 7, 8]⟩,
  ⟨189, [7, 8, 6, 4, 2, 7, 8]⟩,
  ⟨190, [7, 8, 6, 4, 0, 3, 2, 7, 8]⟩,
  ⟨191, [7, 8, 6, 4, 0, 3, 1, 7, 8]⟩,
  ⟨192, [7, 8, 6, 4, 3, 7, 8]⟩,
  ⟨193, [7, 8, 6, 4, 0, 3, 7, 8]⟩,
  ⟨194, [7, 8, 6, 4, 0, 3, 2, 5]⟩,
  ⟨195, [7, 8, 6, 4, 0, 3, 1, 5]⟩,
  ⟨196, [7, 8, 6, 4, 3, 5]⟩,
  ⟨197, [7, 8, 6, 4, 0, 3, 5]⟩,
  ⟨198, [7, 8, 6, 4, 0, 3, 1, 5, 3, 2]⟩,
  ⟨199, [7, 8, 6, 4, 0, 3, 1, 5, 3, 2, 0]⟩,
  ⟨200, [7, 8, 6, 4, 0, 3, 2, 5, 3]⟩,
  ⟨201, [7, 8, 6, 4, 0, 3, 1, 5, 3]⟩,
  ⟨202, [7, 8, 6, 4]⟩,
  ⟨203, [7, 8, 6, 4, 0]⟩,
  ⟨204, [7, 8, 6, 4, 1]⟩,
  ⟨205, [7, 8, 6, 4, 2]⟩,
  ⟨206, [7, 8, 6, 4, 0, 3, 2]⟩,
  ⟨207, [7, 8, 6, 4, 0, 3, 1]⟩,
  ⟨208, [7, 8, 6, 4, 3]⟩,
  ⟨209, [7, 8, 6, 4, 0, 3]⟩,
  ⟨210, [8, 6, 4, 0, 3, 7]⟩,
  ⟨211, [8, 6, 4, 3, 7]⟩,
  ⟨212, [8, 6, 4, 0, 3, 1, 7]⟩,
  ⟨213, [8, 6, 4, 0, 3, 2, 7]⟩,
  ⟨214, [8, 6, 4, 2, 7]⟩,
  ⟨215, [8, 6, 4, 1, 7]⟩,
  ⟨216, [8, 6, 4, 0, 7]⟩,
  ⟨217, [8, 6, 4, 7]⟩,
  ⟨218, [8, 6, 4, 0, 3, 1, 5, 3, 7]⟩,
  ⟨219, [8, 6, 4, 0, 3, 2, 5, 3, 7]⟩,
  ⟨220, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6, 4]⟩,
  ⟨221, [8, 6, 4, 0, 3, 1, 5, 3, 2, 7]⟩,
  ⟨222, [8, 6, 4, 0, 3, 5, 7]⟩,
  ⟨223, [8, 6, 4, 3, 5, 7]⟩,
  ⟨224, [8, 6, 4, 0, 3, 1, 5, 7]⟩,
  ⟨225, [8, 6, 4, 0, 3, 2, 5, 7]⟩,
  ⟨226, [7, 8, 6, 7, 8]⟩,
  ⟨227, [7, 8, 6]⟩,
  ⟨228, [8, 6, 4, 0, 3, 4, 7]⟩,
  ⟨229, [7, 8, 6, 4, 0, 3, 4, 5, 6]⟩,
  ⟨230, [8, 6, 4, 0, 3, 4, 5, 3, 7]⟩,
  ⟨231, [7, 8, 6, 4, 0, 3, 2, 5, 3, 4, 6]⟩,
  ⟨232, [8, 6, 4, 0, 3, 1, 5, 3, 4, 7]⟩,
  ⟨233, [7, 8, 6, 4, 0, 3, 1, 5, 3, 4, 6]⟩,
  ⟨234, [8, 6, 4, 0, 3, 2, 5, 3, 4, 7]⟩,
  ⟨235, [7, 8, 6, 4, 0, 3, 4, 5, 3, 6]⟩,
  ⟨236, [8, 6, 4, 0, 3, 4, 5, 7]⟩,
  ⟨237, [7, 8, 6, 4, 0, 3, 4, 6]⟩,
  ⟨238, [8, 7]⟩,
  ⟨239, [7]⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
def orbit1 : List Witness := [
  ⟨1, []⟩,
  ⟨2, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5]⟩,
  ⟨3, [6, 4, 0, 3, 4, 5]⟩,
  ⟨4, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4]⟩,
  ⟨5, [6, 4, 0, 3, 2, 5, 3, 4]⟩,
  ⟨6, [6, 4, 0, 3, 2, 5, 3, 4, 0]⟩,
  ⟨7, [6, 4, 0, 3, 1, 5, 3, 4]⟩,
  ⟨8, [6, 4, 0, 3, 1, 5, 3, 4, 0]⟩,
  ⟨9, [6, 4, 0, 3, 4, 5, 3]⟩,
  ⟨10, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3]⟩,
  ⟨11, [6, 4, 0, 3, 4]⟩,
  ⟨12, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0, 3, 4]⟩,
  ⟨14, [6, 4, 0, 3, 2, 5]⟩,
  ⟨15, [6, 4, 0, 3, 1, 5]⟩,
  ⟨16, [6, 4, 3, 5]⟩,
  ⟨17, [6, 4, 0, 3, 5]⟩,
  ⟨18, [6, 4, 0, 3, 1, 5, 3, 2]⟩,
  ⟨19, [6, 4, 0, 3, 1, 5, 3, 2, 0]⟩,
  ⟨20, [6, 4, 0, 3, 2, 5, 3]⟩,
  ⟨21, [6, 4, 0, 3, 1, 5, 3]⟩,
  ⟨22, [6, 4]⟩,
  ⟨23, [6, 4, 0]⟩,
  ⟨24, [6, 4, 1]⟩,
  ⟨25, [6, 4, 2]⟩,
  ⟨26, [6, 4, 0, 3, 2]⟩,
  ⟨27, [6, 4, 0, 3, 1]⟩,
  ⟨28, [6, 4, 3]⟩,
  ⟨29, [6, 4, 0, 3]⟩,
  ⟨30, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4]⟩,
  ⟨31, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0]⟩,
  ⟨32, [6, 4, 0, 3, 2, 5, 3, 4, 0, 6, 4, 3, 5]⟩,
  ⟨33, [6, 4, 0, 3, 1, 5, 3, 4, 0, 6, 4, 3, 5]⟩,
  ⟨34, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0, 3, 2]⟩,
  ⟨35, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0, 3, 1]⟩,
  ⟨36, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 3]⟩,
  ⟨37, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0, 3]⟩,
  ⟨38, [6, 4, 0, 3, 2, 5, 3, 4, 0, 6, 4]⟩,
  ⟨39, [6, 4, 0, 3, 1, 5, 3, 4, 0, 6, 4]⟩,
  ⟨40, [6, 4, 0, 3, 4, 5, 3, 6, 4]⟩,
  ⟨41, [6, 4, 0, 3, 4, 5, 3, 6, 4, 0]⟩,
  ⟨42, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 6, 4]⟩,
  ⟨43, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 6, 4, 0]⟩,
  ⟨44, [6, 4, 0, 3, 2, 5, 3, 4, 0, 6, 4, 3]⟩,
  ⟨45, [6, 4, 0, 3, 1, 5, 3, 4, 0, 6, 4, 3]⟩,
  ⟨78, [6]⟩,
  ⟨79, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6]⟩,
  ⟨80, [6, 4, 0, 3, 4, 5, 6]⟩,
  ⟨81, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 6]⟩,
  ⟨82, [6, 4, 0, 3, 2, 5, 3, 4, 6]⟩,
  ⟨83, [6, 4, 0, 3, 2, 5, 3, 4, 0, 6]⟩,
  ⟨84, [6, 4, 0, 3, 1, 5, 3, 4, 6]⟩,
  ⟨85, [6, 4, 0, 3, 1, 5, 3, 4, 0, 6]⟩,
  ⟨86, [6, 4, 0, 3, 4, 5, 3, 6]⟩,
  ⟨87, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 6]⟩,
  ⟨88, [6, 4, 0, 3, 4, 6]⟩,
  ⟨89, [6, 4, 0, 3, 1, 5, 3, 2, 0, 4, 3, 5, 6, 4, 0, 3, 4, 6]⟩
]

def orbit2 : List Witness := [
  ⟨2, []⟩,
  ⟨3, [5, 3, 1, 0, 2, 3]⟩,
  ⟨4, [5, 3]⟩,
  ⟨5, [5, 3, 1, 0]⟩,
  ⟨6, [5, 3, 1]⟩,
  ⟨7, [5, 3, 2, 0]⟩,
  ⟨8, [5, 3, 2]⟩,
  ⟨9, [5, 3, 1, 0, 2]⟩,
  ⟨10, [5]⟩,
  ⟨11, [5, 3, 1, 0, 2, 3, 5]⟩,
  ⟨14, [5, 3, 1, 0, 4, 3]⟩,
  ⟨15, [5, 3, 2, 0, 4, 3]⟩,
  ⟨16, [5, 3, 1, 0, 2, 3, 4, 0]⟩,
  ⟨17, [5, 3, 1, 0, 2, 3, 4]⟩,
  ⟨18, [5, 3, 4, 0]⟩,
  ⟨19, [5, 3, 4]⟩,
  ⟨20, [5, 3, 1, 0, 4]⟩,
  ⟨21, [5, 3, 2, 0, 4]⟩,
  ⟨22, [5, 3, 1, 0, 2, 3, 4, 0, 5, 3]⟩,
  ⟨23, [5, 3, 1, 0, 2, 3, 4, 5, 3]⟩,
  ⟨24, [5, 3, 1, 0, 2, 3, 4, 0, 5, 3, 1]⟩,
  ⟨25, [5, 3, 1, 0, 2, 3, 4, 0, 5, 3, 2]⟩,
  ⟨26, [5, 3, 1, 0, 4, 3, 5]⟩,
  ⟨27, [5, 3, 2, 0, 4, 3, 5]⟩,
  ⟨28, [5, 3, 1, 0, 2, 3, 4, 0, 5]⟩,
  ⟨29, [5, 3, 1, 0, 2, 3, 4, 5]⟩,
  ⟨78, [5, 3, 1, 0, 2, 3, 4, 0, 5, 3, 4]⟩
]

def orbit3 : List Witness := [
  ⟨11, []⟩,
  ⟨22, [4, 0, 3]⟩,
  ⟨23, [4, 3]⟩,
  ⟨24, [4, 0, 3, 1]⟩,
  ⟨25, [4, 0, 3, 2]⟩,
  ⟨26, [4, 2]⟩,
  ⟨27, [4, 1]⟩,
  ⟨28, [4, 0]⟩,
  ⟨29, [4]⟩,
  ⟨78, [4, 0, 3, 4]⟩
]

def orbit4 : List Witness := [
  ⟨3, []⟩,
  ⟨4, [3, 1, 0, 2]⟩,
  ⟨5, [3, 2]⟩,
  ⟨6, [3, 2, 0]⟩,
  ⟨7, [3, 1]⟩,
  ⟨8, [3, 1, 0]⟩,
  ⟨9, [3]⟩,
  ⟨10, [3, 1, 0, 2, 3]⟩
]

def orbit5 : List Witness := [
  ⟨14, []⟩,
  ⟨15, [2, 1]⟩,
  ⟨16, [2, 0]⟩,
  ⟨17, [2]⟩
]

def orbit6 : List Witness := [
  ⟨4, []⟩,
  ⟨5, [1, 0]⟩,
  ⟨6, [1]⟩
]

def orbit7 : List Witness := [
  ⟨5, []⟩,
  ⟨6, [0]⟩
]

def inverse : Square 8 := !![0, (-1 / 2), 0, 0, 0, 0, 0, (1 / 2);
    0, 0, (-1 / 2), 0, 0, 0, 0, (1 / 2);
    (-1 / 4), (1 / 4), (1 / 4), (-1 / 4), (1 / 4), (1 / 4), (1 / 4), (-3 / 4);
    (-1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (-5 / 4);
    0, 0, 0, 0, (-1 / 2), 0, 0, (1 / 2);
    0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, (-1 / 2), 0, (1 / 2);
    0, 0, 0, 0, 0, 0, (-1 / 2), (1 / 2)]

def basisIndices : Fin 8 → ℕ := ![0, 1, 2, 11, 3, 14, 4, 5]

def basis (i : Fin 8) : Row 8 := rootAt roots (basisIndices i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rootsNodup : roots.Nodup := by
  have encode : roots.map rootCode = rootCodes := by decide +kernel
  exact List.Nodup.of_map rootCode (encode.symm ▸ (by decide +kernel : rootCodes.Nodup))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move0Checked : checkMove Q roots move0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move1Checked : checkMove Q roots move1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move2Checked : checkMove Q roots move2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move3Checked : checkMove Q roots move3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move4Checked : checkMove Q roots move4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move5Checked : checkMove Q roots move5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move6Checked : checkMove Q roots move6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move7Checked : checkMove Q roots move7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem move8Checked : checkMove Q roots move8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem movesChecked : moves.all (checkMove Q roots) = true := by
  simp only [moves, List.all_cons, List.all_nil,
    move0Checked, move1Checked, move2Checked, move3Checked, move4Checked, move5Checked, move6Checked, move7Checked, move8Checked, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit0Checked : checkOrbit Q roots moves [] 0 orbit0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster0Card : (roster Q roots [] 0).card = 240 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [] 0)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 240
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [] 0)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 240 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit1Checked : checkOrbit Q roots moves [0] 1 orbit1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster1Card : (roster Q roots [0] 1).card = 56 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [0] 1)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 56
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [0] 1)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 56 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit2Checked : checkOrbit Q roots moves [1, 0] 2 orbit2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster2Card : (roster Q roots [1, 0] 2).card = 27 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [1, 0] 2)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 27
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [1, 0] 2)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 27 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit3Checked : checkOrbit Q roots moves [2, 1, 0] 11 orbit3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster3Card : (roster Q roots [2, 1, 0] 11).card = 10 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [2, 1, 0] 11)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 10
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [2, 1, 0] 11)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit4Checked : checkOrbit Q roots moves [11, 2, 1, 0] 3 orbit4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster4Card : (roster Q roots [11, 2, 1, 0] 3).card = 8 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [11, 2, 1, 0] 3)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 8
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [11, 2, 1, 0] 3)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 8 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit5Checked : checkOrbit Q roots moves [3, 11, 2, 1, 0] 14 orbit5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster5Card : (roster Q roots [3, 11, 2, 1, 0] 14).card = 4 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [3, 11, 2, 1, 0] 14)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 4
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [3, 11, 2, 1, 0] 14)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit6Checked : checkOrbit Q roots moves [14, 3, 11, 2, 1, 0] 4 orbit6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster6Card : (roster Q roots [14, 3, 11, 2, 1, 0] 4).card = 3 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [14, 3, 11, 2, 1, 0] 4)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 3
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [14, 3, 11, 2, 1, 0] 4)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem orbit7Checked : checkOrbit Q roots moves [4, 14, 3, 11, 2, 1, 0] 5 orbit7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem roster7Card : (roster Q roots [4, 14, 3, 11, 2, 1, 0] 5).card = 2 := by
  unfold roster
  change (((List.range roots.length).filter (eligible Q roots [4, 14, 3, 11, 2, 1, 0] 5)).map
    (fun j => roots[j]?.getD 0)).toFinset.card = 2
  calc
    _ = ((List.range roots.length).filter (eligible Q roots [4, 14, 3, 11, 2, 1, 0] 5)).length :=
      RootGroupCount.filtered_index_map_card roots rootsNodup 0 _
    _ = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inverseChecked : (Matrix.of fun i j => basis j i) * inverse = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem order : Nat.card (symmetries Q roots) = 696729600 := by
  have step0 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([].map (rootAt roots))) = (roster Q roots [] 0).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 0) ?_ (by decide +kernel) orbit0Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step1 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([0].map (rootAt roots))) = (roster Q roots [0] 1).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 1) ?_ (by decide +kernel) orbit1Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step2 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([1, 0].map (rootAt roots))) = (roster Q roots [1, 0] 2).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 2) ?_ (by decide +kernel) orbit2Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step3 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([2, 1, 0].map (rootAt roots))) = (roster Q roots [2, 1, 0] 11).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([11, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 11) ?_ (by decide +kernel) orbit3Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step4 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([11, 2, 1, 0].map (rootAt roots))) = (roster Q roots [11, 2, 1, 0] 3).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([3, 11, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 3) ?_ (by decide +kernel) orbit4Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([11, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step5 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([3, 11, 2, 1, 0].map (rootAt roots))) = (roster Q roots [3, 11, 2, 1, 0] 14).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([14, 3, 11, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 14) ?_ (by decide +kernel) orbit5Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([3, 11, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step6 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([14, 3, 11, 2, 1, 0].map (rootAt roots))) = (roster Q roots [14, 3, 11, 2, 1, 0] 4).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([4, 14, 3, 11, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 4) ?_ (by decide +kernel) orbit6Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([14, 3, 11, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have step7 : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([4, 14, 3, 11, 2, 1, 0].map (rootAt roots))) = (roster Q roots [4, 14, 3, 11, 2, 1, 0] 5).card *
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
        ([5, 4, 14, 3, 11, 2, 1, 0].map (rootAt roots))) := by
    apply count_step movesChecked (s := 5) ?_ (by decide +kernel) orbit7Checked
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ([4, 14, 3, 11, 2, 1, 0] : List ℕ).all (fun k => decide (k < roots.length)) = true
        by decide +kernel) j hj)
  have last : Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
      ([5, 4, 14, 3, 11, 2, 1, 0].map (rootAt roots))) = 1 := by
    apply card_final basis ?_ inverse inverseChecked
    intro i
    exact List.mem_map_of_mem (show basisIndices i ∈ ([5, 4, 14, 3, 11, 2, 1, 0] : List ℕ) by
      fin_cases i <;> decide)
  have ht : Nat.card (symmetries Q roots) =
      Nat.card (RootGroupCount.fixed (G := symmetries Q roots) ([] : List (Row 8))) := by
    rw [RootGroupCount.fixed_nil]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  rw [ht]
  change Nat.card (RootGroupCount.fixed (G := symmetries Q roots)
    (([] : List ℕ).map (rootAt roots))) = 696729600
  rw [step0, step1, step2, step3, step4, step5, step6, step7, last,
    roster0Card, roster1Card, roster2Card, roster3Card, roster4Card, roster5Card, roster6Card, roster7Card]

end RootE8

open RationalRootGroups

private theorem finite_order_witness {n b : ℕ} {G : Subgroup (GLQ n)}
    (h : Nat.card G = 2*b) (hb : 0 < b) :
    ∃ K : Subgroup (GLQ n), Finite K ∧ Nat.card K = 2*b :=
  ⟨G, Nat.finite_of_card_ne_zero (by rw [h]; omega), h⟩

theorem OMA.solution : OMA.R_oeis_a085495_R1_H1_R1.H1 := by
  intro n b h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> cases h
  · exact finite_order_witness RootA2.order (by decide)
  · exact finite_order_witness RootF4.order (by decide)
  · exact finite_order_witness RootE6.order (by decide)
  · exact finite_order_witness RootE8.order (by decide)
  · obtain ⟨G, hG⟩ := RootGroupCount.rationalBlockProduct
      (symmetries RootE8.Q RootE8.roots) (symmetries RootA2.Q RootA2.roots)
    have h : Nat.card G = 2*4180377600 := by rw [hG, RootE8.order, RootA2.order]
    exact finite_order_witness h (by decide)

