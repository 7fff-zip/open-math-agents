import OMAStatements.S_mo_230861
import Mathlib

namespace OMA.P_mo_230861

/-- Coordinates with respect to the basis `h, t h, e, t e` of `k[t]/(t^2) ⊗ span{h, e}`,
`[h, e] = e`, over the field with two elements. -/
def L : Type := Fin 4 → ZMod 2

instance : AddCommGroup L := inferInstanceAs (AddCommGroup (Fin 4 → ZMod 2))

instance : Module (ZMod 2) L := inferInstanceAs (Module (ZMod 2) (Fin 4 → ZMod 2))

instance : FiniteDimensional (ZMod 2) L :=
  inferInstanceAs (FiniteDimensional (ZMod 2) (Fin 4 → ZMod 2))

/-- The coordinate `i` of `x`. -/
def c (x : L) (i : Fin 4) : ZMod 2 := (x : Fin 4 → ZMod 2) i

/-- The element with given coordinates. -/
def mk (a b d e : ZMod 2) : L := (![a, b, d, e] : Fin 4 → ZMod 2)

lemma ext' {x y : L} (h0 : c x 0 = c y 0) (h1 : c x 1 = c y 1) (h2 : c x 2 = c y 2)
    (h3 : c x 3 = c y 3) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

@[simp] lemma c_add (x y : L) (i : Fin 4) : c (x + y) i = c x i + c y i := rfl
@[simp] lemma c_sub (x y : L) (i : Fin 4) : c (x - y) i = c x i - c y i := rfl
@[simp] lemma c_neg (x : L) (i : Fin 4) : c (-x) i = - c x i := rfl
@[simp] lemma c_zero (i : Fin 4) : c (0 : L) i = 0 := rfl
@[simp] lemma c_smul (r : ZMod 2) (x : L) (i : Fin 4) : c (r • x) i = r * c x i := rfl
@[simp] lemma c_mk0 (a b d e : ZMod 2) : c (mk a b d e) 0 = a := rfl
@[simp] lemma c_mk1 (a b d e : ZMod 2) : c (mk a b d e) 1 = b := rfl
@[simp] lemma c_mk2 (a b d e : ZMod 2) : c (mk a b d e) 2 = d := rfl
@[simp] lemma c_mk3 (a b d e : ZMod 2) : c (mk a b d e) 3 = e := rfl

/-- The bracket. -/
def br (x y : L) : L :=
  mk 0 0 (c x 0 * c y 2 - c x 2 * c y 0)
    (c x 0 * c y 3 - c x 3 * c y 0 + c x 1 * c y 2 - c x 2 * c y 1)

instance : Bracket L L := ⟨br⟩

lemma c_br (x y : L) : (c ⁅x, y⁆ 0 = 0) ∧ (c ⁅x, y⁆ 1 = 0) ∧
    (c ⁅x, y⁆ 2 = c x 0 * c y 2 - c x 2 * c y 0) ∧
    (c ⁅x, y⁆ 3 = c x 0 * c y 3 - c x 3 * c y 0 + c x 1 * c y 2 - c x 2 * c y 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp] lemma c_br0 (x y : L) : c ⁅x, y⁆ 0 = 0 := rfl
@[simp] lemma c_br1 (x y : L) : c ⁅x, y⁆ 1 = 0 := rfl
@[simp] lemma c_br2 (x y : L) : c ⁅x, y⁆ 2 = c x 0 * c y 2 - c x 2 * c y 0 := rfl
@[simp] lemma c_br3 (x y : L) :
    c ⁅x, y⁆ 3 = c x 0 * c y 3 - c x 3 * c y 0 + c x 1 * c y 2 - c x 2 * c y 1 := rfl

instance : LieRing L where
  add_lie x y z := by apply ext' <;> simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3] <;> ring
  lie_add x y z := by apply ext' <;> simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3] <;> ring
  lie_self x := by apply ext' <;> simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3] <;> ring
  leibniz_lie x y z := by apply ext' <;> simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3] <;> ring

instance : LieAlgebra (ZMod 2) L where
  lie_smul r x y := by apply ext' <;> simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3] <;> ring

lemma two_eq : (2 : ZMod 2) = 0 := rfl

/-- The derivation `d/dt ⊗ id`. -/
def Dlin : L →ₗ[ZMod 2] L where
  toFun x := mk (c x 1) 0 (c x 3) 0
  map_add' x y := by apply ext' <;> simp
  map_smul' r x := by apply ext' <;> simp

@[simp] lemma c_D0 (x : L) : c (Dlin x) 0 = c x 1 := rfl
@[simp] lemma c_D1 (x : L) : c (Dlin x) 1 = 0 := rfl
@[simp] lemma c_D2 (x : L) : c (Dlin x) 2 = c x 3 := rfl
@[simp] lemma c_D3 (x : L) : c (Dlin x) 3 = 0 := rfl

/-- The derivation. -/
def D : LieDerivation (ZMod 2) L L where
  toLinearMap := Dlin
  leibniz' a b := by
    show Dlin ⁅a, b⁆ = ⁅a, Dlin b⁆ - ⁅b, Dlin a⁆
    apply ext'
    · simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3, c_D0, c_D1, c_D2, c_D3]; ring
    · simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3, c_D0, c_D1, c_D2, c_D3]; ring
    · simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3, c_D0, c_D1, c_D2, c_D3]; ring
    · simp only [c_add, c_sub, c_neg, c_zero, c_smul, c_br0, c_br1, c_br2, c_br3, c_D0, c_D1, c_D2, c_D3]
      linear_combination (-(c a 1 * c b 3 - c a 3 * c b 1)) * two_eq

/-- The ideal `t h, e, t e`. -/
def N : LieIdeal (ZMod 2) L where
  carrier := {x | c x 0 = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [hx, hy]
  zero_mem' := rfl
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [hx]
  lie_mem := by
    intro x m _
    rfl

lemma mem_N (x : L) : x ∈ N ↔ c x 0 = 0 := Iff.rfl

/-- The ideal `e, t e`. -/
def J : LieIdeal (ZMod 2) L where
  carrier := {x | c x 0 = 0 ∧ c x 1 = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [hx.1, hx.2, hy.1, hy.2]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [hx.1, hx.2]
  lie_mem := by
    intro x m _
    exact ⟨rfl, rfl⟩

lemma solvable : LieAlgebra.IsSolvable L := by
  rw [LieAlgebra.isSolvable_iff (ZMod 2)]
  refine ⟨2, ?_⟩
  have h1 : LieAlgebra.derivedSeries (ZMod 2) L 1 ≤ J := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    exact ⟨rfl, rfl⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x hx y hy
  have hx' := h1 hx
  have hy' := h1 hy
  rw [LieSubmodule.mem_bot]
  apply ext'
  · rfl
  · rfl
  · simp [hx'.1, hy'.1]
  · simp [hx'.1, hx'.2, hy'.1, hy'.2]

lemma N_nilpotent : LieRing.IsNilpotent N := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ZMod 2)]
  intro x
  refine ⟨2, ?_⟩
  ext y
  have hx : c (x : L) 0 = 0 := x.2
  have hy : c (y : L) 0 = 0 := y.2
  simp only [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LinearMap.zero_apply,
    LieSubmodule.coe_zero, LieSubmodule.coe_bracket]
  apply ext'
  · rfl
  · rfl
  · simp [hx, hy]
  · simp [hx, hy]

lemma zmod2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

lemma le_N (I : LieIdeal (ZMod 2) L) (hI : LieRing.IsNilpotent I) : I ≤ N := by
  intro x hx
  by_contra hne
  have h1 : c x 0 = 1 := zmod2 _ hne
  let te : L := mk 0 0 0 1
  have hte : ⁅te, x⁆ = te := by
    apply ext' <;> simp [te, h1]
  have hteI : te ∈ I := by
    rw [← hte]
    exact I.lie_mem hx
  have hxte : ⁅x, te⁆ = te := by
    apply ext' <;> simp [te, h1]
  have hn := (LieAlgebra.isNilpotent_iff_forall (R := ZMod 2)).1 hI ⟨x, hx⟩
  obtain ⟨n, hn⟩ := hn
  have key : ∀ k : ℕ, ((LieAlgebra.ad (ZMod 2) I ⟨x, hx⟩) ^ k) ⟨te, hteI⟩ = ⟨te, hteI⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply]
      apply Subtype.ext
      simp only [LieSubmodule.coe_bracket]
      exact hxte
  have := key n
  rw [hn, LinearMap.zero_apply] at this
  have h3 : c te 3 = c (0 : L) 3 := by
    rw [show (0 : L) = ((0 : I) : L) from rfl, this]
  simp [te] at h3

end OMA.P_mo_230861

open OMA.P_mo_230861 in
theorem OMA.solution : type_of% @OMA.S_mo_230861.main := by
  refine ⟨2, ZMod 2, inferInstance, inferInstance, L, inferInstance, inferInstance,
    Nat.prime_two, inferInstance, solvable, N, ⟨N_nilpotent, le_N⟩, D, mk 0 1 0 0, rfl, ?_⟩
  intro h
  have : c (D (mk 0 1 0 0)) 0 = 0 := h
  exact absurd this (by decide)
