import OMAStatements.S_mo_194207

-- Problem: Is there a faithful transitive locally finite action of the modular group?
-- Upstream: formal-conjectures statements/mo-194207.lean:0 (declaration OMA.S_mo_194207.main)
-- Credit: @Chihiro-g

namespace OMA.MO194207

open scoped MatrixGroups
open Matrix ModularGroup

/-- Free product of cyclic groups of orders 2 and 3. -/
abbrev M23 : Type :=
  Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))

def sM : M23 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
def tM : M23 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))

lemma sM_sq : sM * sM = 1 := by
  change Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)) *
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)) = 1
  rw [← map_mul, ← ofAdd_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, ofAdd_zero, map_one]

lemma sM_inv : sM⁻¹ = sM := by
  exact inv_eq_of_mul_eq_one_right sM_sq

lemma tM_cube : tM * tM * tM = 1 := by
  change Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) *
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) *
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) = 1
  rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add]
  have h : (1 : ZMod 3) + 1 + 1 = 0 := by decide
  rw [h, ofAdd_zero, map_one]

lemma tM_inv : tM⁻¹ = tM * tM := by
  apply inv_eq_of_mul_eq_one_right
  simpa [mul_assoc] using tM_cube

/-- Letters for reduced words in `M23`. -/
inductive Letter : Type
  | s : Letter
  | t1 : Letter
  | t2 : Letter
deriving DecidableEq

def Letter.isS : Letter → Bool
  | .s => true
  | _ => false

def isReduced : List Letter → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.isS != b.isS) && isReduced (b :: rest)

def evalLetterM : Letter → M23
  | .s => sM
  | .t1 => tM
  | .t2 => tM * tM

def evalM : List Letter → M23
  | [] => 1
  | a :: w => evalLetterM a * evalM w

lemma evalM_append (w₁ w₂ : List Letter) : evalM (w₁ ++ w₂) = evalM w₁ * evalM w₂ := by
  induction w₁ with
  | nil => simp [evalM]
  | cons a rest ih => simp [evalM, ih, mul_assoc]

def consRed (a : Letter) : List Letter → List Letter
  | [] => [a]
  | b :: rest =>
    match a, b with
    | .s, .s => rest
    | .t1, .t1 => .t2 :: rest
    | .t1, .t2 => rest
    | .t2, .t1 => rest
    | .t2, .t2 => .t1 :: rest
    | _, _ => a :: b :: rest

lemma isReduced_tail {a : Letter} {w : List Letter} (h : isReduced (a :: w) = true) :
    isReduced w = true := by
  cases w with
  | nil => rfl
  | cons b rest =>
    simp [isReduced] at h
    exact h.2

lemma isReduced_consRed (a : Letter) (w : List Letter) (hw : isReduced w = true) :
    isReduced (consRed a w) = true := by
  cases w with
  | nil => cases a <;> rfl
  | cons b rest =>
    cases a <;> cases b <;> simp [consRed]
    · exact isReduced_tail hw
    · simp [isReduced, Letter.isS, hw]
    · simp [isReduced, Letter.isS, hw]
    · simp [isReduced, Letter.isS, hw]
    · cases rest with
      | nil => rfl
      | cons c rest' =>
        simp [isReduced, Letter.isS] at hw ⊢
        exact hw
    · exact isReduced_tail hw
    · simp [isReduced, Letter.isS, hw]
    · exact isReduced_tail hw
    · cases rest with
      | nil => rfl
      | cons c rest' =>
        simp [isReduced, Letter.isS] at hw ⊢
        exact hw

lemma evalM_consRed (a : Letter) (w : List Letter) :
    evalM (consRed a w) = evalLetterM a * evalM w := by
  cases w with
  | nil => simp [consRed, evalM]
  | cons b rest =>
    cases a <;> cases b <;> simp [consRed, evalM, evalLetterM, ← mul_assoc]
    · exact sM_sq
    · exact tM_cube
    · exact tM_cube
    · exact tM_cube

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val < 2 := a.val_lt
  have : a.val = 0 ∨ a.val = 1 := by omega
  rcases this with h0 | h1
  · left; exact (ZMod.val_eq_zero a).1 h0
  · right; rw [← ZMod.natCast_zmod_val a, h1]; rfl

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h : a.val < 3 := a.val_lt
  have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases this with h0 | h1 | h2
  · left; exact (ZMod.val_eq_zero a).1 h0
  · right; left; rw [← ZMod.natCast_zmod_val a, h1]; rfl
  · right; right; rw [← ZMod.natCast_zmod_val a, h2]; rfl

lemma exists_reduced (g : M23) : ∃ w : List Letter, isReduced w = true ∧ evalM w = g := by
  induction g using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], rfl, rfl⟩
  | inl_mul m x ih =>
    rcases ih with ⟨w, hw, rfl⟩
    have hm : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := rfl
    rw [hm]
    generalize Multiplicative.toAdd m = k
    rcases zmod2_cases k with rfl | rfl
    · exact ⟨w, hw, by rw [ofAdd_zero, map_one, one_mul]⟩
    · exact ⟨consRed .s w, isReduced_consRed .s w hw, by rw [evalM_consRed]; rfl⟩
  | inr_mul n x ih =>
    rcases ih with ⟨w, hw, rfl⟩
    have hn : n = Multiplicative.ofAdd (Multiplicative.toAdd n) := rfl
    rw [hn]
    generalize Multiplicative.toAdd n = k
    rcases zmod3_cases k with rfl | rfl | rfl
    · exact ⟨w, hw, by rw [ofAdd_zero, map_one, one_mul]⟩
    · exact ⟨consRed .t1 w, isReduced_consRed .t1 w hw, by rw [evalM_consRed]; rfl⟩
    · refine ⟨consRed .t2 w, isReduced_consRed .t2 w hw, ?_⟩
      rw [evalM_consRed]
      have h2 : Monoid.Coprod.inr (Multiplicative.ofAdd (2 : ZMod 3)) =
          (tM * tM : M23) := by
        change Monoid.Coprod.inr (Multiplicative.ofAdd (2 : ZMod 3)) =
          Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) *
          Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
        rw [← map_mul, ← ofAdd_add]
        rfl
      rw [h2]
      rfl

/-! ### Isomorphism `PSL(2, ℤ) ≃* M23` -/

def U : SL(2, ℤ) := ModularGroup.S * ModularGroup.T

lemma coe_U : (U : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  ext i j
  rw [U, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply]

lemma coe_U_sq : ((U * U : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [coe_U, Matrix.mul_apply]

lemma S_mul_S : ModularGroup.S * ModularGroup.S = -1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, Matrix.mul_apply]

lemma U_cube : U * U * U = -1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [coe_U, Matrix.mul_apply]

lemma neg_one_mem_center : (-1 : SL(2, ℤ)) ∈ Subgroup.center (SL(2, ℤ)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext i j
  simp

lemma mem_center_SL2Z_iff (g : SL(2, ℤ)) :
    g ∈ Subgroup.center (SL(2, ℤ)) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hT := hg ModularGroup.T
    have hS := hg ModularGroup.S
    have hT00 : (ModularGroup.T * g : SL(2, ℤ)) 0 0 = (g * ModularGroup.T : SL(2, ℤ)) 0 0 := by
      rw [hT]
    have hT11 : (ModularGroup.T * g : SL(2, ℤ)) 1 1 = (g * ModularGroup.T : SL(2, ℤ)) 1 1 := by
      rw [hT]
    have hT01 : (ModularGroup.T * g : SL(2, ℤ)) 0 1 = (g * ModularGroup.T : SL(2, ℤ)) 0 1 := by
      rw [hT]
    have hS00 : (ModularGroup.S * g : SL(2, ℤ)) 0 0 = (g * ModularGroup.S : SL(2, ℤ)) 0 0 := by
      rw [hS]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] at hT00 hT11 hT01 hS00
    have h10 : g 1 0 = 0 := by omega
    have h01 : g 0 1 = 0 := by omega
    have hdiag : g 0 0 = g 1 1 := by omega
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.prop
      rwa [Matrix.det_fin_two] at this
    rw [h01, h10, hdiag] at hdet
    have hsq : g 1 1 * g 1 1 = 1 := by linarith
    have hval : g 1 1 = 1 ∨ g 1 1 = -1 := mul_self_eq_one_iff.mp hsq
    rcases hval with h1 | h1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag, h1]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag, h1]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact neg_one_mem_center

def sPSL : PSL(2, ℤ) := QuotientGroup.mk ModularGroup.S
def uPSL : PSL(2, ℤ) := QuotientGroup.mk U

lemma mk_neg_one_eq_one : (QuotientGroup.mk (-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1 :=
  (QuotientGroup.eq_one_iff _).2 neg_one_mem_center

lemma sPSL_sq : sPSL * sPSL = 1 := by
  change QuotientGroup.mk (ModularGroup.S * ModularGroup.S) = 1
  rw [S_mul_S, mk_neg_one_eq_one]

lemma uPSL_cube : uPSL * uPSL * uPSL = 1 := by
  change QuotientGroup.mk (U * U * U) = 1
  rw [U_cube, mk_neg_one_eq_one]

def homZMod2 {G : Type*} [Group G] (g : G) (hg : g * g = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change g ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod 2)).val =
      g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    have ha : a = 0 ∨ a = 1 := zmod2_cases a
    have hb : b = 0 ∨ b = 1 := zmod2_cases b
    have hv0 : (0 : ZMod 2).val = 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [hv0]
    · simp [hv0, hv1]
    · simp [hv0, hv1]
    · simp [h11, hv1, hg]

def homZMod3 {G : Type*} [Group G] (g : G) (hg : g * g * g = 1) :
    Multiplicative (ZMod 3) →* G where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change g ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod 3)).val =
      g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := zmod3_cases a
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := zmod3_cases b
    have hv0 : (0 : ZMod 3).val = 0 := by decide
    have hv1 : (1 : ZMod 3).val = 1 := by decide
    have hv2 : (2 : ZMod 3).val = 2 := by decide
    have h11 : ((1 : ZMod 3) + 1).val = 2 := by decide
    have h12 : ((1 : ZMod 3) + 2).val = 0 := by decide
    have h21 : ((2 : ZMod 3) + 1).val = 0 := by decide
    have h22 : ((2 : ZMod 3) + 2).val = 1 := by decide
    have hsq : g ^ 2 = g * g := sq g
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp [hv0]
    · simp [hv0, hv1]
    · simp [hv0, hv2]
    · simp [hv0, hv1]
    · simp [h11, hv1, hsq]
    · simp [h12, hv1, hv2, hsq, ← mul_assoc, hg]
    · simp [hv0, hv2]
    · simp [h21, hv1, hv2, hsq, hg]
    · simp only [h22, hv2, pow_one, hsq]
      rw [← mul_assoc, hg, one_mul]

def phi2 : Multiplicative (ZMod 2) →* PSL(2, ℤ) := homZMod2 sPSL sPSL_sq
def phi3 : Multiplicative (ZMod 3) →* PSL(2, ℤ) := homZMod3 uPSL uPSL_cube

def phi : M23 →* PSL(2, ℤ) := Monoid.Coprod.lift phi2 phi3

lemma phi_sM : phi sM = sPSL := by
  change sPSL ^ (1 : ZMod 2).val = sPSL
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rw [hv1, pow_one]

lemma phi_tM : phi tM = uPSL := by
  change uPSL ^ (1 : ZMod 3).val = uPSL
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  rw [hv1, pow_one]

lemma phi_surjective : Function.Surjective phi := by
  rw [← MonoidHom.range_eq_top]
  rw [eq_top_iff]
  intro q _
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set (SL(2, ℤ))) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  refine Subgroup.closure_induction (p := fun x _ => (QuotientGroup.mk x : PSL(2, ℤ)) ∈ phi.range)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨sM, phi_sM⟩
    · refine ⟨sM * tM, ?_⟩
      rw [map_mul, phi_sM, phi_tM]
      change QuotientGroup.mk (ModularGroup.S * U) = QuotientGroup.mk ModularGroup.T
      rw [QuotientGroup.eq]
      have h : (ModularGroup.S * U)⁻¹ * ModularGroup.T = -1 := by
        have hSU : ModularGroup.S * U = -ModularGroup.T := by
          ext i j
          rw [Matrix.SpecialLinearGroup.coe_mul]
          fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, coe_U, ModularGroup.coe_T, Matrix.mul_apply]
        rw [hSU]
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, Matrix.adjugate_fin_two, Matrix.mul_apply]
      rw [h]
      exact neg_one_mem_center
  · exact phi.range.one_mem
  · intro x y _ _ hx hy
    exact phi.range.mul_mem hx hy
  · intro x _ hx
    exact phi.range.inv_mem hx

def evalLetterSL : Letter → SL(2, ℤ)
  | .s => ModularGroup.S
  | .t1 => U
  | .t2 => U * U

def evalSL : List Letter → SL(2, ℤ)
  | [] => 1
  | a :: w => evalLetterSL a * evalSL w

lemma phi_evalM (w : List Letter) : phi (evalM w) = QuotientGroup.mk (evalSL w) := by
  induction w with
  | nil => simp [evalM, evalSL]
  | cons a rest ih =>
    simp only [evalM, evalSL, map_mul, ih]
    cases a with
    | s => rw [evalLetterM, evalLetterSL, phi_sM]; rfl
    | t1 => rw [evalLetterM, evalLetterSL, phi_tM]; rfl
    | t2 => rw [evalLetterM, evalLetterSL, map_mul, phi_tM]; rfl

def actSL (M : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

lemma actSL_mul (M N : SL(2, ℤ)) (p : ℤ × ℤ) : actSL (M * N) p = actSL M (actSL N p) := by
  simp only [actSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  constructor <;> ring

lemma actSL_S (p : ℤ × ℤ) : actSL ModularGroup.S p = (-p.2, p.1) := by
  simp [actSL, ModularGroup.S]

lemma actSL_U (p : ℤ × ℤ) : actSL U p = (-p.2, p.1 + p.2) := by
  simp [actSL, coe_U]

lemma actSL_U_sq (p : ℤ × ℤ) : actSL (U * U) p = (-p.1 - p.2, p.1) := by
  simp only [actSL, coe_U_sq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_fin_one, Prod.mk.injEq]
  constructor <;> ring

lemma ping_pong_aux : ∀ (w : List Letter) (hne : w ≠ []), isReduced w = true →
    ∀ p : ℤ × ℤ,
      (if (w.getLast hne).isS then p.1 * p.2 < 0 else p.1 * p.2 > 0) →
      let q := actSL (evalSL w) p
      (if (w.head hne).isS then q.1 * q.2 > 0 else q.1 * q.2 < 0) ∧
      (w = [.s] ∨ |p.1| + |p.2| < |q.1| + |q.2|) := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro hne hred p hp
    cases rest with
    | nil =>
      cases a with
      | s =>
        simp [evalSL, evalLetterSL, actSL_S, Letter.isS] at hp ⊢
        nlinarith
      | t1 =>
        simp [evalSL, evalLetterSL, actSL_U, Letter.isS] at hp ⊢
        constructor
        · nlinarith [sq_nonneg p.2]
        · rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h; rw [h] at hp; simp at hp) with h1 | h1
          · have h2 : p.2 < 0 := by nlinarith
            have h12 : p.1 + p.2 < 0 := by linarith
            rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h12]
            linarith
          · have h2 : p.2 > 0 := by nlinarith
            have h12 : 0 < p.1 + p.2 := by linarith
            rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h12]
            linarith
      | t2 =>
        simp [evalSL, evalLetterSL, actSL_U_sq, Letter.isS] at hp ⊢
        constructor
        · nlinarith [sq_nonneg p.1]
        · rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h; rw [h] at hp; simp at hp) with h1 | h1
          · have h2 : p.2 < 0 := by nlinarith
            have h12 : 0 < -p.1 - p.2 := by linarith
            rw [abs_of_neg h1, abs_of_neg h2, abs_of_pos h12]
            linarith
          · have h2 : p.2 > 0 := by nlinarith
            have h12 : -p.1 - p.2 < 0 := by linarith
            rw [abs_of_pos h1, abs_of_pos h2, abs_of_neg h12]
            linarith
    | cons b rest' =>
      have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have hred_ab : (a.isS != b.isS) = true := by
        simp only [isReduced, Bool.and_eq_true] at hred; exact hred.1
      have hred' : isReduced (b :: rest') = true := isReduced_tail hred
      have hp' : if ((b :: rest').getLast hne').isS then p.1 * p.2 < 0 else p.1 * p.2 > 0 := by
        simpa [List.getLast_cons hne'] using hp
      have hih := ih hne' hred' p hp'
      set q' := actSL (evalSL (b :: rest')) p with hq'_def
      have hq_eq : actSL (evalSL (a :: b :: rest')) p = actSL (evalLetterSL a) q' := by
        rw [evalSL, actSL_mul]
      dsimp only
      rw [hq_eq]
      cases a with
      | s =>
        have hb : b.isS = false := by cases b <;> simp [Letter.isS] at hred_ab ⊢
        have hq'neg : q'.1 * q'.2 < 0 := by simpa [hb] using hih.1
        have hq'norm : |p.1| + |p.2| < |q'.1| + |q'.2| := by
          rcases hih.2 with hbs | hnorm
          · exfalso; cases hbs; simp [Letter.isS] at hb
          · exact hnorm
        simp [evalLetterSL, actSL_S, Letter.isS]
        constructor
        · nlinarith
        · linarith
      | t1 =>
        have hb : b.isS = true := by cases b <;> simp [Letter.isS] at hred_ab ⊢
        have hq'pos : q'.1 * q'.2 > 0 := by simpa [hb] using hih.1
        have hq'ge : |p.1| + |p.2| ≤ |q'.1| + |q'.2| := by
          rcases hih.2 with hbs | hnorm
          · rw [hbs] at hq'_def
            simp [evalSL, evalLetterSL, actSL_S] at hq'_def
            rw [hq'_def]; simp [abs_neg]; linarith
          · exact le_of_lt hnorm
        simp [evalLetterSL, actSL_U, Letter.isS]
        constructor
        · nlinarith [sq_nonneg q'.2]
        · rcases lt_or_gt_of_ne (show q'.1 ≠ 0 by intro h; rw [h] at hq'pos; simp at hq'pos) with h1 | h1
          · have h2 : q'.2 < 0 := by nlinarith
            have h12 : q'.1 + q'.2 < 0 := by linarith
            rw [abs_of_neg h1, abs_of_neg h2] at hq'ge
            rw [abs_of_neg h2, abs_of_neg h12]
            linarith
          · have h2 : q'.2 > 0 := by nlinarith
            have h12 : 0 < q'.1 + q'.2 := by linarith
            rw [abs_of_pos h1, abs_of_pos h2] at hq'ge
            rw [abs_of_pos h2, abs_of_pos h12]
            linarith
      | t2 =>
        have hb : b.isS = true := by cases b <;> simp [Letter.isS] at hred_ab ⊢
        have hq'pos : q'.1 * q'.2 > 0 := by simpa [hb] using hih.1
        have hq'ge : |p.1| + |p.2| ≤ |q'.1| + |q'.2| := by
          rcases hih.2 with hbs | hnorm
          · rw [hbs] at hq'_def
            simp [evalSL, evalLetterSL, actSL_S] at hq'_def
            rw [hq'_def]; simp [abs_neg]; linarith
          · exact le_of_lt hnorm
        simp [evalLetterSL, actSL_U_sq, Letter.isS]
        constructor
        · nlinarith [sq_nonneg q'.1]
        · rcases lt_or_gt_of_ne (show q'.1 ≠ 0 by intro h; rw [h] at hq'pos; simp at hq'pos) with h1 | h1
          · have h2 : q'.2 < 0 := by nlinarith
            have h12 : 0 < -q'.1 - q'.2 := by linarith
            rw [abs_of_neg h1, abs_of_neg h2] at hq'ge
            rw [abs_of_pos h12, abs_of_neg h1]
            linarith
          · have h2 : q'.2 > 0 := by nlinarith
            have h12 : -q'.1 - q'.2 < 0 := by linarith
            rw [abs_of_pos h1, abs_of_pos h2] at hq'ge
            rw [abs_of_neg h12, abs_of_pos h1]
            linarith

lemma phi_evalM_ne_one {w : List Letter} (hne : w ≠ []) (hred : isReduced w = true) :
    phi (evalM w) ≠ 1 := by
  intro h1
  rw [phi_evalM, QuotientGroup.eq_one_iff, mem_center_SL2Z_iff] at h1
  let p : ℤ × ℤ := if (w.getLast hne).isS then (1, -1) else (1, 1)
  have hp : if (w.getLast hne).isS then p.1 * p.2 < 0 else p.1 * p.2 > 0 := by
    dsimp [p]; split_ifs <;> norm_num
  have hpp := ping_pong_aux w hne hred p hp
  rcases hpp.2 with rfl | hnorm
  · rcases h1 with h1 | h1
    · have : (ModularGroup.S : SL(2, ℤ)) 0 0 = (1 : SL(2, ℤ)) 0 0 := by simpa [evalSL, evalLetterSL] using congrFun (congrFun (congrArg Subtype.val h1) 0) 0
      simp [ModularGroup.S] at this
    · have : (ModularGroup.S : SL(2, ℤ)) 0 0 = (-1 : SL(2, ℤ)) 0 0 := by simpa [evalSL, evalLetterSL] using congrFun (congrFun (congrArg Subtype.val h1) 0) 0
      simp [ModularGroup.S] at this
  · rcases h1 with h1 | h1
    · rw [h1] at hnorm
      simp [actSL] at hnorm
    · rw [h1] at hnorm
      simp [actSL] at hnorm

lemma phi_injective : Function.Injective phi := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases exists_reduced g with ⟨w, hred, rfl⟩
  cases w with
  | nil => rfl
  | cons a rest =>
    exact absurd hg (phi_evalM_ne_one (List.cons_ne_nil a rest) hred)

noncomputable def ePSL : PSL(2, ℤ) ≃* M23 :=
  (MulEquiv.ofBijective phi ⟨phi_injective, phi_surjective⟩).symm

/-! ### Conjugacy normal form in `M23` -/

def evalBoolT (b : Bool) : M23 := if b then tM * tM else tM

def evalEs : List Bool → M23
  | [] => 1
  | b :: rest => evalEs rest * (evalBoolT b * sM)

lemma evalEs_append_singleton (es : List Bool) (b : Bool) :
    evalEs (es ++ [b]) = (evalBoolT b * sM) * evalEs es := by
  induction es with
  | nil => simp [evalEs]
  | cons a rest ih => simp [evalEs, ih, mul_assoc]

lemma isReduced_append_left {w₁ w₂ : List Letter} (h : isReduced (w₁ ++ w₂) = true) :
    isReduced w₁ = true := by
  induction w₁ with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, isReduced, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

lemma isReduced_replace_last {mid : List Letter} {b c : Letter}
    (h : isReduced (mid ++ [b]) = true) (hbc : b.isS = c.isS) :
    isReduced (mid ++ [c]) = true := by
  induction mid with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append, isReduced, Bool.and_eq_true] at h ⊢
      exact ⟨by rw [← hbc]; exact h.1, trivial⟩
    | cons d rest' =>
      simp only [List.cons_append, isReduced, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

lemma isReduced_append_s {w : List Letter} (hne : w ≠ []) (hred : isReduced w = true)
    (hlast : (w.getLast hne).isS = false) :
    isReduced (w ++ [.s]) = true := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      cases a <;> simp [isReduced, Letter.isS] at hlast ⊢
    | cons b rest' =>
      simp only [List.cons_append, isReduced, Bool.and_eq_true] at hred ⊢
      have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne'] at hlast
      exact ⟨hred.1, ih hne' hred.2 hlast⟩

lemma ts_word_to_es : ∀ (w : List Letter) (hne : w ≠ []),
    isReduced w = true →
    (w.head hne).isS = false →
    (w.getLast hne).isS = true →
    ∃ es : List Bool, es ≠ [] ∧ evalM w = evalEs es := by
  suffices h : ∀ n : ℕ, ∀ (w : List Letter) (hne : w ≠ []),
      w.length = n → isReduced w = true →
      (w.head hne).isS = false → (w.getLast hne).isS = true →
      ∃ es : List Bool, es ≠ [] ∧ evalM w = evalEs es by
    intro w hne; exact h w.length w hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hne hlen hred hhead hlast
    cases w with
    | nil => exact absurd rfl hne
    | cons a rest =>
      cases rest with
      | nil =>
        simp at hhead hlast
        rw [hhead] at hlast
        cases hlast
      | cons b rest' =>
        have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
        simp only [List.head_cons] at hhead
        simp only [isReduced, Bool.and_eq_true] at hred
        have hb : b = .s := by
          have hne_isS : (a.isS != b.isS) = true := hred.1
          cases a <;> cases b <;> simp [Letter.isS] at hhead hne_isS ⊢
        subst hb
        let bt : Bool := match a with | .t2 => true | _ => false
        have ha_eq : evalLetterM a = evalBoolT bt := by
          cases a <;> simp [Letter.isS] at hhead <;> simp [evalLetterM, evalBoolT, bt]
        cases rest' with
        | nil =>
          refine ⟨[bt], List.cons_ne_nil _ _, ?_⟩
          rw [evalM, evalM, evalM, ha_eq]
          simp [evalEs, evalLetterM]
        | cons c rest'' =>
          have hne'' : c :: rest'' ≠ [] := List.cons_ne_nil _ _
          have hred'' : isReduced (c :: rest'') = true := isReduced_tail hred.2
          have hc : c.isS = false := by
            have h1 : ((Letter.s).isS != c.isS) = true := by
              simp only [isReduced, Bool.and_eq_true] at hred
              exact hred.2.1
            cases c <;> simp [Letter.isS] at h1 ⊢
          have hlast'' : ((c :: rest'').getLast hne'').isS = true := by
            simpa [List.getLast_cons hne', List.getLast_cons hne''] using hlast
          have hlen'' : (c :: rest'').length < n := by
            simp only [List.length_cons] at hlen ⊢; omega
          rcases ih (c :: rest'').length hlen'' (c :: rest'') hne'' rfl hred'' (by simpa using hc) hlast'' with
            ⟨es, hes, heval⟩
          refine ⟨es ++ [bt], by simp, ?_⟩
          rw [evalEs_append_singleton, ← heval, evalM, evalM, ha_eq]
          simp [evalLetterM, mul_assoc]

lemma pow_six_eq_one_of_conj {g c : M23} (h : (c * g * c⁻¹) ^ 6 = 1) : g ^ 6 = 1 := by
  rw [conj_pow] at h
  have h2 : c⁻¹ * (c * g ^ 6 * c⁻¹) * c = c⁻¹ * 1 * c := by rw [h]
  simpa [mul_assoc] using h2

lemma exists_conj_normal (g : M23) :
    g ^ 6 = 1 ∨ ∃ (c : M23) (es : List Bool), es ≠ [] ∧ c * g * c⁻¹ = evalEs es := by
  rcases exists_reduced g with ⟨w, hred, rfl⟩
  suffices h : ∀ n : ℕ, ∀ w : List Letter, w.length = n → isReduced w = true →
      (evalM w) ^ 6 = 1 ∨ ∃ (c : M23) (es : List Bool), es ≠ [] ∧ c * evalM w * c⁻¹ = evalEs es by
    exact h w.length w rfl hred
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hred
    cases w with
    | nil =>
      left; simp [evalM]
    | cons a rest =>
      cases rest with
      | nil =>
        left
        cases a with
        | s =>
          simp only [evalM, evalLetterM, mul_one]
          have h2 : sM ^ 2 = 1 := by rw [sq]; exact sM_sq
          have : (6 : ℕ) = 2 * 3 := rfl
          rw [this, pow_mul, h2, one_pow]
        | t1 =>
          simp only [evalM, evalLetterM, mul_one]
          have h3 : tM ^ 3 = 1 := by simpa [pow_succ, mul_assoc] using tM_cube
          have : (6 : ℕ) = 3 * 2 := rfl
          rw [this, pow_mul, h3, one_pow]
        | t2 =>
          simp only [evalM, evalLetterM, mul_one]
          have h3 : (tM * tM) ^ 3 = 1 := by
            have ht3 : tM ^ 3 = 1 := by simpa [pow_succ, mul_assoc] using tM_cube
            calc (tM * tM) ^ 3 = (tM ^ 2) ^ 3 := by rw [sq]
              _ = tM ^ (2 * 3) := by rw [← pow_mul]
              _ = (tM ^ 3) ^ 2 := by rw [mul_comm, pow_mul]
              _ = 1 := by rw [ht3, one_pow]
          have : (6 : ℕ) = 3 * 2 := rfl
          rw [this, pow_mul, h3, one_pow]
      | cons b rest' =>
        have hne_rest : b :: rest' ≠ [] := List.cons_ne_nil _ _
        let mid := (b :: rest').dropLast
        have hsplit0 : b :: rest' = mid ++ [(b :: rest').getLast hne_rest] :=
          (List.dropLast_append_getLast hne_rest).symm
        generalize hlastL : (b :: rest').getLast hne_rest = lastL at hsplit0
        have hlen_mid : mid.length + 2 = n := by
          have := congrArg List.length hsplit0
          simp at this hlen
          omega
        by_cases hsame : a.isS = lastL.isS
        · have hred_rest : isReduced (mid ++ [lastL]) = true := by
            rw [← hsplit0]; exact isReduced_tail hred
          have hconj_eq : (evalLetterM a)⁻¹ * evalM (a :: b :: rest') * ((evalLetterM a)⁻¹)⁻¹ =
              evalM mid * (evalLetterM lastL * evalLetterM a) := by
            rw [inv_inv, hsplit0, evalM, evalM_append]
            simp [evalM, mul_assoc]
          have hstep : ∃ w' : List Letter, w'.length < n ∧ isReduced w' = true ∧
              evalM w' = (evalLetterM a)⁻¹ * evalM (a :: b :: rest') * ((evalLetterM a)⁻¹)⁻¹ := by
            rw [hconj_eq]
            cases a <;> cases lastL <;> simp [Letter.isS] at hsame
            · refine ⟨mid, by omega, isReduced_append_left hred_rest, ?_⟩
              simp [evalLetterM, sM_sq]
            · refine ⟨mid ++ [.t2], by simp; omega,
                isReduced_replace_last hred_rest rfl, ?_⟩
              simp [evalM_append, evalM, evalLetterM]
            · refine ⟨mid, by omega, isReduced_append_left hred_rest, ?_⟩
              simp [evalLetterM, ← mul_assoc, tM_cube]
            · refine ⟨mid, by omega, isReduced_append_left hred_rest, ?_⟩
              simp [evalLetterM, ← mul_assoc, tM_cube]
            · refine ⟨mid ++ [.t1], by simp; omega,
                isReduced_replace_last hred_rest rfl, ?_⟩
              simp only [evalM_append, evalM, evalLetterM, mul_one]
              have h4 : (tM * tM) * (tM * tM) = tM := by
                rw [← mul_assoc, tM_cube, one_mul]
              rw [h4]
          rcases hstep with ⟨w', hw'len, hw'red, hw'eq⟩
          rcases ih w'.length hw'len w' rfl hw'red with h6 | ⟨c', es, hes, hc'⟩
          · left
            rw [hw'eq] at h6
            exact pow_six_eq_one_of_conj h6
          · right
            refine ⟨c' * (evalLetterM a)⁻¹, es, hes, ?_⟩
            rw [hw'eq] at hc'
            simpa [mul_assoc] using hc'
        · right
          cases ha : a.isS
          · have hlast_true : lastL.isS = true := by
              cases hl : lastL.isS <;> simp [ha, hl] at hsame ⊢
            have hne_w : a :: b :: rest' ≠ [] := List.cons_ne_nil _ _
            have hlast_w : ((a :: b :: rest').getLast hne_w).isS = true := by
              simpa [List.getLast_cons hne_rest, hlastL] using hlast_true
            rcases ts_word_to_es (a :: b :: rest') hne_w hred (by simpa using ha) hlast_w with
              ⟨es, hes, hev⟩
            exact ⟨1, es, hes, by simpa using hev⟩
          · have ha_s : a = .s := by cases a <;> simp [Letter.isS] at ha ⊢
            have hlast_false : lastL.isS = false := by
              cases hl : lastL.isS <;> simp [ha, hl] at hsame ⊢
            have hred_rest : isReduced (b :: rest') = true := isReduced_tail hred
            have hb_false : b.isS = false := by
              simp only [isReduced, Bool.and_eq_true, ha_s, Letter.isS] at hred
              cases b <;> simp [Letter.isS] at hred ⊢
            let w2 := (b :: rest') ++ [.s]
            have hne_w2 : w2 ≠ [] := by simp [w2]
            have hred_w2 : isReduced w2 = true :=
              isReduced_append_s hne_rest hred_rest (by rw [hlastL]; exact hlast_false)
            have hhead_w2 : (w2.head hne_w2).isS = false := by simpa [w2] using hb_false
            have hlast_w2 : (w2.getLast hne_w2).isS = true := by simp [w2, Letter.isS]
            rcases ts_word_to_es w2 hne_w2 hred_w2 hhead_w2 hlast_w2 with ⟨es, hes, hev⟩
            refine ⟨sM, es, hes, ?_⟩
            rw [← hev]
            simp only [w2, ha_s, evalM, evalM_append, evalLetterM, sM_inv, mul_one, ← mul_assoc,
              sM_sq, one_mul]

/-! ### Finite partial `(s, t)`-graphs and primitive extensions -/

inductive Reachable (t : ℕ → ℕ) (s : ℕ → Option ℕ) : ℕ → ℕ → Prop
  | refl (x : ℕ) : Reachable t s x x
  | stepT {x y : ℕ} : Reachable t s x y → Reachable t s x (t y)
  | stepS {x y z : ℕ} : Reachable t s x y → s y = some z → Reachable t s x z

structure State where
  N : ℕ
  t : ℕ → ℕ
  s : ℕ → Option ℕ
  hN : 0 < N
  ht_lt : ∀ x < N, t x < N
  ht_cube : ∀ x < N, t (t (t x)) = x
  hs_lt : ∀ x y, s x = some y → x < N ∧ y < N
  hs_symm : ∀ x y, s x = some y → s y = some x
  hconn : ∀ x < N, Reachable t s 0 x
  hfree : ∃ x < N, s x = none

structure Extends (st₁ st₂ : State) : Prop where
  le_N : st₁.N ≤ st₂.N
  t_eq : ∀ x < st₁.N, st₂.t x = st₁.t x
  s_eq : ∀ x y, st₁.s x = some y → st₂.s x = some y

lemma Extends.refl (st : State) : Extends st st :=
  ⟨le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

lemma Extends.trans {a b c : State} (h₁ : Extends a b) (h₂ : Extends b c) : Extends a c :=
  ⟨le_trans h₁.le_N h₂.le_N,
   fun x hx => (h₂.t_eq x (lt_of_lt_of_le hx h₁.le_N)).trans (h₁.t_eq x hx),
   fun x y hxy => h₂.s_eq x y (h₁.s_eq x y hxy)⟩

lemma Reachable.extends {st₁ st₂ : State} (he : Extends st₁ st₂) {x y : ℕ}
    (hx : x < st₁.N) (hr : Reachable st₁.t st₁.s x y) :
    y < st₁.N ∧ Reachable st₂.t st₂.s x y := by
  induction hr with
  | refl => exact ⟨hx, .refl x⟩
  | stepT _ ih =>
    exact ⟨st₁.ht_lt _ ih.1, by rw [← he.t_eq _ ih.1]; exact .stepT ih.2⟩
  | stepS _ hsy ih =>
    exact ⟨(st₁.hs_lt _ _ hsy).2, .stepS ih.2 (he.s_eq _ _ hsy)⟩

def initState : State where
  N := 3
  t x := if x = 0 then 1 else if x = 1 then 2 else 0
  s _ := none
  hN := by omega
  ht_lt x hx := by split_ifs <;> omega
  ht_cube x hx := by
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  hs_lt x y h := by cases h
  hs_symm x y h := by cases h
  hconn x hx := by
    have h0 : Reachable (fun x => if x = 0 then 1 else if x = 1 then 2 else 0) (fun _ => none) 0 0 :=
      .refl 0
    have h1 : Reachable (fun x => if x = 0 then 1 else if x = 1 then 2 else 0) (fun _ => none) 0 1 := by
      simpa using h0.stepT
    have h2 : Reachable (fun x => if x = 0 then 1 else if x = 1 then 2 else 0) (fun _ => none) 0 2 := by
      simpa using h1.stepT
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  hfree := ⟨0, by omega, rfl⟩

/-- Primitive 1: attach a fresh `t`-triangle `{N, N+1, N+2}` to a free stub `u`. -/
def attachTriangle (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) : State where
  N := st.N + 3
  t x :=
    if x = st.N then st.N + 1
    else if x = st.N + 1 then st.N + 2
    else if x = st.N + 2 then st.N
    else st.t x
  s x :=
    if x = u then some st.N
    else if x = st.N then some u
    else st.s x
  hN := by omega
  ht_lt x hx := by
    split_ifs
    · omega
    · omega
    · omega
    · have : x < st.N := by omega
      have := st.ht_lt x this
      omega
  ht_cube x hx := by
    by_cases h0 : x = st.N
    · subst h0; simp
    · by_cases h1 : x = st.N + 1
      · subst h1; simp
      · by_cases h2 : x = st.N + 2
        · subst h2; simp
        · have hxN : x < st.N := by omega
          have ht1 : st.t x < st.N := st.ht_lt x hxN
          have ht2 : st.t (st.t x) < st.N := st.ht_lt _ ht1
          have hne1 : st.t x ≠ st.N ∧ st.t x ≠ st.N + 1 ∧ st.t x ≠ st.N + 2 := by omega
          have hne2 : st.t (st.t x) ≠ st.N ∧ st.t (st.t x) ≠ st.N + 1 ∧ st.t (st.t x) ≠ st.N + 2 := by omega
          simp [h0, h1, h2, hne1.1, hne1.2.1, hne1.2.2, hne2.1, hne2.2.1, hne2.2.2, st.ht_cube x hxN]
  hs_lt x y h := by
    split_ifs at h with h1 h2
    · cases h; omega
    · cases h; omega
    · have := st.hs_lt x y h; omega
  hs_symm x y h := by
    split_ifs at h with h1 h2
    · cases h
      rw [h1]
      have hNu : st.N ≠ u := by omega
      simp [hNu]
    · cases h
      rw [h2]
      simp
    · have hy : y ≠ u := by
        intro hyu; rw [hyu] at h; have := st.hs_symm x u h; rw [hsu] at this; cases this
      have hyN : y ≠ st.N := by
        have := (st.hs_lt x y h).2; omega
      simp [hy, hyN, st.hs_symm x y h]
  hconn x hx := by
    let t' : ℕ → ℕ := fun x =>
      if x = st.N then st.N + 1
      else if x = st.N + 1 then st.N + 2
      else if x = st.N + 2 then st.N
      else st.t x
    let s' : ℕ → Option ℕ := fun x =>
      if x = u then some st.N
      else if x = st.N then some u
      else st.s x
    have hreach_old : ∀ z < st.N, Reachable t' s' 0 z := by
      intro z hz
      have hr := st.hconn z hz
      have lift : ∀ {a b}, a < st.N → Reachable st.t st.s a b → b < st.N ∧ Reachable t' s' a b := by
        intro a b ha h
        induction h with
        | refl => exact ⟨ha, .refl a⟩
        | stepT prev ih =>
          rename_i y
          have hy := ih.1
          have ht : t' y = st.t y := by
            dsimp [t']; split_ifs <;> omega
          exact ⟨st.ht_lt _ ih.1, by rw [← ht]; exact .stepT ih.2⟩
        | stepS prev hsy ih =>
          rename_i y w
          have hne_u : y ≠ u := by intro h; rw [h, hsu] at hsy; cases hsy
          have hne_N : y ≠ st.N := ne_of_lt ih.1
          have hs : s' y = some w := by dsimp [s']; simp [hne_u, hne_N, hsy]
          exact ⟨(st.hs_lt _ _ hsy).2, .stepS ih.2 hs⟩
      exact (lift st.hN hr).2
    by_cases hxN : x < st.N
    · exact hreach_old x hxN
    · have hru : Reachable t' s' 0 u := hreach_old u hu
      have hsu' : s' u = some st.N := by simp [s']
      have hrN : Reachable t' s' 0 st.N := hru.stepS hsu'
      have hrN1 : Reachable t' s' 0 (st.N + 1) := by
        have htN : t' st.N = st.N + 1 := by simp [t']
        rw [← htN]; exact hrN.stepT
      have hrN2 : Reachable t' s' 0 (st.N + 2) := by
        have htN1 : t' (st.N + 1) = st.N + 2 := by simp [t']
        rw [← htN1]; exact hrN1.stepT
      have : x = st.N ∨ x = st.N + 1 ∨ x = st.N + 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
  hfree := by
    refine ⟨st.N + 1, by omega, ?_⟩
    have h1 : st.N + 1 ≠ u := by omega
    have h2 : st.N + 1 ≠ st.N := by omega
    have h3 : st.s (st.N + 1) = none := by
      cases hs : st.s (st.N + 1) with
      | none => rfl
      | some y => have := (st.hs_lt _ _ hs).1; omega
    simp [h1, h2, h3]

lemma extends_attachTriangle (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    Extends st (attachTriangle st u hu hsu) := by
  refine ⟨by simp [attachTriangle], ?_, ?_⟩
  · intro x hx
    simp only [attachTriangle]
    split_ifs <;> omega
  · intro x y hxy
    simp only [attachTriangle]
    have hxu : x ≠ u := by intro h; rw [h, hsu] at hxy; cases hxy
    have hxN : x ≠ st.N := by have := (st.hs_lt _ _ hxy).1; omega
    simp [hxu, hxN, hxy]

lemma attachTriangle_s_u (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).s u = some st.N := by
  simp [attachTriangle]

lemma attachTriangle_s_N (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).s st.N = some u := by
  have h : st.N ≠ u := by omega
  simp [attachTriangle, h]

lemma attachTriangle_s_N1 (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).s (st.N + 1) = none := by
  have h1 : st.N + 1 ≠ u := by omega
  have h2 : st.N + 1 ≠ st.N := by omega
  have h3 : st.s (st.N + 1) = none := by
    cases hs : st.s (st.N + 1) with
    | none => rfl
    | some y => have := (st.hs_lt _ _ hs).1; omega
  simp [attachTriangle, h1, h2, h3]

lemma attachTriangle_s_N2 (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).s (st.N + 2) = none := by
  have h1 : st.N + 2 ≠ u := by omega
  have h2 : st.N + 2 ≠ st.N := by omega
  have h3 : st.s (st.N + 2) = none := by
    cases hs : st.s (st.N + 2) with
    | none => rfl
    | some y => have := (st.hs_lt _ _ hs).1; omega
  simp [attachTriangle, h1, h2, h3]

lemma attachTriangle_s_other (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none)
    {x : ℕ} (hx : x < st.N) (hxu : x ≠ u) :
    (attachTriangle st u hu hsu).s x = st.s x := by
  have hxN : x ≠ st.N := by omega
  simp [attachTriangle, hxu, hxN]

lemma attachTriangle_t_N (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).t st.N = st.N + 1 := by
  simp [attachTriangle]

lemma attachTriangle_t_N1 (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).t (st.N + 1) = st.N + 2 := by
  simp [attachTriangle]

lemma attachTriangle_t_N2 (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none) :
    (attachTriangle st u hu hsu).t (st.N + 2) = st.N := by
  simp [attachTriangle]

/-- Primitive 2: add one `t`-fixed vertex `st.N` and connect it by `s` to `u`. -/
def addFixedConnect (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none)
    (f : ℕ) (hf : f < st.N) (hsf : st.s f = none) (hfu : f ≠ u) : State where
  N := st.N + 1
  t x := if x = st.N then st.N else st.t x
  s x := if x = u then some st.N else if x = st.N then some u else st.s x
  hN := by omega
  ht_lt x hx := by
    split_ifs with h
    · omega
    · have : x < st.N := by omega
      have := st.ht_lt x this; omega
  ht_cube x hx := by
    by_cases h0 : x = st.N
    · subst h0; simp
    · have hxN : x < st.N := by omega
      have ht1 : st.t x < st.N := st.ht_lt x hxN
      have ht2 : st.t (st.t x) < st.N := st.ht_lt _ ht1
      have h1 : st.t x ≠ st.N := by omega
      have h2 : st.t (st.t x) ≠ st.N := by omega
      simp [h0, h1, h2, st.ht_cube x hxN]
  hs_lt x y h := by
    split_ifs at h with h1 h2
    · cases h; omega
    · cases h; omega
    · have := st.hs_lt x y h; omega
  hs_symm x y h := by
    split_ifs at h with h1 h2
    · cases h
      rw [h1]
      have hNu : st.N ≠ u := by omega
      simp [hNu]
    · cases h
      rw [h2]
      simp
    · have hy : y ≠ u := by
        intro hyu; rw [hyu] at h; have := st.hs_symm x u h; rw [hsu] at this; cases this
      have hyN : y ≠ st.N := by have := (st.hs_lt x y h).2; omega
      simp [hy, hyN, st.hs_symm x y h]
  hconn x hx := by
    let t' : ℕ → ℕ := fun x => if x = st.N then st.N else st.t x
    let s' : ℕ → Option ℕ := fun x => if x = u then some st.N else if x = st.N then some u else st.s x
    have hreach_old : ∀ z < st.N, Reachable t' s' 0 z := by
      intro z hz
      have hr := st.hconn z hz
      have lift : ∀ {a b}, a < st.N → Reachable st.t st.s a b → b < st.N ∧ Reachable t' s' a b := by
        intro a b ha h
        induction h with
        | refl => exact ⟨ha, .refl a⟩
        | stepT prev ih =>
          rename_i y
          have hy := ih.1
          have ht : t' y = st.t y := by dsimp [t']; split_ifs <;> omega
          exact ⟨st.ht_lt _ ih.1, by rw [← ht]; exact .stepT ih.2⟩
        | stepS prev hsy ih =>
          rename_i y w
          have hne_u : y ≠ u := by intro h; rw [h, hsu] at hsy; cases hsy
          have hne_N : y ≠ st.N := ne_of_lt ih.1
          have hs : s' y = some w := by dsimp [s']; simp [hne_u, hne_N, hsy]
          exact ⟨(st.hs_lt _ _ hsy).2, .stepS ih.2 hs⟩
      exact (lift st.hN hr).2
    by_cases hxN : x < st.N
    · exact hreach_old x hxN
    · have hx_eq : x = st.N := by omega
      subst hx_eq
      exact (hreach_old u hu).stepS (by simp [s'])
  hfree := ⟨f, by omega, by
    have hfN : f ≠ st.N := by omega
    simp [hfu, hfN, hsf]⟩

lemma extends_addFixedConnect (st : State) (u : ℕ) (hu : u < st.N) (hsu : st.s u = none)
    (f : ℕ) (hf : f < st.N) (hsf : st.s f = none) (hfu : f ≠ u) :
    Extends st (addFixedConnect st u hu hsu f hf hsf hfu) := by
  refine ⟨by simp [addFixedConnect], ?_, ?_⟩
  · intro x hx; simp only [addFixedConnect]; split_ifs <;> omega
  · intro x y hxy
    simp only [addFixedConnect]
    have hxu : x ≠ u := by intro h; rw [h, hsu] at hxy; cases hxy
    have hxN : x ≠ st.N := by have := (st.hs_lt _ _ hxy).1; omega
    simp [hxu, hxN, hxy]

/-- Primitive 3: connect two existing free stubs `u` and `v` (possibly `u = v`) by an `s`-edge. -/
def setS (st : State) (u v : ℕ) (hu : u < st.N) (hv : v < st.N)
    (hsu : st.s u = none) (hsv : st.s v = none)
    (f : ℕ) (hf : f < st.N) (hsf : st.s f = none) (hfu : f ≠ u) (hfv : f ≠ v) : State where
  N := st.N
  t := st.t
  s x := if x = u then some v else if x = v then some u else st.s x
  hN := st.hN
  ht_lt := st.ht_lt
  ht_cube := st.ht_cube
  hs_lt x y h := by
    split_ifs at h with h1 h2
    · cases h; exact ⟨by rw [h1]; exact hu, hv⟩
    · cases h; exact ⟨by rw [h2]; exact hv, hu⟩
    · exact st.hs_lt x y h
  hs_symm x y h := by
    split_ifs at h with h1 h2
    · cases h; rw [h1]; by_cases huv : v = u <;> simp [huv]
    · cases h; rw [h2]; simp
    · have hyu : y ≠ u := by
        intro hy; rw [hy] at h; have := st.hs_symm x u h; rw [hsu] at this; cases this
      have hyv : y ≠ v := by
        intro hy; rw [hy] at h; have := st.hs_symm x v h; rw [hsv] at this; cases this
      simp [hyu, hyv, st.hs_symm x y h]
  hconn x hx := by
    let s' : ℕ → Option ℕ := fun x => if x = u then some v else if x = v then some u else st.s x
    have lift : ∀ {a b}, Reachable st.t st.s a b → Reachable st.t s' a b := by
      intro a b h
      induction h with
      | refl => exact .refl a
      | stepT _ ih => exact .stepT ih
      | stepS prev hsy ih =>
        rename_i y w
        have hne_u : y ≠ u := by intro h; rw [h, hsu] at hsy; cases hsy
        have hne_v : y ≠ v := by intro h; rw [h, hsv] at hsy; cases hsy
        exact .stepS ih (by dsimp [s']; simp [hne_u, hne_v, hsy])
    exact lift (st.hconn x hx)
  hfree := ⟨f, hf, by simp [hfu, hfv, hsf]⟩

lemma extends_setS (st : State) (u v : ℕ) (hu : u < st.N) (hv : v < st.N)
    (hsu : st.s u = none) (hsv : st.s v = none)
    (f : ℕ) (hf : f < st.N) (hsf : st.s f = none) (hfu : f ≠ u) (hfv : f ≠ v) :
    Extends st (setS st u v hu hv hsu hsv f hf hsf hfu hfv) := by
  refine ⟨le_refl _, fun _ _ => rfl, ?_⟩
  intro x y hxy
  simp only [setS]
  have hxu : x ≠ u := by intro h; rw [h, hsu] at hxy; cases hxy
  have hxv : x ≠ v := by intro h; rw [h, hsv] at hxy; cases hxy
  simp [hxu, hxv, hxy]

/-! ### Helper tasks: ensuring vertex exists, defining `s`, boosting free stubs -/

lemma exists_ensureVertex (st : State) (x : ℕ) :
    ∃ st' : State, Extends st st' ∧ x < st'.N := by
  induction x with
  | zero => exact ⟨st, Extends.refl st, st.hN⟩
  | succ k ih =>
    rcases ih with ⟨st1, he1, hk⟩
    by_cases h : k + 1 < st1.N
    · exact ⟨st1, he1, h⟩
    · rcases st1.hfree with ⟨u, hu, hsu⟩
      refine ⟨attachTriangle st1 u hu hsu,
        he1.trans (extends_attachTriangle st1 u hu hsu), ?_⟩
      simp only [attachTriangle]
      omega

lemma exists_defineS (st : State) (x : ℕ) :
    ∃ st' : State, Extends st st' ∧ x < st'.N ∧ ∃ y : ℕ, st'.s x = some y := by
  rcases exists_ensureVertex st x with ⟨st1, he1, hx1⟩
  cases hsx : st1.s x with
  | some y => exact ⟨st1, he1, hx1, y, hsx⟩
  | none =>
    refine ⟨attachTriangle st1 x hx1 hsx,
      he1.trans (extends_attachTriangle st1 x hx1 hsx),
      by simp [attachTriangle]; omega,
      st1.N, attachTriangle_s_u st1 x hx1 hsx⟩

lemma exists_boostFree3 (st : State) :
    ∃ (st' : State) (f₁ f₂ f₃ : ℕ),
      Extends st st' ∧
      f₁ < st'.N ∧ f₂ < st'.N ∧ f₃ < st'.N ∧
      f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
      st'.s f₁ = none ∧ st'.s f₂ = none ∧ st'.s f₃ = none := by
  rcases st.hfree with ⟨u, hu, hsu⟩
  let st1 := attachTriangle st u hu hsu
  have he1 : Extends st st1 := extends_attachTriangle st u hu hsu
  have h1_lt : st.N + 1 < st1.N := by simp [st1, attachTriangle]
  have h2_lt : st.N + 2 < st1.N := by simp [st1, attachTriangle]
  have hs1 : st1.s (st.N + 1) = none := attachTriangle_s_N1 st u hu hsu
  have hs2 : st1.s (st.N + 2) = none := attachTriangle_s_N2 st u hu hsu
  let st2 := attachTriangle st1 (st.N + 1) h1_lt hs1
  have he2 : Extends st1 st2 := extends_attachTriangle st1 (st.N + 1) h1_lt hs1
  refine ⟨st2, st.N + 2, st1.N + 1, st1.N + 2, he1.trans he2,
    by simp [st2, st1, attachTriangle],
    by simp [st2, st1, attachTriangle],
    by simp [st2, st1, attachTriangle],
    by simp [st1, attachTriangle],
    by simp [st1, attachTriangle],
    by omega, ?_, ?_, ?_⟩
  · rw [attachTriangle_s_other st1 (st.N + 1) h1_lt hs1 h2_lt (by omega)]
    exact hs2
  · exact attachTriangle_s_N1 st1 (st.N + 1) h1_lt hs1
  · exact attachTriangle_s_N2 st1 (st.N + 1) h1_lt hs1

/-! ### Partial word evaluation and faithfulness witnesses -/

def applyLetterPartial (st : State) (a : Letter) (x : ℕ) : Option ℕ :=
  match a with
  | .s => st.s x
  | .t1 => if x < st.N then some (st.t x) else none
  | .t2 => if x < st.N then some (st.t (st.t x)) else none

def evalPartial (st : State) : List Letter → ℕ → Option ℕ
  | [], x => if x < st.N then some x else none
  | a :: rest, x =>
    match evalPartial st rest x with
    | none => none
    | some y => applyLetterPartial st a y

lemma applyLetterPartial_extends {st₁ st₂ : State} (he : Extends st₁ st₂)
    {a : Letter} {x y : ℕ} (h : applyLetterPartial st₁ a x = some y) :
    y < st₁.N ∧ applyLetterPartial st₂ a x = some y := by
  cases a with
  | s =>
    exact ⟨(st₁.hs_lt x y h).2, he.s_eq x y h⟩
  | t1 =>
    simp only [applyLetterPartial] at h ⊢
    split_ifs at h with hx
    · cases h
      have hx2 : x < st₂.N := lt_of_lt_of_le hx he.le_N
      simp [hx2, he.t_eq x hx, st₁.ht_lt x hx]
  | t2 =>
    simp only [applyLetterPartial] at h ⊢
    split_ifs at h with hx
    · cases h
      have hx2 : x < st₂.N := lt_of_lt_of_le hx he.le_N
      have htx : st₁.t x < st₁.N := st₁.ht_lt x hx
      have htx2 : st₁.t x < st₂.N := lt_of_lt_of_le htx he.le_N
      simp [hx2, he.t_eq x hx, he.t_eq _ htx, st₁.ht_lt _ htx]

lemma evalPartial_extends {st₁ st₂ : State} (he : Extends st₁ st₂)
    (w : List Letter) {x y : ℕ} (h : evalPartial st₁ w x = some y) :
    y < st₁.N ∧ evalPartial st₂ w x = some y := by
  induction w generalizing y with
  | nil =>
    simp only [evalPartial] at h ⊢
    split_ifs at h with hx
    · cases h
      exact ⟨hx, by simp [lt_of_lt_of_le hx he.le_N]⟩
  | cons a rest ih =>
    simp only [evalPartial] at h ⊢
    cases hr : evalPartial st₁ rest x with
    | none => rw [hr] at h; cases h
    | some z =>
      rw [hr] at h
      have hz := ih hr
      rw [hz.2]
      exact applyLetterPartial_extends he h

lemma evalPartial_append (st : State) (w₁ w₂ : List Letter) (x y z : ℕ)
    (h₂ : evalPartial st w₂ x = some y) (h₁ : evalPartial st w₁ y = some z) :
    evalPartial st (w₁ ++ w₂) x = some z := by
  induction w₁ generalizing z with
  | nil =>
    simp only [evalPartial] at h₁
    split_ifs at h₁ with hy
    · cases h₁; simpa using h₂
  | cons a rest ih =>
    simp only [List.cons_append, evalPartial] at h₁ ⊢
    cases hr : evalPartial st rest y with
    | none => rw [hr] at h₁; cases h₁
    | some u =>
      rw [hr] at h₁
      rw [ih u hr]
      exact h₁

lemma isReduced_append_singleton {v : List Letter} (hne : v ≠ [])
    (hv : isReduced v = true) {a : Letter} (hva : ((v.getLast hne).isS != a.isS) = true) :
    isReduced (v ++ [a]) = true := by
  induction v with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast_singleton] at hva
      simp [isReduced, hva]
    | cons y ys =>
      simp only [List.cons_append, isReduced, Bool.and_eq_true] at hv ⊢
      have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne'] at hva
      exact ⟨hv.1, ih hne' hv.2 hva⟩

lemma isReduced_reverse : ∀ (w : List Letter), isReduced w = true → isReduced w.reverse = true := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro hred
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have h1 : (a.isS != b.isS) = true := by
        simp only [isReduced, Bool.and_eq_true] at hred; exact hred.1
      have h2 : isReduced (b :: rest') = true := isReduced_tail hred
      have ih2 : isReduced (b :: rest').reverse = true := ih h2
      rw [List.reverse_cons]
      have hne : (b :: rest').reverse ≠ [] := by simp
      have hlast_eq : ((b :: rest').reverse).getLast hne = b := by simp
      have hba : (b.isS != a.isS) = true := by cases a <;> cases b <;> simp [Letter.isS] at h1 ⊢
      exact isReduced_append_singleton hne ih2 (by rw [hlast_eq]; exact hba)

lemma exists_walk_from_s : ∀ (u : List Letter) (st : State) (cur : ℕ),
    isReduced u = true →
    cur < st.N →
    st.s cur = none →
    (∀ hne : u ≠ [], u.head hne = .s) →
    ∃ (st' : State) (endV : ℕ),
      Extends st st' ∧
      evalPartial st' u.reverse cur = some endV ∧
      (u = [] ∨ st.N ≤ endV) := by
  suffices h : ∀ n : ℕ, ∀ (u : List Letter) (st : State) (cur : ℕ),
      u.length = n → isReduced u = true → cur < st.N → st.s cur = none →
      (∀ hne : u ≠ [], u.head hne = .s) →
      ∃ (st' : State) (endV : ℕ),
        Extends st st' ∧
        evalPartial st' u.reverse cur = some endV ∧
        (u = [] ∨ st.N ≤ endV) by
    intro u st cur; exact h u.length u st cur rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u st cur hlen hred hcur hscur hhead
    cases u with
    | nil =>
      exact ⟨st, cur, Extends.refl st, by simp [evalPartial, hcur], Or.inl rfl⟩
    | cons a rest =>
      have ha : a = .s := hhead (List.cons_ne_nil a rest)
      subst ha
      let st1 := attachTriangle st cur hcur hscur
      have he1 : Extends st st1 := extends_attachTriangle st cur hcur hscur
      have hcur1 : cur < st1.N := lt_of_lt_of_le hcur he1.le_N
      have hstep_s : evalPartial st1 [.s] cur = some st.N := by
        simp [evalPartial, applyLetterPartial, hcur1, st1, attachTriangle_s_u]
      cases rest with
      | nil =>
        exact ⟨st1, st.N, he1, by simpa using hstep_s, Or.inr (le_refl _)⟩
      | cons b rest' =>
        have hb_ne_s : b ≠ .s := by
          intro hbs; subst hbs; simp [isReduced, Letter.isS] at hred
        have hred_rest : isReduced (b :: rest') = true := isReduced_tail hred
        have hred_rest' : isReduced rest' = true := isReduced_tail hred_rest
        let nextV : ℕ := match b with | .t1 => st.N + 1 | .t2 => st.N + 2 | .s => st.N
        have hnext_lt : nextV < st1.N := by
          cases b <;> simp [nextV, st1, attachTriangle]
        have hnext_ge : st.N ≤ nextV := by
          cases b <;> simp [nextV]
        have hnext_free : st1.s nextV = none := by
          cases b with
          | s => exact absurd rfl hb_ne_s
          | t1 => exact attachTriangle_s_N1 st cur hcur hscur
          | t2 => exact attachTriangle_s_N2 st cur hcur hscur
        have hstep_b : evalPartial st1 [b] st.N = some nextV := by
          have hN1 : st.N < st1.N := by simp [st1, attachTriangle]
          cases b with
          | s => exact absurd rfl hb_ne_s
          | t1 =>
            simp [evalPartial, applyLetterPartial, hN1, nextV, st1, attachTriangle_t_N]
          | t2 =>
            simp [evalPartial, applyLetterPartial, hN1, nextV, st1,
              attachTriangle_t_N, attachTriangle_t_N1]
        have hhead_rest' : ∀ hne : rest' ≠ [], rest'.head hne = .s := by
          intro hne
          cases rest' with
          | nil => exact absurd rfl hne
          | cons c rest'' =>
            simp only [isReduced, Bool.and_eq_true] at hred_rest
            have hbc := hred_rest.1
            cases b <;> cases c <;> simp [Letter.isS] at hb_ne_s hbc ⊢
        have hlen' : rest'.length < n := by simp at hlen; omega
        rcases ih rest'.length hlen' rest' st1 nextV rfl hred_rest' hnext_lt hnext_free hhead_rest' with
          ⟨st2, endV, he2, heval2, hend2⟩
        refine ⟨st2, endV, he1.trans he2, ?_, ?_⟩
        · have hs2 : evalPartial st2 [.s] cur = some st.N := (evalPartial_extends he2 [.s] hstep_s).2
          have hb2 : evalPartial st2 [b] st.N = some nextV := (evalPartial_extends he2 [b] hstep_b).2
          have h12 : evalPartial st2 ([b] ++ [.s]) cur = some nextV :=
            evalPartial_append st2 [b] [.s] cur st.N nextV hs2 hb2
          have hrev : (.s :: b :: rest').reverse = rest'.reverse ++ ([b] ++ [.s]) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrev]
          exact evalPartial_append st2 rest'.reverse ([b] ++ [.s]) cur nextV endV h12 heval2
        · rcases hend2 with rfl | hge
          · simp only [List.reverse_nil, evalPartial] at heval2
            split_ifs at heval2 with hlt
            · have heq : endV = nextV := (Option.some.inj heval2).symm
              rw [heq]; exact Or.inr hnext_ge
          · exact Or.inr (le_trans (by simp [st1, attachTriangle]) hge)

lemma exists_witness (st : State) (w : List Letter) (hne : w ≠ []) (hred : isReduced w = true) :
    ∃ (st' : State) (start endV : ℕ),
      Extends st st' ∧ evalPartial st' w start = some endV ∧ endV ≠ start := by
  have hred_rev : isReduced w.reverse = true := isReduced_reverse w hred
  have hne_rev : w.reverse ≠ [] := by simp [hne]
  rcases st.hfree with ⟨u0, hu0, hsu0⟩
  let st1 := attachTriangle st u0 hu0 hsu0
  have he1 : Extends st st1 := extends_attachTriangle st u0 hu0 hsu0
  have hN1_lt : st.N + 1 < st1.N := by simp [st1, attachTriangle]
  have hN2_lt : st.N + 2 < st1.N := by simp [st1, attachTriangle]
  have hs1 : st1.s (st.N + 1) = none := attachTriangle_s_N1 st u0 hu0 hsu0
  have hs2 : st1.s (st.N + 2) = none := attachTriangle_s_N2 st u0 hu0 hsu0
  have ht0 : st1.t st.N = st.N + 1 := attachTriangle_t_N st u0 hu0 hsu0
  have ht1 : st1.t (st.N + 1) = st.N + 2 := attachTriangle_t_N1 st u0 hu0 hsu0
  have ht2 : st1.t (st.N + 2) = st.N := attachTriangle_t_N2 st u0 hu0 hsu0
  cases hrev : w.reverse with
  | nil => exact absurd hrev hne_rev
  | cons a rest =>
    rw [hrev] at hred_rev
    have hw_eq : w = (a :: rest).reverse := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hw_eq]
    cases a with
    | s =>
      rcases exists_walk_from_s (.s :: rest) st1 (st.N + 1) hred_rev hN1_lt hs1 (fun _ => rfl) with
        ⟨st2, endV, he2, heval2, hend2⟩
      refine ⟨st2, st.N + 1, endV, he1.trans he2, heval2, ?_⟩
      rcases hend2 with h | h
      · cases h
      · simp only [st1, attachTriangle] at h; omega
    | t1 =>
      have hstep : evalPartial st1 [.t1] (st.N + 1) = some (st.N + 2) := by
        simp [evalPartial, applyLetterPartial, hN1_lt, ht1]
      cases rest with
      | nil =>
        exact ⟨st1, st.N + 1, st.N + 2, he1, hstep, by omega⟩
      | cons b rest' =>
        have hb : b = .s := by
          simp only [isReduced, Bool.and_eq_true] at hred_rev
          cases b <;> simp [Letter.isS] at hred_rev ⊢
        subst hb
        rcases exists_walk_from_s (.s :: rest') st1 (st.N + 2) (isReduced_tail hred_rev)
            hN2_lt hs2 (fun _ => rfl) with ⟨st2, endV, he2, heval2, hend2⟩
        refine ⟨st2, st.N + 1, endV, he1.trans he2, ?_, ?_⟩
        · rw [List.reverse_cons]
          exact evalPartial_append st2 (.s :: rest').reverse [.t1] (st.N + 1) (st.N + 2) endV
            (evalPartial_extends he2 [.t1] hstep).2 heval2
        · rcases hend2 with h | h
          · cases h
          · simp only [st1, attachTriangle] at h; omega
    | t2 =>
      have hstep : evalPartial st1 [.t2] (st.N + 2) = some (st.N + 1) := by
        simp [evalPartial, applyLetterPartial, hN2_lt, ht2, ht0]
      cases rest with
      | nil =>
        exact ⟨st1, st.N + 2, st.N + 1, he1, hstep, by omega⟩
      | cons b rest' =>
        have hb : b = .s := by
          simp only [isReduced, Bool.and_eq_true] at hred_rev
          cases b <;> simp [Letter.isS] at hred_rev ⊢
        subst hb
        rcases exists_walk_from_s (.s :: rest') st1 (st.N + 1) (isReduced_tail hred_rev)
            hN1_lt hs1 (fun _ => rfl) with ⟨st2, endV, he2, heval2, hend2⟩
        refine ⟨st2, st.N + 2, endV, he1.trans he2, ?_, ?_⟩
        · rw [List.reverse_cons]
          exact evalPartial_append st2 (.s :: rest').reverse [.t2] (st.N + 2) (st.N + 1) endV
            (evalPartial_extends he2 [.t2] hstep).2 heval2
        · rcases hend2 with h | h
          · cases h
          · simp only [st1, attachTriangle] at h; omega

/-! ### Closing cyclic orbits for cyclically reduced words `es : List Bool` -/

def tPow (t : ℕ → ℕ) (b : Bool) (x : ℕ) : ℕ :=
  if b then t (t x) else t x

lemma tPow_lt (st : State) (b : Bool) {x : ℕ} (hx : x < st.N) : tPow st.t b x < st.N := by
  cases b <;> simp [tPow, st.ht_lt, hx]

lemma tPow_inv (st : State) (b : Bool) {x : ℕ} (hx : x < st.N) :
    tPow st.t (!b) (tPow st.t b x) = x := by
  cases b <;> simp [tPow, st.ht_cube x hx]

lemma tPow_inv' (st : State) (b : Bool) {x : ℕ} (hx : x < st.N) :
    tPow st.t b (tPow st.t (!b) x) = x := by
  cases b <;> simp [tPow, st.ht_cube x hx]

lemma tPow_extends {st₁ st₂ : State} (he : Extends st₁ st₂) (b : Bool) {x : ℕ} (hx : x < st₁.N) :
    tPow st₂.t b x = tPow st₁.t b x := by
  cases b with
  | false => exact he.t_eq x hx
  | true =>
    simp only [tPow, ↓reduceIte]
    rw [he.t_eq x hx, he.t_eq (st₁.t x) (st₁.ht_lt x hx)]

def nextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

def prevIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

lemma prevIdx_nextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : prevIdx hm (nextIdx hm i) = i := by
  ext
  simp only [prevIdx, nextIdx]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = m := by omega
    rw [hi, Nat.mod_self, zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma nextIdx_prevIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : nextIdx hm (prevIdx hm i) = i := by
  ext
  simp only [prevIdx, nextIdx]
  by_cases h : i.val = 0
  · rw [h, zero_add]
    rw [show (m - 1) % m = m - 1 from Nat.mod_eq_of_lt (by omega)]
    have h1 : m - 1 + 1 = m := by omega
    rw [h1, Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right]
    rw [show (i.val - 1) % m = i.val - 1 from Nat.mod_eq_of_lt (by omega)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

def idxDist {m : ℕ} (i j : Fin m) : ℕ :=
  (j.val + m - i.val) % m

lemma idxDist_lt {m : ℕ} (hm : 0 < m) (i j : Fin m) : idxDist i j < m :=
  Nat.mod_lt _ hm

lemma idxDist_eq_zero_iff {m : ℕ} (hm : 0 < m) (i j : Fin m) : idxDist i j = 0 ↔ i = j := by
  constructor
  · intro h
    ext
    simp only [idxDist] at h
    by_cases hij : i.val ≤ j.val
    · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    simp only [idxDist]
    have h1 : i.val + m - i.val = m := by omega
    rw [h1, Nat.mod_self]

lemma idxDist_eq_one_iff {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    idxDist i j = 1 → j = nextIdx hm i := by
  intro h
  ext
  simp only [idxDist, nextIdx] at h ⊢
  by_cases hij : i.val ≤ j.val
  · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    have hj : i.val + 1 = j.val := by omega
    rw [hj, Nat.mod_eq_of_lt j.isLt]
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    have hi : i.val + 1 = m := by omega
    have hj : j.val = 0 := by omega
    rw [hi, hj, Nat.mod_self]

lemma idxDist_nextIdx {m : ℕ} (hm : 0 < m) (i j : Fin m) (hd : 0 < idxDist i j) :
    idxDist (nextIdx hm i) j = idxDist i j - 1 := by
  simp only [idxDist, nextIdx] at hd ⊢
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi]
    by_cases hij : i.val + 1 ≤ j.val
    · have h1 : j.val + m - (i.val + 1) = (j.val - i.val - 1) + m := by omega
      have h2 : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · have hjle : j.val ≤ i.val := by omega
      by_cases heq : j.val = i.val
      · rw [heq] at hd
        have : i.val + m - i.val = m := by omega
        rw [this, Nat.mod_self] at hd; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  · have hi' : i.val + 1 = m := by omega
    rw [hi', Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have h2 : j.val + m - i.val = j.val + 1 := by omega
    rw [h2] at hd ⊢
    by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hj]; omega
    · have : j.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hd; omega

lemma idxDist_nextIdx_prevIdx {m : ℕ} (hm : 0 < m) (i j : Fin m) (hd : 2 ≤ idxDist i j) :
    idxDist (nextIdx hm i) (prevIdx hm j) = idxDist i j - 2 := by
  have h1 : idxDist (nextIdx hm i) j = idxDist i j - 1 := idxDist_nextIdx hm i j (by omega)
  have h2 : 0 < idxDist (nextIdx hm i) j := by omega
  -- show `idxDist a (prevIdx b) = idxDist a b - 1` when `0 < idxDist a b`
  suffices hprev : ∀ a b : Fin m, 0 < idxDist a b → idxDist a (prevIdx hm b) = idxDist a b - 1 by
    rw [hprev (nextIdx hm i) j h2, h1]; omega
  intro a b hab
  simp only [idxDist, prevIdx] at hab ⊢
  by_cases hb : b.val = 0
  · rw [hb, zero_add]
    rw [show (m - 1) % m = m - 1 from Nat.mod_eq_of_lt (by omega)]
    have h3 : m - 1 + m - a.val = (m - 1 - a.val) + m := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hb, zero_add] at hab
    by_cases ha : a.val = 0
    · rw [ha, Nat.sub_zero, Nat.mod_self] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hb1 : b.val + m - 1 = (b.val - 1) + m := by omega
    rw [hb1, Nat.add_mod_right]
    rw [show (b.val - 1) % m = b.val - 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases hab' : a.val ≤ b.val - 1
    · have h3 : b.val - 1 + m - a.val = (b.val - 1 - a.val) + m := by omega
      have h4 : b.val + m - a.val = (b.val - a.val) + m := by omega
      rw [h3, h4, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases heq : a.val = b.val
      · rw [heq] at hab
        have : b.val + m - b.val = m := by omega
        rw [this, Nat.mod_self] at hab; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega

def fwdStep (st : State) (es : List Bool) (hm : 0 < es.length)
    (p : ℕ × Fin es.length) : Option (ℕ × Fin es.length) :=
  match st.s p.1 with
  | none => none
  | some y => some (tPow st.t (es.get p.2) y, nextIdx hm p.2)

def bwdStep (st : State) (es : List Bool) (hm : 0 < es.length)
    (p : ℕ × Fin es.length) : Option (ℕ × Fin es.length) :=
  let r' := prevIdx hm p.2
  let z := tPow st.t (!(es.get r')) p.1
  match st.s z with
  | none => none
  | some y => some (y, r')

lemma fwdStep_extends {st₁ st₂ : State} (he : Extends st₁ st₂) (es : List Bool) (hm : 0 < es.length)
    {p q : ℕ × Fin es.length} (h : fwdStep st₁ es hm p = some q) :
    q.1 < st₁.N ∧ fwdStep st₂ es hm p = some q := by
  simp only [fwdStep] at h ⊢
  cases hsp : st₁.s p.1 with
  | none => rw [hsp] at h; cases h
  | some y =>
    rw [hsp] at h
    cases h
    have hy : y < st₁.N := (st₁.hs_lt _ _ hsp).2
    rw [he.s_eq _ _ hsp]
    dsimp only
    rw [tPow_extends he _ hy]
    exact ⟨tPow_lt st₁ _ hy, rfl⟩

lemma fwdStep_iff_bwdStep (st : State) (es : List Bool) (hm : 0 < es.length)
    {p q : ℕ × Fin es.length} (hp : p.1 < st.N) (hq : q.1 < st.N) :
    fwdStep st es hm p = some q ↔ bwdStep st es hm q = some p := by
  rcases p with ⟨x, r⟩
  rcases q with ⟨y, r2⟩
  constructor
  · intro h
    simp only [fwdStep] at h
    cases hsx : st.s x with
    | none => rw [hsx] at h; cases h
    | some z =>
      rw [hsx] at h
      cases h
      have hz : z < st.N := (st.hs_lt _ _ hsx).2
      simp only [bwdStep, prevIdx_nextIdx]
      rw [tPow_inv st (es.get r) hz, st.hs_symm x z hsx]
  · intro h
    simp only [bwdStep] at h
    cases hsz : st.s (tPow st.t (!(es.get (prevIdx hm r2))) y) with
    | none => rw [hsz] at h; cases h
    | some u =>
      rw [hsz] at h
      cases h
      simp only [fwdStep]
      rw [st.hs_symm _ _ hsz]
      dsimp only
      rw [tPow_inv' st (es.get (prevIdx hm r2)) hq, nextIdx_prevIdx]

def iterOpt {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, a => some a
  | k + 1, a =>
    match iterOpt f k a with
    | none => none
    | some b => f b

lemma iterOpt_add {α : Type*} (f : α → Option α) (a b c : α) (k₁ k₂ : ℕ)
    (h₁ : iterOpt f k₁ a = some b) (h₂ : iterOpt f k₂ b = some c) :
    iterOpt f (k₁ + k₂) a = some c := by
  induction k₂ generalizing c with
  | zero =>
    simp only [iterOpt] at h₂; cases h₂; simpa using h₁
  | succ n ih =>
    simp only [iterOpt] at h₂
    cases h3 : iterOpt f n b with
    | none => rw [h3] at h₂; cases h₂
    | some d =>
      rw [h3] at h₂
      have h4 : k₁ + (n + 1) = (k₁ + n) + 1 := by omega
      rw [h4, iterOpt, ih d h3]
      exact h₂

lemma iterFwd_extends {st₁ st₂ : State} (he : Extends st₁ st₂) (es : List Bool) (hm : 0 < es.length)
    (k : ℕ) {p q : ℕ × Fin es.length} (hp : p.1 < st₁.N)
    (h : iterOpt (fwdStep st₁ es hm) k p = some q) :
    q.1 < st₁.N ∧ iterOpt (fwdStep st₂ es hm) k p = some q := by
  induction k generalizing q with
  | zero => simp only [iterOpt] at h ⊢; cases h; exact ⟨hp, rfl⟩
  | succ n ih =>
    simp only [iterOpt] at h ⊢
    cases h1 : iterOpt (fwdStep st₁ es hm) n p with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      have hr := ih h1
      rw [hr.2]
      exact fwdStep_extends he es hm h

lemma iterBwd_to_iterFwd (st : State) (es : List Bool) (hm : 0 < es.length)
    (k : ℕ) {p q : ℕ × Fin es.length} (hp : p.1 < st.N)
    (h : iterOpt (bwdStep st es hm) k p = some q) :
    q.1 < st.N ∧ iterOpt (fwdStep st es hm) k q = some p := by
  induction k generalizing q with
  | zero => simp only [iterOpt] at h ⊢; cases h; exact ⟨hp, rfl⟩
  | succ n ih =>
    simp only [iterOpt] at h
    cases h1 : iterOpt (bwdStep st es hm) n p with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      have hr := ih h1
      have hq_lt : q.1 < st.N := by
        simp only [bwdStep] at h
        cases hs : st.s (tPow st.t (!(es.get (prevIdx hm r.2))) r.1) with
        | none => rw [hs] at h; cases h
        | some y => rw [hs] at h; cases h; exact (st.hs_lt _ _ hs).2
      have hfwd_qr : fwdStep st es hm q = some r :=
        (fwdStep_iff_bwdStep st es hm hq_lt hr.1).2 h
      refine ⟨hq_lt, ?_⟩
      have h1_step : iterOpt (fwdStep st es hm) 1 q = some r := by
        simpa [iterOpt] using hfwd_qr
      have hsum := iterOpt_add (fwdStep st es hm) q r p 1 n h1_step hr.2
      simpa [Nat.add_comm] using hsum

lemma iterFwd_snd (st : State) (es : List Bool) (hm : 0 < es.length)
    (k : ℕ) {p q : ℕ × Fin es.length}
    (h : iterOpt (fwdStep st es hm) k p = some q) :
    q.2.val = (p.2.val + k) % es.length := by
  induction k generalizing q with
  | zero =>
    simp only [iterOpt] at h; cases h
    simp [Nat.mod_eq_of_lt p.2.isLt]
  | succ n ih =>
    simp only [iterOpt] at h
    cases h1 : iterOpt (fwdStep st es hm) n p with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      have hr := ih h1
      simp only [fwdStep] at h
      cases hs : st.s r.1 with
      | none => rw [hs] at h; cases h
      | some y =>
        rw [hs] at h; cases h
        simp only [nextIdx, hr]
        rw [Nat.mod_add_mod, Nat.add_assoc]

lemma iterOpt_cancel_left (st : State) (es : List Bool) (hm : 0 < es.length)
    (a b : ℕ) (hab : a ≤ b) {p q : ℕ × Fin es.length} (hp : p.1 < st.N)
    (ha : iterOpt (fwdStep st es hm) a p = some q)
    (hb : iterOpt (fwdStep st es hm) b p = some q) :
    iterOpt (fwdStep st es hm) (b - a) p = some p := by
  induction a generalizing b q with
  | zero =>
    simp only [iterOpt] at ha; cases ha; simpa using hb
  | succ n ih =>
    have hb_pos : 0 < b := by omega
    cases b with
    | zero => omega
    | succ m =>
      simp only [iterOpt] at ha hb
      cases h1 : iterOpt (fwdStep st es hm) n p with
      | none => rw [h1] at ha; cases ha
      | some r1 =>
        rw [h1] at ha
        cases h2 : iterOpt (fwdStep st es hm) m p with
        | none => rw [h2] at hb; cases hb
        | some r2 =>
          rw [h2] at hb
          have hr1_lt : r1.1 < st.N := (iterFwd_extends (Extends.refl st) es hm n hp h1).1
          have hr2_lt : r2.1 < st.N := (iterFwd_extends (Extends.refl st) es hm m hp h2).1
          have hq_lt : q.1 < st.N := (fwdStep_extends (Extends.refl st) es hm ha).1
          have hb1 := (fwdStep_iff_bwdStep st es hm hr1_lt hq_lt).1 ha
          have hb2 := (fwdStep_iff_bwdStep st es hm hr2_lt hq_lt).1 hb
          rw [hb1] at hb2
          cases hb2
          simpa using ih m (by omega) h1 h2

lemma iterBwd_cancel_left (st : State) (es : List Bool) (hm : 0 < es.length)
    (a b : ℕ) (hab : a ≤ b) {p q : ℕ × Fin es.length} (hp : p.1 < st.N)
    (ha : iterOpt (bwdStep st es hm) a p = some q)
    (hb : iterOpt (bwdStep st es hm) b p = some q) :
    iterOpt (bwdStep st es hm) (b - a) p = some p := by
  induction a generalizing b q with
  | zero =>
    simp only [iterOpt] at ha; cases ha; simpa using hb
  | succ n ih =>
    cases b with
    | zero => omega
    | succ m =>
      simp only [iterOpt] at ha hb
      cases h1 : iterOpt (bwdStep st es hm) n p with
      | none => rw [h1] at ha; cases ha
      | some r1 =>
        rw [h1] at ha
        cases h2 : iterOpt (bwdStep st es hm) m p with
        | none => rw [h2] at hb; cases hb
        | some r2 =>
          rw [h2] at hb
          have hr1_lt : r1.1 < st.N := (iterBwd_to_iterFwd st es hm n hp h1).1
          have hr2_lt : r2.1 < st.N := (iterBwd_to_iterFwd st es hm m hp h2).1
          have hq_lt : q.1 < st.N := by
            simp only [bwdStep] at ha
            cases hs : st.s (tPow st.t (!(es.get (prevIdx hm r1.2))) r1.1) with
            | none => rw [hs] at ha; cases ha
            | some y => rw [hs] at ha; cases ha; exact (st.hs_lt _ _ hs).2
          have hf1 := (fwdStep_iff_bwdStep st es hm hq_lt hr1_lt).2 ha
          have hf2 := (fwdStep_iff_bwdStep st es hm hq_lt hr2_lt).2 hb
          rw [hf1] at hf2
          cases hf2
          simpa using ih m (by omega) h1 h2

/-- Core connector: connects stuck forward state `(u, i)` to stuck backward stub `(v, j)`
    in exactly `idxDist i j + 1` forward steps! -/
lemma exists_connect (es : List Bool) (hm : 0 < es.length) :
    ∀ (d : ℕ) (st : State) (u v f : ℕ) (i j : Fin es.length),
      idxDist i j = d →
      u < st.N → v < st.N → f < st.N →
      st.s u = none → st.s v = none → st.s f = none →
      f ≠ u → f ≠ v →
      ∃ st' : State, Extends st st' ∧
        iterOpt (fwdStep st' es hm) (d + 1) (u, i) =
          some (tPow st'.t (es.get j) v, nextIdx hm j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro st u v f i j hd hu hv hf hsu hsv hsf hfu hfv
    by_cases hd0 : d = 0
    · subst hd0
      have hij : i = j := (idxDist_eq_zero_iff hm i j).1 hd
      subst hij
      let st' := setS st u v hu hv hsu hsv f hf hsf hfu hfv
      refine ⟨st', extends_setS st u v hu hv hsu hsv f hf hsf hfu hfv, ?_⟩
      simp [iterOpt, fwdStep, st', setS]
    · by_cases huv : u = v
      · subst huv
        by_cases hd1 : d = 1
        · subst hd1
          have hj : j = nextIdx hm i := idxDist_eq_one_iff hm i j hd
          let st' := addFixedConnect st u hu hsu f hf hsf hfu
          have he' : Extends st st' := extends_addFixedConnect st u hu hsu f hf hsf hfu
          refine ⟨st', he', ?_⟩
          have hsu' : st'.s u = some st.N := by simp [st', addFixedConnect]
          have hsN' : st'.s st.N = some u := by
            have : st.N ≠ u := by omega
            simp [st', addFixedConnect, this]
          have htN' : st'.t st.N = st.N := by simp [st', addFixedConnect]
          have htPowN : tPow st'.t (es.get i) st.N = st.N := by
            cases es.get i <;> simp [tPow, htN']
          simp only [iterOpt, fwdStep, hsu', htPowN, ← hj, hsN']
        · -- `u = v` and `d ≥ 2`: attach one triangle and reduce `d → d - 2`
          have hd2 : 2 ≤ d := by omega
          let st1 := attachTriangle st u hu hsu
          have he1 : Extends st st1 := extends_attachTriangle st u hu hsu
          let i' := nextIdx hm i
          let j' := prevIdx hm j
          let u' := tPow st1.t (es.get i) st.N
          let v' := tPow st1.t (!(es.get j')) st.N
          have hN_lt : st.N < st1.N := by simp [st1, attachTriangle]
          have hu'_val : u' = st.N + 1 ∨ u' = st.N + 2 := by
            cases hbi : es.get i
            · left
              dsimp only [u', tPow]
              rw [hbi]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact attachTriangle_t_N st u hu hsu
            · right
              dsimp only [u', tPow]
              rw [hbi]; simp only [↓reduceIte]
              rw [attachTriangle_t_N st u hu hsu]
              exact attachTriangle_t_N1 st u hu hsu
          have hv'_val : v' = st.N + 1 ∨ v' = st.N + 2 := by
            cases hbj : es.get j'
            · right
              dsimp only [v', tPow]
              rw [hbj]; simp only [Bool.not_false, ↓reduceIte]
              rw [attachTriangle_t_N st u hu hsu]
              exact attachTriangle_t_N1 st u hu hsu
            · left
              dsimp only [v', tPow]
              rw [hbj]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact attachTriangle_t_N st u hu hsu
          have hu'_lt : u' < st1.N := by rcases hu'_val with h | h <;> rw [h] <;> simp [st1, attachTriangle]
          have hv'_lt : v' < st1.N := by rcases hv'_val with h | h <;> rw [h] <;> simp [st1, attachTriangle]
          have hf_lt : f < st1.N := lt_of_lt_of_le hf he1.le_N
          have hsu' : st1.s u' = none := by
            rcases hu'_val with h | h <;> rw [h]
            · exact attachTriangle_s_N1 st u hu hsu
            · exact attachTriangle_s_N2 st u hu hsu
          have hsv' : st1.s v' = none := by
            rcases hv'_val with h | h <;> rw [h]
            · exact attachTriangle_s_N1 st u hu hsu
            · exact attachTriangle_s_N2 st u hu hsu
          have hsf1 : st1.s f = none := by
            rw [attachTriangle_s_other st u hu hsu hf hfu]; exact hsf
          have hfu' : f ≠ u' := by rcases hu'_val with h | h <;> omega
          have hfv' : f ≠ v' := by rcases hv'_val with h | h <;> omega
          have hd' : idxDist i' j' = d - 2 := by
            rw [← hd]; exact idxDist_nextIdx_prevIdx hm i j (by omega)
          rcases ih (d - 2) (by omega) st1 u' v' f i' j' hd' hu'_lt hv'_lt hf_lt hsu' hsv' hsf1 hfu' hfv' with
            ⟨st2, he2, hwalk2⟩
          refine ⟨st2, he1.trans he2, ?_⟩
          have hstep1 : iterOpt (fwdStep st2 es hm) 1 (u, i) = some (u', i') := by
            have h1 : fwdStep st1 es hm (u, i) = some (u', i') := by
              simp [fwdStep, st1, attachTriangle_s_u, u', i']
            simpa [iterOpt] using (fwdStep_extends he2 es hm h1).2
          have hmid_eq : (tPow st2.t (es.get j') v', nextIdx hm j') = (st.N, j) := by
            ext
            · rw [tPow_extends he2 (es.get j') hv'_lt]
              exact tPow_inv' st1 (es.get j') hN_lt
            · exact congrArg Fin.val (nextIdx_prevIdx hm j)
          rw [hmid_eq] at hwalk2
          have hstep3 : iterOpt (fwdStep st2 es hm) 1 (st.N, j) =
              some (tPow st2.t (es.get j) u, nextIdx hm j) := by
            have h3 : fwdStep st1 es hm (st.N, j) =
                some (tPow st1.t (es.get j) u, nextIdx hm j) := by
              simp [fwdStep, st1, attachTriangle_s_N]
            have h3' := (fwdStep_extends he2 es hm h3).2
            rw [tPow_extends he2 (es.get j) (lt_of_lt_of_le hu he1.le_N)]
            simpa [iterOpt] using h3'
          have h12 := iterOpt_add (fwdStep st2 es hm) (u, i) (u', i') (st.N, j) 1 (d - 2 + 1) hstep1 hwalk2
          have h123 := iterOpt_add (fwdStep st2 es hm) (u, i) (st.N, j)
            (tPow st2.t (es.get j) u, nextIdx hm j) (1 + (d - 2 + 1)) 1 h12 hstep3
          have hlen : 1 + (d - 2 + 1) + 1 = d + 1 := by omega
          rwa [hlen] at h123
      · -- `u ≠ v` and `d ≥ 1`: attach one triangle at `u` and reduce `d → d - 1`
        let st1 := attachTriangle st u hu hsu
        have he1 : Extends st st1 := extends_attachTriangle st u hu hsu
        let i' := nextIdx hm i
        let u' := tPow st1.t (es.get i) st.N
        have hu'_val : u' = st.N + 1 ∨ u' = st.N + 2 := by
          cases hbi : es.get i
          · left
            dsimp only [u', tPow]
            rw [hbi]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact attachTriangle_t_N st u hu hsu
          · right
            dsimp only [u', tPow]
            rw [hbi]; simp only [↓reduceIte]
            rw [attachTriangle_t_N st u hu hsu]
            exact attachTriangle_t_N1 st u hu hsu
        have hu'_lt : u' < st1.N := by rcases hu'_val with h | h <;> rw [h] <;> simp [st1, attachTriangle]
        have hv_lt : v < st1.N := lt_of_lt_of_le hv he1.le_N
        have hf_lt : f < st1.N := lt_of_lt_of_le hf he1.le_N
        have hsu' : st1.s u' = none := by
          rcases hu'_val with h | h <;> rw [h]
          · exact attachTriangle_s_N1 st u hu hsu
          · exact attachTriangle_s_N2 st u hu hsu
        have hsv1 : st1.s v = none := by
          rw [attachTriangle_s_other st u hu hsu hv (Ne.symm huv)]; exact hsv
        have hsf1 : st1.s f = none := by
          rw [attachTriangle_s_other st u hu hsu hf hfu]; exact hsf
        have hfu' : f ≠ u' := by rcases hu'_val with h | h <;> omega
        have hd' : idxDist i' j = d - 1 := by
          rw [← hd]; exact idxDist_nextIdx hm i j (by omega)
        rcases ih (d - 1) (by omega) st1 u' v f i' j hd' hu'_lt hv_lt hf_lt hsu' hsv1 hsf1 hfu' hfv with
          ⟨st2, he2, hwalk2⟩
        refine ⟨st2, he1.trans he2, ?_⟩
        have hstep1 : iterOpt (fwdStep st2 es hm) 1 (u, i) = some (u', i') := by
          have h1 : fwdStep st1 es hm (u, i) = some (u', i') := by
            simp [fwdStep, st1, attachTriangle_s_u, u', i']
          simpa [iterOpt] using (fwdStep_extends he2 es hm h1).2
        have h12 := iterOpt_add (fwdStep st2 es hm) (u, i) (u', i')
          (tPow st2.t (es.get j) v, nextIdx hm j) 1 (d - 1 + 1) hstep1 hwalk2
        have hlen : 1 + (d - 1 + 1) = d + 1 := by omega
        rwa [hlen] at h12

lemma exists_closeOrbit (st : State) (es : List Bool) (hm : 0 < es.length) (x₀ : ℕ) :
    ∃ (st' : State) (L : ℕ),
      Extends st st' ∧ x₀ < st'.N ∧ 0 < L ∧
      iterOpt (fwdStep st' es hm) L (x₀, ⟨0, hm⟩) = some (x₀, ⟨0, hm⟩) := by
  rcases exists_ensureVertex st x₀ with ⟨st0, he0, hx0⟩
  rcases exists_boostFree3 st0 with ⟨st1, f₁, f₂, f₃, he1, hf1, hf2, hf3, h12, h13, h23, hs1, hs2, hs3⟩
  have hx1 : x₀ < st1.N := lt_of_lt_of_le hx0 he1.le_N
  let p₀ : ℕ × Fin es.length := (x₀, ⟨0, hm⟩)
  by_cases hall : ∀ k ≤ st1.N * es.length, (iterOpt (fwdStep st1 es hm) k p₀).isSome
  · -- Pigeonhole on `Fin (st1.N * es.length + 1) → Fin st1.N × Fin es.length`
    let g : Fin (st1.N * es.length + 1) → Fin st1.N × Fin es.length := fun k =>
      let q := (iterOpt (fwdStep st1 es hm) k.val p₀).get (hall k.val (by omega))
      have hq_eq : iterOpt (fwdStep st1 es hm) k.val p₀ = some q := (Option.some_get _).symm
      have hq_lt : q.1 < st1.N := (iterFwd_extends (Extends.refl st1) es hm k.val hx1 hq_eq).1
      (⟨q.1, hq_lt⟩, q.2)
    have hcard : Fintype.card (Fin st1.N × Fin es.length) < Fintype.card (Fin (st1.N * es.length + 1)) := by
      simp
    rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨k₁, k₂, hne, hgeq⟩
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    have h_eq_opt : iterOpt (fwdStep st1 es hm) k₁.val p₀ = iterOpt (fwdStep st1 es hm) k₂.val p₀ := by
      have h1 := Option.some_get (hall k₁.val (by omega))
      have h2 := Option.some_get (hall k₂.val (by omega))
      rw [← h1, ← h2]
      congr 1
      have hfst := congrArg (fun z => z.1.val) hgeq
      have hsnd := congrArg Prod.snd hgeq
      exact Prod.ext hfst hsnd
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · let q := (iterOpt (fwdStep st1 es hm) k₁.val p₀).get (hall k₁.val (by omega))
      have h1 : iterOpt (fwdStep st1 es hm) k₁.val p₀ = some q := (Option.some_get _).symm
      have h2 : iterOpt (fwdStep st1 es hm) k₂.val p₀ = some q := by rw [← h_eq_opt]; exact h1
      exact ⟨st1, k₂.val - k₁.val, he0.trans he1, hx1, by omega,
        iterOpt_cancel_left st1 es hm k₁.val k₂.val (le_of_lt hlt) hx1 h1 h2⟩
    · let q := (iterOpt (fwdStep st1 es hm) k₂.val p₀).get (hall k₂.val (by omega))
      have h2 : iterOpt (fwdStep st1 es hm) k₂.val p₀ = some q := (Option.some_get _).symm
      have h1 : iterOpt (fwdStep st1 es hm) k₁.val p₀ = some q := by rw [h_eq_opt]; exact h2
      exact ⟨st1, k₁.val - k₂.val, he0.trans he1, hx1, by omega,
        iterOpt_cancel_left st1 es hm k₂.val k₁.val (le_of_lt hgt) hx1 h2 h1⟩
  · -- Forward trace hits `none`! Find the least `k_f` where `iterOpt fwdStep (k_f + 1) p₀ = none`.
    push_neg at hall
    have hex_f : ∃ k, iterOpt (fwdStep st1 es hm) k p₀ = none := by
      rcases hall with ⟨k, _, hk⟩
      exact ⟨k, Option.not_isSome_iff_eq_none.1 hk⟩
    let k_f1 := Nat.find hex_f
    have hkf1_none : iterOpt (fwdStep st1 es hm) k_f1 p₀ = none := Nat.find_spec hex_f
    have hkf1_pos : 0 < k_f1 := by
      by_contra h0
      have hk0 : k_f1 = 0 := by omega
      rw [hk0] at hkf1_none
      simp [iterOpt] at hkf1_none
    let k_f := k_f1 - 1
    have hkf_some : (iterOpt (fwdStep st1 es hm) k_f p₀).isSome := by
      have hlt : k_f < k_f1 := by omega
      have hne := Nat.find_min hex_f hlt
      exact Option.ne_none_iff_isSome.1 hne
    let ui := (iterOpt (fwdStep st1 es hm) k_f p₀).get hkf_some
    have hui_eq : iterOpt (fwdStep st1 es hm) k_f p₀ = some ui := (Option.some_get _).symm
    have hu_lt : ui.1 < st1.N := (iterFwd_extends (Extends.refl st1) es hm k_f hx1 hui_eq).1
    have hsu_none : st1.s ui.1 = none := by
      have hstep : fwdStep st1 es hm ui = none := by
        have hk1 : k_f1 = k_f + 1 := by omega
        rw [hk1, iterOpt, hui_eq] at hkf1_none
        exact hkf1_none
      simp only [fwdStep] at hstep
      cases hs : st1.s ui.1 with
      | none => rfl
      | some y => rw [hs] at hstep; cases hstep
    -- Backward trace must also hit `none` (otherwise Pigeonhole closes a cycle, contradicting `hkf1_none`)!
    have hex_b : ∃ k, iterOpt (bwdStep st1 es hm) k p₀ = none := by
      by_contra hnob
      push_neg at hnob
      have hall_b : ∀ k ≤ st1.N * es.length, (iterOpt (bwdStep st1 es hm) k p₀).isSome :=
        fun k _ => Option.ne_none_iff_isSome.1 (hnob k)
      let g : Fin (st1.N * es.length + 1) → Fin st1.N × Fin es.length := fun k =>
        let q := (iterOpt (bwdStep st1 es hm) k.val p₀).get (hall_b k.val (by omega))
        have hq_eq : iterOpt (bwdStep st1 es hm) k.val p₀ = some q := (Option.some_get _).symm
        have hq_lt : q.1 < st1.N := (iterBwd_to_iterFwd st1 es hm k.val hx1 hq_eq).1
        (⟨q.1, hq_lt⟩, q.2)
      have hcard : Fintype.card (Fin st1.N × Fin es.length) < Fintype.card (Fin (st1.N * es.length + 1)) := by
        simp
      rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨k₁, k₂, hne, hgeq⟩
      have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
      have h_eq_opt : iterOpt (bwdStep st1 es hm) k₁.val p₀ = iterOpt (bwdStep st1 es hm) k₂.val p₀ := by
        have h1 := Option.some_get (hall_b k₁.val (by omega))
        have h2 := Option.some_get (hall_b k₂.val (by omega))
        rw [← h1, ← h2]
        congr 1
        have hfst := congrArg (fun z : Fin st1.N × Fin es.length => z.1.val) hgeq
        have hsnd := congrArg (fun z : Fin st1.N × Fin es.length => z.2) hgeq
        exact Prod.ext hfst hsnd
      have hloop_b : ∃ D > 0, iterOpt (bwdStep st1 es hm) D p₀ = some p₀ := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · let q := (iterOpt (bwdStep st1 es hm) k₁.val p₀).get (hall_b k₁.val (by omega))
          have h1 : iterOpt (bwdStep st1 es hm) k₁.val p₀ = some q := (Option.some_get _).symm
          have h2 : iterOpt (bwdStep st1 es hm) k₂.val p₀ = some q := by rw [← h_eq_opt]; exact h1
          exact ⟨k₂.val - k₁.val, by omega,
            iterBwd_cancel_left st1 es hm k₁.val k₂.val (le_of_lt hlt) hx1 h1 h2⟩
        · let q := (iterOpt (bwdStep st1 es hm) k₂.val p₀).get (hall_b k₂.val (by omega))
          have h2 : iterOpt (bwdStep st1 es hm) k₂.val p₀ = some q := (Option.some_get _).symm
          have h1 : iterOpt (bwdStep st1 es hm) k₁.val p₀ = some q := by rw [h_eq_opt]; exact h2
          exact ⟨k₁.val - k₂.val, by omega,
            iterBwd_cancel_left st1 es hm k₂.val k₁.val (le_of_lt hgt) hx1 h2 h1⟩
      rcases hloop_b with ⟨D, hD, hD_bwd⟩
      have hD_fwd : iterOpt (fwdStep st1 es hm) D p₀ = some p₀ :=
        (iterBwd_to_iterFwd st1 es hm D hx1 hD_bwd).2
      -- Then `iterOpt fwdStep` is `some` for all `n` (contradicting `hkf1_none`)!
      have h_all_fwd : ∀ n : ℕ, (iterOpt (fwdStep st1 es hm) n p₀).isSome := by
        intro n
        have hmul : ∀ m : ℕ, iterOpt (fwdStep st1 es hm) (m * D) p₀ = some p₀ := by
          intro m
          induction m with
          | zero => simp [iterOpt]
          | succ m ihm =>
            have hstep := iterOpt_add (fwdStep st1 es hm) p₀ p₀ p₀ (m * D) D ihm hD_fwd
            simpa [Nat.succ_mul] using hstep
        have hge : iterOpt (fwdStep st1 es hm) ((n + 1) * D) p₀ = some p₀ := hmul (n + 1)
        have hle : n ≤ (n + 1) * D := by nlinarith
        have hmono : ∀ a b : ℕ, a ≤ b → (iterOpt (fwdStep st1 es hm) b p₀).isSome →
            (iterOpt (fwdStep st1 es hm) a p₀).isSome := by
          intro a b hab
          induction b with
          | zero =>
            intro h0
            have ha0 : a = 0 := by omega
            rwa [ha0]
          | succ m ihm =>
            by_cases ham : a = m + 1
            · subst ham; exact id
            · intro hsm
              apply ihm (by omega)
              simp only [iterOpt] at hsm
              cases hm_opt : iterOpt (fwdStep st1 es hm) m p₀ with
              | none => rw [hm_opt] at hsm; simp at hsm
              | some _ => simp
        exact hmono n ((n + 1) * D) hle (by rw [hge]; simp)
      have hsome_kf1 := h_all_fwd k_f1
      rw [hkf1_none] at hsome_kf1
      simp at hsome_kf1
    let k_b1 := Nat.find hex_b
    have hkb1_none : iterOpt (bwdStep st1 es hm) k_b1 p₀ = none := Nat.find_spec hex_b
    have hkb1_pos : 0 < k_b1 := by
      by_contra h0
      have hk0 : k_b1 = 0 := by omega
      rw [hk0] at hkb1_none
      simp [iterOpt] at hkb1_none
    let k_b := k_b1 - 1
    have hkb_some : (iterOpt (bwdStep st1 es hm) k_b p₀).isSome := by
      exact Option.ne_none_iff_isSome.1 (Nat.find_min hex_b (by omega))
    let yjn := (iterOpt (bwdStep st1 es hm) k_b p₀).get hkb_some
    have hyjn_bwd : iterOpt (bwdStep st1 es hm) k_b p₀ = some yjn := (Option.some_get _).symm
    have hyjn_fwd_pair := iterBwd_to_iterFwd st1 es hm k_b hx1 hyjn_bwd
    have hy_lt : yjn.1 < st1.N := hyjn_fwd_pair.1
    have hyjn_fwd : iterOpt (fwdStep st1 es hm) k_b yjn = some p₀ := hyjn_fwd_pair.2
    let j := prevIdx hm yjn.2
    let v := tPow st1.t (!(es.get j)) yjn.1
    have hv_lt : v < st1.N := tPow_lt st1 (!(es.get j)) hy_lt
    have hsv_none : st1.s v = none := by
      have hstep : bwdStep st1 es hm yjn = none := by
        have hk1 : k_b1 = k_b + 1 := by omega
        rw [hk1, iterOpt, hyjn_bwd] at hkb1_none
        exact hkb1_none
      simp only [bwdStep] at hstep
      cases hs : st1.s v with
      | none => rfl
      | some z => rw [hs] at hstep; cases hstep
    -- Pick a spare free stub `f ∈ {f₁, f₂, f₃}` distinct from `ui.1` and `v`!
    have hex_f_spare : ∃ f < st1.N, st1.s f = none ∧ f ≠ ui.1 ∧ f ≠ v := by
      by_cases c1 : f₁ ≠ ui.1 ∧ f₁ ≠ v
      · exact ⟨f₁, hf1, hs1, c1.1, c1.2⟩
      · by_cases c2 : f₂ ≠ ui.1 ∧ f₂ ≠ v
        · exact ⟨f₂, hf2, hs2, c2.1, c2.2⟩
        · refine ⟨f₃, hf3, hs3, ?_, ?_⟩
          · intro h3u; omega
          · intro h3v; omega
    rcases hex_f_spare with ⟨f, hf_lt, hsf, hfu, hfv⟩
    let d := idxDist ui.2 j
    rcases exists_connect es hm d st1 ui.1 v f ui.2 j rfl hu_lt hv_lt hf_lt hsu_none hsv_none hsf hfu hfv with
      ⟨st2, he2, hconn2⟩
    have htarget : (tPow st2.t (es.get j) v, nextIdx hm j) = yjn := by
      ext
      · rw [tPow_extends he2 (es.get j) hv_lt]
        exact tPow_inv' st1 (es.get j) hy_lt
      · exact congrArg Fin.val (nextIdx_prevIdx hm yjn.2)
    rw [htarget] at hconn2
    have hpart1 : iterOpt (fwdStep st2 es hm) k_f p₀ = some ui :=
      (iterFwd_extends he2 es hm k_f hx1 hui_eq).2
    have hpart3 : iterOpt (fwdStep st2 es hm) k_b yjn = some p₀ :=
      (iterFwd_extends he2 es hm k_b hy_lt hyjn_fwd).2
    have h12 := iterOpt_add (fwdStep st2 es hm) p₀ ui yjn k_f (d + 1) hpart1 hconn2
    have h123 := iterOpt_add (fwdStep st2 es hm) p₀ yjn p₀ (k_f + (d + 1)) k_b h12 hpart3
    exact ⟨st2, k_f + (d + 1) + k_b, (he0.trans he1).trans he2,
      lt_of_lt_of_le hx1 he2.le_N, by omega, h123⟩

/-! ### Stage-by-stage construction and limit permutations on `ℕ` -/

inductive Task : Type
  | defineS (x : ℕ) : Task
  | witness (w : List Letter) : Task
  | orbit (es : List Bool) (x : ℕ) : Task

instance : Countable Letter := by
  refine Function.Injective.countable (f := fun l : Letter =>
    match l with | .s => (0 : ℕ) | .t1 => 1 | .t2 => 2) ?_
  intro a b h; cases a <;> cases b <;> simp at h ⊢

instance : Nonempty Task := ⟨.defineS 0⟩

instance : Countable Task := by
  let enc : Task → ℕ ⊕ List Letter ⊕ (List Bool × ℕ)
    | .defineS x => Sum.inl x
    | .witness w => Sum.inr (Sum.inl w)
    | .orbit es x => Sum.inr (Sum.inr (es, x))
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a <;> cases b <;> simp [enc] at h ⊢ <;> exact h

noncomputable def sched : ℕ → Task :=
  Classical.choose (exists_surjective_nat Task)

lemma sched_surjective : Function.Surjective sched :=
  Classical.choose_spec (exists_surjective_nat Task)

noncomputable def runTask (st : State) : Task → State
  | .defineS x => Classical.choose (exists_defineS st x)
  | .witness w =>
    if h : w ≠ [] ∧ isReduced w = true then
      Classical.choose (exists_witness st w h.1 h.2)
    else st
  | .orbit es x =>
    if h : 0 < es.length then
      Classical.choose (exists_closeOrbit st es h x)
    else st

lemma extends_runTask (st : State) (task : Task) : Extends st (runTask st task) := by
  cases task with
  | defineS x => exact (Classical.choose_spec (exists_defineS st x)).1
  | witness w =>
    simp only [runTask]
    split_ifs with h
    · exact (Classical.choose_spec (exists_witness st w h.1 h.2)).choose_spec.choose_spec.1
    · exact Extends.refl st
  | orbit es x =>
    simp only [runTask]
    split_ifs with h
    · exact (Classical.choose_spec (exists_closeOrbit st es h x)).choose_spec.1
    · exact Extends.refl st

noncomputable def stage : ℕ → State
  | 0 => initState
  | n + 1 => runTask (stage n) (sched n)

lemma stage_extends {m n : ℕ} (h : m ≤ n) : Extends (stage m) (stage n) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Extends.refl _
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact Extends.refl _
    · exact (ih (by omega)).trans (extends_runTask (stage k) (sched k))

lemma exists_stage_defined (x : ℕ) :
    ∃ n : ℕ, x < (stage n).N ∧ ∃ y : ℕ, (stage n).s x = some y := by
  rcases sched_surjective (.defineS x) with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  have hspec := Classical.choose_spec (exists_defineS (stage n) x)
  have hst : stage (n + 1) = Classical.choose (exists_defineS (stage n) x) := by
    simp [stage, hn, runTask]
  rw [hst]
  exact hspec.2

noncomputable def stageOf (x : ℕ) : ℕ :=
  Classical.choose (exists_stage_defined x)

lemma stageOf_lt (x : ℕ) : x < (stage (stageOf x)).N :=
  (Classical.choose_spec (exists_stage_defined x)).1

lemma stageOf_s (x : ℕ) : ∃ y : ℕ, (stage (stageOf x)).s x = some y :=
  (Classical.choose_spec (exists_stage_defined x)).2

noncomputable def tLim (x : ℕ) : ℕ := (stage (stageOf x)).t x
noncomputable def sLim (x : ℕ) : ℕ := Classical.choose (stageOf_s x)

lemma tLim_eq_of_lt {n x : ℕ} (hx : x < (stage n).N) : tLim x = (stage n).t x := by
  dsimp [tLim]
  rcases le_total (stageOf x) n with hle | hle
  · exact ((stage_extends hle).t_eq x (stageOf_lt x)).symm
  · exact (stage_extends hle).t_eq x hx

lemma sLim_eq_of_some {n x y : ℕ} (hs : (stage n).s x = some y) : sLim x = y := by
  have h0 : (stage (stageOf x)).s x = some (sLim x) := Classical.choose_spec (stageOf_s x)
  rcases le_total (stageOf x) n with hle | hle
  · have h1 := (stage_extends hle).s_eq x (sLim x) h0
    rw [hs] at h1; exact (Option.some.inj h1).symm
  · have h1 := (stage_extends hle).s_eq x y hs
    rw [h0] at h1; exact Option.some.inj h1

lemma tLim_cube (x : ℕ) : tLim (tLim (tLim x)) = x := by
  let n := stageOf x
  have hx : x < (stage n).N := stageOf_lt x
  have h1 : (stage n).t x < (stage n).N := (stage n).ht_lt x hx
  have h2 : (stage n).t ((stage n).t x) < (stage n).N := (stage n).ht_lt _ h1
  rw [tLim_eq_of_lt hx, tLim_eq_of_lt h1, tLim_eq_of_lt h2, (stage n).ht_cube x hx]

lemma sLim_sq (x : ℕ) : sLim (sLim x) = x := by
  let n := stageOf x
  have hs : (stage n).s x = some (sLim x) := Classical.choose_spec (stageOf_s x)
  have hsymm : (stage n).s (sLim x) = some x := (stage n).hs_symm x (sLim x) hs
  exact sLim_eq_of_some hsymm

noncomputable def sPerm : Equiv.Perm ℕ where
  toFun := sLim
  invFun := sLim
  left_inv := sLim_sq
  right_inv := sLim_sq

noncomputable def tPerm : Equiv.Perm ℕ where
  toFun := tLim
  invFun x := tLim (tLim x)
  left_inv x := tLim_cube x
  right_inv x := tLim_cube x

lemma sPerm_sq : sPerm * sPerm = 1 := by
  ext x; exact sLim_sq x

lemma tPerm_cube : tPerm * tPerm * tPerm = 1 := by
  ext x; exact tLim_cube x

noncomputable def rho2 : Multiplicative (ZMod 2) →* Equiv.Perm ℕ := homZMod2 sPerm sPerm_sq

noncomputable def rho3 : Multiplicative (ZMod 3) →* Equiv.Perm ℕ := homZMod3 tPerm tPerm_cube

noncomputable def rhoM : M23 →* Equiv.Perm ℕ := Monoid.Coprod.lift rho2 rho3

lemma rhoM_sM : rhoM sM = sPerm := by
  change sPerm ^ (1 : ZMod 2).val = sPerm
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rw [hv1, pow_one]

lemma rhoM_tM : rhoM tM = tPerm := by
  change tPerm ^ (1 : ZMod 3).val = tPerm
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  rw [hv1, pow_one]

lemma evalPartial_eq_rhoM (n : ℕ) (w : List Letter) {x y : ℕ}
    (h : evalPartial (stage n) w x = some y) :
    rhoM (evalM w) x = y := by
  induction w generalizing y with
  | nil =>
    simp only [evalPartial] at h
    split_ifs at h with hx
    · cases h; simp [evalM]
  | cons a rest ih =>
    simp only [evalPartial] at h
    cases hr : evalPartial (stage n) rest x with
    | none => rw [hr] at h; cases h
    | some z =>
      rw [hr] at h
      have hz := ih hr
      simp only [evalM, map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hz]
      cases a with
      | s =>
        rw [evalLetterM, rhoM_sM]
        exact sLim_eq_of_some h
      | t1 =>
        rw [evalLetterM, rhoM_tM]
        simp only [applyLetterPartial] at h
        split_ifs at h with hzlt
        · cases h; exact tLim_eq_of_lt hzlt
      | t2 =>
        rw [evalLetterM, map_mul, rhoM_tM]
        simp only [applyLetterPartial] at h
        split_ifs at h with hzlt
        · cases h
          change tLim (tLim z) = (stage n).t ((stage n).t z)
          rw [tLim_eq_of_lt hzlt, tLim_eq_of_lt ((stage n).ht_lt z hzlt)]

lemma rhoM_injective : Function.Injective rhoM := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases exists_reduced g with ⟨w, hred, rfl⟩
  cases w with
  | nil => rfl
  | cons a rest =>
    exfalso
    have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
    rcases sched_surjective (.witness (a :: rest)) with ⟨n, hn⟩
    have hspec := Classical.choose_spec (exists_witness (stage n) (a :: rest) hne hred)
    rcases hspec with ⟨start, endV, _, heval, hne_end⟩
    have hst : stage (n + 1) = Classical.choose (exists_witness (stage n) (a :: rest) hne hred) := by
      simp [stage, hn, runTask, hne, hred]
    rw [← hst] at heval
    have hact := evalPartial_eq_rhoM (n + 1) (a :: rest) heval
    rw [hg] at hact
    exact hne_end hact.symm

lemma rhoM_transitive : ∀ x y : ℕ, ∃ g : M23, rhoM g x = y := by
  have hreach0 : ∀ z : ℕ, ∃ g : M23, rhoM g 0 = z := by
    intro z
    let n := stageOf z
    have hz : z < (stage n).N := stageOf_lt z
    have hr := (stage n).hconn z hz
    have hlift : ∀ {a b : ℕ}, a < (stage n).N → Reachable (stage n).t (stage n).s a b →
        b < (stage n).N ∧ ∃ g : M23, rhoM g a = b := by
      intro a b ha h
      induction h with
      | refl => exact ⟨ha, 1, rfl⟩
      | stepT _ ih =>
        rcases ih with ⟨hy, g, hg⟩
        refine ⟨(stage n).ht_lt _ hy, tM * g, ?_⟩
        simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hg, rhoM_tM]
        exact tLim_eq_of_lt hy
      | stepS _ hsy ih =>
        rcases ih with ⟨_, g, hg⟩
        refine ⟨((stage n).hs_lt _ _ hsy).2, sM * g, ?_⟩
        simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hg, rhoM_sM]
        exact sLim_eq_of_some hsy
    exact (hlift (stage n).hN hr).2
  intro x y
  rcases hreach0 x with ⟨gx, hgx⟩
  rcases hreach0 y with ⟨gy, hgy⟩
  refine ⟨gy * gx⁻¹, ?_⟩
  simp only [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply]
  have hinv : (rhoM gx)⁻¹ x = 0 := by rw [← hgx]; simp
  rw [hinv, hgy]

lemma fwdStep_eq_rhoM (n : ℕ) (es : List Bool) (hm : 0 < es.length)
    {p q : ℕ × Fin es.length} (h : fwdStep (stage n) es hm p = some q) :
    rhoM (evalBoolT (es.get p.2) * sM) p.1 = q.1 := by
  simp only [fwdStep] at h
  cases hs : (stage n).s p.1 with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h; cases h
    have hy : y < (stage n).N := ((stage n).hs_lt _ _ hs).2
    have hsy : sPerm p.1 = y := sLim_eq_of_some hs
    simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, rhoM_sM, hsy]
    cases hb : es.get p.2 with
    | false =>
      simp only [evalBoolT, Bool.false_eq_true, ↓reduceIte, rhoM_tM, tPow]
      exact tLim_eq_of_lt hy
    | true =>
      simp only [evalBoolT, ↓reduceIte, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        rhoM_tM, tPow]
      change tLim (tLim y) = (stage n).t ((stage n).t y)
      rw [tLim_eq_of_lt hy, tLim_eq_of_lt ((stage n).ht_lt y hy)]

lemma iterFwd_take_eq_rhoM (n : ℕ) (es : List Bool) (hm : 0 < es.length) :
    ∀ (k : ℕ) (hk : k ≤ es.length) {x y : ℕ} {r : Fin es.length},
      iterOpt (fwdStep (stage n) es hm) k (x, ⟨0, hm⟩) = some (y, r) →
      rhoM (evalEs (es.take k)) x = y := by
  intro k
  induction k with
  | zero =>
    intro _ x y r h
    simp only [iterOpt] at h; cases h
    simp [evalEs]
  | succ j ih =>
    intro hj x y r h
    simp only [iterOpt] at h
    cases h1 : iterOpt (fwdStep (stage n) es hm) j (x, ⟨0, hm⟩) with
    | none => rw [h1] at h; cases h
    | some z =>
      rw [h1] at h
      have htake : es.take (j + 1) = es.take j ++ [es.get ⟨j, by omega⟩] := by
        simpa using List.take_succ_eq_append_getElem (by omega : j < es.length)
      have hz_snd : z.2 = ⟨j, by omega⟩ := by
        ext
        have := iterFwd_snd (stage n) es hm j h1
        simpa [Nat.mod_eq_of_lt (by omega : j < es.length)] using this
      have hstep := fwdStep_eq_rhoM n es hm h
      rw [hz_snd] at hstep
      have hprev := ih (by omega) h1
      rw [htake, evalEs_append_singleton, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        hprev, hstep]

lemma iterFwd_mul_eq_rhoM (n : ℕ) (es : List Bool) (hm : 0 < es.length) :
    ∀ (q : ℕ) {x y : ℕ} {r : Fin es.length},
      iterOpt (fwdStep (stage n) es hm) (q * es.length) (x, ⟨0, hm⟩) = some (y, r) →
      (rhoM (evalEs es) ^ q) x = y := by
  intro q
  induction q with
  | zero =>
    intro x y r h
    simp only [zero_mul, iterOpt] at h; cases h; simp
  | succ k ih =>
    intro x y r h
    -- Split `(k + 1) * m = k * m + m`
    have hsplit : ∀ a b : ℕ, ∀ p w, iterOpt (fwdStep (stage n) es hm) (a + b) p = some w →
        ∃ z, iterOpt (fwdStep (stage n) es hm) a p = some z ∧
          iterOpt (fwdStep (stage n) es hm) b z = some w := by
      intro a b
      induction b with
      | zero => intro p w hw; exact ⟨w, by simpa using hw, rfl⟩
      | succ b' ihb =>
        intro p w hw
        have hadd : a + (b' + 1) = (a + b') + 1 := by omega
        rw [hadd, iterOpt] at hw
        cases hmid : iterOpt (fwdStep (stage n) es hm) (a + b') p with
        | none => rw [hmid] at hw; cases hw
        | some u =>
          rw [hmid] at hw
          rcases ihb p u hmid with ⟨z, hz1, hz2⟩
          exact ⟨z, hz1, by simp [iterOpt, hz2, hw]⟩
    have hmul : (k + 1) * es.length = k * es.length + es.length := by ring
    rw [hmul] at h
    rcases hsplit (k * es.length) es.length (x, ⟨0, hm⟩) (y, r) h with ⟨z, hz1, hz2⟩
    have hz_snd : z.2 = ⟨0, hm⟩ := by
      ext
      have := iterFwd_snd (stage n) es hm (k * es.length) hz1
      simpa [Nat.mul_mod_left] using this
    have hz_eq : z = (z.1, ⟨0, hm⟩) := Prod.ext rfl hz_snd
    rw [hz_eq] at hz2
    have h1 := ih hz1
    have h2 : rhoM (evalEs es) z.1 = y := by
      have := iterFwd_take_eq_rhoM n es hm es.length (le_refl _) hz2
      simpa [List.take_length] using this
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]

lemma finite_orbit_of_pow_fix {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (x : α)
    {q : ℕ} (hq : 0 < q) (hfix : (π ^ q) x = x) :
    (Set.range fun n : ℤ => (π ^ n) x).Finite := by
  have hsub : (Set.range fun n : ℤ => (π ^ n) x) ⊆
      ((Finset.range q).image fun r : ℕ => (π ^ r) x : Set α) := by
    rintro _ ⟨n, rfl⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hrem_nn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (ne_of_gt hqZ)
    have hrem_lt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hqZ
    let r : ℕ := (n % (q : ℤ)).toNat
    have hr_lt : r < q := by omega
    have hr_eq : (r : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
    have hdiv : n = (q : ℤ) * (n / (q : ℤ)) + (r : ℤ) := by
      rw [hr_eq, add_comm]
      exact (Int.emod_add_mul_ediv n (q : ℤ)).symm
    have hfix_zpow : ∀ d : ℤ, (π ^ ((q : ℤ) * d)) x = x := by
      intro d
      rw [_root_.zpow_mul, zpow_natCast]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix d
    have hval : (π ^ n) x = (π ^ r) x := by
      rw [hdiv, add_comm, _root_.zpow_add, Equiv.Perm.coe_mul, Function.comp_apply, hfix_zpow, zpow_natCast]
    dsimp only
    rw [hval]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr_lt, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

lemma rhoM_finite_orbits (g : M23) (x : ℕ) :
    (Set.range fun n : ℤ => (rhoM g ^ n) x).Finite := by
  rcases exists_conj_normal g with h6 | ⟨c, es, hes, hconj⟩
  · refine finite_orbit_of_pow_fix (rhoM g) x (by omega : 0 < 6) ?_
    rw [← map_pow, h6, map_one]; rfl
  · have hm : 0 < es.length := List.length_pos_of_ne_nil hes
    let y := rhoM c x
    rcases sched_surjective (.orbit es y) with ⟨n, hn⟩
    have hspec := Classical.choose_spec (exists_closeOrbit (stage n) es hm y)
    rcases hspec with ⟨L, _, _, hLpos, hLloop⟩
    have hst : stage (n + 1) = Classical.choose (exists_closeOrbit (stage n) es hm y) := by
      simp [stage, hn, runTask, hm]
    rw [← hst] at hLloop
    have hdvd : es.length ∣ L := by
      have hsnd := iterFwd_snd (stage (n + 1)) es hm L hLloop
      simp only [zero_add] at hsnd
      exact Nat.dvd_of_mod_eq_zero hsnd.symm
    rcases hdvd with ⟨q, hLq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this] at hLq; omega
    have hLq' : L = q * es.length := by linarith
    rw [hLq'] at hLloop
    have hfix_y : (rhoM (evalEs es) ^ q) y = y := iterFwd_mul_eq_rhoM (n + 1) es hm q hLloop
    have hfix_x : (rhoM g ^ q) x = x := by
      have h1 : rhoM (evalEs es) ^ q = rhoM c * rhoM g ^ q * (rhoM c)⁻¹ := by
        rw [← hconj, map_mul, map_mul, map_inv, conj_pow]
      rw [h1] at hfix_y
      have h2 : (rhoM c) ((rhoM g ^ q) x) = (rhoM c) x := by
        simpa [y, Equiv.Perm.coe_mul, Function.comp_apply] using hfix_y
      exact (rhoM c).injective h2
    exact finite_orbit_of_pow_fix (rhoM g) x hq_pos hfix_x

/-! ### Transporting from `ℕ` to `ℤ` and `M23` to `PSL(2, ℤ)` -/

noncomputable def conjInt : Equiv.Perm ℕ →* Equiv.Perm ℤ where
  toFun p := Equiv.intEquivNat.trans (p.trans Equiv.intEquivNat.symm)
  map_one' := by ext z; simp
  map_mul' p q := by ext z; simp

lemma conjInt_injective : Function.Injective conjInt := by
  intro p q h
  ext n
  have hz := congrArg (fun (e : Equiv.Perm ℤ) => Equiv.intEquivNat (e (Equiv.intEquivNat.symm n))) h
  simpa [conjInt] using hz

noncomputable def solutionHom : PSL(2, ℤ) →* Equiv.Perm ℤ :=
  conjInt.comp (rhoM.comp ePSL.toMonoidHom)

end OMA.MO194207

theorem OMA.solution : type_of% @OMA.S_mo_194207.main := by
  refine ⟨OMA.MO194207.solutionHom, ?_, ?_, ?_⟩
  · exact OMA.MO194207.conjInt_injective.comp
      (OMA.MO194207.rhoM_injective.comp OMA.MO194207.ePSL.injective)
  · intro x y
    rcases OMA.MO194207.rhoM_transitive (Equiv.intEquivNat x) (Equiv.intEquivNat y) with ⟨g, hg⟩
    refine ⟨OMA.MO194207.ePSL.symm g, ?_⟩
    simp [OMA.MO194207.solutionHom, OMA.MO194207.conjInt, hg]
  · intro g x
    have hfin := OMA.MO194207.rhoM_finite_orbits (OMA.MO194207.ePSL g) (Equiv.intEquivNat x)
    have hEq : (Set.range fun n : ℤ => (OMA.MO194207.solutionHom g ^ n) x) =
        Equiv.intEquivNat.symm '' (Set.range fun n : ℤ => (OMA.MO194207.rhoM (OMA.MO194207.ePSL g) ^ n) (Equiv.intEquivNat x)) := by
      ext z
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        have hpow : OMA.MO194207.solutionHom g ^ n =
            OMA.MO194207.conjInt (OMA.MO194207.rhoM (OMA.MO194207.ePSL g) ^ n) := by
          simp [OMA.MO194207.solutionHom, map_zpow]
        rw [hpow]
        rfl
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        have hpow : OMA.MO194207.solutionHom g ^ n =
            OMA.MO194207.conjInt (OMA.MO194207.rhoM (OMA.MO194207.ePSL g) ^ n) := by
          simp [OMA.MO194207.solutionHom, map_zpow]
        rw [hpow]
        rfl
    rw [hEq]
    exact hfin.image _

