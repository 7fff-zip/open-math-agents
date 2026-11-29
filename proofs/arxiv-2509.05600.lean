import OMAStatements.S_arxiv_2509_05600

open scoped BigOperators
open OMA.S_arxiv_2509_05600

namespace OMA.P2509_05600

universe u

section CardLemmas

variable {F : Type u} [Field F] [Fintype F]

lemma three_le_card_of_odd (hodd : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rcases hodd with ⟨k, hk⟩
  omega

lemma two_ne_zero_of_odd (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · simpa [two_nsmul] using h2
    · intro m hm hm2
      interval_cases m
      simp
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card
  rcases hodd with ⟨k, hk⟩
  omega

end CardLemmas

section Mat2Algebra

abbrev Vec2 (F : Type u) := F × F
abbrev Mat2 (F : Type u) := (F × F) × (F × F)

def transp {F : Type u} (M : Mat2 F) : Mat2 F :=
  ((M.1.1, M.2.1), (M.1.2, M.2.2))

lemma transp_transp {F : Type u} (M : Mat2 F) : transp (transp M) = M := by
  rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

variable {F : Type u} [Field F]

def outer (u v : Vec2 F) : Mat2 F :=
  ((u.1 * v.1, u.1 * v.2), (u.2 * v.1, u.2 * v.2))

def detM (M : Mat2 F) : F :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1

def det2 (u v : Vec2 F) : F :=
  u.1 * v.2 - u.2 * v.1

def scaleV (c : F) (v : Vec2 F) : Vec2 F :=
  (c * v.1, c * v.2)

def scaleM (c : F) (M : Mat2 F) : Mat2 F :=
  ((c * M.1.1, c * M.1.2), (c * M.2.1, c * M.2.2))

def mulVec2 (M : Mat2 F) (v : Vec2 F) : Vec2 F :=
  (M.1.1 * v.1 + M.1.2 * v.2, M.2.1 * v.1 + M.2.2 * v.2)

lemma detM_outer (u v : Vec2 F) : detM (outer u v) = 0 := by
  simp [detM, outer]
  ring

lemma detM_outer_add (u₁ v₁ u₂ v₂ : Vec2 F) :
    detM (outer u₁ v₁ + outer u₂ v₂) = det2 u₁ u₂ * det2 v₁ v₂ := by
  simp [detM, outer, det2]
  ring

lemma det2_self (u : Vec2 F) : det2 u u = 0 := by
  simp [det2]
  ring

lemma det2_neg_right (u v : Vec2 F) : det2 u (-v) = -det2 u v := by
  simp [det2]
  ring

lemma det2_scaleV_left (c : F) (u v : Vec2 F) : det2 (scaleV c u) v = c * det2 u v := by
  simp [det2, scaleV]
  ring

lemma det2_scaleV_right (c : F) (u v : Vec2 F) : det2 u (scaleV c v) = c * det2 u v := by
  simp [det2, scaleV]
  ring

lemma det2_sub_left (u₁ u₂ v : Vec2 F) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]
  ring

lemma det2_sub_right (u v₁ v₂ : Vec2 F) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]
  ring

lemma det2_add_right (u v₁ v₂ : Vec2 F) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]
  ring

lemma det2_zero_left (v : Vec2 F) : det2 0 v = 0 := by
  simp [det2]

lemma scaleV_eq_zero {c : F} {v : Vec2 F} (hc : c ≠ 0) : scaleV c v = 0 ↔ v = 0 := by
  rcases v with ⟨v0, v1⟩
  simp [scaleV, Prod.ext_iff, hc]

lemma scaleV_scaleV (c₁ c₂ : F) (v : Vec2 F) :
    scaleV c₁ (scaleV c₂ v) = scaleV (c₁ * c₂) v := by
  rcases v with ⟨v0, v1⟩
  simp [scaleV, mul_assoc]

lemma scaleV_one (v : Vec2 F) : scaleV (1 : F) v = v := by
  rcases v with ⟨v0, v1⟩
  simp [scaleV]

lemma outer_scaleV_left (c : F) (u v : Vec2 F) :
    outer (scaleV c u) v = scaleM c (outer u v) := by
  simp [outer, scaleV, scaleM, mul_assoc]

lemma outer_scaleV_right (c : F) (u v : Vec2 F) :
    outer u (scaleV c v) = scaleM c (outer u v) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [outer, scaleV, scaleM] <;> ring

lemma outer_add_right (u v₁ v₂ : Vec2 F) :
    outer u (v₁ + v₂) = outer u v₁ + outer u v₂ := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [outer] <;> ring

lemma outer_add_left (u₁ u₂ v : Vec2 F) :
    outer (u₁ + u₂) v = outer u₁ v + outer u₂ v := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [outer] <;> ring

lemma transp_add (M N : Mat2 F) : transp (M + N) = transp M + transp N := by
  rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases N with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  rfl

lemma transp_scaleM (c : F) (M : Mat2 F) : transp (scaleM c M) = scaleM c (transp M) := by
  rcases M with ⟨⟨a, b⟩, ⟨c', d⟩⟩
  rfl

lemma transp_outer (u v : Vec2 F) : transp (outer u v) = outer v u := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [transp, outer] <;> ring

lemma detM_transp (M : Mat2 F) : detM (transp M) = detM M := by
  simp [detM, transp]
  ring

lemma transp_eq_zero (M : Mat2 F) : transp M = 0 ↔ M = 0 := by
  rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [transp, Prod.ext_iff]
  tauto

lemma detM_zero : detM (0 : Mat2 F) = 0 := by
  simp [detM]

lemma detM_neg (M : Mat2 F) : detM (-M) = detM M := by
  simp [detM]

lemma detM_scaleM (c : F) (M : Mat2 F) : detM (scaleM c M) = c ^ 2 * detM M := by
  simp [detM, scaleM]
  ring

lemma scaleM_eq_zero {c : F} {M : Mat2 F} (hc : c ≠ 0) : scaleM c M = 0 ↔ M = 0 := by
  rcases M with ⟨⟨a, b⟩, ⟨c', d⟩⟩
  simp [scaleM, Prod.ext_iff, hc]

lemma outer_eq_zero {u v : Vec2 F} : outer u v = 0 ↔ u = 0 ∨ v = 0 := by
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  simp [outer, Prod.ext_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    by_cases hu0 : u0 = 0
    · by_cases hu1 : u1 = 0
      · exact Or.inl ⟨hu0, hu1⟩
      · exact Or.inr ⟨h3.resolve_left hu1, h4.resolve_left hu1⟩
    · exact Or.inr ⟨h1.resolve_left hu0, h2.resolve_left hu0⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

lemma scaleM_neg (c : F) (M : Mat2 F) : scaleM (-c) M = -scaleM c M := by
  rcases M with ⟨⟨a, b⟩, ⟨c', d⟩⟩
  simp [scaleM]

lemma scaleM_add (c₁ c₂ : F) (M : Mat2 F) :
    scaleM (c₁ + c₂) M = scaleM c₁ M + scaleM c₂ M := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [scaleM] <;> ring

lemma mulVec2_add (M N : Mat2 F) (v : Vec2 F) :
    mulVec2 (M + N) v = mulVec2 M v + mulVec2 N v := by
  refine Prod.ext ?_ ?_ <;> simp [mulVec2] <;> ring

lemma mulVec2_outer_perp (w r₁ r₂ : Vec2 F) :
    mulVec2 (outer w r₁) (r₂.2, -r₂.1) = scaleV (det2 r₁ r₂) w := by
  refine Prod.ext ?_ ?_ <;> simp [mulVec2, outer, scaleV, det2] <;> ring

lemma mulVec2_ne_zero_of_detM {X : Mat2 F} (hX : detM X ≠ 0) {v : Vec2 F} (hv : v ≠ 0) :
    mulVec2 X v ≠ 0 := by
  intro h0
  rcases X with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨v0, v1⟩
  simp only [mulVec2, Prod.mk_eq_zero] at h0
  have hdet : a * d - b * c ≠ 0 := hX
  have hv0 : (a * d - b * c) * v0 = 0 := by
    linear_combination d * h0.1 - b * h0.2
  have hv1 : (a * d - b * c) * v1 = 0 := by
    linear_combination -c * h0.1 + a * h0.2
  have h1 : v0 = 0 := (mul_eq_zero.mp hv0).resolve_left hdet
  have h2 : v1 = 0 := (mul_eq_zero.mp hv1).resolve_left hdet
  exact hv (Prod.ext h1 h2)

lemma gl2_decomp_add (X : Mat2 F) (r₁ r₂ : Vec2 F) (hδ : det2 r₁ r₂ ≠ 0) :
    outer (scaleV (det2 r₁ r₂)⁻¹ (mulVec2 X (r₂.2, -r₂.1))) r₁ +
    outer (scaleV (det2 r₂ r₁)⁻¹ (mulVec2 X (r₁.2, -r₁.1))) r₂ = X := by
  have hneg : det2 r₂ r₁ = -det2 r₁ r₂ := by
    simp [det2]
    ring
  rw [hneg]
  rcases X with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases r₁ with ⟨p1, q1⟩
  rcases r₂ with ⟨p2, q2⟩
  have hδ1 : p1 * q2 - q1 * p2 ≠ 0 := hδ
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [outer, scaleV, mulVec2, det2, Prod.fst_add, Prod.snd_add, inv_neg] <;>
    field_simp [hδ1] <;>
    ring

abbrev MCone (F : Type u) [Field F] :=
  {M : Mat2 F // M ≠ 0 ∧ detM M = 0}

abbrev GL2 (F : Type u) [Field F] :=
  {M : Mat2 F // detM M ≠ 0}

def negMCone (A : MCone F) : MCone F :=
  ⟨-A.1, neg_ne_zero.mpr A.2.1, by rw [detM_neg, A.2.2]⟩

@[simp]
lemma negMCone_val (A : MCone F) : (negMCone A).1 = -A.1 := rfl

@[simp]
lemma negMCone_invol (A : MCone F) : negMCone (negMCone A) = A := by
  ext1
  simp

def transpMCone (A : MCone F) : MCone F :=
  ⟨transp A.1, mt (transp_eq_zero A.1).mp A.2.1, by rw [detM_transp, A.2.2]⟩

@[simp]
lemma transpMCone_val (A : MCone F) : (transpMCone A).1 = transp A.1 := rfl

@[simp]
lemma transpMCone_invol (A : MCone F) : transpMCone (transpMCone A) = A := by
  ext1
  exact transp_transp A.1

def phiFun (x : Fin 4 → F) : Mat2 F :=
  ((x 0 - x 2, x 3 - x 1), (x 3 + x 1, x 0 + x 2))

def phiInvFun (M : Mat2 F) : Fin 4 → F :=
  ![(M.1.1 + M.2.2) / 2, (M.2.1 - M.1.2) / 2, (M.2.2 - M.1.1) / 2, (M.1.2 + M.2.1) / 2]

def phiEquiv (h2 : (2 : F) ≠ 0) : (Fin 4 → F) ≃+ Mat2 F where
  toFun := phiFun
  invFun := phiInvFun
  left_inv x := by
    funext i
    fin_cases i <;> simp [phiFun, phiInvFun] <;> field_simp [h2] <;> ring
  right_inv M := by
    rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [phiFun, phiInvFun] <;> field_simp [h2] <;> ring
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [phiFun] <;> ring

lemma detM_phiFun (x : Fin 4 → F) :
    detM (phiFun x) = (x 0 ^ 2 + x 1 ^ 2) - (x 2 ^ 2 + x 3 ^ 2) := by
  simp [detM, phiFun]
  ring

def coneEquivMCone (h2 : (2 : F) ≠ 0) : Cone F ≃ MCone F where
  toFun x :=
    ⟨phiEquiv h2 x.1,
      by
        intro h
        exact x.2.1 ((phiEquiv h2).map_eq_zero_iff.mp h),
      by
        change detM (phiFun x.1) = 0
        rw [detM_phiFun, x.2.2, sub_self]⟩
  invFun M :=
    ⟨(phiEquiv h2).symm M.1,
      by
        intro h
        exact M.2.1 ((phiEquiv h2).symm.map_eq_zero_iff.mp h),
      by
        have hdet : detM (phiFun ((phiEquiv h2).symm M.1)) = 0 := by
          change detM (phiEquiv h2 ((phiEquiv h2).symm M.1)) = 0
          rw [(phiEquiv h2).apply_symm_apply]
          exact M.2.2
        rw [detM_phiFun, sub_eq_zero] at hdet
        exact hdet⟩
  left_inv x := by
    ext1
    exact (phiEquiv h2).symm_apply_apply x.1
  right_inv M := by
    ext1
    exact (phiEquiv h2).apply_symm_apply M.1

end Mat2Algebra

section Parameterization

abbrev P (F : Type u) := Option F

variable {F : Type u} [Field F]

def rep : P F → Vec2 F
  | none => (0, 1)
  | some t => (1, t)

lemma rep_ne_zero (p : P F) : rep p ≠ 0 := by
  cases p <;> simp [rep, Prod.ext_iff]

lemma perp_rep_ne_zero (p : P F) : ((rep p).2, -(rep p).1) ≠ 0 := by
  cases p <;> simp [rep, Prod.ext_iff]

lemma det2_rep_eq_zero {p₁ p₂ : P F} : det2 (rep p₁) (rep p₂) = 0 ↔ p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [rep, det2, sub_eq_zero, eq_comm]

lemma det2_rep_ne_zero {p₁ p₂ : P F} : det2 (rep p₁) (rep p₂) ≠ 0 ↔ p₁ ≠ p₂ :=
  det2_rep_eq_zero.not

noncomputable def vecEquiv : P F × Fˣ ≃ {w : Vec2 F // w ≠ 0} := by
  classical
  refine
    { toFun := fun pl => ⟨scaleV pl.2.1 (rep pl.1),
        by
          intro h
          exact rep_ne_zero pl.1 ((scaleV_eq_zero pl.2.ne_zero).mp h)⟩
      invFun := fun w =>
        if h0 : w.1.1 = 0 then
          (none, Units.mk0 w.1.2 (fun h1 => w.2 (Prod.ext h0 h1)))
        else
          (some (w.1.2 / w.1.1), Units.mk0 w.1.1 h0)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨p, l⟩
    cases p with
    | none =>
      simp [rep, scaleV]
    | some t =>
      have hl : l.1 ≠ 0 := l.ne_zero
      simp [rep, scaleV, hl, mul_div_cancel_left₀]
  · rintro ⟨⟨a, b⟩, hw⟩
    by_cases ha : a = 0
    · subst ha
      ext1
      simp [rep, scaleV]
    · ext1
      simp [rep, scaleV, ha, mul_div_cancel₀]

def paramFun (x : P F × P F × Fˣ) : MCone F :=
  ⟨scaleM x.2.2.1 (outer (rep x.1) (rep x.2.1)),
    by
      intro h
      have h0 := (scaleM_eq_zero x.2.2.ne_zero).mp h
      rcases outer_eq_zero.mp h0 with hu | hv
      · exact rep_ne_zero x.1 hu
      · exact rep_ne_zero x.2.1 hv,
    by
      rw [detM_scaleM, detM_outer, mul_zero]⟩

lemma paramFun_val (u v : P F) (l : Fˣ) :
    (paramFun (u, v, l)).1 = scaleM l.1 (outer (rep u) (rep v)) := rfl

lemma paramFun_val_outer_right (u v : P F) (l : Fˣ) :
    (paramFun (u, v, l)).1 = outer (rep u) (scaleV l.1 (rep v)) := by
  rw [paramFun_val, outer_scaleV_right]

lemma paramFun_val_outer_left (u v : P F) (l : Fˣ) :
    (paramFun (u, v, l)).1 = outer (scaleV l.1 (rep u)) (rep v) := by
  rw [paramFun_val, outer_scaleV_left]

lemma negMCone_paramFun (u v : P F) (l : Fˣ) :
    negMCone (paramFun (u, v, l)) = paramFun (u, v, -l) := by
  ext1
  simp [negMCone_val, paramFun_val, scaleM_neg]

lemma transpMCone_paramFun (u v : P F) (l : Fˣ) :
    transpMCone (paramFun (u, v, l)) = paramFun (v, u, l) := by
  ext1
  simp [transpMCone_val, paramFun_val, transp_scaleM, transp_outer]

noncomputable def mConeToParam (M : MCone F) : P F × P F × Fˣ := by
  classical
  exact
    if hrow0 : M.1.1 = 0 then
      let vl := vecEquiv.symm ⟨M.1.2, fun hrow1 => M.2.1 (Prod.ext hrow0 hrow1)⟩
      (none, vl.1, vl.2)
    else
      let vl := vecEquiv.symm ⟨M.1.1, hrow0⟩
      let s : F :=
        if ha : M.1.1.1 = 0 then M.1.2.2 / M.1.1.2 else M.1.2.1 / M.1.1.1
      (some s, vl.1, vl.2)

noncomputable def paramEquiv : P F × P F × Fˣ ≃ MCone F where
  toFun := paramFun
  invFun := mConeToParam
  left_inv := by
    classical
    rintro ⟨u, v, l⟩
    have hl : l.1 ≠ 0 := l.ne_zero
    have hvl_ne : scaleV l.1 (rep v) ≠ 0 := fun h => rep_ne_zero v ((scaleV_eq_zero hl).mp h)
    have hvl : vecEquiv.symm ⟨scaleV l.1 (rep v), hvl_ne⟩ = (v, l) := by
      simpa [vecEquiv] using vecEquiv.symm_apply_apply (v, l)
    cases u with
    | none =>
      have hr0 : (paramFun (none, v, l)).1.1 = 0 := by
        simp [paramFun, outer, rep, scaleM]
      have hr1 : (paramFun (none, v, l)).1.2 = scaleV l.1 (rep v) := by
        simp [paramFun, outer, rep, scaleM, scaleV]
      have hr1_ne : (paramFun (none, v, l)).1.2 ≠ 0 := by
        rw [hr1]
        exact hvl_ne
      unfold mConeToParam
      rw [dif_pos hr0]
      have hsub : (⟨(paramFun (none, v, l)).1.2, hr1_ne⟩ : {w : Vec2 F // w ≠ 0}) =
          ⟨scaleV l.1 (rep v), hvl_ne⟩ := Subtype.ext hr1
      simp only [hsub, hvl]
    | some s =>
      have hr0 : (paramFun (some s, v, l)).1.1 = scaleV l.1 (rep v) := by
        simp [paramFun, outer, rep, scaleM, scaleV]
      have hr0_ne : (paramFun (some s, v, l)).1.1 ≠ 0 := by
        rw [hr0]
        exact hvl_ne
      unfold mConeToParam
      rw [dif_neg hr0_ne]
      have hsub : (⟨(paramFun (some s, v, l)).1.1, hr0_ne⟩ : {w : Vec2 F // w ≠ 0}) =
          ⟨scaleV l.1 (rep v), hvl_ne⟩ := Subtype.ext hr0
      have hs :
          (if ha : (paramFun (some s, v, l)).1.1.1 = 0 then
            (paramFun (some s, v, l)).1.2.2 / (paramFun (some s, v, l)).1.1.2
          else
            (paramFun (some s, v, l)).1.2.1 / (paramFun (some s, v, l)).1.1.1) = s := by
        cases v with
        | none =>
          simp [paramFun, outer, rep, scaleM, hl]
        | some t =>
          simp [paramFun, outer, rep, scaleM, hl]
      simp only [hsub, hvl, hs]
  right_inv := by
    classical
    rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hne, hdet⟩
    ext1
    change (paramFun (mConeToParam ⟨((a, b), (c, d)), hne, hdet⟩)).1 = ((a, b), (c, d))
    unfold mConeToParam
    by_cases hrow0 : (a, b) = (0, 0)
    · have hrow0' : (⟨((a, b), (c, d)), hne, hdet⟩ : MCone F).1.1 = 0 := hrow0
      rw [dif_pos hrow0']
      have ha : a = 0 := congrArg Prod.fst hrow0
      have hb : b = 0 := congrArg Prod.snd hrow0
      set w : {w : Vec2 F // w ≠ 0} := ⟨(c, d), fun hrow1 => hne (Prod.ext hrow0 hrow1)⟩
      have hveq : scaleV (vecEquiv.symm w).2.1 (rep (vecEquiv.symm w).1) = (c, d) :=
        congrArg Subtype.val (vecEquiv.apply_symm_apply w)
      rw [paramFun_val_outer_right, hveq]
      simp [outer, rep, ha, hb]
    · have hrow0' : (⟨((a, b), (c, d)), hne, hdet⟩ : MCone F).1.1 ≠ 0 := hrow0
      rw [dif_neg hrow0']
      set w : {w : Vec2 F // w ≠ 0} := ⟨(a, b), hrow0⟩
      have hveq : scaleV (vecEquiv.symm w).2.1 (rep (vecEquiv.symm w).1) = (a, b) :=
        congrArg Subtype.val (vecEquiv.apply_symm_apply w)
      rw [paramFun_val_outer_right, hveq]
      have hdet' : a * d = b * c := sub_eq_zero.mp hdet
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hrow0 (Prod.ext ha hb)
        have hc : c = 0 := by
          have : b * c = 0 := by rw [← hdet', ha, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hb
        simp only [ha, dite_true]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [outer, rep, hc]
        exact div_mul_cancel₀ d hb
      · simp only [ha, dite_false]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [outer, rep]
        · exact div_mul_cancel₀ c ha
        · field_simp [ha]
          linear_combination -hdet'

lemma paramEquiv_apply (x : P F × P F × Fˣ) : paramEquiv x = paramFun x := rfl

noncomputable def uCoord (A : MCone F) : P F := (paramEquiv.symm A).1
noncomputable def vCoord (A : MCone F) : P F := (paramEquiv.symm A).2.1
noncomputable def lCoord (A : MCone F) : Fˣ := (paramEquiv.symm A).2.2

lemma paramEquiv_coords (A : MCone F) :
    paramEquiv (uCoord A, vCoord A, lCoord A) = A := by
  simp [uCoord, vCoord, lCoord]

lemma mCone_val_eq_scaleM (A : MCone F) :
    A.1 = scaleM (lCoord A).1 (outer (rep (uCoord A)) (rep (vCoord A))) := by
  conv_lhs => rw [← paramEquiv_coords A]
  rfl

lemma mCone_val_eq_outer_right (A : MCone F) :
    A.1 = outer (rep (uCoord A)) (scaleV (lCoord A).1 (rep (vCoord A))) := by
  rw [mCone_val_eq_scaleM, outer_scaleV_right]

lemma mCone_val_eq_outer_left (A : MCone F) :
    A.1 = outer (scaleV (lCoord A).1 (rep (uCoord A))) (rep (vCoord A)) := by
  rw [mCone_val_eq_scaleM, outer_scaleV_left]

@[simp]
lemma uCoord_param (u v : P F) (l : Fˣ) : uCoord (paramEquiv (u, v, l)) = u := by
  simp [uCoord]

@[simp]
lemma vCoord_param (u v : P F) (l : Fˣ) : vCoord (paramEquiv (u, v, l)) = v := by
  simp [vCoord]

@[simp]
lemma lCoord_param (u v : P F) (l : Fˣ) : lCoord (paramEquiv (u, v, l)) = l := by
  simp [lCoord]

lemma transpMCone_param (u v : P F) (l : Fˣ) :
    transpMCone (paramEquiv (u, v, l)) = paramEquiv (v, u, l) :=
  transpMCone_paramFun u v l

lemma negMCone_param (u v : P F) (l : Fˣ) :
    negMCone (paramEquiv (u, v, l)) = paramEquiv (u, v, -l) :=
  negMCone_paramFun u v l

lemma uCoord_transp (A : MCone F) : uCoord (transpMCone A) = vCoord A := by
  conv_lhs => rw [← paramEquiv_coords A, transpMCone_param]
  simp

lemma vCoord_transp (A : MCone F) : vCoord (transpMCone A) = uCoord A := by
  conv_lhs => rw [← paramEquiv_coords A, transpMCone_param]
  simp

lemma detM_add_mCone (A B : MCone F) :
    detM (A.1 + B.1) =
      (lCoord A).1 * (lCoord B).1 *
      det2 (rep (uCoord A)) (rep (uCoord B)) *
      det2 (rep (vCoord A)) (rep (vCoord B)) := by
  rw [mCone_val_eq_outer_left A, mCone_val_eq_outer_left B,
    detM_outer_add, det2_scaleV_left, det2_scaleV_right]
  ring

lemma detM_add_ne_zero_iff (A B : MCone F) :
    detM (A.1 + B.1) ≠ 0 ↔ uCoord A ≠ uCoord B ∧ vCoord A ≠ vCoord B := by
  rw [detM_add_mCone]
  simp only [ne_eq, mul_eq_zero, not_or, Units.ne_zero, not_false_eq_true, true_and,
    det2_rep_eq_zero]

lemma detM_add_eq_zero_iff (A B : MCone F) :
    detM (A.1 + B.1) = 0 ↔ uCoord A = uCoord B ∨ vCoord A = vCoord B := by
  have h := (detM_add_ne_zero_iff A B).not
  push Not at h
  tauto

lemma outer_rep_vec_mem_MCone (u : P F) {w : Vec2 F} (hw : w ≠ 0) :
    outer (rep u) w ≠ 0 ∧ detM (outer (rep u) w) = 0 := by
  refine ⟨?_, detM_outer _ _⟩
  intro h
  rcases outer_eq_zero.mp h with hu | hw'
  · exact rep_ne_zero u hu
  · exact hw hw'

lemma outer_rep_vec_eq_param (u : P F) (w : {w : Vec2 F // w ≠ 0}) :
    (⟨outer (rep u) w.1, outer_rep_vec_mem_MCone u w.2⟩ : MCone F) =
      paramEquiv (u, (vecEquiv.symm w).1, (vecEquiv.symm w).2) := by
  ext1
  change outer (rep u) w.1 = (paramFun (u, (vecEquiv.symm w).1, (vecEquiv.symm w).2)).1
  rw [paramFun_val_outer_right]
  have hw : scaleV (vecEquiv.symm w).2.1 (rep (vecEquiv.symm w).1) = w.1 :=
    congrArg Subtype.val (vecEquiv.apply_symm_apply w)
  rw [hw]

lemma outer_vec_rep_mem_MCone {w : Vec2 F} (hw : w ≠ 0) (v : P F) :
    outer w (rep v) ≠ 0 ∧ detM (outer w (rep v)) = 0 := by
  refine ⟨?_, detM_outer _ _⟩
  intro h
  rcases outer_eq_zero.mp h with hw' | hv
  · exact hw hw'
  · exact rep_ne_zero v hv

lemma outer_vec_rep_eq_param (w : {w : Vec2 F // w ≠ 0}) (v : P F) :
    (⟨outer w.1 (rep v), outer_vec_rep_mem_MCone w.2 v⟩ : MCone F) =
      paramEquiv ((vecEquiv.symm w).1, v, (vecEquiv.symm w).2) := by
  ext1
  change outer w.1 (rep v) = (paramFun ((vecEquiv.symm w).1, v, (vecEquiv.symm w).2)).1
  rw [paramFun_val_outer_left]
  have hw : scaleV (vecEquiv.symm w).2.1 (rep (vecEquiv.symm w).1) = w.1 :=
    congrArg Subtype.val (vecEquiv.apply_symm_apply w)
  rw [hw]

end Parameterization

section SharpDef

variable {F : Type u} [Field F]

noncomputable def sharp (g : MCone F → ℝ) (A : MCone F) : ℝ :=
  Real.sqrt ((g A ^ 2 + g (negMCone A) ^ 2) / 2)

lemma sharp_nonneg (g : MCone F → ℝ) (A : MCone F) : 0 ≤ sharp g A :=
  Real.sqrt_nonneg _

lemma sharp_even (g : MCone F → ℝ) (A : MCone F) : sharp g (negMCone A) = sharp g A := by
  simp only [sharp, negMCone_invol, add_comm]

lemma sharp_sq (g : MCone F → ℝ) (A : MCone F) :
    sharp g A ^ 2 = (g A ^ 2 + g (negMCone A) ^ 2) / 2 := by
  unfold sharp
  exact Real.sq_sqrt (by positivity)

end SharpDef

section TransferAndSymmetrization

open Classical

variable {F : Type u} [Field F] [Fintype F]

noncomputable def mConvReal (g : MCone F → ℝ) : ℝ :=
  ∑ X : Mat2 F,
    (∑ ab ∈ (Finset.univ.filter fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = X),
      g ab.1 * g ab.2) ^ 2

noncomputable def mInputReal (g : MCone F → ℝ) : ℝ :=
  ∑ A : MCone F, g A ^ 2

lemma convolutionEnergy_le_mConvReal (h2 : (2 : F) ≠ 0) (f : Cone F → ℂ) :
    convolutionEnergy F f ≤ mConvReal (fun A => ‖f ((coneEquivMCone h2).symm A)‖) := by
  unfold convolutionEnergy mConvReal
  rw [← Fintype.sum_equiv (phiEquiv h2).toEquiv
    (fun x => (∑ ab ∈ Finset.univ.filter
      (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
      ‖f ((coneEquivMCone h2).symm ab.1)‖ * ‖f ((coneEquivMCone h2).symm ab.2)‖) ^ 2)
    _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsum :
      ∀ {inst1 : Fintype (Cone F × Cone F)}
        {dec1 : DecidablePred fun ab : Cone F × Cone F => ab.1.1 + ab.2.1 = x},
      (∑ ab ∈ (@Finset.univ (Cone F × Cone F) inst1).filter (fun ab => ab.1.1 + ab.2.1 = x),
        f ab.1 * f ab.2) =
      ∑ ab ∈ Finset.univ.filter
        (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
        f ((coneEquivMCone h2).symm ab.1) * f ((coneEquivMCone h2).symm ab.2) := by
    intro inst1 dec1
    refine Finset.sum_bij (fun ab _ => (coneEquivMCone h2 ab.1, coneEquivMCone h2 ab.2))
      ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      change phiEquiv h2 ab.1.1 + phiEquiv h2 ab.2.1 = phiEquiv h2 x
      rw [← map_add, hab]
    · intro ab₁ _ ab₂ _ h
      exact Prod.ext
        ((coneEquivMCone h2).injective (congrArg Prod.fst h))
        ((coneEquivMCone h2).injective (congrArg Prod.snd h))
    · intro cd hcd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd
      refine ⟨((coneEquivMCone h2).symm cd.1, (coneEquivMCone h2).symm cd.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply (phiEquiv h2).injective
        rw [map_add]
        change (coneEquivMCone h2 ((coneEquivMCone h2).symm cd.1)).1 +
          (coneEquivMCone h2 ((coneEquivMCone h2).symm cd.2)).1 = phiEquiv h2 x
        simp [hcd]
      · simp
    · intro ab _
      simp
  rw [hsum]
  have htri :
      ‖∑ ab ∈ Finset.univ.filter
          (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
          f ((coneEquivMCone h2).symm ab.1) * f ((coneEquivMCone h2).symm ab.2)‖ ≤
      ∑ ab ∈ Finset.univ.filter
          (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
          ‖f ((coneEquivMCone h2).symm ab.1)‖ * ‖f ((coneEquivMCone h2).symm ab.2)‖ := by
    calc
      _ ≤ ∑ ab ∈ Finset.univ.filter
            (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
            ‖f ((coneEquivMCone h2).symm ab.1) * f ((coneEquivMCone h2).symm ab.2)‖ :=
          norm_sum_le _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun ab _ => norm_mul _ _
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

lemma convolutionEnergy_const_one (h2 : (2 : F) ≠ 0) :
    convolutionEnergy F (fun _ => (1 : ℂ)) = mConvReal (fun _ : MCone F => (1 : ℝ)) := by
  unfold convolutionEnergy mConvReal
  rw [← Fintype.sum_equiv (phiEquiv h2).toEquiv
    (fun x => (∑ ab ∈ Finset.univ.filter
      (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x),
      ((1 : ℝ) * (1 : ℝ))) ^ 2)
    _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcard :
      ∀ {inst1 : Fintype (Cone F × Cone F)} {dec1 : DecidablePred fun ab : Cone F × Cone F => ab.1.1 + ab.2.1 = x},
      ((@Finset.univ (Cone F × Cone F) inst1).filter (fun ab => ab.1.1 + ab.2.1 = x)).card =
      (Finset.univ.filter
        (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = phiEquiv h2 x)).card := by
    intro inst1 dec1
    refine Finset.card_bij (fun ab _ => (coneEquivMCone h2 ab.1, coneEquivMCone h2 ab.2))
      ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      change phiEquiv h2 ab.1.1 + phiEquiv h2 ab.2.1 = phiEquiv h2 x
      rw [← map_add, hab]
    · intro ab₁ _ ab₂ _ h
      exact Prod.ext
        ((coneEquivMCone h2).injective (congrArg Prod.fst h))
        ((coneEquivMCone h2).injective (congrArg Prod.snd h))
    · intro cd hcd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd
      refine ⟨((coneEquivMCone h2).symm cd.1, (coneEquivMCone h2).symm cd.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply (phiEquiv h2).injective
        rw [map_add]
        change (coneEquivMCone h2 ((coneEquivMCone h2).symm cd.1)).1 +
          (coneEquivMCone h2 ((coneEquivMCone h2).symm cd.2)).1 = phiEquiv h2 x
        simp [hcd]
      · simp
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Complex.norm_natCast]
  rw [hcard]

lemma inputEnergy_eq_mInputReal (h2 : (2 : F) ≠ 0) (f : Cone F → ℂ) :
    inputEnergy F f = mInputReal (fun A => ‖f ((coneEquivMCone h2).symm A)‖) := by
  unfold inputEnergy mInputReal
  refine Finset.sum_bij (fun x _ => coneEquivMCone h2 x)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => (coneEquivMCone h2).injective h)
    (fun A _ => ⟨(coneEquivMCone h2).symm A, by simp, (coneEquivMCone h2).apply_symm_apply A⟩)
    (fun x _ => by simp)

lemma mInputReal_sharp (g : MCone F → ℝ) : mInputReal (sharp g) = mInputReal g := by
  unfold mInputReal
  have hneg : ∑ A : MCone F, g (negMCone A) ^ 2 = ∑ A : MCone F, g A ^ 2 := by
    refine Fintype.sum_equiv
      ⟨negMCone, negMCone, negMCone_invol, negMCone_invol⟩ _ _ fun _ => rfl
  calc
    ∑ A : MCone F, sharp g A ^ 2
        = ∑ A : MCone F, (g A ^ 2 + g (negMCone A) ^ 2) / 2 := by
            refine Finset.sum_congr rfl fun A _ => sharp_sq g A
    _ = (∑ A : MCone F, g A ^ 2 + ∑ A : MCone F, g (negMCone A) ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ A : MCone F, g A ^ 2 := by
            rw [hneg]
            ring

lemma mConvReal_eq_quad (g : MCone F → ℝ) :
    mConvReal g =
      ∑ z ∈ (Finset.univ.filter
          fun z : (MCone F × MCone F) × (MCone F × MCone F) =>
            z.1.1.1 + z.1.2.1 = z.2.1.1 + z.2.2.1),
        g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2 := by
  unfold mConvReal
  have hstep :
      ∀ X : Mat2 F,
        (∑ ab ∈ Finset.univ.filter (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = X),
          g ab.1 * g ab.2) ^ 2 =
        ∑ z ∈ Finset.univ.filter
          (fun z : (MCone F × MCone F) × (MCone F × MCone F) =>
            z.1.1.1 + z.1.2.1 = X ∧ z.2.1.1 + z.2.2.1 = X),
          g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2 := by
    intro X
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hfilt :
        Finset.univ.filter (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = X) ×ˢ
          Finset.univ.filter (fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = X) =
        Finset.univ.filter
          (fun z : (MCone F × MCone F) × (MCone F × MCone F) =>
            z.1.1.1 + z.1.2.1 = X ∧ z.2.1.1 + z.2.2.1 = X) := by
      ext z
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun z _ => by ring
  simp_rw [hstep]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨X, h1, h2⟩
      exact h1.trans h2.symm
    · intro h
      exact ⟨z.1.1.1 + z.1.2.1, rfl, h.symm⟩
  · intro X _ Y _ hXY
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hXY (h1.1.symm.trans h2.1)

lemma six_term_symm_ineq (ap am bp bm cp cm dp dm sa sb sc sd : ℝ)
    (hsa : 0 ≤ sa) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc) (hsd : 0 ≤ sd)
    (hsa2 : sa ^ 2 = (ap ^ 2 + am ^ 2) / 2)
    (hsb2 : sb ^ 2 = (bp ^ 2 + bm ^ 2) / 2)
    (hsc2 : sc ^ 2 = (cp ^ 2 + cm ^ 2) / 2)
    (hsd2 : sd ^ 2 = (dp ^ 2 + dm ^ 2) / 2) :
    ap * bp * cp * dp + am * bm * cm * dm +
    ap * cm * bm * dp + am * cp * bp * dm +
    ap * dm * cp * bm + am * dp * cm * bp ≤
    6 * (sa * sb * sc * sd) := by
  set u1 := ap * bp
  set u2 := am * bm
  set u3 := ap * bm + am * bp
  set v1 := cp * dp
  set v2 := cm * dm
  set v3 := cp * dm + cm * dp
  have hsum :
      ap * bp * cp * dp + am * bm * cm * dm +
      ap * cm * bm * dp + am * cp * bp * dm +
      ap * dm * cp * bm + am * dp * cm * bp =
      u1 * v1 + u2 * v2 + u3 * v3 := by
    simp only [u1, u2, u3, v1, v2, v3]
    ring
  have hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≤ 6 * (sa ^ 2 * sb ^ 2) := by
    have hdiff :
        6 * (sa ^ 2 * sb ^ 2) - (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) =
        ((ap * bp - am * bm) ^ 2 + (ap * bm - am * bp) ^ 2) / 2 := by
      rw [hsa2, hsb2]
      simp only [u1, u2, u3]
      ring
    have hnn : 0 ≤ ((ap * bp - am * bm) ^ 2 + (ap * bm - am * bp) ^ 2) / 2 := by positivity
    linarith
  have hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 ≤ 6 * (sc ^ 2 * sd ^ 2) := by
    have hdiff :
        6 * (sc ^ 2 * sd ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
        ((cp * dp - cm * dm) ^ 2 + (cp * dm - cm * dp) ^ 2) / 2 := by
      rw [hsc2, hsd2]
      simp only [v1, v2, v3]
      ring
    have hnn : 0 ≤ ((cp * dp - cm * dm) ^ 2 + (cp * dm - cm * dp) ^ 2) / 2 := by positivity
    linarith
  have hcs : (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 ≤
      (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    have hlag :
        (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) -
        (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 =
        (u1 * v2 - u2 * v1) ^ 2 + (u1 * v3 - u3 * v1) ^ 2 + (u2 * v3 - u3 * v2) ^ 2 := by ring
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u1 * v3 - u3 * v1),
      sq_nonneg (u2 * v3 - u3 * v2)]
  have hsq : (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 ≤ (6 * (sa * sb * sc * sd)) ^ 2 := by
    have hprod :
        (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤
        (6 * (sa ^ 2 * sb ^ 2)) * (6 * (sc ^ 2 * sd ^ 2)) :=
      mul_le_mul hu hv (by positivity) (by positivity)
    have hrhs : (6 * (sa ^ 2 * sb ^ 2)) * (6 * (sc ^ 2 * sd ^ 2)) = (6 * (sa * sb * sc * sd)) ^ 2 := by
      ring
    linarith
  have hrhs_nn : 0 ≤ 6 * (sa * sb * sc * sd) := by positivity
  rw [hsum]
  nlinarith

lemma mConvReal_le_sharp (g : MCone F → ℝ) :
    mConvReal g ≤ mConvReal (sharp g) := by
  rw [mConvReal_eq_quad g, mConvReal_eq_quad (sharp g)]
  set S := Finset.univ.filter
    (fun z : (MCone F × MCone F) × (MCone F × MCone F) =>
      z.1.1.1 + z.1.2.1 = z.2.1.1 + z.2.2.1)
  have hinv :
      ∀ (T : (MCone F × MCone F) × (MCone F × MCone F) →
            (MCone F × MCone F) × (MCone F × MCone F)),
        (∀ z ∈ S, T z ∈ S) →
        (∀ z, T (T z) = z) →
        ∑ z ∈ S, g (T z).1.1 * g (T z).1.2 * g (T z).2.1 * g (T z).2.2 =
        ∑ z ∈ S, g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2 := by
    intro T hTS hTT
    refine Finset.sum_bij (fun z _ => T z) (fun z hz => hTS z hz) ?_ ?_ (fun _ _ => rfl)
    · intro z₁ _ z₂ _ h
      have := congrArg T h
      simpa [hTT] using this
    · intro z hz
      exact ⟨T z, hTS z hz, hTT z⟩
  have h2 := hinv
    (fun z => ((negMCone z.1.1, negMCone z.1.2), (negMCone z.2.1, negMCone z.2.2)))
    (by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, negMCone_val] at hz ⊢
      rw [← neg_add, ← neg_add, hz])
    (by intro z; simp)
  have h3 := hinv
    (fun z => ((z.1.1, negMCone z.2.1), (negMCone z.1.2, z.2.2)))
    (by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, negMCone_val] at hz ⊢
      rw [← sub_eq_zero] at hz ⊢
      have : z.1.1.1 + -z.2.1.1 - (-z.1.2.1 + z.2.2.1) =
             z.1.1.1 + z.1.2.1 - (z.2.1.1 + z.2.2.1) := by abel
      rw [this, hz])
    (by intro z; simp)
  have h4 := hinv
    (fun z => ((negMCone z.1.1, z.2.1), (z.1.2, negMCone z.2.2)))
    (by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, negMCone_val] at hz ⊢
      rw [← sub_eq_zero] at hz ⊢
      have : -z.1.1.1 + z.2.1.1 - (z.1.2.1 + -z.2.2.1) =
             -(z.1.1.1 + z.1.2.1 - (z.2.1.1 + z.2.2.1)) := by abel
      rw [this, hz, neg_zero])
    (by intro z; simp)
  have h5 := hinv
    (fun z => ((z.1.1, negMCone z.2.2), (z.2.1, negMCone z.1.2)))
    (by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, negMCone_val] at hz ⊢
      rw [← sub_eq_zero] at hz ⊢
      have : z.1.1.1 + -z.2.2.1 - (z.2.1.1 + -z.1.2.1) =
             z.1.1.1 + z.1.2.1 - (z.2.1.1 + z.2.2.1) := by abel
      rw [this, hz])
    (by intro z; simp)
  have h6 := hinv
    (fun z => ((negMCone z.1.1, z.2.2), (negMCone z.2.1, z.1.2)))
    (by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, negMCone_val] at hz ⊢
      rw [← sub_eq_zero] at hz ⊢
      have : -z.1.1.1 + z.2.2.1 - (-z.2.1.1 + z.1.2.1) =
             -(z.1.1.1 + z.1.2.1 - (z.2.1.1 + z.2.2.1)) := by abel
      rw [this, hz, neg_zero])
    (by intro z; simp)
  have htot :
      6 * (∑ z ∈ S, g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2) ≤
      6 * (∑ z ∈ S, sharp g z.1.1 * sharp g z.1.2 * sharp g z.2.1 * sharp g z.2.2) := by
    calc
      6 * (∑ z ∈ S, g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2)
          = (∑ z ∈ S, g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2) +
            (∑ z ∈ S, g (negMCone z.1.1) * g (negMCone z.1.2) *
              g (negMCone z.2.1) * g (negMCone z.2.2)) +
            (∑ z ∈ S, g z.1.1 * g (negMCone z.2.1) * g (negMCone z.1.2) * g z.2.2) +
            (∑ z ∈ S, g (negMCone z.1.1) * g z.2.1 * g z.1.2 * g (negMCone z.2.2)) +
            (∑ z ∈ S, g z.1.1 * g (negMCone z.2.2) * g z.2.1 * g (negMCone z.1.2)) +
            (∑ z ∈ S, g (negMCone z.1.1) * g z.2.2 * g (negMCone z.2.1) * g z.1.2) := by
              rw [h2, h3, h4, h5, h6]
              ring
      _ = ∑ z ∈ S,
            (g z.1.1 * g z.1.2 * g z.2.1 * g z.2.2 +
             g (negMCone z.1.1) * g (negMCone z.1.2) * g (negMCone z.2.1) * g (negMCone z.2.2) +
             g z.1.1 * g (negMCone z.2.1) * g (negMCone z.1.2) * g z.2.2 +
             g (negMCone z.1.1) * g z.2.1 * g z.1.2 * g (negMCone z.2.2) +
             g z.1.1 * g (negMCone z.2.2) * g z.2.1 * g (negMCone z.1.2) +
             g (negMCone z.1.1) * g z.2.2 * g (negMCone z.2.1) * g z.1.2) := by
              simp only [← Finset.sum_add_distrib]
      _ ≤ ∑ z ∈ S, 6 * (sharp g z.1.1 * sharp g z.1.2 * sharp g z.2.1 * sharp g z.2.2) := by
              refine Finset.sum_le_sum fun z _ => six_term_symm_ineq
                (g z.1.1) (g (negMCone z.1.1))
                (g z.1.2) (g (negMCone z.1.2))
                (g z.2.1) (g (negMCone z.2.1))
                (g z.2.2) (g (negMCone z.2.2))
                (sharp g z.1.1) (sharp g z.1.2) (sharp g z.2.1) (sharp g z.2.2)
                (sharp_nonneg g z.1.1) (sharp_nonneg g z.1.2)
                (sharp_nonneg g z.2.1) (sharp_nonneg g z.2.2)
                (sharp_sq g z.1.1) (sharp_sq g z.1.2)
                (sharp_sq g z.2.1) (sharp_sq g z.2.2)
      _ = 6 * (∑ z ∈ S, sharp g z.1.1 * sharp g z.1.2 * sharp g z.2.1 * sharp g z.2.2) := by
              rw [Finset.mul_sum]
  linarith

end TransferAndSymmetrization

section CardP

lemma card_P_real {F : Type u} [Fintype F] :
    (Fintype.card (P F) : ℝ) = (Fintype.card F : ℝ) + 1 := by
  simp [P]

end CardP

section DecompositionAndBounds

open Classical

variable {F : Type u} [Field F] [Fintype F]

lemma card_units_real : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h1, Nat.cast_one]

lemma card_MCone_real :
    (Fintype.card (MCone F) : ℝ) =
      ((Fintype.card F : ℝ) + 1) ^ 2 * ((Fintype.card F : ℝ) - 1) := by
  rw [← Fintype.card_congr (paramEquiv (F := F))]
  simp only [Fintype.card_prod, Nat.cast_mul, card_P_real, card_units_real]
  ring

lemma sum_Mat2_partition (φ : Mat2 F → ℝ) :
    ∑ X : Mat2 F, φ X = φ 0 + (∑ X : MCone F, φ X.1) + (∑ X : GL2 F, φ X.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X : Mat2 F => detM X = 0)]
  have hgl :
      ∑ X ∈ Finset.univ.filter (fun X : Mat2 F => ¬ detM X = 0), φ X =
      ∑ X : GL2 F, φ X.1 := by
    refine Finset.sum_bij (fun X hX => ⟨X, (Finset.mem_filter.mp hX).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun X _ => ⟨X.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hgl]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun X : Mat2 F => detM X = 0)) (fun X : Mat2 F => X = 0)]
  have hzero :
      ∑ X ∈ (Finset.univ.filter (fun X : Mat2 F => detM X = 0)).filter (fun X => X = 0), φ X =
      φ 0 := by
    have hset :
        (Finset.univ.filter (fun X : Mat2 F => detM X = 0)).filter (fun X => X = 0) = {0} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨detM_zero, rfl⟩
    rw [hset, Finset.sum_singleton]
  have hcone :
      ∑ X ∈ (Finset.univ.filter (fun X : Mat2 F => detM X = 0)).filter (fun X => ¬ X = 0), φ X =
      ∑ X : MCone F, φ X.1 := by
    refine Finset.sum_bij
      (fun X hX => ⟨X, (Finset.mem_filter.mp hX).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun X _ => ⟨X.1, by simp [X.2.1, X.2.2], rfl⟩)
      (fun _ _ => rfl)
  rw [hzero, hcone]

lemma card_GL2_real :
    (Fintype.card (GL2 F) : ℝ) =
      (Fintype.card F : ℝ) ^ 4 - 1 -
        ((Fintype.card F : ℝ) + 1) ^ 2 * ((Fintype.card F : ℝ) - 1) := by
  have h := sum_Mat2_partition (F := F) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hmat : (Fintype.card (Mat2 F) : ℝ) = (Fintype.card F : ℝ) ^ 4 := by
    simp only [Mat2, Fintype.card_prod, Nat.cast_mul]
    ring
  rw [hmat, card_MCone_real] at h
  linarith

noncomputable def pairsOf (X : Mat2 F) : Finset (MCone F × MCone F) :=
  Finset.univ.filter fun ab : MCone F × MCone F => ab.1.1 + ab.2.1 = X

noncomputable def pairsA (X : MCone F) : Finset (MCone F × MCone F) :=
  (pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2

noncomputable def pairsB (X : MCone F) : Finset (MCone F × MCone F) :=
  (pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2

noncomputable def pairsD (X : MCone F) : Finset (MCone F × MCone F) :=
  (pairsOf X.1).filter fun ab => uCoord ab.1 ≠ uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2

noncomputable def sumS (g : MCone F → ℝ) (X : Mat2 F) : ℝ :=
  ∑ ab ∈ pairsOf X, g ab.1 * g ab.2

noncomputable def sumA (g : MCone F → ℝ) (X : MCone F) : ℝ :=
  ∑ ab ∈ pairsA X, g ab.1 * g ab.2

noncomputable def sumB (g : MCone F → ℝ) (X : MCone F) : ℝ :=
  ∑ ab ∈ pairsB X, g ab.1 * g ab.2

noncomputable def sumD (g : MCone F → ℝ) (X : MCone F) : ℝ :=
  ∑ ab ∈ pairsD X, g ab.1 * g ab.2

lemma mConvReal_split (g : MCone F → ℝ) :
    mConvReal g =
      sumS g 0 ^ 2 + (∑ X : MCone F, sumS g X.1 ^ 2) + (∑ X : GL2 F, sumS g X.1 ^ 2) := by
  exact sum_Mat2_partition (fun X => sumS g X ^ 2)

lemma sumS_zero (g : MCone F → ℝ) :
    sumS g 0 = ∑ A : MCone F, g A * g (negMCone A) := by
  unfold sumS pairsOf
  refine Finset.sum_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ab₁ h1 ab₂ h2 hfst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    refine Prod.ext hfst ?_
    ext1
    have h1' : ab₁.2.1 = -ab₁.1.1 := eq_neg_of_add_eq_zero_right h1
    have h2' : ab₂.2.1 = -ab₂.1.1 := eq_neg_of_add_eq_zero_right h2
    rw [h1', h2', hfst]
  · intro A _
    refine ⟨(A, negMCone A), ?_, rfl⟩
    simp [negMCone_val]
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    have h2 : ab.2 = negMCone ab.1 := by
      ext1
      exact eq_neg_of_add_eq_zero_right hab
    rw [h2]

lemma sumS_mCone_split (g : MCone F → ℝ) (X : MCone F) :
    sumS g X.1 = sumA g X + sumB g X + sumD g X := by
  unfold sumS sumA sumB sumD pairsA pairsB pairsD
  have hdisjAB : Disjoint
      ((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2)
      ((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  have hdisjABD : Disjoint
      (((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2) ∪
       ((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2))
      ((pairsOf X.1).filter fun ab => uCoord ab.1 ≠ uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · exact h2.2.1 h1.2.1
    · exact h2.2.1 h1.2.1
  have hunion :
      (((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2) ∪
       ((pairsOf X.1).filter fun ab => uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2)) ∪
       ((pairsOf X.1).filter fun ab => uCoord ab.1 ≠ uCoord ab.2 ∧ vCoord ab.1 = vCoord ab.2) =
      pairsOf X.1 := by
    ext ab
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hab
      have hdet : detM (ab.1.1 + ab.2.1) = 0 := by
        have hadd : ab.1.1 + ab.2.1 = X.1 := (Finset.mem_filter.mp hab).2
        rw [hadd, X.2.2]
      have hor := (detM_add_eq_zero_iff ab.1 ab.2).mp hdet
      by_cases hu : uCoord ab.1 = uCoord ab.2
      · by_cases hv : vCoord ab.1 = vCoord ab.2
        · exact Or.inl (Or.inl ⟨hab, hu, hv⟩)
        · exact Or.inl (Or.inr ⟨hab, hu, hv⟩)
      · exact Or.inr ⟨hab, hu, hor.resolve_left hu⟩
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisjABD, Finset.sum_union hdisjAB]

lemma sumA_eq_sumA_transp (g : MCone F → ℝ) (X : MCone F) :
    sumA g X = sumA (fun A => g (transpMCone A)) (transpMCone X) := by
  unfold sumA pairsA pairsOf
  refine Finset.sum_bij (fun ab _ => (transpMCone ab.1, transpMCone ab.2)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [transpMCone_val, transpMCone_val, transpMCone_val, ← transp_add, hab.1]
    · rw [uCoord_transp, uCoord_transp]; exact hab.2.2
    · rw [vCoord_transp, vCoord_transp]; exact hab.2.1
  · intro ab₁ _ ab₂ _ h
    refine Prod.ext ?_ ?_
    · have := congrArg (fun p => transpMCone p.1) h; simpa using this
    · have := congrArg (fun p => transpMCone p.2) h; simpa using this
  · intro cd hcd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd
    refine ⟨(transpMCone cd.1, transpMCone cd.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg transp hcd.1
      simpa [transp_add, transp_transp] using h1
    · rw [uCoord_transp, uCoord_transp]; exact hcd.2.2
    · rw [vCoord_transp, vCoord_transp]; exact hcd.2.1
  · intro ab _
    simp

lemma sumD_eq_sumB_transp (g : MCone F → ℝ) (X : MCone F) :
    sumD g X = sumB (fun A => g (transpMCone A)) (transpMCone X) := by
  unfold sumD sumB pairsD pairsB pairsOf
  refine Finset.sum_bij (fun ab _ => (transpMCone ab.1, transpMCone ab.2)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [transpMCone_val, transpMCone_val, transpMCone_val, ← transp_add, hab.1]
    · rw [uCoord_transp, uCoord_transp]; exact hab.2.2
    · rw [vCoord_transp, vCoord_transp]; exact hab.2.1
  · intro ab₁ _ ab₂ _ h
    refine Prod.ext ?_ ?_
    · have := congrArg (fun p => transpMCone p.1) h; simpa using this
    · have := congrArg (fun p => transpMCone p.2) h; simpa using this
  · intro cd hcd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd
    refine ⟨(transpMCone cd.1, transpMCone cd.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg transp hcd.1
      simpa [transp_add, transp_transp] using h1
    · rw [uCoord_transp, uCoord_transp]; exact hcd.2.2
    · rw [vCoord_transp, vCoord_transp]; exact hcd.2.1
  · intro ab _
    simp

lemma pairsA_coords {u v : P F} {l : Fˣ} {ab : MCone F × MCone F}
    (hab : ab ∈ pairsA (paramEquiv (u, v, l))) :
    uCoord ab.1 = u ∧ vCoord ab.1 = v ∧ uCoord ab.2 = u ∧ vCoord ab.2 = v ∧
    (lCoord ab.1).1 + (lCoord ab.2).1 = l.1 := by
  simp only [pairsA, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  rcases hab with ⟨hadd, hu, hv⟩
  have h1 : ab.1.1 = scaleM (lCoord ab.1).1 (outer (rep (uCoord ab.1)) (rep (vCoord ab.1))) :=
    mCone_val_eq_scaleM ab.1
  have h2 : ab.2.1 = scaleM (lCoord ab.2).1 (outer (rep (uCoord ab.1)) (rep (vCoord ab.1))) := by
    rw [mCone_val_eq_scaleM ab.2, ← hu, ← hv]
  have hsum : (lCoord ab.1).1 + (lCoord ab.2).1 ≠ 0 := by
    intro hz
    have : ab.1.1 + ab.2.1 = 0 := by rw [h1, h2, ← scaleM_add, hz]; simp [scaleM]
    rw [hadd] at this
    exact (paramEquiv (u, v, l)).2.1 this
  have haddEq : paramEquiv (uCoord ab.1, vCoord ab.1, Units.mk0 _ hsum) =
      paramEquiv (u, v, l) := by
    ext1
    change scaleM ((lCoord ab.1).1 + (lCoord ab.2).1)
      (outer (rep (uCoord ab.1)) (rep (vCoord ab.1))) = (paramEquiv (u, v, l)).1
    rw [scaleM_add, ← h1, ← h2, hadd]
  have hc := paramEquiv.injective haddEq
  have hu1 : uCoord ab.1 = u := congrArg Prod.fst hc
  have hv1 : vCoord ab.1 = v := congrArg (fun p => p.2.1) hc
  have hl1 : (lCoord ab.1).1 + (lCoord ab.2).1 = l.1 := congrArg (fun p => p.2.2.1) hc
  exact ⟨hu1, hv1, hu.symm.trans hu1, hv.symm.trans hv1, hl1⟩

lemma card_pairsA_real (h3 : 3 ≤ Fintype.card F) (X : MCone F) :
    ((pairsA X).card : ℝ) = (Fintype.card F : ℝ) - 2 := by
  rcases paramEquiv.surjective X with ⟨⟨u, v, l⟩, rfl⟩
  have hbij :
      (pairsA (paramEquiv (u, v, l))).card =
      (Finset.univ.filter (fun μ : Fˣ => μ.1 ≠ l.1)).card := by
    refine Finset.card_bij (fun ab _ => lCoord ab.1) ?_ ?_ ?_
    · intro ab hab
      rcases pairsA_coords hab with ⟨_, _, _, _, hlEq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hEq
      rw [hEq] at hlEq
      have : (lCoord ab.2).1 = 0 := by linear_combination hlEq
      exact (lCoord ab.2).ne_zero this
    · intro ab₁ h1 ab₂ h2 hl
      rcases pairsA_coords h1 with ⟨hu1, hv1, _, _, _⟩
      rcases pairsA_coords h2 with ⟨hu2, hv2, _, _, _⟩
      have hfst : ab₁.1 = ab₂.1 := by
        rw [← paramEquiv_coords ab₁.1, ← paramEquiv_coords ab₂.1, hu1, hu2, hv1, hv2, hl]
      have hsnd : ab₁.2 = ab₂.2 := by
        ext1
        have ha1 : ab₁.1.1 + ab₁.2.1 = (paramEquiv (u, v, l)).1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have ha2 : ab₂.1.1 + ab₂.2.1 = (paramEquiv (u, v, l)).1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have hb1 : ab₁.2.1 = (paramEquiv (u, v, l)).1 - ab₁.1.1 := eq_sub_of_add_eq' ha1
        have hb2 : ab₂.2.1 = (paramEquiv (u, v, l)).1 - ab₂.1.1 := eq_sub_of_add_eq' ha2
        rw [hb1, hb2, hfst]
      exact Prod.ext hfst hsnd
    · intro μ hμ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
      have hsub : l.1 - μ.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      let μ' : Fˣ := Units.mk0 (l.1 - μ.1) hsub
      refine ⟨(paramEquiv (u, v, μ), paramEquiv (u, v, μ')), ?_, by simp⟩
      simp only [pairsA, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and,
        uCoord_param, vCoord_param, and_self, and_true]
      change scaleM μ.1 (outer (rep u) (rep v)) + scaleM (l.1 - μ.1) (outer (rep u) (rep v)) =
        scaleM l.1 (outer (rep u) (rep v))
      rw [← scaleM_add, add_sub_cancel]
  rw [hbij]
  have hfilt : (Finset.univ.filter (fun μ : Fˣ => μ.1 ≠ l.1)) = Finset.univ.erase l := by
    ext μ
    simp [Units.ext_iff]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
  have h2 : 1 ≤ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  rw [Nat.cast_sub h2, card_units_real, Nat.cast_one]
  ring

noncomputable def rowFun (g : MCone F → ℝ) (u : P F) (w : Vec2 F) : ℝ :=
  if hw : w = 0 then 0 else g ⟨outer (rep u) w, outer_rep_vec_mem_MCone u hw⟩

omit [Fintype F] in
lemma rowFun_scaleV (g : MCone F → ℝ) (u v : P F) (l : Fˣ) :
    rowFun g u (scaleV l.1 (rep v)) = g (paramEquiv (u, v, l)) := by
  have hw : scaleV l.1 (rep v) ≠ 0 := fun h => rep_ne_zero v ((scaleV_eq_zero l.ne_zero).mp h)
  simp only [rowFun, dif_neg hw]
  congr 1
  ext1
  exact (paramFun_val_outer_right u v l).symm

lemma sumB_eq_vec_sum (g : MCone F → ℝ) (u v : P F) (l : Fˣ) :
    sumB g (paramEquiv (u, v, l)) =
      ∑ w ∈ Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0),
        rowFun g u w * rowFun g u (scaleV l.1 (rep v) - w) := by
  unfold sumB
  refine Finset.sum_bij
    (fun ab _ => scaleV (lCoord ab.1).1 (rep (vCoord ab.1))) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [pairsB, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    rcases hab with ⟨hadd, hu, hv⟩
    set w₁ := scaleV (lCoord ab.1).1 (rep (vCoord ab.1))
    set w₂ := scaleV (lCoord ab.2).1 (rep (vCoord ab.2))
    have hdet12 : det2 w₁ w₂ ≠ 0 := by
      simp only [w₁, w₂, det2_scaleV_left, det2_scaleV_right]
      exact mul_ne_zero (lCoord ab.2).ne_zero
        (mul_ne_zero (lCoord ab.1).ne_zero (det2_rep_ne_zero.mpr hv))
    have hsum_ne : w₁ + w₂ ≠ 0 := by
      intro hz
      have hw2 : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hz
      rw [hw2, det2_neg_right, det2_self, neg_zero] at hdet12
      exact hdet12 rfl
    have houter : outer (rep (uCoord ab.1)) (w₁ + w₂) = outer (rep u) (scaleV l.1 (rep v)) := by
      rw [outer_add_right, ← mCone_val_eq_outer_right ab.1, hu,
        ← mCone_val_eq_outer_right ab.2, hadd]
      exact paramFun_val_outer_right u v l
    have hEqMC : (⟨outer (rep (uCoord ab.1)) (w₁ + w₂),
        outer_rep_vec_mem_MCone (uCoord ab.1) hsum_ne⟩ : MCone F) = paramEquiv (u, v, l) := by
      ext1
      exact houter.trans (paramFun_val_outer_right u v l).symm
    rw [outer_rep_vec_eq_param (uCoord ab.1) ⟨w₁ + w₂, hsum_ne⟩] at hEqMC
    have hcoords := paramEquiv.injective hEqMC
    have hwsum : w₁ + w₂ = scaleV l.1 (rep v) := by
      have hvEq : (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).1 = v := congrArg (fun p => p.2.1) hcoords
      have hlEq : (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).2 = l := congrArg (fun p => p.2.2) hcoords
      have hback : scaleV (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).2.1
          (rep (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).1) = w₁ + w₂ :=
        congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w₁ + w₂, hsum_ne⟩)
      rw [← hback, hvEq, hlEq]
    have hdet : l.1 * det2 w₁ (rep v) ≠ 0 := by
      rw [← det2_scaleV_right, ← hwsum, det2_add_right, det2_self, zero_add]
      exact hdet12
    exact right_ne_zero_of_mul hdet
  · intro ab₁ h1 ab₂ h2 hwEq
    simp only [pairsB, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hgetU : ∀ ab : MCone F × MCone F,
        ab.1.1 + ab.2.1 = (paramEquiv (u, v, l)).1 →
        uCoord ab.1 = uCoord ab.2 → vCoord ab.1 ≠ vCoord ab.2 → uCoord ab.1 = u := by
      intro ab hadd hu hv
      set w₁ := scaleV (lCoord ab.1).1 (rep (vCoord ab.1))
      set w₂ := scaleV (lCoord ab.2).1 (rep (vCoord ab.2))
      have hdet12 : det2 w₁ w₂ ≠ 0 := by
        simp only [w₁, w₂, det2_scaleV_left, det2_scaleV_right]
        exact mul_ne_zero (lCoord ab.2).ne_zero
          (mul_ne_zero (lCoord ab.1).ne_zero (det2_rep_ne_zero.mpr hv))
      have hsum_ne : w₁ + w₂ ≠ 0 := by
        intro hz
        have hw2 : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hz
        rw [hw2, det2_neg_right, det2_self, neg_zero] at hdet12
        exact hdet12 rfl
      have hEqMC : (⟨outer (rep (uCoord ab.1)) (w₁ + w₂),
          outer_rep_vec_mem_MCone (uCoord ab.1) hsum_ne⟩ : MCone F) = paramEquiv (u, v, l) := by
        ext1
        change outer (rep (uCoord ab.1)) (w₁ + w₂) = (paramEquiv (u, v, l)).1
        rw [outer_add_right, ← mCone_val_eq_outer_right ab.1, hu,
          ← mCone_val_eq_outer_right ab.2, hadd]
      rw [outer_rep_vec_eq_param (uCoord ab.1) ⟨w₁ + w₂, hsum_ne⟩] at hEqMC
      exact congrArg Prod.fst (paramEquiv.injective hEqMC)
    have hu1 : uCoord ab₁.1 = u := hgetU ab₁ h1.1 h1.2.1 h1.2.2
    have hu2 : uCoord ab₂.1 = u := hgetU ab₂ h2.1 h2.2.1 h2.2.2
    have hfst : ab₁.1 = ab₂.1 := by
      ext1
      rw [mCone_val_eq_outer_right ab₁.1, mCone_val_eq_outer_right ab₂.1, hu1, hu2, hwEq]
    have hsnd : ab₁.2 = ab₂.2 := by
      ext1
      have hb1 : ab₁.2.1 = (paramEquiv (u, v, l)).1 - ab₁.1.1 := eq_sub_of_add_eq' h1.1
      have hb2 : ab₂.2.1 = (paramEquiv (u, v, l)).1 - ab₂.1.1 := eq_sub_of_add_eq' h2.1
      rw [hb1, hb2, hfst]
    exact Prod.ext hfst hsnd
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hw_ne : w ≠ 0 := by
      intro hz
      rw [hz, det2_zero_left] at hw
      exact hw rfl
    set w' := scaleV l.1 (rep v) - w
    have hw'_det : det2 w' (rep v) ≠ 0 := by
      simp only [w', det2_sub_left, det2_scaleV_left, det2_self, mul_zero, zero_sub, neg_ne_zero]
      exact hw
    have hw'_ne : w' ≠ 0 := by
      intro hz
      rw [hz, det2_zero_left] at hw'_det
      exact hw'_det rfl
    let A : MCone F := ⟨outer (rep u) w, outer_rep_vec_mem_MCone u hw_ne⟩
    let B : MCone F := ⟨outer (rep u) w', outer_rep_vec_mem_MCone u hw'_ne⟩
    have hA_eq : A = paramEquiv (u, (vecEquiv.symm ⟨w, hw_ne⟩).1, (vecEquiv.symm ⟨w, hw_ne⟩).2) :=
      outer_rep_vec_eq_param u ⟨w, hw_ne⟩
    have hB_eq : B = paramEquiv (u, (vecEquiv.symm ⟨w', hw'_ne⟩).1, (vecEquiv.symm ⟨w', hw'_ne⟩).2) :=
      outer_rep_vec_eq_param u ⟨w', hw'_ne⟩
    have hAw : scaleV (lCoord A).1 (rep (vCoord A)) = w := by
      rw [hA_eq, lCoord_param, vCoord_param]
      exact congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w, hw_ne⟩)
    have hBw : scaleV (lCoord B).1 (rep (vCoord B)) = w' := by
      rw [hB_eq, lCoord_param, vCoord_param]
      exact congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w', hw'_ne⟩)
    refine ⟨(A, B), ?_, hAw⟩
    simp only [pairsB, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · change outer (rep u) w + outer (rep u) w' = (paramEquiv (u, v, l)).1
      rw [← outer_add_right, show w + w' = scaleV l.1 (rep v) by simp [w']]
      exact (paramFun_val_outer_right u v l).symm
    · rw [hA_eq, hB_eq, uCoord_param, uCoord_param]
    · intro hvEq
      have hdet0 : det2 w w' = 0 := by
        rw [← hAw, ← hBw, hvEq, det2_scaleV_left, det2_scaleV_right, det2_self, mul_zero, mul_zero]
      have hdet_ne : det2 w w' ≠ 0 := by
        simp only [w', det2_sub_right, det2_scaleV_right, det2_self, sub_zero]
        exact mul_ne_zero l.ne_zero hw
      exact hdet_ne hdet0
  · intro ab hab
    simp only [pairsB, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rcases hab with ⟨hadd, hu, hv⟩
    set w₁ := scaleV (lCoord ab.1).1 (rep (vCoord ab.1))
    set w₂ := scaleV (lCoord ab.2).1 (rep (vCoord ab.2))
    have hdet12 : det2 w₁ w₂ ≠ 0 := by
      simp only [w₁, w₂, det2_scaleV_left, det2_scaleV_right]
      exact mul_ne_zero (lCoord ab.2).ne_zero
        (mul_ne_zero (lCoord ab.1).ne_zero (det2_rep_ne_zero.mpr hv))
    have hsum_ne : w₁ + w₂ ≠ 0 := by
      intro hz
      have hw2 : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hz
      rw [hw2, det2_neg_right, det2_self, neg_zero] at hdet12
      exact hdet12 rfl
    have hEqMC : (⟨outer (rep (uCoord ab.1)) (w₁ + w₂),
        outer_rep_vec_mem_MCone (uCoord ab.1) hsum_ne⟩ : MCone F) = paramEquiv (u, v, l) := by
      ext1
      change outer (rep (uCoord ab.1)) (w₁ + w₂) = (paramEquiv (u, v, l)).1
      rw [outer_add_right, ← mCone_val_eq_outer_right ab.1, hu,
        ← mCone_val_eq_outer_right ab.2, hadd]
    rw [outer_rep_vec_eq_param (uCoord ab.1) ⟨w₁ + w₂, hsum_ne⟩] at hEqMC
    have hcoords := paramEquiv.injective hEqMC
    have hu1 : uCoord ab.1 = u := congrArg Prod.fst hcoords
    have hwsum : w₁ + w₂ = scaleV l.1 (rep v) := by
      have hvEq : (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).1 = v := congrArg (fun p => p.2.1) hcoords
      have hlEq : (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).2 = l := congrArg (fun p => p.2.2) hcoords
      have hback : scaleV (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).2.1
          (rep (vecEquiv.symm ⟨w₁ + w₂, hsum_ne⟩).1) = w₁ + w₂ :=
        congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w₁ + w₂, hsum_ne⟩)
      rw [← hback, hvEq, hlEq]
    have hw2_eq : scaleV l.1 (rep v) - w₁ = w₂ := by
      rw [← hwsum, add_sub_cancel_left]
    rw [hw2_eq]
    have h1 : rowFun g u w₁ = g ab.1 := by
      rw [show w₁ = scaleV (lCoord ab.1).1 (rep (vCoord ab.1)) from rfl,
        rowFun_scaleV, ← hu1, paramEquiv_coords]
    have h2 : rowFun g u w₂ = g ab.2 := by
      rw [show w₂ = scaleV (lCoord ab.2).1 (rep (vCoord ab.2)) from rfl,
        rowFun_scaleV, ← hu1, hu, paramEquiv_coords]
    rw [h1, h2]

lemma card_det2_ne_zero (v : P F) :
    ((Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0)).card : ℝ) =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  have hbij :
      (Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0)).card =
      (Finset.univ.erase v ×ˢ (Finset.univ : Finset Fˣ)).card := by
    refine Finset.card_bij
      (fun w hw =>
        let hne : w ≠ 0 := fun hz => (Finset.mem_filter.mp hw).2 (by rw [hz, det2_zero_left])
        vecEquiv.symm ⟨w, hne⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hne : w ≠ 0 := fun hz => hw (by rw [hz, det2_zero_left])
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hvEq
      have hback : scaleV (vecEquiv.symm ⟨w, hne⟩).2.1 (rep (vecEquiv.symm ⟨w, hne⟩).1) = w :=
        congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w, hne⟩)
      rw [← hback, hvEq, det2_scaleV_left, det2_self, mul_zero] at hw
      exact hw rfl
    · intro w₁ h1 w₂ h2 hEq
      have hne1 : w₁ ≠ 0 := fun hz => (Finset.mem_filter.mp h1).2 (by rw [hz, det2_zero_left])
      have hne2 : w₂ ≠ 0 := fun hz => (Finset.mem_filter.mp h2).2 (by rw [hz, det2_zero_left])
      exact congrArg Subtype.val (vecEquiv.symm.injective hEq)
    · intro pl hpl
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hpl
      refine ⟨scaleV pl.2.1 (rep pl.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, det2_scaleV_left]
        exact mul_ne_zero pl.2.ne_zero (det2_rep_ne_zero.mpr hpl)
      · exact vecEquiv.symm_apply_apply pl
  rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Finset.card_univ]
  have hP : Fintype.card (P F) - 1 = Fintype.card F := by simp [P]
  rw [hP, Nat.cast_mul, card_units_real]

lemma card_pairsB_real (X : MCone F) :
    ((pairsB X).card : ℝ) = (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  rcases paramEquiv.surjective X with ⟨⟨u, v, l⟩, rfl⟩
  have h := sumB_eq_vec_sum (fun _ : MCone F => (1 : ℝ)) u v l
  simp only [sumB, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  have hrow :
      ∑ w ∈ Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0),
        rowFun (fun _ : MCone F => (1 : ℝ)) u w *
        rowFun (fun _ : MCone F => (1 : ℝ)) u (scaleV l.1 (rep v) - w) =
      ((Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0)).card : ℝ) := by
    calc
      _ = ∑ w ∈ Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hw1 : w ≠ 0 := fun hz => hw (by rw [hz, det2_zero_left])
          have hw2 : scaleV l.1 (rep v) - w ≠ 0 := by
            intro hz
            have hdet : det2 (scaleV l.1 (rep v) - w) (rep v) = 0 := by rw [hz, det2_zero_left]
            simp only [det2_sub_left, det2_scaleV_left, det2_self, mul_zero, zero_sub, neg_eq_zero]
              at hdet
            exact hw hdet
          simp [rowFun, hw1, hw2]
      _ = _ := by simp
  rw [hrow, card_det2_ne_zero] at h
  exact h

lemma card_pairsD_real (X : MCone F) :
    ((pairsD X).card : ℝ) = (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  have h := sumD_eq_sumB_transp (fun _ : MCone F => (1 : ℝ)) X
  simp only [sumD, sumB, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h, card_pairsB_real]

lemma card_pairsGL_real (X : GL2 F) :
    ((pairsOf X.1).card : ℝ) = (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) := by
  have hbij :
      (pairsOf X.1).card =
      (Finset.univ.filter (fun vv : P F × P F => vv.1 ≠ vv.2)).card := by
    refine Finset.card_bij (fun ab _ => (vCoord ab.1, vCoord ab.2)) ?_ ?_ ?_
    · intro ab hab
      simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hdet : detM (ab.1.1 + ab.2.1) ≠ 0 := by rw [hab]; exact X.2
      exact ((detM_add_ne_zero_iff ab.1 ab.2).mp hdet).2
    · intro ab₁ h1 ab₂ h2 hvEq
      simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hv1 : vCoord ab₁.1 = vCoord ab₂.1 := (Prod.mk.inj hvEq).1
      have hv2 : vCoord ab₁.2 = vCoord ab₂.2 := (Prod.mk.inj hvEq).2
      have hne : vCoord ab₁.1 ≠ vCoord ab₁.2 :=
        ((detM_add_ne_zero_iff ab₁.1 ab₁.2).mp (by rw [h1]; exact X.2)).2
      have hδ : det2 (rep (vCoord ab₁.1)) (rep (vCoord ab₁.2)) ≠ 0 := det2_rep_ne_zero.mpr hne
      have hrec : ∀ ab : MCone F × MCone F,
          ab.1.1 + ab.2.1 = X.1 → vCoord ab.1 = vCoord ab₁.1 → vCoord ab.2 = vCoord ab₁.2 →
          scaleV (lCoord ab.1).1 (rep (uCoord ab.1)) =
            scaleV (det2 (rep (vCoord ab₁.1)) (rep (vCoord ab₁.2)))⁻¹
              (mulVec2 X.1 ((rep (vCoord ab₁.2)).2, -(rep (vCoord ab₁.2)).1)) := by
        intro ab hadd hva hvb
        have hmul := congrArg
          (fun M => mulVec2 M ((rep (vCoord ab₁.2)).2, -(rep (vCoord ab₁.2)).1)) hadd
        rw [mulVec2_add, mCone_val_eq_outer_left ab.1, mCone_val_eq_outer_left ab.2,
          hva, hvb, mulVec2_outer_perp, mulVec2_outer_perp, det2_self] at hmul
        have hzero : scaleV (0 : F) (scaleV (lCoord ab.2).1 (rep (uCoord ab.2))) = 0 := by
          simp [scaleV]
        rw [hzero, add_zero] at hmul
        have hinv := congrArg
          (scaleV (det2 (rep (vCoord ab₁.1)) (rep (vCoord ab₁.2)))⁻¹) hmul
        rw [scaleV_scaleV, inv_mul_cancel₀ hδ, scaleV_one] at hinv
        exact hinv
      have hw1 : scaleV (lCoord ab₁.1).1 (rep (uCoord ab₁.1)) =
          scaleV (lCoord ab₂.1).1 (rep (uCoord ab₂.1)) :=
        (hrec ab₁ h1 rfl rfl).trans (hrec ab₂ h2 hv1.symm hv2.symm).symm
      have hfst : ab₁.1 = ab₂.1 := by
        ext1
        rw [mCone_val_eq_outer_left ab₁.1, mCone_val_eq_outer_left ab₂.1, hw1, hv1]
      have hsnd : ab₁.2 = ab₂.2 := by
        ext1
        have hb1 : ab₁.2.1 = X.1 - ab₁.1.1 := eq_sub_of_add_eq' h1
        have hb2 : ab₂.2.1 = X.1 - ab₂.1.1 := eq_sub_of_add_eq' h2
        rw [hb1, hb2, hfst]
      exact Prod.ext hfst hsnd
    · intro vv hvv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvv
      have hδ1 : det2 (rep vv.1) (rep vv.2) ≠ 0 := det2_rep_ne_zero.mpr hvv
      have hδ2 : det2 (rep vv.2) (rep vv.1) ≠ 0 := det2_rep_ne_zero.mpr hvv.symm
      let w₁ := scaleV (det2 (rep vv.1) (rep vv.2))⁻¹
        (mulVec2 X.1 ((rep vv.2).2, -(rep vv.2).1))
      let w₂ := scaleV (det2 (rep vv.2) (rep vv.1))⁻¹
        (mulVec2 X.1 ((rep vv.1).2, -(rep vv.1).1))
      have hw1_ne : w₁ ≠ 0 := by
        intro h
        exact mulVec2_ne_zero_of_detM X.2 (perp_rep_ne_zero vv.2)
          ((scaleV_eq_zero (inv_ne_zero hδ1)).mp h)
      have hw2_ne : w₂ ≠ 0 := by
        intro h
        exact mulVec2_ne_zero_of_detM X.2 (perp_rep_ne_zero vv.1)
          ((scaleV_eq_zero (inv_ne_zero hδ2)).mp h)
      let A : MCone F := ⟨outer w₁ (rep vv.1), outer_vec_rep_mem_MCone hw1_ne vv.1⟩
      let B : MCone F := ⟨outer w₂ (rep vv.2), outer_vec_rep_mem_MCone hw2_ne vv.2⟩
      refine ⟨(A, B), ?_, ?_⟩
      · simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact gl2_decomp_add X.1 (rep vv.1) (rep vv.2) hδ1
      · have hA := outer_vec_rep_eq_param ⟨w₁, hw1_ne⟩ vv.1
        have hB := outer_vec_rep_eq_param ⟨w₂, hw2_ne⟩ vv.2
        exact Prod.ext (by rw [show A = _ from hA, vCoord_param])
          (by rw [show B = _ from hB, vCoord_param])
  rw [hbij]
  have hoff :
      (Finset.univ.filter (fun vv : P F × P F => vv.1 ≠ vv.2)).card =
      Fintype.card (P F) * Fintype.card (P F) - Fintype.card (P F) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (P F × P F))) (p := fun vv : P F × P F => vv.1 = vv.2)
    have hdiag : (Finset.univ.filter (fun vv : P F × P F => vv.1 = vv.2)).card =
        Fintype.card (P F) := by
      refine Finset.card_bij (fun vv _ => vv.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext h (ha.symm.trans (h.trans hb))
      · intro v _
        exact ⟨(v, v), by simp, rfl⟩
    simp only [Finset.card_univ, Fintype.card_prod, hdiag] at hsplit
    exact Nat.eq_sub_of_add_eq' hsplit
  rw [hoff]
  have hle : Fintype.card (P F) ≤ Fintype.card (P F) * Fintype.card (P F) :=
    Nat.le_mul_self _
  rw [Nat.cast_sub hle, Nat.cast_mul, card_P_real]
  ring

lemma mInputReal_const_one :
    mInputReal (fun _ : MCone F => (1 : ℝ)) =
      ((Fintype.card F : ℝ) + 1) ^ 2 * ((Fintype.card F : ℝ) - 1) := by
  simp only [mInputReal, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact card_MCone_real

lemma mConvReal_const_one (h3 : 3 ≤ Fintype.card F) :
    let q : ℝ := Fintype.card F
    mConvReal (fun _ : MCone F => (1 : ℝ)) =
      ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
        ((q + 1) ^ 2 * (q - 1))) *
      (((q + 1) ^ 2 * (q - 1)) ^ 2) := by
  intro q
  have hq3 : (3 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast h3
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  rw [mConvReal_split]
  have h0 : sumS (fun _ : MCone F => (1 : ℝ)) 0 = (q + 1) ^ 2 * (q - 1) := by
    rw [sumS_zero]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact card_MCone_real
  have h1 : ∀ X : MCone F, sumS (fun _ : MCone F => (1 : ℝ)) X.1 = 2 * q ^ 2 - q - 2 := by
    intro X
    rw [sumS_mCone_split]
    simp only [sumA, sumB, sumD, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [card_pairsA_real h3 X, card_pairsB_real X, card_pairsD_real X]
    ring
  have h2 : ∀ X : GL2 F, sumS (fun _ : MCone F => (1 : ℝ)) X.1 = q ^ 2 + q := by
    intro X
    simp only [sumS, mul_one, Finset.sum_const, nsmul_eq_mul]
    exact card_pairsGL_real X
  rw [h0]
  simp_rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_MCone_real, card_GL2_real]
  change ((q + 1) ^ 2 * (q - 1)) ^ 2 +
      (q + 1) ^ 2 * (q - 1) * (2 * q ^ 2 - q - 2) ^ 2 +
      (q ^ 4 - 1 - (q + 1) ^ 2 * (q - 1)) * (q ^ 2 + q) ^ 2 = _
  field_simp [hq1, hqm1]
  ring

-- Energies for the upper bound
noncomputable def Hval (g : MCone F → ℝ) (u v : P F) : ℝ :=
  ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 2

noncomputable def Rval (g : MCone F → ℝ) (u : P F) : ℝ :=
  ∑ v : P F, Hval g u v

noncomputable def Kval (g : MCone F → ℝ) (v : P F) : ℝ :=
  ∑ u : P F, Hval g u v

noncomputable def Eval (g : MCone F → ℝ) : ℝ :=
  ∑ u : P F, ∑ v : P F, Hval g u v

noncomputable def sHval (g : MCone F → ℝ) : ℝ :=
  ∑ u : P F, ∑ v : P F, Hval g u v ^ 2

noncomputable def sRval (g : MCone F → ℝ) : ℝ :=
  ∑ u : P F, Rval g u ^ 2

noncomputable def sKval (g : MCone F → ℝ) : ℝ :=
  ∑ v : P F, Kval g v ^ 2

lemma Eval_eq_mInputReal (g : MCone F → ℝ) : Eval g = mInputReal g := by
  unfold Eval Hval mInputReal
  rw [← Fintype.sum_equiv (paramEquiv (F := F))
    (fun x => g (paramEquiv x) ^ 2) (fun A => g A ^ 2) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

lemma sum_Rval_eq_Eval (g : MCone F → ℝ) : ∑ u : P F, Rval g u = Eval g := rfl

lemma sum_Kval_eq_Eval (g : MCone F → ℝ) : ∑ v : P F, Kval g v = Eval g := by
  unfold Kval Eval
  exact Finset.sum_comm

lemma Hval_transp (g : MCone F → ℝ) (u v : P F) :
    Hval (fun A => g (transpMCone A)) u v = Hval g v u := by
  unfold Hval
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [transpMCone_param]

lemma Rval_transp (g : MCone F → ℝ) (u : P F) :
    Rval (fun A => g (transpMCone A)) u = Kval g u := by
  unfold Rval Kval
  refine Finset.sum_congr rfl fun v _ => Hval_transp g u v

lemma sRval_transp (g : MCone F → ℝ) :
    sRval (fun A => g (transpMCone A)) = sKval g := by
  unfold sRval sKval
  refine Finset.sum_congr rfl fun u _ => by rw [Rval_transp]

lemma sHval_transp (g : MCone F → ℝ) :
    sHval (fun A => g (transpMCone A)) = sHval g := by
  unfold sHval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [Hval_transp]

lemma cs_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma cs_sR (g : MCone F → ℝ) :
    Eval g ^ 2 ≤ ((Fintype.card F : ℝ) + 1) * sRval g := by
  rw [← sum_Rval_eq_Eval]
  have h := cs_finset (Finset.univ : Finset (P F)) (Rval g)
  simpa [sRval, card_P_real] using h

lemma cs_sK (g : MCone F → ℝ) :
    Eval g ^ 2 ≤ ((Fintype.card F : ℝ) + 1) * sKval g := by
  rw [← sum_Kval_eq_Eval]
  have h := cs_finset (Finset.univ : Finset (P F)) (Kval g)
  simpa [sKval, card_P_real] using h

lemma cs_sH (g : MCone F → ℝ) :
    Eval g ^ 2 ≤ ((Fintype.card F : ℝ) + 1) ^ 2 * sHval g := by
  have h := cs_finset (Finset.univ : Finset (P F × P F)) (fun uv => Hval g uv.1 uv.2)
  have hcard : ((Finset.univ : Finset (P F × P F)).card : ℝ) = ((Fintype.card F : ℝ) + 1) ^ 2 := by
    simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, card_P_real, sq]
  rw [hcard] at h
  simpa [Eval, sHval, Fintype.sum_prod_type] using h

-- Union of pairsA over l : Fˣ for fixed (u, v)
lemma biUnion_pairsA_sum (u v : P F) (φ : MCone F × MCone F → ℝ) :
    ∑ l : Fˣ, ∑ ab ∈ pairsA (paramEquiv (u, v, l)), φ ab =
      ∑ l₁ : Fˣ, ∑ l₂ : Fˣ,
        if l₁.1 + l₂.1 ≠ 0 then φ (paramEquiv (u, v, l₁), paramEquiv (u, v, l₂)) else 0 := by
  rw [← Finset.sum_biUnion]
  · rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun ab _ => (lCoord ab.1, lCoord ab.2)) ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hab
      rcases hab with ⟨l, hl⟩
      rcases pairsA_coords hl with ⟨_, _, _, _, hadd⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      rw [hadd]
      exact l.ne_zero
    · intro ab₁ h1 ab₂ h2 hEq
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨l1, hl1⟩
      rcases h2 with ⟨l2, hl2⟩
      rcases pairsA_coords hl1 with ⟨hu11, hv11, hu12, hv12, _⟩
      rcases pairsA_coords hl2 with ⟨hu21, hv21, hu22, hv22, _⟩
      refine Prod.ext ?_ ?_
      · rw [← paramEquiv_coords ab₁.1, ← paramEquiv_coords ab₂.1, hu11, hu21, hv11, hv21,
          (Prod.mk.inj hEq).1]
      · rw [← paramEquiv_coords ab₁.2, ← paramEquiv_coords ab₂.2, hu12, hu22, hv12, hv22,
          (Prod.mk.inj hEq).2]
    · intro ll hll
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hll
      let l : Fˣ := Units.mk0 (ll.1.1 + ll.2.1) hll
      refine ⟨(paramEquiv (u, v, ll.1), paramEquiv (u, v, ll.2)), ?_, by simp⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨l, ?_⟩
      simp only [pairsA, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and,
        uCoord_param, vCoord_param, and_self, and_true]
      change scaleM ll.1.1 (outer (rep u) (rep v)) + scaleM ll.2.1 (outer (rep u) (rep v)) =
        scaleM (ll.1.1 + ll.2.1) (outer (rep u) (rep v))
      rw [scaleM_add]
    · intro ab hab
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hab
      rcases hab with ⟨l, hl⟩
      rcases pairsA_coords hl with ⟨hu1, hv1, hu2, hv2, _⟩
      change φ (ab.1, ab.2) = _
      conv_lhs => rw [← paramEquiv_coords ab.1, ← paramEquiv_coords ab.2, hu1, hv1, hu2, hv2]
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ab h1 h2
    rcases pairsA_coords h1 with ⟨_, _, _, _, ha1⟩
    rcases pairsA_coords h2 with ⟨_, _, _, _, ha2⟩
    apply hne
    exact Units.ext (ha1.symm.trans ha2)

lemma sum_l_ite_add_ne_zero (α : Fˣ → ℝ) :
    (∑ l₁ : Fˣ, ∑ l₂ : Fˣ, if l₁.1 + l₂.1 ≠ 0 then α l₁ * α l₂ else 0) =
      (∑ l : Fˣ, α l) ^ 2 - ∑ l : Fˣ, α l * α (-l) := by
  have hsplit :
      ∀ l₁ : Fˣ,
        (∑ l₂ : Fˣ, if l₁.1 + l₂.1 ≠ 0 then α l₁ * α l₂ else 0) + α l₁ * α (-l₁) =
        ∑ l₂ : Fˣ, α l₁ * α l₂ := by
    intro l₁
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun l₂ : Fˣ => l₁.1 + l₂.1 ≠ 0)) = Finset.univ.erase (-l₁) := by
      ext l₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Units.ext_iff, Units.val_neg]
      constructor
      · intro h heq
        apply h
        rw [heq, add_neg_cancel]
      · intro h hadd
        exact h (eq_neg_of_add_eq_zero_right hadd)
    rw [hfilt, Finset.sum_erase_add _ _ (Finset.mem_univ (-l₁))]
  have htot :
      (∑ l₁ : Fˣ, ∑ l₂ : Fˣ, if l₁.1 + l₂.1 ≠ 0 then α l₁ * α l₂ else 0) +
        (∑ l₁ : Fˣ, α l₁ * α (-l₁)) =
      ∑ l₁ : Fˣ, ∑ l₂ : Fˣ, α l₁ * α l₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l₁ _ => hsplit l₁
  have hsq : (∑ l₁ : Fˣ, ∑ l₂ : Fˣ, α l₁ * α l₂) = (∑ l : Fˣ, α l) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  linarith

lemma bound_sumA_sq (h3 : 3 ≤ Fintype.card F) (g : MCone F → ℝ)
    (heven : ∀ A, g (negMCone A) = g A) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumA g X ^ 2 ≤ ((q - 2) ^ 2 / (q - 1)) * sHval g := by
  intro q
  have hq3 : (3 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast h3
  have hqm1_pos : 0 < q - 1 := by linarith
  have hqm2_nn : 0 ≤ q - 2 := by linarith
  rw [← Fintype.sum_equiv (paramEquiv (F := F))
    (fun x => sumA g (paramEquiv x) ^ 2) (fun X => sumA g X ^ 2) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  unfold sHval
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hstep1 :
      ∑ l : Fˣ, sumA g (paramEquiv (u, v, l)) ^ 2 ≤
      (q - 2) * ∑ l : Fˣ, ∑ ab ∈ pairsA (paramEquiv (u, v, l)), (g ab.1 * g ab.2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcs := cs_finset (pairsA (paramEquiv (u, v, l))) (fun ab => g ab.1 * g ab.2)
    rw [card_pairsA_real h3] at hcs
    exact hcs
  have hstep2 :
      (∑ l : Fˣ, ∑ ab ∈ pairsA (paramEquiv (u, v, l)), (g ab.1 * g ab.2) ^ 2) =
      Hval g u v ^ 2 - ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4 := by
    rw [biUnion_pairsA_sum]
    have hm :
        (∑ l₁ : Fˣ, ∑ l₂ : Fˣ,
          if l₁.1 + l₂.1 ≠ 0 then (g (paramEquiv (u, v, l₁)) * g (paramEquiv (u, v, l₂))) ^ 2 else 0) =
        (∑ l₁ : Fˣ, ∑ l₂ : Fˣ,
          if l₁.1 + l₂.1 ≠ 0 then g (paramEquiv (u, v, l₁)) ^ 2 * g (paramEquiv (u, v, l₂)) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
      split_ifs <;> ring
    rw [hm, sum_l_ite_add_ne_zero (fun l => g (paramEquiv (u, v, l)) ^ 2)]
    unfold Hval
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : g (paramEquiv (u, v, -l)) = g (paramEquiv (u, v, l)) := by
      rw [← negMCone_param, heven]
    rw [he]
    ring
  have hstep3 :
      Hval g u v ^ 2 / (q - 1) ≤ ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4 := by
    have hcs := cs_finset (Finset.univ : Finset Fˣ) (fun l => g (paramEquiv (u, v, l)) ^ 2)
    simp only [Finset.card_univ, card_units_real] at hcs
    have hpow : ∑ l : Fˣ, (g (paramEquiv (u, v, l)) ^ 2) ^ 2 =
        ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4 := by
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hpow] at hcs
    change Hval g u v ^ 2 ≤ (q - 1) * ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4 at hcs
    rw [div_le_iff₀ hqm1_pos]
    linarith
  have hstep4 :
      (q - 2) * (Hval g u v ^ 2 - ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4) ≤
      ((q - 2) ^ 2 / (q - 1)) * Hval g u v ^ 2 := by
    have hsub : Hval g u v ^ 2 - ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4 ≤
        Hval g u v ^ 2 - Hval g u v ^ 2 / (q - 1) := by linarith
    have hmul : (q - 2) * (Hval g u v ^ 2 - ∑ l : Fˣ, g (paramEquiv (u, v, l)) ^ 4) ≤
        (q - 2) * (Hval g u v ^ 2 - Hval g u v ^ 2 / (q - 1)) :=
      mul_le_mul_of_nonneg_left hsub hqm2_nn
    have heq : (q - 2) * (Hval g u v ^ 2 - Hval g u v ^ 2 / (q - 1)) =
        ((q - 2) ^ 2 / (q - 1)) * Hval g u v ^ 2 := by
      field_simp [hqm1_pos.ne']
      ring
    linarith
  rw [hstep2] at hstep1
  linarith

lemma bound_sumA_ray (h3 : 3 ≤ Fintype.card F) (g : MCone F → ℝ)
    (heven : ∀ A, g (negMCone A) = g A) (u v : P F) :
    ∑ l : Fˣ, sumA g (paramEquiv (u, v, l)) ≤ ((Fintype.card F : ℝ) - 2) * Hval g u v := by
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast h3
  unfold sumA
  rw [biUnion_pairsA_sum, sum_l_ite_add_ne_zero (fun l => g (paramEquiv (u, v, l)))]
  have hcs := cs_finset (Finset.univ : Finset Fˣ) (fun l => g (paramEquiv (u, v, l)))
  simp only [Finset.card_univ, card_units_real] at hcs
  change (∑ l : Fˣ, g (paramEquiv (u, v, l))) ^ 2 ≤ ((Fintype.card F : ℝ) - 1) * Hval g u v at hcs
  have hev : ∑ l : Fˣ, g (paramEquiv (u, v, l)) * g (paramEquiv (u, v, -l)) = Hval g u v := by
    unfold Hval
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : g (paramEquiv (u, v, -l)) = g (paramEquiv (u, v, l)) := by
      rw [← negMCone_param, heven]
    rw [he, sq]
  rw [hev]
  linarith

lemma bound_sumB_pointwise (g : MCone F → ℝ) (u v : P F) (l : Fˣ) :
    sumB g (paramEquiv (u, v, l)) ≤ Rval g u - Hval g u v := by
  rw [sumB_eq_vec_sum]
  set S := Finset.univ.filter (fun w : Vec2 F => det2 w (rep v) ≠ 0)
  have hinv :
      ∑ w ∈ S, rowFun g u (scaleV l.1 (rep v) - w) ^ 2 = ∑ w ∈ S, rowFun g u w ^ 2 := by
    refine Finset.sum_bij (fun w _ => scaleV l.1 (rep v) - w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simp only [det2_sub_left, det2_scaleV_left, det2_self, mul_zero, zero_sub, neg_ne_zero]
      exact hw
    · intro w₁ _ w₂ _ h
      exact sub_right_inj.mp h
    · intro w hw
      refine ⟨scaleV l.1 (rep v) - w, ?_, sub_sub_cancel _ _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simp only [det2_sub_left, det2_scaleV_left, det2_self, mul_zero, zero_sub, neg_ne_zero]
      exact hw
  have hamgm :
      ∑ w ∈ S, rowFun g u w * rowFun g u (scaleV l.1 (rep v) - w) ≤
      ∑ w ∈ S, (rowFun g u w ^ 2 + rowFun g u (scaleV l.1 (rep v) - w) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    nlinarith [sq_nonneg (rowFun g u w - rowFun g u (scaleV l.1 (rep v) - w))]
  have hsum_eq :
      ∑ w ∈ S, rowFun g u w ^ 2 = Rval g u - Hval g u v := by
    have hbij :
        ∑ w ∈ S, rowFun g u w ^ 2 =
        ∑ pl ∈ (Finset.univ.erase v) ×ˢ (Finset.univ : Finset Fˣ),
          g (paramEquiv (u, pl.1, pl.2)) ^ 2 := by
      refine Finset.sum_bij
        (fun w hw =>
          let hne : w ≠ 0 := fun hz => (Finset.mem_filter.mp hw).2 (by rw [hz, det2_zero_left])
          vecEquiv.symm ⟨w, hne⟩) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hne : w ≠ 0 := fun hz => hw (by rw [hz, det2_zero_left])
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
        intro hvEq
        have hback : scaleV (vecEquiv.symm ⟨w, hne⟩).2.1 (rep (vecEquiv.symm ⟨w, hne⟩).1) = w :=
          congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w, hne⟩)
        rw [← hback, hvEq, det2_scaleV_left, det2_self, mul_zero] at hw
        exact hw rfl
      · intro w₁ h1 w₂ h2 hEq
        exact congrArg Subtype.val (vecEquiv.symm.injective hEq)
      · intro pl hpl
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hpl
        refine ⟨scaleV pl.2.1 (rep pl.1), ?_, vecEquiv.symm_apply_apply pl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, det2_scaleV_left]
        exact mul_ne_zero pl.2.ne_zero (det2_rep_ne_zero.mpr hpl)
      · intro w hw
        have hne : w ≠ 0 := fun hz => (Finset.mem_filter.mp hw).2 (by rw [hz, det2_zero_left])
        have hback : scaleV (vecEquiv.symm ⟨w, hne⟩).2.1 (rep (vecEquiv.symm ⟨w, hne⟩).1) = w :=
          congrArg Subtype.val (vecEquiv.apply_symm_apply ⟨w, hne⟩)
        conv_lhs => rw [← hback]
        rw [rowFun_scaleV]
    rw [hbij, Finset.sum_product]
    have hR : (∑ v' ∈ Finset.univ.erase v, Hval g u v') + Hval g u v = Rval g u :=
      Finset.sum_erase_add _ _ (Finset.mem_univ v)
    unfold Hval at hR ⊢
    linarith
  have hmid :
      (∑ w ∈ S, (rowFun g u w ^ 2 + rowFun g u (scaleV l.1 (rep v) - w) ^ 2) / 2) =
      ∑ w ∈ S, rowFun g u w ^ 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hinv]
    ring
  linarith

lemma bound_sumD_pointwise (g : MCone F → ℝ) (u v : P F) (l : Fˣ) :
    sumD g (paramEquiv (u, v, l)) ≤ Kval g v - Hval g u v := by
  rw [sumD_eq_sumB_transp, transpMCone_param]
  have h := bound_sumB_pointwise (fun A => g (transpMCone A)) v u l
  rw [Rval_transp, Hval_transp] at h
  exact h

lemma bound_sumB_sq (g : MCone F → ℝ) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumB g X ^ 2 ≤ q * (q - 1) * (sRval g - sHval g) := by
  intro q
  have h1 :
      ∑ X : MCone F, sumB g X ^ 2 ≤
      q * (q - 1) * ∑ X : MCone F, ∑ ab ∈ pairsB X, g ab.1 ^ 2 * g ab.2 ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have hcs := cs_finset (pairsB X) (fun ab => g ab.1 * g ab.2)
    rw [card_pairsB_real X] at hcs
    have hm : (∑ ab ∈ pairsB X, (g ab.1 * g ab.2) ^ 2) =
        ∑ ab ∈ pairsB X, g ab.1 ^ 2 * g ab.2 ^ 2 :=
      Finset.sum_congr rfl fun ab _ => by ring
    rw [hm] at hcs
    exact hcs
  have h2 :
      (∑ X : MCone F, ∑ ab ∈ pairsB X, g ab.1 ^ 2 * g ab.2 ^ 2) = sRval g - sHval g := by
    rw [← Finset.sum_biUnion]
    · have hunion :
          Finset.univ.biUnion (fun X : MCone F => pairsB X) =
          Finset.univ.filter (fun ab : MCone F × MCone F =>
            uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2) := by
        ext ab
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pairsB, pairsOf, Finset.mem_filter]
        constructor
        · rintro ⟨X, _, hu, hv⟩
          exact ⟨hu, hv⟩
        · rintro ⟨hu, hv⟩
          have hdet : detM (ab.1.1 + ab.2.1) = 0 := (detM_add_eq_zero_iff ab.1 ab.2).mpr (Or.inl hu)
          have hne : ab.1.1 + ab.2.1 ≠ 0 := by
            intro hz
            have h2eq : ab.2.1 = -ab.1.1 := eq_neg_of_add_eq_zero_right hz
            have hab2 : ab.2 = negMCone ab.1 := Subtype.ext h2eq
            have hvEq : vCoord ab.2 = vCoord ab.1 := by
              rw [hab2]
              conv_lhs => rw [← paramEquiv_coords ab.1, negMCone_param]
              simp
            exact hv hvEq.symm
          exact ⟨⟨ab.1.1 + ab.2.1, hne, hdet⟩, rfl, hu, hv⟩
      rw [hunion, Finset.sum_filter]
      rw [← Fintype.sum_equiv (paramEquiv.prodCongr paramEquiv)
        (fun xy => if xy.1.1 = xy.2.1 ∧ xy.1.2.1 ≠ xy.2.2.1 then
          g (paramEquiv xy.1) ^ 2 * g (paramEquiv xy.2) ^ 2 else 0)
        (fun ab => if uCoord ab.1 = uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2 then
          g ab.1 ^ 2 * g ab.2 ^ 2 else 0)
        (fun ⟨⟨u₁, v₁, l₁⟩, ⟨u₂, v₂, l₂⟩⟩ => by simp)]
      simp only [Fintype.sum_prod_type]
      have hinner :
          ∀ u₁ v₁ u₂ v₂ : P F,
            (∑ l₁ : Fˣ, ∑ l₂ : Fˣ,
              if u₁ = u₂ ∧ v₁ ≠ v₂ then
                g (paramEquiv (u₁, v₁, l₁)) ^ 2 * g (paramEquiv (u₂, v₂, l₂)) ^ 2
              else 0) =
            if u₁ = u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0 := by
        intro u₁ v₁ u₂ v₂
        split_ifs
        · unfold Hval
          rw [← Finset.sum_mul_sum]
        · simp
      have hreord :
          (∑ u₁ : P F, ∑ v₁ : P F, ∑ l₁ : Fˣ, ∑ u₂ : P F, ∑ v₂ : P F, ∑ l₂ : Fˣ,
            if u₁ = u₂ ∧ v₁ ≠ v₂ then
              g (paramEquiv (u₁, v₁, l₁)) ^ 2 * g (paramEquiv (u₂, v₂, l₂)) ^ 2
            else 0) =
          ∑ u₁ : P F, ∑ v₁ : P F, ∑ u₂ : P F, ∑ v₂ : P F,
            if u₁ = u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0 := by
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        exact hinner u₁ v₁ u₂ v₂
      rw [hreord]
      have hu2 :
          ∀ u₁ v₁ : P F,
            (∑ u₂ : P F, ∑ v₂ : P F,
              if u₁ = u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0) =
            Hval g u₁ v₁ * (Rval g u₁ - Hval g u₁ v₁) := by
        intro u₁ v₁
        have hstep :
            ∀ u₂ : P F,
              (∑ v₂ : P F, if u₁ = u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0) =
              if u₁ = u₂ then Hval g u₁ v₁ * (Rval g u₂ - Hval g u₂ v₁) else 0 := by
          intro u₂
          split_ifs with hu
          · subst hu
            simp only [true_and]
            have hadd :
                (∑ v₂ : P F, if v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₁ v₂ else 0) +
                  Hval g u₁ v₁ * Hval g u₁ v₁ =
                ∑ v₂ : P F, Hval g u₁ v₁ * Hval g u₁ v₂ := by
              rw [← Finset.sum_filter]
              have hf : Finset.univ.filter (fun v₂ : P F => v₁ ≠ v₂) = Finset.univ.erase v₁ := by
                ext v₂; simp [ne_comm]
              rw [hf, Finset.sum_erase_add _ _ (Finset.mem_univ v₁)]
            have hr : (∑ v₂ : P F, Hval g u₁ v₁ * Hval g u₁ v₂) = Hval g u₁ v₁ * Rval g u₁ := by
              rw [← Finset.mul_sum]; rfl
            linarith
          · simp [hu]
        simp_rw [hstep]
        simp
      simp_rw [hu2]
      unfold sRval sHval
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      have hsub :
          (∑ v₁ : P F, Hval g u₁ v₁ * (Rval g u₁ - Hval g u₁ v₁)) =
          (∑ v₁ : P F, Hval g u₁ v₁ * Rval g u₁) - ∑ v₁ : P F, Hval g u₁ v₁ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v₁ _ => by ring
      rw [hsub, ← Finset.sum_mul]
      change Rval g u₁ * Rval g u₁ - _ = _
      ring
    · intro X _ Y _ hXY
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [pairsB, pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hXY (Subtype.ext (h1.1.symm.trans h2.1))
  rw [h2] at h1
  exact h1

lemma bound_sumD_sq (g : MCone F → ℝ) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumD g X ^ 2 ≤ q * (q - 1) * (sKval g - sHval g) := by
  intro q
  have htr : ∑ X : MCone F, sumD g X ^ 2 =
      ∑ X : MCone F, sumB (fun A => g (transpMCone A)) X ^ 2 := by
    let e : MCone F ≃ MCone F :=
      ⟨transpMCone, transpMCone, transpMCone_invol, transpMCone_invol⟩
    exact Fintype.sum_equiv e
      (fun X => sumD g X ^ 2)
      (fun X => sumB (fun A => g (transpMCone A)) X ^ 2)
      (fun X => by rw [sumD_eq_sumB_transp]; rfl)
  rw [htr]
  have h := bound_sumB_sq (fun A => g (transpMCone A))
  rw [sRval_transp, sHval_transp] at h
  exact h

lemma Hval_nonneg (g : MCone F → ℝ) (u v : P F) : 0 ≤ Hval g u v := by
  unfold Hval
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Rval_sub_Hval_nonneg (g : MCone F → ℝ) (u v : P F) : 0 ≤ Rval g u - Hval g u v := by
  have h : (∑ v' ∈ Finset.univ.erase v, Hval g u v') + Hval g u v = Rval g u :=
    Finset.sum_erase_add _ _ (Finset.mem_univ v)
  have hnn : 0 ≤ ∑ v' ∈ Finset.univ.erase v, Hval g u v' :=
    Finset.sum_nonneg fun v' _ => Hval_nonneg g u v'
  linarith

lemma Kval_sub_Hval_nonneg (g : MCone F → ℝ) (u v : P F) : 0 ≤ Kval g v - Hval g u v := by
  have h := Rval_sub_Hval_nonneg (fun A => g (transpMCone A)) v u
  rw [Rval_transp, Hval_transp] at h
  exact h

lemma sumA_nonneg {g : MCone F → ℝ} (hg : ∀ A, 0 ≤ g A) (X : MCone F) : 0 ≤ sumA g X :=
  Finset.sum_nonneg fun ab _ => mul_nonneg (hg ab.1) (hg ab.2)

lemma sumB_nonneg {g : MCone F → ℝ} (hg : ∀ A, 0 ≤ g A) (X : MCone F) : 0 ≤ sumB g X :=
  Finset.sum_nonneg fun ab _ => mul_nonneg (hg ab.1) (hg ab.2)

lemma sumD_nonneg {g : MCone F → ℝ} (hg : ∀ A, 0 ≤ g A) (X : MCone F) : 0 ≤ sumD g X :=
  Finset.sum_nonneg fun ab _ => mul_nonneg (hg ab.1) (hg ab.2)

lemma bound_T_AB (h3 : 3 ≤ Fintype.card F) {g : MCone F → ℝ}
    (hg : ∀ A, 0 ≤ g A) (heven : ∀ A, g (negMCone A) = g A) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumA g X * sumB g X ≤ (q - 2) * (sRval g - sHval g) := by
  intro q
  rw [← Fintype.sum_equiv (paramEquiv (F := F))
    (fun x => sumA g (paramEquiv x) * sumB g (paramEquiv x))
    (fun X => sumA g X * sumB g X) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hle :
      ∑ u : P F, ∑ v : P F, ∑ l : Fˣ, sumA g (paramEquiv (u, v, l)) * sumB g (paramEquiv (u, v, l)) ≤
      ∑ u : P F, ∑ v : P F, (q - 2) * Hval g u v * (Rval g u - Hval g u v) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    calc
      ∑ l : Fˣ, sumA g (paramEquiv (u, v, l)) * sumB g (paramEquiv (u, v, l))
          ≤ ∑ l : Fˣ, sumA g (paramEquiv (u, v, l)) * (Rval g u - Hval g u v) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (bound_sumB_pointwise g u v l) (sumA_nonneg hg _)
      _ = (∑ l : Fˣ, sumA g (paramEquiv (u, v, l))) * (Rval g u - Hval g u v) := by
            rw [← Finset.sum_mul]
      _ ≤ ((q - 2) * Hval g u v) * (Rval g u - Hval g u v) :=
            mul_le_mul_of_nonneg_right (bound_sumA_ray h3 g heven u v) (Rval_sub_Hval_nonneg g u v)
  have heq :
      (∑ u : P F, ∑ v : P F, (q - 2) * Hval g u v * (Rval g u - Hval g u v)) =
      (q - 2) * (sRval g - sHval g) := by
    unfold sRval sHval
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : (∑ v : P F, (q - 2) * Hval g u v * (Rval g u - Hval g u v)) =
        (q - 2) * ((∑ v : P F, Hval g u v * Rval g u) - ∑ v : P F, Hval g u v ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, ← Finset.sum_mul]
    change (q - 2) * (Rval g u * Rval g u - _) = _
    ring
  linarith

lemma bound_T_AD (h3 : 3 ≤ Fintype.card F) {g : MCone F → ℝ}
    (hg : ∀ A, 0 ≤ g A) (heven : ∀ A, g (negMCone A) = g A) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumA g X * sumD g X ≤ (q - 2) * (sKval g - sHval g) := by
  intro q
  have htr : ∑ X : MCone F, sumA g X * sumD g X =
      ∑ X : MCone F, sumA (fun A => g (transpMCone A)) X * sumB (fun A => g (transpMCone A)) X := by
    let e : MCone F ≃ MCone F :=
      ⟨transpMCone, transpMCone, transpMCone_invol, transpMCone_invol⟩
    exact Fintype.sum_equiv e
      (fun X => sumA g X * sumD g X)
      (fun X => sumA (fun A => g (transpMCone A)) X * sumB (fun A => g (transpMCone A)) X)
      (fun X => by rw [sumA_eq_sumA_transp, sumD_eq_sumB_transp]; rfl)
  rw [htr]
  have hev' : ∀ A : MCone F, g (transpMCone (negMCone A)) = g (transpMCone A) := by
    intro A
    have hcomm : transpMCone (negMCone A) = negMCone (transpMCone A) := by
      ext1
      rcases A.1 with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rfl
    rw [hcomm, heven]
  have h := bound_T_AB h3 (fun A => hg (transpMCone A)) hev'
  rw [sRval_transp, sHval_transp] at h
  exact h

lemma sum_RK_sub_H (g : MCone F → ℝ) :
    (∑ u : P F, ∑ v : P F, (Rval g u - Hval g u v) * (Kval g v - Hval g u v)) =
      Eval g ^ 2 - sRval g - sKval g + sHval g := by
  have hexp :
      ∀ u v : P F,
        (Rval g u - Hval g u v) * (Kval g v - Hval g u v) =
        Rval g u * Kval g v - Rval g u * Hval g u v - Kval g v * Hval g u v + Hval g u v ^ 2 := by
    intro u v; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ u : P F, ∑ v : P F, Rval g u * Kval g v) = Eval g ^ 2 := by
    rw [← Finset.sum_mul_sum, sum_Rval_eq_Eval, sum_Kval_eq_Eval, sq]
  have h2 : (∑ u : P F, ∑ v : P F, Rval g u * Hval g u v) = sRval g := by
    unfold sRval
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    change Rval g u * Rval g u = Rval g u ^ 2
    ring
  have h3 : (∑ u : P F, ∑ v : P F, Kval g v * Hval g u v) = sKval g := by
    rw [Finset.sum_comm]
    unfold sKval
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    change Kval g v * Kval g v = Kval g v ^ 2
    ring
  rw [h1, h2, h3]
  rfl

lemma bound_T_BD_1 {g : MCone F → ℝ} (hg : ∀ A, 0 ≤ g A) :
    let q : ℝ := Fintype.card F
    ∑ X : MCone F, sumB g X * sumD g X ≤
      (q - 1) * (Eval g ^ 2 - sRval g - sKval g + sHval g) := by
  intro q
  rw [← Fintype.sum_equiv (paramEquiv (F := F))
    (fun x => sumB g (paramEquiv x) * sumD g (paramEquiv x))
    (fun X => sumB g X * sumD g X) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  calc
    ∑ u : P F, ∑ v : P F, ∑ l : Fˣ, sumB g (paramEquiv (u, v, l)) * sumD g (paramEquiv (u, v, l))
        ≤ ∑ u : P F, ∑ v : P F, ∑ _l : Fˣ, (Rval g u - Hval g u v) * (Kval g v - Hval g u v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun l _ =>
            mul_le_mul (bound_sumB_pointwise g u v l) (bound_sumD_pointwise g u v l)
              (sumD_nonneg hg _) (Rval_sub_Hval_nonneg g u v)
    _ = ∑ u : P F, ∑ v : P F, (q - 1) * ((Rval g u - Hval g u v) * (Kval g v - Hval g u v)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_real]
          rfl
    _ = (q - 1) * (Eval g ^ 2 - sRval g - sKval g + sHval g) := by
          rw [← sum_RK_sub_H, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]

lemma bound_T_BD_2 (g : MCone F → ℝ) :
    let q : ℝ := Fintype.card F
    2 * (∑ X : MCone F, sumB g X * sumD g X) ≤
      q * (q - 1) * (sRval g + sKval g - 2 * sHval g) := by
  intro q
  have h1 :
      2 * (∑ X : MCone F, sumB g X * sumD g X) ≤
      (∑ X : MCone F, sumB g X ^ 2) + (∑ X : MCone F, sumD g X ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    nlinarith [sq_nonneg (sumB g X - sumD g X)]
  have hB := bound_sumB_sq g
  have hD := bound_sumD_sq g
  linarith

lemma bound_E2 (g : MCone F → ℝ) :
    let q : ℝ := Fintype.card F
    ∑ X : GL2 F, sumS g X.1 ^ 2 ≤
      (q ^ 2 + q) * (Eval g ^ 2 - sRval g - sKval g + sHval g) := by
  intro q
  have h1 :
      ∑ X : GL2 F, sumS g X.1 ^ 2 ≤
      (q ^ 2 + q) * ∑ X : GL2 F, ∑ ab ∈ pairsOf X.1, g ab.1 ^ 2 * g ab.2 ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have hcs := cs_finset (pairsOf X.1) (fun ab => g ab.1 * g ab.2)
    rw [card_pairsGL_real X] at hcs
    have hm : (∑ ab ∈ pairsOf X.1, (g ab.1 * g ab.2) ^ 2) =
        ∑ ab ∈ pairsOf X.1, g ab.1 ^ 2 * g ab.2 ^ 2 :=
      Finset.sum_congr rfl fun ab _ => by ring
    rw [hm] at hcs
    exact hcs
  have h2 :
      (∑ X : GL2 F, ∑ ab ∈ pairsOf X.1, g ab.1 ^ 2 * g ab.2 ^ 2) =
      Eval g ^ 2 - sRval g - sKval g + sHval g := by
    rw [← Finset.sum_biUnion]
    · have hunion :
          Finset.univ.biUnion (fun X : GL2 F => pairsOf X.1) =
          Finset.univ.filter (fun ab : MCone F × MCone F =>
            uCoord ab.1 ≠ uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2) := by
        ext ab
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pairsOf, Finset.mem_filter]
        constructor
        · rintro ⟨X, hadd⟩
          have hdet : detM (ab.1.1 + ab.2.1) ≠ 0 := by rw [hadd]; exact X.2
          exact (detM_add_ne_zero_iff ab.1 ab.2).mp hdet
        · intro huv
          have hdet : detM (ab.1.1 + ab.2.1) ≠ 0 := (detM_add_ne_zero_iff ab.1 ab.2).mpr huv
          exact ⟨⟨ab.1.1 + ab.2.1, hdet⟩, rfl⟩
      rw [hunion, Finset.sum_filter]
      rw [← Fintype.sum_equiv (paramEquiv.prodCongr paramEquiv)
        (fun xy => if xy.1.1 ≠ xy.2.1 ∧ xy.1.2.1 ≠ xy.2.2.1 then
          g (paramEquiv xy.1) ^ 2 * g (paramEquiv xy.2) ^ 2 else 0)
        (fun ab => if uCoord ab.1 ≠ uCoord ab.2 ∧ vCoord ab.1 ≠ vCoord ab.2 then
          g ab.1 ^ 2 * g ab.2 ^ 2 else 0)
        (fun ⟨⟨u₁, v₁, l₁⟩, ⟨u₂, v₂, l₂⟩⟩ => by simp)]
      simp only [Fintype.sum_prod_type]
      have hinner :
          ∀ u₁ v₁ u₂ v₂ : P F,
            (∑ l₁ : Fˣ, ∑ l₂ : Fˣ,
              if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then
                g (paramEquiv (u₁, v₁, l₁)) ^ 2 * g (paramEquiv (u₂, v₂, l₂)) ^ 2
              else 0) =
            if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0 := by
        intro u₁ v₁ u₂ v₂
        split_ifs
        · unfold Hval
          rw [← Finset.sum_mul_sum]
        · simp
      have hreord :
          (∑ u₁ : P F, ∑ v₁ : P F, ∑ l₁ : Fˣ, ∑ u₂ : P F, ∑ v₂ : P F, ∑ l₂ : Fˣ,
            if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then
              g (paramEquiv (u₁, v₁, l₁)) ^ 2 * g (paramEquiv (u₂, v₂, l₂)) ^ 2
            else 0) =
          ∑ u₁ : P F, ∑ v₁ : P F, ∑ u₂ : P F, ∑ v₂ : P F,
            if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0 := by
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        exact hinner u₁ v₁ u₂ v₂
      rw [hreord]
      have hu2v2 :
          ∀ u₁ v₁ : P F,
            (∑ u₂ : P F, ∑ v₂ : P F,
              if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0) =
            Hval g u₁ v₁ * (Eval g - Rval g u₁ - Kval g v₁ + Hval g u₁ v₁) := by
        intro u₁ v₁
        have hv2 :
            ∀ u₂ : P F,
              (∑ v₂ : P F, if u₁ ≠ u₂ ∧ v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0) =
              if u₁ ≠ u₂ then Hval g u₁ v₁ * (Rval g u₂ - Hval g u₂ v₁) else 0 := by
          intro u₂
          split_ifs with hu
          · have hcond : ∀ v₂ : P F, (u₁ ≠ u₂ ∧ v₁ ≠ v₂) ↔ v₁ ≠ v₂ := fun _ => and_iff_right hu
            simp_rw [hcond]
            have hadd :
                (∑ v₂ : P F, if v₁ ≠ v₂ then Hval g u₁ v₁ * Hval g u₂ v₂ else 0) +
                  Hval g u₁ v₁ * Hval g u₂ v₁ =
                ∑ v₂ : P F, Hval g u₁ v₁ * Hval g u₂ v₂ := by
              rw [← Finset.sum_filter]
              have hf : Finset.univ.filter (fun v₂ : P F => v₁ ≠ v₂) = Finset.univ.erase v₁ := by
                ext v₂; simp [ne_comm]
              rw [hf, Finset.sum_erase_add _ _ (Finset.mem_univ v₁)]
            have hr : (∑ v₂ : P F, Hval g u₁ v₁ * Hval g u₂ v₂) = Hval g u₁ v₁ * Rval g u₂ := by
              rw [← Finset.mul_sum]; rfl
            linarith
          · simp [hu]
        simp_rw [hv2]
        have hu2 :
            (∑ u₂ : P F, if u₁ ≠ u₂ then Hval g u₁ v₁ * (Rval g u₂ - Hval g u₂ v₁) else 0) +
              Hval g u₁ v₁ * (Rval g u₁ - Hval g u₁ v₁) =
            ∑ u₂ : P F, Hval g u₁ v₁ * (Rval g u₂ - Hval g u₂ v₁) := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun u₂ : P F => u₁ ≠ u₂) = Finset.univ.erase u₁ := by
            ext u₂; simp [ne_comm]
          rw [hf, Finset.sum_erase_add _ _ (Finset.mem_univ u₁)]
        have htot :
            (∑ u₂ : P F, Hval g u₁ v₁ * (Rval g u₂ - Hval g u₂ v₁)) =
            Hval g u₁ v₁ * (Eval g - Kval g v₁) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_Rval_eq_Eval]
          rfl
        linarith
      simp_rw [hu2v2]
      have hexp :
          ∀ u₁ v₁ : P F,
            Hval g u₁ v₁ * (Eval g - Rval g u₁ - Kval g v₁ + Hval g u₁ v₁) =
            Hval g u₁ v₁ * Eval g - Hval g u₁ v₁ * Rval g u₁ -
              Hval g u₁ v₁ * Kval g v₁ + Hval g u₁ v₁ ^ 2 := by
        intro u₁ v₁; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ha : (∑ u₁ : P F, ∑ v₁ : P F, Hval g u₁ v₁ * Eval g) = Eval g ^ 2 := by
        simp_rw [← Finset.sum_mul]
        change Eval g * Eval g = Eval g ^ 2
        ring
      have hb : (∑ u₁ : P F, ∑ v₁ : P F, Hval g u₁ v₁ * Rval g u₁) = sRval g := by
        unfold sRval
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [← Finset.sum_mul]
        change Rval g u₁ * Rval g u₁ = Rval g u₁ ^ 2
        ring
      have hc : (∑ u₁ : P F, ∑ v₁ : P F, Hval g u₁ v₁ * Kval g v₁) = sKval g := by
        rw [Finset.sum_comm]
        unfold sKval
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [← Finset.sum_mul]
        change Kval g v₁ * Kval g v₁ = Kval g v₁ ^ 2
        ring
      rw [ha, hb, hc]
      rfl
    · intro X _ Y _ hXY
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hXY (Subtype.ext (h1.symm.trans h2))
  rw [h2] at h1
  exact h1

lemma mConvReal_le_sharpBound (h3 : 3 ≤ Fintype.card F) {g : MCone F → ℝ}
    (hg : ∀ A, 0 ≤ g A) (heven : ∀ A, g (negMCone A) = g A) :
    let q : ℝ := Fintype.card F
    mConvReal g ≤
      ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
        ((q + 1) ^ 2 * (q - 1))) * (mInputReal g) ^ 2 := by
  intro q
  have hq3 : (3 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast h3
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hqp1_pos : 0 < q + 1 := by linarith
  rw [← Eval_eq_mInputReal g, mConvReal_split g]
  have hE0 : sumS g 0 ^ 2 = Eval g ^ 2 := by
    rw [sumS_zero, Eval_eq_mInputReal]
    unfold mInputReal
    congr 1
    refine Finset.sum_congr rfl fun A _ => by rw [heven A, sq]
  have hE1_expand :
      ∑ X : MCone F, sumS g X.1 ^ 2 =
      (∑ X : MCone F, sumA g X ^ 2) +
      (∑ X : MCone F, sumB g X ^ 2) +
      (∑ X : MCone F, sumD g X ^ 2) +
      2 * (∑ X : MCone F, sumA g X * sumB g X) +
      2 * (∑ X : MCone F, sumA g X * sumD g X) +
      2 * (∑ X : MCone F, sumB g X * sumD g X) := by
    have hpt : ∀ X : MCone F,
        sumS g X.1 ^ 2 =
        sumA g X ^ 2 + sumB g X ^ 2 + sumD g X ^ 2 +
        2 * (sumA g X * sumB g X) + 2 * (sumA g X * sumD g X) + 2 * (sumB g X * sumD g X) := by
      intro X
      rw [sumS_mCone_split]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA2 := bound_sumA_sq h3 g heven
  have hB2 := bound_sumB_sq g
  have hD2 := bound_sumD_sq g
  have hAB := bound_T_AB h3 hg heven
  have hAD := bound_T_AD h3 hg heven
  have hBD1 := bound_T_BD_1 hg
  have hBD2 := bound_T_BD_2 g
  have hBD_comb :
      2 * (∑ X : MCone F, sumB g X * sumD g X) ≤
      (2 * (q - 1) ^ 2 / q) * (Eval g ^ 2 - sRval g - sKval g + sHval g) +
      (q - 1) * (sRval g + sKval g - 2 * sHval g) := by
    have w1 : 0 ≤ (q - 1) / q := by positivity
    have w2 : 0 ≤ 1 / q := by positivity
    have m1 := mul_le_mul_of_nonneg_left (show 2 * ∑ X : MCone F, sumB g X * sumD g X ≤
        2 * ((q - 1) * (Eval g ^ 2 - sRval g - sKval g + sHval g)) by linarith) w1
    have m2 := mul_le_mul_of_nonneg_left hBD2 w2
    have hsum_lhs :
        ((q - 1) / q) * (2 * ∑ X : MCone F, sumB g X * sumD g X) +
          (1 / q) * (2 * ∑ X : MCone F, sumB g X * sumD g X) =
        2 * ∑ X : MCone F, sumB g X * sumD g X := by
      field_simp [hq_pos.ne']
      ring
    have hsum_rhs :
        ((q - 1) / q) * (2 * ((q - 1) * (Eval g ^ 2 - sRval g - sKval g + sHval g))) +
          (1 / q) * (q * (q - 1) * (sRval g + sKval g - 2 * sHval g)) =
        (2 * (q - 1) ^ 2 / q) * (Eval g ^ 2 - sRval g - sKval g + sHval g) +
          (q - 1) * (sRval g + sKval g - 2 * sHval g) := by
      field_simp [hq_pos.ne']
    linarith
  have hE2 := bound_E2 g
  have hcsR : Eval g ^ 2 / (q + 1) ≤ sRval g := by
    rw [div_le_iff₀ hqp1_pos]
    have := cs_sR g
    linarith
  have hcsK : Eval g ^ 2 / (q + 1) ≤ sKval g := by
    rw [div_le_iff₀ hqp1_pos]
    have := cs_sK g
    linarith
  have hcsH : Eval g ^ 2 / (q + 1) ^ 2 ≤ sHval g := by
    rw [div_le_iff₀ (sq_pos_of_pos hqp1_pos)]
    have := cs_sH g
    linarith
  have hcRK_pos : 0 ≤ (q ^ 2 + q + 2) / q := by positivity
  have hcH_pos : 0 ≤ (q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1)) := by
    have hnum : 0 ≤ q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2 := by
      have : q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2 =
          (q - 3) ^ 4 + 11 * (q - 3) ^ 3 + 42 * (q - 3) ^ 2 + 63 * (q - 3) + 29 := by ring
      rw [this]
      have hqm3 : 0 ≤ q - 3 := by linarith
      positivity
    exact div_nonneg hnum (mul_nonneg hq_pos.le hqm1_pos.le)
  have hcomb :
      sumS g 0 ^ 2 + (∑ X : MCone F, sumS g X.1 ^ 2) + (∑ X : GL2 F, sumS g X.1 ^ 2) ≤
      (1 + 2 * (q - 1) ^ 2 / q + (q ^ 2 + q)) * Eval g ^ 2 -
      ((q ^ 2 + q + 2) / q) * (sRval g + sKval g) -
      ((q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1))) * sHval g := by
    have hlin :
        Eval g ^ 2 +
        (((q - 2) ^ 2 / (q - 1)) * sHval g +
         q * (q - 1) * (sRval g - sHval g) +
         q * (q - 1) * (sKval g - sHval g) +
         2 * ((q - 2) * (sRval g - sHval g)) +
         2 * ((q - 2) * (sKval g - sHval g)) +
         ((2 * (q - 1) ^ 2 / q) * (Eval g ^ 2 - sRval g - sKval g + sHval g) +
          (q - 1) * (sRval g + sKval g - 2 * sHval g))) +
        (q ^ 2 + q) * (Eval g ^ 2 - sRval g - sKval g + sHval g) =
        (1 + 2 * (q - 1) ^ 2 / q + (q ^ 2 + q)) * Eval g ^ 2 -
        ((q ^ 2 + q + 2) / q) * (sRval g + sKval g) -
        ((q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1))) * sHval g := by
      field_simp [hq_pos.ne', hqm1_pos.ne']
      ring
    rw [hE0, hE1_expand]
    linarith
  have hstepRK :
      ((q ^ 2 + q + 2) / q) * (2 * (Eval g ^ 2 / (q + 1))) ≤
      ((q ^ 2 + q + 2) / q) * (sRval g + sKval g) :=
    mul_le_mul_of_nonneg_left (by linarith) hcRK_pos
  have hstepH :
      ((q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1))) * (Eval g ^ 2 / (q + 1) ^ 2) ≤
      ((q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1))) * sHval g :=
    mul_le_mul_of_nonneg_left hcsH hcH_pos
  have hfinal_eq :
      (1 + 2 * (q - 1) ^ 2 / q + (q ^ 2 + q)) * Eval g ^ 2 -
      ((q ^ 2 + q + 2) / q) * (2 * (Eval g ^ 2 / (q + 1))) -
      ((q ^ 4 - q ^ 3 - 3 * q ^ 2 + 2) / (q * (q - 1))) * (Eval g ^ 2 / (q + 1) ^ 2) =
      ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
        ((q + 1) ^ 2 * (q - 1))) * Eval g ^ 2 := by
    field_simp [hq_pos.ne', hqm1_pos.ne', hqp1_pos.ne']
    ring
  linarith

end DecompositionAndBounds

end OMA.P2509_05600

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_05600.main := by
  intro F _ _ hodd
  dsimp only
  set q : ℝ := (Fintype.card F : ℝ)
  have h3 : 3 ≤ Fintype.card F := OMA.P2509_05600.three_le_card_of_odd hodd
  have h2 : (2 : F) ≠ 0 := OMA.P2509_05600.two_ne_zero_of_odd hodd
  refine ⟨?_, ?_⟩
  · intro f
    let g0 : OMA.P2509_05600.MCone F → ℝ :=
      fun A => ‖f ((OMA.P2509_05600.coneEquivMCone h2).symm A)‖
    let g := OMA.P2509_05600.sharp g0
    calc
      OMA.S_arxiv_2509_05600.convolutionEnergy F f
          ≤ OMA.P2509_05600.mConvReal g0 :=
            OMA.P2509_05600.convolutionEnergy_le_mConvReal h2 f
      _ ≤ OMA.P2509_05600.mConvReal g :=
            OMA.P2509_05600.mConvReal_le_sharp g0
      _ ≤ ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
            ((q + 1) ^ 2 * (q - 1))) * (OMA.P2509_05600.mInputReal g) ^ 2 :=
            OMA.P2509_05600.mConvReal_le_sharpBound h3
              (OMA.P2509_05600.sharp_nonneg g0) (OMA.P2509_05600.sharp_even g0)
      _ = ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
            ((q + 1) ^ 2 * (q - 1))) * (OMA.S_arxiv_2509_05600.inputEnergy F f) ^ 2 := by
            rw [OMA.P2509_05600.mInputReal_sharp g0,
              ← OMA.P2509_05600.inputEnergy_eq_mInputReal h2 f]
  · intro C hC
    have h1 := hC (fun _ : OMA.S_arxiv_2509_05600.Cone F => (1 : ℂ))
    have hconv : OMA.S_arxiv_2509_05600.convolutionEnergy F (fun _ => (1 : ℂ)) =
        ((q ^ 5 + 4 * q ^ 4 - 4 * q ^ 3 - 6 * q ^ 2 + 3 * q + 3) /
          ((q + 1) ^ 2 * (q - 1))) * (((q + 1) ^ 2 * (q - 1)) ^ 2) := by
      rw [OMA.P2509_05600.convolutionEnergy_const_one h2]
      exact OMA.P2509_05600.mConvReal_const_one h3
    have hin : OMA.S_arxiv_2509_05600.inputEnergy F (fun _ => (1 : ℂ)) =
        (q + 1) ^ 2 * (q - 1) := by
      rw [OMA.P2509_05600.inputEnergy_eq_mInputReal h2]
      simpa using OMA.P2509_05600.mInputReal_const_one (F := F)
    rw [hconv, hin] at h1
    have hq3 : (3 : ℝ) ≤ q := by
      dsimp [q]
      exact_mod_cast h3
    have hqp1 : 0 < q + 1 := by linarith
    have hqm1 : 0 < q - 1 := by linarith
    have hNpos : 0 < ((q + 1) ^ 2 * (q - 1)) ^ 2 := by positivity
    exact le_of_mul_le_mul_right h1 hNpos

