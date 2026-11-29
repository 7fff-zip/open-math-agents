import OMAStatements.S_oeis_a371195


namespace A371195Aux

variable {F : Type} [Field F]

/-- The singular point conditions at p: both partial derivatives and the equation vanish. -/
def Sing (W : WeierstrassCurve F) (p : F × F) : Prop :=
  2 * p.2 + W.a₁ * p.1 + W.a₃ = 0 ∧
  W.a₁ * p.2 - (3 * p.1 ^ 2 + 2 * W.a₂ * p.1 + W.a₄) = 0 ∧
  p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 - (p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆) = 0

def mkW (z : (F × F) × (F × F)) : WeierstrassCurve F :=
  ⟨z.2.1, z.2.2, -(2 * z.1.2 + z.2.1 * z.1.1),
    z.2.1 * z.1.2 - (3 * z.1.1 ^ 2 + 2 * z.2.2 * z.1.1),
    z.1.2 ^ 2 + z.2.1 * z.1.1 * z.1.2 + (-(2 * z.1.2 + z.2.1 * z.1.1)) * z.1.2 -
      (z.1.1 ^ 3 + z.2.2 * z.1.1 ^ 2 + (z.2.1 * z.1.2 - (3 * z.1.1 ^ 2 + 2 * z.2.2 * z.1.1)) * z.1.1)⟩

lemma mkW_sing (z : (F × F) × (F × F)) : Sing (mkW z) z.1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mkW] <;> ring

lemma eq_mkW {W : WeierstrassCurve F} {p : F × F} (h : Sing W p) : W = mkW (p, (W.a₁, W.a₂)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3, a4, a6⟩ := W
  obtain ⟨x, y⟩ := p
  simp only at h1 h2 h3
  simp only [mkW, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨by linear_combination h1, by linear_combination (-1) * h2, ?_⟩
  linear_combination y * h1 + x * h2 - h3

lemma mkW_Δ (z : (F × F) × (F × F)) : (mkW z).Δ = 0 := by
  simp only [mkW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma sing_unique {W : WeierstrassCurve F} {p q : F × F} (hp : Sing W p) (hq : Sing W q) :
    p = q := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨k1, k2, k3⟩ := hq
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only at h1 h2 h3 k1 k2 k3
  have hu : (x' - x) ^ 3 = 0 := by
    linear_combination (-(y' - y)) * k1 - (x' - x) * k2 + 2 * k3 + (y - y') * h1 +
      (x - x') * h2 - 2 * h3
  have hx : x' = x := by
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hu
    linear_combination this
  subst hx
  have hv : (y' - y) ^ 2 = 0 := by
    linear_combination k3 - h3 - (y' - y) * h1
  have hy : y' = y := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hv
    linear_combination this
  subst hy
  rfl

lemma cube_surj [Finite F] (h3 : (3 : F) = 0) : Function.Surjective (fun x : F => x ^ 3) := by
  apply Finite.injective_iff_surjective.mp
  intro x y hxy
  simp only at hxy
  have : (x - y) ^ 3 = 0 := by linear_combination hxy + (x * y * (y - x)) * h3
  have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
  linear_combination this

lemma cubic_root [Finite F] (h2 : (2 : F) ≠ 0) (B2 B4 B6 : F)
    (hD : -B2 ^ 2 * (B2 * B6 - B4 ^ 2) - 32 * B4 ^ 3 - 108 * B6 ^ 2 + 36 * B2 * B4 * B6 = 0) :
    ∃ x : F, 4 * x ^ 3 + B2 * x ^ 2 + 2 * B4 * x + B6 = 0 ∧ 6 * x ^ 2 + B2 * x + B4 = 0 := by
  by_cases hc : B2 ^ 2 - 24 * B4 = 0
  · by_cases h3 : (3 : F) = 0
    · have hB2 : B2 = 0 := by
        have : B2 ^ 2 = 0 := by linear_combination hc + 8 * B4 * h3
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      subst hB2
      have hB4 : B4 = 0 := by
        have h32 : (32 : F) ≠ 0 := by
          have : (32 : F) = 2 ^ 5 := by norm_num
          rw [this]; exact pow_ne_zero _ h2
        have : 32 * B4 ^ 3 = 0 := by linear_combination -hD - 36 * B6 ^ 2 * h3
        have := (mul_eq_zero.mp this).resolve_left h32
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
      subst hB4
      obtain ⟨x, hx⟩ := cube_surj h3 (-B6)
      simp only at hx
      refine ⟨x, ?_, ?_⟩
      · linear_combination hx + x ^ 3 * h3
      · linear_combination 2 * x ^ 2 * h3
    · have h12 : (12 : F) ≠ 0 := by
        have : (12 : F) = 2 * 2 * 3 := by norm_num
        rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
      have h24 : (24 : F) ≠ 0 := by
        have : (24 : F) = 2 * 12 := by norm_num
        rw [this]; exact mul_ne_zero h2 h12
      have h108 : (108 : F) ≠ 0 := by
        have : (108 : F) = 12 * 3 * 3 := by norm_num
        rw [this]; exact mul_ne_zero (mul_ne_zero h12 h3) h3
      obtain ⟨x, hx⟩ : ∃ x : F, B2 = -12 * x := ⟨-B2 / 12, by field_simp⟩
      subst hx
      have hB4 : B4 = 6 * x ^ 2 := by
        have : 24 * (B4 - 6 * x ^ 2) = 0 := by linear_combination -hc
        have := (mul_eq_zero.mp this).resolve_left h24
        linear_combination this
      subst hB4
      have hf : 108 * (B6 + 4 * x ^ 3) ^ 2 = 0 := by linear_combination -hD
      have hf' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hf).resolve_left h108)
      refine ⟨x, ?_, ?_⟩
      · linear_combination hf'
      · ring
  · set c := B2 ^ 2 - 24 * B4 with hcdef
    set X := 18 * B6 - B2 * B4 with hXdef
    set x := X / c with hxdef
    have hx : x * c = X := by rw [hxdef]; field_simp
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ hc
    refine ⟨x, ?_, ?_⟩
    · have : (4 * x ^ 3 + B2 * x ^ 2 + 2 * B4 * x + B6) * c ^ 3 = 0 := by
        linear_combination (4 * ((x * c) ^ 2 + x * c * X + X ^ 2) + B2 * c * (x * c + X) +
          2 * B4 * c ^ 2) * hx - (B2 ^ 3 - 36 * B2 * B4 + 216 * B6) * hD
      exact (mul_eq_zero.mp this).resolve_right hc3
    · have : (6 * x ^ 2 + B2 * x + B4) * c ^ 2 = 0 := by
        linear_combination (6 * (x * c + X) + B2 * c) * hx - 18 * hD
      exact (mul_eq_zero.mp this).resolve_right hc2

lemma sq_surj [Finite F] (h2 : (2 : F) = 0) : Function.Surjective (fun x : F => x ^ 2) := by
  apply Finite.injective_iff_surjective.mp
  intro x y hxy
  simp only at hxy
  have : (x - y) ^ 2 = 0 := by linear_combination hxy + (y ^ 2 - x * y) * h2
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linear_combination this

lemma exists_sing [Finite F] (W : WeierstrassCurve F) (hΔ : W.Δ = 0) : ∃ p, Sing W p := by
  by_cases h2 : (2 : F) = 0
  · obtain ⟨a1, a2, a3, a4, a6⟩ := W
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hΔ
    by_cases ha1 : a1 = 0
    · subst ha1
      have ha3 : a3 = 0 := by
        have : a3 ^ 4 = 0 := by
          linear_combination hΔ - (-8*a2^3*a3^2 - 32*a2^3*a6 + 8*a2^2*a4^2 + 36*a2*a3^2*a4 + 144*a2*a4*a6 - 14*a3^4
        - 108*a3^2*a6 - 32*a4^3 - 216*a6^2) * h2
        exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this
      subst ha3
      obtain ⟨x, hx⟩ := sq_surj h2 a4
      obtain ⟨y, hy⟩ := sq_surj h2 (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)
      simp only at hx hy
      refine ⟨(x, y), ?_, ?_, ?_⟩ <;> simp only
      · linear_combination y * h2
      · linear_combination (-(3 : F)) * hx + (-(2 * a4 + a2 * x)) * h2
      · linear_combination hy
    · obtain ⟨x, hx⟩ : ∃ x : F, a3 = a1 * x := ⟨a3 / a1, by field_simp⟩
      subst hx
      obtain ⟨y, hy⟩ : ∃ y : F, a4 = a1 * y - x ^ 2 := ⟨(a4 + x ^ 2) / a1, by field_simp; ring⟩
      subst hy
      refine ⟨(x, y), ?_, ?_, ?_⟩ <;> simp only
      · linear_combination (y + a1 * x) * h2
      · linear_combination (-(x ^ 2 + a2 * x)) * h2
      · have h6 : a1 ^ 6 * (y ^ 2 + a1 * x * y + a1 * x * y - (x ^ 3 + a2 * x ^ 2 +
            (a1 * y - x ^ 2) * x + a6)) = 0 := by
          linear_combination hΔ - (4*a1^5*a2*x*y - 16*a1^5*x^2*y - 4*a1^4*a2^2*x^2 - 6*a1^4*a2*a6 + 14*a1^4*a2*x^3
        + 4*a1^4*a2*y^2 + 18*a1^4*a6*x + 2*a1^4*x^4 - 48*a1^4*x*y^2 + 8*a1^3*a2^2*x*y +
        28*a1^3*a2*x^2*y + 36*a1^3*a6*y + 96*a1^3*x^3*y - 32*a1^3*y^3 - 8*a1^2*a2^3*x^2
        - 24*a1^2*a2^2*a6 - 8*a1^2*a2^2*x^3 + 8*a1^2*a2^2*y^2 + 72*a1^2*a2*a6*x -
        32*a1^2*a2*x^4 - 144*a1^2*a6*x^2 - 48*a1^2*x^5 + 96*a1^2*x^2*y^2 -
        16*a1*a2^2*x^2*y + 144*a1*a2*a6*y - 96*a1*x^4*y - 32*a2^3*a6 + 8*a2^2*x^4 -
        144*a2*a6*x^2 - 216*a6^2 + 32*x^6) * h2
        exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero _ ha1)
  · have hD : -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
        36 * W.b₂ * W.b₄ * W.b₆ = 0 := by
      have hr := W.b_relation
      have : W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
        9 * W.b₂ * W.b₄ * W.b₆ := rfl
      linear_combination 4 * hΔ - 4 * this + W.b₂ ^ 2 * hr
    obtain ⟨x, hf, hg⟩ := cubic_root h2 _ _ _ hD
    obtain ⟨y, hy⟩ : ∃ y : F, 2 * y = -(W.a₁ * x + W.a₃) :=
      ⟨-(W.a₁ * x + W.a₃) / 2, by field_simp⟩
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hf hg
    refine ⟨(x, y), ?_, ?_, ?_⟩ <;> simp only
    · linear_combination hy
    · have : 2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 0 := by
        linear_combination (-1) * hg + W.a₁ * hy
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (2 * 2) * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
        linear_combination (-1) * hf + (2 * y + W.a₁ * x + W.a₃) * hy
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h2)

lemma card_Δ_zero [Fintype F] [DecidableEq F] [Fintype (WeierstrassCurve F)] [DecidablePred (fun W : WeierstrassCurve F => W.Δ = 0)] :
    Fintype.card {W : WeierstrassCurve F // W.Δ = 0} = Fintype.card F ^ 4 := by
  let g : (F × F) × (F × F) → {W : WeierstrassCurve F // W.Δ = 0} := fun z => ⟨mkW z, mkW_Δ z⟩
  have hg : Function.Bijective g := by
    constructor
    · intro z z' hzz
      have he : mkW z = mkW z' := congrArg Subtype.val hzz
      have h1 : z.1 = z'.1 := by
        have hs := mkW_sing z'
        rw [← he] at hs
        exact sing_unique (mkW_sing z) hs
      have h2 : z.2.1 = z'.2.1 := congrArg WeierstrassCurve.a₁ he
      have h3 : z.2.2 = z'.2.2 := congrArg WeierstrassCurve.a₂ he
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨W, hW⟩
      obtain ⟨p, hp⟩ := exists_sing W hW
      exact ⟨(p, (W.a₁, W.a₂)), Subtype.ext (eq_mkW hp).symm⟩
  rw [← Fintype.card_of_bijective hg]
  simp only [Fintype.card_prod]
  ring

def toTuple : WeierstrassCurve F ≃ F × F × F × F × F where
  toFun W := (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count [Fintype F] :
    Nat.card {W : WeierstrassCurve F // W.IsElliptic} = Fintype.card F ^ 5 - Fintype.card F ^ 4 := by
  classical
  let _ : Fintype (WeierstrassCurve F) := Fintype.ofEquiv _ toTuple.symm
  have hiff : ∀ W : WeierstrassCurve F, W.IsElliptic ↔ ¬ (W.Δ = 0) := by
    intro W
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have e : {W : WeierstrassCurve F // W.IsElliptic} ≃ {W : WeierstrassCurve F // ¬ (W.Δ = 0)} :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_Δ_zero,
    Fintype.card_congr toTuple]
  simp only [Fintype.card_prod]
  ring_nf

end A371195Aux

open OMA.S_oeis_a371195 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371195.main := by
  intro F _ _
  exact A371195Aux.count

-- The statement statements/oeis-a371195.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
