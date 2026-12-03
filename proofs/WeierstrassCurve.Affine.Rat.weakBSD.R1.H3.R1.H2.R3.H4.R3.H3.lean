import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
import Mathlib

/-! Level-5 moduli Hauptmodul parametrization for short Weierstrass curves over `ℚ` with a `G_ℚ`-stable subgroup of order 5. -/

namespace Level5Hauptmodul

open WeierstrassCurve

private lemma short_j_formula (A B : ℚ)
    [(WeierstrassCurve.mk 0 0 0 A B).toAffine.IsElliptic] :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      (WeierstrassCurve.mk 0 0 0 A B).toAffine.j =
        1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
  let W : WeierstrassCurve ℚ := WeierstrassCurve.mk 0 0 0 A B
  have hΔ : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hc₄ : W.c₄ = -48 * A := by
    simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hΔ0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hD0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0; apply hΔ0; rw [hΔ, h0, mul_zero]
  refine ⟨hD0, ?_⟩
  change W.j = _
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, inv_mul_eq_div, WeierstrassCurve.coe_Δ',
    hc₄, hΔ]
  field_simp [hD0]
  ring

private lemma short_equation_iff {F : Type*} [Field F] (A B x y : F) :
    (WeierstrassCurve.mk 0 0 0 A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  simp [WeierstrassCurve.Affine.equation_iff]

private lemma short_neg_some {F : Type*} [Field F] (A B x y : F)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y) :
    ∃ h' : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x (-y),
      -(WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some x (-y) h' := by
  have hneg := WeierstrassCurve.Affine.Point.neg_some h
  have hny : (WeierstrassCurve.mk 0 0 0 A B).toAffine.negY x y = -y := by
    simp [WeierstrassCurve.Affine.negY]
  have h' : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x (-y) := by
    rw [← hny]; exact (WeierstrassCurve.Affine.nonsingular_neg ..).mpr h
  refine ⟨h', ?_⟩
  rw [hneg]
  congr 1

private lemma short_double_x {F : Type*} [Field F] [CharZero F] [DecidableEq F] (A B x y : F)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (y₂ : F) (h₂ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular
        ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B))) y₂),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some
          ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B))) y₂ h₂ := by
  let W : WeierstrassCurve.Affine F := (WeierstrassCurve.mk 0 0 0 A B).toAffine
  have heq : y ^ 2 = x ^ 3 + A * x + B := (short_equation_iff A B x y).mp h.left
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have hne : ¬ (x = x ∧ y = W.negY x y) := by
    intro ⟨_, hny⟩
    have hny' : y = -y := by simpa [W, WeierstrassCurve.Affine.negY] using hny
    apply h2y; linear_combination hny'
  have hadd := WeierstrassCurve.Affine.Point.add_some (W := W) hne (h₁ := h) (h₂ := h)
  have htwo : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := W) x y h =
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h :=
    two_nsmul _
  have hsl : W.slope x x y y = (3 * x ^ 2 + A) / (2 * y) := by
    simp [W, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]
    split_ifs with h1
    · exfalso; apply h2y; linear_combination h1
    · ring
  have haddX : W.addX x x (W.slope x x y y) =
      (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B)) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have hden : 4 * (x ^ 3 + A * x + B) = 4 * y ^ 2 := by rw [heq]
    rw [hden]
    change ((3 * x ^ 2 + A) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + A) / (2 * y)) - 0 - x - x = _
    field_simp [hy]
    linear_combination -32 * x * heq
  have hns : W.Nonsingular ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B)))
      (W.addY x x y (W.slope x x y y)) := by
    rw [← haddX]
    exact WeierstrassCurve.Affine.nonsingular_add h h hne
  refine ⟨W.addY x x y (W.slope x x y y), hns, ?_⟩
  rw [htwo, hadd]
  congr 1

private lemma short_double_eq_some_x {F : Type*} [Field F] [CharZero F] [DecidableEq F] (A B x₁ y₁ x₂ y₂ : F)
    (h₁ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x₂ y₂)
    (hy₁ : y₁ ≠ 0)
    (h2eq : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ∨
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) :
    x₁ ^ 4 - 2 * A * x₁ ^ 2 - 8 * B * x₁ + A ^ 2 = 4 * x₂ * (x₁ ^ 3 + A * x₁ + B) := by
  obtain ⟨y', h', hdbl⟩ := short_double_x A B x₁ y₁ h₁ hy₁
  have hx : (x₁ ^ 4 - 2 * A * x₁ ^ 2 - 8 * B * x₁ + A ^ 2) / (4 * (x₁ ^ 3 + A * x₁ + B)) = x₂ := by
    rcases h2eq with h2 | h2
    · rw [hdbl] at h2
      exact (WeierstrassCurve.Affine.Point.some.inj h2).1
    · obtain ⟨h2n, hneg⟩ := short_neg_some A B x₂ y₂ h₂
      rw [hdbl, hneg] at h2
      exact (WeierstrassCurve.Affine.Point.some.inj h2).1
  have heq : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B := (short_equation_iff A B x₁ y₁).mp h₁.left
  have hden : 4 * (x₁ ^ 3 + A * x₁ + B) ≠ 0 := by
    rw [← heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy₁)
  exact (div_eq_iff hden).mp hx |>.trans (by ring)

private lemma short_y_ne_zero_of_two_nsmul_ne_zero {F : Type*} [Field F] [DecidableEq F] (A B x y : F)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y)
    (h2 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h ≠ 0) : y ≠ 0 := by
  intro hy
  apply h2
  obtain ⟨h', hneg⟩ := short_neg_some A B x y h
  rw [two_nsmul, ← eq_neg_iff_add_eq_zero, hneg]
  congr 1; simp [hy]

private lemma short_x_ne_of_ne_pm {F : Type*} [Field F] [DecidableEq F] (A B x₁ y₁ x₂ y₂ : F)
    (h₁ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x₂ y₂)
    (hne1 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ ≠
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
    (hne2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ ≠
      -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) : x₁ ≠ x₂ := by
  intro hx
  subst hx
  have he1 : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B := (short_equation_iff A B x₁ y₁).mp h₁.left
  have he2 : y₂ ^ 2 = x₁ ^ 3 + A * x₁ + B := (short_equation_iff A B x₁ y₂).mp h₂.left
  have hsq : y₁ ^ 2 = y₂ ^ 2 := he1.trans he2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · exact hne1 rfl
  · obtain ⟨h', hneg⟩ := short_neg_some A B x₁ y₂ h₂
    apply hne2; rw [hneg]

private lemma level5_algebra (A B s p : ℚ) (hD0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hB : 4 * B = s * (s ^ 2 - 6 * p - 2 * A))
    (hA : A ^ 2 + 2 * (s ^ 2 - p) * A + 5 * p ^ 2 + 5 * s ^ 2 * p - s ^ 4 = 0) :
    ∃ v : ℚ, v ≠ 0 ∧ (v ^ 2 + 10 * v + 5) ^ 3 / v =
      1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
  have hs0 : s ≠ 0 := by
    intro hs
    subst hs
    have hB0 : B = 0 := by linarith
    have hsum : (A - p) ^ 2 + (2 * p) ^ 2 = 0 := by linear_combination hA
    have hp0 : 2 * p = 0 := by nlinarith [sq_nonneg (A - p), sq_nonneg (2 * p)]
    have hA0 : A = 0 := by nlinarith [sq_nonneg (A - p), hp0]
    apply hD0; rw [hA0, hB0]; norm_num
  let a : ℚ := A / s ^ 2
  let b : ℚ := B / s ^ 3
  let u : ℚ := p / s ^ 2
  let w : ℚ := a + 1 - u
  have hAs : A = a * s ^ 2 := by dsimp [a]; field_simp [hs0]
  have hBs : B = b * s ^ 3 := by dsimp [b]; field_simp [hs0]
  have hps : p = u * s ^ 2 := by dsimp [u]; field_simp [hs0]
  have hb_eq : 4 * b = 1 - 6 * u - 2 * a := by
    dsimp only [a, b, u]
    field_simp [hs0]
    linear_combination hB
  have ha_eq : a ^ 2 + 2 * (1 - u) * a + 5 * u ^ 2 + 5 * u - 1 = 0 := by
    dsimp only [a, u]
    field_simp [hs0]
    linear_combination hA
  have hw_sq : w ^ 2 = (1 - 4 * u) * (u + 2) := by
    have hpoly : (a + 1 - u) ^ 2 - (1 - 4 * u) * (u + 2) =
        a ^ 2 + 2 * (1 - u) * a + 5 * u ^ 2 + 5 * u - 1 := by ring
    change (a + 1 - u) ^ 2 = (1 - 4 * u) * (u + 2)
    linarith
  have hj_scale : 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) =
      1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) := by
    have hD_sc : 4 * A ^ 3 + 27 * B ^ 2 = (4 * a ^ 3 + 27 * b ^ 2) * s ^ 6 := by
      rw [hAs, hBs]; ring
    have hd_ab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
      intro h0; apply hD0; rw [hD_sc, h0, zero_mul]
    rw [hD_sc, hAs]
    field_simp [hs0, hd_ab]
  have hd_ab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro h0; apply hD0; rw [hAs, hBs]; linear_combination s ^ 6 * h0
  rw [hj_scale]
  by_cases hu2 : u + 2 = 0
  · have hu_val : u = -2 := by linarith
    have hw0 : w = 0 := by rw [hu2, mul_zero] at hw_sq; exact sq_eq_zero_iff.mp hw_sq
    have ha_val : a = -3 := by dsimp [w] at hw0; linarith
    have hb_val : b = 19 / 4 := by linarith
    refine ⟨-11, by norm_num, ?_⟩
    rw [ha_val, hb_val]; norm_num
  · let t : ℚ := w / (u + 2)
    have hw_t : w = t * (u + 2) := by dsimp [t]; field_simp [hu2]
    have ht24 : t ^ 2 + 4 ≠ 0 := by nlinarith [sq_nonneg t]
    have hu_t : u = (1 - 2 * t ^ 2) / (t ^ 2 + 4) := by
      have h1 : (t ^ 2 * (u + 2) - (1 - 4 * u)) * (u + 2) = 0 := by
        rw [hw_t] at hw_sq; linear_combination hw_sq
      have h2 : t ^ 2 * (u + 2) - (1 - 4 * u) = 0 := (mul_eq_zero.mp h1).resolve_right hu2
      apply (eq_div_iff ht24).mpr; linear_combination h2
    have hw_t' : w = 9 * t / (t ^ 2 + 4) := by
      rw [hw_t, hu_t]; field_simp [ht24]; ring
    have ha_t : a = (-3 * t ^ 2 + 9 * t - 3) / (t ^ 2 + 4) := by
      have : a = w + u - 1 := by dsimp [w]; ring
      rw [this, hw_t', hu_t]; field_simp [ht24]; ring
    have hb_t : b = (1 - 6 * u - 2 * a) / 4 := by linarith
    have hb_t' : b = (19 * t ^ 2 - 18 * t + 4) / (4 * (t ^ 2 + 4)) := by
      rw [hb_t, hu_t, ha_t]; field_simp [ht24]; ring
    have hD_t : 4 * a ^ 3 + 27 * b ^ 2 =
        (-729 / 16 : ℚ) * t ^ 5 * (4 - 11 * t) / (t ^ 2 + 4) ^ 3 := by
      rw [ha_t, hb_t']; field_simp [ht24]; ring
    have ht0 : t ≠ 0 := by
      intro h0; apply hd_ab; rw [hD_t, h0]; norm_num
    have h411 : 4 - 11 * t ≠ 0 := by
      intro h0; apply hd_ab; rw [hD_t, h0]; ring
    refine ⟨(4 - 11 * t) / t, div_ne_zero h411 ht0, ?_⟩
    rw [hD_t, ha_t]
    field_simp [ht0, h411, ht24]
    ring

private def pointCastEquiv {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

private lemma pointCastEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hn : W₁.Nonsingular x y) :
    pointCastEquiv h (.some x y hn) = .some x y (h ▸ hn) := by
  subst h; rfl

end Level5Hauptmodul

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H3 := by
  intro A B W hE ⟨H, hcard, hstab⟩
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have h1lt : 1 < Nat.card H := by omega
  have hntH : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp h1lt
  obtain ⟨P₁H, hP₁_ne'⟩ := exists_ne (0 : H)
  let P₁ : W.galoisRepresentation.V := P₁H.val
  have hP₁H : P₁ ∈ H := P₁H.property
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hP₁_ne' (Subtype.ext h0)
  have hordH : addOrderOf P₁H = 5 := by
    have hdvd : addOrderOf P₁H ∣ 5 := hcard ▸ addOrderOf_dvd_natCard P₁H
    have hne1 : addOrderOf P₁H ≠ 1 := fun h1 ↦
      hP₁_ne' (by simpa [h1] using addOrderOf_nsmul_eq_zero P₁H)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exact absurd h1 hne1
    · exact h5
  have hord : addOrderOf P₁ = 5 := by
    rw [← hordH]
    exact addOrderOf_injective H.subtype Subtype.val_injective P₁H
  have h5P₁ : (5 : ℕ) • P₁ = 0 := hord ▸ addOrderOf_nsmul_eq_zero P₁
  have hnot_dvd : ∀ k : ℕ, 0 < k → k < 5 → (k : ℕ) • P₁ ≠ 0 := by
    intro k hk0 hk5 hk
    have hdvd : 5 ∣ k := hord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk
    exact Nat.not_dvd_of_pos_of_lt hk0 hk5 hdvd
  let P₂ : W.galoisRepresentation.V := (2 : ℕ) • P₁
  have hP₂H : P₂ ∈ H := H.nsmul_mem hP₁H 2
  have hP₂_ne : P₂ ≠ 0 := hnot_dvd 2 (by omega) (by omega)
  have h2P₁_ne : (2 : ℕ) • P₁ ≠ 0 := hP₂_ne
  have h2P₂_eq : (2 : ℕ) • P₂ = -P₁ := by
    dsimp [P₂]
    rw [← mul_nsmul]
    apply eq_neg_of_add_eq_zero_left
    calc (2 * 2) • P₁ + P₁ = (4 + 1) • P₁ := by rw [add_nsmul, one_nsmul]
      _ = 0 := h5P₁
  have h2P₂_ne : (2 : ℕ) • P₂ ≠ 0 := by rw [h2P₂_eq]; exact neg_ne_zero.mpr hP₁_ne
  have hP₁_ne_P₂ : P₁ ≠ P₂ := by
    intro h; apply hP₁_ne
    have : P₁ + P₁ = 0 + P₁ := by simpa [P₂, two_nsmul] using h.symm
    exact add_right_cancel this
  have hP₁_ne_negP₂ : P₁ ≠ -P₂ := by
    intro h; apply hnot_dvd 3 (by omega) (by omega)
    have h1 : P₁ + P₂ = 0 := eq_neg_iff_add_eq_zero.mp h
    calc (3 : ℕ) • P₁ = P₁ + (2 : ℕ) • P₁ := by rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      _ = 0 := h1
  have hH_elems : ∀ Q ∈ H, Q = 0 ∨ Q = P₁ ∨ Q = -P₁ ∨ Q = P₂ ∨ Q = -P₂ := by
    let f : Fin 5 → H := fun i ↦ (i.val : ℕ) • (⟨P₁, hP₁H⟩ : H)
    have hfinj : Function.Injective f := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      have hval : (i.val : ℕ) • P₁ = (j.val : ℕ) • P₁ := congrArg Subtype.val hij
      by_cases heq : i.val = j.val
      · exact Fin.ext heq
      · exfalso
        have hsub : (j.val - i.val : ℕ) • P₁ = 0 := by
          have : (j.val - i.val) • P₁ + i.val • P₁ = 0 + i.val • P₁ := by
            rw [← add_nsmul, Nat.sub_add_cancel hle, zero_add, hval]
          exact add_right_cancel this
        exact hnot_dvd (j.val - i.val) (by omega) (by omega) hsub
    have hfsurj : Function.Surjective f := by
      classical
      let : Fintype H := Fintype.ofFinite H
      have hcard_eq : Fintype.card (Fin 5) = Fintype.card H := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
      exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hfinj
    intro Q hQH
    obtain ⟨i, hi⟩ := hfsurj ⟨Q, hQH⟩
    have hQ : Q = (i.val : ℕ) • P₁ := (congrArg Subtype.val hi).symm
    fin_cases i
    · left; simpa using hQ
    · right; left; simpa using hQ
    · right; right; right; left; exact hQ
    · right; right; right; right
      rw [hQ]; apply eq_neg_of_add_eq_zero_left
      calc (3 : ℕ) • P₁ + P₂ = (3 + 2) • P₁ := by dsimp [P₂]; rw [← add_nsmul]
        _ = 0 := h5P₁
    · right; right; left
      rw [hQ]; apply eq_neg_of_add_eq_zero_left
      calc (4 : ℕ) • P₁ + P₁ = (4 + 1) • P₁ := by rw [add_nsmul, one_nsmul]
        _ = 0 := h5P₁
  -- Unpack coordinates of P₁ and P₂ on WK = W.baseChange (AlgebraicClosure ℚ)
  classical
  let A_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (A : ℚ)
  let B_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (B : ℚ)
  have hWK_eq : W.baseChange (AlgebraicClosure ℚ) = (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine := by
    ext <;> simp [W, A_K, B_K, WeierstrassCurve.baseChange]
  let eWK := Level5Hauptmodul.pointCastEquiv hWK_eq
  let P₁' : (W.baseChange (AlgebraicClosure ℚ)).Point := P₁
  let P₂' : (W.baseChange (AlgebraicClosure ℚ)).Point := P₂
  rcases hP₁_rc : P₁ with _ | ⟨x₁, y₁, h₁⟩
  · exact (hP₁_ne hP₁_rc).elim
  rcases hP₂_rc : P₂ with _ | ⟨x₂, y₂, h₂⟩
  · exact (hP₂_ne hP₂_rc).elim
  have h₁' : (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine.Nonsingular x₁ y₁ := hWK_eq ▸ h₁
  have h₂' : (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine.Nonsingular x₂ y₂ := hWK_eq ▸ h₂
  have heWK1 : eWK P₁' = .some x₁ y₁ h₁' := by
    change eWK P₁ = _; rw [hP₁_rc]; exact Level5Hauptmodul.pointCastEquiv_some hWK_eq x₁ y₁ h₁
  have heWK2 : eWK P₂' = .some x₂ y₂ h₂' := by
    change eWK P₂ = _; rw [hP₂_rc]; exact Level5Hauptmodul.pointCastEquiv_some hWK_eq x₂ y₂ h₂
  have hy₁ : y₁ ≠ 0 := Level5Hauptmodul.short_y_ne_zero_of_two_nsmul_ne_zero A_K B_K x₁ y₁ h₁'
    (by
      rw [← heWK1, ← map_nsmul]
      exact fun h0 ↦ h2P₁_ne (eWK.injective (h0.trans (map_zero eWK).symm)))
  have hy₂ : y₂ ≠ 0 := Level5Hauptmodul.short_y_ne_zero_of_two_nsmul_ne_zero A_K B_K x₂ y₂ h₂'
    (by
      rw [← heWK2, ← map_nsmul]
      exact fun h0 ↦ h2P₂_ne (eWK.injective (h0.trans (map_zero eWK).symm)))
  have hx₁₂ : x₁ ≠ x₂ := Level5Hauptmodul.short_x_ne_of_ne_pm A_K B_K x₁ y₁ x₂ y₂ h₁' h₂'
    (by rw [← heWK1, ← heWK2]; exact fun h ↦ hP₁_ne_P₂ (eWK.injective h))
    (by rw [← heWK1, ← heWK2, ← map_neg]; exact fun h ↦ hP₁_ne_negP₂ (eWK.injective h))
  -- Galois invariance of x₁ + x₂ and x₁ * x₂
  have hx_orbit : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (σ.toAlgHom x₁ = x₁ ∧ σ.toAlgHom x₂ = x₂) ∨
      (σ.toAlgHom x₁ = x₂ ∧ σ.toAlgHom x₂ = x₁) := by
    intro σ
    have hσ1 : W.galoisRepresentation.ρ σ (.some x₁ y₁ h₁) ∈ H := hP₁_rc ▸ hstab σ _ hP₁H
    have hσ2 : W.galoisRepresentation.ρ σ (.some x₂ y₂ h₂) ∈ H := hP₂_rc ▸ hstab σ _ hP₂H
    have hσ1_ne : W.galoisRepresentation.ρ σ (.some x₁ y₁ h₁) ≠ 0 := by
      intro h0
      have : (W.galoisRepresentation.ρ σ (.some x₁ y₁ h₁)) = .some (σ.toAlgHom x₁) (σ.toAlgHom y₁) _ := rfl
      rw [this] at h0; exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
    have hσ2_ne : W.galoisRepresentation.ρ σ (.some x₂ y₂ h₂) ≠ 0 := by
      intro h0
      have : (W.galoisRepresentation.ρ σ (.some x₂ y₂ h₂)) = .some (σ.toAlgHom x₂) (σ.toAlgHom y₂) _ := rfl
      rw [this] at h0; exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
    have h1_cases : σ.toAlgHom x₁ = x₁ ∨ σ.toAlgHom x₁ = x₂ := by
      rcases hH_elems _ hσ1 with h0 | h | h | h | h
      · exact (hσ1_ne h0).elim
      · rw [hP₁_rc] at h; left; exact (WeierstrassCurve.Affine.Point.some.inj h).1
      · rw [hP₁_rc] at h
        have h' : WeierstrassCurve.Affine.Point.some (σ.toAlgHom x₁) (σ.toAlgHom y₁) _ =
            -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := h
        rw [WeierstrassCurve.Affine.Point.neg_some h₁] at h'
        left; exact (WeierstrassCurve.Affine.Point.some.inj h').1
      · rw [hP₂_rc] at h; right; exact (WeierstrassCurve.Affine.Point.some.inj h).1
      · rw [hP₂_rc] at h
        have h' : WeierstrassCurve.Affine.Point.some (σ.toAlgHom x₁) (σ.toAlgHom y₁) _ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := h
        rw [WeierstrassCurve.Affine.Point.neg_some h₂] at h'
        right; exact (WeierstrassCurve.Affine.Point.some.inj h').1
    have h2_cases : σ.toAlgHom x₂ = x₁ ∨ σ.toAlgHom x₂ = x₂ := by
      rcases hH_elems _ hσ2 with h0 | h | h | h | h
      · exact (hσ2_ne h0).elim
      · rw [hP₁_rc] at h; left; exact (WeierstrassCurve.Affine.Point.some.inj h).1
      · rw [hP₁_rc] at h
        have h' : WeierstrassCurve.Affine.Point.some (σ.toAlgHom x₂) (σ.toAlgHom y₂) _ =
            -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := h
        rw [WeierstrassCurve.Affine.Point.neg_some h₁] at h'
        left; exact (WeierstrassCurve.Affine.Point.some.inj h').1
      · rw [hP₂_rc] at h; right; exact (WeierstrassCurve.Affine.Point.some.inj h).1
      · rw [hP₂_rc] at h
        have h' : WeierstrassCurve.Affine.Point.some (σ.toAlgHom x₂) (σ.toAlgHom y₂) _ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := h
        rw [WeierstrassCurve.Affine.Point.neg_some h₂] at h'
        right; exact (WeierstrassCurve.Affine.Point.some.inj h').1
    have hσ_ne : σ.toAlgHom x₁ ≠ σ.toAlgHom x₂ := fun he ↦ hx₁₂ (σ.toAlgHom.injective he)
    rcases h1_cases with h1a | h1b <;> rcases h2_cases with h2a | h2b
    · exfalso; exact hσ_ne (h1a.trans h2a.symm)
    · exact Or.inl ⟨h1a, h2b⟩
    · exact Or.inr ⟨h1b, h2a⟩
    · exfalso; exact hσ_ne (h1b.trans h2b.symm)
  have hAlg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ
    · rfl
    · exact Subsingleton.elim _ _
  have hAC : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, hAlg⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := hAC.normal
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  obtain ⟨s, hs⟩ : ∃ s : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) s = x₁ + x₂ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (x₁ + x₂)).mpr fun σ ↦ by
      rw [map_add]
      rcases hx_orbit σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (· + ·) h1 h2
      · rw [add_comm]; exact congrArg₂ (· + ·) h2 h1
  obtain ⟨p, hp⟩ : ∃ p : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) p = x₁ * x₂ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (x₁ * x₂)).mpr fun σ ↦ by
      rw [map_mul]
      rcases hx_orbit σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (· * ·) h1 h2
      · rw [mul_comm]; exact congrArg₂ (· * ·) h2 h1
  -- Doubling equations x(2*P₁) = x₂ and x(2*P₂) = x₁
  have h2P₁_eq : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine) x₁ y₁ h₁' =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂' := by
    rw [← heWK1, ← heWK2, ← map_nsmul]; rfl
  have h2P₂_eq' : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine) x₂ y₂ h₂' =
      -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁') := by
    rw [← heWK2, ← heWK1, ← map_nsmul, ← map_neg]; exact congrArg eWK h2P₂_eq
  have heq1 := Level5Hauptmodul.short_double_eq_some_x A_K B_K x₁ y₁ x₂ y₂ h₁' h₂' hy₁ (Or.inl h2P₁_eq)
  have heq2 := Level5Hauptmodul.short_double_eq_some_x A_K B_K x₂ y₂ x₁ y₁ h₂' h₁' hy₂ (Or.inr h2P₂_eq')
  have hBK : 4 * B_K = (algebraMap ℚ (AlgebraicClosure ℚ) s) *
      ((algebraMap ℚ (AlgebraicClosure ℚ) s) ^ 2 - 6 * (algebraMap ℚ (AlgebraicClosure ℚ) p) - 2 * A_K) := by
    have hdiff : (x₁ - x₂) * ((x₁ + x₂) * ((x₁ + x₂) ^ 2 - 6 * (x₁ * x₂) - 2 * A_K) - 4 * B_K) = 0 := by
      linear_combination heq1 - heq2
    have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx₁₂)
    rw [hs, hp]
    linear_combination -h0
  have hB_rat : 4 * (B : ℚ) = s * (s ^ 2 - 6 * p - 2 * (A : ℚ)) := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    simpa only [map_mul, map_sub, map_pow, map_ofNat, A_K, B_K] using hBK
  have hAK : A_K ^ 2 + 2 * ((algebraMap ℚ (AlgebraicClosure ℚ) s) ^ 2 - algebraMap ℚ (AlgebraicClosure ℚ) p) * A_K +
      5 * (algebraMap ℚ (AlgebraicClosure ℚ) p) ^ 2 +
      5 * (algebraMap ℚ (AlgebraicClosure ℚ) s) ^ 2 * (algebraMap ℚ (AlgebraicClosure ℚ) p) -
      (algebraMap ℚ (AlgebraicClosure ℚ) s) ^ 4 = 0 := by
    have hsum : 2 * (A_K ^ 2 + 2 * ((x₁ + x₂) ^ 2 - x₁ * x₂) * A_K +
        5 * (x₁ * x₂) ^ 2 + 5 * (x₁ + x₂) ^ 2 * (x₁ * x₂) - (x₁ + x₂) ^ 4) = 0 := by
      have hB' : 4 * B_K = (x₁ + x₂) * ((x₁ + x₂) ^ 2 - 6 * (x₁ * x₂) - 2 * A_K) := by
        simpa [hs, hp] using hBK
      linear_combination heq1 + heq2 + 3 * (x₁ + x₂) * hB'
    have h0 := (mul_eq_zero.mp hsum).resolve_left (two_ne_zero (α := AlgebraicClosure ℚ))
    simpa [hs, hp] using h0
  have hA_rat : (A : ℚ) ^ 2 + 2 * (s ^ 2 - p) * (A : ℚ) +
      5 * p ^ 2 + 5 * s ^ 2 * p - s ^ 4 = 0 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, A_K] using hAK
  obtain ⟨hD0, hj⟩ := Level5Hauptmodul.short_j_formula (A : ℚ) (B : ℚ)
  rw [hj]
  exact Level5Hauptmodul.level5_algebra (A : ℚ) (B : ℚ) s p hD0 hB_rat hA_rat
