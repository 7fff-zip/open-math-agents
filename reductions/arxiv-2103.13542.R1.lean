import OMAStatements.S_arxiv_2103_13542

namespace OMA.R_arxiv_2103_13542_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2 * T), ‖χ.LFunction (1 / 2 + t * Complex.I)‖ ^ 2)
      (fun T : ℝ => ((Nat.totient q : ℝ) / q) * (T * Real.log T))

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q), χ₁ ≠ χ₂ →
    (fun T : ℝ => ∫ t in T..(2 * T),
        χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I)))
      =o[atTop] (fun T : ℝ => T * Real.log T)

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 0 < k → k ≠ 1 →
    ∃ c : ℝ, 0 < c ∧
      IsEquivalent atTop
        (fun T : ℝ => ∫ t in T..(2 * T),
          ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
        (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

theorem star_apply_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {b : ZMod q}
    (hb : IsUnit b) : star (χ b) = χ b⁻¹ := by
  have h1 : χ b⁻¹ * χ b = 1 := by rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]
  have hn : ‖χ b‖ = 1 := by simpa using χ.unit_norm_eq_one hb.unit
  have h2 : star (χ b) * χ b = 1 := by
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, hn]
    norm_num
  have h3 : χ b ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h2.trans h1.symm)

theorem star_mul_self_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {b : ZMod q}
    (hb : IsUnit b) : star (χ b) * χ b = 1 := by
  rw [star_apply_eq_inv χ hb, ← map_mul, ZMod.inv_mul_of_unit b hb, map_one]

theorem charSum_LFunction {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (s : ℂ) :
    ∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s =
      (q : ℂ) ^ (-s) * ((Nat.totient q : ℂ) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod q)) s) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have key : ∀ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s =
      (q : ℂ) ^ (-s) * ∑ b : ZMod q,
        (χ (a : ZMod q)⁻¹ * χ b) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle b) s := by
    intro χ
    rw [star_apply_eq_inv χ hu, DirichletCharacter.LFunction, ZMod.LFunction, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [key, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  simp

theorem hurwitzZeta_eq_charSum {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (s : ℂ) :
    HurwitzZeta.hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s =
      ((q : ℂ) ^ s / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hφ : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [charSum_LFunction ha, ZMod.toAddCircle_natCast, Complex.cpow_neg]
  have hqs : (q : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  field_simp

theorem moment_eq {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (k T : ℝ) :
    OMA.S_arxiv_2103_13542.hurwitzMoment k ((a : ℝ) / q) T =
      ((q : ℝ) ^ k / (Nat.totient q : ℝ) ^ (2 * k)) *
        ∫ t in T..(2 * T), ‖∑ χ : DirichletCharacter ℂ q,
          star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (0 : ℝ) < Nat.totient q :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hpt : ∀ t : ℝ,
      ‖HurwitzZeta.hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ (2 * k) =
        ((q : ℝ) ^ k / (Nat.totient q : ℝ) ^ (2 * k)) *
          ‖∑ χ : DirichletCharacter ℂ q,
            star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k) := by
    intro t
    have hre : (1 / 2 + t * Complex.I : ℂ).re = 1 / 2 := by simp
    rw [hurwitzZeta_eq_charSum ha, norm_mul, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Complex.norm_natCast,
      hre, Real.mul_rpow (by positivity) (norm_nonneg _), Real.div_rpow (by positivity) hφ.le,
      ← Real.rpow_mul hq.le, show (1 / 2 : ℝ) * (2 * k) = k by ring]
  unfold OMA.S_arxiv_2103_13542.hurwitzMoment
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]

theorem continuous_LFunction_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ => χ.LFunction (1 / 2 + t * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hne : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hc : Continuous fun t : ℝ => (1 / 2 + t * Complex.I : ℂ) := by fun_prop
  exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + t * Complex.I : ℂ))
    (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt hc.continuousAt

theorem mul_star_eq_sq_norm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, starRingEnd_apply]

theorem sq_norm_charSum {q : ℕ} [NeZero q] (a : ℕ) (s : ℂ) :
    ((‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
        (star (χ₁ a) * χ₂ a) * (χ₁.LFunction s * star (χ₂.LFunction s)) := by
  rw [← mul_star_eq_sq_norm, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => ?_
  rw [star_mul', star_star]
  ring

theorem integral_sq_norm_charSum {q : ℕ} [NeZero q] (a : ℕ) (T : ℝ) :
    ((∫ t in T..(2 * T), ‖∑ χ : DirichletCharacter ℂ q,
        star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
        (star (χ₁ a) * χ₂ a) * ∫ t in T..(2 * T),
          χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I)) := by
  have hint : ∀ χ₁ χ₂ : DirichletCharacter ℂ q, Continuous fun t : ℝ =>
      (star (χ₁ a) * χ₂ a) *
        (χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I))) :=
    fun χ₁ χ₂ => continuous_const.mul
      ((continuous_LFunction_line χ₁).mul (continuous_LFunction_line χ₂).star)
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [sq_norm_charSum]
  rw [intervalIntegral.integral_finsetSum fun χ₁ _ =>
    (continuous_finsetSum _ fun χ₂ _ => hint χ₁ χ₂).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun χ₁ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun χ₂ _ => (hint χ₁ χ₂).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun χ₂ _ => ?_
  rw [intervalIntegral.integral_const_mul]

theorem integral_diag {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ∫ t in T..(2 * T),
        χ.LFunction (1 / 2 + t * Complex.I) * star (χ.LFunction (1 / 2 + t * Complex.I)) =
      ((∫ t in T..(2 * T), ‖χ.LFunction (1 / 2 + t * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [mul_star_eq_sq_norm]

theorem isLittleO_ofReal {f g : ℝ → ℝ} (h : f =o[atTop] g) :
    (fun T : ℝ => (f T : ℂ)) =o[atTop] g := by
  rw [← isLittleO_norm_left]
  simpa only [Complex.norm_real] using h.norm_left

theorem isLittleO_of_ofReal {f g : ℝ → ℝ} (h : (fun T : ℝ => (f T : ℂ)) =o[atTop] g) :
    f =o[atTop] g := by
  rw [← isLittleO_norm_left]
  simpa only [Complex.norm_real] using h.norm_left

theorem second_moment_charSum (h1 : H1) (h2 : H2) {q : ℕ} [NeZero q] {a : ℕ}
    (ha : Nat.Coprime a q) :
    (fun T : ℝ => (∫ t in T..(2 * T), ‖∑ χ : DirichletCharacter ℂ q,
        star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ 2) -
        ((Nat.totient q : ℝ) ^ 2 / q) * (T * Real.log T))
      =o[atTop] (fun T : ℝ => T * Real.log T) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hterm : ∀ χ₁ χ₂ : DirichletCharacter ℂ q,
      (fun T : ℝ => (star (χ₁ a) * χ₂ a) * (∫ t in T..(2 * T),
          χ₁.LFunction (1 / 2 + t * Complex.I) * star (χ₂.LFunction (1 / 2 + t * Complex.I))) -
          (if χ₁ = χ₂ then ((((Nat.totient q : ℝ) / q) * (T * Real.log T) : ℝ) : ℂ) else 0))
        =o[atTop] (fun T : ℝ => T * Real.log T) := by
    intro χ₁ χ₂
    by_cases h : χ₁ = χ₂
    · subst h
      have hd := (h1 q χ₁).isLittleO.trans_isBigO
        (isBigO_const_mul_self ((Nat.totient q : ℝ) / q) (fun T : ℝ => T * Real.log T) atTop)
      refine (isLittleO_ofReal hd).congr_left fun T => ?_
      rw [star_mul_self_eq_one χ₁ hu, one_mul, integral_diag, if_pos rfl, Pi.sub_apply,
        Complex.ofReal_sub]
    · refine (((h2 q χ₁ χ₂ h).const_mul_left (star (χ₁ a) * χ₂ a))).congr_left fun T => ?_
      rw [if_neg h, sub_zero]
  have hsum := IsLittleO.sum (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    fun χ₁ _ => IsLittleO.sum (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
      fun χ₂ _ => hterm χ₁ χ₂
  refine isLittleO_of_ofReal (hsum.congr_left fun T => ?_)
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [← integral_sq_norm_charSum]
  push_cast
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2103_13542.main := by
  intro h1 h2 h3 α hα0 _ k hk
  have : NeZero α.den := ⟨α.den_nz⟩
  have hnum : 0 < α.num := Rat.num_pos.mpr hα0
  have hcop : Nat.Coprime α.num.natAbs α.den := α.reduced
  have hα : ((α : ℚ) : ℝ) = (α.num.natAbs : ℝ) / α.den := by
    rw [Rat.cast_def, Nat.cast_natAbs, abs_of_pos hnum]
  have hq : (0 : ℝ) < α.den := Nat.cast_pos.mpr α.den_pos
  have hφ : (0 : ℝ) < Nat.totient α.den := Nat.cast_pos.mpr (Nat.totient_pos.mpr α.den_pos)
  rw [hα]
  simp_rw [moment_eq hcop]
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, one_pos, ?_⟩
    simp only [mul_one, one_pow, Real.rpow_one, one_mul, Real.rpow_two]
    have h := (second_moment_charSum h1 h2 hcop).const_mul_left
      ((α.den : ℝ) / (Nat.totient α.den : ℝ) ^ 2)
    have hc : (α.den : ℝ) / (Nat.totient α.den : ℝ) ^ 2 * ((Nat.totient α.den : ℝ) ^ 2 / α.den) = 1 := by
      field_simp
    refine h.congr_left fun T => ?_
    rw [Pi.sub_apply, mul_sub, ← mul_assoc, hc, one_mul]
  · obtain ⟨c, hc, hequiv⟩ := h3 α.den α.num.natAbs hcop k hk hk1
    refine ⟨((α.den : ℝ) ^ k / (Nat.totient α.den : ℝ) ^ (2 * k)) * c, by positivity, ?_⟩
    have h := (IsEquivalent.refl (u := fun _ : ℝ =>
      ((α.den : ℝ) ^ k / (Nat.totient α.den : ℝ) ^ (2 * k)))).mul hequiv
    refine (h.congr_left (Eventually.of_forall fun T => ?_)).congr_right
      (Eventually.of_forall fun T => ?_)
    · rfl
    · simp only [Pi.mul_apply]
      ring

end OMA.R_arxiv_2103_13542_R1
