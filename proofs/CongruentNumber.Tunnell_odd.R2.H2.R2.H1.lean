import OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H2_R2
import Mathlib

/-!
Proof of `CongruentNumber.Tunnell_odd.R2.H2.R2.H1` via `j = 1728` CM modularity (`y² = x³ - n² x`).
-/

namespace OMAHecke
open IsDedekindDomain NumberField ArithmeticFunction

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _
end OMAHecke

namespace OMABridge

section PrimePowers
open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h
end PrimePowers
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a DVR, an element of the fraction field has valuation `≤ 1` iff it lies in `R`. -/
lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

/-- Over a DVR, an element of `K` has valuation `1` iff it is the image of a unit in `Rˣ`. -/
lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) := hmul.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 := by gcongr
      _ = v (algebraMap R K (u : R)) := mul_one _

/-- The valuation of a sum is the valuation of the dominant term. -/
lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

/-- A variable change between two integral Weierstrass
  equations with `v(u) = 1` has `r, s, t ∈ R`. -/
lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt
                        (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

/-- Two minimal Weierstrass equations for an elliptic curve over a DVR differ by a variable change
  with `u ∈ Rˣ` and `r, s, t ∈ R`. -/
lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

/-- Bijection on affine nonsingular points induced by a `VariableChange` over a field. -/
lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

/-- Two minimal Weierstrass equations of the same elliptic curve over a discrete valuation ring:
  good reduction of one is good reduction of the other, and the two reductions have the same
  number of points. This is the good reduction case of the comparison of the local polynomials of
  two minimal models in the reduction file quoted above. -/
lemma goodReduction_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    (W.HasGoodReduction R ↔ (C • W).HasGoodReduction R) ∧
      Nat.card ((C • W).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W)).baseChange K =
      (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr
      ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  exact ⟨hgood, hcard⟩

/-- An integral Weierstrass equation with unit discriminant is minimal, and the valuation of its
  discriminant is `1`. -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.map (algebraMap R K)).Δ = 1 := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W₀.map (algebraMap R K)).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact (val_eq_one_iff_exists_unit (R := R) _).mpr ⟨hΔ.unit, rfl⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨⟨hint1, fun D _ _ => ?_⟩⟩, hval⟩
  show valuation_Δ_aux R (D • W₀.map (algebraMap R K)) ≤
    valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀.map (algebraMap R K))).2

/-- The reduction of a minimal Weierstrass equation that comes from an integral equation is the
  image of the integral equation in the residue field. -/
lemma reduction_map_eq (W₀ : WeierstrassCurve R) [IsMinimal R (W₀.map (algebraMap R K))] :
    (W₀.map (algebraMap R K)).reduction R = W₀.map (residue R) := by
  have hIM : integralModel R (W₀.map (algebraMap R K)) = W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W₀.map (algebraMap R K))
  unfold reduction
  rw [hIM]

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring, computed on any integral model `W₀` with unit discriminant: it is `1 - a T + q T ^ 2`
  where `q` is the size of the residue field and `q + 1 - a` is the number of points of `W₀`
  over the residue field. -/
theorem localPolynomial_of_isUnit_disc (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K)
    (h : D • V = W₀.map (algebraMap R K)) :
    V.localPolynomial R =
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hmin, hval⟩ := isMinimal_of_isUnit_disc (K := K) W₀ hΔ
  have hgood : (W₀.map (algebraMap R K)).HasGoodReduction R := ⟨hval⟩
  have hell : (W₀.map (algebraMap R K)).IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R =
      ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) →
      W₂.HasGoodReduction R ∧ Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card ((W₀.map (algebraMap R K)).reduction R).toAffine.Point := by
    intro W₂ _ hW₂
    subst hW₂
    obtain ⟨h1, h2⟩ := goodReduction_of_isMinimal (R := R) (W := W₀.map (algebraMap R K))
      (C := (V.exists_isMinimal R).choose * D⁻¹)
    exact ⟨h1.mp hgood, h2⟩
  obtain ⟨hg, hc⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hg, hc, reduction_map_eq]
end MinimalInvariance

section Rationals
open IsDedekindDomain NumberField

/-- The residue field at the place of the rationals attached to a prime `p` is `ZMod p`. -/
lemma nonempty_residueField_equiv (P : Nat.Primes) :
    Nonempty (IsLocalRing.ResidueField
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) ≃+* ZMod (P : ℕ)) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
        ZMod ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := by
    intro v
    have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact ⟨(IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField⟩
  have h := key (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- A Weierstrass curve over the integers, mapped to a ring and then along a ring homomorphism:
  there is only one ring homomorphism from the integers to a ring. -/
lemma map_intCast_map {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) : (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The number of points of a Weierstrass curve is invariant under a ring isomorphism. The
  construction of the bijection is adapted from the reduction file quoted above. -/
lemma card_point_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (V : WeierstrassCurve A) :
    Nat.card (V.map (e : A →+* B)).toAffine.Point = Nat.card V.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : (e : A →+* B) (e.symm x) = x := e.apply_symm_apply x
            have hy : (e : A →+* B) (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

/-- The local polynomial of an elliptic curve over the rationals at a prime `p` not dividing the
  discriminant of an integral model `W`: it is `1 - a T + p T ^ 2` where `p + 1 - a` is the number
  of points of `W` modulo `p`. -/
theorem localPolynomial_at_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : D • E = W.map (Int.castRingHom ℚ)) (P : Nat.Primes)
    (hgood : ¬ ((P : ℕ) : ℤ) ∣ W.Δ) :
    (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm P :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((P : ℕ) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ)) *
            Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  obtain ⟨e⟩ := nonempty_residueField_equiv P
  have hP : Fact (Nat.Prime (P : ℕ)) := ⟨P.2⟩
  have hunit : IsUnit (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ := by
    rw [WeierstrassCurve.map_Δ, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hgood
    have h1 : e (IsLocalRing.residue _
        (Int.castRingHom (v.adicCompletionIntegers ℚ) W.Δ)) = 0 := by
      rw [h0, map_zero]
    rw [eq_intCast, map_intCast, map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have hE : (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.baseChange (v.adicCompletion ℚ) =
        (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
          (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
    change (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.map (algebraMap ℚ (v.adicCompletion ℚ)) = _
    rw [WeierstrassCurve.map_variableChange, h, map_intCast_map, map_intCast_map]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  rw [localPolynomial_of_isUnit_disc _ _ hunit _ hE]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (P : ℕ) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hpts : Nat.card ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
        Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point := by
    rw [map_intCast_map, ← card_point_map_ringEquiv e, map_intCast_map]
  rw [hq, hpts]

/-- The coefficients of the L-function at the powers of a prime `p` not dividing the discriminant
  of an integral model: the coefficient at `p` is given by the point count of the model modulo `p`
  and the coefficients at the powers of `p` satisfy the usual recurrence of order two. -/
theorem LFunction_of_not_dvd_disc (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  have hpoly := localPolynomial_at_prime E W D h ⟨p, hp⟩ hgood
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E ⟨p, hp⟩ k
  have hmul : ((1 - Polynomial.C ((p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one _ _ _ hmul
  have hp1 : E.LFunction p = (p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    have h2 := hpow 1
    rw [pow_one] at h2
    rw [h2, h1]
  refine ⟨hp1, fun k ↦ ?_⟩
  rw [hpow (k + 2), hpow (k + 1), hpow k, hp1]
  exact hrec k
end Rationals
end OMABridge

namespace OMAAE

/-- Good reduction: at a prime not dividing the discriminant of an integral model, the local factor of Mathlib's L-function is given by the point count of that model modulo p. -/
theorem bridge (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ) (h : C • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) :=
  OMABridge.LFunction_of_not_dvd_disc E W C h p hp hgood
end OMAAE

namespace OMACM

/-- The elliptic curve `y² = x³ - 4x` over the rationals (conductor 64, rank 0). -/
abbrev E4 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -4, 0⟩

/-- The same equation over the integers. Its discriminant is `2 ^ 12`. -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩

/-- The coefficients of the theta series: the sum of `a` over the pairs of integers `(a, b)` with
`a ^ 2 + b ^ 2 = n`, `a ≡ 1 (mod 4)` and `b` even. -/
noncomputable def cmCoeff (n : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0), v.1
end OMACM

section cmA_piece

namespace OMACM

/-- The discriminant of E4 is 4096, the twelfth power of 2. -/
lemma cmA_discr_E4 : E4.Δ = 4096 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve E4 is elliptic: its discriminant 4096 is a unit of the rationals. -/
theorem isElliptic_E4 : E4.IsElliptic :=
  ⟨by rw [cmA_discr_E4]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩
end OMACM
end cmA_piece

section cmB_piece

namespace OMACM

/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cmB_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime, the nonsingular points of the reduction of `W4` are
exactly the solutions of `y ^ 2 = x ^ 3 - 4 * x`. -/
theorem cmB_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cmB_ringChar_ne_two p hp2)
  have e1 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := by simp [WeierstrassCurve.map]
  have e2 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := by simp [WeierstrassCurve.map]
  have e3 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := by simp [WeierstrassCurve.map]
  have e4 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₄ = -4 := by simp [WeierstrassCurve.map]
  have e6 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := by simp [WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) ^ 3 * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h2)
    have : (2 : ZMod p) ^ 2 = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact pow_ne_zero 2 h2 this

section CharSum
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cmB_sum_ite_sq_eq (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  simp

/-- A character sum of an odd function vanishes when `χ (-1) = -1`. -/
theorem cmB_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

/-- The square of the quadratic character is the indicator of the nonzero elements. -/
theorem cmB_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

/-- The sum of the squares of the values of the quadratic character is `card F - 1`. -/
theorem cmB_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cmB_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

/-- The sum of `χ (k * (k + c))` over `k` is `-1` for nonzero `c`: for `k ≠ 0` the summand is
`χ (1 + c / k)`, and `k ↦ 1 + c / k` is a bijection of `F` (with `1 / 0 = 0`) sending `0`
to `1`. -/
theorem cmB_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

/-- The sum of `χ ((k + a) * (k + b))` over `k` is `card F - 1` if `a = b` and `-1`
otherwise. -/
theorem cmB_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cmB_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cmB_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

/-- Scaling of the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))` over `x`:
`J (k * t ^ 2) = χ t * J k` for nonzero `t` (substitute `x = t * z`). -/
theorem cmB_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The Jacobsthal sum `J 0` vanishes. -/
theorem cmB_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- An element with a nonzero value of the quadratic character is nonzero. -/
theorem cmB_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

/-- `(J k) ^ 2 = (J 1) ^ 2` for a nonzero square `k`. -/
theorem cmB_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cmB_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

/-- `(J k) ^ 2 = (J g) ^ 2` for non-squares `k` and `g`. -/
theorem cmB_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cmB_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cmB_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

/-- The second moment of the Jacobsthal sums: the sum of `(J k) ^ 2` over `k` is
`2 * card F * (card F - 1)` when `χ (-1) = 1`. -/
theorem cmB_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cmB_sum_char_add_mul_add hF]
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

/-- Jacobsthal: if `χ (-1) = 1` and `g` is a non-square, then
`(J 1) ^ 2 + (J g) ^ 2 = 4 * card F`. -/
theorem cmB_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cmB_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cmB_jac_sq_of_one h]
        ring
      · rw [h, cmB_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cmB_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h
end CharSum

/-- If a sum of two squares of integers is divisible by four then both integers are even. -/
theorem cmB_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

/-- Jacobsthal, final form: in a finite field `F` of odd characteristic with `χ (-1) = 1` there
are integers `A` and `B` with `A ^ 2 + B ^ 2 = card F` such that the sum of
`χ (x ^ 3 - 4 * x)` over `x` equals `-(2 * A)`. -/
theorem cmB_exists_sq_add_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) = -(2 * A) := by
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
  have hmain := cmB_jac_main hF hneg hg
  have h4 : quadraticChar F (-4) = 1 := by
    have : (-4 : F) = -1 * 2 ^ 2 := by ring
    rw [this, map_mul, hneg, quadraticChar_sq_one' (Ring.two_ne_zero hF), mul_one]
  have hS : ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) =
      ∑ x : F, quadraticChar F (x * (x ^ 2 + -4)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    ring
  rw [← cmB_jac_sq_of_one h4, ← hS] at hmain
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cmB_even_of_sq_add_sq hmain
  refine ⟨-A, B, ?_, ?_⟩
  · rw [hA, hB] at hmain
    linarith
  · rw [hA]
    ring

/-- The number of points of the reduction of `W4` modulo an odd prime `p` is
`p + 1` plus the sum of `χ (x ^ 3 - 4 * x)` over `x`. -/
theorem cmB_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - 4 * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => cmB_nonsingular_iff p hp2 xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p, ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - 4 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - 4 * x) + 1 := fun x => cmB_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem card_point_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p % 4 = 3 → Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have hcard := cmB_card_point_eq p hp2
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  ·
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) = 0 :=
      cmB_sum_char_odd hneg (fun x => x ^ 3 - 4 * x) (fun x => by ring)
    rw [hS, add_zero] at hcard
    exact_mod_cast hcard
  ·
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ := cmB_exists_sq_add_sq hF hneg
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    rw [hcard, hS]
    ring
end OMACM
end cmB_piece

section cmC_piece

namespace OMACM

section Generic
variable {α : Type*} [DecidableEq α]

/-- If a finite set is the disjoint union of blocks (given by a block function `orb`) whose
cardinalities are all divisible by `k`, then its cardinality is divisible by `k`. -/
theorem cmC_dvd_card_of_blocks (s : Finset α) (orb : α → Finset α) (k : ℕ)
    (hmem : ∀ x ∈ s, x ∈ orb x)
    (hsub : ∀ x ∈ s, orb x ⊆ s)
    (heq : ∀ x ∈ s, ∀ y ∈ orb x, orb y = orb x)
    (hcard : ∀ x ∈ s, k ∣ (orb x).card) : k ∣ s.card := by
  rw [Finset.card_eq_sum_card_image orb s]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have key : s.filter (fun a => orb a = orb x) = orb x := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyx⟩
      rw [← hyx]
      exact hmem y hy
    · intro hy
      exact ⟨hsub x hx hy, heq x hx y hy⟩
  rw [key]
  exact hcard x hx

/-- Let `n` and `t` be two commuting involutions preserving a finite set `s`, such that `n` and
`n ∘ t` have no fixed point in `s`. Then the number of elements of `s` which are not fixed by `t`
is divisible by `4`: these elements are partitioned into the orbits `{x, n x, t x, n (t x)}`. -/
theorem cmC_four_dvd_card_filter (s : Finset α) (n t : α → α)
    (hn : ∀ x, n (n x) = x) (ht : ∀ x, t (t x) = x) (hnt : ∀ x, t (n x) = n (t x))
    (hns : ∀ x ∈ s, n x ∈ s) (hts : ∀ x ∈ s, t x ∈ s)
    (h1 : ∀ x ∈ s, n x ≠ x) (h3 : ∀ x ∈ s, n (t x) ≠ x) :
    4 ∣ (s.filter (fun x => ¬ t x = x)).card := by
  apply cmC_dvd_card_of_blocks _ (fun x => {x, n x, t x, n (t x)})
  · intro x _
    exact Finset.mem_insert_self _ _
  · intro x hx y hy
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxs, hxt⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hxs, hxt⟩
    · refine ⟨hns _ hxs, ?_⟩
      rw [hnt]
      intro h
      apply hxt
      have h' := congrArg n h
      rwa [hn, hn] at h'
    · refine ⟨hts _ hxs, ?_⟩
      rw [ht]
      exact fun h => hxt h.symm
    · refine ⟨hns _ (hts _ hxs), ?_⟩
      rw [hnt, ht]
      intro h
      apply hxt
      have h' := congrArg n h
      rw [hn, hn] at h'
      exact h'.symm
  · intro x _ y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · ext z
      simp only [hn, hnt, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [hn, hnt, ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxs, hxt⟩ := hx
    have e : ({x, n x, t x, n (t x)} : Finset α).card = 4 := by
      rw [Finset.card_eq_four]
      refine ⟨x, n x, t x, n (t x), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · exact fun h => h1 x hxs h.symm
      · exact fun h => hxt h.symm
      · exact fun h => h3 x hxs h.symm
      · intro h
        apply h3 x hxs
        rw [← h, hn]
      · intro h
        apply hxt
        have h' := congrArg n h
        rw [hn, hn] at h'
        exact h'.symm
      · exact fun h => h1 (t x) (hts x hxs) h.symm
    rw [e]

/-- In a field, if a nonzero square times `a` is a square then `a` is a square. -/
theorem cmC_isSquare_of_sq_mul_eq_sq {F : Type*} [Field F] {a c r : F} (hc : c ≠ 0)
    (h : c ^ 2 * a = r ^ 2) : IsSquare a := by
  refine ⟨r / c, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc)]
  linear_combination h
end Generic

section Field
variable (p : ℕ) [Fact p.Prime]

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_two_ne_zero (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- `4` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_four_ne_zero (hp : p % 4 = 1) : (4 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

/-- There is a square root of `-1` modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_exists_sq_eq_neg_one (hp : p % 4 = 1) : ∃ i : ZMod p, i ^ 2 = -1 ∧ i ≠ 0 := by
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = -1 := by rw [hr]; ring
  refine ⟨r, hr2, ?_⟩
  rintro rfl
  have h1 : (1 : ZMod p) = 0 := by linear_combination hr2
  exact one_ne_zero h1

/-- Over `ZMod p` every solution of the equation is a nonsingular point. -/
theorem cmC_nonsingular_iff (hp : p % 4 = 1) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, eq_intCast, Int.cast_zero, zero_mul, add_zero,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, Int.reduceNeg,
    Int.cast_neg, Int.cast_ofNat, neg_mul, WeierstrassCurve.map_a₆, mul_zero, ne_eq, sub_zero]
  constructor
  · rintro ⟨h, _⟩
    rw [h]
    ring
  · intro h
    refine ⟨by rw [h]; ring, ?_⟩
    by_cases hy : y = 0
    · left
      intro h0
      subst hy
      have h32 : (2 : ZMod p) ^ 5 = 0 := by
        linear_combination 9 * x * h - (3 * x ^ 2 - 8) * h0
      exact pow_ne_zero 5 h2 h32
    · right
      intro h'
      apply hy
      have h2y : 2 * y = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h2y).resolve_left h2

/-- The points of the curve over `ZMod p` are the point at infinity and the solutions of the
equation: the number of points is one more than the number of solutions. -/
theorem cmC_card_point_eq (hp : p % 4 = 1) :
    Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point =
      (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card + 1 := by
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {v : ZMod p × ZMod p // v.2 ^ 2 = v.1 ^ 3 - 4 * v.1} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (cmC_nonsingular_iff p hp x y).mp h⟩
      invFun := fun o => match o with
        | none => .zero
        | some v => .some v.1.1 v.1.2 ((cmC_nonsingular_iff p hp v.1.1 v.1.2).mpr v.2)
      left_inv := by
        rintro (_ | _) <;> rfl
      right_inv := by
        rintro (_ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

/-- The first coordinate of a solution with nonzero second coordinate is nonzero. -/
theorem cmC_ne_zero_of_sq_eq {x y : ZMod p} (hy : y ^ 2 = x ^ 3 - 4 * x) (hy0 : y ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply hy0
  have h : y ^ 2 = 0 := by rw [hy]; ring
  exact (pow_eq_zero_iff two_ne_zero).mp h

/-- There are exactly three solutions with second coordinate zero. -/
theorem cmC_card_filter_zero (hp : p % 4 = 1) :
    ((Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0)).card = 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have key : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0) = {((0 : ZMod p), (0 : ZMod p)), (2, 0), (-2, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have h3 : x * ((x - 2) * (x + 2)) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact ⟨h4, rfl⟩
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · right
          left
          exact ⟨sub_eq_zero.mp h5, rfl⟩
        · right
          right
          exact ⟨eq_neg_of_add_eq_zero_left h5, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, rfl⟩ <;> ring
  rw [key, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    exact h2 (Prod.mk.inj h).1.symm
  · intro h
    have h5 : (0 : ZMod p) = -2 := (Prod.mk.inj h).1
    exact h2 (neg_eq_zero.mp h5.symm)
  · intro h
    have h5 : (2 : ZMod p) = -2 := (Prod.mk.inj h).1
    have h6 : (2 : ZMod p) * 2 = 0 := by linear_combination h5
    exact h2 (mul_self_eq_zero.mp h6)

/-- The number of solutions is three more than the number of solutions with nonzero second
coordinate. Here `S` is the set of the solutions with nonzero second coordinate. -/
theorem cmC_card_sol_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0) :
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card =
      3 + S.card := by
  have hSeq : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => ¬ v.2 = 0) = S := by
    ext v
    rw [hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq]
  rw [← Finset.card_filter_add_card_filter_not (fun v : ZMod p × ZMod p => v.2 = 0),
    cmC_card_filter_zero p hp, hSeq]

/-- Each first coordinate comes from exactly two solutions with nonzero second coordinate. Here
`S` is the set of the solutions with nonzero second coordinate and `X` is the set of their first
coordinates. -/
theorem cmC_card_solS_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p)) (X : Finset (ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0)
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    S.card = 2 * X.card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have hXeq : X = S.image Prod.fst := by
    ext x
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hy0⟩
      exact ⟨(x, y), (hS (x, y)).mpr ⟨hy, hy0⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hS v).mp hv⟩
  rw [hXeq, Finset.card_eq_sum_card_image Prod.fst S, mul_comm]
  apply Finset.sum_const_nat
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [hS] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have key : S.filter (fun a => a.1 = v.1) = {v, (v.1, -v.2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      subst h3
      have h3 : (b - v.2) * (b + v.2) = 0 := by linear_combination h1 - hv1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact Prod.ext rfl (sub_eq_zero.mp h4)
      · right
        exact Prod.ext rfl (eq_neg_of_add_eq_zero_left h4)
    · rintro (rfl | h)
      · exact ⟨⟨hv1, hv2⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨?_, neg_ne_zero.mpr hv2⟩, rfl⟩
        rw [← hv1]
        ring
  rw [key]
  apply Finset.card_pair
  intro h
  have h5 : v.2 = -v.2 := congrArg Prod.snd h
  have h6 : 2 * v.2 = 0 := by linear_combination h5
  exact hv2 ((mul_eq_zero.mp h6).resolve_left h2)

/-- A square root of `-1` is a square exactly when `p` is `1` modulo `8` (Euler criterion). -/
theorem cmC_isSquare_iff_mod_eight (hp : p % 4 = 1) (i : ZMod p) (hi : i ^ 2 = -1)
    (hi0 : i ≠ 0) : IsSquare i ↔ p % 8 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [ZMod.euler_criterion p hi0]
  have hk : p / 2 = 2 * (p / 4) := by omega
  rw [hk, pow_mul, hi]
  constructor
  · intro h
    by_contra hne
    have hodd : Odd (p / 4) := by
      rw [Nat.odd_iff]
      omega
    rw [hodd.neg_one_pow] at h
    apply h2
    linear_combination -h
  · intro h
    have heven : Even (p / 4) := by
      rw [Nat.even_iff]
      omega
    exact heven.neg_one_pow

/-- The number of elements of `X` fixed by `x ↦ -4 / x`: these are `2 * i` and `-(2 * i)` with
`i ^ 2 = -1` when `p % 8 = 1`, and there are none otherwise. Here `X` is the set of the first
coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_card_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    (X.filter (fun x => -4 / x = x)).card = if p % 8 = 1 then 2 else 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  have hsq := cmC_isSquare_iff_mod_eight p hp i hi hi0
  have hmem : ∀ x : ZMod p, x ∈ X.filter (fun x => -4 / x = x) ↔
      (x = 2 * i ∨ x = -(2 * i)) ∧ IsSquare i := by
    intro x
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨y, hy, hy0⟩, hx⟩
      have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
      have hx2 : x ^ 2 = -4 := by
        rw [div_eq_iff hx0] at hx
        linear_combination -hx
      have h3 : (x - 2 * i) * (x + 2 * i) = 0 := by linear_combination hx2 - 4 * hi
      rcases mul_eq_zero.mp h3 with h5 | h5
      · have hx' : x = 2 * i := sub_eq_zero.mp h5
        refine ⟨Or.inl hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y * i) h4
        linear_combination (-(i ^ 2)) * hy - 8 * i * (i ^ 2 - 2) * hi
      · have hx' : x = -(2 * i) := eq_neg_of_add_eq_zero_left h5
        refine ⟨Or.inr hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y) h4
        linear_combination -hy + 8 * i * hi
    · rintro ⟨hx, r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hi0
        rw [hr]
        ring
      rcases hx with rfl | rfl
      · refine ⟨⟨4 * i * r, ?_, mul_ne_zero (mul_ne_zero h4 hi0) hr0⟩, ?_⟩
        · linear_combination (-16 * i ^ 2) * hr + 8 * i * hi
        · rw [div_eq_iff (mul_ne_zero h2 hi0)]
          linear_combination -4 * hi
      · refine ⟨⟨4 * r, ?_, mul_ne_zero h4 hr0⟩, ?_⟩
        · linear_combination (-16) * hr + 8 * i * hi
        · rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2 hi0))]
          linear_combination -4 * hi
  by_cases h8 : p % 8 = 1
  · rw [if_pos h8]
    have hs : IsSquare i := hsq.mpr h8
    have key : X.filter (fun x => -4 / x = x) = {2 * i, -(2 * i)} := by
      ext x
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    rw [key]
    apply Finset.card_pair
    intro h
    have h5 : 2 * (2 * i) = 0 := by linear_combination h
    exact hi0 ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h2)).resolve_left h2)
  · rw [if_neg h8]
    have hs : ¬ IsSquare i := fun h => h8 (hsq.mp h)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hs ((hmem x).mp hx).2

/-- The number of elements of `X` not fixed by `x ↦ -4 / x` is divisible by `4`: they are
partitioned into the orbits `{x, -x, -4 / x, 4 / x}` of four distinct elements. Here `X` is the
set of the first coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_four_dvd_card_not_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    4 ∣ (X.filter (fun x => ¬ -4 / x = x)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  apply cmC_four_dvd_card_filter X (fun x => -x) (fun x => -4 / x)
  · intro x
    exact neg_neg x
  · intro x
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr h4)]
  · intro x
    ring
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    refine ⟨i * y, ?_, mul_ne_zero hi0 hy0⟩
    linear_combination y ^ 2 * hi - hy
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    refine ⟨4 * y * x⁻¹ ^ 2, ?_,
      mul_ne_zero (mul_ne_zero h4 hy0) (pow_ne_zero 2 (inv_ne_zero hx0))⟩
    linear_combination 16 * x⁻¹ ^ 4 * hy +
      (16 * x⁻¹ * (x ^ 2 * x⁻¹ ^ 2 + x * x⁻¹ + 1) - 64 * x⁻¹ ^ 3) * hxu
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    apply cmC_ne_zero_of_sq_eq p hy hy0
    have h5 : 2 * x = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h5).resolve_left h2
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    apply hy0
    have hx2 : x ^ 2 = 4 := by
      rw [neg_eq_iff_eq_neg, div_eq_iff hx0] at h
      linear_combination h
    have h5 : y ^ 2 = 0 := by
      rw [hy]
      linear_combination x * hx2
    exact (pow_eq_zero_iff two_ne_zero).mp h5
end Field

theorem card_point_mod_eight (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) - ((p : ℤ) - 1)) % 8 = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod p × ZMod p), ∀ v : ZMod p × ZMod p,
      v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0 :=
    ⟨Finset.univ.filter (fun v => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0), fun v => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ v)⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (ZMod p), ∀ x : ZMod p,
      x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0 :=
    ⟨S.image Prod.fst, fun x => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, (hS v).mp hv⟩
      · rintro ⟨y, hy⟩
        exact ⟨(x, y), (hS (x, y)).mpr hy, rfl⟩⟩
  have h1 := cmC_card_point_eq p hp
  have h2 := cmC_card_sol_eq p hp S hS
  have h3 := cmC_card_solS_eq p hp S X hS hX
  have h4 := cmC_four_dvd_card_not_fixed p hp X hX
  have h5 := cmC_card_fixed p hp X hX
  have h6 := Finset.card_filter_add_card_filter_not (s := X) (fun x => -4 / x = x)
  obtain ⟨m, hm⟩ := h4
  split_ifs at h5 with h8 <;> omega
end OMACM
end cmC_piece

section cmD_piece

namespace OMACM

/-- The pairs (a, b) with a = 1 mod 4 and b even are closed under Gaussian multiplication. -/
lemma cmD_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * c + -1 * b * d) % 4 = 1 ∧ (a * d + b * c) % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (4 * c' + 1) + -1 * (2 * b') * (2 * d')
      = 4 * (4 * (a' * c') + a' + c' - b' * d') + 1 := by ring
  have h2 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 2 * (4 * (a' * d') + d' + 4 * (b' * c') + b') := by ring
  rw [h1, h2]
  constructor <;> omega

/-- Cancellation: if (a, b) and the product (a, b) (c, d) are such pairs, then so is (c, d). -/
lemma cmD_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
    (h1 : (a * c + -1 * b * d) % 4 = 1) (h2 : (a * d + b * c) % 2 = 0) :
    c % 4 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e2 : (4 * a' + 1) * d + 2 * b' * c = 2 * (2 * (a' * d) + b' * c) + d := by ring
  rw [e2] at h2
  have hd : d % 2 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have e1 : (4 * a' + 1) * c + -1 * (2 * b') * (2 * d') = 4 * (a' * c - b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

/-- The norm a ^ 2 + b ^ 2 of such a pair is 1 mod 4. -/
lemma cmD_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

/-- The set of the Gaussian integers of norm n with real part 1 mod 4 and even imaginary part. -/
noncomputable def cmDSet (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

/-- Membership in the set: the box in the definition is large enough. -/
lemma cmD_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cmDSet n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cmDSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, h2, h3⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [Zsqrtd.norm_def] at h1
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    have hra : 0 ≤ α.re ^ 2 := sq_nonneg _
    have hrb : 0 ≤ α.im ^ 2 := sq_nonneg _
    have hn : α.re ^ 2 + α.im ^ 2 = n := by linarith
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hn, h2, h3⟩, rfl⟩ <;> linarith

/-- The coefficient is the sum of the real parts of the elements of the set. -/
lemma cmD_coeff_eq_sum (n : ℕ) : cmCoeff n = ∑ α ∈ cmDSet n, α.re := by
  unfold cmCoeff cmDSet
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- The sum of the elements of the set, as a Gaussian integer. -/
noncomputable def cmDSum (n : ℕ) : GaussianInt := ∑ α ∈ cmDSet n, α

/-- The real part of a finite sum of Gaussian integers. -/
lemma cmD_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- The coefficient is the real part of the sum of the elements of the set. -/
lemma cmD_sum_re (n : ℕ) : (cmDSum n).re = cmCoeff n := by
  rw [cmD_coeff_eq_sum, cmDSum, cmD_re_sum]

/-- The set is stable under complex conjugation. -/
lemma cmD_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cmDSet n) : star α ∈ cmDSet n := by
  rw [cmD_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

/-- The set is empty unless n is 1 mod 4. -/
lemma cmD_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cmDSet n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cmD_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cmD_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

/-- The coefficient vanishes unless n is 1 mod 4. -/
lemma cmD_coeff_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cmCoeff n = 0 := by
  rw [cmD_coeff_eq_sum, cmD_set_eq_empty h, Finset.sum_empty]

/-- A Gaussian integer is a unit exactly when its norm is one. -/
lemma cmD_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

/-- The units of the Gaussian integers are 1, -1, i, -i. -/
lemma cmD_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cmD_norm_eq_one_iff u).mpr hu
  rw [Zsqrtd.norm_def] at h
  obtain ⟨a, b⟩ := u
  simp only at h
  have ha1 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb1 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact absurd h (by norm_num)

/-- Two associated Gaussian integers with real part 1 mod 4 and even imaginary part are equal. -/
lemma cmD_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cmD_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, Zsqrtd.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega

/-- The only element of norm 1 in the sets is 1. -/
lemma cmD_set_one : cmDSet 1 = {1} := by
  ext α
  rw [cmD_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cmD_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cmD_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

/-- The sum over the elements of norm 1 is 1. -/
lemma cmD_sum_one : cmDSum 1 = 1 := by
  rw [cmDSum, cmD_set_one, Finset.sum_singleton]

/-- The sets are closed under multiplication. -/
lemma cmD_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet m) (hγ : γ ∈ cmDSet n) :
    β * γ ∈ cmDSet (m * n) := by
  rw [cmD_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cmD_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

/-- Cancellation: if β of norm k and β γ of norm k m are in the sets, so is γ, of norm m. -/
lemma cmD_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet k)
    (h : β * γ ∈ cmDSet (k * m)) : γ ∈ cmDSet m := by
  rw [cmD_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cmD_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cmD_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

/-- The sets are closed under powers. -/
lemma cmD_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cmDSet n) (k : ℕ) :
    β ^ k ∈ cmDSet (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cmD_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cmD_mul_mem ih hβ

/-- A Gaussian integer whose norm is a prime number is prime. -/
lemma cmD_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cmD_norm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : a.norm * b.norm = p := by rw [← Zsqrtd.norm_mul, ← hab, h]
    have hn' : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · right
      rw [h1] at hn'
      have h2 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp h2

/-- An element of the sets whose norm is a prime number is not divisible by its conjugate. -/
lemma cmD_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cmD_star_mem hw
  rw [cmD_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cmD_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cmD_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

/-- The elements of norm p ^ (k + 1) are w ^ (k + 1) and star w times the elements of norm p ^ k. -/
lemma cmD_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSet (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cmDSet (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cmDSet (p ^ (k + 1)) := cmD_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cmD_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cmD_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cmD_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact Dvd.intro_left _ rfl
      have h1 : star w ^ (k + 1) ∣ star α := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * star c := by
        have e := congrArg star hc
        rw [star_star, star_mul', star_pow, star_star] at e
        exact e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := cmD_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cmD_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cmD_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cmD_mul_mem hs hβ

/-- The corresponding formula for the sums. -/
lemma cmD_sum_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSum (p ^ (k + 1)) = w ^ (k + 1) + star w * cmDSum (p ^ k) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cmDSet (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cmD_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cmDSet (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold cmDSum
  rw [cmD_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum]

/-- The sum for a prime p is the trace of any element of the sets of norm p. -/
lemma cmD_sum_prime {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    cmDSum p = w + star w := by
  have hs := cmD_sum_succ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, cmD_sum_one, mul_one] at hs
  exact hs

theorem cmCoeff_prime_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) : cmCoeff p = 0 := by
  have _ := hp
  apply cmD_coeff_eq_zero
  omega

theorem cmCoeff_prime_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (A B : ℤ) (hA : A % 4 = 1)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p) : cmCoeff p = 2 * A := by
  have _ := h1
  have hw : (⟨A, B⟩ : GaussianInt) ∈ cmDSet p := by
    rw [cmD_mem_set]
    refine ⟨?_, hA, hB⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  rw [← cmD_sum_re, cmD_sum_prime hp hw]
  simp only [Zsqrtd.re_add, Zsqrtd.re_star]
  ring
end OMACM
end cmD_piece

section cmE_piece

namespace OMACME
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Two minimal Weierstrass equations of an elliptic curve over a discrete valuation ring are
  related by a variable change whose parameter `u` has valuation `1`. -/
lemma val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hΔ0 : v W.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (W.isElliptic_iff.mp hE).ne_zero
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
    exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
  have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
  rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
  · exfalso
    have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this
  · exact heq
  · exfalso
    have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
      pow_lt_pow_left₀ hgt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring is `1` as soon as some minimal Weierstrass equation `W` of `V` has additive reduction, in
  the sense that the valuations of its discriminant and of its invariant `c₄` are smaller
  than `1`: the minimal equation chosen by Mathlib is related to `W` by a variable change whose
  parameter `u` has valuation `1`, so it has the same two valuations. The comparison of the two
  minimal equations follows the proof of the lemma localPolynomial_of_isUnit_disc of the file
  bridge_final.lean of the same project. -/
theorem localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
    (W : WeierstrassCurve K) [IsMinimal R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1)
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1)
    (D : VariableChange K) (h : D • V = W) :
    V.localPolynomial R = 1 := by
  have hell : W.IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R = ((V.exists_isMinimal R).choose * D⁻¹) • W := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ < 1 := by
    intro W₂ _ hW₂
    subst hW₂
    have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((((V.exists_isMinimal R).choose * D⁻¹).u : Kˣ) : K) = 1 :=
      val_u_eq_one_of_isMinimal (R := R) (W := W) (C := (V.exists_isMinimal R).choose * D⁻¹)
    constructor
    · rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hΔ
    · rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hc₄
  obtain ⟨h1, h2⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg (fun hg => h1.ne hg.goodReduction),
    if_neg (fun hs => h2.ne hs.multiplicativeReduction),
    if_neg (fun hm => h2.ne hm.multiplicativeReduction)]

/-- In a discrete valuation ring with uniformizer `2`, the nonunits are the multiples of `2`. -/
lemma not_isUnit_iff_two_dvd (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (x : R) :
    ¬ IsUnit x ↔ (2 : R) ∣ x := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, h2, Ideal.mem_span_singleton]

/-- The invariant `c₄` of a Weierstrass equation over a discrete valuation ring with uniformizer
  `2` is a unit or a multiple of `16`: its order is never `2`. -/
lemma isUnit_c₄_or_sixteen_dvd_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₁ : WeierstrassCurve R) : IsUnit W₁.c₄ ∨ (16 : R) ∣ W₁.c₄ := by
  by_cases ha : IsUnit W₁.a₁
  · left
    by_contra hc
    obtain ⟨d, hd⟩ := (not_isUnit_iff_two_dvd h2 _).mp hc
    have h4 : ¬ IsUnit (W₁.a₁ ^ 4) := by
      rw [not_isUnit_iff_two_dvd h2]
      refine ⟨d - 4 * W₁.a₁ ^ 2 * W₁.a₂ - 8 * W₁.a₂ ^ 2 + 24 * W₁.a₄ + 12 * W₁.a₁ * W₁.a₃, ?_⟩
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hd
      linear_combination hd
    exact h4 (ha.pow 4)
  · right
    obtain ⟨a, ha'⟩ := (not_isUnit_iff_two_dvd h2 _).mp ha
    refine ⟨(a ^ 2 + W₁.a₂) ^ 2 - 3 * (W₁.a₄ + a * W₁.a₃), ?_⟩
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha']
    ring
end MinimalInvariance

section Rationals
open IsDedekindDomain NumberField

/-- The maximal ideal of the completed integers at a finite place of the rationals is generated
  by the corresponding prime number: transport of the same statement for the `p`-adic integers
  of Mathlib. -/
lemma maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set e : v.adicCompletionIntegers ℚ ≃+*
      ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
    ← MulEquiv.isUnit_map (f := e), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast e, map_dvd_iff]

/-- The maximal ideal of the completed integers at the place of the rationals attached to a
  prime number `p` is generated by `p`. -/
lemma maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- The maximal ideal of the completed integers at the place `2` of the rationals is generated
  by `2`. -/
lemma maximalIdeal_two :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = Ideal.span {2} := by
  have h := maximalIdeal_adicCompletionIntegers_symm ⟨2, Nat.prime_two⟩
  rw [h, Nat.cast_ofNat]
end Rationals
end OMACME
end cmE_piece

namespace OMACM

theorem W4_map_eq : W4.map (Int.castRingHom ℚ) = E4 := by
  ext <;> simp [W4]

theorem W4_Δ : W4.Δ = 4096 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem not_dvd_W4_Δ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ W4.Δ := by
  rw [W4_Δ]
  intro h
  have h' : p ∣ 2 ^ 12 := by
    have : (p : ℤ) ∣ ((2 ^ 12 : ℕ) : ℤ) := by simpa using h
    exact Int.natCast_dvd_natCast.mp this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))

/-- The coefficient of the L-function of `E4` at an odd prime. -/
theorem LFunction_E4_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : E4.LFunction p = cmCoeff p := by
  haveI := isElliptic_E4
  haveI : Fact p.Prime := ⟨hp⟩
  have hb := (OMAAE.bridge E4 W4 1 (by rw [one_smul, W4_map_eq]) p hp (not_dvd_W4_Δ hp hp2)).1
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 := hp.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exact absurd ((h2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm hp2
      · exact h
    omega
  rcases hmod with h1 | h3
  · obtain ⟨A, B, hAB, hN⟩ := (card_point_mod p hp2).2 h1
    have h8 := card_point_mod_eight p h1
    rw [hN] at h8
    have hA4 : A % 4 = 1 := by omega
    have hp1 : (p : ℤ) % 4 = 1 := by omega
    have hB2 : B % 2 = 0 := by
      have hA2 : A % 2 = 1 := by omega
      have hsq : (A ^ 2 + B ^ 2) % 2 = 1 := by rw [hAB]; omega
      rcases Int.emod_two_eq_zero_or_one B with hB | hB
      · exact hB
      · exfalso
        have e1 : A ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hA2]; norm_num
        have e2 : B ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hB]; norm_num
        omega
    rw [hb, hN, cmCoeff_prime_one hp h1 A B hA4 hB2 hAB]
    ring
  · have hN := (card_point_mod p hp2).1 h3
    rw [hb, hN, cmCoeff_prime_three hp h3]
    push_cast
    ring
end OMACM

namespace OMACM2

/-- The equation `y² = x³ - 4x` over the integers (used for comparison). -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩
end OMACM2

section cm2B_piece

namespace OMACM2

section CharSum
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A character sum of an odd function vanishes when `χ (-1) = -1`. -/
theorem cm2B_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

/-- The square of the quadratic character is the indicator of the nonzero elements. -/
theorem cm2B_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

/-- The sum of the squares of the values of the quadratic character is `card F - 1`. -/
theorem cm2B_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cm2B_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

/-- The sum of `χ (k * (k + c))` over `k` is `-1` for nonzero `c`: for `k ≠ 0` the summand is
`χ (1 + c / k)`, and `k ↦ 1 + c / k` is a bijection of `F` (with `1 / 0 = 0`) sending `0`
to `1`. -/
theorem cm2B_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

/-- The sum of `χ ((k + a) * (k + b))` over `k` is `card F - 1` if `a = b` and `-1`
otherwise. -/
theorem cm2B_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cm2B_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cm2B_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

/-- Scaling of the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))` over `x`:
`J (k * t ^ 2) = χ t * J k` for nonzero `t` (substitute `x = t * z`). -/
theorem cm2B_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The Jacobsthal sum `J 0` vanishes. -/
theorem cm2B_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- An element with a nonzero value of the quadratic character is nonzero. -/
theorem cm2B_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

/-- `(J k) ^ 2 = (J 1) ^ 2` for a nonzero square `k`. -/
theorem cm2B_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cm2B_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

/-- `(J k) ^ 2 = (J g) ^ 2` for non-squares `k` and `g`. -/
theorem cm2B_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cm2B_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

/-- The second moment of the Jacobsthal sums: the sum of `(J k) ^ 2` over `k` is
`2 * card F * (card F - 1)` when `χ (-1) = 1`. -/
theorem cm2B_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cm2B_sum_char_add_mul_add hF]
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

/-- Jacobsthal: if `χ (-1) = 1` and `g` is a non-square, then
`(J 1) ^ 2 + (J g) ^ 2 = 4 * card F`. -/
theorem cm2B_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cm2B_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cm2B_jac_sq_of_one h]
        ring
      · rw [h, cm2B_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cm2B_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h
end CharSum

/-- If a sum of two squares of integers is divisible by four then both integers are even. -/
theorem cm2B_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

/-- Jacobsthal, final form for an arbitrary nonzero coefficient: in a finite field `F` of odd
characteristic with `χ (-1) = 1`, for every nonzero `k` there are integers `A` and `B` with
`A ^ 2 + B ^ 2 = card F` such that the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))`
over `x`, equals `-(2 * A)`. -/
theorem cm2B_exists_sq_add_sq_jac {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {k : F} (hk : k ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) = -(2 * A) := by
  rcases quadraticChar_dichotomy hk with h | h
  ·
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hmain := cm2B_jac_main hF hneg hg
    rw [← cm2B_jac_sq_of_one h] at hmain
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
  ·
    have hmain := cm2B_jac_main hF hneg h
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
end OMACM2
end cm2B_piece

section cm2C_piece

namespace OMACM2

/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cm2C_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime not dividing `d`, the nonsingular points of the reduction
of `y ^ 2 = x ^ 3 - d * x` are exactly the solutions of this equation. -/
theorem cm2C_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 - (d : ZMod p) * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have e1 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = -(d : ZMod p) := Int.cast_neg d
  have e6 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := map_zero (Int.castRingHom (ZMod p))
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) * (d : ZMod p) * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hd)
    have : (d : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact hd this

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cm2C_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

/-- The number of points of the reduction of `y ^ 2 = x ^ 3 - d * x` modulo an odd prime `p` not
dividing `d` is `p + 1` plus the sum of `χ (x ^ 3 - d * x)` over `x`. -/
theorem cm2C_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have e : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => cm2C_nonsingular_iff p hp2 d hd xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - (d : ZMod p) * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) + 1 := fun x => cm2C_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- The sum of `x ^ k` over a finite field of cardinality `q`, for a positive exponent `k`, is
`-1` if `q - 1` divides `k` and `0` otherwise. -/
theorem cm2C_sum_pow_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : Finset.univ.map φ = Finset.univ \ {(0 : F)} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, φ, Function.Embedding.coeFn_mk]
    exact isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by
        rw [← hφ, Finset.sum_map]
        rfl
    _ = if Fintype.card F - 1 ∣ k then -1 else 0 := FiniteField.sum_pow_units F k

/-- In a finite field with `4 * e + 1` elements, the sum of `(x ^ 3 - D * x) ^ (2 * e)` over `x`
is `-(2 * e choose e) * (-D) ^ e`. -/
theorem cm2C_sum_cubic_pow {F : Type*} [Field F] [Fintype F] (D : F) (e : ℕ)
    (hq : Fintype.card F = 4 * e + 1) :
    ∑ x : F, (x ^ 3 - D * x) ^ (2 * e) = -(((2 * e).choose e : ℕ) : F) * (-D) ^ e := by
  have he : 0 < e := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h1 : ∀ x : F, (x ^ 3 - D * x) ^ (2 * e) = ∑ j ∈ Finset.range (2 * e + 1),
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) := by
    intro x
    have hx : x ^ 3 - D * x = x * (x ^ 2 + -D) := by ring
    rw [hx, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul x 2 j]
    ring
  have h2 : ∀ j ∈ Finset.range (2 * e + 1), ∑ x : F,
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) =
      if j = e then -(((2 * e).choose e : ℕ) : F) * (-D) ^ e else 0 := by
    intro j hj
    have hj' : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, cm2C_sum_pow_eq _ (by omega), hq, Nat.add_sub_cancel]
    by_cases hje : j = e
    · subst hje
      have hdvd : 4 * j ∣ 2 * j + 2 * j := ⟨1, by omega⟩
      have hsub : 2 * j - j = j := by omega
      rw [if_pos rfl, if_pos hdvd, hsub]
      ring
    · have hdvd : ¬ 4 * e ∣ 2 * e + 2 * j := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have : 4 * e * 2 ≤ 4 * e * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      rw [if_neg hje, if_neg hdvd, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - d * x` modulo a prime `p = 1 mod 4` not dividing
`d`, read in `ZMod p`: it is `(2 * e choose e) * (-d) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ((((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have hq : Fintype.card (ZMod p) = 4 * ((p - 1) / 4) + 1 := by
    rw [ZMod.card]
    omega
  have hsum : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) : ℤ) : ZMod p) =
      -(((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
    rw [Int.cast_sum, ← cm2C_sum_cubic_pow (d : ZMod p) ((p - 1) / 4) hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
    congr 1
    omega
  have hsub : (p : ℤ) + 1 - ((p : ℤ) + 1 +
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x)) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by ring
  rw [cm2C_card_point_eq p hp2 d hd, hsub, Int.cast_neg, hsum]
  ring

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - 4 * x` modulo a prime `p = 1 mod 4`, read in
`ZMod p`: it is `(2 * e choose e) * (-4) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_W4 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * (-4) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have hc : ((4 : ℤ) : ZMod p) = 4 := Int.cast_ofNat 4
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have h := cm2C_trace_eq p hp 4 (by rw [hc]; exact h4)
  rw [hc] at h
  exact h
end OMACM2
end cm2C_piece

section cm2D_piece

namespace OMACM2

/-- The square of an integer modulo 16 depends only on the integer modulo 8. -/
theorem cm2D_sq_emod_sixteen (x : ℤ) : x ^ 2 % 16 = (x % 8) ^ 2 % 16 := by
  have h : x ^ 2 = (x % 8) ^ 2 + 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) := by
    have h8 : x = 8 * (x / 8) + x % 8 := by omega
    generalize x / 8 = q at h8 ⊢
    generalize x % 8 = r at h8 ⊢
    rw [h8]
    ring
  rw [h, Int.add_mul_emod_self_left]

/-- `A ^ 2 + B ^ 2` modulo 16 in terms of `A` and `B` modulo 8. -/
theorem cm2D_emod_sixteen (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (p : ℤ) % 16 = ((A % 8) ^ 2 + (B % 8) ^ 2) % 16 := by
  have hA' : A ^ 2 ≡ (A % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen A
  have hB' : B ^ 2 ≡ (B % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen B
  have h' := hA'.add hB'
  rw [h] at h'
  exact h'

/-- If `p = A ^ 2 + B ^ 2` with `A ≡ 1 (mod 4)` and `B` even then `p ≡ 1 (mod 4)`. -/
theorem cm2D_mod_four (p : ℕ) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : p % 4 = 1 := by
  have h16 := cm2D_emod_sixteen p A B h
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  have hB8 : B % 8 = 0 ∨ B % 8 = 2 ∨ B % 8 = 4 ∨ B % 8 = 6 := by omega
  rcases hA8 with hA8 | hA8 <;> rcases hB8 with hB8 | hB8 | hB8 | hB8 <;>
    rw [hA8, hB8] at h16 <;> norm_num at h16 <;> omega

/-- If `A ^ 2 + B ^ 2 = p` then the sum of the two squares vanishes in `ZMod p`. -/
theorem cm2D_cast_sq_add_sq (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h'
  rw [h', ZMod.natCast_self]

/-- If `p = A ^ 2 + B ^ 2` is prime then `p` does not divide `A`. -/
theorem cm2D_intCast_ne_zero (p : ℕ) [Fact p.Prime] (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ≠ 0 := by
  intro hA0
  have hp : p.Prime := Fact.out
  have hsum := cm2D_cast_sq_add_sq p A B h
  have hB0 : (B : ZMod p) = 0 := by
    rw [hA0] at hsum
    simpa using hsum
  have hdA : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
  have hdB : (p : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0
  have hd : (p : ℤ) ^ 2 ∣ A ^ 2 + B ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hdA 2) (pow_dvd_pow_of_dvd hdB 2)
  rw [h] at hd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hle := Int.le_of_dvd (by omega) hd
  nlinarith

/-- `2` is nonzero modulo a prime `p ≡ 1 (mod 4)`. -/
theorem cm2D_two_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hp : p.Prime := Fact.out
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  have hle := Nat.le_of_dvd (by norm_num) h2'
  have := hp.two_le
  omega

/-- If `p = A ^ 2 + B ^ 2` is a prime `≡ 1 (mod 4)` then `p` does not divide `A + B`. -/
theorem cm2D_add_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (A B : ℤ)
    (h : A ^ 2 + B ^ 2 = p) : ((A + B : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have ha := cm2D_intCast_ne_zero p A B h
  have hsum := cm2D_cast_sq_add_sq p A B h
  push_cast at h0
  have hb : (B : ZMod p) = -(A : ZMod p) := by linear_combination h0
  rw [hb] at hsum
  have h2 : (2 : ZMod p) * (A : ZMod p) ^ 2 = 0 := by linear_combination hsum
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact cm2D_two_ne_zero p hp4 h3
  · exact ha ((pow_eq_zero_iff two_ne_zero).mp h3)

/-- A Jacobi symbol `(c / n)` with `c` a square modulo `n` and coprime to `n` is `1`. -/
theorem cm2D_jacobiSym_eq_one {c y : ℤ} {n : ℕ} (hc : c % n = y ^ 2 % n) (hg : c.gcd n = 1) :
    jacobiSym c n = 1 := by
  have hne : jacobiSym c n ≠ 0 := jacobiSym.ne_zero hg
  rw [jacobiSym.mod_left' hc, jacobiSym.pow_left] at hne ⊢
  rcases jacobiSym.trichotomy y n with h | h | h
  · rw [h] at hne
    exact absurd (by norm_num) hne
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- Quadratic reciprocity: for a prime `p ≡ 1 (mod 4)` and an odd integer `N`,
the Legendre symbol `(N / p)` is the Jacobi symbol `(p / |N|)`. -/
theorem cm2D_legendreSym_eq_jacobiSym (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (N : ℤ)
    (hN : N % 2 = 1) : legendreSym p N = jacobiSym p N.natAbs := by
  have hodd : Odd N.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr hN)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
  rcases Int.natAbs_eq N with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4, one_mul]

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then `A` is a square
modulo `p`: the Legendre symbol `(A / p)` is `(p / |A|) = (B ^ 2 / |A|) = 1`. -/
theorem cm2D_legendreSym_left (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : legendreSym p A = 1 := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 A (by omega)]
  refine cm2D_jacobiSym_eq_one (y := B) ?_ ?_
  · have hd : (A.natAbs : ℤ) ∣ (p : ℤ) - B ^ 2 := by
      rw [← h, add_sub_cancel_right]
      exact Int.natAbs_dvd.mpr (dvd_pow_self A two_ne_zero)
    exact (Int.modEq_iff_dvd.mpr hd).symm
  · rw [Int.gcd_natCast_natCast]
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_
    exact cm2D_intCast_ne_zero p A B h
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (Int.natCast_dvd.mpr hd))

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then the Legendre symbol
of `A + B` modulo `p` is the value of `χ₈` at `|A + B|`: it is `(p / |A + B|)`, and
`(2 * p / |A + B|) = ((A - B) ^ 2 / |A + B|) = 1`. -/
theorem cm2D_legendreSym_add (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    legendreSym p (A + B) = ZMod.χ₈ ((A + B).natAbs : ZMod 8) := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  have hodd : Odd (A + B).natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 (A + B) (by omega), ← jacobiSym.at_two hodd]
  have h1 : jacobiSym (2 * (p : ℤ)) (A + B).natAbs = 1 := by
    refine cm2D_jacobiSym_eq_one (y := A - B) ?_ ?_
    · have hd : ((A + B).natAbs : ℤ) ∣ 2 * (p : ℤ) - (A - B) ^ 2 := by
        have e : 2 * (p : ℤ) - (A - B) ^ 2 = (A + B) ^ 2 := by
          rw [← h]
          ring
        rw [e]
        exact Int.natAbs_dvd.mpr (dvd_pow_self _ two_ne_zero)
      exact (Int.modEq_iff_dvd.mpr hd).symm
    · have e : (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) := by norm_cast
      rw [e, Int.gcd_natCast_natCast]
      refine Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hodd)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_)
      exact cm2D_add_ne_zero p hp4 A B h
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (A + B) p).mpr (Int.natCast_dvd.mpr hd))
  rw [jacobiSym.mul_left] at h1
  rcases jacobiSym.trichotomy 2 (A + B).natAbs with h2 | h2 | h2 <;>
    rcases jacobiSym.trichotomy p (A + B).natAbs with h3 | h3 | h3 <;>
    rw [h2, h3] at h1 ⊢ <;> norm_num at h1

/-- The value of `χ₈` at the absolute value of an odd integer. -/
theorem cm2D_chi_eight (N : ℤ) :
    (N % 8 = 1 ∨ N % 8 = 7 → ZMod.χ₈ (N.natAbs : ZMod 8) = 1) ∧
    (N % 8 = 3 ∨ N % 8 = 5 → ZMod.χ₈ (N.natAbs : ZMod 8) = -1) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  constructor
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7 := by omega
    rw [if_neg h1, if_pos h2]
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : ¬ (N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7) := by omega
    rw [if_neg h1, if_neg h2]

/-- The algebraic heart of Dirichlet's proof, in an arbitrary field: if `a ^ 2 + b ^ 2 = 0`,
`a ≠ 0`, `a ^ (2 * e) = 1` and `(a + b) ^ (2 * e) = s`, then `2 ^ e` is determined by `s` and
by `e` modulo 4. -/
theorem cm2D_field {F : Type*} [Field F] {a b s : F} {e : ℕ} (ha : a ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 0) (h1 : (a + b) ^ (2 * e) = s) (h2 : a ^ (2 * e) = 1) :
    (e % 4 = 0 → (2 : F) ^ e = s) ∧ (e % 4 = 2 → (2 : F) ^ e = -s) ∧
    (e % 4 = 1 → (2 : F) ^ e * a = -s * b) ∧ (e % 4 = 3 → (2 : F) ^ e * a = s * b) := by
  obtain ⟨f, hf⟩ : ∃ f : F, b = f * a := ⟨b / a, by field_simp⟩
  have hf2 : f ^ 2 = -1 := by
    have h0 : a ^ 2 * (f ^ 2 + 1) = 0 := by
      rw [hf] at hab
      linear_combination hab
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) ha
    · linear_combination h
  have hf4 : f ^ 4 = 1 := by linear_combination (f ^ 2 - 1) * hf2
  have key : (2 : F) ^ e * f ^ e = s := by
    have hsq : (a + b) ^ 2 = 2 * f * a ^ 2 := by
      rw [hf] at hab ⊢
      linear_combination hab
    rw [pow_mul, hsq, mul_pow, mul_pow, ← pow_mul, h2, mul_one] at h1
    exact h1
  have hfe : ∀ r, e % 4 = r → f ^ e = f ^ r := by
    intro r hr
    have he : e = 4 * (e / 4) + r := by omega
    rw [he, pow_add, pow_mul, hf4, one_pow, one_mul]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [hfe 0 he, pow_zero, mul_one] at key
    exact key
  · rw [hfe 2 he, hf2] at key
    linear_combination -key
  · rw [hfe 1 he, pow_one] at key
    rw [hf]
    linear_combination (-(f * a)) * key + (2 : F) ^ e * a * hf2
  · rw [hfe 3 he] at key
    rw [hf]
    linear_combination (f * a) * key - (2 : F) ^ e * a * hf4

theorem two_pow_quarter (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    (B % 8 = 0 → (2 : ZMod p) ^ ((p - 1) / 4) = 1) ∧
    (B % 8 = 4 → (2 : ZMod p) ^ ((p - 1) / 4) = -1) ∧
    (B % 8 = 2 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = (B : ZMod p)) ∧
    (B % 8 = 6 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = -(B : ZMod p)) := by
  have hp4 := cm2D_mod_four p A B hA hB h
  have hpe : p / 2 = 2 * ((p - 1) / 4) := by omega
  have ha := cm2D_intCast_ne_zero p A B h
  have hab := cm2D_cast_sq_add_sq p A B h
  have h2 : (A : ZMod p) ^ (2 * ((p - 1) / 4)) = 1 := by
    rw [← hpe, ← legendreSym.eq_pow, cm2D_legendreSym_left p A B hA hB h, Int.cast_one]
  have h1 : ((A : ZMod p) + (B : ZMod p)) ^ (2 * ((p - 1) / 4)) =
      ((ZMod.χ₈ ((A + B).natAbs : ZMod 8) : ℤ) : ZMod p) := by
    rw [← hpe, ← Int.cast_add, ← legendreSym.eq_pow, cm2D_legendreSym_add p A B hA hB h]
  obtain ⟨c0, c2, c1, c3⟩ := cm2D_field ha hab h1 h2
  have h16 := cm2D_emod_sixteen p A B h
  have hchi := cm2D_chi_eight (A + B)
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  refine ⟨fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_⟩
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.1 (by omega), Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.1 (by omega), Int.cast_one]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.1 (by omega), Int.cast_one, one_mul]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.1 (by omega), Int.cast_one, neg_mul, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_mul, one_mul]
end OMACM2
end cm2D_piece

section cm2K_piece

namespace OMACM2

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cm2K_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- A prime `p` with `p % 4 = 1` is at least `5`. -/
theorem cm2K_five_le (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : 5 ≤ p := by
  have h2 := (Fact.out : p.Prime).two_le
  omega

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x ≡ u` modulo `p`, then `x = u`:
indeed `(x - u) ^ 2 ≤ 2 * (x ^ 2 + u ^ 2) ≤ 4 * p < p ^ 2`. -/
theorem cm2K_eq_of_dvd_sub {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (p : ℤ) ∣ x - u) : x = u := by
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : (x - u) ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (x + u), sq_nonneg y, sq_nonneg v]
  have habs : |x - u| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  have h0 : x - u = 0 := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x`, `u` have the same image in
`ZMod p`, then `x = u`. -/
theorem cm2K_eq_of_intCast_eq {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = (u : ZMod p)) : x = u := by
  apply cm2K_eq_of_dvd_sub hp5 hx hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd, sub_self]

/-- If `x ^ 2 + y ^ 2 = p` with `p ≥ 5` and `y ≠ 0`, then `y` is nonzero modulo `p`:
indeed `y ^ 2 ≤ p < p ^ 2`. -/
theorem cm2K_intCast_ne_zero {p : ℕ} (hp5 : 5 ≤ p) {x y : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hy : y ≠ 0) : (y : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : y ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg x]
  have habs : |y| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  exact hy (Int.eq_zero_of_abs_lt_dvd h0 habs)

/-- If `A ^ 2 + B ^ 2 = p` then `A ^ 2 + B ^ 2 = 0` in `ZMod p`. -/
theorem cm2K_sq_add_sq_eq_zero {p : ℕ} {A B : ℤ} (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have e : ((A ^ 2 + B ^ 2 : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) := by rw [h]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at e
  exact e
end OMACM2
end cm2K_piece

section cm2E_piece

namespace OMACM2

/-- The pairs (a, b) with a = 1 mod 4 and b even are closed under Gaussian multiplication. -/
lemma cm2E_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * c + -1 * b * d) % 4 = 1 ∧ (a * d + b * c) % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (4 * c' + 1) + -1 * (2 * b') * (2 * d')
      = 4 * (4 * (a' * c') + a' + c' - b' * d') + 1 := by ring
  have h2 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 2 * (4 * (a' * d') + d' + 4 * (b' * c') + b') := by ring
  rw [h1, h2]
  constructor <;> omega

/-- The imaginary part of a product of two such pairs is the sum of the imaginary parts
modulo 8. -/
lemma cm2E_mod_eight {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * d + b * c) % 8 = (b + d) % 8 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 8 * (a' * d' + b' * c') + (2 * b' + 2 * d') := by ring
  rw [h1]
  omega

/-- Cancellation: if (a, b) and the product (a, b) (c, d) are such pairs, then so is (c, d). -/
lemma cm2E_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
    (h1 : (a * c + -1 * b * d) % 4 = 1) (h2 : (a * d + b * c) % 2 = 0) :
    c % 4 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e2 : (4 * a' + 1) * d + 2 * b' * c = 2 * (2 * (a' * d) + b' * c) + d := by ring
  rw [e2] at h2
  have hd : d % 2 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have e1 : (4 * a' + 1) * c + -1 * (2 * b') * (2 * d') = 4 * (a' * c - b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

/-- The norm a ^ 2 + b ^ 2 of such a pair is 1 mod 4. -/
lemma cm2E_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

/-- If a ^ 2 + b ^ 2 is odd then exactly one of a, b is odd. -/
lemma cm2E_mod_parity {a b : ℤ} (h : (a * a - -1 * b * b) % 2 = 1) :
    (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have e : (2 * a') * (2 * a') - -1 * (2 * b') * (2 * b')
        = 2 * (2 * (a' * a') + 2 * (b' * b')) := by ring
    rw [e] at h
    omega
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl ⟨ha, hb⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have e : (2 * a' + 1) * (2 * a' + 1) - -1 * (2 * b' + 1) * (2 * b' + 1)
        = 2 * (2 * (a' * a') + 2 * a' + 2 * (b' * b') + 2 * b' + 1) := by ring
    rw [e] at h
    omega

/-- The unit `i ^ (b / 2)` of the Gaussian integers attached to an even integer `b`. -/
def cm2E_unit (b : ℤ) : GaussianInt :=
  if b % 8 = 0 then 1 else if b % 8 = 4 then -1 else if b % 8 = 2 then ⟨0, 1⟩ else ⟨0, -1⟩

/-- The unit depends only on `b` modulo 8. -/
lemma cm2E_unit_congr {b d : ℤ} (h : b % 8 = d % 8) : cm2E_unit b = cm2E_unit d := by
  unfold cm2E_unit
  rw [h]

/-- The unit is multiplicative on the even integers. -/
lemma cm2E_unit_add {b d : ℤ} (hb : b % 2 = 0) (hd : d % 2 = 0) :
    cm2E_unit (b + d) = cm2E_unit b * cm2E_unit d := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have hd' : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by omega
  have e : (b + d) % 8 = (b % 8 + d % 8) % 8 := Int.add_emod b d 8
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rcases hd' with k | k | k | k <;> rw [h, k] <;> decide

/-- The unit of the opposite integer is the conjugate unit. -/
lemma cm2E_unit_neg {b : ℤ} (hb : b % 2 = 0) : cm2E_unit (-b) = star (cm2E_unit b) := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have e : (-b) % 8 = (8 - b % 8) % 8 := by omega
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rw [h] <;> decide

/-- The unit has norm one. -/
lemma cm2E_unit_mul_star (b : ℤ) : cm2E_unit b * star (cm2E_unit b) = 1 := by
  unfold cm2E_unit
  split_ifs <;> decide

/-- The set of the Gaussian integers of norm n with real part 1 mod 4 and even imaginary part. -/
noncomputable def cm2E_Set (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

/-- Membership in the set: the box in the definition is large enough. -/
lemma cm2E_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cm2E_Set n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cm2E_Set
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, h2, h3⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [Zsqrtd.norm_def] at h1
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    have hra : 0 ≤ α.re ^ 2 := sq_nonneg _
    have hrb : 0 ≤ α.im ^ 2 := sq_nonneg _
    have hn : α.re ^ 2 + α.im ^ 2 = n := by linarith
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hn, h2, h3⟩, rfl⟩ <;> linarith

/-- The imaginary part of a finite sum of Gaussian integers. -/
lemma cm2E_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

/-- The set is stable under complex conjugation. -/
lemma cm2E_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cm2E_Set n) : star α ∈ cm2E_Set n := by
  rw [cm2E_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

/-- The set is empty unless n is 1 mod 4. -/
lemma cm2E_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cm2E_Set n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cm2E_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cm2E_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

/-- A Gaussian integer is a unit exactly when its norm is one. -/
lemma cm2E_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

/-- The units of the Gaussian integers are 1, -1, i, -i. -/
lemma cm2E_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cm2E_norm_eq_one_iff u).mpr hu
  rw [Zsqrtd.norm_def] at h
  obtain ⟨a, b⟩ := u
  simp only at h
  have ha1 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb1 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact absurd h (by norm_num)

/-- Two associated Gaussian integers with real part 1 mod 4 and even imaginary part are equal. -/
lemma cm2E_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cm2E_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, Zsqrtd.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega

/-- A Gaussian integer of odd norm has an associate with real part 1 mod 4, even imaginary part. -/
lemma cm2E_exists_unit {α : GaussianInt} (h : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ (u * α).re % 4 = 1 ∧ (u * α).im % 2 = 0 := by
  rw [Zsqrtd.norm_def] at h
  have hI : IsUnit (⟨0, 1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  have hI' : IsUnit (⟨0, -1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  rcases cm2E_mod_parity h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases (by omega : α.re % 4 = 1 ∨ α.re % 4 = 3) with h4 | h4
    · refine ⟨1, isUnit_one, ?_, ?_⟩
      · rw [one_mul]
        exact h4
      · rw [one_mul]
        exact hb
    · refine ⟨-1, isUnit_one.neg, ?_, ?_⟩
      · simp only [neg_mul, one_mul, Zsqrtd.re_neg]
        omega
      · simp only [neg_mul, one_mul, Zsqrtd.im_neg]
        omega
  · rcases (by omega : α.im % 4 = 1 ∨ α.im % 4 = 3) with h4 | h4
    · refine ⟨⟨0, -1⟩, hI', ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega
    · refine ⟨⟨0, 1⟩, hI, ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega

/-- The only element of norm 1 in the sets is 1. -/
lemma cm2E_set_one : cm2E_Set 1 = {1} := by
  ext α
  rw [cm2E_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cm2E_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cm2E_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

/-- The sets are closed under multiplication. -/
lemma cm2E_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    β * γ ∈ cm2E_Set (m * n) := by
  rw [cm2E_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cm2E_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

/-- Cancellation: if β of norm k and β γ of norm k m are in the sets, so is γ, of norm m. -/
lemma cm2E_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set k)
    (h : β * γ ∈ cm2E_Set (k * m)) : γ ∈ cm2E_Set m := by
  rw [cm2E_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cm2E_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

/-- The sets are closed under powers. -/
lemma cm2E_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) :
    β ^ k ∈ cm2E_Set (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cm2E_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cm2E_mul_mem ih hβ

/-- The norm of gcd(α, m) is m when the norm of α is m n with m and n coprime. -/
lemma cm2E_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : GaussianInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : GaussianInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : GaussianInt) ∣ (m : GaussianInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : GaussianInt)
  generalize EuclideanDomain.gcdA α (m : GaussianInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : GaussianInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : ((m : GaussianInt)).norm = (m : ℤ) * m := Zsqrtd.norm_natCast m
    rw [← hm, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj]
    have hαα : α * star α = (m : GaussianInt) * n := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα]
      push_cast
      ring
    refine ⟨(n : GaussianInt) * (x * star x) + α * x * star y + y * star α * star x
      + m * (y * star y), ?_⟩
    rw [hgxy, star_add, star_mul, star_mul, star_natCast]
    push_cast
    linear_combination (x * star x) * hαα
  exact Int.dvd_antisymm (GaussianInt.norm_nonneg g) (Int.natCast_nonneg m) h5 h6

/-- Existence of the factorization of an element of the set of norm m n with m and n coprime. -/
lemma cm2E_exists_factor {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α ∈ cm2E_Set (m * n)) : ∃ β ∈ cm2E_Set m, ∃ γ ∈ cm2E_Set n, β * γ = α := by
  have hα' := cm2E_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm4 : α.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hg := cm2E_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : GaussianInt) ∣ α :=
    EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at hg hgdvd
  have hmn : ((m : ℤ) * n) % 4 = 1 := by
    rw [← h1']
    exact hnorm4
  have hm2 : (m : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (m : ℤ) with hm | hm
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 2 * k := ⟨m / 2, by omega⟩
      rw [hk] at hmn
      have e : 2 * k * n = 2 * (k * n) := by ring
      rw [e] at hmn
      omega
    · exact hm
  obtain ⟨u, hu, hu1, hu2⟩ := cm2E_exists_unit (α := g) (by rw [hg]; exact hm2)
  have hβ : u * g ∈ cm2E_Set m := by
    rw [cm2E_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [Zsqrtd.norm_mul, hg, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, cm2E_mem_of_mul_mem hβ hα, hγ.symm⟩

/-- Gaussian integers with coprime norms are coprime. -/
lemma cm2E_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : GaussianInt} (hβ : β.norm = m)
    (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : GaussianInt) * star β, (v : GaussianInt) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hβ]
  have h2 : γ * star γ = ((n : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : GaussianInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : GaussianInt) * h1 + (v : GaussianInt) * h2 + h3

/-- Uniqueness of the factorization. -/
lemma cm2E_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : GaussianInt}
    (hβ : β ∈ cm2E_Set m) (hβ' : β' ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) (hγ' : γ' ∈ cm2E_Set n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [cm2E_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (cm2E_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (cm2E_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    cm2E_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [Zsqrtd.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

/-- A Gaussian integer whose norm is a prime number is prime. -/
lemma cm2E_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cm2E_norm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : a.norm * b.norm = p := by rw [← Zsqrtd.norm_mul, ← hab, h]
    have hn' : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · right
      rw [h1] at hn'
      have h2 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp h2

/-- An element of the sets whose norm is a prime number is not divisible by its conjugate. -/
lemma cm2E_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cm2E_star_mem hw
  rw [cm2E_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cm2E_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cm2E_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

/-- The elements of norm p ^ (k + 1) are w ^ (k + 1) and star w times the elements of norm p ^ k. -/
lemma cm2E_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    cm2E_Set (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cm2E_Set (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cm2E_Set (p ^ (k + 1)) := cm2E_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cm2E_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cm2E_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact Dvd.intro_left _ rfl
      have h1 : star w ^ (k + 1) ∣ star α := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * star c := by
        have e := congrArg star hc
        rw [star_star, star_mul', star_pow, star_star] at e
        exact e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := cm2E_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cm2E_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cm2E_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cm2E_mul_mem hs hβ

/-- A prime p = 1 mod 4 is the norm of an element of the sets. -/
lemma cm2E_exists_mem_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : ∃ w, w ∈ cm2E_Set p := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnorm : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp only
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = p := by rw [hab]
    push_cast at e
    linarith
  obtain ⟨u, hu, hu1, hu2⟩ :=
    cm2E_exists_unit (α := ⟨(a : ℤ), (b : ℤ)⟩) (by rw [hnorm]; omega)
  refine ⟨u * ⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [cm2E_mem_set]
  refine ⟨?_, hu1, hu2⟩
  rw [Zsqrtd.norm_mul, hnorm, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]
end OMACM2
end cm2E_piece

section cm2F_piece

namespace OMACM2

section cm2F_PrimePowers
open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem cm2F_mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem cm2F_one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem cm2F_mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R]
    (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime)
    (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [cm2F_mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem cm2F_prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using cm2F_one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, cm2F_mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem cm2F_ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem cm2F_card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem cm2F_northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [cm2F_card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The constant coefficient of the local power series. -/
theorem cm2F_constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem cm2F_LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := cm2F_northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ cm2F_constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ cm2F_card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, cm2F_mul_apply_prime_pow_of_trivial _ _ p.2
    (cm2F_prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine cm2F_ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h
end cm2F_PrimePowers

section cm2F_MinimalInvariance
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Two minimal Weierstrass equations of an elliptic curve over a discrete valuation ring are
  related by a variable change whose parameter `u` has valuation `1`. -/
lemma cm2F_val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hΔ0 : v W.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (W.isElliptic_iff.mp hE).ne_zero
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
    exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
  have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
  rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
  · exfalso
    have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this
  · exact heq
  · exfalso
    have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
      pow_lt_pow_left₀ hgt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring is `1` as soon as some minimal Weierstrass equation `W` of `V` has additive reduction, in
  the sense that the valuations of its discriminant and of its invariant `c₄` are smaller
  than `1`: the minimal equation chosen by Mathlib is related to `W` by a variable change whose
  parameter `u` has valuation `1`, so it has the same two valuations. -/
theorem cm2F_localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
    (W : WeierstrassCurve K) [IsMinimal R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1)
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1)
    (D : VariableChange K) (h : D • V = W) :
    V.localPolynomial R = 1 := by
  have hell : W.IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R = ((V.exists_isMinimal R).choose * D⁻¹) • W := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ < 1 := by
    intro W₂ _ hW₂
    subst hW₂
    have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((((V.exists_isMinimal R).choose * D⁻¹).u : Kˣ) : K) = 1 :=
      cm2F_val_u_eq_one_of_isMinimal (R := R) (W := W)
        (C := (V.exists_isMinimal R).choose * D⁻¹)
    constructor
    · rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hΔ
    · rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hc₄
  obtain ⟨h1, h2⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg (fun hg => h1.ne hg.goodReduction),
    if_neg (fun hs => h2.ne hs.multiplicativeReduction),
    if_neg (fun hm => h2.ne hm.multiplicativeReduction)]
end cm2F_MinimalInvariance

section cm2F_Rationals
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The maximal ideal of the completed integers at a finite place of the rationals is generated
  by the corresponding prime number: transport of the same statement for the `p`-adic integers
  of Mathlib. -/
lemma cm2F_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set e : v.adicCompletionIntegers ℚ ≃+*
      ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
    ← MulEquiv.isUnit_map (f := e), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast e, map_dvd_iff]

/-- The maximal ideal of the completed integers at the place of the rationals attached to a
  prime number `p` is generated by `p`. -/
lemma cm2F_maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := cm2F_maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h
end cm2F_Rationals
end OMACM2
end cm2F_piece

namespace OMACM8

/-- The quadratic character of conductor 8 (the Kronecker symbol `(2 / n)`), with integer values. -/
def chi8Z (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0
end OMACM8

section cm8CntA_piece

namespace OMACM8

/-- The value of `chi8Z` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    chi8Z p = (-1) ^ ((p - 1) / 4) := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, chi8Z, if_pos (Or.inl h8)]
  · have ho : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `chi8Z` is the character `χ₈` of Mathlib. -/
theorem cm8CntA_chi8Z_eq_chi8 (n : ℕ) : chi8Z n = ZMod.χ₈ n := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, chi8Z]
  split_ifs <;> omega

/-- `chi8Z` takes the value `1` or `-1` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_or (p : ℕ) (hp : p % 4 = 1) : chi8Z p = 1 ∨ chi8Z p = -1 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · left
    rw [chi8Z, if_pos (Or.inl h8)]
  · right
    rw [chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `(-1) ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for `p % 4 = 1`. -/
theorem cm8CntA_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    (-1 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  rw [cm8CntA_chi8Z_eq_neg_one_pow p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- `4 ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for a prime `p` with `p % 4 = 1`: Euler's criterion
and the value of the Legendre symbol of `2`. -/
theorem cm8CntA_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (4 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have h := FiniteField.two_pow_card hF
  rw [ZMod.card] at h
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  have he : 2 * ((p - 1) / 4) = p / 2 := by omega
  rw [h4, ← pow_mul, he, h, cm8CntA_chi8Z_eq_chi8]

/-- `(-4) ^ ((p - 1) / 4) = 1` in `ZMod p`, for a prime `p` with `p % 4 = 1`. -/
theorem cm8CntA_neg_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (-4 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h4 : (-4 : ZMod p) = -1 * 4 := by ring
  rw [h4, mul_pow, cm8CntA_neg_one_pow p hp, cm8CntA_four_pow p hp, ← Int.cast_mul]
  rcases cm8CntA_chi8Z_eq_or p hp with h | h <;> rw [h] <;> norm_num

/-- The number of points of `y² = x³ - d x` modulo an odd prime `p` not dividing `d`: it is
`p + 1` if `p % 4 = 3`, and `p + 1 - 2 * A` with `A ^ 2 + B ^ 2 = p` if `p % 4 = 1`. -/
theorem cm8CntA_card_point_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (p % 4 = 3 → (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hcard := OMACM2.cm2C_card_point_eq p hp2 d hd
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  ·
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = 0 :=
      OMACM2.cm2B_sum_char_odd hneg (fun x => x ^ 3 - (d : ZMod p) * x) (fun x => by ring)
    rw [hcard, hS, add_zero]
  ·
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ :=
      OMACM2.cm2B_exists_sq_add_sq_jac hF hneg (neg_ne_zero.mpr hd)
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    have hS' : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = -(2 * A) := by
      rw [← hS]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      ring
    rw [hcard, hS']
    ring

/-- An odd prime is `1` or `3` modulo `4`. -/
theorem cm8CntA_mod_four (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.out.eq_two_or_odd
  omega
end OMACM8
end cm8CntA_piece

section cm8P2b_piece

namespace OMACM8

section cm8P2b_MinimalInvariance
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not a unit. -/
lemma cm8P2b_not_isUnit_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    ¬ IsUnit (2 : R) :=
  (OMACME.not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not zero. -/
lemma cm8P2b_two_ne_zero (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    (2 : R) ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [h2, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- In a discrete valuation ring with uniformizer `2`, an integer that is divisible by `2 ^ k` in
  the ring is divisible by `2 ^ k` in the integers. -/
lemma cm8P2b_two_pow_dvd_of_intCast (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) (h : (2 : R) ^ k ∣ (n : R)) : (2 : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h2n : (2 : ℤ) ∣ n := by
      by_contra hn
      have hodd : Odd n := Int.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
      obtain ⟨t, rfl⟩ := hodd
      have h2d : (2 : R) ∣ ((2 * t + 1 : ℤ) : R) :=
        (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans h
      have h1 : (2 : R) ∣ 1 := by
        have e : (1 : R) = ((2 * t + 1 : ℤ) : R) - 2 * (t : R) := by
          push_cast
          ring
        rw [e]
        exact dvd_sub h2d (dvd_mul_right 2 _)
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_one h1)
    obtain ⟨m, rfl⟩ := h2n
    obtain ⟨d, hd⟩ := h
    have hm : (2 : R) ^ k ∣ (m : R) := by
      refine ⟨d, ?_⟩
      apply mul_left_cancel₀ (cm8P2b_two_ne_zero h2)
      have e : (2 : R) * (m : R) = ((2 * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih m hm)

/-- In a discrete valuation ring with uniformizer `2`, an integer is divisible by `2 ^ k` in the
  ring if and only if it is divisible by `2 ^ k` in the integers. -/
lemma cm8P2b_two_pow_dvd_intCast_iff (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) : (2 : R) ^ k ∣ (n : R) ↔ (2 : ℤ) ^ k ∣ n := by
  refine ⟨cm8P2b_two_pow_dvd_of_intCast h2 k n, fun h => ?_⟩
  have h' := Int.cast_dvd_cast (α := R) ((2 : ℤ) ^ k) n h
  rwa [Int.cast_pow, Int.cast_ofNat] at h'

/-- Over a discrete valuation ring with uniformizer `2`, a variable change between two integral
  Weierstrass equations whose parameter `u` has valuation smaller than `1` divides the
  discriminant by `(2 r) ^ 12` and the invariant `c₄` by `(2 r) ^ 4`, for some `r` in the ring. -/
lemma cm8P2b_exists_of_val_u_lt_one (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ W₁ : WeierstrassCurve R) (C : VariableChange K)
    (hW₁ : C • W₀.map (algebraMap R K) = W₁.map (algebraMap R K))
    (hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) < 1) :
    ∃ r : R, W₁.Δ * (2 * r) ^ 12 = W₀.Δ ∧ W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
  have hrm : r ∈ IsLocalRing.maximalIdeal R := by
    rw [← hr] at hlt
    exact (valuation_lt_one_iff_mem _ _).mp hlt
  rw [h2, Ideal.mem_span_singleton] at hrm
  obtain ⟨r', rfl⟩ := hrm
  have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (2 * r') = 1 := by
    rw [hr]
    exact Units.inv_mul C.u
  refine ⟨r', ?_, ?_⟩
  · apply IsFractionRing.injective R K
    have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
      simpa only [map_Δ] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
  · apply IsFractionRing.injective R K
    have h1 := variableChange_c₄ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.c₄ = ((C.u⁻¹ : Kˣ) : K) ^ 4 * algebraMap R K W₀.c₄ := by
      simpa only [map_c₄] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation is
  minimal as soon as there is no integral Weierstrass equation whose discriminant is the
  quotient of its discriminant by some `(2 r) ^ 12` and whose invariant `c₄` is the quotient of
  its invariant `c₄` by `(2 r) ^ 4`. -/
theorem cm8P2b_isMinimal_of_forall (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R)
    (h : ∀ (W₁ : WeierstrassCurve R) (r : R),
      W₁.Δ * (2 * r) ^ 12 = W₀.Δ → W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ → False) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨hint1, fun C hC _ => ?_⟩⟩
  obtain ⟨W₁, hW₁⟩ := hC.integral
  have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hΔ₁, hc₁⟩ := cm8P2b_exists_of_val_u_lt_one h2 W₀ W₁ C hW₁ hlt
    exact h W₁ r hΔ₁ hc₁
  refine Subtype.coe_le_coe.mp ?_
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation whose
  discriminant is not a multiple of `2 ^ 12` is minimal. -/
theorem cm8P2b_isMinimal_of_Δ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (hΔ : ¬ (2 : R) ^ 12 ∣ W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) :=
  cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r hΔ₁ _ =>
    hΔ ⟨W₁.Δ * r ^ 12, by rw [← hΔ₁]; ring⟩

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation whose
  invariant `c₄` is a multiple of `2 ^ 5` and not a multiple of `2 ^ 8` is minimal. Indeed the
  invariant `c₄` of an integral Weierstrass equation is a unit or a multiple of `16`. If
  `c₄ = c₁ (2 r) ^ 4` where `c₁` is a unit, then `r` is not a unit, since `c₄` is a multiple of
  `2 ^ 5`, hence `c₄` is a multiple of `2 ^ 8`; if `c₁` is a multiple of `16`, then `c₄` is a
  multiple of `2 ^ 8` as well. -/
theorem cm8P2b_isMinimal_of_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (h5 : (2 : R) ^ 5 ∣ W₀.c₄) (h8 : ¬ (2 : R) ^ 8 ∣ W₀.c₄) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  refine cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r _ hc₁ => ?_
  rcases OMACME.isUnit_c₄_or_sixteen_dvd_c₄ h2 W₁ with hcu | ⟨d, hd⟩
  · have hr : ¬ IsUnit r := by
      intro hr
      obtain ⟨e, he⟩ := h5
      have h16 : (2 : R) ^ 4 ≠ 0 := pow_ne_zero 4 (cm8P2b_two_ne_zero h2)
      have h2e : W₁.c₄ * r ^ 4 = 2 * e := by
        apply mul_left_cancel₀ h16
        linear_combination hc₁ + he
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_unit ⟨e, h2e⟩ (hcu.mul (hr.pow 4)))
    obtain ⟨s, rfl⟩ := (OMACME.not_isUnit_iff_two_dvd h2 r).mp hr
    exact h8 ⟨W₁.c₄ * s ^ 4, by rw [← hc₁]; ring⟩
  · exact h8 ⟨d * r ^ 4, by rw [← hc₁, hd]; ring⟩
end cm8P2b_MinimalInvariance
end OMACM8
end cm8P2b_piece

namespace OMACM8

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : ℤ} (k : ℕ)
    (h : d = 2 ^ k ∨ d = -2 ^ k) : ¬ (p : ℤ) ∣ d := by
  intro hd
  have h' : (p : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    rcases h with h | h
    · rw [h] at hd; simpa using hd
    · rw [h] at hd; simpa using (dvd_neg.mp hd)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')))

/-- The trace of Frobenius of `y² = x³ - 4x` at an odd prime. -/
theorem trace_W4 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      OMACM.cmCoeff p := by
  haveI := OMACM.isElliptic_E4
  have hb := (OMAAE.bridge OMACM.E4 OMACM.W4 1 (by rw [one_smul, OMACM.W4_map_eq]) p hp.out
    (OMACM.not_dvd_W4_Δ hp.out hp2)).1
  rw [← hb, OMACM.LFunction_E4_prime hp.out hp2]
end OMACM8

section tw4A1_piece

namespace OMATW

section tw4A1_Divisibility

/-- If the cube of an element `a` of a domain is divisible by `π ^ (3 * k)`, where `π` is prime,
  then `a` is divisible by `π ^ k`. -/
lemma tw4A1_pow_dvd_of_pow_dvd_cube {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ : Prime π) (k : ℕ) (a : R) (h : π ^ (3 * k) ∣ a ^ 3) : π ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ : π ∣ a :=
      hπ.dvd_of_dvd_pow ((dvd_pow_self π (by omega)).trans h)
    obtain ⟨c, hc⟩ := h
    have hb : π ^ (3 * k) ∣ b ^ 3 := by
      refine ⟨c, mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) ?_⟩
      rw [← mul_pow, hc]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih b hb)

/-- In a commutative ring in which the prime number `p` is not a unit, an integer that is
  divisible by `p` in the ring is divisible by `p` in the integers: otherwise it would be
  coprime to `p`, and `p` would divide `1` in the ring. -/
lemma tw4A1_dvd_of_intCast {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hπ : ¬ IsUnit ((p : ℕ) : R)) (n : ℤ) (h : ((p : ℕ) : R) ∣ (n : R)) : (p : ℤ) ∣ n := by
  by_contra hn
  obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  refine hπ (isUnit_of_dvd_one ?_)
  have e := congrArg (Int.cast : ℤ → R) hxy
  push_cast at e
  rw [← e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
end tw4A1_Divisibility

section tw4A1_MinimalInvariance
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A generator of the maximal ideal of a discrete valuation ring is not a unit. -/
lemma tw4A1_not_isUnit {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    ¬ IsUnit π := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hπ]
  exact Ideal.mem_span_singleton_self π

/-- A generator of the maximal ideal of a discrete valuation ring is not zero. -/
lemma tw4A1_ne_zero {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : π ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [hπ, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- A generator of the maximal ideal of a discrete valuation ring is prime. -/
lemma tw4A1_prime {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : Prime π := by
  rw [← Ideal.span_singleton_prime (tw4A1_ne_zero hπ), ← hπ]
  infer_instance

/-- The Weierstrass equation `y ^ 2 = x ^ 3 + a x` over a discrete valuation ring with a
  uniformizer `π` that does not divide `2` is minimal as soon as `a` is not divisible by `π ^ 4`,
  and if `π` divides `a`, the valuations of its discriminant `-64 a ^ 3` and of its invariant
  `c₄ = -48 a` are smaller than `1`. Indeed a variable change with parameter `u` to another
  integral equation with a discriminant of smaller order would have `u` of positive order, and
  the new discriminant times `u ^ 12` would be `-64 a ^ 3`, so that `π ^ 12` would divide
  `64 a ^ 3`, hence `a ^ 3`, and `π ^ 4` would divide `a`. -/
theorem tw4A1_isMinimal_of_uniformizer {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (h2 : ¬ π ∣ 2) (a : R)
    (hπa : π ∣ a) (ha : ¬ π ^ 4 ∣ a) :
    IsMinimal R ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have hπp : Prime π := tw4A1_prime hπ
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, a, 0⟩
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨⟨hint1, fun C hC _ => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨W₁, hW₁⟩ := hC.integral
    have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        rw [← hr] at hlt
        exact (valuation_lt_one_iff_mem _ _).mp hlt
      rw [hπ, Ideal.mem_span_singleton] at hrm
      obtain ⟨r', rfl⟩ := hrm
      have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (π * r') = 1 := by
        rw [hr]
        exact Units.inv_mul C.u
      have hΔ₁ : W₁.Δ * (π * r') ^ 12 = -64 * a ^ 3 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h64 : ¬ π ∣ (64 : R) := by
        have h : (64 : R) = 2 ^ 6 := by norm_num
        rw [h]
        exact fun hd => h2 (hπp.dvd_of_dvd_pow hd)
      have h12 : π ^ (3 * 4) ∣ a ^ 3 :=
        hπp.pow_dvd_of_dvd_mul_left 12 h64 ⟨-(W₁.Δ * r' ^ 12), by linear_combination hΔ₁⟩
      exact ha (tw4A1_pow_dvd_of_pow_dvd_cube hπp 4 a h12)
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -64 * a ^ 3 ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (dvd_pow hπa (by norm_num)) _
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -48 * a ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left hπa _

/-- In a discrete valuation ring with uniformizer the prime number `p`, an integer that is
  divisible by `p ^ k` in the ring is divisible by `p ^ k` in the integers. -/
lemma tw4A1_pow_dvd_of_intCast {p : ℕ} (hp : p.Prime)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)}) (k : ℕ) (n : ℤ)
    (h : ((p : ℕ) : R) ^ k ∣ (n : R)) : (p : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : (p : ℤ) ∣ n :=
      tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) n
        ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    obtain ⟨d, hd⟩ := h
    have hm : ((p : ℕ) : R) ^ k ∣ (m : R) := by
      refine ⟨d, mul_left_cancel₀ (tw4A1_ne_zero hπ) ?_⟩
      have e : ((p : ℕ) : R) * (m : R) = (((p : ℤ) * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih m hm)
end tw4A1_MinimalInvariance
end OMATW
end tw4A1_piece

section tw4A2_piece

namespace OMATW

/-- An integer that is not divisible by `p` is nonzero in `ZMod p`. -/
theorem tw4A2_intCast_ne_zero {p : ℕ} {d : ℤ} (h : ¬ (p : ℤ) ∣ d) : ((d : ℤ) : ZMod p) ≠ 0 :=
  fun h0 ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)

/-- The discriminant of `y² = x³ + a x`. -/
theorem tw4A2_Δ (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ = -64 * a ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- The integral model over the rationals: the curve literals differ by a cast. -/
theorem tw4A2_map_eq (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  ext
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact eq_intCast (Int.castRingHom ℚ) a
  · exact map_zero (Int.castRingHom ℚ)

/-- The curve `y² = x³ + a x` is elliptic for `a ≠ 0`. -/
theorem tw4A2_isElliptic (a : ℤ) (ha : a ≠ 0) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [← tw4A2_map_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
    isUnit_iff_ne_zero, tw4A2_Δ, eq_intCast, Int.cast_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
end OMATW
end tw4A2_piece

section tw4REP_piece

namespace OMATW

/-- The value of `OMACM8.chi8Z (a ^ 2 + b ^ 2)` for `a ≡ 1 (mod 4)` and `b` even. -/
def tw4REP_chi (b : ℤ) : ℤ := if b % 4 = 0 then 1 else -1

/-- For `a ≡ 1 (mod 4)` and `b` even, `a ^ 2 + b ^ 2` is `1` modulo `8` if `4` divides `b` and `5`
modulo `8` otherwise, so that the character `OMACM8.chi8Z` takes the value `tw4REP_chi b`. -/
lemma tw4REP_chi8Z {a b : ℤ} {m : ℕ} (h : a ^ 2 + b ^ 2 = m) (ha : a % 4 = 1) (hb : b % 2 = 0) :
    OMACM8.chi8Z m = tw4REP_chi b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  unfold OMACM8.chi8Z tw4REP_chi
  by_cases hj : (2 * j) % 4 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2) + 1 := by
      rw [← h]
      ring
    rw [if_pos hj, if_pos (Or.inl (by omega))]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2 + 2 * i) + 5 := by
      rw [← h]
      ring
    rw [if_neg hj, if_neg (by omega), if_pos (Or.inr (by omega))]
end OMATW
end tw4REP_piece

namespace OMAQR
open OMACM2

/-- A twist: a function on the Gaussian integers that is multiplicative on the index set
(real part `1` modulo `4`, even imaginary part) and compatible with conjugation there. -/
structure leadH_IsTwist (ψ : GaussianInt → GaussianInt) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ψ (α * β) = ψ α * ψ β
  star : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ψ (star α) = star (ψ α)

/-- The sum of the twists of the elements of norm `n` of the index set. -/
noncomputable def leadH_Sum (ψ : GaussianInt → GaussianInt) (n : ℕ) : GaussianInt :=
  ∑ α ∈ cm2E_Set n, ψ α

/-- The twist of a product of two elements of the sets. -/
lemma leadH_psi_mul_mem {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [cm2E_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

/-- The twist of a power of an element of the sets. -/
lemma leadH_psi_pow {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {n : ℕ}
    {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, leadH_psi_mul_mem hψ (cm2E_pow_mem hβ k) hβ, ih]

/-- The sum of the twists of the elements of norm `n` is a rational integer. -/
lemma leadH_sum_im {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) (n : ℕ) :
    (leadH_Sum ψ n).im = 0 := by
  rw [leadH_Sum, cm2E_im_sum]
  have h : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = ∑ α ∈ cm2E_Set n, (ψ α).im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact cm2E_star_mem ha
    · intro a ha
      exact cm2E_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  have h2 : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = -∑ α ∈ cm2E_Set n, (ψ α).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hψ.star α (cm2E_mem_set.mp hα).2.1 (cm2E_mem_set.mp hα).2.2, Zsqrtd.im_star]
  omega

/-- The sum vanishes unless `n` is `1` modulo `4`. -/
lemma leadH_sum_eq_zero (ψ : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_Sum ψ n = 0 := by
  rw [leadH_Sum, cm2E_set_eq_empty h, Finset.sum_empty]

/-- The sum over the elements of norm `1` is `1`. -/
lemma leadH_sum_one {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) :
    leadH_Sum ψ 1 = 1 := by
  rw [leadH_Sum, cm2E_set_one, Finset.sum_singleton, hψ.one]

/-- The sums are multiplicative for coprime arguments. -/
lemma leadH_sum_mul {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : leadH_Sum ψ (m * n) = leadH_Sum ψ m * leadH_Sum ψ n := by
  have himg : cm2E_Set (m * n) = (cm2E_Set m ×ˢ cm2E_Set n).image
      (fun q : GaussianInt × GaussianInt => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := cm2E_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact cm2E_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : GaussianInt × GaussianInt => q.1 * q.2)
      ((cm2E_Set m ×ˢ cm2E_Set n : Finset (GaussianInt × GaussianInt)) :
        Set (GaussianInt × GaussianInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := cm2E_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun γ hγ =>
    leadH_psi_mul_mem hψ hβ hγ

/-- For a prime `p = 3 mod 4` the elements of norm `p ^ (j + 2)` are `-p` times those of norm
`p ^ j`. -/
lemma leadH_sum_three {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    leadH_Sum ψ (p ^ (j + 2)) = ψ (-(p : GaussianInt)) * leadH_Sum ψ (p ^ j) := by
  have hfact : Fact p.Prime := Fact.mk hp
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hpp : -(p : GaussianInt) ∈ cm2E_Set (p * p) := by
    rw [cm2E_mem_set]
    refine ⟨?_, ?_, ?_⟩
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, Nat.cast_mul]
    · rw [Zsqrtd.re_neg, Zsqrtd.re_natCast]
      omega
    · rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
      omega
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : cm2E_Set (p ^ (j + 2)) =
      (cm2E_Set (p ^ j)).image (fun β => -(p : GaussianInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := cm2E_mem_set.mp hα
      have hdvd : (p : GaussianInt) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        exact Dvd.intro (p ^ (j + 1) : GaussianInt) (by ring)
      have hdvd' : (p : GaussianInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
          rw [← e, Zsqrtd.intCast_dvd] at hd ⊢
          rw [Zsqrtd.re_star, Zsqrtd.im_star, dvd_neg] at hd
          exact hd
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : GaussianInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact cm2E_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact cm2E_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β => -(p : GaussianInt) * β)
      (cm2E_Set (p ^ j) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hpp hβ]

/-- The formula for the sums at the powers of a prime that is the norm of an element `w` of the
index set. -/
lemma leadH_sum_succ {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + star (ψ w) * leadH_Sum ψ (p ^ k) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cm2E_Set (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cm2E_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cm2E_Set (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold leadH_Sum
  rw [cm2E_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    leadH_psi_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hs hβ, hψ.star w (cm2E_mem_set.mp hw).2.1 (cm2E_mem_set.mp hw).2.2]

/-- The sum for a prime `p` is the trace of the twist of any element of the sets of norm `p`. -/
lemma leadH_sum_prime {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    leadH_Sum ψ p = ψ w + star (ψ w) := by
  have hs := leadH_sum_succ hψ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, leadH_sum_one hψ, mul_one] at hs
  exact hs

/-- The recurrence for the sums at the powers of a prime `p` which is a norm from the sets. -/
lemma leadH_sum_rec {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 2)) =
      (ψ w + star (ψ w)) * leadH_Sum ψ (p ^ (k + 1))
        - (ψ w * star (ψ w)) * leadH_Sum ψ (p ^ k) := by
  have h1 : leadH_Sum ψ (p ^ (k + 2)) =
      ψ w ^ (k + 2) + star (ψ w) * leadH_Sum ψ (p ^ (k + 1)) :=
    leadH_sum_succ hψ hp hw (k + 1)
  have h2 := leadH_sum_succ hψ hp hw k
  linear_combination h1 + (-(ψ w)) * h2

/-- If the twist vanishes at an element `w` of prime norm `p`, the sums vanish at the powers of
`p`. -/
lemma leadH_sum_pow_eq_zero {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (h0 : ψ w = 0) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = 0 := by
  rw [leadH_sum_succ hψ hp hw k, h0, star_zero, zero_mul, add_zero, zero_pow (Nat.succ_ne_zero k)]

/-- The pair `(A, B)` as an element of the set of norm `A ^ 2 + B ^ 2`. -/
lemma leadH_mk_mem {p : ℕ} {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : (⟨A, B⟩ : GaussianInt) ∈ cm2E_Set p := by
  rw [cm2E_mem_set]
  refine ⟨?_, hA, hB⟩
  rw [Zsqrtd.norm_def]
  simp only
  linarith

/-- A prime `p = 1 mod 4` is `A ^ 2 + B ^ 2` with `A = 1 mod 4` and `B` even. -/
lemma leadH_exists_sq_add_sq {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ A B : ℤ, A % 4 = 1 ∧ B % 2 = 0 ∧ A ^ 2 + B ^ 2 = p := by
  obtain ⟨w, hw⟩ := cm2E_exists_mem_prime hp h1
  rw [cm2E_mem_set, Zsqrtd.norm_def] at hw
  exact ⟨w.re, w.im, hw.2.1, hw.2.2, by linarith [hw.1]⟩

/-- The quartic Hecke character attached to the curve `y² = x³ + a x`. -/
structure leadH_Good (a : ℤ) (ε : GaussianInt → GaussianInt) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ε (star α) = star (ε α)
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 0) ∧ (¬ (p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 1)
  split : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ A B : ℤ, A % 4 = 1 → B % 2 = 0 →
    A ^ 2 + B ^ 2 = p →
    ((p : ℤ) ∣ a → ε ⟨A, B⟩ = 0) ∧
    (¬ (p : ℤ) ∣ a → ε ⟨A, B⟩ * star (ε ⟨A, B⟩) = 1 ∧
      (((ε ⟨A, B⟩).re * A + (ε ⟨A, B⟩).im * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) =
        (A : ZMod p))

/-- The twist attached to `ε`. -/
def leadH_psi (ε : GaussianInt → GaussianInt) (α : GaussianInt) : GaussianInt := ε α * α

/-- The coefficients attached to `ε`: the sum of the real parts of `ε α * α` over the elements
`α` of norm `n` of the index set. -/
noncomputable def leadH_coeff (ε : GaussianInt → GaussianInt) (n : ℕ) : ℤ :=
  (leadH_Sum (leadH_psi ε) n).re

/-- The twist attached to a quartic Hecke character is a twist. -/
lemma leadH_isTwist {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_IsTwist (leadH_psi ε) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leadH_psi
    rw [hε.one, one_mul]
  · intro α β h1 h2 h3 h4
    unfold leadH_psi
    rw [hε.mul α β h1 h2 h3 h4]
    ring
  · intro α h1 h2
    unfold leadH_psi
    rw [hε.conj α h1 h2, star_mul']

lemma leadH_coeff_zero (ε : GaussianInt → GaussianInt) : leadH_coeff ε 0 = 0 := by
  unfold leadH_coeff
  rw [leadH_sum_eq_zero _ (by norm_num), Zsqrtd.re_zero]

lemma leadH_coeff_eq_zero (ε : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_coeff ε n = 0 := by
  unfold leadH_coeff
  rw [leadH_sum_eq_zero _ h, Zsqrtd.re_zero]

lemma leadH_coeff_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_coeff ε 1 = 1 := by
  unfold leadH_coeff
  rw [leadH_sum_one (leadH_isTwist hε), Zsqrtd.re_one]

lemma leadH_coeff_mul {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m n : ℕ}
    (h : m.Coprime n) : leadH_coeff ε (m * n) = leadH_coeff ε m * leadH_coeff ε n := by
  unfold leadH_coeff
  rw [leadH_sum_mul (leadH_isTwist hε) h, Zsqrtd.re_mul, leadH_sum_im (leadH_isTwist hε)]
  ring

lemma leadH_coeff_two_pow (ε : GaussianInt → GaussianInt) (j : ℕ) :
    leadH_coeff ε (2 ^ (j + 1)) = 0 := by
  apply leadH_coeff_eq_zero
  rw [pow_succ]
  omega

/-- The coefficients vanish at the powers of an odd prime dividing `a`. -/
lemma leadH_coeff_prime_pow_of_dvd {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 1)) = 0 := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have h0 : leadH_psi ε ⟨A, B⟩ = 0 := by
      unfold leadH_psi
      rw [(hε.split p hp h1 A B hA hB hAB).1 hpa, zero_mul]
    unfold leadH_coeff
    rw [leadH_sum_pow_eq_zero hψ hp (leadH_mk_mem hA hB hAB) h0 j, Zsqrtd.re_zero]
  · have h0 : leadH_psi ε (-(p : GaussianInt)) = 0 := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).1 hpa, zero_mul]
    have hall : ∀ k : ℕ, leadH_Sum (leadH_psi ε) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero =>
        rw [zero_add, pow_one]
        exact leadH_sum_eq_zero _ (by omega)
      | one => rw [leadH_sum_three hψ hp h3 0, h0, zero_mul]
      | more k _ _ => rw [leadH_sum_three hψ hp h3 (k + 1), h0, zero_mul]
    unfold leadH_coeff
    rw [hall j, Zsqrtd.re_zero]

/-- The coefficient at a prime `p = 1 mod 4`. -/
lemma leadH_coeff_prime_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) :
    leadH_coeff ε p = 2 * ((ε ⟨A, B⟩).re * A - (ε ⟨A, B⟩).im * B) := by
  unfold leadH_coeff
  rw [leadH_sum_prime (leadH_isTwist hε) hp (leadH_mk_mem hA hB hAB)]
  unfold leadH_psi
  simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_mul]
  ring

/-- The recursion at the powers of an odd prime not dividing `a`. -/
lemma leadH_coeff_prime_pow {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 2)) =
      leadH_coeff ε p * leadH_coeff ε (p ^ (j + 1)) - (p : ℤ) * leadH_coeff ε (p ^ j) := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have hw := leadH_mk_mem hA hB hAB
    have hu := ((hε.split p hp h1 A B hA hB hAB).2 hpa).1
    have hnorm : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
      exact Int.cast_natCast p
    have h3 : leadH_psi ε ⟨A, B⟩ * star (leadH_psi ε ⟨A, B⟩) = (p : GaussianInt) := by
      unfold leadH_psi
      rw [star_mul']
      linear_combination (⟨A, B⟩ * star (⟨A, B⟩ : GaussianInt)) * hu + hnorm
    unfold leadH_coeff
    rw [leadH_sum_rec hψ hp hw j, h3, leadH_sum_prime hψ hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : leadH_coeff ε p = 0 := leadH_coeff_eq_zero ε (by omega)
    have h1 : leadH_psi ε (-(p : GaussianInt)) = -(p : GaussianInt) := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).2 hpa, one_mul]
    rw [h0, zero_mul, zero_sub]
    unfold leadH_coeff
    rw [leadH_sum_three hψ hp h3 j, h1]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

/-- The trace of Frobenius of `y² = x³ + a x` modulo a prime `p = A² + B²` (with `A = 1 mod 4`
and `B` even) not dividing `a`, in terms of the unit `x + y i` such that
`(x + y i) * a ^ ((p - 1) / 4) ≡ 1` modulo `A + B i`: it is twice the real part of
`(x + y i) * (A + B i)`. -/
theorem leadH_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) (x y : ℤ) (hxy : x ^ 2 + y ^ 2 = 1)
    (hres : ((x * A + y * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * (x * A - y * B) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr ha
  obtain ⟨A', B', hAB', hN⟩ := (OMACM8.cm8CntA_card_point_gen p hp2 (-a) hd).2 hp
  rw [neg_neg] at hN
  have ht := cm2C_trace_eq p hp (-a) hd
  rw [neg_neg, Int.cast_neg, neg_neg] at ht
  have e1 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A' := by
    rw [hN]
    ring
  rw [e1] at ht ⊢
  have ht4 := cm2C_trace_W4 p hp
  have e4 : (p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * A := by
    have h4 := OMACM8.trace_W4 p hp2
    rw [OMACM.cmCoeff_prime_one (Fact.out : p.Prime) hp A B hA hB hAB] at h4
    exact h4
  rw [e4, OMACM8.cm8CntA_neg_four_pow p hp, mul_one] at ht4
  rw [← ht4] at ht
  push_cast at ht hres
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hE0 : (x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hres
    exact hA0 hres.symm
  have hxyp : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod p)) hxy
    push_cast at this
    exact this
  have key : (A' : ZMod p) = ((x * A - y * B : ℤ) : ZMod p) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero h2 hE0)
    linear_combination ((x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p)) * ht +
      2 * (A : ZMod p) * hres - 2 * (A : ZMod p) ^ 2 * hxyp + 2 * (y : ZMod p) ^ 2 * hABp
  have hsq : (x * A - y * B) ^ 2 + (x * B + y * A) ^ 2 = (p : ℤ) := by
    rw [← hAB]
    linear_combination (A ^ 2 + B ^ 2) * hxy
  rw [cm2K_eq_of_intCast_eq hp5 hAB' hsq key]

/-- The coefficient at an odd prime not dividing `a` is the trace of Frobenius. -/
lemma leadH_coeff_prime {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = leadH_coeff ε p := by
  have hp : p.Prime := Fact.out
  have ha : (a : ZMod p) ≠ 0 := OMATW.tw4A2_intCast_ne_zero hpa
  rcases OMACM8.cm8CntA_mod_four p hp2 with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    obtain ⟨hu, hres⟩ := (hε.split p hp h1 A B hA hB hAB).2 hpa
    have hxy : (ε ⟨A, B⟩).re ^ 2 + (ε ⟨A, B⟩).im ^ 2 = 1 := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
      linarith
    rw [leadH_coeff_prime_one hε hp hA hB hAB]
    exact leadH_trace_eq p h1 a ha A B hA hB hAB _ _ hxy hres
  · have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg]
      exact neg_ne_zero.mpr ha
    have hN := (OMACM8.cm8CntA_card_point_gen p hp2 (-a) hd).1 h3
    rw [neg_neg] at hN
    rw [hN, leadH_coeff_eq_zero ε (by omega)]
    ring

/-- A prime does not divide `1`. -/
lemma leadH_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The trivial character is the quartic Hecke character of `1`. -/
theorem leadH_good_one : leadH_Good 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, fun p hp _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp),
      fun _ ↦ rfl⟩, fun p hp _ A B _ _ _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp), fun _ ↦ ?_⟩⟩
  refine ⟨by rw [star_one, one_mul], ?_⟩
  simp

/-- The product of the quartic Hecke characters of `a` and `b` is that of `a * b`. -/
theorem leadH_good_mul {a b : ℤ} {ε₁ ε₂ : GaussianInt → GaussianInt} (h₁ : leadH_Good a ε₁)
    (h₂ : leadH_Good b ε₂) : leadH_Good (a * b) (fun α ↦ ε₁ α * ε₂ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ε₁ 1 * ε₂ 1 = 1
    rw [h₁.one, h₂.one, one_mul]
  · intro α β ha hb hc hd
    show ε₁ (α * β) * ε₂ (α * β) = ε₁ α * ε₂ α * (ε₁ β * ε₂ β)
    rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    show ε₁ (star α) * ε₂ (star α) = star (ε₁ α * ε₂ α)
    rw [h₁.conj α ha hb, h₂.conj α ha hb, star_mul']
  · obtain ⟨M₁, hM₁, hp₁⟩ := h₁.periodic
    obtain ⟨M₂, hM₂, hp₂⟩ := h₂.periodic
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun u v k ↦ ?_⟩
    have e1 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₁ : ℤ) * (M₂ * k) := by
      push_cast
      ring
    have e2 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₂ : ℤ) * (M₁ * k) := by
      push_cast
      ring
    constructor
    · show ε₁ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ * ε₂ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).1, ← e1, e2, (hp₂ u v _).1]
    · show ε₁ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ * ε₂ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).2, ← e1, e2, (hp₂ u v _).2]
  · intro p hp h3
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.inert p hp h3).1 h, zero_mul]
      · rw [(h₂.inert p hp h3).1 h, mul_zero]
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 1
      rw [(h₁.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_right h b)),
        (h₂.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_left h a)), one_mul]
  · intro p hp h1 A B hA hB hAB
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.split p hp h1 A B hA hB hAB).1 h, zero_mul]
      · rw [(h₂.split p hp h1 A B hA hB hAB).1 h, mul_zero]
    · intro hdvd
      obtain ⟨hu₁, hr₁⟩ := (h₁.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_right h b))
      obtain ⟨hu₂, hr₂⟩ := (h₂.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_left h a))
      haveI : Fact p.Prime := ⟨hp⟩
      have hp5 : 5 ≤ p := cm2K_five_le p h1
      have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
        rw [← hAB]
        ring
      have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
      have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
      constructor
      · show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ * star (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩) = 1
        rw [star_mul']
        linear_combination (ε₂ ⟨A, B⟩ * star (ε₂ ⟨A, B⟩)) * hu₁ + hu₂
      · show ((((ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).re * A + (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).im * B : ℤ) : ZMod p)) *
          ((a * b : ℤ) : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast at hr₁ hr₂ ⊢
        rw [mul_pow]
        apply mul_left_cancel₀ hA0
        linear_combination
          ((((ε₂ ⟨A, B⟩).re : ZMod p) * A + ((ε₂ ⟨A, B⟩).im : ZMod p) * B) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hr₁ + (A : ZMod p) * hr₂ -
          (((ε₁ ⟨A, B⟩).im : ZMod p) * ((ε₂ ⟨A, B⟩).im : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hABp

/-- The quartic Hecke character of `-1`: the sign `(-1) ^ (B / 2)` at `A + B i`. -/
def leadH_epsNegOne (α : GaussianInt) : GaussianInt := if α.im % 4 = 0 then 1 else -1

theorem leadH_good_neg_one : leadH_Good (-1) leadH_epsNegOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsNegOne
    rw [Zsqrtd.im_one]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_mul]
    rcases (by omega : α.im % 4 = 0 ∨ α.im % 4 = 2) with h | h <;>
      rcases (by omega : β.im % 4 = 0 ∨ β.im % 4 = 2) with k | k
    · rw [if_pos h, if_pos k, if_pos (by omega), one_mul]
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), one_mul]
    · rw [if_neg (by omega), if_pos k, if_neg (by omega), mul_one]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
  · intro α _ _
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_star]
    by_cases h : α.im % 4 = 0
    · rw [if_pos h, if_pos (by omega), star_one]
    · rw [if_neg h, if_neg (by omega), star_neg, star_one]
  · refine ⟨4, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsNegOne
    have h : (v + ((4 : ℕ) : ℤ) * k) % 4 = v % 4 := by
      push_cast
      omega
    simp only [h]
  · intro p hp _
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hpow : ((-1 : ℤ) : ZMod p) ^ ((p - 1) / 4) = ((OMATW.tw4REP_chi B : ℤ) : ZMod p) := by
      rw [Int.cast_neg, Int.cast_one, OMACM8.cm8CntA_neg_one_pow p h1,
        OMATW.tw4REP_chi8Z hAB hA hB]
    rw [hpow]
    unfold leadH_epsNegOne OMATW.tw4REP_chi
    show ((if B % 4 = 0 then (1 : GaussianInt) else -1) *
        star (if B % 4 = 0 then (1 : GaussianInt) else -1) = 1) ∧ _
    by_cases h : B % 4 = 0
    · simp only [if_pos h]
      refine ⟨by rw [star_one, one_mul], ?_⟩
      simp
    · simp only [if_neg h]
      refine ⟨by rw [star_neg, star_one]; norm_num, ?_⟩
      simp

/-- The quartic Hecke character of `2`: the unit `(-i) ^ (B / 2)` at `A + B i`. -/
def leadH_epsTwo (α : GaussianInt) : GaussianInt := cm2E_unit (-α.im)

theorem leadH_good_two : leadH_Good 2 leadH_epsTwo := by
  have hnd : ∀ p : ℕ, p.Prime → p % 4 = 1 ∨ p % 4 = 3 → ¬ (p : ℤ) ∣ 2 := by
    intro p hp hp4 h
    have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have h2 := Nat.le_of_dvd (by norm_num) h1
    have h3 := hp.two_le
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsTwo
    rw [Zsqrtd.im_one, neg_zero]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsTwo
    rw [← cm2E_unit_add (b := -α.im) (d := -β.im) (by omega) (by omega)]
    apply cm2E_unit_congr
    rw [Zsqrtd.im_mul]
    omega
  · intro α _ hb
    unfold leadH_epsTwo
    rw [Zsqrtd.im_star, ← cm2E_unit_neg (by omega)]
  · refine ⟨8, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsTwo
    apply cm2E_unit_congr
    show (-(v + ((8 : ℕ) : ℤ) * k)) % 8 = (-v) % 8
    push_cast
    omega
  · intro p hp h3
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inr h3)), fun _ ↦ ?_⟩
    unfold leadH_epsTwo
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast, neg_zero, neg_zero]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inl h1)), fun _ ↦ ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨cm2E_unit_mul_star _, ?_⟩
    have hp5 : 5 ≤ p := cm2K_five_le p h1
    have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
      rw [← hAB]
      ring
    have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
    have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
    obtain ⟨t0, t4, t2, t6⟩ := two_pow_quarter p A B hA hB hAB
    have hc : ((2 : ℤ) : ZMod p) = 2 := Int.cast_ofNat 2
    rw [hc]
    show ((((cm2E_unit (-B)).re * A + (cm2E_unit (-B)).im * B : ℤ) : ZMod p)) *
      (2 : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
    unfold cm2E_unit
    rcases (by omega : B % 8 = 0 ∨ B % 8 = 4 ∨ B % 8 = 2 ∨ B % 8 = 6) with hb | hb | hb | hb
    · rw [if_pos (by omega), t0 hb]
      simp
    · rw [if_neg (by omega), if_pos (by omega), t4 hb]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [zero_mul, zero_add]
      push_cast
      apply mul_left_cancel₀ hA0
      linear_combination (-(B : ZMod p)) * t2 hb - hABp
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [zero_mul, zero_add, one_mul]
      apply mul_left_cancel₀ hA0
      linear_combination (B : ZMod p) * t6 hb - hABp

/-- The ring homomorphism from the Gaussian integers that sends `i` to a square root `f` of
`-1`. -/
def leadH_hom {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) : GaussianInt →+* F :=
  Zsqrtd.lift ⟨f, by rw [hf]; simp⟩

lemma leadH_hom_apply {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z = z.re + z.im * f :=
  Zsqrtd.lift_apply_apply _ z

/-- The image of the conjugate is given by the homomorphism attached to `-f`. -/
lemma leadH_hom_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf (star z) = z.re - z.im * f := by
  rw [leadH_hom_apply, Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

/-- The image of an integer. -/
lemma leadH_hom_intCast {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (n : ℤ) :
    leadH_hom f hf (n : GaussianInt) = (n : F) :=
  map_intCast _ n

/-- The image of the norm. -/
lemma leadH_hom_mul_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z * leadH_hom f hf (star z) = ((z.norm : ℤ) : F) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, leadH_hom_intCast]

/-- The set `{0, 1, -1, f, -f}`. -/
def leadH_IsRoot {F : Type*} [Field F] (f : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = -1 ∨ t = f ∨ t = -f

lemma leadH_isRoot_zero {F : Type*} [Field F] (f : F) : leadH_IsRoot f 0 := Or.inl rfl

/-- A fourth root of unity is `1`, `-1`, `f` or `-f`. -/
lemma leadH_isRoot_of_pow_four {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t ^ 4 = 1) : leadH_IsRoot f t := by
  have h : (t - 1) * (t + 1) * (t - f) * (t + f) = 0 := by
    linear_combination ht - (t ^ 2 - 1) * hf
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))))

/-- An element that is zero or a fourth root of unity is in the set. -/
lemma leadH_isRoot_of {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t = 0 ∨ t ^ 4 = 1) : leadH_IsRoot f t := by
  rcases ht with rfl | ht
  · exact leadH_isRoot_zero f
  · exact leadH_isRoot_of_pow_four hf ht

/-- The lift of the fourth roots of unity of `F` to the Gaussian integers. -/
noncomputable def leadH_lift {F : Type*} [Field F] (f : F) (t : F) : GaussianInt := by
  classical
  exact if t = 1 then 1 else if t = -1 then -1 else if t = f then ⟨0, 1⟩
    else if t = -f then ⟨0, -1⟩ else 0

section lift
variable {F : Type*} [Field F] {f : F}

lemma leadH_one_ne_neg_one (h2 : (2 : F) ≠ 0) : (1 : F) ≠ -1 := by
  intro h
  apply h2
  linear_combination h

lemma leadH_f_ne_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ 1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_neg_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_zero (hf : f * f = -1) : f ≠ 0 := by
  rintro rfl
  rw [mul_zero] at hf
  exact one_ne_zero (neg_eq_zero.mp hf.symm)

lemma leadH_f_ne_neg (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -f := by
  intro h
  have h3 : (2 : F) * f = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h2 h4
  · exact leadH_f_ne_zero hf h4

lemma leadH_lift_one : leadH_lift f 1 = 1 := by
  unfold leadH_lift
  rw [if_pos rfl]

lemma leadH_lift_neg_one (h2 : (2 : F) ≠ 0) : leadH_lift f (-1) = -1 := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_one_ne_neg_one h2 h.symm), if_pos rfl]

lemma leadH_lift_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f f = ⟨0, 1⟩ := by
  unfold leadH_lift
  rw [if_neg (leadH_f_ne_one hf h2), if_neg (leadH_f_ne_neg_one hf h2), if_pos rfl]

lemma leadH_lift_neg_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f (-f) = ⟨0, -1⟩ := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_f_ne_neg_one hf h2 (neg_eq_iff_eq_neg.mp h)),
    if_neg (fun h ↦ leadH_f_ne_one hf h2 (neg_injective h)),
    if_neg (fun h ↦ leadH_f_ne_neg hf h2 h.symm), if_pos rfl]

lemma leadH_lift_zero (hf : f * f = -1) : leadH_lift f 0 = 0 := by
  unfold leadH_lift
  rw [if_neg zero_ne_one, if_neg (fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)),
    if_neg (fun h ↦ leadH_f_ne_zero hf h.symm),
    if_neg (fun h ↦ leadH_f_ne_zero hf (neg_eq_zero.mp h.symm))]

/-- The lift is multiplicative on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_lift_mul (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F} (hs : leadH_IsRoot f s)
    (ht : leadH_IsRoot f t) : leadH_lift f (s * t) = leadH_lift f s * leadH_lift f t := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero, hf,
      leadH_lift_zero hf, leadH_lift_one, leadH_lift_neg_one h2, leadH_lift_f hf h2,
      leadH_lift_neg_f hf h2] <;> decide

/-- The lift is a section of the homomorphism on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_hom_lift (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : leadH_IsRoot f t) :
    leadH_hom f hf (leadH_lift f t) = t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [leadH_lift_zero hf, map_zero]
  · rw [leadH_lift_one, map_one]
  · rw [leadH_lift_neg_one h2, map_neg, map_one]
  · rw [leadH_lift_f hf h2, leadH_hom_apply]
    simp
  · rw [leadH_lift_neg_f hf h2, leadH_hom_apply]
    simp

/-- The values of the lift. -/
lemma leadH_lift_cases (f t : F) :
    leadH_lift f t = 0 ∨ leadH_lift f t = 1 ∨ leadH_lift f t = -1 ∨
      leadH_lift f t = ⟨0, 1⟩ ∨ leadH_lift f t = ⟨0, -1⟩ := by
  unfold leadH_lift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inl rfl

/-- The lift of a fourth root of unity is a unit of norm one. -/
lemma leadH_lift_mul_star (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : t ^ 4 = 1) :
    leadH_lift f t * star (leadH_lift f t) = 1 := by
  rcases leadH_isRoot_of_pow_four hf ht with rfl | rfl | rfl | rfl | rfl
  · rw [zero_pow (by norm_num)] at ht
    exact absurd ht zero_ne_one
  · rw [leadH_lift_one]
    decide
  · rw [leadH_lift_neg_one h2]
    decide
  · rw [leadH_lift_f hf h2]
    decide
  · rw [leadH_lift_neg_f hf h2]
    decide

/-- The lift of the image of a Gaussian integer that is zero or a unit. -/
lemma leadH_lift_hom (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    leadH_lift f (leadH_hom f hf u) = u := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · rw [map_zero, leadH_lift_zero hf]
  · rw [map_one, leadH_lift_one]
  · rw [map_neg, map_one, leadH_lift_neg_one h2]
  · have e : leadH_hom f hf ⟨0, 1⟩ = f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_f hf h2]
  · have e : leadH_hom f hf ⟨0, -1⟩ = -f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_neg_f hf h2]

/-- If the product of two fourth roots of unity is `1`, their lifts are conjugate. -/
lemma leadH_lift_star_of_mul_eq_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F}
    (hs : s ^ 4 = 1) (ht : t ^ 4 = 1) (hst : s * t = 1) :
    leadH_lift f s = star (leadH_lift f t) := by
  have h1 := leadH_lift_mul hf h2 (leadH_isRoot_of_pow_four hf hs)
    (leadH_isRoot_of_pow_four hf ht)
  rw [hst, leadH_lift_one] at h1
  have h3 := leadH_lift_mul_star hf h2 ht
  have h4 : leadH_lift f s = leadH_lift f s * (leadH_lift f t * star (leadH_lift f t)) := by
    rw [h3, mul_one]
  rw [h4, ← mul_assoc, ← h1, one_mul]
end lift

/-- `x ^ ((p - 1) / 4)` is zero or a fourth root of unity. -/
lemma leadH_isRoot_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {f : ZMod p} (hf : f * f = -1)
    (x : ZMod p) : leadH_IsRoot f (x ^ ((p - 1) / 4)) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  apply leadH_isRoot_of hf
  by_cases hx : x = 0
  · left
    rw [hx, zero_pow (by omega)]
  · right
    rw [← pow_mul]
    have e : (p - 1) / 4 * 4 = p - 1 := by omega
    rw [e]
    exact ZMod.pow_card_sub_one_eq_one hx

/-- The quartic residue character modulo the Gaussian prime attached to a square root `f` of
`-1` in `ZMod p`. -/
noncomputable def leadH_chi (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p)
    (hf : f * f = -1) : MulChar (ZMod p) GaussianInt where
  toFun x := leadH_lift f (x ^ ((p - 1) / 4))
  map_one' := by
    rw [one_pow]
    exact leadH_lift_one
  map_mul' x y := by
    rw [mul_pow]
    exact leadH_lift_mul hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)
      (leadH_isRoot_pow p hp hf y)
  map_nonunit' x hx := by
    have hx0 : x = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hx
    have hp5 : 5 ≤ p := cm2K_five_le p hp
    show leadH_lift f (x ^ ((p - 1) / 4)) = 0
    rw [hx0, zero_pow (by omega), leadH_lift_zero hf]

section chi
variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

lemma leadH_chi_apply (x : ZMod p) :
    leadH_chi p hp f hf x = leadH_lift f (x ^ ((p - 1) / 4)) := rfl

/-- The character is the quartic residue symbol: its value at `x` is congruent to
`x ^ ((p - 1) / 4)`. -/
lemma leadH_hom_chi (x : ZMod p) :
    leadH_hom f hf (leadH_chi p hp f hf x) = x ^ ((p - 1) / 4) := by
  rw [leadH_chi_apply]
  exact leadH_hom_lift hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)

/-- The values of the character. -/
lemma leadH_chi_cases (x : ZMod p) :
    leadH_chi p hp f hf x = 0 ∨ leadH_chi p hp f hf x = 1 ∨ leadH_chi p hp f hf x = -1 ∨
      leadH_chi p hp f hf x = ⟨0, 1⟩ ∨ leadH_chi p hp f hf x = ⟨0, -1⟩ :=
  leadH_lift_cases f _

/-- The value of the character at a nonzero element is a unit of norm one. -/
lemma leadH_chi_mul_star {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x * star (leadH_chi p hp f hf x) = 1 := by
  rw [leadH_chi_apply]
  apply leadH_lift_mul_star hf (cm2K_two_ne_zero p hp)
  rw [← pow_mul]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have e : (p - 1) / 4 * 4 = p - 1 := by omega
  rw [e]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The fourth power of a value of the character at a nonzero element is `1`. -/
lemma leadH_chi_pow_four_apply {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x ^ 4 = 1 := by
  have h := leadH_chi_mul_star p hp f hf hx
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h ⊢ <;>
    revert h <;> decide

/-- The cube of a value of the character is its conjugate. -/
lemma leadH_chi_pow_three_apply (x : ZMod p) :
    leadH_chi p hp f hf x ^ 3 = star (leadH_chi p hp f hf x) := by
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

/-- The character has order dividing `4`. -/
lemma leadH_chi_pow_four : leadH_chi p hp f hf ^ 4 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact leadH_chi_pow_four_apply p hp f hf a.ne_zero

/-- The square of the character is not trivial. -/
lemma leadH_chi_sq_ne_one : leadH_chi p hp f hf ^ 2 ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  have h3 : (leadH_chi p hp f hf ^ 2) a = 1 := by
    rw [h]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
  rw [MulChar.pow_apply' _ two_ne_zero] at h3
  have h4 := congrArg (leadH_hom f hf) h3
  rw [map_pow, leadH_hom_chi, map_one, ← pow_mul] at h4
  have e : (p - 1) / 4 * 2 = p / 2 := by omega
  rw [e, h1] at h4
  apply h2
  linear_combination -h4

/-- There is a nonzero element at which the square of the character takes the value `-1`. -/
lemma leadH_chi_exists_sq_eq_neg_one :
    ∃ a : ZMod p, a ≠ 0 ∧ leadH_chi p hp f hf a ^ 2 = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  refine ⟨a, ha0, ?_⟩
  have h4 : leadH_hom f hf (leadH_chi p hp f hf a ^ 2) = -1 := by
    rw [map_pow, leadH_hom_chi, ← pow_mul]
    have e : (p - 1) / 4 * 2 = p / 2 := by omega
    rw [e, h1]
  have h5 := leadH_chi_mul_star p hp f hf ha0
  rcases leadH_chi_cases p hp f hf a with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h4 h5 ⊢
  · exact absurd h5 (by decide)
  · exfalso
    rw [one_pow, map_one] at h4
    apply h2
    linear_combination h4
  · exfalso
    rw [neg_one_sq, map_one] at h4
    apply h2
    linear_combination h4
  · decide
  · decide

/-- The character is not trivial. -/
lemma leadH_chi_ne_one : leadH_chi p hp f hf ≠ 1 := by
  intro h
  apply leadH_chi_sq_ne_one p hp f hf
  rw [h, one_pow]

/-- The inverse of the character is its cube. -/
lemma leadH_chi_inv : (leadH_chi p hp f hf)⁻¹ = leadH_chi p hp f hf ^ 3 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact leadH_chi_pow_four p hp f hf
end chi

/-- The sum of `x ^ e * (1 - x) ^ e` over `ZMod p` vanishes if `2 * e < p - 1`. -/
lemma leadH_sum_pow_mul_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]
    omega), mul_zero]

/-- `i` is a primitive fourth root of unity in the Gaussian integers. -/
lemma leadH_isPrimitiveRoot_I : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl0 hl4
  interval_cases l <;> decide

section jacobi
variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

/-- The Jacobi sum is in the kernel of the reduction homomorphism. -/
lemma leadH_hom_jacobiSum :
    leadH_hom f hf (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = 0 := by
  rw [← jacobiSum_ringHomComp]
  unfold jacobiSum
  simp only [MulChar.ringHomComp_apply, leadH_hom_chi]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  exact leadH_sum_pow_mul_pow p _ (by omega)

/-- The Jacobi sum of the inverse character is the conjugate of the Jacobi sum. -/
lemma leadH_jacobiSum_inv :
    jacobiSum (leadH_chi p hp f hf)⁻¹ (leadH_chi p hp f hf)⁻¹ =
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) := by
  rw [leadH_chi_inv]
  unfold jacobiSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.pow_apply' _ (by norm_num),
    leadH_chi_pow_three_apply, leadH_chi_pow_three_apply, star_mul']

/-- The norm of the Jacobi sum is `p`. -/
lemma leadH_jacobiSum_mul_star :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) *
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = (p : GaussianInt) := by
  have hinj : Function.Injective GaussianInt.toComplex := fun x y h ↦
    GaussianInt.toComplex_inj.mp h
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]
    exact (Fact.out : p.Prime).ne_zero.symm
  have h1 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_ne_one p hp f hf)
  have h2 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex *
      (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, ← pow_two]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_sq_ne_one p hp f hf)
  have h3 := jacobiSum_mul_jacobiSum_inv hchar h1 h1 h2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
    ← map_mul, leadH_jacobiSum_inv] at h3
  apply hinj
  rw [h3, map_natCast]

/-- The Jacobi sum is congruent to `-1` modulo `2`. -/
lemma leadH_jacobiSum_parity :
    (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).re % 2 = 1 ∧
      (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).im % 2 = 0 := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 4) (by norm_num)
    (leadH_chi_pow_four p hp f hf) (leadH_chi_pow_four p hp f hf)
    (by rw [ZMod.card]; omega) leadH_isPrimitiveRoot_I
  have e : ((⟨0, 1⟩ : GaussianInt) - 1) ^ 2 = ⟨0, -2⟩ := by decide
  rw [hz, e]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg,
    Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one]
  constructor <;> omega
end jacobi

/-- The kernel of the reduction homomorphism attached to `f` is generated by `A + B i`, where
`A ^ 2 + B ^ 2 = p` and `f * A = B`. -/
lemma leadH_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ}
    (hA : A % 2 = 1) (hAB : A ^ 2 + B ^ 2 = p) {f : ZMod p} (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {z : GaussianInt} (hz : leadH_hom f hf z = 0) :
    (⟨A, B⟩ : GaussianInt) ∣ z := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  rw [leadH_hom_apply] at hz
  have h1 : ((z.re * A + z.im * B : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (A : ZMod p) * hz - (z.im : ZMod p) * hfA
  have h2 : ((z.im * A - z.re * B : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hA0
    linear_combination (-(B : ZMod p)) * (A : ZMod p) * hz + (z.im : ZMod p) * hABp +
      (z.im : ZMod p) * (B : ZMod p) * hfA
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hπ0 : star (⟨A, B⟩ : GaussianInt) ≠ 0 := by
    intro h0
    have h3 := congrArg Zsqrtd.re h0
    rw [Zsqrtd.re_star, Zsqrtd.re_zero] at h3
    simp only at h3
    omega
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hπ0
  rw [Zsqrtd.ext_iff]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  constructor
  · linear_combination hc - c * hAB
  · linear_combination hd - d * hAB

/-- **The Jacobi sum of the quartic residue character** modulo `π = A + B i` (with `A` odd and
`B` even) is `π` or `-π`. -/
theorem leadH_jacobiSum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 2 = 1)
    (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = ⟨A, B⟩ ∨
      jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = -⟨A, B⟩ := by
  obtain ⟨w, hw⟩ := leadH_dvd_of_hom_eq_zero p hp hA hAB hf hfA (leadH_hom_jacobiSum p hp f hf)
  have hnorm := leadH_jacobiSum_mul_star p hp f hf
  obtain ⟨hre, him⟩ := leadH_jacobiSum_parity p hp f hf
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hp0 : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw1 : w * star w = 1 := by
    apply mul_left_cancel₀ hp0
    rw [hw, star_mul'] at hnorm
    rw [mul_one]
    nth_rewrite 1 [← hπ]
    linear_combination hnorm
  have hu : IsUnit w := (cm2E_norm_eq_one_iff w).mp (by
    have h := Zsqrtd.norm_eq_mul_conj w
    rw [hw1] at h
    exact_mod_cast h)
  rw [hw] at hre him ⊢
  rcases cm2E_unit_cases hu with rfl | rfl | rfl | rfl
  · left
    rw [mul_one]
  · right
    rw [mul_neg, mul_one]
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega

section gauss
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

/-- The prime `p` is not zero in a field of characteristic `q ≠ p`. -/
lemma leadH_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The prime `q` is a unit in `ZMod p`. -/
lemma leadH_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The fourth power of a quartic Gauss sum. -/
theorem leadH_gaussSum_pow_four (χ : MulChar (ZMod p) K) (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 4 = (p : K) * jacobiSum χ χ ^ 2 := by
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  have hq : (χ ^ 2).IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr (by
    rw [← pow_mul]
    exact hχ4)
  have h2 := gaussSum_sq hχ2 hq hψ
  have h3 : (χ ^ 2) (-1) = 1 := by
    rw [MulChar.pow_apply' _ two_ne_zero, ← map_pow, neg_one_sq, MulChar.map_one]
  rw [h3, one_mul, ZMod.card] at h2
  have h1' : gaussSum (χ ^ 2) ψ * jacobiSum χ χ = gaussSum χ ψ * gaussSum χ ψ := by
    rw [pow_two]
    exact h1
  linear_combination (-(gaussSum χ ψ ^ 2 + gaussSum (χ ^ 2) ψ * jacobiSum χ χ)) * h1' +
    jacobiSum χ χ ^ 2 * h2

/-- Frobenius acts on a Gauss sum. -/
theorem leadH_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := leadH_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

/-- The relation for a prime `q` with `q % 4 = 1`. -/
theorem leadH_gauss_one (hpq : p ≠ q) (hq : q % 4 = 1) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * ((p : K) * jacobiSum χ χ ^ 2) ^ ((q - 1) / 4) = 1 := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχq : χ ^ q = χ := by
    have e : q = 4 * (q / 4) + 1 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ4, one_pow, one_mul]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]
    exact leadH_natCast_ne_zero hpq) hχ1 hψ
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul]
  have e : 4 * ((q - 1) / 4) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e2] at hfrob
  linear_combination hfrob

/-- The relation for a prime `q` with `q % 4 = 3`. -/
theorem leadH_gauss_three (hpq : p ≠ q) (hq : q % 4 = 3) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ ^ 2) ^ ((q + 1) / 4) = χ (-((q : ℕ) : ZMod p)) * (p : K) := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχ3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ4
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 4 * (q / 4) + 3 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 3) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ4, one_pow, one_mul, hχ3]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg : χ⁻¹ (-1) = χ (-1) := by
    rw [MulChar.inv_apply', inv_neg_one]
  rw [hneg] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  have hmq : χ (-((q : ℕ) : ZMod p)) = χ (-1) * χ ((q : ℕ) : ZMod p) := by
    rw [← map_mul, neg_one_mul]
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul, hmq]
  have e : 4 * ((q + 1) / 4) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination (-(gaussSum χ ψ ^ q * gaussSum χ ψ)) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob - χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv +
    χ ((q : ℕ) : ZMod p) * χ (-1) * hprod
end gauss

/-- **The Gauss sum relations for the quartic residue character.** Let `π = A + B i` be a
Gaussian prime of norm `p` (with `A` odd and `B` even), `χ` the quartic residue character
modulo `π`, `q ≠ p` an odd prime and `θ : ℤ[i] → K` a homomorphism to a field of characteristic
`q` that has a primitive additive character of `ZMod p`. Then
`θ (χ q) * (θ π ^ 3 * θ (star π)) ^ ((q - 1) / 4) = 1` if `q % 4 = 1`, and
`(θ π ^ 3 * θ (star π)) ^ ((q + 1) / 4) = θ (χ (-q)) * (θ π * θ (star π))` if `q % 4 = 3`. -/
theorem leadH_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 2 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p))
    {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    (q % 4 = 1 → leadH_hom I hI (leadH_chi p hp f hf ((q : ℕ) : ZMod p)) *
      (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q - 1) / 4) = 1) ∧
    (q % 4 = 3 → (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q + 1) / 4) =
      leadH_hom I hI (leadH_chi p hp f hf (-((q : ℕ) : ZMod p))) *
        (leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩))) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K q 2] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')
  have hχ4 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 4 = 1 := by
    rw [MulChar.ringHomComp_pow, leadH_chi_pow_four, MulChar.ringHomComp_one]
  have hχ2 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2 ≠ 1 := by
    intro h
    obtain ⟨a, ha0, ha⟩ := leadH_chi_exists_sq_eq_neg_one p hp f hf
    have h3 : ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2) a = 1 := by
      rw [h]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
    rw [MulChar.pow_apply' _ two_ne_zero, MulChar.ringHomComp_apply, ← map_pow, ha, map_neg,
      map_one] at h3
    apply h2K
    linear_combination -h3
  have hJ : jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 = leadH_hom I hI ⟨A, B⟩ ^ 2 := by
    rw [jacobiSum_ringHomComp]
    rcases leadH_jacobiSum p hp hA hB hAB f hf hfA with h | h
    · rw [h]
    · rw [h, map_neg, neg_sq]
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hpK : (p : K) = leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [← map_mul, hπ, map_natCast]
  have hpJ : (p : K) * jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 =
      leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [hJ, hpK]
    ring
  constructor
  · intro hq
    have h := leadH_gauss_one hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply] at h
    exact h
  · intro hq
    have h := leadH_gauss_three hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply, hpK] at h
    exact h

/-- The value in characteristic `q` of the quartic symbol modulo `q` of a Gaussian integer. -/
def leadH_Lam (q : ℕ) {K : Type*} [CommRing K] (I : K) (hI : I * I = -1) (α : GaussianInt) : K :=
  if q % 4 = 1 then (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) ^ ((q - 1) / 4)
  else leadH_hom I hI (star α) ^ ((q - 1) * ((q + 1) / 4))

/-- The exponent in the case `q % 4 = 3` is `(q² - 1) / 4`. -/
lemma leadH_exp_three {q : ℕ} (hq : q % 4 = 3) : (q - 1) * ((q + 1) / 4) * 4 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have e1 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
  have e2 : (4 * k + 3 + 1) / 4 = k + 1 := by omega
  rw [e1, e2]
  ring

/-- An odd prime is `1` or `3` modulo `4`. -/
lemma leadH_mod_four {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : q % 4 = 1 ∨ q % 4 = 3 := by
  rcases hq.eq_two_or_odd with h | h
  · exact absurd h hq2
  · omega

section basic
variable {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1)

lemma leadH_I_pow_four (hI : I * I = -1) : I ^ 4 = 1 := by
  linear_combination (I * I - 1) * hI

lemma leadH_I_pow_one (hI : I * I = -1) (hq : q % 4 = 1) : I ^ q = I := by
  have e : q = 4 * (q / 4) + 1 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 1) := by rw [← e]
    _ = I := by rw [pow_succ, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]

lemma leadH_I_pow_three (hI : I * I = -1) (hq : q % 4 = 3) : I ^ q = -I := by
  have e : q = 4 * (q / 4) + 3 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 3) := by rw [← e]
    _ = -I := by
      rw [pow_add, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]
      linear_combination I * hI

lemma leadH_Lam_mul (α β : GaussianInt) :
    leadH_Lam q I hI (α * β) = leadH_Lam q I hI α * leadH_Lam q I hI β := by
  unfold leadH_Lam
  split_ifs
  · rw [star_mul', map_mul, map_mul]
    ring
  · rw [star_mul', map_mul]
    ring

lemma leadH_Lam_one : leadH_Lam q I hI 1 = 1 := by
  unfold leadH_Lam
  split_ifs
  · rw [star_one, map_one, one_pow, one_mul, one_pow]
  · rw [star_one, map_one, one_pow]

/-- The symbol only depends on the images of the Gaussian integer and of its conjugate. -/
lemma leadH_Lam_congr {α β : GaussianInt} (h1 : leadH_hom I hI α = leadH_hom I hI β)
    (h2 : leadH_hom I hI (star α) = leadH_hom I hI (star β)) :
    leadH_Lam q I hI α = leadH_Lam q I hI β := by
  unfold leadH_Lam
  rw [h1, h2]
end basic

section qside
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- Frobenius fixes the integers. -/
lemma leadH_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

/-- Fermat's little theorem in `K`. -/
lemma leadH_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := by
    intro h
    exact hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have h := leadH_intCast_pow (K := K) (q := q) n
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact h

/-- Frobenius on the image of the Gaussian integers. -/
lemma leadH_hom_pow (z : GaussianInt) :
    leadH_hom I hI z ^ q = (z.re : K) + (z.im : K) * I ^ q := by
  rw [leadH_hom_apply, add_pow_char, mul_pow, leadH_intCast_pow, leadH_intCast_pow]

/-- If `q % 4 = 1`, Frobenius is the identity on the image of the Gaussian integers. -/
lemma leadH_hom_pow_one (hq : q % 4 = 1) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI z := by
  rw [leadH_hom_pow, leadH_I_pow_one I hI hq, leadH_hom_apply]

/-- If `q % 4 = 3`, Frobenius is the conjugation on the image of the Gaussian integers. -/
lemma leadH_hom_pow_three (hq : q % 4 = 3) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI (star z) := by
  rw [leadH_hom_pow, leadH_I_pow_three I hI hq, leadH_hom_star]
  ring

/-- If `q % 4 = 1`, a nonzero element of the image is a `(q - 1)`-th root of unity. -/
lemma leadH_hom_pow_sub_one (hq : q % 4 = 1) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact leadH_hom_pow_one I hI hq z

/-- If `q % 4 = 3`, a nonzero element of the image is a `(q² - 1)`-th root of unity. -/
lemma leadH_hom_pow_sq_sub_one (hq : q % 4 = 3) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ ((q - 1) * ((q + 1) / 4) * 4) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, leadH_exp_three hq, pow_mul, leadH_hom_pow_three I hI hq,
    leadH_hom_pow_three I hI hq, star_star]

/-- The image of the norm. -/
lemma leadH_hom_mul_hom_star (z : GaussianInt) :
    leadH_hom I hI z * leadH_hom I hI (star z) = ((z.norm : ℤ) : K) :=
  leadH_hom_mul_star I hI z

end qside

/-- The symbol is periodic of period `q`. -/
lemma leadH_Lam_periodic {q : ℕ} {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)
    (u v k : ℤ) :
    leadH_Lam q I hI ⟨u + q * k, v⟩ = leadH_Lam q I hI ⟨u, v⟩ ∧
      leadH_Lam q I hI ⟨u, v + q * k⟩ = leadH_Lam q I hI ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring

section qside
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- The symbol is `1` at a rational integer prime to `q`. -/
lemma leadH_Lam_intCast (hq2 : q ≠ 2) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadH_Lam q I hI (n : GaussianInt) = 1 := by
  have hs : star (n : GaussianInt) = (n : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp
  unfold leadH_Lam
  rw [hs, leadH_hom_intCast]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (3 + 1) * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, leadH_intCast_pow_sub_one hn, one_pow]

/-- The symbol is zero or a fourth root of unity. -/
lemma leadH_Lam_root (hq2 : q ≠ 2) (α : GaussianInt) :
    leadH_Lam q I hI α = 0 ∨ leadH_Lam q I hI α ^ 4 = 1 := by
  have hq5 := (Fact.out : q.Prime).two_le
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    by_cases hT : leadH_hom I hI α = 0
    · left
      rw [hT, zero_pow (by norm_num), zero_mul, zero_pow hm]
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', mul_zero, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 4 * 4 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 3 (q - 1), pow_mul, leadH_hom_pow_sub_one I hI hq hT,
      leadH_hom_pow_sub_one I hI hq hT', one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', zero_pow hm]
    right
    rw [← pow_mul]
    exact leadH_hom_pow_sq_sub_one I hI hq hT'

/-- The product of the symbols of a Gaussian integer and of its conjugate is `1` if `q` does
not divide the norm. -/
lemma leadH_Lam_star_mul (hq2 : q ≠ 2) {α : GaussianInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI (star α) * leadH_Lam q I hI α = 1 := by
  have hN := leadH_hom_mul_hom_star I hI α
  unfold leadH_Lam
  rw [star_star]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : leadH_hom I hI (star α) ^ 3 * leadH_hom I hI α *
        (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) =
        (leadH_hom I hI α * leadH_hom I hI (star α)) ^ 4 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 4 * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hα
  · have hq' : ¬ q % 4 = 1 := by omega
    simp only [if_neg hq']
    rw [← mul_pow, hN, pow_mul, leadH_intCast_pow_sub_one hα, one_pow]

/-- The symbol vanishes if `q` divides the norm. -/
lemma leadH_Lam_eq_zero (hq2 : q ≠ 2) {α : GaussianInt} (hα : (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI α = 0 := by
  have hq5 := (Fact.out : q.Prime).two_le
  have hN := leadH_hom_mul_hom_star I hI α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    have e : leadH_hom I hI α ^ 3 * leadH_hom I hI (star α) =
        leadH_hom I hI α ^ 2 * (leadH_hom I hI α * leadH_hom I hI (star α)) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    have hT' : leadH_hom I hI (star α) = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · rw [← leadH_hom_pow_three I hI hq, h, zero_pow (by omega)]
      · exact h
    rw [hT', zero_pow hm]
end qside

/-- The case `q % 4 = 1`. -/
lemma leadH_star_eq_Lam_one {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1)
    (hq : q % 4 = 1) {u π : GaussianInt} (hu : u * star u = 1)
    (h : leadH_hom I hI u *
      (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) = 1) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  unfold leadH_Lam
  rw [if_pos hq]
  have h1 : leadH_hom I hI u * leadH_hom I hI (star u) = 1 := by
    rw [← map_mul, hu, map_one]
  linear_combination (-(leadH_hom I hI (star u))) * h +
    (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) * h1

section recip
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- The case `q % 4 = 3`. -/
lemma leadH_star_eq_Lam_three (hq : q % 4 = 3) {u π : GaussianInt}
    (hπ : leadH_hom I hI π * leadH_hom I hI (star π) ≠ 0)
    (h : (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4) =
      leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  have hT : leadH_hom I hI (star π) ^ q = leadH_hom I hI π := by
    rw [leadH_hom_pow_three I hI hq, star_star]
  have hT2 : leadH_hom I hI π ^ q = leadH_hom I hI (star π) := leadH_hom_pow_three I hI hq π
  have hT'0 : leadH_hom I hI (star π) ≠ 0 := right_ne_zero_of_mul hπ
  have h' : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q := by
    rw [h]
  have e_l : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      ((leadH_hom I hI π ^ q) ^ 3 * leadH_hom I hI (star π) ^ q) ^ ((q + 1) / 4) := by ring
  have e_r : (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q =
      leadH_hom I hI u ^ q * (leadH_hom I hI π ^ q * leadH_hom I hI (star π) ^ q) := by ring
  rw [e_l, e_r, hT2, hT, leadH_hom_pow_three I hI hq u] at h'
  have e1 : leadH_hom I hI (star π) ^ 3 * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 3) := by
    rw [← hT, ← pow_add]
    congr 1
    omega
  have e2 : leadH_hom I hI (star π) * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 1) := by
    rw [← hT, ← pow_succ']
  rw [e1, e2, ← pow_mul] at h'
  have hm : 4 * ((q + 1) / 4) = q + 1 := by omega
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  have hexp : (q + 3) * ((q + 1) / 4) = (q - 1) * ((q + 1) / 4) + (q + 1) := by
    have e3 : q + 3 = (q - 1) + 4 := by omega
    rw [e3, add_mul, hm]
  unfold leadH_Lam
  rw [if_neg (by omega)]
  apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT'0)
  rw [← pow_add, ← hexp]
  exact h'.symm
end recip

/-- The conjugate of a unit or zero. -/
lemma leadH_star_cases {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    star u = 0 ∨ star u = 1 ∨ star u = -1 ∨ star u = ⟨0, 1⟩ ∨ star u = ⟨0, -1⟩ := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))

/-- The square root of `-1` in `ZMod p` attached to `A + B i`. -/
lemma leadH_exists_f (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) :
    ∃ f : ZMod p, f * f = -1 ∧ f * (A : ZMod p) = (B : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hfA : (B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) = (B : ZMod p) := by
    rw [mul_assoc, inv_mul_cancel₀ hA0, mul_one]
  refine ⟨(B : ZMod p) * (A : ZMod p)⁻¹, ?_, hfA⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hA0)
  linear_combination ((B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) + (B : ZMod p)) * hfA + hABp

/-- The conjugate of the quartic residue symbol of `x` modulo `A + B i` satisfies the residue
condition of a quartic Hecke character. -/
lemma leadH_residue (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {x : ZMod p} (hx : x ≠ 0) :
    ((((star (leadH_chi p hp f hf x)).re * A + (star (leadH_chi p hp f hf x)).im * B : ℤ) :
      ZMod p)) * x ^ ((p - 1) / 4) = (A : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hu := leadH_chi_mul_star p hp f hf hx
  have hxy : (((leadH_chi p hp f hf x).re : ℤ) : ZMod p) ^ 2 +
      (((leadH_chi p hp f hf x).im : ℤ) : ZMod p) ^ 2 = 1 := by
    have h := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
    have h' := congrArg (fun z : ℤ ↦ (z : ZMod p)) h
    push_cast at h'
    linear_combination h'
  have h := leadH_hom_chi p hp f hf x
  rw [leadH_hom_apply] at h
  rw [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  apply mul_left_cancel₀ hA0
  linear_combination
    (-((A : ZMod p) * (((leadH_chi p hp f hf x).re : ZMod p) * A -
      ((leadH_chi p hp f hf x).im : ZMod p) * B))) * h +
    ((((leadH_chi p hp f hf x).re : ZMod p) * A - ((leadH_chi p hp f hf x).im : ZMod p) * B) *
      ((leadH_chi p hp f hf x).im : ZMod p)) * hfA +
    (A : ZMod p) ^ 2 * hxy - ((leadH_chi p hp f hf x).im : ZMod p) ^ 2 * hABp

/-- The algebraic closure of `ZMod q` has a square root of `-1`. -/
lemma leadH_exists_I (q : ℕ) [Fact q.Prime] : ∃ I : AlgebraicClosure (ZMod q), I * I = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod q)) (n := 2)
    (by norm_num)
  exact ⟨z, by rw [← pow_two]; exact hz⟩

/-- A square root of `-1` in the algebraic closure of `ZMod q`. -/
noncomputable def leadH_I (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (leadH_exists_I q)

lemma leadH_I_mul_self (q : ℕ) [Fact q.Prime] : leadH_I q * leadH_I q = -1 :=
  Classical.choose_spec (leadH_exists_I q)

/-- The algebraic closure of `ZMod q` has a primitive additive character of `ZMod p`, for a
prime `p ≠ q`. -/
lemma leadH_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  haveI : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

/-- `2` is not zero in the algebraic closure of `ZMod q` for an odd prime `q`. -/
lemma leadH_two_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (2 : AlgebraicClosure (ZMod q)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 2] at h'
  exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')

/-- The quartic symbol modulo the odd prime `q`, with values in `{0, 1, i, -1, -i}`: the quartic
Hecke character of `q*`. -/
noncomputable def leadH_epsQ (q : ℕ) [Fact q.Prime] (α : GaussianInt) : GaussianInt :=
  leadH_lift (leadH_I q) (leadH_Lam q (leadH_I q) (leadH_I_mul_self q) α)

/-- **The quartic reciprocity law for an odd rational prime `q` and a Gaussian prime**
`π = A + B i` of norm `p ≠ q` (with `A ≡ 1` modulo `4` and `B` even): the symbol of `π` modulo
`q` is the conjugate of the quartic residue symbol modulo `π` of `q` (if `q % 4 = 1`) or of `-q`
(if `q % 4 = 3`). -/
theorem leadH_epsQ_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    (q % 4 = 1 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf ((q : ℕ) : ZMod p))) ∧
    (q % 4 = 3 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf (-((q : ℕ) : ZMod p)))) := by
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  obtain ⟨ψ, hψ⟩ := leadH_exists_primitiveChar p q hpq
  have hrec := leadH_recip_K p q hp hq2 hpq (by omega : A % 2 = 1) hB hAB f hf hfA
    (leadH_I q) hI ψ hψ
  have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  constructor
  · intro hq4
    have hu := leadH_chi_mul_star p hp f hf hx0
    have hstar := leadH_star_eq_Lam_one (leadH_I q) hI hq4 hu (hrec.1 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))
  · intro hq4
    have hπ : leadH_hom (leadH_I q) hI ⟨A, B⟩ * leadH_hom (leadH_I q) hI (star ⟨A, B⟩) ≠ 0 := by
      rw [leadH_hom_mul_star]
      have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
        rw [Zsqrtd.norm_def]
        simp only
        linarith
      rw [hnorm, Int.cast_natCast]
      exact leadH_natCast_ne_zero hpq
    have hstar := leadH_star_eq_Lam_three (leadH_I q) hI hq4 hπ (hrec.2 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))

/-- **Stages S3 and S4.** The function `leadH_epsQ q` is the quartic Hecke character of `q` if
`q % 4 = 1`, and of `-q` if `q % 4 = 3`. -/
theorem leadH_good_prime (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    leadH_Good (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) (leadH_epsQ q) := by
  have hq : q.Prime := Fact.out
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  have hdvd : ∀ p : ℕ, p.Prime →
      ((p : ℤ) ∣ (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) ↔ p = q) := by
    intro p hp
    split_ifs
    · rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
    · rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro p hp hpq h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsQ
    rw [leadH_Lam_one, leadH_lift_one]
  · intro α β _ _ _ _
    unfold leadH_epsQ
    rw [leadH_Lam_mul]
    exact leadH_lift_mul hI h2 (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 α))
      (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 β))
  · intro α _ _
    unfold leadH_epsQ
    by_cases hα : (q : ℤ) ∣ α.norm
    · rw [leadH_Lam_eq_zero _ hI hq2 hα,
        leadH_Lam_eq_zero _ hI hq2 (α := star α) (by rwa [Zsqrtd.norm_conj]),
        leadH_lift_zero hI, star_zero]
    · have h1 := leadH_Lam_star_mul _ hI hq2 hα
      have ha : leadH_Lam q (leadH_I q) hI α ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 α).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1
          exact zero_ne_one h1)
      have hb : leadH_Lam q (leadH_I q) hI (star α) ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 (star α)).resolve_left (fun h0 ↦ by
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1)
      exact leadH_lift_star_of_mul_eq_one hI h2 hb ha h1
  · refine ⟨q, hq.pos, fun u v k ↦ ?_⟩
    unfold leadH_epsQ
    rw [(leadH_Lam_periodic _ hI u v k).1, (leadH_Lam_periodic _ hI u v k).2]
    exact ⟨rfl, rfl⟩
  · intro p hp _
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := -(p : GaussianInt)) (by
        rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, hpq]
        exact Dvd.intro _ rfl), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have e : -(p : GaussianInt) = ((-(p : ℤ) : ℤ) : GaussianInt) := by
        push_cast
        rfl
      unfold leadH_epsQ
      rw [e, leadH_Lam_intCast _ hI hq2 (n := -(p : ℤ)) (by
        rw [dvd_neg]
        exact hndvd p hp hpq), leadH_lift_one]
  · intro p hp h1 A B hA hB hAB
    have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
      rw [Zsqrtd.norm_def]
      simp only
      linarith
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := ⟨A, B⟩) (by rw [hnorm, hpq]), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      haveI : Fact p.Prime := ⟨hp⟩
      have hqN : ¬ (q : ℤ) ∣ (⟨A, B⟩ : GaussianInt).norm := by
        rw [hnorm]
        exact hndvd p hp hpq
      have h1' := leadH_Lam_star_mul _ hI hq2 hqN
      have hL4 : leadH_Lam q (leadH_I q) hI ⟨A, B⟩ ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 _).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1'
          exact zero_ne_one h1')
      refine ⟨leadH_lift_mul_star hI h2 hL4, ?_⟩
      obtain ⟨f, hf, hfA⟩ := leadH_exists_f p h1 hA hAB
      have hrec := leadH_epsQ_eq p q h1 hq2 hpq hA hB hAB f hf hfA
      have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
      rcases leadH_mod_four hq hq2 with hq4 | hq4
      · rw [if_pos hq4, hrec.1 hq4, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA hx0
      · rw [if_neg (by omega), hrec.2 hq4, Int.cast_neg, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA (neg_ne_zero.mpr hx0)

section leadH_local
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The local polynomial at an odd prime `p` of an elliptic curve over the rationals that is
related by a variable change to `y² = x³ + b x`, where `b` is an integer that is divisible by
`p` and not by `p ^ 4`, is `1`: the reduction is additive. -/
theorem leadH_localPolynomial_of_additive (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (b : ℤ) (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpb : (p : ℤ) ∣ b) (hp4 : ¬ (p : ℤ) ^ 4 ∣ b) :
    (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
  have hπ : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((p : ℕ) : v.adicCompletionIntegers ℚ)} :=
    OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨p, hp⟩
  have h2 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣ 2 := by
    intro hd
    have hd' : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
        ((2 : ℤ) : v.adicCompletionIntegers ℚ) := by
      rwa [Int.cast_ofNat]
    have h3 : (p : ℤ) ∣ 2 := OMATW.tw4A1_dvd_of_intCast hp (OMATW.tw4A1_not_isUnit hπ) 2 hd'
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hπb : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
      ((b : ℤ) : v.adicCompletionIntegers ℚ) := by
    have hd := Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) _ _ hpb
    rwa [Int.cast_natCast] at hd
  have hπ4 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ^ 4 ∣
      ((b : ℤ) : v.adicCompletionIntegers ℚ) :=
    fun hd => hp4 (OMATW.tw4A1_pow_dvd_of_intCast hp hπ 4 b hd)
  obtain ⟨hmin, hΔ, hc₄⟩ := OMATW.tw4A1_isMinimal_of_uniformizer
    (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ) hπ h2
    (b : v.adicCompletionIntegers ℚ) hπb hπ4
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic)
  refine OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄
    (C.map (algebraMap ℚ (v.adicCompletion ℚ))) ?_
  rw [WeierstrassCurve.baseChange, map_variableChange, h]
  ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast]

/-- The local polynomial at `2` of an elliptic curve over the rationals that is related by a
variable change to `y² = x³ + b x`, where `b` is an integer that is not divisible by `16`,
is `1`: the reduction is additive. -/
theorem leadH_localPolynomial_two (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (b : ℤ) (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    (hb : ¬ (16 : ℤ) ∣ b) :
    (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have h2 : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) = Ideal.span {2} :=
    OMACME.maximalIdeal_two
  obtain ⟨W, hW⟩ : ∃ W : WeierstrassCurve ℤ, W = ⟨0, 0, 0, b, 0⟩ := ⟨_, rfl⟩
  have hΔ₀ : W.Δ = -64 * b ^ 3 := by
    rw [hW]
    exact OMATW.tw4A2_Δ b
  have hc₀ : W.c₄ = -48 * b := by
    rw [hW]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : (2 : ℤ) ∣ W.Δ := by
    rw [hΔ₀]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hc₄ : (2 : ℤ) ∣ W.c₄ := by
    rw [hc₀]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄) := by
    rw [hΔ₀, hc₀]
    by_cases hb2 : (2 : ℤ) ∣ b
    · right
      constructor <;> omega
    · left
      intro h12
      have h3 : (2 : ℤ) ∣ b ^ 3 := by
        generalize b ^ 3 = c at h12
        omega
      exact hb2 (Int.prime_two.dvd_of_dvd_pow h3)
  have hΔ₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ =
      ((W.Δ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
  have hc₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ =
      ((W.c₄ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₄, eq_intCast]
  have hmin' : IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
    rcases hmin with hmin | ⟨h5, h8⟩
    · refine OMACM8.cm8P2b_isMinimal_of_Δ h2 _ ?_
      rwa [hΔ₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
    · refine OMACM8.cm8P2b_isMinimal_of_c₄ h2 _ ?_ ?_
      · rwa [hc₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
      · rwa [hc₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic)
  refine OMACME.localPolynomial_eq_one_of_isMinimal (E.baseChange (v.adicCompletion ℚ))
    ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) ?_ ?_
    (C.map (algebraMap ℚ (v.adicCompletion ℚ))) ?_
  · rw [map_Δ]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)
    rw [h2, Ideal.mem_span_singleton, hΔ₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.Δ hΔ
  · rw [map_c₄]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)
    rw [h2, Ideal.mem_span_singleton, hc₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.c₄ hc₄
  · rw [WeierstrassCurve.baseChange, map_variableChange, h, ← OMATW.tw4A2_map_eq, ← hW,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
end leadH_local

/-- The coefficients at the powers of a prime vanish when the local polynomial is `1`. -/
lemma leadH_LFunction_prime_pow_of_localPolynomial (E : WeierstrassCurve ℚ) (p : ℕ)
    (hp : p.Prime)
    (h : (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)).adicCompletion
          ℚ)).localPolynomial
            ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
              IsDedekindDomain.HeightOneSpectrum
                (NumberField.RingOfIntegers ℚ)).adicCompletionIntegers ℚ) = 1) (j : ℕ) :
    E.LFunction (p ^ (j + 1)) = 0 := by
  have h' := OMACM2.cm2F_LFunction_prime_pow E ⟨p, hp⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h'
  rw [h, Polynomial.coe_one, hps] at h'
  rw [h', PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

/-- The coefficients of the L-function of an elliptic curve over the rationals that is related
by a variable change to `y² = x³ + b x`, where the integer `b` is not divisible by a fourth
power of a prime, are the coefficients attached to a quartic Hecke character of `b`. -/
theorem leadH_LFunction_eq_of_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange ℚ) (b : ℤ) (hb : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b)
    (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    {ε : GaussianInt → GaussianInt} (hε : leadH_Good b ε) (m : ℕ) :
    E.LFunction m = leadH_coeff ε m := by
  have h16 : ¬ (16 : ℤ) ∣ b := by
    intro hd
    exact hb 2 Nat.prime_two (by norm_num; exact hd)
  have hmult := OMAHecke.isMultiplicative_LFunction E
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨leadH_coeff ε, leadH_coeff_zero ε⟩ : ArithmeticFunction ℤ) :=
    ⟨leadH_coeff_one hε, fun {m₁ m₂} h ↦ leadH_coeff_mul hε h⟩
  have key : (E.LFunction : ArithmeticFunction ℤ) = ⟨leadH_coeff ε, leadH_coeff_zero ε⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show E.LFunction (p ^ i) = leadH_coeff ε (p ^ i)
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hp2 : p = 2
    ·
      subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
      · rw [leadH_coeff_two_pow]
        exact leadH_LFunction_prime_pow_of_localPolynomial E 2 Nat.prime_two
          (leadH_localPolynomial_two E C b h h16) j
    · by_cases hpb : (p : ℤ) ∣ b
      ·
        rcases i with _ | j
        · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        · rw [leadH_coeff_prime_pow_of_dvd hε hpp hp2 hpb j]
          exact leadH_LFunction_prime_pow_of_localPolynomial E p hpp
            (leadH_localPolynomial_of_additive E C b h p hpp hp2 hpb (hb p hpp)) j
      ·
        have hΔ : ¬ (p : ℤ) ∣ (⟨0, 0, 0, b, 0⟩ : WeierstrassCurve ℤ).Δ := by
          rw [OMATW.tw4A2_Δ]
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
          intro hd
          rcases hpZ.dvd_or_dvd hd with hd | hd
          · exact OMACM8.not_dvd_two_pow hpp hp2 (d := -64) 6 (Or.inr (by norm_num)) hd
          · exact hpb (hpZ.dvd_of_dvd_pow hd)
        have hbr := OMAAE.bridge E ⟨0, 0, 0, b, 0⟩ C (by rw [h, OMATW.tw4A2_map_eq]) p hpp hΔ
        have h1 : E.LFunction p = leadH_coeff ε p := by
          rw [hbr.1, leadH_coeff_prime hε p hp2 hpb]
        induction i using Nat.twoStepInduction with
        | zero => rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        | one => rw [pow_one, h1]
        | more j ih0 ih1 =>
          rw [hbr.2 j, leadH_coeff_prime_pow hε hpp hp2 hpb j, ih0, ih1, h1]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f m) key

/-- Every nonzero integer is `b * e ^ 4` with `b` not divisible by a fourth power of a prime. -/
lemma leadH_exists_fourth_power_free : ∀ (n : ℕ) (N : ℤ), N.natAbs = n → N ≠ 0 →
    ∃ (b : ℤ) (e : ℕ), 0 < e ∧ N = b * (e : ℤ) ^ 4 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN
    by_cases hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ N
    · exact ⟨N, 1, one_pos, by simp, hfree⟩
    · push Not at hfree
      obtain ⟨p, hp, N', rfl⟩ := hfree
      have hN' : N' ≠ 0 := right_ne_zero_of_mul hN
      have hlt : N'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have h1 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
        have h2 : 0 < N'.natAbs := Int.natAbs_pos.mpr hN'
        nlinarith
      obtain ⟨b, e, he, hbe, hb⟩ := ih N'.natAbs hlt N' rfl hN'
      refine ⟨b, p * e, Nat.mul_pos hp.pos he, ?_, hb⟩
      rw [hbe]
      push_cast
      ring

/-- The quartic Hecke character of a prime number `q`. -/
noncomputable def leadH_epsPrime (q : ℕ) (α : GaussianInt) : GaussianInt :=
  if h : q.Prime then
    if q = 2 then leadH_epsTwo α
    else if q % 4 = 1 then @leadH_epsQ q ⟨h⟩ α
    else leadH_epsNegOne α * @leadH_epsQ q ⟨h⟩ α
  else 1

theorem leadH_good_epsPrime (q : ℕ) (hq : q.Prime) :
    leadH_Good (q : ℤ) (leadH_epsPrime q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · have e : leadH_epsPrime q = leadH_epsTwo := by
      funext α
      unfold leadH_epsPrime
      rw [dif_pos hq, if_pos hq2]
    rw [e, hq2]
    exact_mod_cast leadH_good_two
  · have hgood := leadH_good_prime q hq2
    by_cases h1 : q % 4 = 1
    · have e : leadH_epsPrime q = leadH_epsQ q := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_pos h1]
      rw [e]
      rw [if_pos h1] at hgood
      exact hgood
    · have e : leadH_epsPrime q = fun α ↦ leadH_epsNegOne α * leadH_epsQ q α := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_neg h1]
      rw [e]
      rw [if_neg h1] at hgood
      have h2 := leadH_good_mul leadH_good_neg_one hgood
      have e2 : (-1 : ℤ) * -(q : ℤ) = q := by ring
      rw [e2] at h2
      exact h2

/-- The quartic Hecke character of a nonzero natural number: the product of the characters of
its prime factors. -/
noncomputable def leadH_epsNat (n : ℕ) (α : GaussianInt) : GaussianInt :=
  n.factorization.prod fun q k ↦ leadH_epsPrime q α ^ k

lemma leadH_epsNat_one (α : GaussianInt) : leadH_epsNat 1 α = 1 := by
  unfold leadH_epsNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma leadH_epsNat_prime_mul {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (α : GaussianInt) :
    leadH_epsNat (p * n) α = leadH_epsPrime p α * leadH_epsNat n α := by
  unfold leadH_epsNat
  have h1 : (Finsupp.single p 1 + n.factorization).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) *
        n.factorization.prod (fun q k ↦ leadH_epsPrime q α ^ k) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      leadH_epsPrime p α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hp.ne_zero hn, hp.factorization, h1, h2, pow_one]

theorem leadH_good_epsNat (n : ℕ) (hn : n ≠ 0) : leadH_Good (n : ℤ) (leadH_epsNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : leadH_epsNat 1 = fun _ ↦ 1 := funext leadH_epsNat_one
    rw [e]
    exact_mod_cast leadH_good_one
  | prime_mul p n hp ih =>
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : leadH_epsNat (p * n) = fun α ↦ leadH_epsPrime p α * leadH_epsNat n α :=
      funext (leadH_epsNat_prime_mul hp hn0)
    rw [e, Nat.cast_mul]
    exact leadH_good_mul (leadH_good_epsPrime p hp) (ih hn0)

/-- The quartic Hecke character of a nonzero integer. -/
noncomputable def leadH_eps (a : ℤ) (α : GaussianInt) : GaussianInt :=
  (if a < 0 then leadH_epsNegOne α else 1) * leadH_epsNat a.natAbs α

/-- **The explicit quartic Hecke character of a nonzero integer.** -/
theorem leadH_good_eps (a : ℤ) (ha : a ≠ 0) : leadH_Good a (leadH_eps a) := by
  have hnat := leadH_good_epsNat a.natAbs (Int.natAbs_ne_zero.mpr ha)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have e : leadH_eps a = fun α ↦ leadH_epsNegOne α * leadH_epsNat a.natAbs α := by
      funext α
      unfold leadH_eps
      rw [if_pos hneg]
    have h2 := leadH_good_mul leadH_good_neg_one hnat
    have e2 : (-1 : ℤ) * (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
      ring
    rw [e2] at h2
    rw [e]
    exact h2
  · have e : leadH_eps a = leadH_epsNat a.natAbs := by
      funext α
      unfold leadH_eps
      rw [if_neg (not_lt.mpr hpos.le), one_mul]
    have e2 : (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [e2] at hnat
    rw [e]
    exact hnat

lemma leadH_epsNegOne_periodic (u v N : ℤ) (hN : (4 : ℤ) ∣ N) :
    leadH_epsNegOne ⟨u + N, v⟩ = leadH_epsNegOne ⟨u, v⟩ ∧
      leadH_epsNegOne ⟨u, v + N⟩ = leadH_epsNegOne ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsNegOne
  refine ⟨rfl, ?_⟩
  have h : (v + 4 * c) % 4 = v % 4 := by omega
  simp only [h]

lemma leadH_epsTwo_periodic (u v N : ℤ) (hN : (8 : ℤ) ∣ N) :
    leadH_epsTwo ⟨u + N, v⟩ = leadH_epsTwo ⟨u, v⟩ ∧
      leadH_epsTwo ⟨u, v + N⟩ = leadH_epsTwo ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsTwo
  refine ⟨rfl, ?_⟩
  apply cm2E_unit_congr
  show (-(v + 8 * c)) % 8 = (-v) % 8
  omega

lemma leadH_epsQ_periodic (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    leadH_epsQ q ⟨u + N, v⟩ = leadH_epsQ q ⟨u, v⟩ ∧
      leadH_epsQ q ⟨u, v + N⟩ = leadH_epsQ q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsQ
  rw [(leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).1,
    (leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).2]
  exact ⟨rfl, rfl⟩

lemma leadH_epsPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (8 * (q : ℤ)) ∣ N) :
    leadH_epsPrime q ⟨u + N, v⟩ = leadH_epsPrime q ⟨u, v⟩ ∧
      leadH_epsPrime q ⟨u, v + N⟩ = leadH_epsPrime q ⟨u, v⟩ := by
  have h8 : (8 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have h4 : (4 : ℤ) ∣ N := (by norm_num : (4 : ℤ) ∣ 8).trans h8
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold leadH_epsPrime
  by_cases h : q.Prime
  · simp only [dif_pos h]
    by_cases hq2 : q = 2
    · simp only [if_pos hq2]
      exact leadH_epsTwo_periodic u v N h8
    · by_cases h1 : q % 4 = 1
      · simp only [if_neg hq2, if_pos h1]
        exact @leadH_epsQ_periodic q ⟨h⟩ u v N hq
      · simp only [if_neg hq2, if_neg h1]
        obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v N h4
        obtain ⟨b1, b2⟩ := @leadH_epsQ_periodic q ⟨h⟩ u v N hq
        exact ⟨by rw [a1, b1], by rw [a2, b2]⟩
  · simp only [dif_neg h]
    exact ⟨trivial, trivial⟩

lemma leadH_epsNat_periodic (n : ℕ) (u v N : ℤ) (hN : (8 * (n : ℤ)) ∣ N) :
    leadH_epsNat n ⟨u + N, v⟩ = leadH_epsNat n ⟨u, v⟩ ∧
      leadH_epsNat n ⟨u, v + N⟩ = leadH_epsNat n ⟨u, v⟩ := by
  have hq : ∀ q ∈ n.factorization.support, (8 * (q : ℤ)) ∣ N := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 8
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold leadH_epsNat
  constructor
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).1]
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).2]

/-- The explicit character of `a` is periodic of period `8 * a`. -/
theorem leadH_eps_periodic (a u v k : ℤ) :
    leadH_eps a ⟨u + 8 * a * k, v⟩ = leadH_eps a ⟨u, v⟩ ∧
      leadH_eps a ⟨u, v + 8 * a * k⟩ = leadH_eps a ⟨u, v⟩ := by
  have h1 : (8 * (a.natAbs : ℤ)) ∣ 8 * a * k := by
    rw [mul_assoc]
    exact mul_dvd_mul_left 8 ((Int.natAbs_dvd.mpr dvd_rfl).mul_right k)
  have h4 : (4 : ℤ) ∣ 8 * a * k := ⟨2 * a * k, by ring⟩
  obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v _ h4
  obtain ⟨b1, b2⟩ := leadH_epsNat_periodic a.natAbs u v _ h1
  unfold leadH_eps
  exact ⟨by rw [a1, b1], by rw [a2, b2]⟩
end OMAQR

namespace OMAStep

open OMAQR OMACM2

/-- The four units of the Gaussian integers. -/
def IsU (u : GaussianInt) : Prop := u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩

lemma isU_mul {u v : GaussianInt} (hu : IsU u) (hv : IsU v) : IsU (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    unfold IsU <;> decide

lemma isU_star_mul {u : GaussianInt} (hu : IsU u) : star u * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma isU_mul_star {u : GaussianInt} (hu : IsU u) : u * star u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma isU_norm {u : GaussianInt} (hu : IsU u) : u.norm = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The unit `u` such that `z = u * α` with `α.re % 4 = 1` and `α.im % 2 = 0` (zero if the norm of
`z` is even). -/
def unitPart (z : GaussianInt) : GaussianInt :=
  if z.re % 4 = 1 ∧ z.im % 2 = 0 then 1
  else if z.re % 4 = 3 ∧ z.im % 2 = 0 then -1
  else if z.im % 4 = 1 ∧ z.re % 2 = 0 then ⟨0, 1⟩
  else if z.im % 4 = 3 ∧ z.re % 2 = 0 then ⟨0, -1⟩
  else 0

lemma unitPart_even {z : GaussianInt} (h : (z.re + z.im) % 2 = 0) : unitPart z = 0 := by
  unfold unitPart
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma unitPart_unit_mul {u α : GaussianInt} (hu : IsU u) (h1 : α.re % 4 = 1)
    (h2 : α.im % 2 = 0) : unitPart (u * α) = u := by
  unfold unitPart
  rcases hu with rfl | rfl | rfl | rfl
  · rw [one_mul, if_pos ⟨h1, h2⟩]
  · rw [neg_one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, if_neg (by omega), if_pos (by omega)]
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma unitPart_odd {z : GaussianInt} (h : (z.re + z.im) % 2 = 1) :
    IsU (unitPart z) ∧ (star (unitPart z) * z).re % 4 = 1 ∧
      (star (unitPart z) * z).im % 2 = 0 := by
  unfold unitPart
  by_cases h1 : z.re % 4 = 1 ∧ z.im % 2 = 0
  · rw [if_pos h1, star_one, one_mul]
    exact ⟨Or.inl rfl, h1.1, h1.2⟩
  rw [if_neg h1]
  by_cases h2 : z.re % 4 = 3 ∧ z.im % 2 = 0
  · rw [if_pos h2, star_neg, star_one, neg_one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
    exact ⟨Or.inr (Or.inl rfl), by omega, by omega⟩
  rw [if_neg h2]
  by_cases h3 : z.im % 4 = 1 ∧ z.re % 2 = 0
  · rw [if_pos h3]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
  rw [if_neg h3]
  by_cases h4 : z.im % 4 = 3 ∧ z.re % 2 = 0
  · rw [if_pos h4]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
  exfalso
  omega

lemma exists_unit_mul {z : GaussianInt} (h : (z.re + z.im) % 2 = 1) :
    ∃ u α : GaussianInt, IsU u ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 ∧ z = u * α := by
  obtain ⟨hu, h1, h2⟩ := unitPart_odd h
  refine ⟨unitPart z, star (unitPart z) * z, hu, h1, h2, ?_⟩
  rw [← mul_assoc, isU_mul_star hu, one_mul]

lemma parity_mul_left {z w : GaussianInt} (h : (z.re + z.im) % 2 = 0) :
    ((z * w).re + (z * w).im) % 2 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, z.re + z.im = 2 * t := ⟨(z.re + z.im) / 2, by omega⟩
  have e : (z * w).re + (z * w).im = 2 * (t * (w.re + w.im) - z.im * w.im) := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination (w.re + w.im) * ht
  rw [e]
  exact Int.mul_emod_right 2 _

/-- The character on the Gaussian integers attached to `ε`: at `z = u * α` it is `u⁻¹ * ε α`. -/
def chiZ (ε : GaussianInt → GaussianInt) (z : GaussianInt) : GaussianInt :=
  star (unitPart z) * ε (star (unitPart z) * z)

lemma chiZ_even (ε : GaussianInt → GaussianInt) {z : GaussianInt}
    (h : (z.re + z.im) % 2 = 0) : chiZ ε z = 0 := by
  unfold chiZ
  rw [unitPart_even h, star_zero, zero_mul]

lemma chiZ_unit_mul (ε : GaussianInt → GaussianInt) {u α : GaussianInt} (hu : IsU u)
    (h1 : α.re % 4 = 1) (h2 : α.im % 2 = 0) : chiZ ε (u * α) = star u * ε α := by
  unfold chiZ
  rw [unitPart_unit_mul hu h1 h2, ← mul_assoc, isU_star_mul hu, one_mul]

lemma chiZ_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    chiZ ε 1 = 1 := by
  have h := chiZ_unit_mul ε (u := 1) (α := 1) (Or.inl rfl) (by decide) (by decide)
  rw [one_mul, star_one, one_mul, hε.one] at h
  exact h

lemma chiZ_mul {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    (z w : GaussianInt) : chiZ ε (z * w) = chiZ ε z * chiZ ε w := by
  rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hz | hz
  · rw [chiZ_even ε hz, chiZ_even ε (parity_mul_left hz), zero_mul]
  rcases Int.emod_two_eq_zero_or_one (w.re + w.im) with hw | hw
  · rw [chiZ_even ε hw, mul_comm z w, chiZ_even ε (parity_mul_left hw), mul_zero]
  obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hz
  obtain ⟨v, β, hv, k1, k2, rfl⟩ := exists_unit_mul hw
  have hprod := cm2E_mod_mul h1 h2 k1 k2
  have e : u * α * (v * β) = (u * v) * (α * β) := by ring
  rw [e, chiZ_unit_mul ε (isU_mul hu hv) (by rw [Zsqrtd.re_mul]; exact hprod.1)
    (by rw [Zsqrtd.im_mul]; exact hprod.2), chiZ_unit_mul ε hu h1 h2, chiZ_unit_mul ε hv k1 k2,
    hε.mul α β h1 h2 k1 k2, star_mul']
  ring

/-- The character only depends on its argument modulo `m`, if `4 ∣ m` and `ε` has period `m`. -/
lemma chiZ_congr {ε : GaussianInt → GaussianInt} {m : ℕ} (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    {z z' : GaussianInt} (h : (m : GaussianInt) ∣ z - z') : chiZ ε z = chiZ ε z' := by
  obtain ⟨w, hw⟩ := h
  have hre : z.re = z'.re + (m : ℤ) * w.re := by
    have h1 := congrArg Zsqrtd.re hw
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at h1
    linarith
  have him : z.im = z'.im + (m : ℤ) * w.im := by
    have h1 := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at h1
    linarith
  have key : ∀ x y s t : ℤ, ε ⟨x + (m : ℤ) * s, y + (m : ℤ) * t⟩ = ε ⟨x, y⟩ := fun x y s t ↦ by
    rw [(hper _ _ s).1, (hper _ _ t).2]
  obtain ⟨c, hc⟩ := h4
  have hmc : (m : ℤ) = 4 * (c : ℤ) := by exact_mod_cast hc
  have hu : unitPart z = unitPart z' := by
    unfold unitPart
    have e1 : z.re % 4 = z'.re % 4 := by
      rw [hre, hmc, mul_assoc]
      omega
    have e2 : z.im % 4 = z'.im % 4 := by
      rw [him, hmc, mul_assoc]
      omega
    have e3 : z.re % 2 = z'.re % 2 := by omega
    have e4 : z.im % 2 = z'.im % 2 := by omega
    rw [e1, e2, e3, e4]
  unfold chiZ
  rw [hu]
  congr 1
  generalize star (unitPart z') = v
  have hz : v * z = ⟨(v * z').re + (m : ℤ) * (v * w).re, (v * z').im + (m : ℤ) * (v * w).im⟩ := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · rw [hre, him]
      ring
    · rw [hre, him]
      ring
  rw [hz, key]

/- ### Values of the explicit character at the rational integers and its zeros -/

lemma epsNegOne_intCast (n : ℤ) : leadH_epsNegOne (n : GaussianInt) = 1 := by
  unfold leadH_epsNegOne
  rw [Zsqrtd.im_intCast]
  rfl

lemma epsTwo_intCast (n : ℤ) : leadH_epsTwo (n : GaussianInt) = 1 := by
  unfold leadH_epsTwo
  rw [Zsqrtd.im_intCast, neg_zero]
  rfl

lemma epsQ_intCast (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadH_epsQ q (n : GaussianInt) = 1 := by
  unfold leadH_epsQ
  rw [leadH_Lam_intCast _ (leadH_I_mul_self q) hq2 hn, leadH_lift_one]

lemma epsPrime_intCast (q : ℕ) {n : ℤ} (hn : q.Prime → q ≠ 2 → ¬ (q : ℤ) ∣ n) :
    leadH_epsPrime q (n : GaussianInt) = 1 := by
  unfold leadH_epsPrime
  by_cases h : q.Prime
  · rw [dif_pos h]
    by_cases hq2 : q = 2
    · rw [if_pos hq2]
      exact epsTwo_intCast n
    · rw [if_neg hq2]
      have h1 := @epsQ_intCast q ⟨h⟩ hq2 n (hn h hq2)
      by_cases h4 : q % 4 = 1
      · rw [if_pos h4]
        exact h1
      · rw [if_neg h4, h1, epsNegOne_intCast, one_mul]
  · rw [dif_neg h]

/-- The explicit character of `a` is `1` at the rational integers prime to the odd part of `a`. -/
lemma eps_intCast (a : ℤ) {n : ℤ}
    (hn : ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℤ) ∣ a → ¬ (q : ℤ) ∣ n) :
    leadH_eps a (n : GaussianInt) = 1 := by
  unfold leadH_eps leadH_epsNat
  have h1 : (if a < 0 then leadH_epsNegOne (n : GaussianInt) else 1) = 1 := by
    split_ifs
    · exact epsNegOne_intCast n
    · rfl
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun q hq ↦ ?_
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  show leadH_epsPrime q (n : GaussianInt) ^ (a.natAbs.factorization q) = 1
  rw [epsPrime_intCast q (fun _ hq2 ↦ hn q hqp hq2 hqa), one_pow]

lemma epsQ_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {α : GaussianInt}
    (h : leadH_epsQ q α ≠ 0) : ¬ (q : ℤ) ∣ α.norm := by
  intro hd
  apply h
  unfold leadH_epsQ
  rw [leadH_Lam_eq_zero _ (leadH_I_mul_self q) hq2 hd, leadH_lift_zero (leadH_I_mul_self q)]

/-- The explicit character of `a` vanishes at the Gaussian integers whose norm is divisible by
an odd prime factor of `a`. -/
lemma eps_ne_zero {a : ℤ} (ha : a ≠ 0) {α : GaussianInt} (h : leadH_eps a α ≠ 0) (q : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqa : (q : ℤ) ∣ a) : ¬ (q : ℤ) ∣ α.norm := by
  unfold leadH_eps leadH_epsNat at h
  have h1 := right_ne_zero_of_mul h
  rw [Finsupp.prod, Finset.prod_ne_zero_iff] at h1
  have hmem : q ∈ a.natAbs.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hq, Int.natCast_dvd.mp hqa, Int.natAbs_ne_zero.mpr ha⟩
  have h3 : leadH_epsPrime q α ≠ 0 := fun h0 ↦ h1 q hmem (by
    rw [h0, zero_pow (Finsupp.mem_support_iff.mp hmem)])
  unfold leadH_epsPrime at h3
  rw [dif_pos hq, if_neg hq2] at h3
  have h4 : @leadH_epsQ q ⟨hq⟩ α ≠ 0 := by
    by_cases h41 : q % 4 = 1
    · rwa [if_pos h41] at h3
    · rw [if_neg h41] at h3
      exact right_ne_zero_of_mul h3
  exact @epsQ_ne_zero q ⟨hq⟩ hq2 α h4

/- ### The character modulo `m` -/

/-- A Gaussian integer whose norm is prime to `m` is a unit modulo `m`. -/
lemma isUnit_mk {m : ℕ} {z : GaussianInt} (h : IsCoprime z.norm (m : ℤ)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) := by
  obtain ⟨s, t, hst⟩ := h
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      ((s : GaussianInt) * star z)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} :
    Set GaussianInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(t : GaussianInt), ?_⟩
  have hn : z * star z = ((z.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
  have hst' : (s : GaussianInt) * ((z.norm : ℤ) : GaussianInt) +
      (t : GaussianInt) * (m : GaussianInt) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → GaussianInt) hst
  linear_combination (s : GaussianInt) * hn + hst'

/-- A rational integer that is a unit modulo `m` is prime to `m`. -/
lemma not_dvd_of_isUnit_mk {m : ℕ} {k : ℤ}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (k : GaussianInt))) (d : ℤ) (hdm : d ∣ (m : ℤ)) (hdk : d ∣ k) : IsUnit d := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} :
    Set GaussianInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  have h1 := congrArg Zsqrtd.re hc
  simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_one] at h1
  obtain ⟨d1, rfl⟩ := hdk
  obtain ⟨d2, hd2⟩ := hdm
  rw [hd2] at h1
  exact isUnit_of_dvd_one ⟨d1 * w.re - d2 * c.re, by linarith⟩

/-- The character as a function on the quotient ring. -/
noncomputable def chiFun (ε : GaussianInt → GaussianInt) (m : ℕ)
    (x : GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) : ℂ :=
  GaussianInt.toComplex (chiZ ε (Quotient.out x))

lemma chiFun_mk {ε : GaussianInt → GaussianInt} {m : ℕ} (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (z : GaussianInt) :
    chiFun ε m (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) =
      GaussianInt.toComplex (chiZ ε z) := by
  unfold chiFun
  congr 1
  apply chiZ_congr h4 hper
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]

/-- The character modulo `m`. -/
noncomputable def chi {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m : ℕ}
    (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : GaussianInt, chiZ ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z)) :
    MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ where
  toFun := chiFun ε m
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))),
      chiFun_mk h4 hper, chiZ_one hε, map_one]
  map_mul' x y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, chiFun_mk h4 hper, chiFun_mk h4 hper, chiFun_mk h4 hper, chiZ_mul hε,
      map_mul]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show chiFun ε m _ = 0
    rw [chiFun_mk h4 hper]
    by_contra h0
    exact hx (hnon z (fun h ↦ h0 (by rw [h, map_zero])))

lemma chi_apply {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m : ℕ}
    (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : GaussianInt, chiZ ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z))
    (z : GaussianInt) :
    chi hε h4 hper hnon
        (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) =
      GaussianInt.toComplex (chiZ ε z) :=
  chiFun_mk h4 hper z

/- ### The norm sums -/

/-- The sum over the Gaussian integers of norm `n` of `χ(z) * z` is four times the sum over the
index set of the twists. -/
lemma tsum_chiZ (ε : GaussianInt → GaussianInt) (n : ℕ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) =
      4 * GaussianInt.toComplex (leadH_Sum (leadH_psi ε) n) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset GaussianInt, U = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ U ↔ IsU u := by
    intro u
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hcard : U.card = 4 := by
    rw [hU]
    decide
  have hsupp : ∀ z ∉ (U ×ˢ cm2E_Set n).image (fun p : GaussianInt × GaussianInt ↦ p.1 * p.2),
      (if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) = 0 := by
    intro z hz
    by_cases hn : z.norm = (n : ℤ)
    · rw [if_pos hn]
      rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hp | hp
      · rw [chiZ_even ε hp, map_zero, zero_mul]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hp
        apply hz
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          cm2E_mem_set.mpr ⟨?_, h1, h2⟩⟩, rfl⟩
        rw [Zsqrtd.norm_mul, isU_norm hu, one_mul] at hn
        exact hn
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt ↦ p.1 * p.2)
      ((U ×ˢ cm2E_Set n : Finset (GaussianInt × GaussianInt)) :
        Set (GaussianInt × GaussianInt)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := cm2E_mem_set.mp hp.2
    have hα' := cm2E_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' := he
    have e1 : u = u' := by
      rw [← unitPart_unit_mul hu hα.2.1 hα.2.2, he', unitPart_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h0 := isU_norm hu
      rw [Zsqrtd.norm_zero] at h0
      exact zero_ne_one h0
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ u ∈ U, ∑ α ∈ cm2E_Set n, (if (u * α).norm = (n : ℤ) then
      GaussianInt.toComplex (chiZ ε (u * α)) * GaussianInt.toComplex (u * α) else 0) =
      GaussianInt.toComplex (leadH_Sum (leadH_psi ε) n) := by
    intro u hu
    have hu' := (hUmem u).mp hu
    unfold leadH_Sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα' := cm2E_mem_set.mp hα
    rw [if_pos (by rw [Zsqrtd.norm_mul, isU_norm hu', one_mul]; exact hα'.1),
      chiZ_unit_mul ε hu' hα'.2.1 hα'.2.2, ← map_mul]
    congr 1
    unfold leadH_psi
    linear_combination (ε α * α) * isU_star_mul hu'
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- The normalised norm sums are the coefficients attached to `ε`. -/
lemma tsum_div_four {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) (n : ℕ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) / 4 =
      ((leadH_coeff ε n : ℤ) : ℂ) := by
  rw [tsum_chiZ ε n, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0),
    GaussianInt.toComplex_def, leadH_sum_im (leadH_isTwist hε)]
  unfold leadH_coeff
  simp

theorem exists_hecke_char (a0 : ℤ) (ha0 : a0 ≠ 0) :
    ∃ m : ℕ, 0 < m ∧
      ∃ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
        let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
          χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) ∧
        ∀ n : ℕ,
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4 =
            ((leadH_coeff (leadH_eps a0) n : ℤ) : ℂ) := by
  have hε : leadH_Good a0 (leadH_eps a0) := leadH_good_eps a0 ha0
  have hnat : 0 < a0.natAbs := Int.natAbs_pos.mpr ha0
  have h4 : 4 ∣ 8 * a0.natAbs := ⟨2 * a0.natAbs, by ring⟩
  have hper : ∀ x y k : ℤ,
      leadH_eps a0 ⟨x + ((8 * a0.natAbs : ℕ) : ℤ) * k, y⟩ = leadH_eps a0 ⟨x, y⟩ ∧
      leadH_eps a0 ⟨x, y + ((8 * a0.natAbs : ℕ) : ℤ) * k⟩ = leadH_eps a0 ⟨x, y⟩ := by
    intro x y k
    obtain ⟨s, hs⟩ : ∃ s : ℤ, ((8 * a0.natAbs : ℕ) : ℤ) * k = 8 * a0 * s := by
      rcases le_total 0 a0 with h | h
      · refine ⟨k, ?_⟩
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg h]
        norm_num
      · refine ⟨-k, ?_⟩
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonpos h]
        push_cast
        ring
    rw [hs]
    exact leadH_eps_periodic a0 x y s
  -- a Gaussian integer at which the character does not vanish is a unit modulo `8 * |a0|`
  have hnon : ∀ z : GaussianInt, chiZ (leadH_eps a0) z ≠ 0 →
      IsUnit (Ideal.Quotient.mk
        (Ideal.span ({((8 * a0.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) z) := by
    intro z hz
    rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hp | hp
    · exact absurd (chiZ_even _ hp) hz
    obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hp
    rw [chiZ_unit_mul _ hu h1 h2] at hz
    have hα : leadH_eps a0 α ≠ 0 := right_ne_zero_of_mul hz
    apply isUnit_mk
    rw [Zsqrtd.norm_mul, isU_norm hu, one_mul]
    have hodd : α.norm % 4 = 1 := by
      rw [Zsqrtd.norm_def]
      exact cm2E_mod_norm h1 h2
    have hcop : Nat.Coprime (8 * a0.natAbs) α.norm.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
      have hpn' : (p : ℤ) ∣ α.norm := Int.natCast_dvd.mpr hpn
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨c, hc⟩ := hpn'
        push_cast at hc
        omega
      · rcases (Nat.Prime.dvd_mul hp).mp hpm with h8 | ha
        · have h8' : p ∣ 2 ^ 3 := by
            norm_num
            exact h8
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8'))
        · exact eps_ne_zero ha0 hα p hp hp2 (Int.natCast_dvd.mpr ha) hpn'
    have h3 := Nat.Coprime.isCoprime hcop.symm
    rw [Int.natCast_natAbs] at h3
    rcases abs_choice α.norm with h | h
    · rwa [h] at h3
    · rw [h] at h3
      exact (IsCoprime.neg_left_iff _ _).mp h3
  refine ⟨8 * a0.natAbs, by omega, chi hε h4 hper hnon, ?_⟩
  intro q
  have hchi : ∀ z : GaussianInt, chi hε h4 hper hnon (q z) =
      GaussianInt.toComplex (chiZ (leadH_eps a0) z) := chi_apply hε h4 hper hnon
  refine ⟨?_, ?_⟩
  · -- the rational integers
    intro k hk
    have hcop := not_dvd_of_isUnit_mk hk
    have hk2 : k % 2 = 1 := by
      by_contra h
      have h2 : (2 : ℤ) ∣ k := by omega
      have h3 := hcop 2 ⟨4 * (a0.natAbs : ℤ), by push_cast; ring⟩ h2
      exact absurd h3 (by decide)
    have hq : ∀ n : ℤ, (n = k ∨ n = -k) → ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℤ) ∣ a0 →
        ¬ (q : ℤ) ∣ n := by
      intro n hn q hq _ hqa hqn
      have hqk : (q : ℤ) ∣ k := by
        rcases hn with rfl | rfl
        · exact hqn
        · exact (dvd_neg).mp hqn
      have hqm : (q : ℤ) ∣ ((8 * a0.natAbs : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.natCast_natAbs]
        exact Dvd.dvd.mul_left ((dvd_abs _ _).mpr hqa) _
      have h3 := hcop q hqm hqk
      rw [Int.isUnit_iff] at h3
      have hq1 := hq.one_lt
      omega
    rw [hchi]
    by_cases hk4 : k % 4 = 1
    · rw [if_pos hk4]
      have h1 := chiZ_unit_mul (leadH_eps a0) (u := 1) (α := (k : GaussianInt)) (Or.inl rfl)
        (by rw [Zsqrtd.re_intCast]; exact hk4) (by rw [Zsqrtd.im_intCast]; rfl)
      rw [one_mul, star_one, one_mul, eps_intCast a0 (hq k (Or.inl rfl))] at h1
      rw [h1, map_one]
    · rw [if_neg hk4]
      have h1 := chiZ_unit_mul (leadH_eps a0) (u := -1) (α := ((-k : ℤ) : GaussianInt))
        (Or.inr (Or.inl rfl)) (by rw [Zsqrtd.re_intCast]; omega)
        (by rw [Zsqrtd.im_intCast]; rfl)
      rw [eps_intCast a0 (hq (-k) (Or.inr rfl))] at h1
      have e : (-1 : GaussianInt) * ((-k : ℤ) : GaussianInt) = (k : GaussianInt) := by
        push_cast
        ring
      rw [e] at h1
      rw [h1, star_neg, star_one, mul_one, map_neg, map_one]
  · -- the norm sums
    intro n
    have h1 := tsum_div_four hε n
    rw [← h1]
    show (∑' z : GaussianInt, if z.norm = (n : ℤ) then
      chi hε h4 hper hnon (q z) * GaussianInt.toComplex z else 0) / 4 = _
    congr 2
    funext z
    rw [hchi]

end OMAStep

namespace OMAThetaStep

open Complex Real

/- ## Stage 1: inversion formula with characteristic, from the Jacobi theta function -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w))
      (jacobiTheta₂' a₁ w / (2 * π * I) * jacobiTheta₂ a₂ w +
          I * (jacobiTheta₂ a₁ w * (jacobiTheta₂' a₂ w / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ hw
  have q0₂ := hasSum_Q0 a₂ hw
  have q1₁ := hasSum_Q1 a₁ hw
  have q1₂ := hasSum_Q1 a₂ hw
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left I
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * w) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w))
      (cexp (π * I * a₁ ^ 2 * w) *
            (jacobiTheta₂' (a₁ * w) w / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w) w) *
          (cexp (π * I * a₂ ^ 2 * w) * jacobiTheta₂ (a₂ * w) w) +
        I * (cexp (π * I * a₁ ^ 2 * w) * jacobiTheta₂ (a₁ * w) w *
          (cexp (π * I * a₂ ^ 2 * w) *
            (jacobiTheta₂' (a₂ * w) w / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w) w)))) := by
  have p0₁ := hasSum_P0 a₁ hw
  have p0₂ := hasSum_P0 a₂ hw
  have p1₁ := hasSum_P1 a₁ hw
  have p1₂ := hasSum_P1 a₂ hw
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left I
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  have e : cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w) * cexp (π * I * ((p.2 : ℂ) + a₂) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s w : ℂ) (hs : s * s = -I * w) (hw0 : w ≠ 0) :
    (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂)) =
      I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hs.symm
  have e : 1 / s * (1 / s) = I / w := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hw0]
    linear_combination w * Complex.I_sq
  calc (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂))
      = (1 / s * (1 / s)) * (1 / w) * (B₁ * A₂ + I * (A₁ * B₂)) := by ring
    _ = I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
        rw [e]
        field_simp

/-- **Inversion formula with characteristic**, two-dimensional, weight one. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / w))) R ∧
      HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w)) (I / w ^ 2 * R) := by
  have hw' := im_neg_one_div_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ hw', ?_⟩
  have h := inversion_L a₁ a₂ hw
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw, fe_P1 a₁ hw, fe_P1 a₂ hw] at h
  rw [inversion_key _ _ _ _ _ _ (sqrt_mul_sqrt hw) hw0] at h
  exact h

/- ## Stage 2: theta series with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The term of the weight one theta series. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I * (p.2 : ℂ)) * ee (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

/-- The weight one theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

/-- One residue class: the sum over `g + M ℤ²` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ => eM M (g₁ * k.1 + g₂ * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k => ?_, ?_⟩
  · unfold tt eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (I / (2 * (M : ℂ) ^ 2 * σ) ^ 2 * R) = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp
      ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M + I * ((n.2 : ℂ) + (g₂ : ℂ) / M)) =
        ((g₁ + M * n.1 : ℤ) : ℂ) + I * ((g₂ + M * n.2 : ℤ) : ℂ) := by
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 + ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) *
          (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 + ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast
      field_simp
      ring
    unfold tt ee
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * Th (FT M w) (-1 / (4 * (M : ℂ) ^ 2 * σ)) := by
  classical
  -- the dual sums of the classes
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  -- the direct side
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  -- the dual side
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w k.1 k.2 * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/- ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  haveI : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- The Fourier transform of a Gaussian weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 + y ^ 2))) u v =
      eM d (c * (u ^ 2 + v ^ 2)) * GS d k ^ 2 := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d (k * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k c u h, quad_shift hd k c v h]
  have e : c * (u ^ 2 + v ^ 2) = c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]
  ring

/-- The Fourier transform of the weight twisted by a Gaussian of coprime modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) ^ 2 = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y => eM d (b * (x ^ 2 + y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + y ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * y * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 + ((m : ℤ) * b') ^ 2))) =
      fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + v ^ 2)) * eM d (-(c * (u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/- ## Stage 4: the quadratic Gauss sum modulo an odd number -/

/-- The sign `(-1 | d)` of an odd `d`. -/
noncomputable def eps (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

lemma eps_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) : eps (a * b) = eps a * eps b := by
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hb
    omega
  unfold eps
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps_mul_self (d : ℤ) : eps d * eps d = 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- The Gauss sum is multiplicative in the modulus. -/
lemma GS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (k : ℤ) :
    GS (a * b) k = GS a (k * b) * GS b (k * a) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hcast : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
  unfold GS
  rw [hcast, crt_sum ha hb h (fun r => eM (a * b) (k * r ^ 2)), Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : k * ((b : ℤ) * x + a * y) ^ 2 =
        (b : ℤ) * (k * b * x ^ 2) + (a : ℤ) * (k * a * y ^ 2) +
          ((a * b : ℕ) : ℤ) * (2 * k * x * y) := by
      push_cast
      ring
    rw [e, eM_add_mul hab, eM_add, eM_scale_right ha hb, eM_scale_left ha hb]
  · intro x q
    have e : k * (x + (a : ℤ) * b * q) ^ 2 =
        k * x ^ 2 + ((a * b : ℕ) : ℤ) * (k * (2 * x * q + a * b * q ^ 2)) := by
      push_cast
      ring
    show eM (a * b) (k * (x + (a : ℤ) * b * q) ^ 2) = eM (a * b) (k * x ^ 2)
    rw [e, eM_add_mul hab]

/-- The sum of an additive character over a full system of residues. -/
lemma sum_eM_mul {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t) = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
  classical
  haveI : NeZero p := ⟨hp.ne'⟩
  calc ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) p,
          (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ)) (t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        show eM p (j * t) = ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p))
        rw [← Int.cast_mul, ZMod.stdAddChar_coe]
        unfold eM
        congr 2
        push_cast
        ring
    _ = ∑ x : ZMod p, (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ) :=
        sum_Ico_zmod p (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ))
    _ = ((if (j : ZMod p) = 0 then Fintype.card (ZMod p) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)
    _ = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
        rw [ZMod.card]
        simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
        split_ifs <;> simp

/-- Splitting the residues modulo `A * B` as `x + A * t`. -/
lemma sum_Ico_mul (A B : ℕ) (hA : 0 < A) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((A : ℤ) * B), F r =
      ∑ x ∈ Finset.Ico (0 : ℤ) A, ∑ t ∈ Finset.Ico (0 : ℤ) B, F (x + A * t) := by
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 + A * p.2) (fun r : ℤ => (r % A, r / A))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    constructor
    · nlinarith [hp.1.1, hp.2.1]
    · nlinarith [hp.1.2, hp.2.2]
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ hA'.ne', Int.emod_lt_of_pos _ hA'⟩,
      Int.ediv_nonneg hr.1 hA'.le, ?_⟩
    exact Int.ediv_lt_of_lt_mul hA' (by linarith [hr.2, mul_comm (A : ℤ) (B : ℤ)])
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    refine Prod.ext ?_ ?_
    · show (p.1 + A * p.2) % A = p.1
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · show (p.1 + A * p.2) / A = p.2
      rw [Int.add_mul_ediv_left _ _ hA'.ne', Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, zero_add]
  · intro r _
    exact Int.emod_add_mul_ediv r A
  · intro p _
    rfl

/-- A sum over the multiples of `p` among the residues modulo `p * B`. -/
lemma sum_Ico_multiples (p B : ℕ) (hp : 0 < p) (H : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * B), (if (p : ℤ) ∣ x then H x else 0) =
      ∑ y ∈ Finset.Ico (0 : ℤ) B, H (p * y) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [sum_Ico_mul p B hp, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, if_pos (dvd_mul_right _ _)]
  · intro x hx hx0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro hdiv
    have h1 : (p : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rw [Finset.mem_Ico] at hx
    exact hx0 (Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 hx.2 h1)
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp'⟩) h

/-- Reduction of the Gauss sum modulo `p ^ (n + 2)` to the Gauss sum modulo `p ^ n`. -/
lemma GS_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ)
    (hk : ¬ (p : ℤ) ∣ k) : GS (p ^ (n + 2)) k = p * GS (p ^ n) k := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ (n + 1) := pow_pos hp0 _
  have hpn : 0 < p ^ n := pow_pos hp0 _
  have hd : 0 < p ^ (n + 2) := pow_pos hp0 _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiff : ∀ x : ℤ, (p : ℤ) ∣ 2 * k * x ↔ (p : ℤ) ∣ x := by
    intro x
    constructor
    · intro h
      rcases hpp.dvd_or_dvd h with h1 | h1
      · rcases hpp.dvd_or_dvd h1 with h2 | h2
        · exfalso
          have h3 : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
        · exact absurd h2 hk
      · exact h1
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinner : ∀ x : ℤ, ∑ t ∈ Finset.Ico (0 : ℤ) p,
      eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        if (p : ℤ) ∣ x then (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2) else 0 := by
    intro x
    have hterm : ∀ t : ℤ, eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        eM (p ^ (n + 2)) (k * x ^ 2) * eM p (2 * k * x * t) := by
      intro t
      have e : k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2 =
          (k * x ^ 2 + ((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) +
            ((p ^ (n + 2) : ℕ) : ℤ) * (k * p ^ n * t ^ 2) := by
        push_cast
        ring
      rw [e, eM_add_mul hd, eM_add]
      congr 1
      have e2 : eM (p ^ (n + 2)) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) =
          eM (p ^ (n + 1) * p) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) := by
        congr 1
      rw [e2, eM_scale_left hA hp0]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, sum_eM_mul hp0]
    simp only [hiff]
    split_ifs <;> ring
  have hcast : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ) := by
    push_cast
    ring
  have hcast2 : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    push_cast
    ring
  calc GS (p ^ (n + 2)) k
      = ∑ r ∈ Finset.Ico (0 : ℤ) (((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ)),
          eM (p ^ (n + 2)) (k * r ^ 2) := by
        unfold GS
        rw [hcast]
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ), ∑ t ∈ Finset.Ico (0 : ℤ) (p : ℕ),
          eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) :=
        sum_Ico_mul (p ^ (n + 1)) p hA (fun r => eM (p ^ (n + 2)) (k * r ^ 2))
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)),
          (if (p : ℤ) ∣ x then (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) x else 0) := by
        have hset : Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) =
            Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ) := by rw [hcast2]
        rw [hset]
        exact Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ y ∈ Finset.Ico (0 : ℤ) ((p ^ n : ℕ) : ℤ),
          (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) ((p : ℤ) * y) :=
        sum_Ico_multiples p (p ^ n) hp0 (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2))
    _ = p * GS (p ^ n) k := by
        unfold GS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show (p : ℂ) * eM (p ^ (n + 2)) (k * ((p : ℤ) * y) ^ 2) = p * eM (p ^ n) (k * y ^ 2)
        congr 1
        have e : k * ((p : ℤ) * y) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2) := by
          push_cast
          ring
        have e2 : eM (p ^ (n + 2)) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) =
            eM (p ^ 2 * p ^ n) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) := by
          congr 1
          ring
        rw [e, e2, eM_scale_left (pow_pos hp0 2) hpn]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

/-- The square of the Gauss sum modulo an odd prime. -/
lemma GS_prime_sq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k ^ 2 = eps (p : ℤ) * (p : ℂ) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ => ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have e2 : chiP p (-1) = eps (p : ℤ) := by
    unfold chiP eps
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (ringChar_ne_two hp2), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
    have h4 : ((p : ℤ) % 4 = 1) ↔ (p % 4 = 1) := by omega
    simp only [h4]
    split_ifs <;> simp
  rw [e, mul_pow, GP_sq hp2, pow_two, chiP_sq hk0, one_mul, e2]

end Prime

/-- The square of the Gauss sum modulo a power of an odd prime. -/
lemma GS_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k ^ 2 = eps ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hodd : Odd (p : ℤ) := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨(p / 2 : ℕ), by omega⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps, eM]
  | one =>
    haveI : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_sq hp2 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, mul_pow, ih0]
    have he : eps ((p ^ (n + 2) : ℕ) : ℤ) = eps ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast
        ring
      have ho : Odd (((p ^ n : ℕ) : ℤ)) := by
        push_cast
        exact hodd.pow
      rw [e, eps_mul ho (hodd.mul hodd), eps_mul hodd hodd, eps_mul_self, mul_one]
    rw [he]
    push_cast
    ring

/-- **The quadratic Gauss sum**: for odd `d` and `k` prime to `d`, the square of
`∑ e(k r² / d)` is `(-1 | d) d`. -/
theorem GS_sq (d : ℕ) (hodd : Odd d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k ^ 2 = eps (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hn.ne'⟩))
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow hp hp2 n k hpk
  | zero => exact absurd hodd (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [e]
    simp [eps, eM]
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    have hoa' : Odd (a : ℤ) := by exact_mod_cast hoa
    have hob' : Odd (b : ℤ) := by exact_mod_cast hob
    rw [GS_mul (by omega) (by omega) hab, mul_pow, iha hoa (k * b) h1, ihb hob (k * a) h2]
    push_cast
    rw [eps_mul hoa' hob']
    ring

/- ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)

/-- The weight twisted by a Gaussian of modulus `n` has period `m * n`. -/
lemma Per.twist {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q)) := by
      push_cast
      ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y * eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * y + m * n * q)) := by
      push_cast
      ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) * eM n (b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.2, e, eM_add_mul hn]

/-- Translating the argument by a rational number twists the terms by a Gaussian. -/
lemma tt_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt τ' p = eM n (b * (p.1 ^ 2 + p.2 ^ 2)) * tt σ p := by
  unfold tt
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2
  push_cast
  ring

/-- Translating the argument by a rational number twists the weight by a Gaussian. -/
lemma Th_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th w τ' = Th (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) σ := by
  unfold Th
  refine tsum_congr fun p => ?_
  rw [tt_add_rat b σ τ' h p]
  ring

/-- The theta series of a bounded weight decays exponentially at infinity. -/
lemma Th_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ => C * ‖tt I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt, norm_tt]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]
    simp
  · rw [mul_assoc ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((p.1 : ℂ) + I * (p.2 : ℂ)))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have h2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        rcases not_and_or.mp hp with h | h
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.2
          linarith
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.1
          linarith
      linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Invariance of the theta series** under `Γ₀(4 m²)`: the transformation under a matrix
`[[a, b], [4 m² c, d]]` of determinant one with `d > 0`. -/
theorem Th_transform {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (a b c d : ℤ) (hdet : a * d - b * (4 * (m : ℤ) ^ 2 * c) = 1) (hd : 0 < d) {τ τ' : ℂ}
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((4 * (m : ℂ) ^ 2 * c) * τ + d) = a * τ + b) :
    Th φ τ' = ((4 * (m : ℂ) ^ 2 * c) * τ + d) ^ 2 * Th φ τ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hd
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (4 * (m : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (4 * (m : ℂ) ^ 2 * c) * τ + ((n : ℤ) : ℂ) := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (4 * (m : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  -- arithmetic
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := ⟨a, -(4 * m * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime m n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hodd : Odd n := by
    have h1 : Odd (a * (n : ℤ)) := ⟨2 * (b * (m : ℤ) ^ 2 * c), by linear_combination hdet⟩
    have h2 : Odd (n : ℤ) := (Int.odd_mul.mp h1).2
    exact_mod_cast h2
  have hk : IsCoprime (b * (m : ℤ) ^ 2) (n : ℤ) := ⟨-(4 * c), a, by linear_combination hdet⟩
  have hdvd : (n : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hG := GS_sq n hodd (b * (m : ℤ) ^ 2) hk
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = eps (n : ℤ) * φ x y := hε n hcopZ
  -- the four steps
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn b) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (4 * (m : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := by
      rw [eq_div_iff (mul_ne_zero hnC hD0)]
      exact hσ
    rw [hσ']
    push_cast
    field_simp
    rw [hD]
    ring
  have s3 : Th (FT (m * n) (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))))
      (-1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th (FT m φ) (-1 / (4 * (m : ℂ) ^ 2 * τ)) := by
    unfold Th
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [tt_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist hm hn hcop hφ (eps (n : ℤ)) hεn (eps_mul_self _) b c hdvd hG p.1 p.2
    rw [neg_mul]
    linear_combination tt (-1 / (4 * (m : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th_inversion hm hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by
    rw [← hσ]
    ring
  rw [hτ2]
  push_cast
  field_simp

/-- **Decay at the cusps**: the theta series transformed by a matrix `[[a, b], [c, d]]` of
determinant one with `c > 0` decays exponentially. -/
theorem Th_cusp_pos {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hc
  obtain ⟨C, hC⟩ := FT_bounded (m * n) (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2)))
  refine ⟨1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖), fun τ τ' hτ hτ' h => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdetC : (a : ℂ) * d - b * n = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (((n : ℤ) : ℂ)) * τ + d := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - n * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = -1 := by
    have h1 : (τ' - (a : ℂ) / n) * (n * D) = (τ' * D) * n - a * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination -hdetC
  have hσ' : σ = -1 / (n * D) := by
    rw [eq_div_iff (mul_ne_zero hnC hD0)]
    exact hσ
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ a σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn a) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) = D / (4 * (m : ℂ) ^ 2 * n) := by
    rw [hσ']
    push_cast
    field_simp
  have him : (D / (4 * (m : ℂ) ^ 2 * n)).im = τ.im / (4 * (m : ℝ) ^ 2) := by
    have e : D / (4 * (m : ℂ) ^ 2 * n) =
        ((1 / (4 * (m : ℝ) ^ 2) : ℝ) : ℂ) * τ + (((d : ℝ) / (4 * (m : ℝ) ^ 2 * n) : ℝ) : ℂ) := by
      rw [hD]
      push_cast
      field_simp
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    ring
  have hge : 1 ≤ (D / (4 * (m : ℂ) ^ 2 * n)).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th_decay hC hge
  have e2 : ‖I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2)‖ = 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 := by
    have h1 : I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2) = I * D ^ 2 / (4 * (m : ℂ) ^ 3 * n) := by
      rw [hσ']
      push_cast
      field_simp
    rw [h1, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [s1, s2, e1, norm_mul, e2, him] at *
  calc 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 *
        ‖Th (FT (m * n) fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) (D / (4 * (m : ℂ) ^ 2 * n))‖
      ≤ 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = 1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * ‖D‖ ^ 2 *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by ring

/-- **Decay at the cusps**, for a matrix with `c ≠ 0`. -/
theorem Th_cusp {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th_cusp_pos hm hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h => ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by
      push_cast
      linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]
      congr 1
      push_cast
      ring
    rwa [e] at h1
  · exact Th_cusp_pos hm hφ a b c d hdet hpos

/- ## Stage 6: the cusp form -/

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

/-- The theta series as a function on the upper half plane. -/
noncomputable def fTh (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 4 * Th φ (τ : ℂ)

/-- The theta series of a bounded weight is holomorphic on the upper half plane. -/
lemma differentiableOn_Th {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by
    show z.im / 2 < z.im
    linarith
  have hIim : (I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' p : ℤ × ℤ, φ p.1 p.2 * tt w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ => C * ‖tt (I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt hI).norm.mul_left C) (fun p => ?_) hU (fun p w hw => ?_)
    · unfold tt ee
      fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]
      exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- The theta series of a bounded weight is holomorphic. -/
lemma mdiff_fTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 / 4 * Th φ z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_Th hb).const_mul _
  refine h.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- A function on the upper half plane bounded by a decaying exponential of the imaginary part
vanishes at infinity. -/
lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp

/-- The theta series of a bounded weight vanishes at infinity. -/
lemma fTh_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh φ) (1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖)) 1 (2 * π) (2 * π)
    (by positivity) fun z hz => ?_
  have h := Th_decay hC (τ := (z : ℂ)) hz
  have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have e2 : -(2 * π) * z.im + 2 * π = -2 * π * ((z : ℂ).im - 1) := by
    rw [UpperHalfPlane.coe_im]
    ring
  unfold fTh
  rw [norm_mul, e, e2]
  calc 1 / 4 * ‖Th φ (z : ℂ)‖
      ≤ 1 / 4 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1)) := by ring

lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]

lemma slash_fTh_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh φ) ∣[(2 : ℤ)] γ) z = 1 / 4 * Th φ ((γ • z : ℍ) : ℂ) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh]

/-- The theta series vanishes at all cusps. -/
lemma fTh_slash_zero {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh_zero (hφ.bounded hm))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th_cusp hm hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine isZero_of_exp_bound _ (1 / 4 * K) (4 * (m : ℝ) ^ 2) (2 * π / (4 * (m : ℝ) ^ 2))
      (2 * π) (by positivity) fun z hz => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hden
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have e2 : -(2 * π / (4 * (m : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]
      ring
    rw [slash_fTh_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    calc 1 / 4 * ‖Th φ ((γ • z : ℍ) : ℂ)‖ * (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹
        ≤ 1 / 4 * (K * ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 *
            Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1))) *
            (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 4 * K * Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1)) := by
          field_simp

/-- The theta series is invariant under `Γ₀(4 m²)` in weight two. -/
lemma fTh_slash {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * m ^ 2)) :
    (fTh φ) ∣[(2 : ℤ)] γ = fTh φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((4 * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 4 * (m : ℤ) ^ 2 * c := by
    rw [hc]
    push_cast
    ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 4 * (m : ℂ) ^ 2 * c := by
    rw [hc']
    push_cast
    ring
  have key : Th φ ((γ • z : ℍ) : ℂ) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th φ (z : ℂ) := by
    rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
    · have h1 := Th_transform hm hφ hε (-(γ 0 0)) (-(γ 0 1)) (-c) (-(γ 1 1))
        (by linear_combination hdet + γ 0 1 * hc') (by linarith) z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          push_cast
          linear_combination -hrel)
      rw [h1, hcC]
      push_cast
      ring
    · exfalso
      rw [hd, hc'] at hdet
      have h4 : (4 : ℤ) ∣ 1 := ⟨-(γ 0 1 * (m : ℤ) ^ 2 * c), by linear_combination -hdet⟩
      exact absurd h4 (by decide)
    · have h1 := Th_transform hm hφ hε (γ 0 0) (γ 0 1) c (γ 1 1)
        (by linear_combination hdet + γ 0 1 * hc') hd z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          exact hrel)
      rw [h1, hcC]
  rw [slash_fTh_apply, key]
  unfold fTh
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [e]
  field_simp

/-- The cusp form of weight two and level `Γ₀(4 m²)` attached to the weight `φ`. -/
noncomputable def cuspTh {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh_slash hm hφ hε γ hγ
  holo' := mdiff_fTh (hφ.bounded hm)
  zero_at_cusps' := by
    intro c hc
    haveI : NeZero (4 * m ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh_slash_zero hm hφ γ

/-- The coefficients of the theta series. -/
noncomputable def coeffTh (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then
    φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) / 4

/-- The expansion of the theta series in powers of `exp (2 π i τ)`. -/
lemma hasSum_coeffTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) (τ : ℍ) :
    HasSum (fun n : ℕ => coeffTh φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh φ τ) := by
  classical
  have h0 : HasSum (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p) (Th φ τ) :=
    (summable_Th hb τ.im_pos).hasSum
  have h1 := h0.tsum_fiberwise (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat)
  have h2 := h1.mul_left (1 / 4 : ℂ)
  refine h2.congr_fun fun n => ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)]
  have key : ∀ p : ℤ × ℤ,
      (((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n}).indicator
        (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)) p =
      (if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    by_cases h : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)
    · have hmem : p ∈ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        show (p.1 ^ 2 + p.2 ^ 2).toNat = n
        rw [h, Int.toNat_natCast]
      rw [Set.indicator_of_mem hmem, if_pos h]
      have e : tt (τ : ℂ) p = ((p.1 : ℂ) + I * (p.2 : ℂ)) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
        unfold tt ee Function.Periodic.qParam
        rw [← Complex.exp_nat_mul]
        congr 2
        have h3 : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast h
        rw [h3]
        simp
        ring
      rw [e]
      ring
    · have hmem : p ∉ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        intro hp
        apply h
        have h3 : (p.1 ^ 2 + p.2 ^ 2).toNat = n := hp
        rw [← h3, Int.toNat_of_nonneg hnn]
      rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh
  rw [smul_eq_mul]
  ring

/-- Gaussian integers as pairs of integers. -/
def gaussEquiv : GaussianInt ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The theta series is a cusp form.** For a character of the Gaussian integers modulo `m`
whose restriction to the rational integers prime to `m` is the quadratic character modulo `4`,
the theta series `(1/4) ∑ χ(z) z q ^ N(z)` is a cusp form of weight two and level `Γ₀(4 m²)`. -/
theorem theta_cuspForm_level (m : ℕ) (hm : 0 < m)
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
              GaussianInt.toComplex z else 0) / 4 := by
  classical
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ℤ → ℂ, φ = fun x y =>
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (⟨x, y⟩ : GaussianInt)) := ⟨_, rfl⟩
  have hφ : Per m φ := by
    intro a b k
    rw [hφdef]
    constructor
    · show χ (Ideal.Quotient.mk _ (⟨a + m * k, b⟩ : GaussianInt)) =
        χ (Ideal.Quotient.mk _ (⟨a, b⟩ : GaussianInt))
      congr 1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨⟨k, 0⟩, by ext <;> simp⟩
    · show χ (Ideal.Quotient.mk _ (⟨a, b + m * k⟩ : GaussianInt)) =
        χ (Ideal.Quotient.mk _ (⟨a, b⟩ : GaussianInt))
      congr 1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨⟨0, k⟩, by ext <;> simp⟩
  have hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y := by
    intro d hd x y
    obtain ⟨u, v, huv⟩ := hd
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (d : GaussianInt)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (u : GaussianInt)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      refine ⟨(-v : ℤ), ?_⟩
      have h1 := congrArg (Int.cast : ℤ → GaussianInt) huv
      push_cast at h1
      push_cast
      linear_combination h1
    rw [hφdef]
    show χ (Ideal.Quotient.mk _ (⟨d * x, d * y⟩ : GaussianInt)) =
      eps d * χ (Ideal.Quotient.mk _ (⟨x, y⟩ : GaussianInt))
    rw [← Zsqrtd.smul_val, map_mul, map_mul, hint d hunit]
    rfl
  refine ⟨cuspTh hm hφ hε, fun n => ?_⟩
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh φ) one_pos hper
    (f := cuspTh hm hφ hε) (fun τ => hasSum_coeffTh (hφ.bounded hm) τ) n
  rw [← h1]
  unfold coeffTh
  congr 1
  rw [← gaussEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : (gaussEquiv z).1 ^ 2 + (gaussEquiv z).2 ^ 2 = z.norm := by
    show z.re ^ 2 + z.im ^ 2 = z.norm
    rw [Zsqrtd.norm_def]
    ring
  have e2 : φ (gaussEquiv z).1 (gaussEquiv z).2 =
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) := by
    rw [hφdef]
    rfl
  have e3 : (((gaussEquiv z).1 : ℂ) + I * ((gaussEquiv z).2 : ℂ)) = GaussianInt.toComplex z := by
    rw [GaussianInt.toComplex_def]
    show ((z.re : ℂ) + I * (z.im : ℂ)) = (z.re : ℂ) + (z.im : ℂ) * I
    ring
  rw [e1, e2, e3]

end OMAThetaStep

namespace OMARatQuartic

open WeierstrassCurve ModularForm Matrix MatrixGroups OMAQR OMACM2

lemma rat_quartic_isElliptic (a : ℚ) (ha : a ≠ 0) :
    (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)

lemma rat_quartic_variableChange (a : ℚ) (a0 : ℤ) (e : ℕ) (he : 0 < e)
    (hAe : a.num * (a.den : ℤ) ^ 3 = a0 * (e : ℤ) ^ 4) :
    ∃ C : WeierstrassCurve.VariableChange ℚ,
      C • (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ) = (⟨0, 0, 0, (a0 : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  have hd : 0 < a.den := a.den_pos
  have hdQ : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hu0 : (e : ℚ) / (a.den : ℚ) ≠ 0 := div_ne_zero heQ hdQ
  let u : ℚˣ := Units.mk0 ((e : ℚ) / (a.den : ℚ)) hu0
  refine ⟨⟨u, 0, 0, 0⟩, ?_⟩
  have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = ((e : ℚ) / (a.den : ℚ))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  have hAeQ : (a.num : ℚ) * (a.den : ℚ) ^ 3 = (a0 : ℚ) * (e : ℚ) ^ 4 := by
    exact_mod_cast hAe
  have had : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have ha4 : a * (a.den : ℚ) ^ 4 = (a0 : ℚ) * (e : ℚ) ^ 4 := by
    calc a * (a.den : ℚ) ^ 4 = (a * (a.den : ℚ)) * (a.den : ℚ) ^ 3 := by ring
      _ = (a.num : ℚ) * (a.den : ℚ) ^ 3 := by rw [had]
      _ = (a0 : ℚ) * (e : ℚ) ^ 4 := hAeQ
  ext
  · show ((u⁻¹ : ℚˣ) : ℚ) * (0 + 2 * 0) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 2 * (0 - 0 * 0 + 3 * 0 - 0 ^ 2) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 3 * (0 + 0 * 0 + 2 * 0) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 4 * (a - 0 * 0 + 2 * 0 * 0 - (0 + 0 * 0) * 0 + 3 * 0 ^ 2 - 2 * 0 * 0) = (a0 : ℚ)
    rw [hu_inv]
    field_simp
    linear_combination ha4
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 6 * (0 + 0 * a + 0 ^ 2 * 0 + 0 ^ 3 - 0 * 0 - 0 ^ 2 - 0 * 0 * 0) = 0
    ring

theorem main (a : ℚ) (ha : a ≠ 0) :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ) := by
  intro W
  have : W.IsElliptic := rat_quartic_isElliptic a ha
  have hA : a.num * (a.den : ℤ) ^ 3 ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr ha) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr a.den_pos.ne'))
  obtain ⟨a0, e, he, hAe, hfree⟩ :=
    leadH_exists_fourth_power_free _ (a.num * (a.den : ℤ) ^ 3) rfl hA
  have ha0 : a0 ≠ 0 := fun h0 ↦ hA (by rw [h0, zero_mul] at hAe; exact hAe)
  obtain ⟨C, hCW⟩ := rat_quartic_variableChange a a0 e he hAe
  have hε : leadH_Good a0 (leadH_eps a0) := leadH_good_eps a0 ha0
  obtain ⟨m, hm, χ, hint, hsum⟩ := OMAStep.exists_hecke_char a0 ha0
  obtain ⟨f, hf⟩ := OMAThetaStep.theta_cuspForm_level m hm χ hint
  refine ⟨4 * m ^ 2, by positivity, f, fun n _ ↦ ?_⟩
  rw [hf n, hsum n, ← leadH_LFunction_eq_of_variableChange W C a0 hfree hCW hε n]

end OMARatQuartic

namespace OMARatQuarticR4H2

open WeierstrassCurve IsDedekindDomain NumberField

private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

private lemma card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have _ : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).toEquiv,
    Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

private lemma isMultiplicative_LFunction_rat (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (localPowerSeries_constantCoeff _)
  rw [card_residue]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow


private lemma congruent_curve_modularity (n : ℕ) (hn : n ≠ 0) :
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      ∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ) := by
  let A : ℤ := -((n : ℤ) ^ 2)
  have hA : A ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hn))
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hAeq : (A : ℚ) = -((n : ℚ) ^ 2) := by push_cast [A]; ring
  have hA' : (A : ℚ).num * ((A : ℚ).den : ℤ) ^ 3 ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr hAq) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (A : ℚ).den_pos.ne'))
  obtain ⟨a0, e, he, hAe, hfree⟩ :=
    OMAQR.leadH_exists_fourth_power_free _ ((A : ℚ).num * ((A : ℚ).den : ℤ) ^ 3) rfl hA'
  have ha0 : a0 ≠ 0 := fun h0 ↦ hA' (by rw [h0, zero_mul] at hAe; exact hAe)
  obtain ⟨C, hCW⟩ := OMARatQuartic.rat_quartic_variableChange (A : ℚ) a0 e he hAe
  have hε : OMAQR.leadH_Good a0 (OMAQR.leadH_eps a0) := OMAQR.leadH_good_eps a0 ha0
  obtain ⟨m0, hm0, χ, hint, hsum⟩ := OMAStep.exists_hecke_char a0 ha0
  obtain ⟨f, hf⟩ := OMAThetaStep.theta_cuspForm_level m0 hm0 χ hint
  have hNpos : 0 < 4 * m0 ^ 2 := by positivity
  refine ⟨4 * m0 ^ 2, ⟨hNpos.ne'⟩, f, fun k _ ↦ ?_⟩
  haveI : ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ℚ), a₆ := 0 } : WeierstrassCurve ℚ).IsElliptic :=
    OMARatQuartic.rat_quartic_isElliptic (A : ℚ) hAq
  have hEeq : (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) = E := by
    simp only [E, hAeq]
  rw [hf k, hsum k, ← OMAQR.leadH_LFunction_eq_of_variableChange
    (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) C a0 hfree hCW hε k, hEeq]

private lemma hecke_eq_LSeries_of_two_lt {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (E : WeierstrassCurve ℚ)
    (hc : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = ((E.LFunction m : ℤ) : ℂ))
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have he : LSeries.term (Int.cast ∘ ⇑E.LFunction) s =
      fun m : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s := by
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Complex.zero_cpow hs0]
    · simp only [LSeries.term_of_ne_zero hm.ne', Function.comp_apply, hc m hm]
  unfold WeierstrassCurve.LSeries LSeries
  rw [he]
  exact h.tsum_eq.symm

end OMARatQuarticR4H2

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R2.H1 := by
  intro n hs _ _
  obtain ⟨N, hN, f, hf⟩ := OMARatQuarticR4H2.congruent_curve_modularity n hs.ne_zero
  haveI : NeZero N := hN
  refine ⟨ModularForm.L (two_pos : (0 : ℤ) < 2) f,
    fun z _ ↦ (CuspForm.differentiable_L two_pos f).analyticAt z,
    fun s hs2 ↦ OMARatQuarticR4H2.hecke_eq_LSeries_of_two_lt f _ hf hs2⟩
