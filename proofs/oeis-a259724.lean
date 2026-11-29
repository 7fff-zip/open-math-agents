import OMAStatements.S_oeis_a259724

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Real
open Filter Topology

namespace OMA_A259724_Proof

open OMA.S_oeis_a259724

/-! ### Section 1: Reduction of `f k` to 3D fractional parts -/

private noncomputable def u (k : ℕ) : ℝ := Int.fract (Real.sqrt 2 * (k : ℝ))
private noncomputable def v (k : ℕ) : ℝ := Int.fract (Real.sqrt 3 * (k : ℝ))
private noncomputable def w (k : ℕ) : ℝ := Int.fract (Real.sqrt 6 * (k : ℝ))

private noncomputable def g3 (x y z : ℝ) : ℤ :=
  ⌊z - Real.sqrt 3 * x⌋ - ⌊z - Real.sqrt 2 * y⌋

private lemma sqrt3_mul_sqrt2 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma sqrt2_mul_sqrt3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma f_eq_g3 (k : ℕ) : f k = g3 (u k) (v k) (w k) := by
  unfold f g3 u v w
  have h1 : Real.sqrt 3 * (⌊Real.sqrt 2 * (k : ℝ)⌋ : ℝ) =
      (⌊Real.sqrt 6 * (k : ℝ)⌋ : ℝ) +
        (Int.fract (Real.sqrt 6 * (k : ℝ)) - Real.sqrt 3 * Int.fract (Real.sqrt 2 * (k : ℝ))) := by
    have hfl2 : (⌊Real.sqrt 2 * (k : ℝ)⌋ : ℝ) =
        Real.sqrt 2 * (k : ℝ) - Int.fract (Real.sqrt 2 * (k : ℝ)) := by
      linarith [Int.floor_add_fract (Real.sqrt 2 * (k : ℝ))]
    have hfl6 : (⌊Real.sqrt 6 * (k : ℝ)⌋ : ℝ) + Int.fract (Real.sqrt 6 * (k : ℝ)) =
        Real.sqrt 6 * (k : ℝ) := Int.floor_add_fract _
    rw [hfl2]
    nlinarith [sqrt3_mul_sqrt2]
  have h2 : Real.sqrt 2 * (⌊Real.sqrt 3 * (k : ℝ)⌋ : ℝ) =
      (⌊Real.sqrt 6 * (k : ℝ)⌋ : ℝ) +
        (Int.fract (Real.sqrt 6 * (k : ℝ)) - Real.sqrt 2 * Int.fract (Real.sqrt 3 * (k : ℝ))) := by
    have hfl3 : (⌊Real.sqrt 3 * (k : ℝ)⌋ : ℝ) =
        Real.sqrt 3 * (k : ℝ) - Int.fract (Real.sqrt 3 * (k : ℝ)) := by
      linarith [Int.floor_add_fract (Real.sqrt 3 * (k : ℝ))]
    have hfl6 : (⌊Real.sqrt 6 * (k : ℝ)⌋ : ℝ) + Int.fract (Real.sqrt 6 * (k : ℝ)) =
        Real.sqrt 6 * (k : ℝ) := Int.floor_add_fract _
    rw [hfl3]
    nlinarith [sqrt2_mul_sqrt3]
  rw [h1, h2, Int.floor_intCast_add, Int.floor_intCast_add]
  ring

/-! ### Section 2: `ℚ`-linear independence of `1, √2, √3, √6` -/

private lemma int_add_mul_sqrt2_eq_zero {p q : ℤ}
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
    have hrat : Real.sqrt 2 = (((-p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      field_simp [hqR]
      linarith
    exact irrational_sqrt_two ⟨(-p : ℚ) / (q : ℚ), hrat.symm⟩
  subst hq
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
  exact ⟨h, rfl⟩

private lemma dvd_three_of_sq_and_mul {x y : ℤ}
    (h1 : (3 : ℤ) ∣ x ^ 2 + 2 * y ^ 2) (h2 : (3 : ℤ) ∣ x * y) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have hmod1 : (x ^ 2 + 2 * y ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h1
  have hmod2 : (x * y) % 3 = 0 := Int.emod_eq_zero_of_dvd h2
  set rx := x % 3
  set ry := y % 3
  have hrx0 : 0 ≤ rx := Int.emod_nonneg x (by norm_num)
  have hrx3 : rx < 3 := Int.emod_lt_of_pos x (by norm_num)
  have hry0 : 0 ≤ ry := Int.emod_nonneg y (by norm_num)
  have hry3 : ry < 3 := Int.emod_lt_of_pos y (by norm_num)
  have hrem1 : (rx ^ 2 + 2 * ry ^ 2) % 3 = 0 := by
    have heq : (x ^ 2 + 2 * y ^ 2) % 3 = (rx ^ 2 + 2 * ry ^ 2) % 3 := by
      have hx : x = 3 * (x / 3) + rx := by omega
      have hy : y = 3 * (y / 3) + ry := by omega
      have : x ^ 2 + 2 * y ^ 2 = rx ^ 2 + 2 * ry ^ 2 +
          3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * rx +
            6 * (y / 3) ^ 2 + 4 * (y / 3) * ry) := by
        conv_lhs => rw [hx, hy]
        ring
      rw [this, Int.add_mul_emod_self_left]
    rw [← heq, hmod1]
  have hrem2 : (rx * ry) % 3 = 0 := by
    have heq : (x * y) % 3 = (rx * ry) % 3 := by
      have hx : x = 3 * (x / 3) + rx := by omega
      have hy : y = 3 * (y / 3) + ry := by omega
      have : x * y = rx * ry + 3 * (3 * (x / 3) * (y / 3) + (x / 3) * ry + rx * (y / 3)) := by
        conv_lhs => rw [hx, hy]
        ring
      rw [this, Int.add_mul_emod_self_left]
    rw [← heq, hmod2]
  have : rx = 0 ∧ ry = 0 := by
    interval_cases rx <;> interval_cases ry <;> simp at hrem1 hrem2 ⊢
  exact ⟨Int.dvd_of_emod_eq_zero this.1, Int.dvd_of_emod_eq_zero this.2⟩

private lemma lin_indep_sqrt_aux : ∀ n : ℕ, ∀ a b c d : ℤ,
    a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
    (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d hn hlin
    by_cases h0 : n = 0
    · omega
    · have hsep : (a : ℝ) + (b : ℝ) * Real.sqrt 2 =
          -(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) := by
        have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := sqrt2_mul_sqrt3.symm
        rw [h6] at hlin
        linarith
      have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 =
          (((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) ^ 2 := by
        rw [hsep]; ring
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcomb : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 : ℤ) : ℝ) +
          ((2 * a * b - 6 * c * d : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
        push_cast
        linear_combination hsq +
          ((c : ℝ) ^ 2 + 2 * (c : ℝ) * (d : ℝ) * Real.sqrt 2 + (d : ℝ) ^ 2 * (Real.sqrt 2) ^ 2) * hsq3 +
          (3 * (d : ℝ) ^ 2 - (b : ℝ) ^ 2) * hsq2
      obtain ⟨hpeq, hqeq⟩ := int_add_mul_sqrt2_eq_zero hcomb
      have hdvd_ab1 : (3 : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := ⟨c ^ 2 + 2 * d ^ 2, by linarith⟩
      have hdvd_ab2 : (3 : ℤ) ∣ a * b := ⟨c * d, by linarith⟩
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := dvd_three_of_sq_and_mul hdvd_ab1 hdvd_ab2
      have hdvd_cd1 : (3 : ℤ) ∣ c ^ 2 + 2 * d ^ 2 := by
        refine ⟨a' ^ 2 + 2 * b' ^ 2, ?_⟩
        rw [ha', hb'] at hpeq
        linarith
      have hdvd_cd2 : (3 : ℤ) ∣ c * d := by
        refine ⟨a' * b', ?_⟩
        rw [ha', hb'] at hqeq
        linarith
      obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := dvd_three_of_sq_and_mul hdvd_cd1 hdvd_cd2
      have hlin' : (a' : ℝ) + (b' : ℝ) * Real.sqrt 2 +
          (c' : ℝ) * Real.sqrt 3 + (d' : ℝ) * Real.sqrt 6 = 0 := by
        rw [ha', hb', hc', hd'] at hlin
        push_cast at hlin
        linarith
      have hsum : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by
        have h1 : a.natAbs = 3 * a'.natAbs := by rw [ha', Int.natAbs_mul]; rfl
        have h2 : b.natAbs = 3 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
        have h3 : c.natAbs = 3 * c'.natAbs := by rw [hc', Int.natAbs_mul]; rfl
        have h4 : d.natAbs = 3 * d'.natAbs := by rw [hd', Int.natAbs_mul]; rfl
        omega
      obtain ⟨ha0, hb0, hc0, hd0⟩ := ih _ hsum a' b' c' d' rfl hlin'
      rw [ha', hb', hc', hd', ha0, hb0, hc0, hd0]
      simp

private lemma lin_indep_sqrt {a b c d : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  lin_indep_sqrt_aux _ a b c d rfl h

private lemma not_int_of_ne_zero {a b c : ℤ} (hne : ¬(a = 0 ∧ b = 0 ∧ c = 0)) (m : ℤ) :
    (a : ℝ) * Real.sqrt 2 + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 6 ≠ (m : ℝ) := by
  intro hm
  have h0 : ((-m : ℤ) : ℝ) + (a : ℝ) * Real.sqrt 2 + (b : ℝ) * Real.sqrt 3 +
      (c : ℝ) * Real.sqrt 6 = 0 := by
    push_cast; linarith
  obtain ⟨_, ha, hb, hc⟩ := lin_indep_sqrt h0
  exact hne ⟨ha, hb, hc⟩

/-! ### Section 3: Geometric sum bound for nontrivial frequencies -/

private lemma tendsto_exp_sum_zero {a b c : ℤ} (hne : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I *
        ((a : ℝ) * ((k : ℝ) * Real.sqrt 2) + (b : ℝ) * ((k : ℝ) * Real.sqrt 3) +
          (c : ℝ) * ((k : ℝ) * Real.sqrt 6)))) atTop (nhds 0) := by
  set θ : ℝ := (a : ℝ) * Real.sqrt 2 + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 6
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨m, hm⟩ := hz1
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hθm : (θ : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
    have hθmR : θ = (m : ℝ) := by exact_mod_cast hθm
    exact not_int_of_ne_zero hne m hθmR
  have hz_norm : ‖z‖ = 1 := by
    have : (2 : ℂ) * Real.pi * Complex.I * (θ : ℂ) = (((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [show z = Complex.exp _ from rfl, this]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hterm : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I *
      ((a : ℝ) * ((k : ℝ) * Real.sqrt 2) + (b : ℝ) * ((k : ℝ) * Real.sqrt 3) +
        (c : ℝ) * ((k : ℝ) * Real.sqrt 6))) = z ^ k := by
    intro k
    rw [show z = Complex.exp _ from rfl, ← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
  simp_rw [hterm]
  have hsum_bound : ∀ N : ℕ, ‖∑ k ∈ Finset.Icc 1 N, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
    intro N
    have hsub : ∑ k ∈ Finset.Icc 1 N, z ^ k = z * ∑ k ∈ Finset.range N, z ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [Nat.succ_sub_one, pow_succ']
    rw [hsub]
    have hgeom : (∑ k ∈ Finset.range N, z ^ k) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
    have hzn1 : ‖z - 1‖ > 0 := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    rw [norm_mul, hz_norm, one_mul, le_div_iff₀ hzn1, ← norm_mul, hgeom]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hlim : Tendsto (fun N : ℕ => (2 / ‖z - 1‖) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (N : ℝ) * ‖∑ k ∈ Finset.Icc 1 N, z ^ k‖
      ≤ 1 / (N : ℝ) * (2 / ‖z - 1‖) := by
        gcongr; exact hsum_bound N
    _ = (2 / ‖z - 1‖) / (N : ℝ) := by ring

/-! ### Section 4: 3D Weyl equidistribution for products of continuous functions on `AddCircle 1` -/

private abbrev T1 := AddCircle (1 : ℝ)

private lemma exists_trig_poly_approx (g : C(T1, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (coeff : ℤ → ℂ),
      ∀ x : T1, ‖g x - ∑ m ∈ S, coeff m * fourier m x‖ < ε := by
  have hmem : g ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) : Set C(T1, ℂ)) := by
    have htop : g ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      trivial
    exact htop
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨p, hp, hdist⟩ := hmem ε hε
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp
  obtain ⟨c, rfl⟩ := hp
  refine ⟨c.support, fun m => c m, fun x => ?_⟩
  have heval : (c.sum fun m a => a • @fourier (1 : ℝ) m) x =
      ∑ m ∈ c.support, c m * fourier m x := by
    rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ContinuousMap.smul_apply]
  rw [← heval]
  calc ‖g x - (c.sum fun m a => a • @fourier (1 : ℝ) m) x‖
      = ‖(g - c.sum fun m a => a • @fourier (1 : ℝ) m) x‖ := rfl
    _ ≤ ‖g - c.sum fun m a => a • @fourier (1 : ℝ) m‖ := ContinuousMap.norm_coe_le_norm _ x
    _ = dist g (c.sum fun m a => a • @fourier (1 : ℝ) m) := (dist_eq_norm _ _).symm
    _ < ε := hdist

private lemma fourier_one_coe (m : ℤ) (x : ℝ) :
    @fourier (1 : ℝ) m (x : T1) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  simp

private lemma integral_fourier_one (m : ℤ) :
    (∫ x in (0 : ℝ)..1, @fourier (1 : ℝ) m (x : T1)) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hfn : ∀ x : ℝ, @fourier (1 : ℝ) m (x : T1) =
        Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) := fun x => fourier_one_coe m x
    simp_rw [hfn]
    have hc : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (1 : ℝ)) = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp1]
    simp

private lemma integral_trig_poly (S : Finset ℤ) (coeff : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..1, ∑ m ∈ S, coeff m * @fourier (1 : ℝ) m (x : T1)) =
      if 0 ∈ S then coeff 0 else 0 := by
  have hint : ∀ m ∈ S, IntervalIntegrable (fun x : ℝ => coeff m * @fourier (1 : ℝ) m (x : T1))
      MeasureTheory.volume 0 1 := by
    intro m _
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul ((@fourier (1 : ℝ) m).continuous.comp continuous_quotient_mk')
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, integral_fourier_one]
  simp [Finset.sum_ite_eq']

private lemma norm_prod3_sub_prod3 {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : ‖a₁ - b₁‖ ≤ δ) (h2 : ‖a₂ - b₂‖ ≤ δ) (h3 : ‖a₃ - b₃‖ ≤ δ) :
    ‖a₁ * a₂ * a₃ - b₁ * b₂ * b₃‖ ≤ 7 * δ := by
  have hb₁ : ‖b₁‖ ≤ 2 := by
    calc ‖b₁‖ = ‖a₁ - (a₁ - b₁)‖ := by ring_nf
      _ ≤ ‖a₁‖ + ‖a₁ - b₁‖ := norm_sub_le _ _
      _ ≤ 1 + δ := add_le_add ha₁ h1
      _ ≤ 2 := by linarith
  have hb₂ : ‖b₂‖ ≤ 2 := by
    calc ‖b₂‖ = ‖a₂ - (a₂ - b₂)‖ := by ring_nf
      _ ≤ ‖a₂‖ + ‖a₂ - b₂‖ := norm_sub_le _ _
      _ ≤ 1 + δ := add_le_add ha₂ h2
      _ ≤ 2 := by linarith
  have hdecomp : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) := by ring
  rw [hdecomp]
  calc ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃)‖
      ≤ ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃‖ + ‖b₁ * b₂ * (a₃ - b₃)‖ := norm_add_le _ _
    _ ≤ ‖(a₁ - b₁) * a₂ * a₃‖ + ‖b₁ * (a₂ - b₂) * a₃‖ + ‖b₁ * b₂ * (a₃ - b₃)‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖a₁ - b₁‖ * ‖a₂‖ * ‖a₃‖ + ‖b₁‖ * ‖a₂ - b₂‖ * ‖a₃‖ + ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ := by
        simp only [norm_mul]
    _ ≤ δ * 1 * 1 + 2 * δ * 1 + 2 * 2 * δ := by gcongr
    _ = 7 * δ := by ring

private lemma tendsto_trig_poly_prod_avg (S₁ S₂ S₃ : Finset ℤ) (c₁ c₂ c₃ : ℤ → ℂ) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
      (∑ a ∈ S₁, c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
      (∑ b ∈ S₂, c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1)) *
      (∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)))
      atTop (nhds ((if 0 ∈ S₁ then c₁ 0 else 0) *
        (if 0 ∈ S₂ then c₂ 0 else 0) * (if 0 ∈ S₃ then c₃ 0 else 0))) := by
  have hrewrite : ∀ N : ℕ,
      (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
        (∑ a ∈ S₁, c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
        (∑ b ∈ S₂, c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1)) *
        (∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)) =
      ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
        (c₁ a * c₂ b * c₃ c) *
          ((1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I *
              ((a : ℝ) * ((k : ℝ) * Real.sqrt 2) + (b : ℝ) * ((k : ℝ) * Real.sqrt 3) +
                (c : ℝ) * ((k : ℝ) * Real.sqrt 6)))) := by
    intro N
    have hexpand : ∀ k : ℕ,
        (∑ a ∈ S₁, c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
        (∑ b ∈ S₂, c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1)) *
        (∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)) =
        ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
          (c₁ a * c₂ b * c₃ c) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((a : ℝ) * ((k : ℝ) * Real.sqrt 2) + (b : ℝ) * ((k : ℝ) * Real.sqrt 3) +
                (c : ℝ) * ((k : ℝ) * Real.sqrt 6))) := by
      intro k
      calc (∑ a ∈ S₁, c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
            (∑ b ∈ S₂, c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1)) *
            (∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1))
          = (∑ a ∈ S₁, ∑ b ∈ S₂,
              (c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
              (c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1))) *
            (∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
              (c₁ a * @fourier (1 : ℝ) a (((k : ℝ) * Real.sqrt 2 : ℝ) : T1)) *
              (c₂ b * @fourier (1 : ℝ) b (((k : ℝ) * Real.sqrt 3 : ℝ) : T1)) *
              (c₃ c * @fourier (1 : ℝ) c (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)) := by
            rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [fourier_one_coe, fourier_one_coe, fourier_one_coe]
            calc _ = (c₁ a * c₂ b * c₃ c) *
                    (Complex.exp (2 * Real.pi * Complex.I * a * (((k : ℝ) * Real.sqrt 2 : ℝ) : ℂ)) *
                     Complex.exp (2 * Real.pi * Complex.I * b * (((k : ℝ) * Real.sqrt 3 : ℝ) : ℂ)) *
                     Complex.exp (2 * Real.pi * Complex.I * c * (((k : ℝ) * Real.sqrt 6 : ℝ) : ℂ))) := by ring
              _ = (c₁ a * c₂ b * c₃ c) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((a : ℝ) * ((k : ℝ) * Real.sqrt 2) + (b : ℝ) * ((k : ℝ) * Real.sqrt 3) +
                        (c : ℝ) * ((k : ℝ) * Real.sqrt 6))) := by
                  rw [← Complex.exp_add, ← Complex.exp_add]
                  congr 2
                  push_cast
                  ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := S₂)]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := S₃)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    ring
  simp_rw [hrewrite]
  have hlim_sum :
      (if 0 ∈ S₁ then c₁ 0 else 0) * (if 0 ∈ S₂ then c₂ 0 else 0) *
        (if 0 ∈ S₃ then c₃ 0 else 0) =
      ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
        (c₁ a * c₂ b * c₃ c) * (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) := by
    have h1 : ∀ a b c : ℤ,
        (c₁ a * c₂ b * c₃ c) * (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) =
        (if a = 0 then c₁ 0 else 0) * (if b = 0 then c₂ 0 else 0) *
          (if c = 0 then c₃ 0 else 0) := by
      intro a b c
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc]
    simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq']
  rw [hlim_sum]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun c _ => Tendsto.const_mul _ ?_
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
  · rw [if_pos h0]
    rcases h0 with ⟨rfl, rfl, rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Int.cast_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  · rw [if_neg h0]
    exact tendsto_exp_sum_zero h0

private lemma weyl_3d_prod (g₁ g₂ g₃ : C(T1, ℂ))
    (hg₁ : ∀ x, ‖g₁ x‖ ≤ 1) (hg₂ : ∀ x, ‖g₂ x‖ ≤ 1) (hg₃ : ∀ x, ‖g₃ x‖ ≤ 1) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
      g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
      g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
      g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1))
      atTop (nhds ((∫ x in (0 : ℝ)..1, g₁ (x : T1)) *
        (∫ x in (0 : ℝ)..1, g₂ (x : T1)) * (∫ x in (0 : ℝ)..1, g₃ (x : T1)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min 1 (ε / 16)
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ16 : 16 * δ ≤ ε := by
    have : δ ≤ ε / 16 := min_le_right _ _
    linarith
  obtain ⟨S₁, c₁, hc₁⟩ := exists_trig_poly_approx g₁ hδpos
  obtain ⟨S₂, c₂, hc₂⟩ := exists_trig_poly_approx g₂ hδpos
  obtain ⟨S₃, c₃, hc₃⟩ := exists_trig_poly_approx g₃ hδpos
  set P₁ : T1 → ℂ := fun x => ∑ a ∈ S₁, c₁ a * @fourier (1 : ℝ) a x
  set P₂ : T1 → ℂ := fun x => ∑ b ∈ S₂, c₂ b * @fourier (1 : ℝ) b x
  set P₃ : T1 → ℂ := fun x => ∑ c ∈ S₃, c₃ c * @fourier (1 : ℝ) c x
  have hP_lim := tendsto_trig_poly_prod_avg S₁ S₂ S₃ c₁ c₂ c₃
  rw [← integral_trig_poly S₁ c₁, ← integral_trig_poly S₂ c₂, ← integral_trig_poly S₃ c₃] at hP_lim
  rw [Metric.tendsto_atTop] at hP_lim
  obtain ⟨N₀, hN₀⟩ := hP_lim δ hδpos
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hmid : ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
        P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
        P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
        P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
      (∫ x in (0 : ℝ)..1, P₁ (x : T1)) *
      (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
      (∫ x in (0 : ℝ)..1, P₃ (x : T1))‖ < δ := by
    simpa [dist_eq_norm, P₁, P₂, P₃] using hN₀ N hNge
  have havg_diff : ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
        g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
        g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
        g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
      (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
        P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
        P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
        P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)‖ ≤ 7 * δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc 1 / (N : ℝ) * ‖∑ k ∈ Finset.Icc 1 N,
            (g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) * g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
                g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
              P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) * P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
                P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1))‖
        ≤ 1 / (N : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            ‖g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) * g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
                g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
              P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) * P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
                P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ 1 / (N : ℝ) * ∑ _k ∈ Finset.Icc 1 N, (7 * δ) := by
          gcongr with k _
          exact norm_prod3_sub_prod3 (hg₁ _) (hg₂ _) (hg₃ _) hδpos.le hδ1
            (hc₁ _).le (hc₂ _).le (hc₃ _).le
      _ = 7 * δ := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hint_norm : ∀ g : C(T1, ℂ), (∀ x, ‖g x‖ ≤ 1) → ‖∫ x in (0 : ℝ)..1, g (x : T1)‖ ≤ 1 := by
    intro g hg
    calc ‖∫ x in (0 : ℝ)..1, g (x : T1)‖
        ≤ 1 * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hg _
      _ = 1 := by norm_num
  have hint_sub : ∀ (g : C(T1, ℂ)) (S : Finset ℤ) (c : ℤ → ℂ),
      (∀ x, ‖g x - ∑ m ∈ S, c m * @fourier (1 : ℝ) m x‖ < δ) →
      ‖(∫ x in (0 : ℝ)..1, g (x : T1)) -
        (∫ x in (0 : ℝ)..1, ∑ m ∈ S, c m * @fourier (1 : ℝ) m (x : T1))‖ ≤ δ := by
    intro g S c hc
    have hcont1 : IntervalIntegrable (fun x : ℝ => g (x : T1)) MeasureTheory.volume 0 1 :=
      (g.continuous.comp continuous_quotient_mk').intervalIntegrable 0 1
    have hcont2 : IntervalIntegrable (fun x : ℝ => ∑ m ∈ S, c m * @fourier (1 : ℝ) m (x : T1))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      refine continuous_finsetSum S fun m _ =>
        continuous_const.mul ((@fourier (1 : ℝ) m).continuous.comp continuous_quotient_mk')
    rw [← intervalIntegral.integral_sub hcont1 hcont2]
    calc ‖∫ x in (0 : ℝ)..1, (g (x : T1) - ∑ m ∈ S, c m * @fourier (1 : ℝ) m (x : T1))‖
        ≤ δ * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => (hc _).le
      _ = δ := by norm_num
  have hint_diff : ‖(∫ x in (0 : ℝ)..1, g₁ (x : T1)) * (∫ x in (0 : ℝ)..1, g₂ (x : T1)) *
        (∫ x in (0 : ℝ)..1, g₃ (x : T1)) -
      (∫ x in (0 : ℝ)..1, P₁ (x : T1)) * (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
        (∫ x in (0 : ℝ)..1, P₃ (x : T1))‖ ≤ 7 * δ :=
    norm_prod3_sub_prod3 (hint_norm g₁ hg₁) (hint_norm g₂ hg₂) (hint_norm g₃ hg₃)
      hδpos.le hδ1 (hint_sub g₁ S₁ c₁ hc₁) (hint_sub g₂ S₂ c₂ hc₂) (hint_sub g₃ S₃ c₃ hc₃)
  rw [dist_eq_norm]
  calc ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
          g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
          g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
          g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
        (∫ x in (0 : ℝ)..1, g₁ (x : T1)) * (∫ x in (0 : ℝ)..1, g₂ (x : T1)) *
          (∫ x in (0 : ℝ)..1, g₃ (x : T1))‖
      = ‖((1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
          (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)) +
         (((1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
          (∫ x in (0 : ℝ)..1, P₁ (x : T1)) * (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, P₃ (x : T1))) -
         ((∫ x in (0 : ℝ)..1, g₁ (x : T1)) * (∫ x in (0 : ℝ)..1, g₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, g₃ (x : T1)) -
          (∫ x in (0 : ℝ)..1, P₁ (x : T1)) * (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, P₃ (x : T1))))‖ := by congr 1; ring
    _ ≤ ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
          (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)‖ +
        (‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
            P₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
            P₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
            P₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) -
          (∫ x in (0 : ℝ)..1, P₁ (x : T1)) * (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, P₃ (x : T1))‖ +
         ‖(∫ x in (0 : ℝ)..1, g₁ (x : T1)) * (∫ x in (0 : ℝ)..1, g₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, g₃ (x : T1)) -
          (∫ x in (0 : ℝ)..1, P₁ (x : T1)) * (∫ x in (0 : ℝ)..1, P₂ (x : T1)) *
            (∫ x in (0 : ℝ)..1, P₃ (x : T1))‖) := by
          calc _ ≤ _ + ‖_ - _‖ := norm_add_le _ _
            _ ≤ _ + (_ + _) := by gcongr; exact norm_sub_le _ _
    _ < 7 * δ + (δ + 7 * δ) := by linarith
    _ < ε := by linarith

/-! ### Section 5: 1D trapezoid bump and lower density bound for strictly interior boxes -/

private noncomputable def trap0 (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ)))

private lemma trap0_nonneg (a b δ x : ℝ) : 0 ≤ trap0 a b δ x := le_max_left _ _

private lemma trap0_le_one (a b δ x : ℝ) : trap0 a b δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma trap0_zero_of_le_left {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a) :
    trap0 a b δ x = 0 := by
  unfold trap0
  apply max_eq_left
  refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trap0_zero_of_ge_right {a b δ x : ℝ} (hδ : 0 < δ) (hx : b ≤ x) :
    trap0 a b δ x = 0 := by
  unfold trap0
  apply max_eq_left
  refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trap0_eq_one_of_mem {a b δ x : ℝ} (hδ : 0 < δ)
    (h1 : a + δ ≤ x) (h2 : x ≤ b - δ) : trap0 a b δ x = 1 := by
  unfold trap0
  have h1' : 1 ≤ (x - a) / δ := (one_le_div hδ).mpr (by linarith)
  have h2' : 1 ≤ (b - x) / δ := (one_le_div hδ).mpr (by linarith)
  have hmin : min 1 (min ((x - a) / δ) ((b - x) / δ)) = 1 :=
    min_eq_left (le_min h1' h2')
  rw [hmin]
  norm_num

private lemma continuous_trap0 (a b δ : ℝ) : Continuous (trap0 a b δ) := by
  unfold trap0
  fun_prop

private lemma integral_trap0_ge {a b δ : ℝ} (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ)
    (h2δ : 2 * δ < b - a) :
    b - a - 2 * δ ≤ ∫ x in (0 : ℝ)..1, trap0 a b δ x := by
  have hc : Continuous (trap0 a b δ) := continuous_trap0 a b δ
  have hsplit1 : (∫ x in (0 : ℝ)..1, trap0 a b δ x) =
      (∫ x in (0 : ℝ)..(a + δ), trap0 a b δ x) + (∫ x in (a + δ)..1, trap0 a b δ x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ x in (a + δ)..1, trap0 a b δ x) =
      (∫ x in (a + δ)..(b - δ), trap0 a b δ x) + (∫ x in (b - δ)..1, trap0 a b δ x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hI1 : 0 ≤ ∫ x in (0 : ℝ)..(a + δ), trap0 a b δ x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => trap0_nonneg a b δ x
  have hI3 : 0 ≤ ∫ x in (b - δ)..1, trap0 a b δ x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => trap0_nonneg a b δ x
  have hI2 : (∫ x in (a + δ)..(b - δ), trap0 a b δ x) = b - a - 2 * δ := by
    have hcongr : (∫ x in (a + δ)..(b - δ), trap0 a b δ x) =
        ∫ _x in (a + δ)..(b - δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact trap0_eq_one_of_mem hδ hx.1 hx.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  linarith

private noncomputable def trapC (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) :
    C(T1, ℂ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (fun x => (trap0 a b δ x : ℂ))
  continuous_toFun := by
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · rw [trap0_zero_of_le_left hδ ha.le, trap0_zero_of_ge_right hδ hb.le]
    · exact (Complex.continuous_ofReal.comp (continuous_trap0 a b δ)).continuousOn

private lemma coe_eq_coe_fract (x : ℝ) : (x : T1) = ((Int.fract x : ℝ) : T1) := by
  rw [QuotientAddGroup.eq]
  have hsub : -x + Int.fract x = (-⌊x⌋ : ℤ) • (1 : ℝ) := by
    rw [zsmul_eq_mul, mul_one]
    push_cast
    linarith [Int.floor_add_fract x]
  rw [hsub]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples 1) _

private lemma trapC_coe_real (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) (x : ℝ) :
    trapC a b δ ha hb hδ (x : T1) = (trap0 a b δ (Int.fract x) : ℂ) := by
  change AddCircle.liftIco (1 : ℝ) 0 (fun y => (trap0 a b δ y : ℂ)) (x : T1) = _
  rw [coe_eq_coe_fract x]
  exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

private lemma trapC_norm_le_one (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) (z : T1) :
    ‖trapC a b δ ha hb hδ z‖ ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [show QuotientAddGroup.mk x = (x : T1) from rfl, trapC_coe_real, Complex.norm_real,
    Real.norm_of_nonneg (trap0_nonneg a b δ _)]
  exact trap0_le_one a b δ _

private lemma integral_trapC (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) :
    (∫ x in (0 : ℝ)..1, trapC a b δ ha hb hδ (x : T1)) =
      ((∫ x in (0 : ℝ)..1, trap0 a b δ x : ℝ) : ℂ) := by
  have hcongr : (∫ x in (0 : ℝ)..1, trapC a b δ ha hb hδ (x : T1)) =
      ∫ x in (0 : ℝ)..1, (trap0 a b δ x : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [trapC_coe_real]
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp only [Int.fract_one]
      rw [trap0_zero_of_le_left hδ ha.le, trap0_zero_of_ge_right hδ hb.le]
    · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]
  rw [hcongr, intervalIntegral.integral_ofReal]

/-- Lower density bound for any strictly interior axis-aligned box `[a₁,b₁) × [a₂,b₂) × [a₃,b₃)`. -/
private lemma box_lower_density {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (ha₃ : 0 < a₃) (hab₃ : a₃ < b₃) (hb₃ : b₃ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) - ε ≤
        (((Finset.Icc 1 N).filter (fun k =>
          u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃)).card : ℝ) /
          (N : ℝ) := by
  set m : ℝ := min (b₁ - a₁) (min (b₂ - a₂) (b₃ - a₃))
  have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  set δ : ℝ := min (m / 4) (ε / 24)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have h2δ₁ : 2 * δ < b₁ - a₁ := by
    have : δ ≤ (b₁ - a₁) / 4 := le_trans (min_le_left _ _) (by gcongr; exact min_le_left _ _)
    linarith
  have h2δ₂ : 2 * δ < b₂ - a₂ := by
    have : δ ≤ (b₂ - a₂) / 4 := le_trans (min_le_left _ _)
      (by gcongr; exact le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have h2δ₃ : 2 * δ < b₃ - a₃ := by
    have : δ ≤ (b₃ - a₃) / 4 := le_trans (min_le_left _ _)
      (by gcongr; exact le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  set g₁ := trapC a₁ b₁ δ ha₁ hb₁ hδ
  set g₂ := trapC a₂ b₂ δ ha₂ hb₂ hδ
  set g₃ := trapC a₃ b₃ δ ha₃ hb₃ hδ
  have hweyl := weyl_3d_prod g₁ g₂ g₃
    (trapC_norm_le_one a₁ b₁ δ ha₁ hb₁ hδ)
    (trapC_norm_le_one a₂ b₂ δ ha₂ hb₂ hδ)
    (trapC_norm_le_one a₃ b₃ δ ha₃ hb₃ hδ)
  have hre := (Complex.continuous_re.tendsto _).comp hweyl
  have hre_lim :
      ((∫ x in (0 : ℝ)..1, g₁ (x : T1)) * (∫ x in (0 : ℝ)..1, g₂ (x : T1)) *
        (∫ x in (0 : ℝ)..1, g₃ (x : T1))).re =
      (∫ x in (0 : ℝ)..1, trap0 a₁ b₁ δ x) * (∫ x in (0 : ℝ)..1, trap0 a₂ b₂ δ x) *
        (∫ x in (0 : ℝ)..1, trap0 a₃ b₃ δ x) := by
    simp only [g₁, g₂, g₃, integral_trapC]
    norm_cast
  have hre_fn : ∀ N : ℕ,
      ((1 / (N : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
        g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
        g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
        g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1)).re =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) := by
    intro N
    have hterm : ∀ k : ℕ,
        g₁ (((k : ℝ) * Real.sqrt 2 : ℝ) : T1) *
        g₂ (((k : ℝ) * Real.sqrt 3 : ℝ) : T1) *
        g₃ (((k : ℝ) * Real.sqrt 6 : ℝ) : T1) =
        ((trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) : ℝ) : ℂ) := by
      intro k
      simp only [g₁, g₂, g₃, trapC_coe_real, u, v, w]
      rw [mul_comm (k : ℝ) (Real.sqrt 2), mul_comm (k : ℝ) (Real.sqrt 3),
        mul_comm (k : ℝ) (Real.sqrt 6)]
      push_cast; rfl
    simp_rw [hterm]
    rw [← Complex.ofReal_sum]
    have : (1 / (N : ℂ)) * (((∑ k ∈ Finset.Icc 1 N,
        trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) : ℝ) : ℂ)) =
        (((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
          trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hre' : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k))
      atTop (nhds ((∫ x in (0 : ℝ)..1, trap0 a₁ b₁ δ x) *
        (∫ x in (0 : ℝ)..1, trap0 a₂ b₂ δ x) * (∫ x in (0 : ℝ)..1, trap0 a₃ b₃ δ x))) := by
    simpa only [Function.comp_def, hre_fn, hre_lim] using hre
  have hprod_ge : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) - ε / 2 ≤
      (∫ x in (0 : ℝ)..1, trap0 a₁ b₁ δ x) * (∫ x in (0 : ℝ)..1, trap0 a₂ b₂ δ x) *
        (∫ x in (0 : ℝ)..1, trap0 a₃ b₃ δ x) := by
    have hI₁ := integral_trap0_ge ha₁ hb₁ hδ h2δ₁
    have hI₂ := integral_trap0_ge ha₂ hb₂ hδ h2δ₂
    have hI₃ := integral_trap0_ge ha₃ hb₃ hδ h2δ₃
    have hl₁ : 0 ≤ b₁ - a₁ - 2 * δ := by linarith
    have hl₂ : 0 ≤ b₂ - a₂ - 2 * δ := by linarith
    have hl₃ : 0 ≤ b₃ - a₃ - 2 * δ := by linarith
    have hI₁0 : 0 ≤ ∫ x in (0 : ℝ)..1, trap0 a₁ b₁ δ x := le_trans hl₁ hI₁
    have hI₂0 : 0 ≤ ∫ x in (0 : ℝ)..1, trap0 a₂ b₂ δ x := le_trans hl₂ hI₂
    have hI₃0 : 0 ≤ ∫ x in (0 : ℝ)..1, trap0 a₃ b₃ δ x := le_trans hl₃ hI₃
    have h1 : (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) ≤
        (∫ x in (0 : ℝ)..1, trap0 a₁ b₁ δ x) * (∫ x in (0 : ℝ)..1, trap0 a₂ b₂ δ x) *
          (∫ x in (0 : ℝ)..1, trap0 a₃ b₃ δ x) :=
      mul_le_mul (mul_le_mul hI₁ hI₂ hl₂ hI₁0) hI₃ hl₃ (mul_nonneg hI₁0 hI₂0)
    have hba₁ : b₁ - a₁ ≤ 1 := by linarith
    have hba₂ : b₂ - a₂ ≤ 1 := by linarith
    have hba₃ : b₃ - a₃ ≤ 1 := by linarith
    have hδ24 : 24 * δ ≤ ε := by
      have : δ ≤ ε / 24 := min_le_right _ _
      linarith
    have hdiff : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) -
        (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) ≤ 12 * δ := by
      have hx₁ : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) -
          (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) =
          2 * δ * ((b₂ - a₂) * (b₃ - a₃) + (b₁ - a₁ - 2 * δ) * (b₃ - a₃) +
            (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ)) := by ring
      rw [hx₁]
      have hp1 : (b₂ - a₂) * (b₃ - a₃) ≤ 1 := mul_le_one₀ hba₂ (by linarith) hba₃
      have hp2 : (b₁ - a₁ - 2 * δ) * (b₃ - a₃) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) hba₃
      have hp3 : (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) ≤ 1 :=
        mul_le_one₀ (by linarith) hl₂ (by linarith)
      nlinarith [hp1, hp2, hp3]
    linarith
  have hev := (Metric.tendsto_atTop.mp hre') (ε / 2) (by linarith)
  rw [eventually_atTop]
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hclose := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at hclose
  have hle_ind : ∀ k : ℕ,
      trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) ≤
        if (u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃) then 1 else 0 := by
    intro k
    split_ifs with hmem
    · exact mul_le_one₀
        (mul_le_one₀ (trap0_le_one a₁ b₁ δ (u k)) (trap0_nonneg a₂ b₂ δ (v k))
          (trap0_le_one a₂ b₂ δ (v k)))
        (trap0_nonneg a₃ b₃ δ (w k)) (trap0_le_one a₃ b₃ δ (w k))
    · by_cases hu : u k ∈ Set.Ico a₁ b₁
      · by_cases hv : v k ∈ Set.Ico a₂ b₂
        · have hw : ¬ (w k ∈ Set.Ico a₃ b₃) := fun hw => hmem ⟨hu, hv, hw⟩
          simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hw
          rcases hw with hlt | hge
          · rw [trap0_zero_of_le_left hδ hlt.le]; simp
          · rw [trap0_zero_of_ge_right hδ hge]; simp
        · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hv
          rcases hv with hlt | hge
          · rw [trap0_zero_of_le_left hδ hlt.le]; simp
          · rw [trap0_zero_of_ge_right hδ hge]; simp
      · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
        rcases hu with hlt | hge
        · rw [trap0_zero_of_le_left hδ hlt.le]; simp
        · rw [trap0_zero_of_ge_right hδ hge]; simp
  have hsum_le : (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k) ≤
      (((Finset.Icc 1 N).filter (fun k =>
        u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃)).card : ℝ) / (N : ℝ) := by
    calc (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
            trap0 a₁ b₁ δ (u k) * trap0 a₂ b₂ δ (v k) * trap0 a₃ b₃ δ (w k)
        ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
            (if (u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃) then (1 : ℝ) else 0) := by
          gcongr with k _; exact hle_ind k
      _ = (((Finset.Icc 1 N).filter (fun k =>
            u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃)).card : ℝ) / (N : ℝ) := by
          rw [Finset.sum_boole]
          ring
  linarith

/-! ### Section 6: Grid approximation of `R_G, R_E, R_L` and convergence of densities -/

private def inCube (D : ℕ) (i j l : ℕ) (x y z : ℝ) : Prop :=
  x ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) ∧
  y ∈ Set.Ico ((j : ℝ) / D) (((j + 1 : ℕ) : ℝ) / D) ∧
  z ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D)

private noncomputable def dens (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)

private lemma dens_partition (N : ℕ) (hN : 1 ≤ N) :
    @dens PG (Classical.decPred _) N + @dens PE (Classical.decPred _) N +
      @dens PL (Classical.decPred _) N = 1 := by
  classical
  unfold dens
  have hdisj12 : Disjoint ((Finset.Icc 1 N).filter PG) ((Finset.Icc 1 N).filter PE) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, PG, PE] at hk1 hk2
    omega
  have hdisj12_3 : Disjoint (((Finset.Icc 1 N).filter PG) ∪ ((Finset.Icc 1 N).filter PE))
      ((Finset.Icc 1 N).filter PL) := by
    rw [Finset.disjoint_left]
    intro k hk12 hk3
    simp only [Finset.mem_union, Finset.mem_filter, PG, PE, PL] at hk12 hk3
    omega
  have hunion : ((Finset.Icc 1 N).filter PG) ∪ ((Finset.Icc 1 N).filter PE) ∪
      ((Finset.Icc 1 N).filter PL) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, PG, PE, PL]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hk
      have hkpos : 0 < k := by omega
      rcases lt_trichotomy (f k) 0 with hlt | heq | hgt
      · exact Or.inr ⟨hk, hkpos, hlt⟩
      · exact Or.inl (Or.inr ⟨hk, hkpos, heq⟩)
      · exact Or.inl (Or.inl ⟨hk, hkpos, hgt⟩)
  have hcard : ((Finset.Icc 1 N).filter PG).card + ((Finset.Icc 1 N).filter PE).card +
      ((Finset.Icc 1 N).filter PL).card = N := by
    have := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
      Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardR : (((Finset.Icc 1 N).filter PG).card : ℝ) +
      (((Finset.Icc 1 N).filter PE).card : ℝ) +
      (((Finset.Icc 1 N).filter PL).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
  field_simp [hN0]
  linarith

private lemma dens_ge_of_interior_cubes (D : ℕ) (hD : 4 ≤ D)
    (P : ℕ → Prop) (R : ℝ → ℝ → ℝ → Prop)
    (hPR : ∀ k : ℕ, 1 ≤ k → (P k ↔ R (u k) (v k) (w k)))
    (C : Finset (ℕ × ℕ × ℕ))
    (hC_int : ∀ t ∈ C, 1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧
      1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D)
    (hC_sub : ∀ t ∈ C, ∀ x y z, inCube D t.1 t.2.1 t.2.2 x y z → R x y z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (C.card : ℝ) / ((D : ℝ) ^ 3) - ε ≤ @dens P (Classical.decPred _) N := by
  classical
  by_cases hC0 : C.card = 0
  · refine Filter.Eventually.of_forall fun N => ?_
    rw [hC0]
    simp only [Nat.cast_zero, zero_div, zero_sub]
    unfold dens
    have : 0 ≤ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) := by positivity
    linarith
  · have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hcube : ∀ t ∈ C, ∀ᶠ N : ℕ in atTop,
        1 / (D : ℝ) ^ 3 - ε / (C.card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun k => inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card : ℝ) /
            (N : ℝ) := by
      intro t ht
      obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩ := hC_int t ht
      have ha₁ : 0 < (t.1 : ℝ) / D := div_pos (Nat.cast_pos.mpr (by omega)) hDpos
      have hab₁ : (t.1 : ℝ) / D < ((t.1 + 1 : ℕ) : ℝ) / D := by
        gcongr; norm_cast; omega
      have hb₁ : ((t.1 + 1 : ℕ) : ℝ) / D < 1 :=
        (div_lt_one hDpos).mpr (by exact_mod_cast (by omega : t.1 + 1 < D))
      have ha₂ : 0 < (t.2.1 : ℝ) / D := div_pos (Nat.cast_pos.mpr (by omega)) hDpos
      have hab₂ : (t.2.1 : ℝ) / D < ((t.2.1 + 1 : ℕ) : ℝ) / D := by
        gcongr; norm_cast; omega
      have hb₂ : ((t.2.1 + 1 : ℕ) : ℝ) / D < 1 :=
        (div_lt_one hDpos).mpr (by exact_mod_cast (by omega : t.2.1 + 1 < D))
      have ha₃ : 0 < (t.2.2 : ℝ) / D := div_pos (Nat.cast_pos.mpr (by omega)) hDpos
      have hab₃ : (t.2.2 : ℝ) / D < ((t.2.2 + 1 : ℕ) : ℝ) / D := by
        gcongr; norm_cast; omega
      have hb₃ : ((t.2.2 + 1 : ℕ) : ℝ) / D < 1 :=
        (div_lt_one hDpos).mpr (by exact_mod_cast (by omega : t.2.2 + 1 < D))
      have hvol : (((t.1 + 1 : ℕ) : ℝ) / D - (t.1 : ℝ) / D) *
          (((t.2.1 + 1 : ℕ) : ℝ) / D - (t.2.1 : ℝ) / D) *
          (((t.2.2 + 1 : ℕ) : ℝ) / D - (t.2.2 : ℝ) / D) = 1 / (D : ℝ) ^ 3 := by
        push_cast; field_simp [hDpos.ne']; ring
      have hb := box_lower_density ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ (div_pos hε hCpos)
      rw [hvol] at hb
      filter_upwards [hb] with N hN
      have hcard_eq :
          ((Finset.Icc 1 N).filter (fun k =>
            u k ∈ Set.Ico ((t.1 : ℝ) / D) (((t.1 + 1 : ℕ) : ℝ) / D) ∧
            v k ∈ Set.Ico ((t.2.1 : ℝ) / D) (((t.2.1 + 1 : ℕ) : ℝ) / D) ∧
            w k ∈ Set.Ico ((t.2.2 : ℝ) / D) (((t.2.2 + 1 : ℕ) : ℝ) / D))).card =
          ((Finset.Icc 1 N).filter (fun k => inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card := by
        congr 1; ext k; simp [inCube]
      rw [← hcard_eq]
      exact hN
    have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ C,
        1 / (D : ℝ) ^ 3 - ε / (C.card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun k => inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card : ℝ) /
            (N : ℝ) :=
      Filter.eventually_all_finset C |>.mpr hcube
    filter_upwards [hall, eventually_ge_atTop 1] with N hN hN1
    have hdisj : Set.PairwiseDisjoint (C : Set (ℕ × ℕ × ℕ))
        (fun t => (Finset.Icc 1 N).filter (fun k => inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))) := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, inCube, Set.mem_Ico] at hk₁ hk₂
      have hcoord : ∀ a b : ℕ, ∀ x : ℝ,
          (a : ℝ) / D ≤ x → x < ((a + 1 : ℕ) : ℝ) / D →
          (b : ℝ) / D ≤ x → x < ((b + 1 : ℕ) : ℝ) / D → a = b := by
        intro a b x h1 h2 h3 h4
        have hlt1 : (a : ℝ) < (b + 1 : ℕ) := by
          have : (a : ℝ) / D < ((b + 1 : ℕ) : ℝ) / D := lt_of_le_of_lt h1 h4
          exact (div_lt_div_iff_of_pos_right hDpos).mp this
        have hlt2 : (b : ℝ) < (a + 1 : ℕ) := by
          have : (b : ℝ) / D < ((a + 1 : ℕ) : ℝ) / D := lt_of_le_of_lt h3 h2
          exact (div_lt_div_iff_of_pos_right hDpos).mp this
        have hlt1' : a < b + 1 := by exact_mod_cast hlt1
        have hlt2' : b < a + 1 := by exact_mod_cast hlt2
        omega
      have heq1 := hcoord t₁.1 t₂.1 (u k) hk₁.2.1.1 hk₁.2.1.2 hk₂.2.1.1 hk₂.2.1.2
      have heq2 := hcoord t₁.2.1 t₂.2.1 (v k) hk₁.2.2.1.1 hk₁.2.2.1.2 hk₂.2.2.1.1 hk₂.2.2.1.2
      have heq3 := hcoord t₁.2.2 t₂.2.2 (w k) hk₁.2.2.2.1 hk₁.2.2.2.2 hk₂.2.2.2.1 hk₂.2.2.2.2
      apply hne
      ext <;> assumption
    have hsub : C.biUnion (fun t => (Finset.Icc 1 N).filter (fun k =>
        inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))) ⊆ (Finset.Icc 1 N).filter P := by
      intro k hk
      rw [Finset.mem_biUnion] at hk
      obtain ⟨t, ht, hkt⟩ := hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hkt ⊢
      exact ⟨hkt.1, (hPR k hkt.1.1).mpr (hC_sub t ht (u k) (v k) (w k) hkt.2)⟩
    have hcard_le : ∑ t ∈ C,
        ((Finset.Icc 1 N).filter (fun k => inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card ≤
        ((Finset.Icc 1 N).filter P).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hsum_ge : (C.card : ℝ) / (D : ℝ) ^ 3 - ε ≤
        ∑ t ∈ C, (((Finset.Icc 1 N).filter (fun k =>
          inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card : ℝ) / (N : ℝ) := by
      calc (C.card : ℝ) / (D : ℝ) ^ 3 - ε
          = ∑ _t ∈ C, (1 / (D : ℝ) ^ 3 - ε / (C.card : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            field_simp [hCpos.ne']
        _ ≤ _ := Finset.sum_le_sum fun t ht => hN t ht
    unfold dens
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc (C.card : ℝ) / (D : ℝ) ^ 3 - ε
        ≤ ∑ t ∈ C, (((Finset.Icc 1 N).filter (fun k =>
            inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card : ℝ) / (N : ℝ) := hsum_ge
      _ = ((∑ t ∈ C, ((Finset.Icc 1 N).filter (fun k =>
            inCube D t.1 t.2.1 t.2.2 (u k) (v k) (w k))).card : ℕ) : ℝ) / (N : ℝ) := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) := by
          gcongr

/-! ### Counting interior cubes whose `g3` is constant -/

private lemma count_nat_in_interval (D : ℕ) (x : ℝ) :
    ((Finset.range D).filter (fun l : ℕ => x - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ x + 2)).card ≤ 4 := by
  set a : ℤ := ⌈x - 1⌉
  have hsub : (Finset.range D).filter (fun l : ℕ => x - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ x + 2) ⊆
      (Finset.Icc a (a + 3)).image Int.toNat := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_image]
    refine ⟨(l : ℤ), ?_, by simp⟩
    simp only [Finset.mem_Icc]
    have h1 : a ≤ (l : ℤ) := Int.ceil_le.mpr hl.2.1
    have h2 : (a : ℝ) < x := by
      have := Int.ceil_lt_add_one (x - 1)
      linarith
    have h3 : (l : ℝ) < (a : ℝ) + 4 := by linarith [hl.2.2, Int.le_ceil (x - 1)]
    have h4 : (l : ℤ) < a + 4 := by exact_mod_cast h3
    omega
  calc ((Finset.range D).filter (fun l : ℕ => x - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ x + 2)).card
      ≤ ((Finset.Icc a (a + 3)).image Int.toNat).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc a (a + 3)).card := Finset.card_image_le
    _ = 4 := by simp [Int.card_Icc]; omega

private lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma floor_const_of_no_crossing {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {D i l : ℕ} (hD : 0 < D) (hi : i < D) (hl : l < D)
    (hno : ∀ m : ℤ, m ∈ ({-1, 0} : Finset ℤ) →
      ¬ ((m : ℝ) * D + α * i - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ (m : ℝ) * D + α * i + 2)) :
    ∀ x₁ z₁ x₂ z₂ : ℝ,
      x₁ ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) →
      z₁ ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D) →
      x₂ ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) →
      z₂ ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D) →
      ⌊z₁ - α * x₁⌋ = ⌊z₂ - α * x₂⌋ := by
  intro x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hrange : ∀ x z : ℝ,
      x ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) →
      z ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D) →
      -2 < z - α * x ∧ z - α * x < 1 := by
    intro x z hx hz
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 ((div_le_one hDpos).mpr (by exact_mod_cast hi))
    have hz0 : 0 ≤ z := le_trans (by positivity) hz.1
    have hz1 : z < 1 := lt_of_lt_of_le hz.2 ((div_le_one hDpos).mpr (by exact_mod_cast hl))
    constructor <;> nlinarith
  have hside : ∀ m : ℤ, m ∈ ({-1, 0} : Finset ℤ) →
      (z₁ - α * x₁ < m ∧ z₂ - α * x₂ < m) ∨ ((m : ℝ) ≤ z₁ - α * x₁ ∧ (m : ℝ) ≤ z₂ - α * x₂) := by
    intro m hm
    have hnot := hno m hm
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · left
      have hbnd : ∀ x z : ℝ,
          x ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) →
          z ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D) →
          z - α * x < m := by
        intro x z hx hz
        have hmul : (l : ℝ) + 1 < (m : ℝ) * D + α * i := by linarith
        have h1 : z * D < (l : ℝ) + 1 := by
          have := (lt_div_iff₀ hDpos).mp hz.2
          push_cast at this; linarith
        have h2 : (i : ℝ) ≤ x * D := (div_le_iff₀ hDpos).mp hx.1
        have h3 : (z - α * x) * D < (m : ℝ) * D := by nlinarith
        exact (mul_lt_mul_iff_left₀ hDpos).mp h3
      exact ⟨hbnd x₁ z₁ hx₁ hz₁, hbnd x₂ z₂ hx₂ hz₂⟩
    · right
      have hbnd : ∀ x z : ℝ,
          x ∈ Set.Ico ((i : ℝ) / D) (((i + 1 : ℕ) : ℝ) / D) →
          z ∈ Set.Ico ((l : ℝ) / D) (((l + 1 : ℕ) : ℝ) / D) →
          (m : ℝ) ≤ z - α * x := by
        intro x z hx hz
        have hmul : (m : ℝ) * D + α * ((i : ℝ) + 1) ≤ (l : ℝ) := by nlinarith
        have h1 : (l : ℝ) ≤ z * D := (div_le_iff₀ hDpos).mp hz.1
        have h2 : x * D < (i : ℝ) + 1 := by
          have := (lt_div_iff₀ hDpos).mp hx.2
          push_cast at this; linarith
        have h3 : (m : ℝ) * D ≤ (z - α * x) * D := by nlinarith
        exact (mul_le_mul_iff_left₀ hDpos).mp h3
      exact ⟨hbnd x₁ z₁ hx₁ hz₁, hbnd x₂ z₂ hx₂ hz₂⟩
  have hr₁ := hrange x₁ z₁ hx₁ hz₁
  have hr₂ := hrange x₂ z₂ hx₂ hz₂
  rcases hside (-1) (by simp) with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
  · have hf1 : ⌊z₁ - α * x₁⌋ = -2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast at ha₁ ⊢; linarith⟩
    have hf2 : ⌊z₂ - α * x₂⌋ = -2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast at ha₂ ⊢; linarith⟩
    rw [hf1, hf2]
  · rcases hside 0 (by simp) with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
    · have hf1 : ⌊z₁ - α * x₁⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast at ha₁ ⊢; linarith, by push_cast at hb₁ ⊢; linarith⟩
      have hf2 : ⌊z₂ - α * x₂⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast at ha₂ ⊢; linarith, by push_cast at hb₂ ⊢; linarith⟩
      rw [hf1, hf2]
    · have hf1 : ⌊z₁ - α * x₁⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast at hb₁ ⊢; linarith, by push_cast; linarith⟩
      have hf2 : ⌊z₂ - α * x₂⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast at hb₂ ⊢; linarith, by push_cast; linarith⟩
      rw [hf1, hf2]

private lemma exists_good_cubes (D : ℕ) (hD : 4 ≤ D) :
    ∃ (CG CE CL : Finset (ℕ × ℕ × ℕ)),
      (∀ t ∈ CG, 1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧ 1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D) ∧
      (∀ t ∈ CE, 1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧ 1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D) ∧
      (∀ t ∈ CL, 1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧ 1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D) ∧
      (∀ t ∈ CG, ∀ x y z, inCube D t.1 t.2.1 t.2.2 x y z → 0 < g3 x y z) ∧
      (∀ t ∈ CE, ∀ x y z, inCube D t.1 t.2.1 t.2.2 x y z → g3 x y z = 0) ∧
      (∀ t ∈ CL, ∀ x y z, inCube D t.1 t.2.1 t.2.2 x y z → g3 x y z < 0) ∧
      1 - 22 / (D : ℝ) ≤ (CG.card : ℝ) / (D : ℝ) ^ 3 + (CE.card : ℝ) / (D : ℝ) ^ 3 +
        (CL.card : ℝ) / (D : ℝ) ^ 3 := by
  classical
  set grid : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range D) ×ˢ ((Finset.range D) ×ˢ (Finset.range D))
  have hgrid_card : grid.card = D ^ 3 := by
    simp [grid, Finset.card_product]; ring
  set good : Finset (ℕ × ℕ × ℕ) := grid.filter fun t =>
    1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧ 1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D ∧
    (∀ m : ℤ, m ∈ ({-1, 0} : Finset ℤ) →
      ¬ ((m : ℝ) * D + Real.sqrt 3 * t.1 - 1 ≤ (t.2.2 : ℝ) ∧
          (t.2.2 : ℝ) ≤ (m : ℝ) * D + Real.sqrt 3 * t.1 + 2)) ∧
    (∀ m : ℤ, m ∈ ({-1, 0} : Finset ℤ) →
      ¬ ((m : ℝ) * D + Real.sqrt 2 * t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧
          (t.2.2 : ℝ) ≤ (m : ℝ) * D + Real.sqrt 2 * t.2.1 + 2))
  set CG := good.filter fun t => 0 < g3 ((t.1 : ℝ) / D) ((t.2.1 : ℝ) / D) ((t.2.2 : ℝ) / D)
  set CE := good.filter fun t => g3 ((t.1 : ℝ) / D) ((t.2.1 : ℝ) / D) ((t.2.2 : ℝ) / D) = 0
  set CL := good.filter fun t => g3 ((t.1 : ℝ) / D) ((t.2.1 : ℝ) / D) ((t.2.2 : ℝ) / D) < 0
  have hconst : ∀ t ∈ good, ∀ x y z, inCube D t.1 t.2.1 t.2.2 x y z →
      g3 x y z = g3 ((t.1 : ℝ) / D) ((t.2.1 : ℝ) / D) ((t.2.2 : ℝ) / D) := by
    intro t ht x y z hxyz
    simp only [good, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hpt1 : (t.1 : ℝ) / D ∈ Set.Ico ((t.1 : ℝ) / D) (((t.1 + 1 : ℕ) : ℝ) / D) :=
      ⟨le_rfl, by gcongr; norm_cast; omega⟩
    have hpt2 : (t.2.1 : ℝ) / D ∈ Set.Ico ((t.2.1 : ℝ) / D) (((t.2.1 + 1 : ℕ) : ℝ) / D) :=
      ⟨le_rfl, by gcongr; norm_cast; omega⟩
    have hpt3 : (t.2.2 : ℝ) / D ∈ Set.Ico ((t.2.2 : ℝ) / D) (((t.2.2 + 1 : ℕ) : ℝ) / D) :=
      ⟨le_rfl, by gcongr; norm_cast; omega⟩
    have hfl1 := floor_const_of_no_crossing (Real.sqrt_pos.mpr (by norm_num)) sqrt3_lt_two
      (by omega : 0 < D) ht.1.1 ht.1.2.2 ht.2.2.2.2.2.2.2.1 x z _ _ hxyz.1 hxyz.2.2 hpt1 hpt3
    have hfl2 := floor_const_of_no_crossing (Real.sqrt_pos.mpr (by norm_num)) sqrt2_lt_two
      (by omega : 0 < D) ht.1.2.1 ht.1.2.2 ht.2.2.2.2.2.2.2.2 y z _ _ hxyz.2.1 hxyz.2.2 hpt2 hpt3
    unfold g3
    rw [hfl1, hfl2]
  have hgood_part : CG.card + CE.card + CL.card = good.card := by
    have hd1 : Disjoint CG CE := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [CG, CE, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (CG ∪ CE) CL := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [CG, CE, CL, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hu : CG ∪ CE ∪ CL = good := by
      ext t
      simp only [CG, CE, CL, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy (g3 ((t.1 : ℝ) / D) ((t.2.1 : ℝ) / D) ((t.2.2 : ℝ) / D)) 0 with
          hlt | heq | hgt
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl (Or.inr ⟨h, heq⟩)
        · exact Or.inl (Or.inl ⟨h, hgt⟩)
    rw [← hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Count bad cubes in `grid \ good`
  set badShell : Finset (ℕ × ℕ × ℕ) := grid.filter fun t =>
    t.1 = 0 ∨ t.1 = D - 1 ∨ t.2.1 = 0 ∨ t.2.1 = D - 1 ∨ t.2.2 = 0 ∨ t.2.2 = D - 1
  set badA : ℤ → Finset (ℕ × ℕ × ℕ) := fun m => grid.filter fun t =>
    (m : ℝ) * D + Real.sqrt 3 * t.1 - 1 ≤ (t.2.2 : ℝ) ∧
    (t.2.2 : ℝ) ≤ (m : ℝ) * D + Real.sqrt 3 * t.1 + 2
  set badB : ℤ → Finset (ℕ × ℕ × ℕ) := fun m => grid.filter fun t =>
    (m : ℝ) * D + Real.sqrt 2 * t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧
    (t.2.2 : ℝ) ≤ (m : ℝ) * D + Real.sqrt 2 * t.2.1 + 2
  have hbad_sub : grid \ good ⊆ badShell ∪ badA (-1) ∪ badA 0 ∪ badB (-1) ∪ badB 0 := by
    intro t ht
    simp only [Finset.mem_sdiff, good, Finset.mem_filter] at ht
    rcases ht with ⟨htg, hnot⟩
    have htg' := htg
    simp only [grid, Finset.mem_product, Finset.mem_range] at htg'
    by_cases hsh : t.1 = 0 ∨ t.1 = D - 1 ∨ t.2.1 = 0 ∨ t.2.1 = D - 1 ∨ t.2.2 = 0 ∨ t.2.2 = D - 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htg, hsh⟩))))
    · have hint : 1 ≤ t.1 ∧ t.1 + 2 ≤ D ∧ 1 ≤ t.2.1 ∧ t.2.1 + 2 ≤ D ∧ 1 ≤ t.2.2 ∧ t.2.2 + 2 ≤ D := by
        omega
      by_cases hA1 : ((-1 : ℤ) : ℝ) * D + Real.sqrt 3 * t.1 - 1 ≤ (t.2.2 : ℝ) ∧
          (t.2.2 : ℝ) ≤ ((-1 : ℤ) : ℝ) * D + Real.sqrt 3 * t.1 + 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, hA1⟩))))
      · by_cases hA0 : ((0 : ℤ) : ℝ) * D + Real.sqrt 3 * t.1 - 1 ≤ (t.2.2 : ℝ) ∧
            (t.2.2 : ℝ) ≤ ((0 : ℤ) : ℝ) * D + Real.sqrt 3 * t.1 + 2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, hA0⟩)))
        · by_cases hB1 : ((-1 : ℤ) : ℝ) * D + Real.sqrt 2 * t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧
              (t.2.2 : ℝ) ≤ ((-1 : ℤ) : ℝ) * D + Real.sqrt 2 * t.2.1 + 2
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, hB1⟩))
          · by_cases hB0 : ((0 : ℤ) : ℝ) * D + Real.sqrt 2 * t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧
                (t.2.2 : ℝ) ≤ ((0 : ℤ) : ℝ) * D + Real.sqrt 2 * t.2.1 + 2
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, hB0⟩)
            · exfalso; apply hnot
              refine ⟨htg, hint.1, hint.2.1, hint.2.2.1, hint.2.2.2.1, hint.2.2.2.2.1,
                hint.2.2.2.2.2, ?_, ?_⟩
              · intro m hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> assumption
              · intro m hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> assumption
  have hshell_card : badShell.card ≤ 6 * D ^ 2 := by
    have hsub : badShell ⊆
        (({0, D - 1} : Finset ℕ) ×ˢ (Finset.range D ×ˢ Finset.range D)) ∪
        (Finset.range D ×ˢ (({0, D - 1} : Finset ℕ) ×ˢ Finset.range D)) ∪
        (Finset.range D ×ˢ (Finset.range D ×ˢ ({0, D - 1} : Finset ℕ))) := by
      intro t ht
      simp only [badShell, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_range]
      rcases ht with ⟨⟨h1, h2, h3⟩, h | h | h | h | h | h⟩
      · exact Or.inl (Or.inl ⟨Or.inl h, h2, h3⟩)
      · exact Or.inl (Or.inl ⟨Or.inr h, h2, h3⟩)
      · exact Or.inl (Or.inr ⟨h1, Or.inl h, h3⟩)
      · exact Or.inl (Or.inr ⟨h1, Or.inr h, h3⟩)
      · exact Or.inr ⟨h1, h2, Or.inl h⟩
      · exact Or.inr ⟨h1, h2, Or.inr h⟩
    have h2 : ({0, D - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    calc badShell.card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ (({0, D - 1} : Finset ℕ) ×ˢ (Finset.range D ×ˢ Finset.range D)).card +
          (Finset.range D ×ˢ (({0, D - 1} : Finset ℕ) ×ˢ Finset.range D)).card +
          (Finset.range D ×ˢ (Finset.range D ×ˢ ({0, D - 1} : Finset ℕ))).card := by
            calc _ ≤ _ + _ := Finset.card_union_le _ _
              _ ≤ _ + _ + _ := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 2 * (D * D) + D * (2 * D) + D * (D * 2) := by
            simp only [Finset.card_product, Finset.card_range]
            gcongr
      _ = 6 * D ^ 2 := by ring
  have hbad_fiber : ∀ (f : ℕ → ℕ → ℝ),
      (grid.filter fun t => f t.1 t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ f t.1 t.2.1 + 2).card ≤
        4 * D ^ 2 := by
    intro fn
    have hcard : (grid.filter fun t =>
        fn t.1 t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ fn t.1 t.2.1 + 2).card =
        ∑ p ∈ Finset.range D ×ˢ Finset.range D,
          ((Finset.range D).filter fun l : ℕ =>
            fn p.1 p.2 - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ fn p.1 p.2 + 2).card := by
      have hbi : grid.filter (fun t =>
          fn t.1 t.2.1 - 1 ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ fn t.1 t.2.1 + 2) =
          (Finset.range D ×ˢ Finset.range D).biUnion (fun p =>
            ((Finset.range D).filter fun l : ℕ =>
              fn p.1 p.2 - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ fn p.1 p.2 + 2).map
              ⟨fun l : ℕ => (p.1, p.2, l), fun l₁ l₂ h => by simpa using h⟩) := by
        ext ⟨i, j, l⟩
        simp only [grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨hi, hj, hl⟩, hf⟩
          exact ⟨(i, j), ⟨hi, hj⟩, l, ⟨hl, hf⟩, rfl⟩
        · rintro ⟨⟨i', j'⟩, ⟨hi, hj⟩, l', ⟨hl, hf⟩, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨hi, hj, hl⟩, hf⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => Finset.card_map _
      · intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ht1 ht2
        rcases ht1 with ⟨l₁, _, rfl⟩
        rcases ht2 with ⟨l₂, _, heq⟩
        apply hne
        ext
        · exact (Prod.mk.inj heq).1.symm
        · exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    rw [hcard]
    calc ∑ p ∈ Finset.range D ×ˢ Finset.range D,
            ((Finset.range D).filter fun l : ℕ =>
              fn p.1 p.2 - 1 ≤ (l : ℝ) ∧ (l : ℝ) ≤ fn p.1 p.2 + 2).card
        ≤ ∑ _p ∈ Finset.range D ×ˢ Finset.range D, 4 :=
          Finset.sum_le_sum fun p _ => count_nat_in_interval D (fn p.1 p.2)
      _ = 4 * D ^ 2 := by
          simp only [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
          ring
  have hA1_card : (badA (-1)).card ≤ 4 * D ^ 2 :=
    hbad_fiber (fun i _ => ((-1 : ℤ) : ℝ) * D + Real.sqrt 3 * i)
  have hA0_card : (badA 0).card ≤ 4 * D ^ 2 :=
    hbad_fiber (fun i _ => ((0 : ℤ) : ℝ) * D + Real.sqrt 3 * i)
  have hB1_card : (badB (-1)).card ≤ 4 * D ^ 2 :=
    hbad_fiber (fun _ j => ((-1 : ℤ) : ℝ) * D + Real.sqrt 2 * j)
  have hB0_card : (badB 0).card ≤ 4 * D ^ 2 :=
    hbad_fiber (fun _ j => ((0 : ℤ) : ℝ) * D + Real.sqrt 2 * j)
  have hsdiff_card : (grid \ good).card ≤ 22 * D ^ 2 := by
    calc (grid \ good).card
        ≤ (badShell ∪ badA (-1) ∪ badA 0 ∪ badB (-1) ∪ badB 0).card := Finset.card_le_card hbad_sub
      _ ≤ badShell.card + (badA (-1)).card + (badA 0).card + (badB (-1)).card + (badB 0).card := by
          calc _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ _ + _ + _ := by gcongr; exact Finset.card_union_le _ _
            _ ≤ _ + _ + _ + _ := by gcongr; exact Finset.card_union_le _ _
            _ ≤ _ + _ + _ + _ + _ := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 22 * D ^ 2 := by omega
  have hgood_card : D ^ 3 ≤ good.card + 22 * D ^ 2 := by
    have hsub : good ⊆ grid := fun t ht => by
      simp only [good, Finset.mem_filter] at ht
      exact ht.1
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [hgrid_card] at this
    omega
  refine ⟨CG, CE, CL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have htg := (Finset.mem_filter.mp ht).1
    simp only [good, Finset.mem_filter] at htg
    exact ⟨htg.2.1, htg.2.2.1, htg.2.2.2.1, htg.2.2.2.2.1, htg.2.2.2.2.2.1, htg.2.2.2.2.2.2.1⟩
  · intro t ht
    have htg := (Finset.mem_filter.mp ht).1
    simp only [good, Finset.mem_filter] at htg
    exact ⟨htg.2.1, htg.2.2.1, htg.2.2.2.1, htg.2.2.2.2.1, htg.2.2.2.2.2.1, htg.2.2.2.2.2.2.1⟩
  · intro t ht
    have htg := (Finset.mem_filter.mp ht).1
    simp only [good, Finset.mem_filter] at htg
    exact ⟨htg.2.1, htg.2.2.1, htg.2.2.2.1, htg.2.2.2.2.1, htg.2.2.2.2.2.1, htg.2.2.2.2.2.2.1⟩
  · intro t ht x y z hxyz
    rw [hconst t (Finset.mem_filter.mp ht).1 x y z hxyz]
    exact (Finset.mem_filter.mp ht).2
  · intro t ht x y z hxyz
    rw [hconst t (Finset.mem_filter.mp ht).1 x y z hxyz]
    exact (Finset.mem_filter.mp ht).2
  · intro t ht x y z hxyz
    rw [hconst t (Finset.mem_filter.mp ht).1 x y z hxyz]
    exact (Finset.mem_filter.mp ht).2
  · have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hgc : (D : ℝ) ^ 3 ≤ (CG.card : ℝ) + (CE.card : ℝ) + (CL.card : ℝ) + 22 * (D : ℝ) ^ 2 := by
      have : D ^ 3 ≤ CG.card + CE.card + CL.card + 22 * D ^ 2 := by omega
      exact_mod_cast this
    have hD3pos : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
    rw [show (CG.card : ℝ) / (D : ℝ) ^ 3 + (CE.card : ℝ) / (D : ℝ) ^ 3 +
          (CL.card : ℝ) / (D : ℝ) ^ 3 =
          ((CG.card : ℝ) + (CE.card : ℝ) + (CL.card : ℝ)) / (D : ℝ) ^ 3 by ring]
    rw [le_div_iff₀ hD3pos]
    have : (1 - 22 / (D : ℝ)) * (D : ℝ) ^ 3 = (D : ℝ) ^ 3 - 22 * (D : ℝ) ^ 2 := by
      field_simp [hDpos.ne']
    linarith

private lemma dens_converge :
    ∃ pG pE pL : ℝ,
      Tendsto (@dens PG (Classical.decPred _)) atTop (nhds pG) ∧
      Tendsto (@dens PE (Classical.decPred _)) atTop (nhds pE) ∧
      Tendsto (@dens PL (Classical.decPred _)) atTop (nhds pL) ∧
      pG + pE + pL = 1 := by
  classical
  have hPG_R : ∀ k, 1 ≤ k → (PG k ↔ 0 < g3 (u k) (v k) (w k)) := by
    intro k hk; simp [PG, f_eq_g3, show 0 < k by omega]
  have hPE_R : ∀ k, 1 ≤ k → (PE k ↔ g3 (u k) (v k) (w k) = 0) := by
    intro k hk; simp [PE, f_eq_g3, show 0 < k by omega]
  have hPL_R : ∀ k, 1 ≤ k → (PL k ↔ g3 (u k) (v k) (w k) < 0) := by
    intro k hk; simp [PL, f_eq_g3, show 0 < k by omega]
  have hcauchy_aux : ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ m n, N₀ ≤ m → N₀ ≤ n →
      |@dens PG (Classical.decPred _) m - @dens PG (Classical.decPred _) n| < ε ∧
      |@dens PE (Classical.decPred _) m - @dens PE (Classical.decPred _) n| < ε ∧
      |@dens PL (Classical.decPred _) m - @dens PL (Classical.decPred _) n| < ε := by
    intro ε hε
    obtain ⟨D, hDε⟩ := exists_nat_gt (66 / ε)
    set D' := max D 4
    have hD4 : 4 ≤ D' := le_max_right _ _
    have hD'pos : (0 : ℝ) < D' := Nat.cast_pos.mpr (by omega)
    have h22 : 22 / (D' : ℝ) < ε / 3 := by
      have hDlt : 66 / ε < (D' : ℝ) := lt_of_lt_of_le hDε (by exact_mod_cast le_max_left D 4)
      have : 66 < (D' : ℝ) * ε := (div_lt_iff₀ hε).mp hDlt
      rw [div_lt_iff₀ hD'pos]
      linarith
    obtain ⟨CG, CE, CL, hGint, hEint, hLint, hGsub, hEsub, hLsub, hsum⟩ :=
      exists_good_cubes D' hD4
    have hevG := dens_ge_of_interior_cubes D' hD4 PG (fun x y z => 0 < g3 x y z)
      hPG_R CG hGint hGsub (by linarith : 0 < ε / 6)
    have hevE := dens_ge_of_interior_cubes D' hD4 PE (fun x y z => g3 x y z = 0)
      hPE_R CE hEint hEsub (by linarith : 0 < ε / 6)
    have hevL := dens_ge_of_interior_cubes D' hD4 PL (fun x y z => g3 x y z < 0)
      hPL_R CL hLint hLsub (by linarith : 0 < ε / 6)
    have hall : ∀ᶠ N : ℕ in atTop,
        (CG.card : ℝ) / (D' : ℝ) ^ 3 - ε / 6 ≤ @dens PG (Classical.decPred _) N ∧
        (CE.card : ℝ) / (D' : ℝ) ^ 3 - ε / 6 ≤ @dens PE (Classical.decPred _) N ∧
        (CL.card : ℝ) / (D' : ℝ) ^ 3 - ε / 6 ≤ @dens PL (Classical.decPred _) N ∧
        1 ≤ N := by
      filter_upwards [hevG, hevE, hevL, eventually_ge_atTop 1] with N h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [eventually_atTop] at hall
    obtain ⟨N₀, hN₀⟩ := hall
    refine ⟨N₀, fun m n hm hn => ?_⟩
    obtain ⟨hGm, hEm, hLm, hm1⟩ := hN₀ m hm
    obtain ⟨hGn, hEn, hLn, hn1⟩ := hN₀ n hn
    have hpm := dens_partition m hm1
    have hpn := dens_partition n hn1
    refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> linarith)
  have hcG : CauchySeq (@dens PG (Classical.decPred _)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_aux ε hε
    exact ⟨N₀, fun m hm n hn => by rw [Real.dist_eq]; exact (hN₀ m n hm hn).1⟩
  have hcE : CauchySeq (@dens PE (Classical.decPred _)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_aux ε hε
    exact ⟨N₀, fun m hm n hn => by rw [Real.dist_eq]; exact (hN₀ m n hm hn).2.1⟩
  have hcL : CauchySeq (@dens PL (Classical.decPred _)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_aux ε hε
    exact ⟨N₀, fun m hm n hn => by rw [Real.dist_eq]; exact (hN₀ m n hm hn).2.2⟩
  obtain ⟨pG, hpG⟩ := cauchySeq_tendsto_of_complete hcG
  obtain ⟨pE, hpE⟩ := cauchySeq_tendsto_of_complete hcE
  obtain ⟨pL, hpL⟩ := cauchySeq_tendsto_of_complete hcL
  have hsum_lim : Tendsto (fun N => @dens PG (Classical.decPred _) N +
      @dens PE (Classical.decPred _) N + @dens PL (Classical.decPred _) N)
      atTop (nhds (pG + pE + pL)) := (hpG.add hpE).add hpL
  have hsum_one : Tendsto (fun N => @dens PG (Classical.decPred _) N +
      @dens PE (Classical.decPred _) N + @dens PL (Classical.decPred _) N)
      atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (dens_partition N hN).symm
  exact ⟨pG, pE, pL, hpG, hpE, hpL, tendsto_nhds_unique hsum_lim hsum_one⟩

/-! ### Section 7: Strict positivity of `pG, pE, pL` -/

private lemma sqrt2_bounds : (1.41 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.42 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt3_bounds : (1.73 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1.74 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma limit_pos_of_box {P : ℕ → Prop} {p : ℝ}
    (hp : Tendsto (@dens P (Classical.decPred _)) atTop (nhds p))
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (ha₃ : 0 < a₃) (hab₃ : a₃ < b₃) (hb₃ : b₃ < 1)
    (hsub : ∀ k : ℕ, 1 ≤ k →
      u k ∈ Set.Ico a₁ b₁ → v k ∈ Set.Ico a₂ b₂ → w k ∈ Set.Ico a₃ b₃ → P k) :
    0 < p := by
  classical
  set vol : ℝ := (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)
  have hvol : 0 < vol := by positivity
  have hbox := box_lower_density ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ (half_pos hvol)
  have hge : ∀ᶠ N : ℕ in atTop, vol / 2 ≤ @dens P (Classical.decPred _) N := by
    filter_upwards [hbox, eventually_ge_atTop 1] with N hN hN1
    have hcard : ((Finset.Icc 1 N).filter (fun k =>
        u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃)).card ≤
        ((Finset.Icc 1 N).filter P).card := by
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hsub k hk.1.1 hk.2.1 hk.2.2.1 hk.2.2.2⟩
    unfold dens
    have hle : (((Finset.Icc 1 N).filter (fun k =>
        u k ∈ Set.Ico a₁ b₁ ∧ v k ∈ Set.Ico a₂ b₂ ∧ w k ∈ Set.Ico a₃ b₃)).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) := by gcongr
    linarith
  have hp_ge : vol / 2 ≤ p := ge_of_tendsto hp hge
  linarith

private lemma pG_pos {pG : ℝ} (hpG : Tendsto (@dens PG (Classical.decPred _)) atTop (nhds pG)) :
    0 < pG := by
  refine limit_pos_of_box hpG (a₁ := 0.1) (b₁ := 0.2) (a₂ := 0.7) (b₂ := 0.8) (a₃ := 0.5) (b₃ := 0.6)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k hk hu hv hw
  refine ⟨by omega, ?_⟩
  rw [f_eq_g3]
  unfold g3
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hf1 : ⌊w k - Real.sqrt 3 * u k⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith [hu.1, hu.2, hw.1, hw.2],
      by push_cast; nlinarith [hu.1, hu.2, hw.1, hw.2]⟩
  have hf2 : ⌊w k - Real.sqrt 2 * v k⌋ = -1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2],
      by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2]⟩
  omega

private lemma pE_pos {pE : ℝ} (hpE : Tendsto (@dens PE (Classical.decPred _)) atTop (nhds pE)) :
    0 < pE := by
  refine limit_pos_of_box hpE (a₁ := 0.1) (b₁ := 0.2) (a₂ := 0.1) (b₂ := 0.2) (a₃ := 0.5) (b₃ := 0.6)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k hk hu hv hw
  refine ⟨by omega, ?_⟩
  rw [f_eq_g3]
  unfold g3
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hf1 : ⌊w k - Real.sqrt 3 * u k⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith [hu.1, hu.2, hw.1, hw.2],
      by push_cast; nlinarith [hu.1, hu.2, hw.1, hw.2]⟩
  have hf2 : ⌊w k - Real.sqrt 2 * v k⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2],
      by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2]⟩
  omega

private lemma pL_pos {pL : ℝ} (hpL : Tendsto (@dens PL (Classical.decPred _)) atTop (nhds pL)) :
    0 < pL := by
  refine limit_pos_of_box hpL (a₁ := 0.7) (b₁ := 0.8) (a₂ := 0.1) (b₂ := 0.2) (a₃ := 0.5) (b₃ := 0.6)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k hk hu hv hw
  refine ⟨by omega, ?_⟩
  rw [f_eq_g3]
  unfold g3
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hf1 : ⌊w k - Real.sqrt 3 * u k⌋ ≤ -1 := by
    have : w k - Real.sqrt 3 * u k < (0 : ℤ) := by
      push_cast; nlinarith [hu.1, hu.2, hw.1, hw.2]
    have := Int.floor_lt.mpr this
    omega
  have hf2 : ⌊w k - Real.sqrt 2 * v k⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2],
      by push_cast; nlinarith [hv.1, hv.2, hw.1, hw.2]⟩
  omega

/-! ### Section 8: Converting positive asymptotic density to `Nat.nth P (n - 1) / n → 1 / p` -/

private lemma nth_div_tendsto_of_dens {P : ℕ → Prop} {p : ℝ}
    (hP0 : ∀ k, P k → 0 < k) (hp_pos : 0 < p)
    (hdens : Tendsto (@dens P (Classical.decPred _)) atTop (nhds p)) :
    Tendsto (fun n : ℕ => (Nat.nth P (n - 1) : ℝ) / (n : ℝ)) atTop (nhds (1 / p)) := by
  classical
  have hinf : (Set.ofPred P).Infinite := by
    intro hfin
    set M := hfin.toFinset.card
    have hle : ∀ N : ℕ, @dens P (Classical.decPred _) N ≤ (M : ℝ) / (N : ℝ) := by
      intro N
      unfold dens
      have hsub : (Finset.Icc 1 N).filter P ⊆ hfin.toFinset := by
        intro k hk
        rw [Set.Finite.mem_toFinset]
        exact (Finset.mem_filter.mp hk).2
      have hc : ((Finset.Icc 1 N).filter P).card ≤ M := Finset.card_le_card hsub
      gcongr
    have hlim0 : Tendsto (fun N : ℕ => (M : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hp0 : p ≤ 0 := le_of_tendsto_of_tendsto hdens hlim0 (Filter.Eventually.of_forall hle)
    linarith
  have hmono : StrictMono (Nat.nth P) := Nat.nth_strictMono hinf
  have hnth_atTop : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop :=
    hmono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have hcomp : Tendsto (fun n : ℕ => @dens P (Classical.decPred _) (Nat.nth P (n - 1)))
      atTop (nhds p) := hdens.comp hnth_atTop
  have hcount_eq : ∀ N : ℕ, ((Finset.Icc 1 N).filter P).card = Nat.count P (N + 1) := by
    intro N
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hP0 k hp, by omega⟩, hp⟩
  have hinv : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth P (n - 1) : ℝ)) atTop (nhds p) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold dens
    rw [hcount_eq]
    have hmem : P (Nat.nth P (n - 1)) := Nat.nth_mem_of_infinite hinf (n - 1)
    rw [Nat.count_succ, if_pos hmem, Nat.count_nth_of_infinite hinf (n - 1),
      Nat.sub_add_cancel hn]
  have hrecip := hinv.inv₀ hp_pos.ne'
  rw [one_div]
  refine hrecip.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [inv_div]

end OMA_A259724_Proof

open OMA_A259724_Proof OMA.S_oeis_a259724 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259724.main := by
  obtain ⟨pG, pE, pL, hpG, hpE, hpL, hsum⟩ := dens_converge
  have hpG_pos := pG_pos hpG
  have hpE_pos := pE_pos hpE
  have hpL_pos := pL_pos hpL
  refine ⟨1 / pG, 1 / pE, 1 / pL, ?_, ?_, ?_, ?_⟩
  · exact nth_div_tendsto_of_dens (fun k h => h.1) hpG_pos hpG
  · exact nth_div_tendsto_of_dens (fun k h => h.1) hpE_pos hpE
  · exact nth_div_tendsto_of_dens (fun k h => h.1) hpL_pos hpL
  · simp only [one_div, inv_inv]
    exact hsum
