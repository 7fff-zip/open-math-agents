import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1
import Mathlib

/-!
# de Branges's Theorem (The Bieberbach Conjecture)

Formal proof of `OMA.R_GoodmanConjecture_goodman_conjecture_R1.H1`: every normalized univalent
(1-valent) holomorphic function `f` on the open unit disk satisfies
`‖GoodmanConjecture.coeff f n‖ ≤ n * ‖GoodmanConjecture.coeff f 1‖` for all `n > 1`.

## Proof Overview

1. **Algebraic and Special-Function Core**: Second Lebedev-Milin inequality, Milin-to-Bieberbach
   reduction, Ekhad-Zeilberger Fact 1, Fischer inner product harmonic decomposition on `S²` giving
   `legendreP_fourier_nonneg`, and Weinstein's generating function identity proving
   `lambdaCoeff_nonneg` and exact telescoping differential relations for `sigmaCoeff`.
2. **Homological Complex Analysis**: Dixon's homological Cauchy theorem on open domains with
   connected unbounded complement, holomorphic primitives/logarithms/square roots, Borsuk's
   separation theorem, Montel's theorem, Hurwitz's theorem via the Maximum Modulus Principle, and
   the homological Riemann Mapping Theorem.
3. **Univalent Function Theory and Discrete Loewner Chains**: Class S normalization, non-sharp
   Area bound `‖a₂‖ ≤ 5`, Koebe distortion bounds, and conformal-radius Loewner chain embedding
   `exists_loewner_chain` via exterior Riemann maps.
4. **Discrete Telescoping Proof of Milin's Inequality**: Schwarz-Harnack estimate for Caratheodory
   generators, one-step Loewner Taylor approximation and monotone functional bound, yielding
   Milin's inequality for dilations and Bieberbach's conjecture in the limit `r → 1⁻`.

-- Credit: @carterleffen
-/
open Complex Metric Set Filter Topology Finset BigOperators MeasureTheory Matrix
open scoped Real InnerProductSpace

namespace Bieberbach

private abbrev DOn (f : ℂ → ℂ) (s : Set ℂ) : Prop := DifferentiableOn ℂ f s
private lemma nR (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [norm_real, Real.norm_eq_abs]
private lemma mb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ ball 0 r ↔ ‖z‖ < r := mem_ball_zero_iff
private lemma mcb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ closedBall 0 r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff
private lemma dOnC {s : Set ℂ} (c : ℂ) : DOn (fun _ ↦ c) s := differentiableOn_const c
private lemma dOnI {s : Set ℂ} : DOn id s := differentiableOn_id
private lemma cOnC {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set α} {c : β} : ContinuousOn (fun _ ↦ c) s := continuousOn_const
private lemma fmr {n m : ℕ} : m ∈ Finset.range n ↔ m < n := Finset.mem_range
private lemma fmi {α : Type*} [Preorder α] [LocallyFiniteOrder α] {a b x : α} : x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b := Finset.mem_Icc
private lemma csb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r < R) : closedBall x r ⊆ ball x R := closedBall_subset_ball h
private lemma bsb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r ≤ R) : ball x r ⊆ ball x R := ball_subset_ball h
private lemma bscb {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : ball x r ⊆ closedBall x r := ball_subset_closedBall
private lemma mll {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c : α} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma nnn {α : Type*} [SeminormedAddCommGroup α] (a : α) : 0 ≤ ‖a‖ := norm_nonneg a
private lemma aop {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma aonn {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma iob {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : IsOpen (ball x r) := isOpen_ball
private lemma mbs {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} (h : 0 < r) : x ∈ ball x r := mem_ball_self h
private lemma sez {α : Type*} [AddGroup α] {a b : α} : a - b = 0 ↔ a = b := sub_eq_zero
private lemma zlt1 {α : Type*} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)] : (0 : α) < 1 := zero_lt_one
private lemma zle1 {α : Type*} [Zero α] [One α] [LE α] [ZeroLEOneClass α] : (0 : α) ≤ 1 := zero_le_one
private lemma lml {α : Type*} [LinearOrder α] (a b : α) : a ≤ max a b := le_max_left a b
private lemma lmr {α : Type*} [LinearOrder α] (a b : α) : b ≤ max a b := le_max_right a b
private lemma neom (x : ℝ) : ‖exp ((x : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I x
private lemma arln (z : ℂ) : |z.re| ≤ ‖z‖ := abs_re_le_norm z

noncomputable abbrev tc (f : ℂ → ℂ) (n : ℕ) : ℂ := GoodmanConjecture.coeff f n

lemma tcoeff_def (f : ℂ → ℂ) (n : ℕ) :
 tc f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := rfl

lemma tcoeff_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by simp [tcoeff_def]

lemma tcoeff_one (f : ℂ → ℂ) : tc f 1 = deriv f 0 := by simp [tcoeff_def]

lemma tcoeff_eq_circleIntegral {f : ℂ → ℂ} {R : ℝ}
 (hf : DOn f (ball 0 R)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) (n : ℕ) :
 tc f n = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z := by
 have hdiff : DiffContOnCl ℂ f (ball 0 r) := (hf.mono (csb hrR)).diffContOnCl_ball subset_rfl; have h1 := hdiff.circleIntegral_one_div_sub_center_pow_smul hr0 n
 simp only [sub_zero, one_div, smul_eq_mul] at h1; rw [tcoeff_def, h1]
 have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
 field_simp [h2piI]

lemma norm_tcoeff_le_of_norm_le {f : ℂ → ℂ} {R r M : ℝ} (hr0 : 0 < r) (hrR : r < R)
 (hf : DOn f (ball 0 R))
 (hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
 ‖tc f n‖ ≤ M / r ^ n := by
 rw [tcoeff_eq_circleIntegral hf hr0 hrR n, norm_mul, norm_inv]
 have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [aop Real.pi_pos]
 rw [h2pi]
 have hle : ∀ z ∈ sphere (0 : ℂ) r, ‖(z ^ (n + 1))⁻¹ * f z‖ ≤ M / r ^ (n + 1) := by
  intro z hz; have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz; rw [norm_mul, norm_inv, norm_pow, hzn, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (hbound z hz) (pow_nonneg hr0.le _)
 have hint := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hle
 calc (2 * π)⁻¹ * ‖∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z‖
     ≤ (2 * π)⁻¹ * (2 * π * r * (M / r ^ (n + 1))) := by
       gcongr
   _ = M / r ^ n := by
       have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
       have hrne : r ≠ 0 := hr0.ne'
       rw [pow_succ]
       field_simp [hpi, hrne]

lemma integral_cexp_int_mul_I (n : ℤ) :
 ∫ θ in (0 : ℝ)..(2 * π), exp ((n : ℂ) * (θ : ℂ) * I) =
  if n = 0 then (2 * π : ℂ) else 0 := by
 by_cases hn : n = 0
 · subst hn; simp
 · rw [if_neg hn]; have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero; have h1 := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * π) hc
   have h2 : (fun θ : ℝ ↦ exp ((n : ℂ) * (θ : ℂ) * I)) = (fun θ : ℝ ↦ exp (((n : ℂ) * I) * (θ : ℂ))) := by ext θ; congr 1; ring
   rw [h2, h1]
   have hexp : exp ((n : ℂ) * I * (2 * π : ℂ)) = 1 := by
    have : (n : ℂ) * I * (2 * π : ℂ) = (n : ℂ) * (2 * π * I) := by ring
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I n
   simp [hexp]

lemma tcoeff_eq_of_hasSum {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) {a : ℕ → ℂ}
 (ha : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
 tc f n = a n := by
 let r : ℝ := R / 4; let R' : ℝ := R / 2
 have hr0 : 0 < r := by positivity
 have hrR' : r < R' := by dsimp [r, R']; linarith
 have hR'R : R' < R := by dsimp [R']; linarith
 have hrR : r < R := hrR'.trans hR'R; have hR'0 : 0 < R' := hr0.trans hrR'
 have h6 : (R' : ℂ) ∈ ball (0 : ℂ) R := by rw [mb0, norm_real, Real.norm_of_nonneg hR'0.le]; exact hR'R
 have hsum_R' : Summable (fun m ↦ a m * (R' : ℂ) ^ m) := (ha (R' : ℂ) h6).summable
 have h7 : Tendsto (fun m ↦ ‖a m * (R' : ℂ) ^ m‖) atTop (𝓝 0) := by simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm
 obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, ‖a m‖ * R' ^ m ≤ C := by
  have hbdd : ∃ N, ∀ m ≥ N, ‖a m * (R' : ℂ) ^ m‖ ≤ 1 := by
   obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h7) 1 zlt1
   exact ⟨N, fun m hm ↦ by
    have h1 := hN m hm; rw [Real.dist_eq, sub_zero, aonn (nnn _)] at h1
    exact h1.le⟩
  obtain ⟨N, hN⟩ := hbdd; let M0 := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m ↦ ‖a m‖ * R' ^ m); refine ⟨max M0 1, fun m ↦ ?_⟩
  by_cases hm : m < N + 1
  · exact (le_sup' (fun j ↦ ‖a j‖ * R' ^ j) (fmr.mpr hm)).trans (lml _ _)
  · have h1 := hN m (by omega); rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR'0.le] at h1; exact h1.trans (lmr _ _)
 have hC0 : 0 ≤ C := (mul_nonneg (nnn _) (pow_nonneg hR'0.le 0)).trans (hC 0); rw [tcoeff_eq_circleIntegral hf hr0 hrR n]; rw [circleIntegral]
 have h3 : ∀ θ : ℝ, deriv (circleMap 0 r) θ = circleMap 0 r θ * I := fun θ ↦ by
  simp [deriv_circleMap]
 have hrewrite :
  (2 * π * I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), deriv (circleMap 0 r) θ • ((circleMap 0 r θ ^ (n + 1))⁻¹ * f (circleMap 0 r θ)) =
  (2 * π : ℂ)⁻¹ *
   ∫ θ in (0 : ℝ)..(2 * π),
    ((r : ℂ) ^ n)⁻¹ * exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * f (circleMap 0 r θ) := by
  have hcongr :
   ∀ θ : ℝ,
    deriv (circleMap 0 r) θ • ((circleMap 0 r θ ^ (n + 1))⁻¹ * f (circleMap 0 r θ)) =
    I * (((r : ℂ) ^ n)⁻¹ * exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * f (circleMap 0 r θ)) := by
   intro θ; rw [h3, smul_eq_mul, circleMap, zero_add]
   have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
   have hexp_ne : exp ((θ : ℂ) * I) ≠ 0 := exp_ne_zero _
   have h5 : (exp ((θ : ℂ) * I) ^ n)⁻¹ = exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) := by rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
   rw [pow_succ, mul_inv, mul_pow, mul_inv, ← h5]; field_simp [hne, hexp_ne]
  simp_rw [hcongr, intervalIntegral.integral_const_mul]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp [hI, h2pi]
 rw [hrewrite]
 let F : ℕ → ℝ → ℂ := fun m θ ↦
  ((r : ℂ) ^ n)⁻¹ * exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * (a m * (circleMap 0 r θ) ^ m)
 have h9 : ∀ θ : ℝ, HasSum (fun m ↦ F m θ)
  (((r : ℂ) ^ n)⁻¹ * exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * f (circleMap 0 r θ)) := by
  intro θ
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) R := by rw [mb0, norm_circleMap_zero, aop hr0]; exact hrR
  exact (ha _ hz).mul_left _
 have hbound : ∀ m : ℕ, ∀ θ : ℝ, ‖F m θ‖ ≤ (r ^ n)⁻¹ * C * (r / R') ^ m := by
  intro m θ; dsimp only [F]
  have hcm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, aop hr0]
  have hexp1 : ‖exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
   have : (-(n : ℤ) : ℂ) * (θ : ℂ) * I = ((-(n : ℤ) * θ : ℝ) : ℂ) * I := by push_cast; ring
   rw [this, neom]
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, hexp1, mul_one, norm_pow, hcm]; have ha_le : ‖a m‖ ≤ C / R' ^ m := (le_div_iff₀ (pow_pos hR'0 m)).mpr (hC m)
  calc (r ^ n)⁻¹ * (‖a m‖ * r ^ m)
      ≤ (r ^ n)⁻¹ * ((C / R' ^ m) * r ^ m) := by gcongr
    _ = (r ^ n)⁻¹ * C * (r / R') ^ m := by
        rw [div_pow r R' m, div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
 have h2 : Summable (fun m : ℕ ↦ (r ^ n)⁻¹ * C * (r / R') ^ m) := (summable_geometric_of_lt_one (div_nonneg hr0.le hR'0.le) ((div_lt_one hR'0).mpr hrR')).mul_left _
 have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
  (a := (0 : ℝ)) (b := 2 * π)
  (F := F) (bound := fun m _ ↦ (r ^ n)⁻¹ * C * (r / R') ^ m)
  (fun m ↦ (show Continuous (F m) by dsimp only [F, circleMap]; fun_prop).aestronglyMeasurable)
  (fun m ↦ ae_of_all _ fun θ _ ↦ hbound m θ)
  (ae_of_all _ fun _ _ ↦ h2)
  intervalIntegrable_const
  (ae_of_all _ fun θ _ ↦ h9 θ)
 have h8 : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * π), F m θ =
  if m = n then (2 * π : ℂ) * a n else 0 := by
  intro m
  have hpt : ∀ θ : ℝ, F m θ =
   (((r : ℂ) ^ n)⁻¹ * a m * (r : ℂ) ^ m) *
    exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * I) := by
   intro θ; dsimp only [F, circleMap]; rw [zero_add, mul_pow, ← exp_nat_mul]
   have he : exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * exp ((m : ℂ) * ((θ : ℂ) * I)) = exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * I) := by rw [← exp_add]; congr 1; push_cast; ring
   calc ((r : ℂ) ^ n)⁻¹ * exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) *
         (a m * ((r : ℂ) ^ m * exp ((m : ℂ) * ((θ : ℂ) * I))))
       = (((r : ℂ) ^ n)⁻¹ * a m * (r : ℂ) ^ m) *
           (exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * I) * exp ((m : ℂ) * ((θ : ℂ) * I))) := by ring
     _ = (((r : ℂ) ^ n)⁻¹ * a m * (r : ℂ) ^ m) *
           exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * I) := by rw [he]
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have h4 :
   ∫ θ in (0 : ℝ)..(2 * π), exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * I) =
   if (m : ℤ) - (n : ℤ) = 0 then (2 * π : ℂ) else 0 := by
   have hcast : ∀ θ : ℝ,
    exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * I) =
    exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := fun _ ↦ by
    push_cast; rfl
   simp_rw [hcast]
   exact integral_cexp_int_mul_I ((m : ℤ) - (n : ℤ))
  rw [h4]
  by_cases hmn : m = n
  · subst hmn
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp only [sub_self, ↓reduceIte]; field_simp [hrne]
  · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hne]
 have hsingle : HasSum (fun m ↦ ∫ θ in (0 : ℝ)..(2 * π), F m θ) ((2 * π : ℂ) * a n) := by
  simp_rw [h8]
  exact hasSum_ite_eq n ((2 * π : ℂ) * a n)
 rw [hswap.unique hsingle]
 have h2pi : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
 field_simp [h2pi]

lemma tcoeff_mul {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (hg : DOn g (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ f z * g z) n =
  ∑ k ∈ range (n + 1), tc f k * tc g (n - k) := by
 have hfa : AnalyticAt ℂ f 0 := (hf.analyticOnNhd iob) 0 (mbs hR); have hga : AnalyticAt ℂ g 0 := (hg.analyticOnNhd iob) 0 (mbs hR)
 have hfn : ContDiffAt ℂ n f 0 := hfa.contDiffAt.of_le le_top; have hgn : ContDiffAt ℂ n g 0 := hga.contDiffAt.of_le le_top
 change iteratedDeriv n (f * g) 0 / (n.factorial : ℂ) = _; rw [iteratedDeriv_mul hfn hgn, sum_div]; refine sum_congr rfl fun k hk ↦ ?_; have hkn : k ≤ n := Nat.lt_succ_iff.mp (fmr.mp hk); rw [tcoeff_def, tcoeff_def]
 have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
 have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
 have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - k)).ne'
 have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
 have hch0 : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
 rw [← hchoose]; field_simp [hch0, hk0, hnk0, hn0]

lemma tcoeff_deriv (f : ℂ → ℂ) (n : ℕ) :
 tc (deriv f) n = ((n + 1 : ℕ) : ℂ) * tc f (n + 1) := by
 rw [tcoeff_def, tcoeff_def, ← iteratedDeriv_succ', Nat.factorial_succ]; push_cast
 have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
 have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
 field_simp [h1, h2]

lemma tcoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
 tc f n = tc g n := by
 simp only [tcoeff_def, h.iteratedDeriv_eq n]

lemma tcoeff_add {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (hg : DOn g (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ f z + g z) n = tc f n + tc g n := by
 have hfn : ContDiffAt ℂ n f 0 := ((hf.analyticOnNhd iob) 0 (mbs hR)).contDiffAt.of_le le_top; have hgn : ContDiffAt ℂ n g 0 := ((hg.analyticOnNhd iob) 0 (mbs hR)).contDiffAt.of_le le_top
 rw [tcoeff_def, tcoeff_def, tcoeff_def, ← add_div]; congr 1; exact iteratedDeriv_fun_add hfn hgn

lemma tcoeff_sub {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (hg : DOn g (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ f z - g z) n = tc f n - tc g n := by
 have hfn : ContDiffAt ℂ n f 0 := ((hf.analyticOnNhd iob) 0 (mbs hR)).contDiffAt.of_le le_top; have hgn : ContDiffAt ℂ n g 0 := ((hg.analyticOnNhd iob) 0 (mbs hR)).contDiffAt.of_le le_top
 rw [tcoeff_def, tcoeff_def, tcoeff_def, ← sub_div]; congr 1; exact iteratedDeriv_fun_sub hfn hgn

lemma tcoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
 tc (fun z ↦ c * f z) n = c * tc f n := by
 rw [tcoeff_def, tcoeff_def, iteratedDeriv_const_mul_field, mul_div_assoc]

lemma tcoeff_id_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ z * f z) (n + 1) = tc f n := by
 change tc (fun z ↦ id z * f z) (n + 1) = tc f n; rw [tcoeff_mul hR dOnI hf (n + 1)]
 have hid : ∀ k, tc id k = if k = 1 then 1 else 0 := by
  intro k
  match k with
  | 0 => simp [tcoeff_zero]
  | 1 => simp [tcoeff_one]
  | k + 2 =>
   rw [tcoeff_def]
   have : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from by ext; simp,
     iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from by ext; simp]
    simp
   simp [this]
 rw [sum_eq_single 1]
 · simp [hid 1]
 · intro b _ hb; simp [hid b, hb]
 · intro h1; exact absurd (fmr.mpr (by omega)) h1

/-- The Second Lebedev-Milin Inequality (1965). - -/
theorem lebedev_milin_two (d α : ℕ → ℂ) (hd0 : d 0 = 1)
 (hrec : ∀ m : ℕ, 1 ≤ m → (m : ℂ) * d m = ∑ j ∈ Finset.Icc 1 m, (j : ℂ) * α j * d (m - j))
 (n : ℕ) (hn : 1 ≤ n) :
 ∑ k ∈ range n, ‖d k‖ ^ 2 ≤
  (n : ℝ) * Real.exp ((1 / (n : ℝ)) *
   ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) := by
 let S : ℕ → ℝ := fun m ↦ ∑ k ∈ range m, ‖d k‖ ^ 2; let B : ℕ → ℝ := fun m ↦ (1 / ((m : ℝ) ^ 2)) * ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) ^ 2) * ‖α j‖ ^ 2
 have hS_pos : ∀ m : ℕ, 1 ≤ m → 0 < S m := by
  intro m hm; have h0 : 0 ∈ range m := fmr.mpr hm
  calc (0 : ℝ) < ‖d 0‖ ^ 2 := by simp [hd0]
    _ ≤ S m := single_le_sum (f := fun k ↦ ‖d k‖ ^ 2) (fun k _ ↦ sq_nonneg _) h0
 have hstep : ∀ m : ℕ, 1 ≤ m →
  S (m + 1) / ((m + 1 : ℕ) : ℝ) ≤
   (S m / (m : ℝ)) * Real.exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by
  intro m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdm : ‖d m‖ ^ 2 ≤ B m * S m := by
   have h1 : (m : ℝ) ^ 2 * ‖d m‖ ^ 2 = ‖(m : ℂ) * d m‖ ^ 2 := by rw [norm_mul, norm_natCast, mul_pow]
   have h2 : ‖∑ j ∈ Finset.Icc 1 m, (j : ℂ) * α j * d (m - j)‖ ^ 2 ≤ (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * ‖α j‖ ^ 2) * (∑ j ∈ Finset.Icc 1 m, ‖d (m - j)‖ ^ 2) := by
    calc ‖∑ j ∈ Finset.Icc 1 m, (j : ℂ) * α j * d (m - j)‖ ^ 2
        ≤ (∑ j ∈ Finset.Icc 1 m, ‖(j : ℂ) * α j‖ * ‖d (m - j)‖) ^ 2 := by
          gcongr
          calc ‖∑ j ∈ Finset.Icc 1 m, (j : ℂ) * α j * d (m - j)‖
              ≤ ∑ j ∈ Finset.Icc 1 m, ‖(j : ℂ) * α j * d (m - j)‖ := norm_sum_le _ _
            _ = ∑ j ∈ Finset.Icc 1 m, ‖(j : ℂ) * α j‖ * ‖d (m - j)‖ := by
                refine sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ (∑ j ∈ Finset.Icc 1 m, ‖(j : ℂ) * α j‖ ^ 2) * (∑ j ∈ Finset.Icc 1 m, ‖d (m - j)‖ ^ 2) :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * ‖α j‖ ^ 2) * (∑ j ∈ Finset.Icc 1 m, ‖d (m - j)‖ ^ 2) := by
          congr 1
          refine sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_natCast, mul_pow]
   have h3 : ∑ j ∈ Finset.Icc 1 m, ‖d (m - j)‖ ^ 2 = S m := by
    refine sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [fmi] at hj; exact fmr.mpr (by omega)
    · intro j1 hj1 j2 hj2 h; rw [fmi] at hj1 hj2; omega
    · intro k hk; rw [fmr] at hk; exact ⟨m - k, fmi.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rfl
   rw [h3] at h2; rw [hrec m hm] at h1
   have h4 : (m : ℝ) ^ 2 * ‖d m‖ ^ 2 ≤ (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * ‖α j‖ ^ 2) * S m := by linarith
   dsimp only [B]; rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hmR)]; linarith
  have h10 : S (m + 1) = S m + ‖d m‖ ^ 2 := sum_range_succ _ m; have hSm_pos : 0 < S m := hS_pos m hm
  have hexp : 1 + ((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by linarith [Real.add_one_le_exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ))]
  calc S (m + 1) / ((m + 1 : ℕ) : ℝ)
      = (S m + ‖d m‖ ^ 2) / ((m + 1 : ℕ) : ℝ) := by rw [h10]
    _ ≤ (S m + B m * S m) / ((m + 1 : ℕ) : ℝ) := by gcongr
    _ = (S m / (m : ℝ)) * (1 + ((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hmR.ne', hm1R.ne']
        ring
    _ ≤ (S m / (m : ℝ)) * Real.exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by
        gcongr
 have htele : ∀ k : ℕ, 1 ≤ k → S k / (k : ℝ) ≤ Real.exp (∑ m ∈ Finset.Icc 1 (k - 1), ((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [S, hd0]
  | succ m hm ih =>
   have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
    ext x
    simp only [fmi, Finset.mem_insert]; omega
   have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp only [fmi]; omega
   rw [hIcc, sum_insert hnotmem, Real.exp_add, mul_comm (Real.exp _)]
   calc S (m + 1) / ((m + 1 : ℕ) : ℝ)
       ≤ (S m / (m : ℝ)) * Real.exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := hstep m hm
     _ ≤ Real.exp (∑ j ∈ Finset.Icc 1 (m - 1), ((j : ℝ) * B j - 1) / ((j + 1 : ℕ) : ℝ)) *
           Real.exp (((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ)) := by
         gcongr
 have hexp_eq :
  ∑ m ∈ Finset.Icc 1 (n - 1), ((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ) =
   (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ)) := by
  have hsplit :
   ∑ m ∈ Finset.Icc 1 (n - 1), ((m : ℝ) * B m - 1) / ((m + 1 : ℕ) : ℝ) =
    (∑ m ∈ Finset.Icc 1 (n - 1), (m : ℝ) * B m / ((m + 1 : ℕ) : ℝ)) -
    (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
   rw [← sum_sub_distrib]
   refine sum_congr rfl fun m _ ↦ by ring
  have h9 :
   ∑ m ∈ Finset.Icc 1 (n - 1), (m : ℝ) * B m / ((m + 1 : ℕ) : ℝ) =
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖α k‖ ^ 2) := by
   have h1 : ∀ m ∈ Finset.Icc 1 (n - 1),
    (m : ℝ) * B m / ((m + 1 : ℕ) : ℝ) =
     ∑ k ∈ Finset.Icc 1 m, (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by have := (fmi.mp hm).1; exact_mod_cast (by omega : m ≠ 0)
    have hm10 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [B]; rw [← mul_sum]; field_simp [hm0, hm10]
   rw [sum_congr rfl h1]
   have hswap :
    ∑ m ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc 1 m, (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) =
    ∑ k ∈ Finset.Icc 1 (n - 1),
     (∑ m ∈ Finset.Icc k (n - 1), (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)))) *
      ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) := by
    simp_rw [sum_mul]
    have hL :
     ∑ m ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc 1 m, (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) =
     ∑ m ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
      if k ≤ m then (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) else 0 := by
     refine sum_congr rfl fun m hm ↦ ?_
     rw [← sum_filter]; congr 1; ext k; simp only [mem_filter, fmi]; have := (fmi.mp hm).2; omega
    have hR :
     ∑ k ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc k (n - 1), (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) =
     ∑ k ∈ Finset.Icc 1 (n - 1), ∑ m ∈ Finset.Icc 1 (n - 1),
      if k ≤ m then (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) else 0 := by
     refine sum_congr rfl fun k hk ↦ ?_
     rw [← sum_filter]; congr 1; ext m; simp only [mem_filter, fmi]; have := (fmi.mp hk).1; omega
    rw [hL, hR, sum_comm]
   rw [hswap, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_; have hk1 : 1 ≤ k := (fmi.mp hk).1; have hkn : k ≤ n - 1 := (fmi.mp hk).2
   have h5 : ∀ b : ℕ, k ≤ b →
    ∑ m ∈ Finset.Icc k b, (1 : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
     1 / (k : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
    intro b hkb
    induction b, hkb using Nat.le_induction with
    | base =>
     simp only [Finset.Icc_self, sum_singleton]
     have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
     have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
     push_cast; field_simp [hk0, hk10]; ring
    | succ b hkb ih =>
     have hI : Finset.Icc k (b + 1) = insert (b + 1) (Finset.Icc k b) := by ext x; simp only [fmi, Finset.mem_insert]; omega
     have hnm : b + 1 ∉ Finset.Icc k b := by simp only [fmi]; omega
     rw [hI, sum_insert hnm, ih]
     have hb10 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
     have hb20 : ((b + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
     push_cast; field_simp [hb10, hb20]; ring
   have htel := h5 (n - 1) hkn
   have h8 : n - 1 + 1 = n := by omega
   rw [h8] at htel; rw [htel]
   have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
   have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
   have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega); rw [hcast]; field_simp [hk0, hn0]
  have h7 :
   ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) =
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * (1 / (k : ℝ)) := by
   have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
   have hrew :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * (1 / (k : ℝ)) =
     (∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (k : ℝ)) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [mul_sum]
    have : ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (n : ℝ)) * (((n - k : ℕ) : ℝ) * (1 / (k : ℝ))) = ∑ k ∈ Finset.Icc 1 (n - 1), ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (n : ℝ)) := by
     refine sum_congr rfl fun k hk ↦ ?_
     have hk1 : 1 ≤ k := (fmi.mp hk).1; have hkn : k ≤ n - 1 := (fmi.mp hk).2
     have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
     have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega); rw [hcast]; field_simp [hk0, hn0]
    rw [this, sum_sub_distrib, sum_const, Nat.card_Icc]; simp only [show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, mul_one_div]
   rw [hrew]
   have hshift : ∀ m : ℕ,
    ∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / ((x + 1 : ℕ) : ℝ) =
     (∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / (x : ℝ)) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
     have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp only [fmi, Finset.mem_insert]; omega
     have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [fmi]; omega
     rw [h1, sum_insert hnm, sum_insert hnm, ih]
     have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
     have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
     push_cast; field_simp [hm1, hm2]; ring
   have hs := hshift (n - 1)
   have h8 : n - 1 + 1 = n := by omega
   rwa [h8] at hs
  rw [hsplit, h9, h7, ← mul_sub, ← sum_sub_distrib]; congr 1
  refine sum_congr rfl fun k _ ↦ by ring
 have h6 := htele n hn; rw [hexp_eq] at h6
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 exact (div_le_iff₀ hnR).mp h6 |>.trans_eq (mul_comm _ _)

/-- Milin's inequality for `N = n - 1` implies the Bieberbach bound `‖tc f n‖ ≤ n`. - -/
theorem milin_implies_bieberbach {f L : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hL : DOn L (ball 0 R)) (hL0 : L 0 = 0)
 (hexp : ∀ z ∈ ball (0 : ℂ) R, f z = z * exp (L z))
 (n : ℕ) (hn : 1 ≤ n)
 (hmilin : 0 ≤ ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * (4 / (k : ℝ) - (k : ℝ) * ‖tc L k‖ ^ 2)) :
 ‖tc f n‖ ≤ (n : ℝ) := by
 let g : ℂ → ℂ := fun z ↦ exp ((1 / 2 : ℂ) * L z); have hg : DOn g (ball 0 R) := DifferentiableOn.cexp (hL.const_mul _)
 have hg_sq : ∀ z ∈ ball (0 : ℂ) R, z * (g z * g z) = f z := by intro z hz; rw [hexp z hz]; congr 1; simp only [g, ← exp_add]; congr 1; ring
 have hg0 : tc g 0 = 1 := by simp [tcoeff_zero, g, hL0]
 have h3 : ∀ z ∈ ball (0 : ℂ) R, deriv g z = ((1 / 2 : ℂ) * deriv L z) * g z := by
  intro z hz; have hLz : HasDerivAt L (deriv L z) z := (hL.differentiableAt (iob.mem_nhds hz)).hasDerivAt
  have hgz : HasDerivAt g (exp ((1 / 2 : ℂ) * L z) * ((1 / 2 : ℂ) * deriv L z)) z := (hLz.const_mul (1 / 2 : ℂ)).cexp; rw [hgz.deriv]; ring
 have hrec : ∀ m : ℕ, 1 ≤ m →
  (m : ℂ) * tc g m =
   ∑ j ∈ Finset.Icc 1 m, (j : ℂ) * ((1 / 2 : ℂ) * tc L j) * tc g (m - j) := by
  intro m hm; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; have h1 : tc (deriv g) m' = ((m' + 1 : ℕ) : ℂ) * tc g (m' + 1) := tcoeff_deriv g m'
  have h2 : tc (deriv g) m' = tc (fun z ↦ ((1 / 2 : ℂ) * deriv L z) * g z) m' := tcoeff_congr (Filter.eventually_of_mem (ball_mem_nhds 0 hR) h3) m'; rw [← h1, h2, tcoeff_mul hR ((hL.deriv iob).const_mul _) hg m']
  refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [fmr] at hk; exact fmi.mpr ⟨by omega, by omega⟩
  · intro k1 _ k2 _ h; omega
  · intro j hj; rw [fmi] at hj; exact ⟨j - 1, fmr.mpr (by omega), by omega⟩
  · intro k _; rw [tcoeff_const_mul, tcoeff_deriv L k]
    have hsub : m' + 1 - (k + 1) = m' - k := by omega
    rw [hsub]; ring
 have hLM := lebedev_milin_two (tc g) (fun j ↦ (1 / 2 : ℂ) * tc L j) hg0 hrec n hn
 have hexp_nonpos :
  (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1),
   ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖(1 / 2 : ℂ) * tc L k‖ ^ 2 - 1 / (k : ℝ)) ≤ 0 := by
  have hrewrite :
   ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖(1 / 2 : ℂ) * tc L k‖ ^ 2 - 1 / (k : ℝ)) =
   -(1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
    ((n - k : ℕ) : ℝ) * (4 / (k : ℝ) - (k : ℝ) * ‖tc L k‖ ^ 2) := by
   rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; rw [norm_mul]
   have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
   rw [hhalf]; ring
  rw [hrewrite]
  have hn_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  nlinarith
 have h5 : ∑ k ∈ range n, ‖tc g k‖ ^ 2 ≤ (n : ℝ) := by
  calc ∑ k ∈ range n, ‖tc g k‖ ^ 2
      ≤ (n : ℝ) * Real.exp ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((n - k : ℕ) : ℝ) * ((k : ℝ) * ‖(1 / 2 : ℂ) * tc L k‖ ^ 2 - 1 / (k : ℝ))) := hLM
    _ ≤ (n : ℝ) * Real.exp 0 := by gcongr
    _ = (n : ℝ) := by simp
 obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
 have h4 : tc f (m + 1) = ∑ k ∈ range (m + 1), tc g k * tc g (m - k) := by
  have h1 : tc f (m + 1) = tc (fun z ↦ z * (g z * g z)) (m + 1) := tcoeff_congr (Filter.eventually_of_mem (ball_mem_nhds 0 hR) fun z hz ↦ (hg_sq z hz).symm) (m + 1)
  rw [h1, tcoeff_id_mul hR (hg.fun_mul hg) m, tcoeff_mul hR hg hg m]
 rw [h4]
 have hcs : ‖∑ k ∈ range (m + 1), tc g k * tc g (m - k)‖ ≤ ∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2 := by
  have hrev : ∑ k ∈ range (m + 1), ‖tc g (m - k)‖ ^ 2 = ∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2 := by
   refine sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
   · intro k hk; rw [fmr] at hk ⊢; omega
   · intro k1 hk1 k2 hk2 h; rw [fmr] at hk1 hk2; omega
   · intro k hk; rw [fmr] at hk; exact ⟨m - k, fmr.mpr (by omega), by omega⟩
   · intro k _; rfl
  have hsq : (∑ k ∈ range (m + 1), ‖tc g k‖ * ‖tc g (m - k)‖) ^ 2 ≤ (∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2) ^ 2 := by
   calc (∑ k ∈ range (m + 1), ‖tc g k‖ * ‖tc g (m - k)‖) ^ 2
       ≤ (∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2) *
           (∑ k ∈ range (m + 1), ‖tc g (m - k)‖ ^ 2) :=
         sum_mul_sq_le_sq_mul_sq _ _ _
     _ = (∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2) ^ 2 := by rw [hrev, sq]
  have hle : ∑ k ∈ range (m + 1), ‖tc g k‖ * ‖tc g (m - k)‖ ≤
   ∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2 :=
   le_of_sq_le_sq hsq (sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ‖∑ k ∈ range (m + 1), tc g k * tc g (m - k)‖
      ≤ ∑ k ∈ range (m + 1), ‖tc g k * tc g (m - k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (m + 1), ‖tc g k‖ * ‖tc g (m - k)‖ := by
        refine sum_congr rfl fun k _ ↦ norm_mul _ _
    _ ≤ ∑ k ∈ range (m + 1), ‖tc g k‖ ^ 2 := hle
 exact hcs.trans h5

def ezQ (d : ℕ → ℂ) (k j : ℕ) : ℂ :=
 if j = 0 then 2 else if j < k then 2 * d j else if j = k then d k else 0

theorem ekhad_zeilberger_fact1 (c p : ℕ → ℂ) (hp0 : p 0 = 1) (k : ℕ) (hk : 1 ≤ k) :
 let d : ℕ → ℂ := fun j ↦ if j = 0 then 1 else (j : ℂ) * c j; let cp : ℕ → ℂ := fun j ↦ ∑ a ∈ range (j + 1), d a * p (j - a); let q : ℕ → ℂ := ezQ d k
 4 - ‖d k‖ ^ 2 + 2 * (((k : ℂ) * cp k) * star (c k)).re +
  4 * ∑ j ∈ Finset.Ico 1 k, (((j : ℂ) * cp j) * star (c j)).re =
  (∑ j ∈ range (k + 1), ‖q j‖ ^ 2) +
   ∑ m ∈ Finset.Icc 1 k, (p m * ∑ a ∈ range (k + 1 - m), q a * star (q (a + m))).re := by
 intro d cp q
 have hcd : ∀ j : ℕ, 1 ≤ j → ((j : ℂ) * cp j) * star (c j) = cp j * star (d j) := by
  intro j hj
  have hj0 : j ≠ 0 := by omega
  simp only [d, if_neg hj0, map_mul, star_def, conj_natCast]; ring
 have h2 : ∀ j : ℕ, 1 ≤ j → cp j = d j + ∑ m ∈ Finset.Icc 1 j, d (j - m) * p m := by
  intro j hj; dsimp only [cp]; rw [sum_range_succ, Nat.sub_self, hp0, mul_one, add_comm]; congr 1; refine sum_bij (fun a _ ↦ j - a) ?_ ?_ ?_ ?_
  · intro a ha; rw [fmr] at ha; exact fmi.mpr ⟨by omega, by omega⟩
  · intro a1 ha1 a2 ha2 h; rw [fmr] at ha1 ha2; omega
  · intro m hm; rw [fmi] at hm; exact ⟨j - m, fmr.mpr (by omega), by omega⟩
  · intro a ha; rw [fmr] at ha; rw [show j - (j - a) = a by omega]
 have h5 : ∑ j ∈ range (k + 1), ‖q j‖ ^ 2 = 4 + 4 * (∑ j ∈ Finset.Ico 1 k, ‖d j‖ ^ 2) + ‖d k‖ ^ 2 := by
  rw [sum_range_succ]
  have h3 : k - 1 + 1 = k := by omega
  conv_lhs => rw [← h3, sum_range_succ']
  have h0 : ‖q 0‖ ^ 2 = 4 := by simp [q, ezQ]; norm_num
  have hk_eq : ‖q k‖ ^ 2 = ‖d k‖ ^ 2 := by
   have hk0 : k ≠ 0 := by omega
   simp [q, ezQ, hk0]
  have hmid : ∑ x ∈ range (k - 1), ‖q (x + 1)‖ ^ 2 = 4 * ∑ j ∈ Finset.Ico 1 k, ‖d j‖ ^ 2 := by
   rw [mul_sum]; refine sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
   · intro x hx; rw [fmr] at hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
   · intro x1 _ x2 _ h; omega
   · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, fmr.mpr (by omega), by omega⟩
   · intro x hx; rw [fmr] at hx
     have hlt : x + 1 < k := by omega
     simp only [q, ezQ, Nat.succ_ne_zero, ↓reduceIte, hlt, norm_mul, mul_pow]; norm_num
  rw [h3, h0, hk_eq, hmid]; ring
 have h1 : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by intro z; rw [star_def, Complex.mul_conj', ← ofReal_pow, ofReal_re]
 have hLHS :
  4 - ‖d k‖ ^ 2 + 2 * (((k : ℂ) * cp k) * star (c k)).re + 4 * ∑ j ∈ Finset.Ico 1 k, (((j : ℂ) * cp j) * star (c j)).re =
  (4 + 4 * (∑ j ∈ Finset.Ico 1 k, ‖d j‖ ^ 2) + ‖d k‖ ^ 2) +
   (2 * ∑ m ∈ Finset.Icc 1 k, (p m * (d (k - m) * star (d k))).re +
    4 * ∑ j ∈ Finset.Ico 1 k, ∑ m ∈ Finset.Icc 1 j, (p m * (d (j - m) * star (d j))).re) := by
  rw [hcd k hk, h2 k hk, add_mul, add_re, h1, sum_mul, Complex.re_sum]
  have h7 :
   ∑ j ∈ Finset.Ico 1 k, (((j : ℂ) * cp j) * star (c j)).re =
    (∑ j ∈ Finset.Ico 1 k, ‖d j‖ ^ 2) +
     ∑ j ∈ Finset.Ico 1 k, ∑ m ∈ Finset.Icc 1 j, (p m * (d (j - m) * star (d j))).re := by
   rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_; have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1; rw [hcd j hj1, h2 j hj1, add_mul, add_re, h1, sum_mul, Complex.re_sum]; congr 1
   refine sum_congr rfl fun m _ ↦ by ring_nf
  rw [h7]
  have h6 :
   ∑ m ∈ Finset.Icc 1 k, (d (k - m) * p m * star (d k)).re =
    ∑ m ∈ Finset.Icc 1 k, (p m * (d (k - m) * star (d k))).re := by
   refine sum_congr rfl fun m _ ↦ by ring_nf
  rw [h6]; ring
 rw [hLHS, h5]; congr 1
 have hswap :
  ∑ j ∈ Finset.Ico 1 k, ∑ m ∈ Finset.Icc 1 j, (p m * (d (j - m) * star (d j))).re =
   ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Ico m k, (p m * (d (j - m) * star (d j))).re := by
  have hL :
   ∑ j ∈ Finset.Ico 1 k, ∑ m ∈ Finset.Icc 1 j, (p m * (d (j - m) * star (d j))).re =
   ∑ j ∈ Finset.Ico 1 k, ∑ m ∈ Finset.Icc 1 k, if m ≤ j then (p m * (d (j - m) * star (d j))).re else 0 := by
   refine sum_congr rfl fun j hj ↦ ?_
   rw [← sum_filter]; congr 1; ext m; simp only [mem_filter, fmi]; have := (Finset.mem_Ico.mp hj).2; omega
  have hR :
   ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Ico m k, (p m * (d (j - m) * star (d j))).re =
   ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Ico 1 k, if m ≤ j then (p m * (d (j - m) * star (d j))).re else 0 := by
   refine sum_congr rfl fun m hm ↦ ?_
   rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, Finset.mem_Ico]; have := (fmi.mp hm).1; omega
  rw [hL, hR, sum_comm]
 rw [hswap, mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun m hm ↦ ?_; have hm1 : 1 ≤ m := (fmi.mp hm).1; have hmk : m ≤ k := (fmi.mp hm).2
 have hsub1 : k + 1 - m = (k - m) + 1 := by omega
 rw [hsub1, sum_range_succ, mul_add, add_re]; rw [mul_sum (a := p m), Complex.re_sum]
 have htop : q (k - m) * star (q (k - m + m)) = 2 * (d (k - m) * star (d k)) := by
  have heq : k - m + m = k := by omega
  rw [heq]
  have hk0 : k ≠ 0 := by omega
  have hqk : q k = d k := by simp [q, ezQ, hk0]
  have hqkm : q (k - m) = 2 * d (k - m) := by
   by_cases h0 : k - m = 0
   · simp [q, ezQ, d, h0]
   · have hlt : k - m < k := by omega
     simp [q, ezQ, h0, hlt]
  rw [hqk, hqkm]; ring
 have h4 : (p m * (q (k - m) * star (q (k - m + m)))).re = 2 * (p m * (d (k - m) * star (d k))).re := by
  rw [htop]
  have : p m * (2 * (d (k - m) * star (d k))) = ((2 : ℝ) : ℂ) * (p m * (d (k - m) * star (d k))) := by push_cast; ring
  rw [this, re_ofReal_mul]
 have h8 : ∑ a ∈ range (k - m), (p m * (q a * star (q (a + m)))).re = ∑ j ∈ Finset.Ico m k, 4 * (p m * (d (j - m) * star (d j))).re := by
  refine sum_bij (fun a _ ↦ a + m) ?_ ?_ ?_ ?_
  · intro a ha; rw [fmr] at ha; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a1 _ a2 _ h; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - m, fmr.mpr (by omega), by omega⟩
  · intro a ha; rw [fmr] at ha
    have hqa : q a = 2 * d a := by
     by_cases ha0 : a = 0
     · simp [q, ezQ, d, ha0]
     · have hlt : a < k := by omega
       simp [q, ezQ, ha0, hlt]
    have hqam : q (a + m) = 2 * d (a + m) := by
     have hne : a + m ≠ 0 := by omega
     have hlt : a + m < k := by omega
     simp only [q, ezQ, if_neg hne, if_pos hlt]
    rw [hqa, hqam, show a + m - m = a by omega]
    have : p m * (2 * d a * star (2 * d (a + m))) = ((4 : ℝ) : ℂ) * (p m * (d a * star (d (a + m)))) := by simp only [map_mul, star_def, map_ofNat]; push_cast; ring
    rw [this, re_ofReal_mul]
 rw [h4, h8, mul_sum]; ring

/-- Caratheodory positivity: if `u` is holomorphic on `ball 0 1` with `u 0 = 1` and `Re (u z) ≥ 0` on `ball 0 1`, then the Hermitian Toeplitz form of its Taylor coefficients `p m = tc u m` is non-negative for every finite vector `q`. - -/
theorem ekhad_zeilberger_nonneg {u : ℂ → ℂ} (hu : DOn u (ball 0 1))
 (hu0 : u 0 = 1) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (u z).re) (q : ℕ → ℂ) (k : ℕ) :
 0 ≤ (∑ j ∈ range (k + 1), ‖q j‖ ^ 2) +
  ∑ m ∈ Finset.Icc 1 k, (tc u m * ∑ a ∈ range (k + 1 - m), q a * star (q (a + m))).re := by
 let F : ℝ → ℝ := fun r ↦
  (∑ j ∈ range (k + 1), ‖q j‖ ^ 2 * r ^ (2 * j)) + ∑ m ∈ Finset.Icc 1 k, (tc u m * ∑ a ∈ range (k + 1 - m), q a * star (q (a + m)) * (r : ℂ) ^ (2 * (a + m))).re
 have h17 : Continuous F := by dsimp only [F]; fun_prop
 have h19 : F 1 = (∑ j ∈ range (k + 1), ‖q j‖ ^ 2) + ∑ m ∈ Finset.Icc 1 k, (tc u m * ∑ a ∈ range (k + 1 - m), q a * star (q (a + m))).re := by simp [F]
 rw [← h19]
 suffices ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ F r by
  have htend : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := h17.continuousAt.tendsto.mono_left nhdsWithin_le_nhds; exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zlt1) this)
 intro r hr; have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2; let Q : ℂ → ℂ := fun z ↦ ∑ j ∈ range (k + 1), q j * z ^ j
 have h3 :
  0 ≤ ∫ θ in (0 : ℝ)..(2 * π),
   (u ((r : ℂ) * exp ((θ : ℂ) * I))).re *
    ‖Q ((r : ℂ) * exp ((θ : ℂ) * I))‖ ^ 2 := by
  apply intervalIntegral.integral_nonneg Real.two_pi_pos.le
  intro θ _
  have hz : (r : ℂ) * exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_mul, norm_real, Real.norm_of_nonneg hr0.le, neom, mul_one]; exact hr1
  exact mul_nonneg (hre _ hz) (sq_nonneg _)
 have h14 :
  ∫ θ in (0 : ℝ)..(2 * π), (u ((r : ℂ) * exp ((θ : ℂ) * I))).re * ‖Q ((r : ℂ) * exp ((θ : ℂ) * I))‖ ^ 2 =
  (2 * π) * F r := by
  have h18 : ∀ θ : ℝ,
   (u ((r : ℂ) * exp ((θ : ℂ) * I))).re * ‖Q ((r : ℂ) * exp ((θ : ℂ) * I))‖ ^ 2 =
   (u ((r : ℂ) * exp ((θ : ℂ) * I)) * (Q ((r : ℂ) * exp ((θ : ℂ) * I)) *
     star (Q ((r : ℂ) * exp ((θ : ℂ) * I))))).re := by
   intro θ; set z := (r : ℂ) * exp ((θ : ℂ) * I)
   have hQsq : Q z * star (Q z) = ((‖Q z‖ ^ 2 : ℝ) : ℂ) := by rw [star_def, Complex.mul_conj', ofReal_pow]
   rw [hQsq, mul_comm (u z), re_ofReal_mul, mul_comm]
  simp_rw [h18]
  let R' : ℝ := (r + 1) / 2
  have hrR' : r < R' := by dsimp [R']; linarith
  have hR'1 : R' < 1 := by dsimp [R']; linarith
  have hR'0 : 0 < R' := by dsimp [R']; linarith
  have h15 : ContinuousOn u (sphere 0 R') := (hu.continuousOn.mono (sphere_subset_closedBall.trans (csb hR'1))); obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R').exists_bound_of_continuousOn h15
  have h11 : ∀ m : ℕ, ‖tc u m‖ ≤ max M 0 / R' ^ m := fun m ↦
   norm_tcoeff_le_of_norm_le hR'0 hR'1 hu
    (fun z hz ↦ (hM z hz).trans (lml _ _)) m
  let Cq : ℝ := ∑ j ∈ range (k + 1), ‖q j‖
  have h6 : ∀ θ : ℝ, ‖Q ((r : ℂ) * exp ((θ : ℂ) * I))‖ ≤ Cq := by
   intro θ; dsimp only [Q, Cq]
   calc ‖∑ j ∈ range (k + 1), q j * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ j‖
       ≤ ∑ j ∈ range (k + 1), ‖q j * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ j‖ :=
         norm_sum_le _ _
     _ ≤ ∑ j ∈ range (k + 1), ‖q j‖ := by
         refine sum_le_sum fun j _ ↦ ?_
         rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
           neom, mul_one]
         exact mul_le_of_le_one_right (nnn _) (pow_le_one₀ hr0.le hr1.le)
  have h10 : Summable (fun m : ℕ ↦ max M 0 * (r / R') ^ m * Cq ^ 2) := by
   have hlt : r / R' < 1 := (div_lt_one hR'0).mpr hrR'; have hge : 0 ≤ r / R' := div_nonneg hr0.le hR'0.le; exact ((summable_geometric_of_lt_one hge hlt).mul_left (max M 0)).mul_right (Cq ^ 2)
  let term : ℕ → ℝ → ℂ := fun m θ ↦
   tc u m * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ m * (Q ((r : ℂ) * exp ((θ : ℂ) * I)) * star (Q ((r : ℂ) * exp ((θ : ℂ) * I))))
  have h8 : ∀ θ : ℝ,
   HasSum (fun m ↦ term m θ)
    (u ((r : ℂ) * exp ((θ : ℂ) * I)) * (Q ((r : ℂ) * exp ((θ : ℂ) * I)) *
      star (Q ((r : ℂ) * exp ((θ : ℂ) * I))))) := by
   intro θ; set z := (r : ℂ) * exp ((θ : ℂ) * I)
   have hz : z ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_mul, norm_real, Real.norm_of_nonneg hr0.le, neom, mul_one]; exact hr1
   have htay := Complex.hasSum_taylorSeries_on_ball hu hz
   have htay' : HasSum (fun m ↦ tc u m * z ^ m) (u z) := by
    refine htay.congr_fun fun m ↦ ?_
    rw [tcoeff_def]; simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
   exact htay'.mul_right _
  have h5 : ∀ m θ, ‖term m θ‖ ≤ max M 0 * (r / R') ^ m * Cq ^ 2 := by
   intro m θ; dsimp only [term]
   have h12 : ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le, neom, mul_one]
   rw [norm_mul, norm_mul, norm_mul, norm_pow, h12, norm_star]
   calc ‖tc u m‖ * r ^ m * (‖Q _‖ * ‖Q _‖)
       ≤ (max M 0 / R' ^ m) * r ^ m * (Cq * Cq) := by
         gcongr
         · exact h11 m
         · exact h6 θ
         · exact h6 θ
     _ = max M 0 * (r / R') ^ m * Cq ^ 2 := by
         rw [div_pow r R' m, sq, div_mul_eq_mul_div, mul_div_assoc]
  have h4 :
   HasSum (fun m ↦ ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re)
    (∫ θ in (0 : ℝ)..(2 * π), (u ((r : ℂ) * exp ((θ : ℂ) * I)) * (Q ((r : ℂ) * exp ((θ : ℂ) * I)) *
       star (Q ((r : ℂ) * exp ((θ : ℂ) * I))))).re) := by
   exact intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun m θ ↦ (term m θ).re)
    (bound := fun m _ ↦ max M 0 * (r / R') ^ m * Cq ^ 2)
    (fun m ↦ (show Continuous (fun θ ↦ (term m θ).re) by
     dsimp only [term, Q]; fun_prop).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun θ _ ↦ by
     rw [Real.norm_eq_abs]
     exact (arln (term m θ)).trans (h5 m θ))
    (ae_of_all _ fun _ _ ↦ h10)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ Complex.reCLM.hasSum (h8 θ))
  have h2 : ∀ m : ℕ,
   ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re =
    if m = 0 then (2 * π) * ∑ j ∈ range (k + 1), ‖q j‖ ^ 2 * r ^ (2 * j)
    else if m ≤ k then (2 * π) * (tc u m * ∑ a ∈ range (k + 1 - m), q a * star (q (a + m)) * (r : ℂ) ^ (2 * (a + m))).re
    else 0 := by
   intro m
   have hcomp : ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re = (∫ θ in (0 : ℝ)..(2 * π), term m θ).re := by
    have h16 : Continuous (term m) := by dsimp only [term, Q]; fun_prop
    exact Complex.reCLM.intervalIntegral_comp_comm (h16.intervalIntegrable _ _)
   rw [hcomp]
   have h9 : ∀ θ : ℝ,
    term m θ = ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
     (tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b)) *
      exp ((((m : ℤ) + (a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ) * I) := by
    intro θ; dsimp only [term, Q]; rw [star_sum, sum_mul, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; rw [star_mul', star_pow, mul_pow, mul_pow, star_def, map_mul, mul_pow, conj_ofReal, ← exp_conj]; simp only [map_mul, conj_ofReal, conj_I, ← exp_nat_mul]
    have he1 : exp ((m : ℂ) * ((θ : ℂ) * I)) *
     exp ((a : ℂ) * ((θ : ℂ) * I)) *
     exp ((b : ℂ) * ((θ : ℂ) * -I)) =
     exp ((((m : ℤ) + (a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ) * I) := by
     rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    have h21 : (r : ℂ) ^ m * (r : ℂ) ^ a * (r : ℂ) ^ b = (r : ℂ) ^ (m + a + b) := by rw [pow_add, pow_add]
    calc tc u m * ((r : ℂ) ^ m * exp ((m : ℂ) * ((θ : ℂ) * I))) *
          (q a * ((r : ℂ) ^ a * exp ((a : ℂ) * ((θ : ℂ) * I))) *
            (starRingEnd ℂ (q b) * ((r : ℂ) ^ b * exp ((b : ℂ) * ((θ : ℂ) * -I)))))
        = (tc u m * q a * starRingEnd ℂ (q b) * ((r : ℂ) ^ m * (r : ℂ) ^ a * (r : ℂ) ^ b)) *
            (exp ((m : ℂ) * ((θ : ℂ) * I)) * exp ((a : ℂ) * ((θ : ℂ) * I)) *
              exp ((b : ℂ) * ((θ : ℂ) * -I))) := by ring
      _ = (tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b)) *
            exp ((((m : ℤ) + (a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ) * I) := by
          rw [h21, he1, star_def]
   simp_rw [h9]
   rw [intervalIntegral.integral_finsetSum (fun a _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
   have h7 : ∀ a ∈ range (k + 1),
    ∫ θ in (0 : ℝ)..(2 * π), ∑ b ∈ range (k + 1), (tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b)) * exp ((((m : ℤ) + (a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ) * I) =
    ∑ b ∈ range (k + 1),
     (tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b)) *
      (if (m : ℤ) + (a : ℤ) - (b : ℤ) = 0 then (2 * π : ℂ) else 0) := by
    intro a _; rw [intervalIntegral.integral_finsetSum (fun b _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]; refine sum_congr rfl fun b _ ↦ ?_; rw [intervalIntegral.integral_const_mul]; congr 1
    have hcast : ∀ θ : ℝ,
     exp ((((m : ℤ) + (a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ) * I) =
     exp ((((m : ℤ) + (a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := fun _ ↦ by
     push_cast; rfl
    simp_rw [hcast]
    exact integral_cexp_int_mul_I ((m : ℤ) + (a : ℤ) - (b : ℤ))
   rw [sum_congr rfl h7]
   by_cases hm0 : m = 0
   · subst hm0; rw [if_pos rfl]
     have h1 : ∀ a ∈ range (k + 1),
      ∑ b ∈ range (k + 1), tc u 0 * q a * star (q b) * (r : ℂ) ^ (0 + a + b) * (if ((0 : ℕ) : ℤ) + (a : ℤ) - (b : ℤ) = 0 then (2 * π : ℂ) else 0) =
      ((2 * π : ℝ) : ℂ) * ((‖q a‖ ^ 2 * r ^ (2 * a) : ℝ) : ℂ) := by
      intro a ha; rw [sum_eq_single a]
      · simp only [Nat.cast_zero, zero_add, sub_self, ↓reduceIte, tcoeff_zero, hu0, one_mul]
        have hqsq : q a * star (q a) = ((‖q a‖ ^ 2 : ℝ) : ℂ) := by rw [star_def, Complex.mul_conj', ofReal_pow]
        rw [hqsq, two_mul, pow_add]; push_cast; ring
      · intro b _ hba
        have hne : ((0 : ℕ) : ℤ) + (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        rw [if_neg hne, mul_zero]
      · intro ha'; exact absurd ha ha'
     rw [sum_congr rfl h1, ← mul_sum, re_ofReal_mul, ← ofReal_sum, ofReal_re]
   · rw [if_neg hm0]
     by_cases hmk : m ≤ k
     · rw [if_pos hmk]
       have h1 :
        ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b) * (if (m : ℤ) + (a : ℤ) - (b : ℤ) = 0 then (2 * π : ℂ) else 0) =
        ((2 * π : ℝ) : ℂ) * (tc u m *
         ∑ a ∈ range (k + 1 - m), q a * star (q (a + m)) * (r : ℂ) ^ (2 * (a + m))) := by
        rw [mul_sum, mul_sum]
        have hinner : ∀ a ∈ range (k + 1),
         ∑ b ∈ range (k + 1), tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b) * (if (m : ℤ) + (a : ℤ) - (b : ℤ) = 0 then (2 * π : ℂ) else 0) =
         if a < k + 1 - m then
          ((2 * π : ℝ) : ℂ) * (tc u m * (q a * star (q (a + m)) * (r : ℂ) ^ (2 * (a + m))))
         else 0 := by
         intro a ha
         by_cases ham : a < k + 1 - m
         · rw [if_pos ham, sum_eq_single (a + m)]
           · have hz : (m : ℤ) + (a : ℤ) - ((a + m : ℕ) : ℤ) = 0 := by push_cast; ring
             rw [if_pos hz, show m + a + (a + m) = 2 * (a + m) by omega]; push_cast; ring
           · intro b _ hne
             have : (m : ℤ) + (a : ℤ) - (b : ℤ) ≠ 0 := by omega
             simp [this]
           · intro hmem; exact absurd (fmr.mpr (by omega)) hmem
         · rw [if_neg ham]; refine sum_eq_zero fun b hb ↦ ?_; rw [fmr] at hb
           have : (m : ℤ) + (a : ℤ) - (b : ℤ) ≠ 0 := by omega
           simp [this]
        rw [sum_congr rfl hinner, ← sum_filter]; congr 1; ext a; simp only [mem_filter, fmr]; omega
       rw [h1, re_ofReal_mul]
     · rw [if_neg hmk]
       have h0 : ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        tc u m * q a * star (q b) * (r : ℂ) ^ (m + a + b) *
         (if (m : ℤ) + (a : ℤ) - (b : ℤ) = 0 then (2 * π : ℂ) else 0) = 0 := by
        refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
        rw [fmr] at ha hb
        have : (m : ℤ) + (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        simp [this]
       rw [h0, zero_re]
  have hfin : HasSum (fun m ↦ ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re)
   ((2 * π) * F r) := by
   have h20 : ∀ m ∉ range (k + 1), ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re = 0 := by intro m hm; rw [fmr, not_lt] at hm; rw [h2 m, if_neg (by omega), if_neg (by omega)]
   have h13 : ∑ m ∈ range (k + 1), ∫ θ in (0 : ℝ)..(2 * π), (term m θ).re = (2 * π) * F r := by
    rw [sum_range_succ']; rw [h2 0, if_pos rfl]
    have h1k : ∑ x ∈ range k, ∫ θ in (0 : ℝ)..(2 * π), (term (x + 1) θ).re =
     (2 * π) * ∑ m ∈ Finset.Icc 1 k, (tc u m *
      ∑ a ∈ range (k + 1 - m), q a * star (q (a + m)) * (r : ℂ) ^ (2 * (a + m))).re := by
     rw [mul_sum]; refine sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
     · intro x hx; rw [fmr] at hx; exact fmi.mpr ⟨by omega, by omega⟩
     · intro x1 _ x2 _ h; omega
     · intro m hm; rw [fmi] at hm; exact ⟨m - 1, fmr.mpr (by omega), by omega⟩
     · intro x hx; rw [fmr] at hx; rw [h2 (x + 1), if_neg (by omega), if_pos (by omega)]
    rw [h1k]; dsimp only [F]; ring
   rw [← h13]; exact hasSum_sum_of_ne_finset_zero h20
  exact h4.unique hfin
 rw [h14] at h3; exact nonneg_of_mul_nonneg_right h3 Real.two_pi_pos

noncomputable def zC (m j : ℕ) : ℝ :=
 if 2 * j ≤ m then
  ((-1 : ℝ) ^ j * (m.factorial : ℝ)) / (((m - 2 * j).factorial : ℝ) * (4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2))
 else 0

noncomputable def legP (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range (m / 2 + 1), zC m j * (1 - t ^ 2) ^ j * t ^ (m - 2 * j)

lemma zonalCoeff_zero (m : ℕ) : zC m 0 = 1 := by simp [zC, Nat.factorial_ne_zero]

lemma zonalCoeff_recurrence (m j : ℕ) (hj : 1 ≤ j) (h2j : 2 * j ≤ m) :
 4 * (j : ℝ) ^ 2 * zC m j +
  ((m - 2 * j + 2 : ℕ) : ℝ) * ((m - 2 * j + 1 : ℕ) : ℝ) * zC m (j - 1) = 0 := by
 have h2jm : 2 * (j - 1) ≤ m := by omega
 simp only [zC, if_pos h2j, if_pos h2jm]; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩; simp only [Nat.add_sub_cancel]
 have hsub : m - 2 * j' = (m - 2 * (j' + 1)) + 2 := by omega
 have hfact_m : ((m - 2 * j').factorial : ℝ) =
  ((m - 2 * (j' + 1) + 2 : ℕ) : ℝ) * ((m - 2 * (j' + 1) + 1 : ℕ) : ℝ) *
   ((m - 2 * (j' + 1)).factorial : ℝ) := by
  rw [hsub]; have h1 : (m - 2 * (j' + 1) + 2).factorial = (m - 2 * (j' + 1) + 2) * (m - 2 * (j' + 1) + 1).factorial := rfl
  have h2 : (m - 2 * (j' + 1) + 1).factorial = (m - 2 * (j' + 1) + 1) * (m - 2 * (j' + 1)).factorial := rfl; rw [h1, h2]; push_cast; ring
 have hfact_j : ((j' + 1).factorial : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
 rw [hfact_m, hfact_j, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
 have hne1 : ((m - 2 * (j' + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
 have hne2 : (j'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
 have hne3 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
 have hne4 : ((4 : ℝ) ^ j') ≠ 0 := by positivity
 have hne5 : ((m - 2 * (j' + 1) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
 have hne6 : ((m - 2 * (j' + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
 field_simp [hne1, hne2, hne3, hne4, hne5, hne6]; ring

lemma legendreP_zero (t : ℝ) : legP 0 t = 1 := by simp [legP, zC]

lemma legendreP_one (t : ℝ) : legP 1 t = t := by simp [legP, zC]

lemma legendreP_at_one (m : ℕ) : legP m 1 = 1 := by
 rw [legP, sum_eq_single 0]
 · simp [zonalCoeff_zero]
 · intro j _ hj0; simp [zero_pow hj0]
 · intro h0; exact absurd (fmr.mpr (Nat.succ_pos _)) h0

lemma legendreP_three_term (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
 ((m + 1 : ℕ) : ℝ) * legP (m + 1) t -
  ((2 * m + 1 : ℕ) : ℝ) * t * legP m t +
  (m : ℝ) * legP (m - 1) t = 0 := by
 have hsum_ext : ∀ n ≤ m + 1, legP n t = ∑ j ∈ range (m + 2), zC n j * (1 - t ^ 2) ^ j * t ^ (n - 2 * j) := by
  intro n hn; rw [legP]; refine sum_subset (range_mono (by omega)) fun j _ hj ↦ ?_; rw [fmr] at hj
  have hgt : ¬ 2 * j ≤ n := by omega
  simp [zC, hgt]
 rw [hsum_ext (m + 1) le_rfl, hsum_ext m (by omega), hsum_ext (m - 1) (by omega)]
 have h6 :
  (m : ℝ) * ∑ j ∈ range (m + 2), zC (m - 1) j * (1 - t ^ 2) ^ j * t ^ (m - 1 - 2 * j) =
  ∑ j ∈ range (m + 2),
   ((m : ℝ) * zC (m - 1) j * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j) +
    (m : ℝ) * zC (m - 1) j * (1 - t ^ 2) ^ (j + 1) * t ^ (m + 1 - 2 * (j + 1))) := by
  rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
  by_cases h2j : 2 * j ≤ m - 1
  · have he1 : m + 1 - 2 * j = (m - 1 - 2 * j) + 2 := by omega
    have he2 : m + 1 - 2 * (j + 1) = m - 1 - 2 * j := by omega
    rw [he1, he2, pow_add, pow_succ]; ring
  · simp [zC, h2j]
 have hshift :
  ∑ j ∈ range (m + 2), (m : ℝ) * zC (m - 1) j * (1 - t ^ 2) ^ (j + 1) * t ^ (m + 1 - 2 * (j + 1)) =
  ∑ j ∈ range (m + 2),
   (if j = 0 then 0 else (m : ℝ) * zC (m - 1) (j - 1)) * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j) := by
  conv_lhs => rw [sum_range_succ]
  conv_rhs => rw [sum_range_succ']
  have htop : zC (m - 1) (m + 1) = 0 := by simp [zC]; omega
  simp only [htop, zero_mul, mul_zero, add_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
 have hmid :
  ((2 * m + 1 : ℕ) : ℝ) * t * ∑ j ∈ range (m + 2), zC m j * (1 - t ^ 2) ^ j * t ^ (m - 2 * j) =
  ∑ j ∈ range (m + 2),
   (((2 * m + 1 : ℕ) : ℝ) * zC m j) * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j) := by
  rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
  by_cases h2j : 2 * j ≤ m
  · have he : m + 1 - 2 * j = (m - 2 * j) + 1 := by omega
    rw [he, pow_succ]; ring
  · simp [zC, h2j]
 rw [hmid, h6, sum_add_distrib, hshift, mul_sum]; rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]; refine sum_eq_zero fun j _ ↦ ?_
 have h10 :
  ((m + 1 : ℕ) : ℝ) * (zC (m + 1) j * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j)) -
   ((2 * m + 1 : ℕ) : ℝ) * zC m j * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j) +
   ((m : ℝ) * zC (m - 1) j * (1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j) +
   (if j = 0 then (0 : ℝ) else (m : ℝ) * zC (m - 1) (j - 1)) * (1 - t ^ 2) ^ j *
    t ^ (m + 1 - 2 * j)) =
  (((m + 1 : ℕ) : ℝ) * zC (m + 1) j - ((2 * m + 1 : ℕ) : ℝ) * zC m j + (m : ℝ) * zC (m - 1) j +
   (if j = 0 then (0 : ℝ) else (m : ℝ) * zC (m - 1) (j - 1))) *
    ((1 - t ^ 2) ^ j * t ^ (m + 1 - 2 * j)) := by ring
 rw [h10]
 suffices hcoeff :
  ((m + 1 : ℕ) : ℝ) * zC (m + 1) j -
   ((2 * m + 1 : ℕ) : ℝ) * zC m j +
   (m : ℝ) * zC (m - 1) j +
   (if j = 0 then (0 : ℝ) else (m : ℝ) * zC (m - 1) (j - 1)) = 0 by
  rw [hcoeff, zero_mul]
 by_cases hj0 : j = 0
 · subst hj0; simp only [zonalCoeff_zero, ↓reduceIte, add_zero, mul_one]; push_cast; ring
 · rw [if_neg hj0]; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩; simp only [Nat.add_sub_cancel]
   by_cases hgt : m + 1 < 2 * (j' + 1)
   · have h1 : ¬ 2 * (j' + 1) ≤ m + 1 := by omega
     have h2 : ¬ 2 * (j' + 1) ≤ m := by omega
     have h3 : ¬ 2 * (j' + 1) ≤ m - 1 := by omega
     have h4 : ¬ 2 * j' ≤ m - 1 := by omega
     simp [zC, h1, h2, h3, h4]
   · have h2jp : 2 * j' ≤ m - 1 := by omega
     have h2j1 : 2 * (j' + 1) ≤ m + 1 := by omega
     by_cases hc1 : 2 * (j' + 1) = m + 1
     · have h11 : ¬ 2 * (j' + 1) ≤ m := by omega
       have h7 : ¬ 2 * (j' + 1) ≤ m - 1 := by omega
       simp only [zC, if_pos h2j1, if_neg h11, if_neg h7, if_pos h2jp]
       have he1 : m + 1 - 2 * (j' + 1) = 0 := by omega
       have he2 : m - 1 - 2 * j' = 0 := by omega
       rw [he1, he2]
       have h5 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have h1 : (m + 1).factorial = (m + 1) * m.factorial := rfl
        have h2 : m.factorial = m * (m - 1).factorial := by cases m with | zero => omega | succ m' => rfl
        rw [h1, h2]; push_cast; ring
       have hfact_j : ((j' + 1).factorial : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
       have h8 : (m : ℝ) = 2 * (j' : ℝ) + 1 := by
        have : m = 2 * j' + 1 := by omega
        exact_mod_cast this
       rw [h5, hfact_j, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
       have hne1 : (j'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne2 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
       have hne3 : ((4 : ℝ) ^ j') ≠ 0 := by positivity
       push_cast; field_simp [hne1, hne2, hne3]; rw [h8]; ring
     · by_cases hc2 : 2 * (j' + 1) = m
       · have h9 : 2 * (j' + 1) ≤ m := by omega
         have h7 : ¬ 2 * (j' + 1) ≤ m - 1 := by omega
         simp only [zC, if_pos h2j1, if_pos h9, if_neg h7, if_pos h2jp]
         have he1 : m + 1 - 2 * (j' + 1) = 1 := by omega
         have he2 : m - 2 * (j' + 1) = 0 := by omega
         have he3 : m - 1 - 2 * j' = 1 := by omega
         rw [he1, he2, he3]
         have h5 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m - 1).factorial : ℝ) := by
          have h1 : (m + 1).factorial = (m + 1) * m.factorial := rfl
          have h2 : m.factorial = m * (m - 1).factorial := by cases m with | zero => omega | succ m' => rfl
          rw [h1, h2]; push_cast; ring
         have hfact_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by cases m with | zero => omega | succ m' => rw [Nat.factorial_succ]; push_cast; ring
         have hfact_j : ((j' + 1).factorial : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
         have h8 : (m : ℝ) = 2 * (j' : ℝ) + 2 := by
          have : m = 2 * j' + 2 := by omega
          exact_mod_cast this
         rw [h5, hfact_m, hfact_j, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
         have hne1 : (j'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne2 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
         have hne3 : ((4 : ℝ) ^ j') ≠ 0 := by positivity
         push_cast; field_simp [hne1, hne2, hne3]; rw [h8]; ring
       · have h9 : 2 * (j' + 1) ≤ m := by omega
         have h12 : 2 * (j' + 1) ≤ m - 1 := by omega
         simp only [zC, if_pos h2j1, if_pos h9, if_pos h12, if_pos h2jp]; set d := m - 1 - 2 * (j' + 1)
         have hd1 : m + 1 - 2 * (j' + 1) = d + 2 := by omega
         have hd2 : m - 2 * (j' + 1) = d + 1 := by omega
         have hd3 : m - 1 - 2 * j' = d + 2 := by omega
         rw [hd1, hd2, hd3]
         have hfm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m - 1).factorial : ℝ) := by
          have h1 : (m + 1).factorial = (m + 1) * m.factorial := rfl
          have h2 : m.factorial = m * (m - 1).factorial := by cases m with | zero => omega | succ m' => rfl
          rw [h1, h2]; push_cast; ring
         have hfm : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by cases m with | zero => omega | succ m' => rw [Nat.factorial_succ]; push_cast; ring
         have hfd2 : ((d + 2).factorial : ℝ) = ((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
          have h1 : (d + 2).factorial = (d + 2) * (d + 1).factorial := rfl; have h2 : (d + 1).factorial = (d + 1) * d.factorial := rfl; rw [h1, h2]; push_cast; ring
         have hfd1 : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
         have hfj : ((j' + 1).factorial : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
         have h8 : (m : ℝ) = (d : ℝ) + 2 * (j' : ℝ) + 3 := by
          have : m = d + 2 * j' + 3 := by omega
          exact_mod_cast this
         rw [hfm1, hfm, hfd2, hfd1, hfj, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
         have hne1 : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne2 : (j'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne3 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
         have hne4 : ((4 : ℝ) ^ j') ≠ 0 := by positivity
         have hne5 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
         have hne6 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
         push_cast; field_simp [hne1, hne2, hne3, hne4, hne5, hne6]; rw [h8]; ring

noncomputable def lSqC (N : ℕ) (t : ℝ) : ℝ := ∑ a ∈ range (N + 1), legP a t * legP (N - a) t

lemma legendreSqCoeff_zero (t : ℝ) : lSqC 0 t = 1 := by simp [lSqC, legendreP_zero]

lemma legendreSqCoeff_one (t : ℝ) : lSqC 1 t = 2 * t := by simp [lSqC, sum_range_succ, legendreP_zero, legendreP_one]; ring

lemma legendreSqCoeff_recurrence (n : ℕ) (t : ℝ) :
 lSqC (n + 2) t - 2 * t * lSqC (n + 1) t + lSqC n t = 0 := by
 have h1 : ∀ a : ℕ,
  ((a + 1 : ℕ) : ℝ) * legP (a + 1) t - ((2 * a + 1 : ℕ) : ℝ) * t * legP a t +
   (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t) = 0 := by
  intro a; cases a with
  | zero => simp [legendreP_zero, legendreP_one]
  | succ a' =>
   simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact legendreP_three_term (a' + 1) (by omega) t
 have hsum0 :
  ∑ a ∈ range (n + 2),
   (((a + 1 : ℕ) : ℝ) * legP (a + 1) t - ((2 * a + 1 : ℕ) : ℝ) * t * legP a t +
    (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t)) * legP (n + 1 - a) t = 0 := by
  refine sum_eq_zero fun a _ ↦ by rw [h1 a, zero_mul]
 have hsymm : ∀ N : ℕ,
  2 * ∑ a ∈ range (N + 1), (a : ℝ) * (legP a t * legP (N - a) t) =
   (N : ℝ) * lSqC N t := by
  intro N
  have hrev : ∑ a ∈ range (N + 1), (a : ℝ) * (legP a t * legP (N - a) t) = ∑ a ∈ range (N + 1), ((N - a : ℕ) : ℝ) * (legP a t * legP (N - a) t) := by
   refine sum_bij (fun a _ ↦ N - a) ?_ ?_ ?_ ?_
   · intro a ha; rw [fmr] at ha ⊢; omega
   · intro a1 ha1 a2 ha2 h; rw [fmr] at ha1 ha2; omega
   · intro b hb; rw [fmr] at hb; exact ⟨N - b, fmr.mpr (by omega), by omega⟩
   · intro a ha; rw [fmr] at ha; rw [show N - (N - a) = a by omega]; ring
  calc 2 * ∑ a ∈ range (N + 1), (a : ℝ) * (legP a t * legP (N - a) t)
      = (∑ a ∈ range (N + 1), (a : ℝ) * (legP a t * legP (N - a) t)) +
        (∑ a ∈ range (N + 1), ((N - a : ℕ) : ℝ) * (legP a t * legP (N - a) t)) := by
          rw [← hrev]; ring
    _ = ∑ a ∈ range (N + 1), ((a : ℝ) + ((N - a : ℕ) : ℝ)) * (legP a t * legP (N - a) t) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ range (N + 1), (N : ℝ) * (legP a t * legP (N - a) t) := by
          refine sum_congr rfl fun a ha ↦ ?_
          rw [fmr] at ha
          have : (a : ℝ) + ((N - a : ℕ) : ℝ) = (N : ℝ) := by
            rw [Nat.cast_sub (by omega)]; ring
          rw [this]
    _ = (N : ℝ) * lSqC N t := by rw [← mul_sum]; rfl
 have hp1 : 2 * ∑ a ∈ range (n + 2), ((a + 1 : ℕ) : ℝ) * legP (a + 1) t * legP (n + 1 - a) t = ((n + 2 : ℕ) : ℝ) * lSqC (n + 2) t := by
  rw [← hsymm (n + 2)]; congr 1
  conv_rhs => rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]; refine sum_congr rfl fun a _ ↦ ?_; rw [show n + 2 - (a + 1) = n + 1 - a by omega]; ring
 have hp2 : 2 * ∑ a ∈ range (n + 2), ((2 * a + 1 : ℕ) : ℝ) * t * legP a t * legP (n + 1 - a) t = 2 * ((n + 2 : ℕ) : ℝ) * t * lSqC (n + 1) t := by
  have hsplit :
   ∑ a ∈ range (n + 2), ((2 * a + 1 : ℕ) : ℝ) * t * legP a t * legP (n + 1 - a) t =
   t * (2 * ∑ a ∈ range (n + 2), (a : ℝ) * (legP a t * legP (n + 1 - a) t) +
    lSqC (n + 1) t) := by
   rw [lSqC, mul_sum, ← sum_add_distrib, mul_sum]
   refine sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [hsplit, hsymm (n + 1)]; push_cast; ring
 have hp3 : 2 * ∑ a ∈ range (n + 2), (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t) * legP (n + 1 - a) t = ((n + 2 : ℕ) : ℝ) * lSqC n t := by
  rw [sum_range_succ']; simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hsplit :
   ∑ b ∈ range (n + 1), ((b + 1 : ℕ) : ℝ) * legP b t * legP (n + 1 - (b + 1)) t =
   (∑ b ∈ range (n + 1), (b : ℝ) * (legP b t * legP (n - b) t)) +
    lSqC n t := by
   rw [lSqC, ← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_; rw [show n + 1 - (b + 1) = n - b by omega]; push_cast; ring
  rw [hsplit, mul_add, hsymm n]; push_cast; ring
 have hcomb :
  ((n + 2 : ℕ) : ℝ) * (lSqC (n + 2) t - 2 * t * lSqC (n + 1) t +
   lSqC n t) = 0 := by
  have h2 : 2 * ∑ a ∈ range (n + 2),
   (((a + 1 : ℕ) : ℝ) * legP (a + 1) t - ((2 * a + 1 : ℕ) : ℝ) * t * legP a t +
    (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t)) * legP (n + 1 - a) t = 0 := by
   rw [hsum0, mul_zero]
  have h3 :
   2 * ∑ a ∈ range (n + 2), (((a + 1 : ℕ) : ℝ) * legP (a + 1) t - ((2 * a + 1 : ℕ) : ℝ) * t * legP a t + (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t)) * legP (n + 1 - a) t =
   (2 * ∑ a ∈ range (n + 2), ((a + 1 : ℕ) : ℝ) * legP (a + 1) t * legP (n + 1 - a) t) -
   (2 * ∑ a ∈ range (n + 2), ((2 * a + 1 : ℕ) : ℝ) * t * legP a t * legP (n + 1 - a) t) +
   (2 * ∑ a ∈ range (n + 2), (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t) *
    legP (n + 1 - a) t) := by
   have hsub : ∀ a,
    (((a + 1 : ℕ) : ℝ) * legP (a + 1) t - ((2 * a + 1 : ℕ) : ℝ) * t * legP a t + (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t)) * legP (n + 1 - a) t =
    ((a + 1 : ℕ) : ℝ) * legP (a + 1) t * legP (n + 1 - a) t -
     ((2 * a + 1 : ℕ) : ℝ) * t * legP a t * legP (n + 1 - a) t +
     (if a = 0 then 0 else (a : ℝ) * legP (a - 1) t) * legP (n + 1 - a) t := fun a ↦ by
    ring
   simp_rw [hsub, sum_add_distrib, sum_sub_distrib]
   ring
  rw [h3, hp1, hp2, hp3] at h2; linarith
 have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
 exact (mul_eq_zero.mp hcomb).resolve_left hn2

lemma hasSum_legendreSqCoeff {t : ℝ} (ht : |t| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 4) :
 HasSum (fun n ↦ (lSqC n t : ℂ) * z ^ n)
  ((1 - 2 * (t : ℂ) * z + z ^ 2)⁻¹) := by
 have hbound : ∀ n : ℕ, |lSqC n t| ≤ 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   match n with
   | 0 => simp [legendreSqCoeff_zero]
   | 1 => rw [legendreSqCoeff_one, abs_mul, aop two_pos, pow_one]; linarith
   | k + 2 =>
    have hrec := legendreSqCoeff_recurrence k t
    have heq : lSqC (k + 2) t = 2 * t * lSqC (k + 1) t - lSqC k t := by linarith
    rw [heq]
    calc |2 * t * lSqC (k + 1) t - lSqC k t|
        ≤ |2 * t * lSqC (k + 1) t| + |lSqC k t| := abs_sub _ _
      _ = 2 * |t| * |lSqC (k + 1) t| + |lSqC k t| := by
          rw [abs_mul, abs_mul, aop two_pos]
      _ ≤ 2 * 1 * 3 ^ (k + 1) + 3 ^ k := by
          gcongr
          · exact ih (k + 1) (by omega)
          · exact ih k (by omega)
      _ ≤ 3 ^ (k + 2) := by
          have h1 : (3 : ℝ) ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; norm_num; ring
          have h2 : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
          have h3 : (0 : ℝ) ≤ 3 ^ k := by positivity
          linarith
 have h5 : Summable (fun n ↦ ‖(lSqC n t : ℂ) * z ^ n‖) := by
  have hlt : 3 * ‖z‖ < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ nnn _) (fun n ↦ ?_)
   (summable_geometric_of_lt_one (by positivity) hlt)
  rw [norm_mul, nR, norm_pow, mul_pow]; gcongr; exact hbound n
 have hsum : Summable (fun n ↦ (lSqC n t : ℂ) * z ^ n) := h5.of_norm; set S := ∑' n, (lSqC n t : ℂ) * z ^ n; have hS : HasSum (fun n ↦ (lSqC n t : ℂ) * z ^ n) S := hsum.hasSum
 have hS1 : HasSum (fun n ↦ (lSqC n t : ℂ) * z ^ (n + 1)) (z * S) := by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hS.mul_left z
 have hS2 : HasSum (fun n ↦ (lSqC n t : ℂ) * z ^ (n + 2)) (z ^ 2 * S) := by simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hS.mul_left (z ^ 2)
 have h7 : HasSum (fun n ↦ (lSqC (n + 1) t : ℂ) * z ^ (n + 1)) (S - 1) := by have h0 := (hasSum_nat_add_iff' 1).mpr hS; simpa [legendreSqCoeff_zero] using h0
 have h6 : HasSum (fun n ↦ (lSqC (n + 2) t : ℂ) * z ^ (n + 2))
  (S - 1 - 2 * (t : ℂ) * z) := by
  have h0 := (hasSum_nat_add_iff' 2).mpr hS; simp only [sum_range_succ, sum_range_zero, zero_add, legendreSqCoeff_zero, legendreSqCoeff_one, pow_zero, mul_one, pow_one, ofReal_one, ofReal_mul, ofReal_ofNat] at h0
  have hsub : S - (1 + 2 * (t : ℂ) * z) = S - 1 - 2 * (t : ℂ) * z := by ring
  rwa [hsub] at h0
 have h8 : HasSum (fun n ↦ (lSqC (n + 1) t : ℂ) * z ^ (n + 2)) (z * (S - 1)) := by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h7.mul_left z
 have hcomb := (h6.sub (h8.mul_left (2 * (t : ℂ)))).add hS2
 have h4 : (fun n : ℕ ↦ (lSqC (n + 2) t : ℂ) * z ^ (n + 2) - 2 * (t : ℂ) * ((lSqC (n + 1) t : ℂ) * z ^ (n + 2)) + (lSqC n t : ℂ) * z ^ (n + 2)) = fun _ ↦ (0 : ℂ) := by
  ext n
  have hr := legendreSqCoeff_recurrence n t
  have hrc : ((lSqC (n + 2) t - 2 * t * lSqC (n + 1) t +
   lSqC n t : ℝ) : ℂ) = 0 := by exact_mod_cast hr
  push_cast at hrc; linear_combination z ^ (n + 2) * hrc
 rw [h4] at hcomb; have heq0 : S - 1 - 2 * (t : ℂ) * z - 2 * (t : ℂ) * (z * (S - 1)) + z ^ 2 * S = 0 := hcomb.unique hasSum_zero
 have hmul : (1 - 2 * (t : ℂ) * z + z ^ 2) * S = 1 := by linear_combination heq0
 have hSeq : S = (1 - 2 * (t : ℂ) * z + z ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hmul; rwa [← hSeq]

lemma f3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
lemma f3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
lemma f3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

abbrev MIdx (m : ℕ) := { p : Fin 3 → ℕ // p 0 + p 1 + p 2 = m }

noncomputable instance instFintypeMonoIdx (m : ℕ) : Fintype (MIdx m) :=
 Fintype.ofInjective
  (f := fun p : MIdx m ↦
   ((⟨p.1 0, by have := p.2; omega⟩ : Fin (m + 1)),
    (⟨p.1 1, by have := p.2; omega⟩ : Fin (m + 1)),
    (⟨p.1 2, by have := p.2; omega⟩ : Fin (m + 1))))
  (fun p1 p2 h ↦ by
   have h0 : p1.1 0 = p2.1 0 := congr_arg (fun x ↦ x.1.1) h; have h1 : p1.1 1 = p2.1 1 := congr_arg (fun x ↦ x.2.1.1) h; have h2 : p1.1 2 = p2.1 2 := congr_arg (fun x ↦ x.2.2.1) h
   apply Subtype.ext; ext idx; fin_cases idx <;> assumption)

noncomputable def mfact {m : ℕ} (p : MIdx m) : ℝ := ((p.1 0).factorial : ℝ) * ((p.1 1).factorial : ℝ) * ((p.1 2).factorial : ℝ)

lemma mfact_pos {m : ℕ} (p : MIdx m) : 0 < mfact p := by dsimp only [mfact]; positivity

abbrev FSpace (m : ℕ) := EuclideanSpace ℂ (MIdx m)

noncomputable def ePoly (m : ℕ) (v : FSpace m) (u : Fin 3 → ℝ) : ℂ := ∑ p : MIdx m, (v p / ((Real.sqrt (mfact p) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)

noncomputable def Lvec (m : ℕ) (u : Fin 3 → ℝ) : FSpace m := WithLp.toLp 2 (fun p : MIdx m ↦ (((m.factorial : ℝ) / Real.sqrt (mfact p) : ℝ) : ℂ) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2))

lemma inner_Lvec (m : ℕ) (u : Fin 3 → ℝ) (v : FSpace m) :
 ⟪Lvec m u, v⟫_ℂ = (m.factorial : ℂ) * ePoly m v u := by
 rw [PiLp.inner_apply, ePoly, mul_sum]; refine sum_congr rfl fun p _ ↦ ?_; simp only [Lvec, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, map_pow, conj_ofReal]; push_cast; ring

lemma trinomial_theorem (m : ℕ) (a b c : ℂ) :
 (a + b + c) ^ m =
  ∑ p : MIdx m,
   (((m.factorial : ℝ) / mfact p : ℝ) : ℂ) * (a ^ p.1 0 * b ^ p.1 1 * c ^ p.1 2) := by
 rw [add_pow (a + b) c m]
 have h1 : ∑ k ∈ range (m + 1), (a + b) ^ k * c ^ (m - k) * (m.choose k : ℂ) =
  ∑ k ∈ range (m + 1), ∑ i ∈ range (k + 1),
   ((m.choose k * k.choose i : ℕ) : ℂ) * (a ^ i * b ^ (k - i) * c ^ (m - k)) := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_pow a b k, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ ↦ by push_cast; ring
 rw [h1, sum_sigma' (s := range (m + 1)) (t := fun k ↦ range (k + 1))]
 refine sum_bij
  (fun (x : Σ _ : ℕ, ℕ) hx ↦
   ⟨![x.2, x.1 - x.2, m - x.1], by
    rw [mem_sigma, fmr, fmr] at hx; simp only [f3_0, f3_1, f3_2]
    omega⟩)
  (fun _ _ ↦ Finset.mem_univ _)
  ?_ ?_ ?_
 · intro x1 hx1 x2 hx2 h; rw [mem_sigma, fmr, fmr] at hx1 hx2; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1
   simp only [f3_0, f3_1] at h0 h1; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; dsimp at h0 h1 hx1 hx2
   have heq1 : a1 = a2 := by omega
   subst heq1; subst h0; rfl
 · intro p _; refine ⟨⟨p.1 0 + p.1 1, p.1 0⟩, ?_, ?_⟩
   · rw [mem_sigma, fmr, fmr]; dsimp only; have hp := p.2; omega
   · apply Subtype.ext
     ext idx
     have hp := p.2; fin_cases idx <;> (simp [f3_2]; try omega)
 · intro x hx; rw [mem_sigma, fmr, fmr] at hx; simp only [f3_0, f3_1, f3_2, mfact]
   have hch1 : (m.choose x.1 : ℝ) * (x.1.factorial : ℝ) * ((m - x.1).factorial : ℝ) = (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x.1 ≤ m)
   have hch2 : (x.1.choose x.2 : ℝ) * (x.2.factorial : ℝ) * ((x.1 - x.2).factorial : ℝ) = (x.1.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x.2 ≤ x.1)
   have hcoeff : ((m.choose x.1 * x.1.choose x.2 : ℕ) : ℝ) = (m.factorial : ℝ) / ((x.2.factorial : ℝ) * ((x.1 - x.2).factorial : ℝ) * ((m - x.1).factorial : ℝ)) := by
    push_cast; rw [eq_div_iff (by positivity)]
    calc (m.choose x.1 : ℝ) * (x.1.choose x.2 : ℝ) *
            ((x.2.factorial : ℝ) * ((x.1 - x.2).factorial : ℝ) * ((m - x.1).factorial : ℝ))
        = (m.choose x.1 : ℝ) * ((x.1.choose x.2 : ℝ) * (x.2.factorial : ℝ) * ((x.1 - x.2).factorial : ℝ)) *
            ((m - x.1).factorial : ℝ) := by ring
      _ = (m.choose x.1 : ℝ) * (x.1.factorial : ℝ) * ((m - x.1).factorial : ℝ) := by rw [hch2]
      _ = (m.factorial : ℝ) := hch1
   rw [← hcoeff]; push_cast; rfl

lemma inner_Lvec_Lvec (m : ℕ) (u w : Fin 3 → ℝ) :
 ⟪Lvec m u, Lvec m w⟫_ℂ =
  (m.factorial : ℂ) * (((u 0 * w 0 + u 1 * w 1 + u 2 * w 2 : ℝ) : ℂ) ^ m) := by
 rw [inner_Lvec, ePoly]; simp only [ofReal_add, ofReal_mul]; rw [trinomial_theorem]; congr 1; refine sum_congr rfl fun p _ ↦ ?_
 have hsq : ((Real.sqrt (mfact p) : ℝ) : ℂ) * ((Real.sqrt (mfact p) : ℝ) : ℂ) = ((mfact p : ℝ) : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt (mfact_pos p).le]
 simp only [Lvec, WithLp.ofLp_toLp, ofReal_div, ofReal_natCast]; rw [mul_pow, mul_pow, mul_pow]
 have hdiv : ((m.factorial : ℂ) / (Real.sqrt (mfact p) : ℂ)) / (Real.sqrt (mfact p) : ℂ) = (m.factorial : ℂ) / (mfact p : ℂ) := by rw [div_div, hsq]
 calc ((m.factorial : ℂ) / ↑(Real.sqrt (mfact p)) *
         (↑(w 0) ^ p.1 0 * ↑(w 1) ^ p.1 1 * ↑(w 2) ^ p.1 2)) / ↑(Real.sqrt (mfact p)) *
         (↑(u 0) ^ p.1 0 * ↑(u 1) ^ p.1 1 * ↑(u 2) ^ p.1 2)
     = ((m.factorial : ℂ) / ↑(Real.sqrt (mfact p)) / ↑(Real.sqrt (mfact p))) *
         ((↑(u 0) ^ p.1 0 * ↑(w 0) ^ p.1 0) * (↑(u 1) ^ p.1 1 * ↑(w 1) ^ p.1 1) *
           (↑(u 2) ^ p.1 2 * ↑(w 2) ^ p.1 2)) := by ring
   _ = (m.factorial : ℂ) / ↑(mfact p) *
         ((↑(u 0) ^ p.1 0 * ↑(w 0) ^ p.1 0) * (↑(u 1) ^ p.1 1 * ↑(w 1) ^ p.1 1) *
           (↑(u 2) ^ p.1 2 * ↑(w 2) ^ p.1 2)) := by rw [hdiv]

lemma complex_poly_eq_zero_of_eval_real {d : ℕ} (c : ℕ → ℂ)
 (h : ∀ x : ℝ, ∑ k ∈ range (d + 1), c k * (x : ℂ) ^ k = 0) :
 ∀ k ≤ d, c k = 0 := by
 let P : Polynomial ℂ := ∑ k ∈ range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k
 have hP_eval : ∀ x : ℝ, P.eval (x : ℂ) = 0 := by intro x; simp [P, Polynomial.eval_finsetSum, h x]
 have hP0 : P = 0 := by
  by_contra hne
  have hinf : Set.Infinite ((fun x : ℝ ↦ (x : ℂ)) '' Set.univ) := infinite_univ.image Complex.ofReal_injective.injOn
  have hsub : ((fun x : ℝ ↦ (x : ℂ)) '' Set.univ) ⊆ (P.roots.toFinset : Set ℂ) := by rintro _ ⟨x, -, rfl⟩; simp [Polynomial.mem_roots hne, hP_eval x]
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
 intro k hk; have hc := congr_arg (fun Q : Polynomial ℂ ↦ Q.coeff k) hP0
 simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc; rw [sum_ite_eq (range (d + 1)) k c, if_pos (fmr.mpr (by omega))] at hc
 exact hc

lemma evalPoly_injective {m : ℕ} {v : FSpace m}
 (hv : ∀ u : Fin 3 → ℝ, ePoly m v u = 0) : v = 0 := by
 let c : ℕ → ℕ → ℕ → ℂ := fun i j k ↦
  if h : i + j + k = m then
   let p : MIdx m := ⟨![i, j, k], by simp only [f3_0, f3_1, f3_2]; exact h⟩; v p / ((Real.sqrt (mfact p) : ℝ) : ℂ)
  else 0
 have h4 : ∀ x y z : ℝ, ∑ i ∈ range (m + 1), (∑ j ∈ range (m + 1), (∑ k ∈ range (m + 1), c i j k * (z : ℂ) ^ k) * (y : ℂ) ^ j) * (x : ℂ) ^ i = 0 := by
  intro x y z; have h0 := hv ![x, y, z]; rw [ePoly] at h0; rw [← h0]
  have h3 :
   ∑ i ∈ range (m + 1), (∑ j ∈ range (m + 1), (∑ k ∈ range (m + 1), c i j k * (z : ℂ) ^ k) * (y : ℂ) ^ j) * (x : ℂ) ^ i =
   ∑ q ∈ (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)),
    c q.1 q.2.1 q.2.2 * ((x : ℂ) ^ q.1 * (y : ℂ) ^ q.2.1 * (z : ℂ) ^ q.2.2) := by
   rw [sum_product, sum_congr rfl fun i _ ↦ sum_product _ _ _]; refine sum_congr rfl fun i _ ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_mul, sum_mul]
   refine sum_congr rfl fun k _ ↦ by ring
  rw [h3]
  have hfilt :
   ∑ q ∈ (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)), c q.1 q.2.1 q.2.2 * ((x : ℂ) ^ q.1 * (y : ℂ) ^ q.2.1 * (z : ℂ) ^ q.2.2) =
   ∑ q ∈ ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter (fun q ↦ q.1 + q.2.1 + q.2.2 = m)),
    c q.1 q.2.1 q.2.2 * ((x : ℂ) ^ q.1 * (y : ℂ) ^ q.2.1 * (z : ℂ) ^ q.2.2) := by
   symm
   refine sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
   simp only [mem_filter, not_and] at hq; have hne : q.1 + q.2.1 + q.2.2 ≠ m := hq (by assumption); simp [c, hne]
  rw [hfilt]; symm; refine sum_bij (fun (p : MIdx m) _ ↦ (p.1 0, p.1 1, p.1 2)) ?_ ?_ ?_ ?_
  · intro p _; have hp := p.2; simp only [mem_filter, mem_product, fmr]; exact ⟨⟨by omega, by omega, by omega⟩, hp⟩
  · intro p1 _ p2 _ h; have h0 : p1.1 0 = p2.1 0 := congr_arg Prod.fst h; have h1 : p1.1 1 = p2.1 1 := congr_arg (fun t ↦ t.2.1) h; have h2 : p1.1 2 = p2.1 2 := congr_arg (fun t ↦ t.2.2) h
    apply Subtype.ext; ext idx; fin_cases idx <;> assumption
  · intro q hq; simp only [mem_filter, mem_product, fmr] at hq; refine ⟨⟨![q.1, q.2.1, q.2.2], by simp [hq.2]⟩, Finset.mem_univ _, by simp⟩
  · intro p _; have hp := p.2
    have hpeq : (⟨![p.1 0, p.1 1, p.1 2], by simp only [f3_0, f3_1, f3_2]; exact hp⟩ : MIdx m) = p := by apply Subtype.ext; ext idx; fin_cases idx <;> rfl
    simp only [c, dif_pos hp, hpeq, f3_0, f3_1, f3_2]
 have hc0 : ∀ i ≤ m, ∀ j ≤ m, ∀ k ≤ m, c i j k = 0 := by
  intro i hi j hj k hk
  have h1 : ∀ y z : ℝ, ∑ j' ∈ range (m + 1), (∑ k' ∈ range (m + 1), c i j' k' * (z : ℂ) ^ k') * (y : ℂ) ^ j' = 0 := by intro y z; exact complex_poly_eq_zero_of_eval_real _ (fun x ↦ h4 x y z) i hi
  have h2 : ∀ z : ℝ, ∑ k' ∈ range (m + 1), c i j k' * (z : ℂ) ^ k' = 0 := by intro z; exact complex_poly_eq_zero_of_eval_real _ (fun y ↦ h1 y z) j hj
  exact complex_poly_eq_zero_of_eval_real _ h2 k hk
 ext p
 have hp := p.2
 have hpeq : (⟨![p.1 0, p.1 1, p.1 2], by simp only [f3_0, f3_1, f3_2]; exact hp⟩ : MIdx m) = p := by apply Subtype.ext; ext idx; fin_cases idx <;> rfl
 have h0 := hc0 (p.1 0) (by omega) (p.1 1) (by omega) (p.1 2) (by omega); simp only [c, dif_pos hp, hpeq] at h0
 have h5 : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
 exact (div_eq_zero_iff.mp h0).resolve_right h5

lemma span_Lvec_eq_top (m : ℕ) : Submodule.span ℂ (Set.range (Lvec m)) = ⊤ := by
 have horth : (Submodule.span ℂ (Set.range (Lvec m)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; rw [Submodule.mem_orthogonal] at hv; apply evalPoly_injective; intro u; have h0 := hv (Lvec m u) (Submodule.subset_span ⟨u, rfl⟩); rw [inner_Lvec] at h0
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  exact (mul_eq_zero.mp h0).resolve_left hmf
 have := Submodule.orthogonal_orthogonal (Submodule.span ℂ (Set.range (Lvec m))); rw [horth, Submodule.bot_orthogonal_eq_top] at this; exact this.symm

lemma dot_mulVec_of_orth {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (u w : Fin 3 → ℝ) :
 (R *ᵥ u) 0 * (R *ᵥ w) 0 + (R *ᵥ u) 1 * (R *ᵥ w) 1 + (R *ᵥ u) 2 * (R *ᵥ w) 2 =
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
 have hdot : dotProduct (R *ᵥ u) (R *ᵥ w) = dotProduct u w := by rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
 simpa [dotProduct, Fin.sum_univ_three] using hdot

lemma exists_orth_action' (m : ℕ) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
 ∃ U : FSpace m →ₗ[ℂ] FSpace m,
  (∀ u : Fin 3 → ℝ, U (Lvec m u) = Lvec m (R *ᵥ u)) ∧
  (∀ v w : FSpace m, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ) := by
 have hsp := span_Lvec_eq_top m; obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℂ (Set.range (Lvec m)); rw [hsp] at hs_sp
 let b : Module.Basis s ℂ (FSpace m) :=
  Module.Basis.mk hs_li (le_of_eq (by rw [Subtype.range_coe, hs_sp]))
 let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
 have h5 : ∀ i : s, b i ∈ Set.range (Lvec m) := fun i ↦ by
  simpa [b] using hs_sub i.2
 choose u_b hu_b using h5
 let U : FSpace m →ₗ[ℂ] FSpace m := b.constr ℂ (fun i ↦ Lvec m (R *ᵥ u_b i)); have hU_b : ∀ i, U (b i) = Lvec m (R *ᵥ u_b i) := fun i ↦ b.constr_basis ℂ (fun j ↦ Lvec m (R *ᵥ u_b j)) i
 have h2 : ∀ i j, ⟪U (b i), U (b j)⟫_ℂ = ⟪b i, b j⟫_ℂ := by intro i j; rw [hU_b i, hU_b j, ← hu_b i, ← hu_b j, inner_Lvec_Lvec, inner_Lvec_Lvec, dot_mulVec_of_orth hR]
 have h1 : ∀ v w : FSpace m, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ := by
  intro v w; rw [← b.sum_repr v, ← b.sum_repr w]; simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]; refine sum_congr rfl fun i _ ↦ ?_; congr 1; refine sum_congr rfl fun j _ ↦ ?_
  rw [h2 j i]
 have hU_inj : Function.Injective U := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have h0 : ⟪v, v⟫_ℂ = 0 := by rw [← h1 v v, hv, inner_zero_left]
  exact inner_self_eq_zero.mp h0
 have hU_surj : Function.Surjective U := LinearMap.injective_iff_surjective.mp hU_inj
 have h4 : ∀ u : Fin 3 → ℝ, U (Lvec m u) = Lvec m (R *ᵥ u) := by
  intro u
  have h6 : ∀ i : s, ⟪U (b i), U (Lvec m u) - Lvec m (R *ᵥ u)⟫_ℂ = 0 := by intro i; rw [inner_sub_right, h1, hU_b i, ← hu_b i, inner_Lvec_Lvec, inner_Lvec_Lvec, dot_mulVec_of_orth hR, sub_self]
  have h3 : ∀ x : FSpace m, ⟪x, U (Lvec m u) - Lvec m (R *ᵥ u)⟫_ℂ = 0 := by
   intro x; obtain ⟨y, rfl⟩ := hU_surj x; rw [← b.sum_repr y, map_sum, sum_inner]; refine sum_eq_zero fun i _ ↦ ?_; rw [map_smul, inner_smul_left, h6 i, mul_zero]
  exact sez.mp (inner_self_eq_zero.mp (h3 _))
 exact ⟨U, h4, h1⟩

lemma evalPoly_orth_action (m : ℕ) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
 {U : FSpace m →ₗ[ℂ] FSpace m}
 (hUL : ∀ u, U (Lvec m u) = Lvec m (R *ᵥ u))
 (hUI : ∀ v w, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ)
 (v : FSpace m) (u : Fin 3 → ℝ) :
 ePoly m (U v) u = ePoly m v (Rᵀ *ᵥ u) := by
 have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
 have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
 apply mul_left_cancel₀ hmf
 rw [← inner_Lvec, ← inner_Lvec]
 calc ⟪Lvec m u, U v⟫_ℂ
     = ⟪Lvec m (R *ᵥ (Rᵀ *ᵥ u)), U v⟫_ℂ := by rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
   _ = ⟪U (Lvec m (Rᵀ *ᵥ u)), U v⟫_ℂ := by rw [hUL]
   _ = ⟪Lvec m (Rᵀ *ᵥ u), v⟫_ℂ := hUI _ _

noncomputable def mR2 (m : ℕ) (hm : 2 ≤ m) : FSpace (m - 2) →ₗ[ℂ] FSpace m where
 toFun v := WithLp.toLp 2 (fun p : MIdx m ↦ ((Real.sqrt (mfact p) : ℝ) : ℂ) * ( (if h0 : 2 ≤ p.1 0 then
    let q : MIdx (m - 2) := ⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩; v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)
   else 0) +
   (if h1 : 2 ≤ p.1 1 then
    let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩; v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)
   else 0) +
   (if h2 : 2 ≤ p.1 2 then
    let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩; v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)
   else 0)))
 map_add' v w := by
  ext p
  simp only [PiLp.add_apply]; split_ifs <;> ring
 map_smul' c v := by
  ext p
  simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

lemma evalPoly_mulR2 (m : ℕ) (hm : 2 ≤ m) (v : FSpace (m - 2)) (u : Fin 3 → ℝ) :
 ePoly m (mR2 m hm v) u =
  ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2) * ePoly (m - 2) v u := by
 rw [ePoly]
 have hsimp : ∀ p : MIdx m,
  (mR2 m hm v p / ((Real.sqrt (mfact p) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2) =
  (if h0 : 2 ≤ p.1 0 then
   let q : MIdx (m - 2) := ⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) +
  (if h1 : 2 ≤ p.1 1 then
   let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) +
  (if h2 : 2 ≤ p.1 2 then
   let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) := by
  intro p
  have hne : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
  simp only [mR2, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, mul_div_cancel_left₀ _ hne]; split_ifs <;> ring
 rw [sum_congr rfl fun p _ ↦ hsimp p, sum_add_distrib, sum_add_distrib]
 have hs0 :
  ∑ p : MIdx m, (if h0 : 2 ≤ p.1 0 then
   let q : MIdx (m - 2) := ⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) = (u 0 : ℂ) ^ 2 * ePoly (m - 2) v u := by
  rw [ePoly, mul_sum]
  rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ 2 ≤ p.1 0) (fun p _ hp ↦ by
   by_contra h; exact hp (dif_neg h))]
  symm
  refine sum_bij (fun (q : MIdx (m - 2)) _ ↦
   ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩) ?_ ?_ ?_ ?_
  · intro q _; simp
  · intro q1 _ q2 _ h; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1; have h2 := congr_fun (congr_arg Subtype.val h) 2
    simp only [f3_0, f3_1, f3_2] at h0 h1 h2; apply Subtype.ext; ext idx; fin_cases idx <;> dsimp <;> omega
  · intro p hp; rw [mem_filter] at hp; refine ⟨⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩, Finset.mem_univ _, ?_⟩; apply Subtype.ext; ext idx; fin_cases idx <;> (simp [f3_2]; try omega)
  · intro q _
    have h2 : 2 ≤ (![q.1 0 + 2, q.1 1, q.1 2] : Fin 3 → ℕ) 0 := by simp
    rw [dif_pos h2]
    have hqeq : (⟨![(![q.1 0 + 2, q.1 1, q.1 2] : Fin 3 → ℕ) 0 - 2, (![q.1 0 + 2, q.1 1, q.1 2] : Fin 3 → ℕ) 1, (![q.1 0 + 2, q.1 1, q.1 2] : Fin 3 → ℕ) 2], by have := q.2; simp; omega⟩ : MIdx (m - 2)) = q := by
     apply Subtype.ext; ext idx; fin_cases idx <;> simp [f3_2]
    dsimp only; rw [hqeq]; simp only [f3_0, f3_1, f3_2, pow_add]; ring
 have hs1 :
  ∑ p : MIdx m, (if h1 : 2 ≤ p.1 1 then
   let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) = (u 1 : ℂ) ^ 2 * ePoly (m - 2) v u := by
  rw [ePoly, mul_sum]
  rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ 2 ≤ p.1 1) (fun p _ hp ↦ by
   by_contra h; exact hp (dif_neg h))]
  symm
  refine sum_bij (fun (q : MIdx (m - 2)) _ ↦
   ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩) ?_ ?_ ?_ ?_
  · intro q _; simp
  · intro q1 _ q2 _ h; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1; have h2 := congr_fun (congr_arg Subtype.val h) 2
    simp only [f3_0, f3_1, f3_2] at h0 h1 h2; apply Subtype.ext; ext idx; fin_cases idx <;> dsimp <;> omega
  · intro p hp; rw [mem_filter] at hp; refine ⟨⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩, Finset.mem_univ _, ?_⟩; apply Subtype.ext; ext idx; fin_cases idx <;> (simp [f3_2]; try omega)
  · intro q _
    have h2 : 2 ≤ (![q.1 0, q.1 1 + 2, q.1 2] : Fin 3 → ℕ) 1 := by simp
    rw [dif_pos h2]
    have hqeq : (⟨![(![q.1 0, q.1 1 + 2, q.1 2] : Fin 3 → ℕ) 0, (![q.1 0, q.1 1 + 2, q.1 2] : Fin 3 → ℕ) 1 - 2, (![q.1 0, q.1 1 + 2, q.1 2] : Fin 3 → ℕ) 2], by have := q.2; simp; omega⟩ : MIdx (m - 2)) = q := by
     apply Subtype.ext; ext idx; fin_cases idx <;> simp [f3_2]
    dsimp only; rw [hqeq]; simp only [f3_0, f3_1, f3_2, pow_add]; ring
 have hs2 :
  ∑ p : MIdx m, (if h2 : 2 ≤ p.1 2 then
   let q : MIdx (m - 2) := ⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩; (v q / ((Real.sqrt (mfact q) : ℝ) : ℂ)) * ((u 0 : ℂ) ^ p.1 0 * (u 1 : ℂ) ^ p.1 1 * (u 2 : ℂ) ^ p.1 2)
  else 0) = (u 2 : ℂ) ^ 2 * ePoly (m - 2) v u := by
  rw [ePoly, mul_sum]
  rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ 2 ≤ p.1 2) (fun p _ hp ↦ by
   by_contra h; exact hp (dif_neg h))]
  symm
  refine sum_bij (fun (q : MIdx (m - 2)) _ ↦
   ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩) ?_ ?_ ?_ ?_
  · intro q _; simp
  · intro q1 _ q2 _ h; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1; have h2 := congr_fun (congr_arg Subtype.val h) 2
    simp only [f3_0, f3_1, f3_2] at h0 h1 h2; apply Subtype.ext; ext idx; fin_cases idx <;> dsimp <;> omega
  · intro p hp; rw [mem_filter] at hp; refine ⟨⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩, Finset.mem_univ _, ?_⟩; apply Subtype.ext; ext idx; fin_cases idx <;> (simp [f3_2]; try omega)
  · intro q _
    have h2 : 2 ≤ (![q.1 0, q.1 1, q.1 2 + 2] : Fin 3 → ℕ) 2 := by simp [f3_2]
    rw [dif_pos h2]
    have hqeq : (⟨![(![q.1 0, q.1 1, q.1 2 + 2] : Fin 3 → ℕ) 0, (![q.1 0, q.1 1, q.1 2 + 2] : Fin 3 → ℕ) 1, (![q.1 0, q.1 1, q.1 2 + 2] : Fin 3 → ℕ) 2 - 2], by have := q.2; simp; omega⟩ : MIdx (m - 2)) = q := by
     apply Subtype.ext; ext idx; fin_cases idx <;> simp [f3_2]
    dsimp only; rw [hqeq]; simp only [f3_0, f3_1, f3_2, pow_add]; ring
 rw [hs0, hs1, hs2]; ring

noncomputable def hSub (m : ℕ) : Submodule ℂ (FSpace m) :=
 if h : 2 ≤ m then (LinearMap.range (mR2 m h))ᗮ else ⊤

lemma mem_harmSub_iff (m : ℕ) (hm : 2 ≤ m) (w : FSpace m) :
 w ∈ hSub m ↔ ∀ q : MIdx (m - 2),
  let p0 : MIdx m := ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩; let p1 : MIdx m := ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩
  let p2 : MIdx m := ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩; ((q.1 0 + 2) * (q.1 0 + 1) : ℂ) * (w p0 / ((Real.sqrt (mfact p0) : ℝ) : ℂ)) +
  ((q.1 1 + 2) * (q.1 1 + 1) : ℂ) * (w p1 / ((Real.sqrt (mfact p1) : ℝ) : ℂ)) +
  ((q.1 2 + 2) * (q.1 2 + 1) : ℂ) * (w p2 / ((Real.sqrt (mfact p2) : ℝ) : ℂ)) = 0 := by
 simp only [hSub, dif_pos hm, Submodule.mem_orthogonal, LinearMap.mem_range]
 have hsingle : ∀ q : MIdx (m - 2),
  let p0 : MIdx m := ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩; let p1 : MIdx m := ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩
  let p2 : MIdx m := ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩; ⟪mR2 m hm (EuclideanSpace.single q (1 : ℂ)), w⟫_ℂ =
  ((Real.sqrt (mfact q) : ℝ) : ℂ) * ( ((q.1 0 + 2) * (q.1 0 + 1) : ℂ) * (w p0 / ((Real.sqrt (mfact p0) : ℝ) : ℂ)) + ((q.1 1 + 2) * (q.1 1 + 1) : ℂ) * (w p1 / ((Real.sqrt (mfact p1) : ℝ) : ℂ)) +
   ((q.1 2 + 2) * (q.1 2 + 1) : ℂ) * (w p2 / ((Real.sqrt (mfact p2) : ℝ) : ℂ))) := by
  intro q; let p0 : MIdx m := ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩
  let p1 : MIdx m := ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩; let p2 : MIdx m := ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩
  rw [PiLp.inner_apply]; simp only [mR2, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, map_add, conj_ofReal, mul_add, add_mul, sum_add_distrib]
  have h5 : ∀ (p : MIdx m),
   w p * (((Real.sqrt (mfact p) : ℝ) : ℂ) * (starRingEnd ℂ (if h0 : 2 ≤ p.1 0 then
     let q' : MIdx (m - 2) := ⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩; EuclideanSpace.single q (1 : ℂ) q' / ((Real.sqrt (mfact q') : ℝ) : ℂ)
    else 0))) =
   if p = p0 then w p0 * (((Real.sqrt (mfact p0) : ℝ) : ℂ) / ((Real.sqrt (mfact q) : ℝ) : ℂ)) else 0 := by
   intro p
   by_cases h0 : 2 ≤ p.1 0
   · rw [dif_pos h0]; set q' : MIdx (m - 2) := ⟨![p.1 0 - 2, p.1 1, p.1 2], by have := p.2; simp; omega⟩; dsimp only
     by_cases hqp : p = p0
     · subst hqp
       have hqeq : q' = q := by apply Subtype.ext; ext idx; fin_cases idx <;> simp [q', p0, f3_2]
       rw [if_pos rfl, hqeq, PiLp.single_apply, if_pos rfl, map_div₀, map_one, conj_ofReal]; ring
     · have hqne : q' ≠ q := by
        intro h; apply hqp; have h_0 := congr_fun (congr_arg Subtype.val h) 0; have h_1 := congr_fun (congr_arg Subtype.val h) 1
        have h_2 := congr_fun (congr_arg Subtype.val h) 2; simp only [q', f3_0, f3_1, f3_2] at h_0 h_1 h_2; apply Subtype.ext; ext idx; fin_cases idx <;> simp [p0, f3_2] <;> omega
       rw [if_neg hqp, PiLp.single_apply, if_neg hqne]; simp
   · rw [dif_neg h0, if_neg]
     · simp
     · intro heq; subst heq; exact h0 (by simp [p0])
  have h4 : ∀ (p : MIdx m),
   w p * (((Real.sqrt (mfact p) : ℝ) : ℂ) * (starRingEnd ℂ (if h1 : 2 ≤ p.1 1 then
     let q' : MIdx (m - 2) := ⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩; EuclideanSpace.single q (1 : ℂ) q' / ((Real.sqrt (mfact q') : ℝ) : ℂ)
    else 0))) =
   if p = p1 then w p1 * (((Real.sqrt (mfact p1) : ℝ) : ℂ) / ((Real.sqrt (mfact q) : ℝ) : ℂ)) else 0 := by
   intro p
   by_cases h1 : 2 ≤ p.1 1
   · rw [dif_pos h1]; set q' : MIdx (m - 2) := ⟨![p.1 0, p.1 1 - 2, p.1 2], by have := p.2; simp; omega⟩; dsimp only
     by_cases hqp : p = p1
     · subst hqp
       have hqeq : q' = q := by apply Subtype.ext; ext idx; fin_cases idx <;> simp [q', p1, f3_2]
       rw [if_pos rfl, hqeq, PiLp.single_apply, if_pos rfl, map_div₀, map_one, conj_ofReal]; ring
     · have hqne : q' ≠ q := by
        intro h; apply hqp; have h_0 := congr_fun (congr_arg Subtype.val h) 0; have h_1 := congr_fun (congr_arg Subtype.val h) 1
        have h_2 := congr_fun (congr_arg Subtype.val h) 2; simp only [q', f3_0, f3_1, f3_2] at h_0 h_1 h_2; apply Subtype.ext; ext idx; fin_cases idx <;> simp [p1, f3_2] <;> omega
       rw [if_neg hqp, PiLp.single_apply, if_neg hqne]; simp
   · rw [dif_neg h1, if_neg]
     · simp
     · intro heq; subst heq; exact h1 (by simp [p1])
  have h3 : ∀ (p : MIdx m),
   w p * (((Real.sqrt (mfact p) : ℝ) : ℂ) * (starRingEnd ℂ (if h2 : 2 ≤ p.1 2 then
     let q' : MIdx (m - 2) := ⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩; EuclideanSpace.single q (1 : ℂ) q' / ((Real.sqrt (mfact q') : ℝ) : ℂ)
    else 0))) =
   if p = p2 then w p2 * (((Real.sqrt (mfact p2) : ℝ) : ℂ) / ((Real.sqrt (mfact q) : ℝ) : ℂ)) else 0 := by
   intro p
   by_cases h2 : 2 ≤ p.1 2
   · rw [dif_pos h2]; set q' : MIdx (m - 2) := ⟨![p.1 0, p.1 1, p.1 2 - 2], by have := p.2; simp; omega⟩; dsimp only
     by_cases hqp : p = p2
     · subst hqp
       have hqeq : q' = q := by apply Subtype.ext; ext idx; fin_cases idx <;> simp [q', p2, f3_2]
       rw [if_pos rfl, hqeq, PiLp.single_apply, if_pos rfl, map_div₀, map_one, conj_ofReal]; ring
     · have hqne : q' ≠ q := by
        intro h; apply hqp; have h_0 := congr_fun (congr_arg Subtype.val h) 0; have h_1 := congr_fun (congr_arg Subtype.val h) 1
        have h_2 := congr_fun (congr_arg Subtype.val h) 2; simp only [q', f3_0, f3_1, f3_2] at h_0 h_1 h_2; apply Subtype.ext; ext idx; fin_cases idx <;> simp [p2, f3_2] <;> omega
       rw [if_neg hqp, PiLp.single_apply, if_neg hqne]; simp
   · rw [dif_neg h2, if_neg]
     · simp
     · intro heq; subst heq; exact h2 (by simp [p2, f3_2])
  have hsum0 := sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ h5 p; have hsum1 := sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ h4 p; have hsum2 := sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ h3 p; rw [hsum0, hsum1, hsum2]
  simp only [sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmf0 : mfact p0 = ((q.1 0 + 2 : ℕ) : ℝ) * ((q.1 0 + 1 : ℕ) : ℝ) * mfact q := by
   simp only [mfact, p0, f3_0, f3_1, f3_2]; have h1 : (q.1 0 + 2).factorial = (q.1 0 + 2) * (q.1 0 + 1).factorial := rfl
   have h2 : (q.1 0 + 1).factorial = (q.1 0 + 1) * (q.1 0).factorial := rfl; rw [h1, h2]; push_cast; ring
  have hmf1 : mfact p1 = ((q.1 1 + 2 : ℕ) : ℝ) * ((q.1 1 + 1 : ℕ) : ℝ) * mfact q := by
   simp only [mfact, p1, f3_0, f3_1, f3_2]; have h1 : (q.1 1 + 2).factorial = (q.1 1 + 2) * (q.1 1 + 1).factorial := rfl
   have h2 : (q.1 1 + 1).factorial = (q.1 1 + 1) * (q.1 1).factorial := rfl; rw [h1, h2]; push_cast; ring
  have hmf2 : mfact p2 = ((q.1 2 + 2 : ℕ) : ℝ) * ((q.1 2 + 1 : ℕ) : ℝ) * mfact q := by
   simp only [mfact, p2, f3_0, f3_1, f3_2]; have h1 : (q.1 2 + 2).factorial = (q.1 2 + 2) * (q.1 2 + 1).factorial := rfl
   have h2 : (q.1 2 + 1).factorial = (q.1 2 + 1) * (q.1 2).factorial := rfl; rw [h1, h2]; push_cast; ring
  have hratio : ∀ (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) (c : ℝ),
   r = c * s → ((Real.sqrt r : ℝ) : ℂ) / ((Real.sqrt s : ℝ) : ℂ) =
    ((Real.sqrt s : ℝ) : ℂ) * ((c : ℂ) / ((Real.sqrt r : ℝ) : ℂ)) := by
   intro r hr s hs c hEq
   have hsr : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
   have hss : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
   have h8 : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt hr.le]
   have h7 : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt hs.le]
   have hEqc : (r : ℂ) = (c : ℂ) * (s : ℂ) := by exact_mod_cast hEq
   field_simp [hsr, hss]; rw [sq, sq, h8, h7, hEqc]; ring
  have hr0 := hratio _ (mfact_pos p0) _ (mfact_pos q) _ hmf0; have hr1 := hratio _ (mfact_pos p1) _ (mfact_pos q) _ hmf1; have hr2 := hratio _ (mfact_pos p2) _ (mfact_pos q) _ hmf2; rw [hr0, hr1, hr2]; push_cast; ring
 constructor
 · intro hw q; have h0 := hw (mR2 m hm (EuclideanSpace.single q 1)) ⟨EuclideanSpace.single q 1, rfl⟩; rw [hsingle q] at h0
   have hsq : ((Real.sqrt (mfact q) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos q)).ne'
   exact (mul_eq_zero.mp h0).resolve_left hsq
 · intro hw u hu; rcases hu with ⟨v, rfl⟩
   have h6 : v = ∑ q : MIdx (m - 2), v q • EuclideanSpace.single q (1 : ℂ) := by
    ext q'
    simp [Pi.single_apply]
   rw [h6, map_sum, sum_inner]; refine sum_eq_zero fun q _ ↦ ?_; rw [map_smul, inner_smul_left, hsingle q, hw q, mul_zero, mul_zero]

noncomputable def zV (m : ℕ) : FSpace m :=
 WithLp.toLp 2 (fun p : MIdx m ↦ if Even (p.1 0) ∧ Even (p.1 1) then
   let a := p.1 0 / 2; let b := p.1 1 / 2; ((Real.sqrt (mfact p) : ℝ) : ℂ) * ((zC m (a + b) * ((a + b).choose a : ℝ) : ℝ) : ℂ)
  else 0)

lemma evalPoly_zonalVec (m : ℕ) (u : Fin 3 → ℝ) :
 ePoly m (zV m) u =
  ∑ j ∈ range (m / 2 + 1),
   (zC m j : ℂ) * (((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) ^ j * (u 2 : ℂ) ^ (m - 2 * j)) := by
 rw [ePoly]
 have hRHS :
  ∑ j ∈ range (m / 2 + 1), (zC m j : ℂ) * (((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) ^ j * (u 2 : ℂ) ^ (m - 2 * j)) =
  ∑ j ∈ range (m / 2 + 1), ∑ a ∈ range (j + 1),
   ((zC m j * (j.choose a : ℝ) : ℝ) : ℂ) *
    ((u 0 : ℂ) ^ (2 * a) * (u 1 : ℂ) ^ (2 * (j - a)) * (u 2 : ℂ) ^ (m - 2 * j)) := by
  refine sum_congr rfl fun j _ ↦ ?_
  rw [add_pow ((u 0 : ℂ) ^ 2) ((u 1 : ℂ) ^ 2) j, sum_mul, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_; rw [← pow_mul, ← pow_mul, mul_comm 2 a, mul_comm 2 (j - a)]; push_cast; ring
 rw [hRHS, sum_sigma' (s := range (m / 2 + 1)) (t := fun j ↦ range (j + 1))]
 rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ Even (p.1 0) ∧ Even (p.1 1))
  (fun p _ hp ↦ by by_contra h; exact hp (by simp [zV, h]))]
 symm
 refine sum_bij
  (fun (x : Σ _ : ℕ, ℕ) hx ↦
   ⟨![2 * x.2, 2 * (x.1 - x.2), m - 2 * x.1], by
    rw [mem_sigma, fmr, fmr] at hx; simp only [f3_0, f3_1, f3_2]
    omega⟩)
  ?_ ?_ ?_ ?_
 · intro x hx; rw [mem_filter]; exact ⟨Finset.mem_univ _, ⟨⟨x.2, by simp; omega⟩, ⟨x.1 - x.2, by simp; omega⟩⟩⟩
 · intro x1 hx1 x2 hx2 h; rw [mem_sigma, fmr, fmr] at hx1 hx2; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1
   simp only [f3_0, f3_1] at h0 h1; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; dsimp at h0 h1 hx1 hx2
   have he1 : b1 = b2 := by omega
   have he2 : a1 = a2 := by omega
   subst he1; subst he2; rfl
 · intro p hp; rw [mem_filter] at hp; rcases hp.2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; have hp2 := p.2; refine ⟨⟨a + b, a⟩, ?_, ?_⟩
   · rw [mem_sigma, fmr, fmr]; dsimp only; omega
   · apply Subtype.ext; ext idx; fin_cases idx <;> (simp [f3_2]; try omega)
 · intro x hx; rw [mem_sigma, fmr, fmr] at hx; set p : MIdx m := ⟨![2 * x.2, 2 * (x.1 - x.2), m - 2 * x.1], by simp only [f3_0, f3_1, f3_2]; omega⟩
   have hev : Even (p.1 0) ∧ Even (p.1 1) := ⟨⟨x.2, by simp [p]; omega⟩, ⟨x.1 - x.2, by simp [p]; omega⟩⟩
   have hne : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
   simp only [zV, WithLp.ofLp_toLp, if_pos hev, mul_div_cancel_left₀ _ hne]
   have hsum : p.1 0 / 2 + p.1 1 / 2 = x.1 := by simp [p]; omega
   have ha : p.1 0 / 2 = x.2 := by simp [p]
   rw [hsum, ha]; simp [p, f3_2]

lemma zonalVec_mem_harmSub (m : ℕ) : zV m ∈ hSub m := by
 by_cases hm : 2 ≤ m
 · rw [mem_harmSub_iff m hm]; intro q; dsimp only; set p0 : MIdx m := ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩; set p1 : MIdx m := ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩
   set p2 : MIdx m := ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩
   have hdiv : ∀ p : MIdx m,
    zV m p / ((Real.sqrt (mfact p) : ℝ) : ℂ) =
    if Even (p.1 0) ∧ Even (p.1 1) then
     ((zC m (p.1 0 / 2 + p.1 1 / 2) * ((p.1 0 / 2 + p.1 1 / 2).choose (p.1 0 / 2) : ℝ) : ℝ) : ℂ)
    else 0 := by
    intro p
    have hne : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
    simp only [zV, WithLp.ofLp_toLp]; split_ifs <;> simp [mul_div_cancel_left₀ _ hne]
   rw [hdiv, hdiv, hdiv]
   by_cases hev : Even (q.1 0) ∧ Even (q.1 1)
   · rcases hev with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
     have hq0 : q.1 0 = 2 * a := by omega
     have hq1 : q.1 1 = 2 * b := by omega
     have hev0 : Even (p0.1 0) ∧ Even (p0.1 1) := ⟨⟨a + 1, by simp [p0]; omega⟩, ⟨b, by simp [p0]; omega⟩⟩; have hev1 : Even (p1.1 0) ∧ Even (p1.1 1) := ⟨⟨a, by simp [p1]; omega⟩, ⟨b + 1, by simp [p1]; omega⟩⟩
     have hev2 : Even (p2.1 0) ∧ Even (p2.1 1) := ⟨⟨a, by simp [p2]; omega⟩, ⟨b, by simp [p2]; omega⟩⟩; rw [if_pos hev0, if_pos hev1, if_pos hev2]; set j := a + b + 1
     have h2j : 2 * j ≤ m := by have := q.2; omega
     have hq2 : q.1 2 = m - 2 * j := by have := q.2; omega
     have h9 : p0.1 0 / 2 = a + 1 := by simp [p0, hq0]
     have h8 : p0.1 1 / 2 = b := by simp [p0, hq1]
     have h7 : p1.1 0 / 2 = a := by simp [p1, hq0]
     have h6 : p1.1 1 / 2 = b + 1 := by simp [p1, hq1]
     have h5 : p2.1 0 / 2 = a := by simp [p2, hq0]
     have h4 : p2.1 1 / 2 = b := by simp [p2, hq1]
     rw [h9, h8, h7, h6, h5, h4, hq0, hq1, hq2]
     have hsum0 : a + 1 + b = j := by omega
     have hsum1 : a + (b + 1) = j := by omega
     have hsum2 : a + b = j - 1 := by omega
     rw [hsum0, hsum1, hsum2]
     suffices hreal :
      ((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ) * (zC m j * (j.choose (a + 1) : ℝ)) +
      ((2 * b + 2 : ℕ) : ℝ) * ((2 * b + 1 : ℕ) : ℝ) * (zC m j * (j.choose a : ℝ)) +
      ((m - 2 * j + 2 : ℕ) : ℝ) * ((m - 2 * j + 1 : ℕ) : ℝ) * (zC m (j - 1) * ((j - 1).choose a : ℝ)) = 0 by
      have hc : (((((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ) * (zC m j * (j.choose (a + 1) : ℝ)) + ((2 * b + 2 : ℕ) : ℝ) * ((2 * b + 1 : ℕ) : ℝ) * (zC m j * (j.choose a : ℝ)) +
       ((m - 2 * j + 2 : ℕ) : ℝ) * ((m - 2 * j + 1 : ℕ) : ℝ) * (zC m (j - 1) * ((j - 1).choose a : ℝ))) : ℝ) : ℂ) = 0 := by
       exact_mod_cast hreal
      push_cast at hc ⊢; exact hc
     have h14 : ((a + 1 : ℕ) : ℝ) * (j.choose (a + 1) : ℝ) = (j : ℝ) * ((j - 1).choose a : ℝ) := by
      have h : j.choose (a + 1) * (a + 1) = j * (j - 1).choose a := by have := Nat.add_one_mul_choose_eq (j - 1) a; rw [show j - 1 + 1 = j by omega] at this; linarith
      exact_mod_cast by linarith
     have h13 : ((b + 1 : ℕ) : ℝ) * (j.choose a : ℝ) = (j : ℝ) * ((j - 1).choose a : ℝ) := by
      have hsym : j.choose a = j.choose (b + 1) := by rw [← Nat.choose_symm (by omega : a ≤ j)]; congr 1; omega
      have h3 : (j - 1).choose a = (j - 1).choose b := by rw [← Nat.choose_symm (by omega : a ≤ j - 1)]; congr 1; omega
      rw [hsym, h3]
      have h : j.choose (b + 1) * (b + 1) = j * (j - 1).choose b := by have := Nat.add_one_mul_choose_eq (j - 1) b; rw [show j - 1 + 1 = j by omega] at this; linarith
      exact_mod_cast by linarith
     have hrec := zonalCoeff_recurrence m j (by omega) h2j
     have h12 : (a : ℝ) + (b : ℝ) + 1 = (j : ℝ) := by exact_mod_cast rfl
     have hcomb :
      ((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ) * (j.choose (a + 1) : ℝ) +
      ((2 * b + 2 : ℕ) : ℝ) * ((2 * b + 1 : ℕ) : ℝ) * (j.choose a : ℝ) =
      4 * (j : ℝ) ^ 2 * ((j - 1).choose a : ℝ) := by
      push_cast
      have h1 : (2 * (a : ℝ) + 2) * (2 * (a : ℝ) + 1) * (j.choose (a + 1) : ℝ) =
       2 * (2 * (a : ℝ) + 1) * (((a + 1 : ℕ) : ℝ) * (j.choose (a + 1) : ℝ)) := by push_cast; ring
      have h2 : (2 * (b : ℝ) + 2) * (2 * (b : ℝ) + 1) * (j.choose a : ℝ) =
       2 * (2 * (b : ℝ) + 1) * (((b + 1 : ℕ) : ℝ) * (j.choose a : ℝ)) := by push_cast; ring
      rw [h1, h2, h14, h13]; linear_combination 4 * (j : ℝ) * ((j - 1).choose a : ℝ) * h12
     linear_combination zC m j * hcomb + ((j - 1).choose a : ℝ) * hrec
   · have h11 : ¬ (Even (p0.1 0) ∧ Even (p0.1 1)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; apply hev; simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb; exact ⟨⟨a - 1, by omega⟩, ⟨b, by omega⟩⟩
     have hnot1 : ¬ (Even (p1.1 0) ∧ Even (p1.1 1)) := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; apply hev; simp only [p1, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb; exact ⟨⟨a, by omega⟩, ⟨b - 1, by omega⟩⟩
     have h10 : ¬ (Even (p2.1 0) ∧ Even (p2.1 1)) := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; apply hev; simp only [p2, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb; exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩
     simp [h11, hnot1, h10]
 · simp [hSub, hm]

noncomputable def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

lemma rotZ_orth (φ : ℝ) : (rotZ φ)ᵀ * rotZ φ = 1 := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
 · linarith [Real.sin_sq_add_cos_sq φ]
 · ring
 · ring
 · linarith [Real.sin_sq_add_cos_sq φ]

lemma rotZ_mul (φ ψ : ℝ) : rotZ φ * rotZ ψ = rotZ (φ + ψ) := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

lemma rotZ_transpose (φ : ℝ) : (rotZ φ)ᵀ = rotZ (-φ) := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [rotZ, Real.cos_neg, Real.sin_neg]

lemma rotZ_zero : rotZ 0 = 1 := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [rotZ]

noncomputable def rotY (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![Real.cos α, 0, Real.sin α; 0, 1, 0; -Real.sin α, 0, Real.cos α]

lemma rotY_orth (α : ℝ) : (rotY α)ᵀ * rotY α = 1 := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [rotY, Matrix.mul_apply, Fin.sum_univ_three]
 · linarith [Real.sin_sq_add_cos_sq α]
 · ring
 · ring
 · linarith [Real.sin_sq_add_cos_sq α]

lemma eq_smul_zonalVec_of_rotZ_invariant {m : ℕ} {w : FSpace m} (hw : w ∈ hSub m)
 (hinv : ∀ (φ : ℝ) (u : Fin 3 → ℝ), ePoly m w (rotZ φ *ᵥ u) = ePoly m w u) :
 w = ePoly m w ![0, 0, 1] • zV m := by
 let b : ℕ → ℂ := fun j ↦
  if h : 2 * j ≤ m then
   let p : MIdx m := ⟨![2 * j, 0, m - 2 * j], by simp; omega⟩; w p / ((Real.sqrt (mfact p) : ℝ) : ℂ)
  else 0
 have h7 : ∀ x z : ℝ,
  ePoly m w ![x, 0, z] =
   ∑ j ∈ range (m / 2 + 1), b j * ((x : ℂ) ^ (2 * j) * (z : ℂ) ^ (m - 2 * j)) := by
  let c : ℕ → ℂ := fun a ↦
   if h : a ≤ m then
    let p : MIdx m := ⟨![a, 0, m - a], by simp; omega⟩; w p / ((Real.sqrt (mfact p) : ℝ) : ℂ)
   else 0
  have h4 : ∀ x z : ℝ, ePoly m w ![x, 0, z] = ∑ a ∈ range (m + 1), c a * ((x : ℂ) ^ a * (z : ℂ) ^ (m - a)) := by
   intro x z; rw [ePoly]
   rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ p.1 1 = 0)
    (fun p _ hp ↦ by
     by_contra h1
     exact hp (by simp [zero_pow h1]))]
   symm
   refine sum_bij (fun a ha ↦ ⟨![a, 0, m - a], by rw [fmr] at ha; simp; omega⟩)
    ?_ ?_ ?_ ?_
   · intro a ha; simp
   · intro a1 _ a2 _ h; have h0 := congr_fun (congr_arg Subtype.val h) 0; simpa using h0
   · intro p hp; rw [mem_filter] at hp; have hp2 := p.2; refine ⟨p.1 0, fmr.mpr (by omega), ?_⟩; apply Subtype.ext; ext idx; fin_cases idx <;> simp <;> omega
   · intro a ha; rw [fmr] at ha; simp only [c, dif_pos (show a ≤ m by omega), f3_0, f3_1, f3_2, pow_zero, mul_one]
  have hodd : ∀ a ≤ m, Odd a → c a = 0 := by
   intro a ha hodd_a
   have hdiff : ∀ x : ℝ, ∑ k ∈ range (m + 1), (c k * (1 - (-1 : ℂ) ^ k)) * (x : ℂ) ^ k = 0 := by
    intro x
    have hrot : rotZ π *ᵥ ![x, 0, 1] = ![-x, 0, 1] := by ext idx; fin_cases idx <;> simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hpi := hinv π ![x, 0, 1]; rw [hrot, h4 x 1, h4 (-x) 1] at hpi; simp only [ofReal_one] at hpi
    have hsub : (∑ k ∈ range (m + 1), c k * ((x : ℂ) ^ k * (1 : ℂ) ^ (m - k))) - (∑ k ∈ range (m + 1), c k * (((-x : ℝ) : ℂ) ^ k * (1 : ℂ) ^ (m - k))) = 0 := by rw [hpi, sub_self]
    rw [← sum_sub_distrib] at hsub; rw [← hsub]; refine sum_congr rfl fun k _ ↦ ?_
    rw [ofReal_neg, show (- (x : ℂ)) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ k by
     rw [← mul_pow, neg_one_mul]]
    ring
   have h0 := complex_poly_eq_zero_of_eval_real _ hdiff a ha; rw [hodd_a.neg_one_pow] at h0
   have h2 : (1 - (-1 : ℂ)) = 2 := by ring
   rw [h2] at h0; exact (mul_eq_zero.mp h0).resolve_right two_ne_zero
  intro x z; rw [h4 x z]
  rw [← sum_filter_of_ne (p := fun a ↦ Even a) (fun a ha hne ↦ by
   rw [fmr] at ha; by_contra hnot; rw [Nat.not_even_iff_odd] at hnot
   exact hne (by rw [hodd a (by omega) hnot, zero_mul]))]
  symm
  refine sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
  · intro j hj; rw [fmr] at hj; rw [mem_filter, fmr]; exact ⟨by omega, ⟨j, by omega⟩⟩
  · intro j1 _ j2 _ h; omega
  · intro a ha; rw [mem_filter, fmr] at ha; rcases ha.2 with ⟨j, hj⟩; exact ⟨j, fmr.mpr (by omega), by omega⟩
  · intro _ _; rfl
 have h3 : ∀ u : Fin 3 → ℝ,
  ePoly m w u =
   ∑ j ∈ range (m / 2 + 1), b j * (((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) ^ j * (u 2 : ℂ) ^ (m - 2 * j)) := by
  intro u; let r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2); have h14 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
  have h5 : ∃ φ : ℝ, rotZ φ *ᵥ ![r, 0, u 2] = u := by
   by_cases hr0 : r = 0
   · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
     have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
     refine ⟨0, ?_⟩
     ext idx; fin_cases idx <;> simp [rotZ, hr0, hu0, hu1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
   · let zc : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * I
     have h9 : ‖zc‖ = r := by rw [Complex.norm_def, Complex.normSq_add_mul_I]
     refine ⟨zc.arg, ?_⟩
     have hcos : Real.cos zc.arg * r = u 0 := by rw [mul_comm, ← h9, Complex.norm_mul_cos_arg]; simp [zc]
     have hsin : Real.sin zc.arg * r = u 1 := by rw [mul_comm, ← h9, Complex.norm_mul_sin_arg]; simp [zc]
     ext idx
     fin_cases idx
     · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcos]
     · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsin]
     · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨φ, hφ⟩ := h5
  have hstep : ePoly m w u = ePoly m w ![r, 0, u 2] := by
   conv_lhs => rw [← hφ]
   exact hinv φ ![r, 0, u 2]
  rw [hstep, h7 r (u 2)]; refine sum_congr rfl fun j _ ↦ ?_
  have hrc : ((r : ℂ) ^ 2) = (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 := by
   have : ((r ^ 2 : ℝ) : ℂ) = ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : ℂ) := by rw [h14]
   push_cast at this; exact this
  rw [pow_mul, hrc]
 let w_b : FSpace m := WithLp.toLp 2 (fun p : MIdx m ↦
  if Even (p.1 0) ∧ Even (p.1 1) then
   let a := p.1 0 / 2; let k := p.1 1 / 2; ((Real.sqrt (mfact p) : ℝ) : ℂ) * (b (a + k) * (((a + k).choose a : ℕ) : ℂ))
  else 0)
 have h8 : ∀ u : Fin 3 → ℝ,
  ePoly m w_b u =
   ∑ j ∈ range (m / 2 + 1), b j * (((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) ^ j * (u 2 : ℂ) ^ (m - 2 * j)) := by
  intro u; rw [ePoly]
  have hRHS :
   ∑ j ∈ range (m / 2 + 1), b j * (((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) ^ j * (u 2 : ℂ) ^ (m - 2 * j)) =
   ∑ j ∈ range (m / 2 + 1), ∑ a ∈ range (j + 1),
    (b j * ((j.choose a : ℕ) : ℂ)) *
     ((u 0 : ℂ) ^ (2 * a) * (u 1 : ℂ) ^ (2 * (j - a)) * (u 2 : ℂ) ^ (m - 2 * j)) := by
   refine sum_congr rfl fun j _ ↦ ?_
   rw [add_pow ((u 0 : ℂ) ^ 2) ((u 1 : ℂ) ^ 2) j, sum_mul, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_; rw [← pow_mul, ← pow_mul, mul_comm 2 a, mul_comm 2 (j - a)]; ring
  rw [hRHS, sum_sigma' (s := range (m / 2 + 1)) (t := fun j ↦ range (j + 1))]
  rw [← sum_filter_of_ne (p := fun p : MIdx m ↦ Even (p.1 0) ∧ Even (p.1 1))
   (fun p _ hp ↦ by by_contra h; exact hp (by simp [w_b, h]))]
  symm
  refine sum_bij
   (fun (x : Σ _ : ℕ, ℕ) hx ↦
    ⟨![2 * x.2, 2 * (x.1 - x.2), m - 2 * x.1], by
     rw [mem_sigma, fmr, fmr] at hx
     simp only [f3_0, f3_1, f3_2]; omega⟩)
   ?_ ?_ ?_ ?_
  · intro x _; rw [mem_filter]; exact ⟨Finset.mem_univ _, ⟨⟨x.2, by simp; omega⟩, ⟨x.1 - x.2, by simp; omega⟩⟩⟩
  · intro x1 hx1 x2 hx2 h; rw [mem_sigma, fmr, fmr] at hx1 hx2; have h0 := congr_fun (congr_arg Subtype.val h) 0; have h1 := congr_fun (congr_arg Subtype.val h) 1
    simp only [f3_0, f3_1] at h0 h1; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; dsimp at h0 h1 hx1 hx2
    have he1 : b1 = b2 := by omega
    have he2 : a1 = a2 := by omega
    subst he1; subst he2; rfl
  · intro p hp; rw [mem_filter] at hp; rcases hp.2 with ⟨⟨a, ha⟩, ⟨k, hk⟩⟩; have hp2 := p.2; refine ⟨⟨a + k, a⟩, ?_, ?_⟩
    · rw [mem_sigma, fmr, fmr]; dsimp only; omega
    · apply Subtype.ext; ext idx; fin_cases idx <;> (simp [f3_2]; try omega)
  · intro x hx; rw [mem_sigma, fmr, fmr] at hx; set p : MIdx m := ⟨![2 * x.2, 2 * (x.1 - x.2), m - 2 * x.1], by simp only [f3_0, f3_1, f3_2]; omega⟩
    have hev : Even (p.1 0) ∧ Even (p.1 1) := ⟨⟨x.2, by simp [p]; omega⟩, ⟨x.1 - x.2, by simp [p]; omega⟩⟩
    have hne : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
    simp only [w_b, if_pos hev, mul_div_cancel_left₀ _ hne]
    have hsum : p.1 0 / 2 + p.1 1 / 2 = x.1 := by simp [p]; omega
    have ha : p.1 0 / 2 = x.2 := by simp [p]
    rw [hsum, ha]; simp [p, f3_2]
 have hw_eq : w = w_b := by
  apply sez.mp
  apply evalPoly_injective
  intro u
  have hlin : ePoly m (w - w_b) u = ePoly m w u - ePoly m w_b u := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
  rw [hlin, h3 u, h8 u, sub_self]
 have h13 : b 0 = ePoly m w ![0, 0, 1] := by
  rw [h3 ![0, 0, 1], sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [zero_pow hj0]
  · intro h0; exact absurd (fmr.mpr (Nat.succ_pos _)) h0
 have h21 : ∀ j : ℕ, 2 * j ≤ m → b j = b 0 * (zC m j : ℂ) := by
  intro j
  induction j with
  | zero => intro _; simp [zonalCoeff_zero]
  | succ j' ih =>
   intro h2j
   have hm2 : 2 ≤ m := by omega
   have hlap := (mem_harmSub_iff m hm2 w).mp hw; let q : MIdx (m - 2) := ⟨![2 * j', 0, m - 2 * (j' + 1)], by simp; omega⟩; have hq0 := hlap q; rw [hw_eq] at hq0
   dsimp only at hq0; set p0 : MIdx m := ⟨![q.1 0 + 2, q.1 1, q.1 2], by have := q.2; simp; omega⟩; set p1 : MIdx m := ⟨![q.1 0, q.1 1 + 2, q.1 2], by have := q.2; simp; omega⟩
   set p2 : MIdx m := ⟨![q.1 0, q.1 1, q.1 2 + 2], by have := q.2; simp; omega⟩
   have h6 : ∀ p : MIdx m,
    w_b p / ((Real.sqrt (mfact p) : ℝ) : ℂ) =
    if Even (p.1 0) ∧ Even (p.1 1) then
     b (p.1 0 / 2 + p.1 1 / 2) * (((p.1 0 / 2 + p.1 1 / 2).choose (p.1 0 / 2) : ℕ) : ℂ)
    else 0 := by
    intro p
    have hne : ((Real.sqrt (mfact p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mfact_pos p)).ne'
    simp only [w_b]; split_ifs <;> simp [mul_div_cancel_left₀ _ hne]
   rw [h6 p0, h6 p1, h6 p2] at hq0
   have h20 : p0.1 0 = 2 * j' + 2 := by simp [p0, q]
   have h19 : p0.1 1 = 0 := by simp [p0, q]
   have h18 : p1.1 0 = 2 * j' := by simp [p1, q]
   have h17 : p1.1 1 = 2 := by simp [p1, q]
   have h16 : p2.1 0 = 2 * j' := by simp [p2, q]
   have h15 : p2.1 1 = 0 := by simp [p2, q]
   have hq_0 : q.1 0 = 2 * j' := by simp [q]
   have hq_1 : q.1 1 = 0 := by simp [q]
   have hq_2 : q.1 2 = m - 2 * (j' + 1) := by simp [q, f3_2]
   rw [h20, h19, h18, h17, h16, h15, hq_0, hq_1, hq_2] at hq0; have hev0 : Even (2 * j' + 2) ∧ Even 0 := ⟨⟨j' + 1, by omega⟩, ⟨0, by omega⟩⟩
   have hev1 : Even (2 * j') ∧ Even 2 := ⟨⟨j', by omega⟩, ⟨1, by omega⟩⟩; have hev2 : Even (2 * j') ∧ Even 0 := ⟨⟨j', by omega⟩, ⟨0, by omega⟩⟩; rw [if_pos hev0, if_pos hev1, if_pos hev2] at hq0
   have ha0 : (2 * j' + 2) / 2 = j' + 1 := by omega
   have ha1 : (2 * j') / 2 = j' := by omega
   have hb0' : (0 : ℕ) / 2 = 0 := rfl; have hb1' : (2 : ℕ) / 2 = 1 := rfl; rw [ha0, ha1, hb0', hb1'] at hq0
   simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one,
    show (j' + 1).choose j' = j' + 1 by
     rw [← Nat.choose_symm (by omega : j' ≤ j' + 1), show j' + 1 - j' = 1 by omega, Nat.choose_one_right]] at hq0
   have h10 : (4 * ((j' + 1 : ℕ) : ℂ) ^ 2) * b (j' + 1) + (((m - 2 * (j' + 1) + 2 : ℕ) : ℂ) * ((m - 2 * (j' + 1) + 1 : ℕ) : ℂ)) * b j' = 0 := by push_cast at hq0 ⊢; linear_combination hq0
   have h11 : (4 * ((j' + 1 : ℕ) : ℂ) ^ 2) * (zC m (j' + 1) : ℂ) + (((m - 2 * (j' + 1) + 2 : ℕ) : ℂ) * ((m - 2 * (j' + 1) + 1 : ℕ) : ℂ)) * (zC m j' : ℂ) = 0 := by
    have hr := zonalCoeff_recurrence m (j' + 1) (by omega) h2j; simp only [Nat.add_sub_cancel] at hr
    have hc : ((4 * ((j' + 1 : ℕ) : ℝ) ^ 2 * zC m (j' + 1) + ((m - 2 * (j' + 1) + 2 : ℕ) : ℝ) * ((m - 2 * (j' + 1) + 1 : ℕ) : ℝ) * zC m j' : ℝ) : ℂ) = 0 := by exact_mod_cast hr
    push_cast at hc ⊢; exact hc
   rw [ih (by omega)] at h10
   have hne4 : (4 * ((j' + 1 : ℕ) : ℂ) ^ 2) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
    exact_mod_cast Nat.succ_ne_zero j'
   have h12 : (4 * ((j' + 1 : ℕ) : ℂ) ^ 2) * (b (j' + 1) - b 0 * (zC m (j' + 1) : ℂ)) = 0 := by linear_combination h10 - b 0 * h11
   exact sez.mp ((mul_eq_zero.mp h12).resolve_left hne4)
 apply sez.mp
 apply evalPoly_injective
 intro u
 have hlin : ePoly m (w - ePoly m w ![0, 0, 1] • zV m) u = ePoly m w u - ePoly m w ![0, 0, 1] * ePoly m (zV m) u := by
  simp only [ePoly, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_div, sub_mul, sum_sub_distrib, mul_sum]; congr 1
  refine sum_congr rfl fun p _ ↦ by ring
 rw [hlin, h3 u, evalPoly_zonalVec m u, mul_sum, ← h13]; rw [sez]; refine sum_congr rfl fun j hj ↦ ?_; rw [fmr] at hj; rw [h21 j (by omega)]; ring

lemma orth_action_comm_proj (m : ℕ) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
 {U : FSpace m →ₗ[ℂ] FSpace m}
 (hUL : ∀ u, U (Lvec m u) = Lvec m (R *ᵥ u))
 (hUI : ∀ v w, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ)
 (v : FSpace m) :
 ((hSub m).orthogonalProjectionOnto (U v) : FSpace m) =
  U ((hSub m).orthogonalProjectionOnto v : FSpace m) := by
 have h6 : ∀ x ∈ hSub m, U x ∈ hSub m := by
  intro x hx
  by_cases hm : 2 ≤ m
  · simp only [hSub, dif_pos hm, Submodule.mem_orthogonal, LinearMap.mem_range] at hx ⊢; rintro _ ⟨y, rfl⟩
    have hRt : Rᵀᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR
    obtain ⟨U2, hU2L, hU2I⟩ := exists_orth_action' (m - 2) hRt
    have h4 : mR2 m hm y = U (mR2 m hm (U2 y)) := by
     apply sez.mp
     apply evalPoly_injective
     intro u
     have hlin : ePoly m (mR2 m hm y - U (mR2 m hm (U2 y))) u = ePoly m (mR2 m hm y) u - ePoly m (U (mR2 m hm (U2 y))) u := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
     rw [hlin, evalPoly_orth_action m hR hUL hUI, evalPoly_mulR2, evalPoly_mulR2, evalPoly_orth_action (m - 2) hRt hU2L hU2I]; have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
     rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
     have hnorm : ((Rᵀ *ᵥ u) 0 : ℂ) ^ 2 + ((Rᵀ *ᵥ u) 1 : ℂ) ^ 2 + ((Rᵀ *ᵥ u) 2 : ℂ) ^ 2 = (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 := by
      have hr := dot_mulVec_of_orth hRt u u
      have hc : ((((Rᵀ *ᵥ u) 0 * (Rᵀ *ᵥ u) 0 + (Rᵀ *ᵥ u) 1 * (Rᵀ *ᵥ u) 1 +
       (Rᵀ *ᵥ u) 2 * (Rᵀ *ᵥ u) 2 : ℝ) : ℂ)) =
       (((u 0 * u 0 + u 1 * u 1 + u 2 * u 2 : ℝ) : ℂ)) := by exact_mod_cast hr
      push_cast at hc; simpa [sq] using hc
     rw [hnorm, sub_self]
    rw [h4, hUI]; exact hx _ ⟨U2 y, rfl⟩
  · simp [hSub, hm]
 have h5 : ∀ x ∈ (hSub m)ᗮ, U x ∈ (hSub m)ᗮ := by
  intro x hx; rw [Submodule.mem_orthogonal] at hx ⊢; intro y hy
  have hU_inj : Function.Injective U := by rw [injective_iff_map_eq_zero]; intro z hz; exact inner_self_eq_zero.mp (by rw [← hUI z z, hz, inner_zero_left])
  have hU_surj : Function.Surjective U := LinearMap.injective_iff_surjective.mp hU_inj; obtain ⟨z, rfl⟩ := hU_surj y
  have hRt : Rᵀᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR
  obtain ⟨Uinv, hUinvL, hUinvI⟩ := exists_orth_action' m hRt
  have h3 : Uinv (U z) = z := by
   apply sez.mp
   apply evalPoly_injective
   intro u
   have hlin : ePoly m (Uinv (U z) - z) u = ePoly m (Uinv (U z)) u - ePoly m z u := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
   rw [hlin, evalPoly_orth_action m hRt hUinvL hUinvI, evalPoly_orth_action m hR hUL hUI, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, sub_self]
  have hz_mem : z ∈ hSub m := by
   rw [← h3]
   by_cases hm : 2 ≤ m
   · simp only [hSub, dif_pos hm, Submodule.mem_orthogonal, LinearMap.mem_range] at hy ⊢; rintro _ ⟨y', rfl⟩; obtain ⟨U2, hU2L, hU2I⟩ := exists_orth_action' (m - 2) hR
     have h4 : mR2 m hm y' = Uinv (mR2 m hm (U2 y')) := by
      apply sez.mp
      apply evalPoly_injective
      intro u
      have hlin : ePoly m (mR2 m hm y' - Uinv (mR2 m hm (U2 y'))) u = ePoly m (mR2 m hm y') u - ePoly m (Uinv (mR2 m hm (U2 y'))) u := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
      rw [hlin, evalPoly_orth_action m hRt hUinvL hUinvI, evalPoly_mulR2, evalPoly_mulR2, evalPoly_orth_action (m - 2) hR hU2L hU2I]; rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
      have hnorm : ((R *ᵥ u) 0 : ℂ) ^ 2 + ((R *ᵥ u) 1 : ℂ) ^ 2 + ((R *ᵥ u) 2 : ℂ) ^ 2 = (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 := by
       have hr := dot_mulVec_of_orth hR u u
       have hc : ((((R *ᵥ u) 0 * (R *ᵥ u) 0 + (R *ᵥ u) 1 * (R *ᵥ u) 1 +
        (R *ᵥ u) 2 * (R *ᵥ u) 2 : ℝ) : ℂ)) =
        (((u 0 * u 0 + u 1 * u 1 + u 2 * u 2 : ℝ) : ℂ)) := by exact_mod_cast hr
       push_cast at hc; simpa [sq] using hc
      rw [hnorm, sub_self]
     rw [h4, hUinvI]; exact hy _ ⟨U2 y', rfl⟩
   · simp [hSub, hm]
  rw [hUI]; exact hx z hz_mem
 set p := ((hSub m).orthogonalProjectionOnto v : FSpace m)
 have hp : p ∈ hSub m := ((hSub m).orthogonalProjectionOnto v).2; have hq : v - p ∈ (hSub m)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
 have h7 : U v = U p + U (v - p) := by rw [← map_add, add_sub_cancel]
 have hUp : U p ∈ hSub m := h6 p hp; have hUq : U (v - p) ∈ (hSub m)ᗮ := h5 (v - p) hq
 have h2 : ((hSub m).orthogonalProjectionOnto (U v) : FSpace m) - U p ∈ hSub m := Submodule.sub_mem _ ((hSub m).orthogonalProjectionOnto (U v)).2 hUp
 have h1 : ((hSub m).orthogonalProjectionOnto (U v) : FSpace m) - U p ∈ (hSub m)ᗮ := by
  have heq : ((hSub m).orthogonalProjectionOnto (U v) : FSpace m) - U p = U (v - p) - (U v - ((hSub m).orthogonalProjectionOnto (U v) : FSpace m)) := by rw [h7]; abel
  rw [heq]; exact Submodule.sub_mem _ hUq (Submodule.sub_starProjection_mem_orthogonal (U v))
 have h0 : ⟪((hSub m).orthogonalProjectionOnto (U v) : FSpace m) - U p,
  ((hSub m).orthogonalProjectionOnto (U v) : FSpace m) - U p⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).mp h1 _ h2
 exact sez.mp (inner_self_eq_zero.mp h0)

noncomputable def hKern (m : ℕ) (u v : Fin 3 → ℝ) : ℂ := ((m.factorial : ℂ)⁻¹) * ⟪((hSub m).orthogonalProjectionOnto (Lvec m u) : FSpace m), ((hSub m).orthogonalProjectionOnto (Lvec m v) : FSpace m)⟫_ℂ

lemma harmKernel_orth_inv (m : ℕ) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
 (u v : Fin 3 → ℝ) :
 hKern m (R *ᵥ u) (R *ᵥ v) = hKern m u v := by
 obtain ⟨U, hUL, hUI⟩ := exists_orth_action' m hR; simp only [hKern, ← hUL, orth_action_comm_proj m hR hUL hUI, hUI]

lemma harmKernel_north_eq (m : ℕ) :
 ∃ c_m : ℝ, 0 < c_m ∧
  ∀ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
   hKern m ![0, 0, 1] v = (c_m : ℂ) * (legP m (v 2) : ℂ) := by
 let u0 : Fin 3 → ℝ := ![0, 0, 1]; let w0 : FSpace m := ((hSub m).orthogonalProjectionOnto (Lvec m u0) : FSpace m); have h5 : w0 ∈ hSub m := ((hSub m).orthogonalProjectionOnto (Lvec m u0)).2
 have h3 : ∀ v : Fin 3 → ℝ, star (hKern m u0 v) = ePoly m w0 v := by
  intro v
  have h4 : ⟪w0, ((hSub m).orthogonalProjectionOnto (Lvec m v) : FSpace m)⟫_ℂ = ⟪w0, Lvec m v⟫_ℂ := by
   have hsub := Submodule.sub_starProjection_mem_orthogonal (K := hSub m) (Lvec m v)
   have h0 : ⟪w0, Lvec m v - ((hSub m).orthogonalProjectionOnto (Lvec m v) : FSpace m)⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hsub w0 h5; rw [inner_sub_right] at h0; exact (sez.mp h0).symm
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  simp only [hKern, star_def, map_mul, map_inv₀, conj_natCast]; rw [h4, inner_conj_symm, inner_Lvec]; field_simp [hmf]
 have h6 : ∀ (φ : ℝ) (v : Fin 3 → ℝ), ePoly m w0 (rotZ φ *ᵥ v) = ePoly m w0 v := by
  intro φ v; rw [← h3, ← h3]; congr 1
  have h7 : rotZ φ *ᵥ u0 = u0 := by ext idx; fin_cases idx <;> simp [rotZ, u0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  conv_lhs => rw [← h7]
  exact harmKernel_orth_inv m (rotZ_orth φ) u0 v
 have h14 := eq_smul_zonalVec_of_rotZ_invariant h5 h6
 have h12 : ePoly m w0 u0 = ((m.factorial : ℝ)⁻¹ * ‖w0‖ ^ 2 : ℝ) := by
  have h1 : star (hKern m u0 u0) = ePoly m w0 u0 := h3 u0
  have h2 : hKern m u0 u0 = (((m.factorial : ℝ)⁻¹ * ‖w0‖ ^ 2 : ℝ) : ℂ) := by simp only [hKern, w0, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h1, h2, star_def, conj_ofReal]
 have h13 : w0 ≠ 0 := by
  intro h0; have hz_mem := zonalVec_mem_harmSub m
  have h9 : ⟪zV m, Lvec m u0⟫_ℂ = 0 := by
   have hsub := Submodule.sub_starProjection_mem_orthogonal (K := hSub m) (Lvec m u0); have h' : ⟪zV m, Lvec m u0 - w0⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hsub (zV m) hz_mem; simpa [h0] using h'
  have h8 : ⟪zV m, Lvec m u0⟫_ℂ = (m.factorial : ℂ) := by
   rw [← inner_conj_symm, inner_Lvec, evalPoly_zonalVec]
   have hsum1 : ∑ j ∈ range (m / 2 + 1), (zC m j : ℂ) * (((u0 0 : ℂ) ^ 2 + (u0 1 : ℂ) ^ 2) ^ j * (u0 2 : ℂ) ^ (m - 2 * j)) = 1 := by
    rw [sum_eq_single 0]
    · simp [u0, zonalCoeff_zero]
    · intro j _ hj0; simp [u0, zero_pow hj0]
    · intro h0'; exact absurd (fmr.mpr (Nat.succ_pos _)) h0'
   rw [hsum1, mul_one, conj_natCast]
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  exact hmf (h8.symm.trans h9)
 let c_m : ℝ := (m.factorial : ℝ)⁻¹ * ‖w0‖ ^ 2
 have hcm_pos : 0 < c_m := mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos m))
  (sq_pos_of_pos (norm_pos_iff.mpr h13))
 refine ⟨c_m, hcm_pos, fun v hv ↦ ?_⟩
 have h10 : ePoly m w0 v = (c_m : ℂ) * (legP m (v 2) : ℂ) := by
  rw [h14]
  have h15 : ePoly m (ePoly m w0 u0 • zV m) v = ePoly m w0 u0 * ePoly m (zV m) v := by
   simp only [ePoly, PiLp.smul_apply, smul_eq_mul, mul_sum]
   refine sum_congr rfl fun p _ ↦ by ring
  rw [h15, h12, evalPoly_zonalVec m v]; congr 1; rw [legP, ofReal_sum]; refine sum_congr rfl fun j _ ↦ ?_
  have hv12 : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 = ((1 - v 2 ^ 2 : ℝ) : ℂ) := by
   have : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by linarith
   rw [← this]; push_cast; rfl
  rw [hv12]; push_cast; ring
 have h11 := congr_arg star (h3 v); rw [star_star, h10] at h11; simp only [star_def, map_mul, conj_ofReal] at h11; exact h11

/-- **Fischer Positivity Theorem (Fact 2)**: For every `m : ℕ` and every `x ∈ [0, 1]`, `φ ↦ P_m(x^2 + (1 - x^2) cos φ)` is a finite Fourier sum over `k ∈ [-m, m]` with ALL non-negative real coefficients! - -/
theorem legendreP_fourier_nonneg (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
 ∃ B : ℤ → ℝ, (∀ k : ℤ, 0 ≤ B k) ∧
  ∀ φ : ℝ,
   (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos φ) : ℂ) =
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m, (B k : ℂ) * exp ((k : ℂ) * (φ : ℂ) * I) := by
 let α : ℝ := Real.arccos x; have hcosα : Real.cos α = x := Real.cos_arccos (by linarith) hx1; have hsinα : Real.sin α = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
 have h33 : Real.sin α ^ 2 = 1 - x ^ 2 := by rw [hsinα, Real.sq_sqrt (by nlinarith)]
 let u : Fin 3 → ℝ := ![Real.sin α, 0, Real.cos α]; obtain ⟨c_m, hcm_pos, hK_north⟩ := harmKernel_north_eq m
 have h38 : ∀ φ : ℝ,
  hKern m u (rotZ φ *ᵥ u) =
   (c_m : ℂ) * (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos φ) : ℂ) := by
  intro φ
  have h21 : rotY α *ᵥ ![0, 0, 1] = u := by ext idx; fin_cases idx <;> simp [rotY, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hRt : (rotY α)ᵀ * rotY α = 1 := rotY_orth α; have hRRt : rotY α * (rotY α)ᵀ = 1 := mul_eq_one_comm.mp hRt; set v' : Fin 3 → ℝ := (rotY α)ᵀ *ᵥ (rotZ φ *ᵥ u)
  have h16 : v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2 = 1 := by
   have h1 := dot_mulVec_of_orth (by rw [Matrix.transpose_transpose]; exact hRRt) (rotZ φ *ᵥ u) (rotZ φ *ᵥ u); have h2 := dot_mulVec_of_orth (rotZ_orth φ) u u
   have h3 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by simp only [u, f3_0, f3_1, f3_2]; linarith [Real.sin_sq_add_cos_sq α]
   simp only [sq]; linarith
  have h32 : v' 2 = x ^ 2 + (1 - x ^ 2) * Real.cos φ := by
   have h25 : rotZ φ *ᵥ u = ![Real.sin α * Real.cos φ, Real.sin α * Real.sin φ, Real.cos α] := by ext idx; fin_cases idx <;> simp [rotZ, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f3_2] <;> ring
   have hv2 : v' 2 = Real.sin α * (Real.sin α * Real.cos φ) + Real.cos α * Real.cos α := by dsimp only [v']; rw [h25]; simp [rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f3_2]
   have hsq1 : Real.cos α * Real.cos α = x ^ 2 := by rw [hcosα, sq]
   have hsq2 : Real.sin α * Real.sin α = 1 - x ^ 2 := by rw [← sq, h33]
   rw [hv2]; linear_combination hsq1 + Real.cos φ * hsq2
  calc hKern m u (rotZ φ *ᵥ u)
      = hKern m (rotY α *ᵥ ![0, 0, 1]) (rotY α *ᵥ v') := by
          rw [h21]
          congr 1
          dsimp only [v']
          rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
    _ = hKern m ![0, 0, 1] v' := harmKernel_orth_inv m hRt _ _
    _ = (c_m : ℂ) * (legP m (v' 2) : ℂ) := hK_north v' h16
    _ = (c_m : ℂ) * (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos φ) : ℂ) := by rw [h32]
 let v0 : FSpace m := ((hSub m).orthogonalProjectionOnto (Lvec m u) : FSpace m)
 have h15 : ∀ φ : ℝ, ∃ U : FSpace m →ₗ[ℂ] FSpace m,
  (∀ w, U (Lvec m w) = Lvec m (rotZ φ *ᵥ w)) ∧
  (∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) :=
  fun φ ↦ exists_orth_action' m (rotZ_orth φ)
 choose Urot hUrot_L hUrot_I using h15
 have h9 : ∀ φ ψ : ℝ, ∀ v : FSpace m, Urot φ (Urot ψ v) = Urot (φ + ψ) v := by
  intro φ ψ v; apply sez.mp; apply evalPoly_injective; intro w
  have hlin : ePoly m (Urot φ (Urot ψ v) - Urot (φ + ψ) v) w = ePoly m (Urot φ (Urot ψ v)) w - ePoly m (Urot (φ + ψ) v) w := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
  rw [hlin, evalPoly_orth_action m (rotZ_orth φ) (hUrot_L φ) (hUrot_I φ), evalPoly_orth_action m (rotZ_orth ψ) (hUrot_L ψ) (hUrot_I ψ), evalPoly_orth_action m (rotZ_orth (φ + ψ)) (hUrot_L (φ + ψ)) (hUrot_I (φ + ψ)),
   rotZ_transpose, rotZ_transpose, rotZ_transpose, Matrix.mulVec_mulVec, rotZ_mul]
  rw [show -ψ + -φ = -(φ + ψ) by ring, sub_self]
 have h12 : ∀ v : FSpace m, Urot 0 v = v := by
  intro v; apply sez.mp; apply evalPoly_injective; intro w
  have hlin : ePoly m (Urot 0 v - v) w = ePoly m (Urot 0 v) w - ePoly m v w := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
  rw [hlin, evalPoly_orth_action m (rotZ_orth 0) (hUrot_L 0) (hUrot_I 0), rotZ_transpose, neg_zero, rotZ_zero, Matrix.one_mulVec, sub_self]
 have h14 : ∀ φ : ℝ, ∀ a b : FSpace m, ⟪Urot φ a, b⟫_ℂ = ⟪a, Urot (-φ) b⟫_ℂ := by
  intro φ a b
  calc ⟪Urot φ a, b⟫_ℂ
      = ⟪Urot (-φ) (Urot φ a), Urot (-φ) b⟫_ℂ := (hUrot_I (-φ) _ _).symm
    _ = ⟪Urot (-φ + φ) a, Urot (-φ) b⟫_ℂ := by rw [h9]
    _ = ⟪a, Urot (-φ) b⟫_ℂ := by rw [neg_add_cancel, h12]
 have h4 : ∀ φ : ℝ, ∀ v : FSpace m, Urot (φ + 2 * π) v = Urot φ v := by
  intro φ v
  have h24 : rotZ (φ + 2 * π) = rotZ φ := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  apply sez.mp; apply evalPoly_injective; intro w
  have hlin : ePoly m (Urot (φ + 2 * π) v - Urot φ v) w = ePoly m (Urot (φ + 2 * π) v) w - ePoly m (Urot φ v) w := by simp only [ePoly, PiLp.sub_apply, sub_div, sub_mul, sum_sub_distrib]
  rw [hlin, evalPoly_orth_action m (rotZ_orth _) (hUrot_L _) (hUrot_I _), evalPoly_orth_action m (rotZ_orth _) (hUrot_L _) (hUrot_I _), h24, sub_self]
 have h6 : ∀ (q : ℤ) (φ : ℝ) (v : FSpace m), Urot (φ + (q : ℝ) * (2 * π)) v = Urot φ v := by
  intro q
  induction q using Int.induction_on with
  | zero => intro φ v; simp
  | succ n ih =>
   intro φ v
   have harg : φ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) =
    (φ + ((n : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
   rw [harg, h4, ih]
  | pred n ih =>
   intro φ v; have h1 := h4 (φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) v
   have heq : φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π =
    φ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) := by push_cast; ring
   rw [heq, ih] at h1; exact h1.symm
 have h19 : ∀ φ : ℝ, hKern m u (rotZ φ *ᵥ u) = ((m.factorial : ℂ)⁻¹) * ⟪v0, Urot φ v0⟫_ℂ := by intro φ; simp only [hKern, v0, ← hUrot_L φ u, orth_action_comm_proj m (rotZ_orth φ) (hUrot_L φ) (hUrot_I φ)]
 let M : ℕ := 2 * m + 1
 have hM_pos : 0 < M := by omega
 let θ0 : ℝ := 2 * π / (M : ℝ)
 let proj : ℤ → FSpace m →ₗ[ℂ] FSpace m := fun k ↦
  ((M : ℂ)⁻¹) • ∑ j ∈ range M, exp (-(k : ℂ) * ((j : ℕ) : ℂ) * (θ0 : ℂ) * I) • Urot ((j : ℕ) * θ0)
 have h11 : ∀ (k : ℤ) (a : FSpace m), ⟪a, proj k a⟫_ℂ = ((‖proj k a‖ ^ 2 : ℝ) : ℂ) := by
  intro k a
  rw [show ((‖proj k a‖ ^ 2 : ℝ) : ℂ) = ⟪proj k a, proj k a⟫_ℂ by
   rw [ofReal_pow]
   exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (proj k a)).symm]
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum, map_inv₀, conj_natCast]
  have h7 : ∀ j1 ∈ range M, ∀ j2 ∈ range M,
   (starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I))) * (exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) * ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) =
   exp (-(k : ℂ) * (((j2 + M - j1) % M : ℕ) : ℂ) * (θ0 : ℂ) * I) *
    ⟪a, Urot ((((j2 + M - j1) % M : ℕ) : ℝ) * θ0) a⟫_ℂ := by
   intro j1 hj1 j2 hj2; rw [fmr] at hj1 hj2; set r := (j2 + M - j1) % M; set q : ℤ := (((j2 + M - j1) / M : ℕ) : ℤ) - 1
   have h26 : ((j2 : ℤ) - (j1 : ℤ)) = (r : ℤ) + q * (M : ℤ) := by
    have hdm : M * ((j2 + M - j1) / M) + r = j2 + M - j1 := Nat.div_add_mod (j2 + M - j1) M
    have hdmZ : (M : ℤ) * (((j2 + M - j1) / M : ℕ) : ℤ) + (r : ℤ) = (j2 : ℤ) + (M : ℤ) - (j1 : ℤ) := by
     have : (j2 + M - j1 : ℤ) = (j2 : ℤ) + (M : ℤ) - (j1 : ℤ) := by omega
     omega
    dsimp only [q]; linarith
   have h20 : ((j2 : ℝ) - (j1 : ℝ)) * θ0 = (r : ℝ) * θ0 + (q : ℝ) * (2 * π) := by
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hR : (j2 : ℝ) - (j1 : ℝ) = (r : ℝ) + (q : ℝ) * (M : ℝ) := by exact_mod_cast h26
    rw [hR]; dsimp only [θ0]; field_simp [hMne]
   have h36 : ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ = ⟪a, Urot ((r : ℝ) * θ0) a⟫_ℂ := by
    rw [h14, h9]
    have hsub : -((j1 : ℝ) * θ0) + (j2 : ℝ) * θ0 = (r : ℝ) * θ0 + (q : ℝ) * (2 * π) := by linarith [h20]
    rw [hsub, h6]
   have hexp_eq :
    starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I)) * exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) =
    exp (-(k : ℂ) * (r : ℂ) * (θ0 : ℂ) * I) := by
    rw [← exp_conj]; simp only [map_mul, map_neg, conj_ofReal, conj_I, map_intCast, map_natCast]; rw [← exp_add]
    have h17 : -(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * -I + -(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I = -(k : ℂ) * (r : ℂ) * (θ0 : ℂ) * I + ((-(k * q) : ℤ) : ℂ) * (2 * π * I) := by
     have hAc : (((j2 : ℝ) - (j1 : ℝ)) * θ0 : ℂ) = ((r : ℝ) * θ0 + (q : ℝ) * (2 * π) : ℂ) := by exact_mod_cast h20
     push_cast at hAc ⊢; linear_combination -(k : ℂ) * I * hAc
    rw [h17, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
   rw [h36, ← mul_assoc, hexp_eq]
  have h10 :
   ∑ j1 ∈ range M, ∑ j2 ∈ range M, (starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I))) * (exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) * ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) =
   (M : ℂ) * ∑ r ∈ range M,
    exp (-(k : ℂ) * (r : ℂ) * (θ0 : ℂ) * I) * ⟪a, Urot ((r : ℝ) * θ0) a⟫_ℂ := by
   have h1 : ∀ j1 ∈ range M,
    ∑ j2 ∈ range M, (starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I))) * (exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) * ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) =
    ∑ r ∈ range M,
     exp (-(k : ℂ) * (r : ℂ) * (θ0 : ℂ) * I) * ⟪a, Urot ((r : ℝ) * θ0) a⟫_ℂ := by
    intro j1 hj1; rw [sum_congr rfl fun j2 hj2 ↦ h7 j1 hj1 j2 hj2]; rw [fmr] at hj1; refine sum_bij (fun j2 _ ↦ (j2 + M - j1) % M) ?_ ?_ ?_ ?_
    · intro j2 _; exact fmr.mpr (Nat.mod_lt _ hM_pos)
    · intro a1 ha1 a2 ha2 h; rw [fmr] at ha1 ha2
      have hmod : ∀ a < M, (a + M - j1) % M = if j1 ≤ a then a - j1 else a + M - j1 := by
       intro a ha; split_ifs with hja
       · have heq : a + M - j1 = (a - j1) + M := by omega
         rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       · exact Nat.mod_eq_of_lt (by omega)
      have h1' : (a1 + M - j1) % M = (a2 + M - j1) % M := h; rw [hmod a1 ha1, hmod a2 ha2] at h1'; split_ifs at h1' <;> omega
    · intro r hr; rw [fmr] at hr; refine ⟨(r + j1) % M, fmr.mpr (Nat.mod_lt _ hM_pos), ?_⟩
      by_cases hlt : r + j1 < M
      · rw [Nat.mod_eq_of_lt hlt]
        have heq : r + j1 + M - j1 = r + M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      · have hinner : (r + j1) % M = r + j1 - M := by
         have heq1 : r + j1 = r + j1 - M + M := by omega
         conv_lhs => rw [heq1]
         rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hinner]
        have heq2 : r + j1 - M + M - j1 = r := by omega
        rw [heq2, Nat.mod_eq_of_lt hr]
    · intro _ _; rfl
   rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
  have h13 :
   (M : ℂ)⁻¹ * ∑ j2 ∈ range M, exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) * ((M : ℂ)⁻¹ * ∑ j1 ∈ range M, starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I)) * ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) =
   ((M : ℂ)⁻¹ * (M : ℂ)⁻¹) * ∑ j1 ∈ range M, ∑ j2 ∈ range M,
    starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I)) *
     (exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) *
      ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) := by
   have hpull : ∀ j2 ∈ range M,
    exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) * ((M : ℂ)⁻¹ * ∑ j1 ∈ range M, starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I)) * ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) =
    (M : ℂ)⁻¹ * ∑ j1 ∈ range M,
     starRingEnd ℂ (exp (-(k : ℂ) * (j1 : ℂ) * (θ0 : ℂ) * I)) *
      (exp (-(k : ℂ) * (j2 : ℂ) * (θ0 : ℂ) * I) *
       ⟪Urot ((j1 : ℝ) * θ0) a, Urot ((j2 : ℝ) * θ0) a⟫_ℂ) := by
    intro j2 _; rw [← mul_assoc, mul_comm (exp _), mul_assoc, mul_sum]; congr 1
    refine sum_congr rfl fun j1 _ ↦ by ring
   rw [sum_congr rfl hpull, ← mul_sum, ← mul_assoc, sum_comm]
  rw [h13, h10]
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  rw [← mul_assoc, mul_assoc (M : ℂ)⁻¹ (M : ℂ)⁻¹ (M : ℂ), inv_mul_cancel₀ hMne, mul_one]
 have h8 : ∃ γ : ℤ → ℂ,
  ∀ φ : ℝ, (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos φ) : ℂ) =
   ∑ k ∈ Finset.Icc (-(m : ℤ)) m, γ k * exp ((k : ℂ) * (φ : ℂ) * I) := by
  have h18 : ∀ d : ℕ, ∃ c : ℤ → ℂ,
   ∀ φ : ℝ, (((x ^ 2 + (1 - x ^ 2) * Real.cos φ : ℝ) : ℂ) ^ d) =
    ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I) := by
   intro d
   induction d with
   | zero =>
    refine ⟨fun _ ↦ 1, fun φ ↦ by simp⟩
   | succ d ih =>
    obtain ⟨c, hc⟩ := ih; let a0 : ℂ := ((x ^ 2 : ℝ) : ℂ); let a1 : ℂ := (((1 - x ^ 2) / 2 : ℝ) : ℂ); let cext : ℤ → ℂ := fun k ↦ if -(d : ℤ) ≤ k ∧ k ≤ (d : ℤ) then c k else 0
    refine ⟨fun k ↦ a0 * cext k + a1 * cext (k - 1) + a1 * cext (k + 1), fun φ ↦ ?_⟩
    have hstep : (((x ^ 2 + (1 - x ^ 2) * Real.cos φ : ℝ) : ℂ)) = a0 + a1 * exp ((φ : ℂ) * I) + a1 * exp (-(φ : ℂ) * I) := by
     have h30 : Complex.cos (φ : ℂ) = (exp ((φ : ℂ) * I) + exp (-(φ : ℂ) * I)) / 2 := by rw [Complex.cos]
     dsimp only [a0, a1]; push_cast; rw [h30]; ring
    rw [pow_succ, hc φ, hstep]
    have hsum_ext : ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I) = ∑ k ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ), cext k * exp ((k : ℂ) * (φ : ℂ) * I) := by
     have h5 : Finset.Icc (-(d : ℤ)) (d : ℤ) ⊆ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
     calc ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)
         = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, cext k * exp ((k : ℂ) * (φ : ℂ) * I) := by
             refine sum_congr rfl fun k hk ↦ ?_
             rw [fmi] at hk
             simp only [cext, if_pos hk]
       _ = ∑ k ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ), cext k * exp ((k : ℂ) * (φ : ℂ) * I) := by
             refine sum_subset h5 fun k _ hk ↦ ?_
             rw [fmi] at hk
             simp only [cext, if_neg hk, zero_mul]
    have h23 :
     (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) * exp ((φ : ℂ) * I) =
     ∑ k ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ),
      cext (k - 1) * exp ((k : ℂ) * (φ : ℂ) * I) := by
     rw [sum_mul]; symm
     rw [← sum_filter_of_ne (p := fun k : ℤ ↦ -(d : ℤ) ≤ k - 1 ∧ k - 1 ≤ (d : ℤ))
      (fun k _ hne ↦ by by_contra h; exact hne (by simp only [cext, if_neg h, zero_mul]))]
     symm
     refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
     · intro k hk; rw [fmi] at hk; rw [mem_filter, fmi]; omega
     · intro k1 _ k2 _ h; omega
     · intro k hk; rw [mem_filter, fmi] at hk; exact ⟨k - 1, fmi.mpr (by omega), by omega⟩
     · intro k hk; rw [fmi] at hk; simp only [cext, add_sub_cancel_right, if_pos hk]; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    have h22 :
     (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) * exp (-(φ : ℂ) * I) =
     ∑ k ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ),
      cext (k + 1) * exp ((k : ℂ) * (φ : ℂ) * I) := by
     rw [sum_mul]; symm
     rw [← sum_filter_of_ne (p := fun k : ℤ ↦ -(d : ℤ) ≤ k + 1 ∧ k + 1 ≤ (d : ℤ))
      (fun k _ hne ↦ by by_contra h; exact hne (by simp only [cext, if_neg h, zero_mul]))]
     symm
     refine sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
     · intro k hk; rw [fmi] at hk; rw [mem_filter, fmi]; omega
     · intro k1 _ k2 _ h; omega
     · intro k hk; rw [mem_filter, fmi] at hk; exact ⟨k + 1, fmi.mpr (by omega), by omega⟩
     · intro k hk; rw [fmi] at hk; simp only [cext, sub_add_cancel, if_pos hk]; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    have hdist :
     (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) * (a0 + a1 * exp ((φ : ℂ) * I) + a1 * exp (-(φ : ℂ) * I)) =
     a0 * (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) +
     a1 * ((∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) * exp ((φ : ℂ) * I)) +
     a1 * ((∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * exp ((k : ℂ) * (φ : ℂ) * I)) *
      exp (-(φ : ℂ) * I)) := by ring
    rw [hdist, h23, h22, hsum_ext, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  choose cp hcp using h18
  let cext : ℕ → ℤ → ℂ := fun d k ↦ if -(d : ℤ) ≤ k ∧ k ≤ (d : ℤ) then cp d k else 0
  refine ⟨fun k ↦ ∑ j ∈ range (m / 2 + 1), ∑ r ∈ range (j + 1), (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * cext (m - 2 * j + 2 * r) k, fun φ ↦ ?_⟩
  set ξ : ℝ := x ^ 2 + (1 - x ^ 2) * Real.cos φ
  rw [legP, ofReal_sum]
  have hterm : ∀ j ∈ range (m / 2 + 1),
   ((zC m j * (1 - ξ ^ 2) ^ j * ξ ^ (m - 2 * j) : ℝ) : ℂ) =
   ∑ r ∈ range (j + 1),
    (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) *
     ∑ k ∈ Finset.Icc (-(m : ℤ)) m, cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I) := by
   intro j hj; rw [fmr] at hj; push_cast
   have hbin : (1 - (ξ : ℂ) ^ 2) ^ j = ∑ r ∈ range (j + 1), ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * (ξ : ℂ) ^ (2 * r) := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, show (-(ξ : ℂ) ^ 2) ^ r = (-1 : ℂ) ^ r * (ξ : ℂ) ^ (2 * r) by
     rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 r]]
    ring
   rw [hbin, mul_sum, sum_mul]; refine sum_congr rfl fun r hr ↦ ?_; rw [fmr] at hr
   have hdeg : m - 2 * j + 2 * r ≤ m := by omega
   have hpow : (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ) * (ξ : ℂ) ^ (2 * r)) *
    (ξ : ℂ) ^ (m - 2 * j) =
    (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * (ξ : ℂ) ^ (m - 2 * j + 2 * r) := by
    rw [pow_add]; ring
   rw [hpow]; have h29 := hcp (m - 2 * j + 2 * r) φ; have hξ_eq : ((x ^ 2 + (1 - x ^ 2) * Real.cos φ : ℝ) : ℂ) = (ξ : ℂ) := rfl; rw [hξ_eq] at h29; rw [h29]; congr 1
   have h5 : Finset.Icc (-((m - 2 * j + 2 * r : ℕ) : ℤ)) ((m - 2 * j + 2 * r : ℕ) : ℤ) ⊆
    Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
   calc ∑ k ∈ Finset.Icc (-((m - 2 * j + 2 * r : ℕ) : ℤ)) (m - 2 * j + 2 * r : ℕ),
         cp (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I)
       = ∑ k ∈ Finset.Icc (-((m - 2 * j + 2 * r : ℕ) : ℤ)) (m - 2 * j + 2 * r : ℕ),
         cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I) := by
           refine sum_congr rfl fun k hk ↦ ?_
           rw [fmi] at hk
           simp only [cext, if_pos hk]
     _ = ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
         cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I) := by
           refine sum_subset h5 fun k _ hk ↦ ?_
           rw [fmi] at hk
           simp only [cext, if_neg hk, zero_mul]
  rw [sum_congr rfl hterm]
  have h27 :
   ∑ j ∈ range (m / 2 + 1), ∑ r ∈ range (j + 1), (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I) =
   ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
    (∑ j ∈ range (m / 2 + 1), ∑ r ∈ range (j + 1),
     (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * cext (m - 2 * j + 2 * r) k) *
     exp ((k : ℂ) * (φ : ℂ) * I) := by
   simp_rw [mul_sum]
   have h2 : ∀ j ∈ range (m / 2 + 1),
    ∑ r ∈ range (j + 1), ∑ k ∈ Finset.Icc (-(m : ℤ)) m, (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * (cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I)) =
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m, ∑ r ∈ range (j + 1), (zC m j : ℂ) * ((-1 : ℂ) ^ r * ((j.choose r : ℕ) : ℂ)) * (cext (m - 2 * j + 2 * r) k * exp ((k : ℂ) * (φ : ℂ) * I)) :=
    fun j _ ↦ sum_comm
   rw [sum_congr rfl h2, sum_comm]; refine sum_congr rfl fun k _ ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_mul]
   refine sum_congr rfl fun r _ ↦ by ring
  exact h27
 obtain ⟨γ, hγ⟩ := h8
 have hγ_eq : ∀ l ∈ Finset.Icc (-(m : ℤ)) m, γ l = (((m.factorial : ℝ) * c_m)⁻¹ * ‖proj l v0‖ ^ 2 : ℝ) := by
  intro l hl; rw [fmi] at hl
  have horth : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
   ∑ j ∈ range M, exp (((k - l : ℤ) : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) =
    if k = l then (M : ℂ) else 0 := by
   intro k hk; rw [fmi] at hk
   by_cases hkl : k = l
   · subst hkl; simp
   · rw [if_neg hkl]; set ω : ℂ := exp (((k - l : ℤ) : ℂ) * (θ0 : ℂ) * I)
     have hgeom : ∑ j ∈ range M, exp (((k - l : ℤ) : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) = ∑ j ∈ range M, ω ^ j := by
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [ω]; rw [← exp_nat_mul]; congr 1; ring
     rw [hgeom]
     have hωM : ω ^ M = 1 := by
      dsimp only [ω, θ0]; rw [← exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have harg : (M : ℂ) * (((k - l : ℤ) : ℂ) * ((2 * π / (M : ℝ) : ℝ) : ℂ) * I) = ((k - l : ℤ) : ℂ) * (2 * π * I) := by push_cast; field_simp [hMne]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (k - l)
     have hω_ne : ω ≠ 1 := by
      intro h1; rw [exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1; have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have hreal : ((k - l : ℤ) : ℝ) = (q : ℝ) * (M : ℝ) := by
       have h1c : ((k - l : ℤ) : ℂ) = (q : ℂ) * (M : ℂ) := by
        dsimp only [θ0] at hq; push_cast at hq; have hq' := congr_arg (fun z : ℂ ↦ z * (M : ℂ)) hq; field_simp [hMne] at hq'
        have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have h2 : (((k - l : ℤ) : ℂ) - (q : ℂ) * (M : ℂ)) * (2 * (π : ℂ) * I) = 0 := by push_cast; linear_combination hq' * (2 * (π : ℂ) * I)
        exact sez.mp ((mul_eq_zero.mp h2).resolve_right h2piI)
       exact_mod_cast h1c
      have hZ : k - l = q * (M : ℤ) := by exact_mod_cast hreal
      have hlt : |k - l| < (M : ℤ) := by rw [abs_lt]; dsimp only [M]; omega
      have hq0 : q = 0 := by
       by_contra hqn
       have h1le : 1 ≤ |q| := Int.one_le_abs hqn
       have hge : (M : ℤ) ≤ |k - l| := by rw [hZ, abs_mul, aop (by omega : (0 : ℤ) < M)]; nlinarith
       omega
      rw [hq0, zero_mul] at hZ; exact hkl (sez.mp hZ)
     have hmul := geom_sum_mul ω M; rw [hωM, sub_self] at hmul; exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne)
  have h35 :
   ((M : ℂ)⁻¹) * ∑ j ∈ range M,
    exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) *
     (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos ((j : ℝ) * θ0)) : ℂ) = γ l := by
   simp_rw [hγ]
   have h1 :
    ∑ j ∈ range M, exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, γ k * exp ((k : ℂ) * (((j : ℝ) * θ0 : ℝ) : ℂ) * I) =
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
     ∑ j ∈ range M, exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) *
      (γ k * exp ((k : ℂ) * (((j : ℝ) * θ0 : ℝ) : ℂ) * I)) := by
    simp_rw [mul_sum]; exact sum_comm
   rw [h1]
   have hinner : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
    ∑ j ∈ range M, exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) * (γ k * exp ((k : ℂ) * (((j : ℝ) * θ0 : ℝ) : ℂ) * I)) =
    γ k * (if k = l then (M : ℂ) else 0) := by
    intro k hk; rw [← horth k hk, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; rw [← mul_assoc, mul_comm (exp _) (γ k), mul_assoc, ← exp_add]; congr 2; push_cast; ring
   rw [sum_congr rfl hinner]; simp only [mul_ite, mul_zero, sum_ite_eq', fmi, hl, and_self, ↓reduceIte]
   have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
   field_simp [hMne]
  have h34 :
   ((M : ℂ)⁻¹) * ∑ j ∈ range M, exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) * (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos ((j : ℝ) * θ0)) : ℂ) =
   ((((m.factorial : ℝ) * c_m)⁻¹ * ‖proj l v0‖ ^ 2 : ℝ) : ℂ) := by
   have h37 : ∀ j : ℕ,
    (legP m (x ^ 2 + (1 - x ^ 2) * Real.cos ((j : ℝ) * θ0)) : ℂ) =
    (((m.factorial : ℝ) * c_m)⁻¹ : ℂ) * ⟪v0, Urot ((j : ℝ) * θ0) v0⟫_ℂ := by
    intro j; have h1 := (h38 ((j : ℝ) * θ0)).symm.trans (h19 ((j : ℝ) * θ0))
    have h31 : (c_m : ℂ) ≠ 0 := by exact_mod_cast hcm_pos.ne'
    have h28 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    field_simp [h31, h28] at h1 ⊢; linear_combination h1
   simp_rw [h37]
   have hpull :
    ((M : ℂ)⁻¹) * ∑ j ∈ range M, exp (-(l : ℂ) * (j : ℂ) * (θ0 : ℂ) * I) * ((((m.factorial : ℝ) * c_m)⁻¹ : ℂ) * ⟪v0, Urot ((j : ℝ) * θ0) v0⟫_ℂ) =
    (((m.factorial : ℝ) * c_m)⁻¹ : ℂ) * ⟪v0, proj l v0⟫_ℂ := by
    simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]; rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
   rw [hpull, h11 l v0]; push_cast; ring
  exact h35.symm.trans h34
 refine ⟨fun k ↦ ((m.factorial : ℝ) * c_m)⁻¹ * ‖proj k v0‖ ^ 2,
  fun k ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg (by positivity) hcm_pos.le)) (sq_nonneg _),
  fun φ ↦ ?_⟩
 rw [hγ φ]; refine sum_congr rfl fun k hk ↦ ?_; rw [hγ_eq k hk]

lemma tcoeff_zpow_mul_eq_zero {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
 (hg : DOn g (ball 0 r)) :
 ∀ (m n : ℕ), n < m → tc (fun z ↦ z ^ m * g z) n = 0 := by
 intro m
 induction m with
 | zero => intro n hn; omega
 | succ m ih =>
  intro n hn; cases n with
  | zero => simp [tcoeff_zero]
  | succ n =>
   have hrewrite : (fun z : ℂ ↦ z ^ (m + 1) * g z) = (fun z : ℂ ↦ z * (z ^ m * g z)) := by ext z; rw [pow_succ']; ring
   have hdiff : DOn (fun z : ℂ ↦ z ^ m * g z) (ball 0 r) := (dOnI.pow m).mul hg; rw [hrewrite, tcoeff_id_mul hr hdiff n]; exact ih n (by omega)

lemma tcoeff_zpow_mul {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
 (hg : DOn g (ball 0 r)) :
 ∀ (k n : ℕ), k ≤ n → tc (fun z ↦ z ^ k * g z) n = tc g (n - k) := by
 intro k
 induction k with
 | zero => intro n _; simp
 | succ k ih =>
  intro n hkn; obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hrewrite : (fun z : ℂ ↦ z ^ (k + 1) * g z) = (fun z : ℂ ↦ z * (z ^ k * g z)) := by ext z; rw [pow_succ']; ring
  have hdiff : DOn (fun z : ℂ ↦ z ^ k * g z) (ball 0 r) := (dOnI.pow k).mul hg; rw [hrewrite, tcoeff_id_mul hr hdiff n', ih n' (by omega)]; congr 1; omega

noncomputable def wZ (t : ℝ) (z : ℂ) : ℂ := (Real.exp (-t) : ℂ) * z / (1 - z) ^ 2

noncomputable def wW (t : ℝ) (z : ℂ) : ℂ :=
 let ζ := wZ t z; 2 * ζ / (1 + 2 * ζ + exp ((1 / 2 : ℂ) * log (1 + 4 * ζ)))

noncomputable def wQ (t : ℝ) (z : ℂ) : ℂ :=
 let ζ := wZ t z; 2 * ((Real.exp (-t) : ℂ) / (1 - z) ^ 2) / (1 + 2 * ζ + exp ((1 / 2 : ℂ) * log (1 + 4 * ζ)))

lemma weinsteinW_eq_mul_Q (t : ℝ) (z : ℂ) :
 wW t z = z * wQ t z := by
 simp only [wW, wQ, wZ]; ring

lemma real_exp_neg_le_of_ge {t : ℝ} (ht : -(1 / 20 : ℝ) ≤ t) :
 Real.exp (-t) ≤ 10 / 9 := by
 have h1 : Real.exp (-t) ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr (by linarith)
 have h2 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by have := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
 have h3 : Real.exp (1 / 20 : ℝ) = (Real.exp (-(1 / 20 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
 have h4 : (Real.exp (-(1 / 20 : ℝ)))⁻¹ ≤ (19 / 20 : ℝ)⁻¹ :=
  inv_anti₀ (by norm_num) h2
 linarith [show ((19 / 20 : ℝ)⁻¹ : ℝ) ≤ 10 / 9 by norm_num]

lemma weinsteinZeta_norm_le {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
 ‖wZ t z‖ ≤ (64 / 49 : ℝ) * Real.exp (-t) * ‖z‖ := by
 have h1z : (7 / 8 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by have htri := norm_sub_norm_le (1 : ℂ) z; simp only [norm_one] at htri; linarith
 have hsq : (49 / 64 : ℝ) ≤ ‖(1 : ℂ) - z‖ ^ 2 := by nlinarith
 rw [wZ, norm_div, norm_mul, norm_pow, nR, aop (Real.exp_pos _)]
 have hpos : (0 : ℝ) < ‖(1 : ℂ) - z‖ ^ 2 := by positivity
 rw [div_le_iff₀ hpos]
 calc Real.exp (-t) * ‖z‖
     = (64 / 49 : ℝ) * Real.exp (-t) * ‖z‖ * (49 / 64 : ℝ) := by ring
   _ ≤ (64 / 49 : ℝ) * Real.exp (-t) * ‖z‖ * ‖(1 : ℂ) - z‖ ^ 2 :=
       mll hsq (by positivity)

lemma wSqrtP {t : ℝ} {z : ℂ} (ht : -(1 / 20 : ℝ) ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 let ζ := wZ t z; let S := exp ((1 / 2 : ℂ) * log (1 + 4 * ζ)); (0 < (1 + 4 * ζ).re) ∧ (1 + 4 * ζ ∈ slitPlane) ∧
 (S ^ 2 = 1 + 4 * ζ) ∧ (0 < S.re) ∧ (1 / 2 ≤ (1 + 2 * ζ + S).re) := by
 intro ζ S
 have hζ : ‖ζ‖ ≤ 80 / 441 := by
  have h1 := weinsteinZeta_norm_le (t := t) hz; have h2 := real_exp_neg_le_of_ge ht
  have h3 : Real.exp (-t) * ‖z‖ ≤ (10 / 9) * (1 / 8) :=
   mul_le_mul h2 hz (nnn z) (by norm_num)
  nlinarith
 have hre4 : (0 : ℝ) < (1 + 4 * ζ).re := by
  have h4 : ‖4 * ζ‖ ≤ 320 / 441 := by rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have habs : |(4 * ζ).re| ≤ ‖4 * ζ‖ := arln _
  have hlo := (abs_le.mp habs).1; simp only [add_re, one_re]; linarith
 have hslit : 1 + 4 * ζ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre4); have hne : 1 + 4 * ζ ≠ 0 := slitPlane_ne_zero hslit
 have hS2 : S ^ 2 = 1 + 4 * ζ := by
  dsimp only [S]; rw [sq, ← exp_add]
  have hhalf : (1 / 2 : ℂ) * log (1 + 4 * ζ) + (1 / 2 : ℂ) * log (1 + 4 * ζ) =
   log (1 + 4 * ζ) := by ring
  rw [hhalf, exp_log hne]
 have hSre : 0 < S.re := by
  dsimp only [S]; rw [Complex.exp_re]; refine mul_pos (Real.exp_pos _) ?_
  have him : ((1 / 2 : ℂ) * log (1 + 4 * ζ)).im = (1 / 2 : ℝ) * (1 + 4 * ζ).arg := by
   have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
   rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.log_im]
  rw [him]; have harg : |(1 + 4 * ζ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre4)
  have hbounds := abs_lt.mp harg; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
 have hden_re : (1 / 2 : ℝ) ≤ (1 + 2 * ζ + S).re := by
  have h2 : ‖2 * ζ‖ ≤ 160 / 441 := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have habs : |(2 * ζ).re| ≤ ‖2 * ζ‖ := arln _
  have hlo := (abs_le.mp habs).1; simp only [add_re, one_re]; linarith
 exact ⟨hre4, hslit, hS2, hSre, hden_re⟩

lemma weinsteinW_norm_le_general {t : ℝ} {z : ℂ} (ht : -(1 / 20 : ℝ) ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 ‖wW t z‖ ≤ (256 / 49 : ℝ) * Real.exp (-t) * ‖z‖ := by
 have hprops := wSqrtP ht hz
 have hden : (1 / 2 : ℝ) ≤ ‖1 + 2 * wZ t z +
  exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ :=
  hprops.2.2.2.2.trans (re_le_norm _)
 have hζ := weinsteinZeta_norm_le (t := t) hz; rw [wW, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
 have hpos : (0 : ℝ) < ‖1 + 2 * wZ t z +
  exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ := by linarith
 rw [div_le_iff₀ hpos]
 calc 2 * ‖wZ t z‖
     ≤ 2 * ((64 / 49 : ℝ) * Real.exp (-t) * ‖z‖) := by linarith
   _ = (256 / 49 : ℝ) * Real.exp (-t) * ‖z‖ * (1 / 2 : ℝ) := by ring
   _ ≤ (256 / 49 : ℝ) * Real.exp (-t) * ‖z‖ *
         ‖1 + 2 * wZ t z +
           exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ :=
       mll hden (by positivity)

lemma weinsteinW_norm_le_three_fourths {t : ℝ} {z : ℂ} (ht : -(1 / 20 : ℝ) ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 ‖wW t z‖ ≤ 3 / 4 := by
 have h1 := weinsteinW_norm_le_general ht hz; have h2 := real_exp_neg_le_of_ge ht
 have h3 : Real.exp (-t) * ‖z‖ ≤ (10 / 9) * (1 / 8) :=
  mul_le_mul h2 hz (nnn z) (by norm_num)
 nlinarith

lemma weinsteinW_norm_le {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 ‖wW t z‖ ≤ 4 * Real.exp (-t) * ‖z‖ := by
 have hprops := wSqrtP (by linarith : -(1 / 20 : ℝ) ≤ t) hz; have hζ : ‖wZ t z‖ ≤ (64 / 49 : ℝ) * Real.exp (-t) * ‖z‖ := weinsteinZeta_norm_le hz; have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
 have hζ_le : ‖wZ t z‖ ≤ 8 / 49 := by have : Real.exp (-t) * ‖z‖ ≤ 1 * (1 / 8) := mul_le_mul hexp hz (nnn z) zle1; nlinarith
 have hden_re : (33 / 49 : ℝ) ≤ (1 + 2 * wZ t z + exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))).re := by
  have h2 : ‖2 * wZ t z‖ ≤ 16 / 49 := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hlo := (abs_le.mp (arln (2 * wZ t z))).1; have hSre := hprops.2.2.2.1; simp only [add_re, one_re]; linarith
 have hden : (33 / 49 : ℝ) ≤ ‖1 + 2 * wZ t z +
  exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ :=
  hden_re.trans (re_le_norm _)
 rw [wW, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
 have hpos : (0 : ℝ) < ‖1 + 2 * wZ t z +
  exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ := by linarith
 rw [div_le_iff₀ hpos]
 calc 2 * ‖wZ t z‖
     ≤ 2 * ((64 / 49 : ℝ) * Real.exp (-t) * ‖z‖) := by linarith
   _ ≤ 4 * Real.exp (-t) * ‖z‖ * (33 / 49 : ℝ) := by
       have h0 : 0 ≤ Real.exp (-t) * ‖z‖ := by positivity
       nlinarith
   _ ≤ 4 * Real.exp (-t) * ‖z‖ *
         ‖1 + 2 * wZ t z +
           exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z))‖ :=
       mll hden (by positivity)

lemma wWh {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 ‖wW t z‖ ≤ 1 / 2 := by
 have h1 := weinsteinW_norm_le ht hz; have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); have h3 : Real.exp (-t) * ‖z‖ ≤ 1 * (1 / 8) := mul_le_mul h2 hz (nnn z) zle1; nlinarith

lemma weinsteinW_eq {t : ℝ} {z : ℂ} (ht : -(1 / 20 : ℝ) ≤ t) (hz : ‖z‖ ≤ 1 / 8) :
 wW t z / (1 - wW t z) ^ 2 = wZ t z := by
 have hprops := wSqrtP ht hz; set ζ := wZ t z; set S := exp ((1 / 2 : ℂ) * log (1 + 4 * ζ)); have hS2 : S ^ 2 = 1 + 4 * ζ := hprops.2.2.1
 have hD_ne : 1 + 2 * ζ + S ≠ 0 := by intro h0; have hre := hprops.2.2.2.2; rw [h0, zero_re] at hre; linarith
 have hw_lt : ‖wW t z‖ < 1 := (weinsteinW_norm_le_three_fourths ht hz).trans_lt (by norm_num)
 have h1w_ne : 1 - wW t z ≠ 0 := by intro h0; have : wW t z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
 have hw_def : wW t z = 2 * ζ / (1 + 2 * ζ + S) := rfl
 have h1w : 1 - wW t z = (1 + S) / (1 + 2 * ζ + S) := by rw [hw_def]; field_simp [hD_ne]; ring
 have h1w2 : (1 - wW t z) ^ 2 = 2 / (1 + 2 * ζ + S) := by rw [h1w, div_pow]; field_simp [hD_ne]; linear_combination hS2
 rw [h1w2, hw_def]; field_simp [hD_ne]

lemma weinsteinW_zero_t {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : wW 0 z = z := by
 have hprops := wSqrtP (t := 0) (by norm_num) hz; set ζ := wZ 0 z; set S := exp ((1 / 2 : ℂ) * log (1 + 4 * ζ))
 have h1z_ne : (1 : ℂ) - z ≠ 0 := by intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 set u : ℂ := (1 + z) / (1 - z)
 have hu_re : 0 < u.re := by
  have hnum : ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - ‖z‖ ^ 2 := by rw [mul_re]; simp only [add_re, one_re, add_im, one_im, zero_add, conj_re, conj_im, sub_re, sub_im, zero_sub, Complex.sq_norm, normSq_apply]; ring
  have hdiv : u = ((1 + z) * starRingEnd ℂ (1 - z)) / ((‖(1 : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
   dsimp only [u]
   rw [Complex.sq_norm, div_eq_div_iff h1z_ne (by
    exact_mod_cast (normSq_pos.mpr h1z_ne).ne')]
   rw [mul_assoc, Complex.conj_mul', ← ofReal_pow, Complex.sq_norm]
  rw [hdiv, div_ofReal_re, hnum]; refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)); nlinarith [nnn z]
 have hS2 : S ^ 2 = u ^ 2 := by rw [hprops.2.2.1]; dsimp only [ζ, wZ, u]; simp only [neg_zero, Real.exp_zero, ofReal_one, one_mul]; field_simp [h1z_ne]; ring
 have hSu : S = u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS2 with h | h
  · exact h
  · exfalso
    have h1 : 0 < S.re := hprops.2.2.2.1; rw [h, neg_re] at h1; linarith
 have hw_def : wW 0 z = 2 * ζ / (1 + 2 * ζ + S) := rfl
 have hD : 1 + 2 * ζ + S = 2 / (1 - z) ^ 2 := by rw [hSu]; dsimp only [ζ, wZ, u]; simp only [neg_zero, Real.exp_zero, ofReal_one, one_mul]; field_simp [h1z_ne]; ring
 rw [hw_def, hD]; dsimp only [ζ, wZ]; simp only [neg_zero, Real.exp_zero, ofReal_one, one_mul]; field_simp [h1z_ne]

lemma wQd {t : ℝ} (ht : -(1 / 20 : ℝ) ≤ t) :
 DOn (wQ t) (ball 0 (1 / 8)) := by
 intro z hz
 have hz' : ‖z‖ ≤ 1 / 8 := by rw [mb0] at hz; linarith
 have h1z_ne : (1 : ℂ) - z ≠ 0 := by intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz'; norm_num at hz'
 have hprops := wSqrtP ht hz'
 have hD_ne : 1 + 2 * wZ t z + exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z)) ≠ 0 := by intro h0; have := hprops.2.2.2.2; rw [h0, zero_re] at this; linarith
 have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ 2) z := ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2
 have hζ_diff : DifferentiableAt ℂ (wZ t) z := ((differentiableAt_const _).mul differentiableAt_id).div h1 (pow_ne_zero 2 h1z_ne)
 have h3 : DifferentiableAt ℂ (fun w ↦ log (1 + 4 * wZ t w)) z :=
  ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (4 : ℂ)).mul hζ_diff)).clog
   hprops.2.1
 have h5 : DifferentiableAt ℂ
  (fun w ↦ exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t w))) z :=
  ((differentiableAt_const (1 / 2 : ℂ)).mul h3).cexp
 have h4 : DifferentiableAt ℂ
  (fun w ↦ 1 + 2 * wZ t w + exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t w))) z :=
  ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (2 : ℂ)).mul hζ_diff)).add h5
 have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * ((Real.exp (-t) : ℂ) / (1 - w) ^ 2)) z :=
  (differentiableAt_const (2 : ℂ)).mul
   ((differentiableAt_const _).div h1 (pow_ne_zero 2 h1z_ne))
 exact (h2.div h4 hD_ne).differentiableWithinAt

lemma weinsteinW_differentiableOn_z {t : ℝ} (ht : -(1 / 20 : ℝ) ≤ t) :
 DOn (wW t) (ball 0 (1 / 8)) := by
 have hfun : wW t = fun z ↦ z * wQ t z := by ext z; exact weinsteinW_eq_mul_Q t z
 rw [hfun]; exact dOnI.mul (wQd ht)

lemma weinsteinW_hasDerivAt_t {t : ℝ} {z : ℂ} (ht : -(1 / 20 : ℝ) < t) (hz : ‖z‖ ≤ 1 / 8) :
 HasDerivAt (fun s : ℝ ↦ wW s z)
  (-wW t z * (1 - wW t z) / (1 + wW t z)) t := by
 have hprops := wSqrtP ht.le hz
 have hD_ne : 1 + 2 * wZ t z + exp ((1 / 2 : ℂ) * log (1 + 4 * wZ t z)) ≠ 0 := by intro h0; have := hprops.2.2.2.2; rw [h0, zero_re] at this; linarith
 have hexp_d : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
  simpa using h1.ofReal_comp
 have hζ_d : HasDerivAt (fun s : ℝ ↦ wZ s z) (-wZ t z) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * (z / (1 - z) ^ 2))
   (-(Real.exp (-t) : ℂ) * (z / (1 - z) ^ 2)) t := hexp_d.mul_const _
  have hfeq : (fun s : ℝ ↦ wZ s z) = fun s : ℝ ↦ (Real.exp (-s) : ℂ) * (z / (1 - z) ^ 2) := by ext s; simp only [wZ]; ring
  rw [hfeq]; convert h1 using 1; simp only [wZ]; ring
 have h5 : HasDerivAt (fun s : ℝ ↦ log (1 + 4 * wZ s z))
  ((4 * -wZ t z) / (1 + 4 * wZ t z)) t :=
  ((hζ_d.const_mul 4).const_add 1).clog_real hprops.2.1
 have hS_d := (h5.const_mul (1 / 2 : ℂ)).cexp; have hden_d := ((hζ_d.const_mul 2).const_add 1).add hS_d
 have h8 := (hζ_d.const_mul 2).div hden_d hD_ne; obtain ⟨w', hw_d⟩ : ∃ w', HasDerivAt (fun s : ℝ ↦ wW s z) w' t := ⟨_, h8⟩; have hw_lt : ‖wW t z‖ < 1 := (weinsteinW_norm_le_three_fourths ht.le hz).trans_lt (by norm_num)
 have h1w_ne : 1 - wW t z ≠ 0 := by intro h0; have : wW t z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
 have h1pw_ne : 1 + wW t z ≠ 0 := by intro h0; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
 have h1 : HasDerivAt (fun s : ℝ ↦ wW s z / (1 - wW s z) ^ 2)
  (-wZ t z) t := by
  refine hζ_d.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact weinsteinW_eq (le_of_lt hs) hz
 have h7 : HasDerivAt (fun s : ℝ ↦ (1 - wW s z) ^ 2)
  (2 * (1 - wW t z) * (-w')) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - wW s z) (-w') t := hw_d.const_sub 1
  have hmul : HasDerivAt (fun s : ℝ ↦ (1 - wW s z) * (1 - wW s z))
   ((-w') * (1 - wW t z) + (1 - wW t z) * (-w')) t := hsub.fun_mul hsub
  have hfun : (fun s : ℝ ↦ (1 - wW s z) ^ 2) =
   fun s : ℝ ↦ (1 - wW s z) * (1 - wW s z) := by ext s; ring
  rw [hfun]; exact hmul.congr_deriv (by ring)
 have h2 := hw_d.div h7 (pow_ne_zero 2 h1w_ne); have h3 := h2.unique h1; rw [← weinsteinW_eq ht.le hz] at h3
 have h4 : w' = -wW t z * (1 - wW t z) / (1 + wW t z) := by
  have hstep : w' * (1 + wW t z) = -wW t z * (1 - wW t z) := by
   have h1w2 : (1 - wW t z) ^ 2 ≠ 0 := pow_ne_zero 2 h1w_ne; have h1w4 : ((1 - wW t z) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1w2
   have hneg : -(wW t z / (1 - wW t z) ^ 2) = (-wW t z) / (1 - wW t z) ^ 2 := (neg_div _ _).symm; rw [hneg] at h3; have h6 := (div_eq_div_iff h1w4 h1w2).mp h3
   have hfac : (1 - wW t z) ^ 3 * (w' * (1 + wW t z) - (-wW t z * (1 - wW t z))) = 0 := by linear_combination h6
   exact sez.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 h1w_ne))
  exact eq_div_of_mul_eq h1pw_ne hstep
 rwa [h4] at hw_d

noncomputable def sigCC (N k : ℕ) (t : ℝ) : ℂ := tc (fun z ↦ wW t z ^ k / (1 - z) ^ 2) N

noncomputable def lamCC (N k : ℕ) (t : ℝ) : ℂ := tc (fun z ↦ wW t z ^ k * (1 - wW t z) / ((1 + wW t z) * (1 - z) ^ 2)) N

noncomputable def sigC (N k : ℕ) (t : ℝ) : ℝ := (sigCC N k t).re

noncomputable def lamC (N k : ℕ) (t : ℝ) : ℝ := (lamCC N k t).re

lemma sigmaCoeffC_eq_zero_of_gt {N k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hgt : N < k) :
 sigCC N k t = 0 := by
 have hfeq : (fun z : ℂ ↦ wW t z ^ k / (1 - z) ^ 2) = fun z : ℂ ↦ z ^ k * (wQ t z ^ k / (1 - z) ^ 2) := by ext z; rw [weinsteinW_eq_mul_Q, mul_pow]; ring
 rw [sigCC, hfeq]; refine tcoeff_zpow_mul_eq_zero (r := 1 / 8) (by norm_num) ?_ k N hgt
 refine ((wQd (by linarith)).pow k).div
  (((dOnC (1 : ℂ)).sub dOnI).pow 2) ?_
 intro z hz; rw [mb0] at hz; refine pow_ne_zero 2 fun h0 ↦ ?_; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz

lemma sigmaCoeff_eq_zero_of_gt {N k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hgt : N < k) :
 sigC N k t = 0 := by
 simp [sigC, sigmaCoeffC_eq_zero_of_gt ht hgt]

lemma lambdaCoeffC_eq_zero_of_gt {N k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hgt : N < k) :
 lamCC N k t = 0 := by
 have hfeq : (fun z : ℂ ↦ wW t z ^ k * (1 - wW t z) /
  ((1 + wW t z) * (1 - z) ^ 2)) =
  fun z : ℂ ↦ z ^ k * (wQ t z ^ k * (1 - wW t z) /
   ((1 + wW t z) * (1 - z) ^ 2)) := by
  ext z; rw [weinsteinW_eq_mul_Q, mul_pow]; ring
 rw [lamCC, hfeq]; refine tcoeff_zpow_mul_eq_zero (r := 1 / 8) (by norm_num) ?_ k N hgt
 refine (((wQd (by linarith)).pow k).mul
  ((dOnC 1).sub (weinsteinW_differentiableOn_z (by linarith)))).div
  (((dOnC 1).add (weinsteinW_differentiableOn_z (by linarith))).mul
   (((dOnC (1 : ℂ)).sub dOnI).pow 2)) ?_
 intro z hz; rw [mb0] at hz; refine mul_ne_zero ?_ (pow_ne_zero 2 ?_)
 · intro h0; have hw := wWh ht hz.le; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw; norm_num at hw
 · intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz

lemma lambdaCoeff_eq_zero_of_gt {N k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hgt : N < k) :
 lamC N k t = 0 := by
 simp [lamC, lambdaCoeffC_eq_zero_of_gt ht hgt]

lemma legendreSqCoeff_one_val (n : ℕ) : lSqC n 1 = (n + 1 : ℝ) := by rw [lSqC]; simp only [legendreP_at_one, mul_one, sum_const, card_range, nsmul_eq_mul]; push_cast; rfl

lemma sigmaCoeffC_zero {N k : ℕ} (hk : k ≤ N) :
 sigCC N k 0 = ((N + 1 - k : ℕ) : ℂ) := by
 have hcongr : (fun z : ℂ ↦ wW 0 z ^ k / (1 - z) ^ 2) =ᶠ[𝓝 0]
  (fun z : ℂ ↦ z ^ k * ((1 - z) ^ 2)⁻¹) := by
  refine Filter.eventuallyEq_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun z hz ↦ ?_
  rw [mb0] at hz; rw [weinsteinW_zero_t hz.le, div_eq_mul_inv]
 rw [sigCC, tcoeff_congr hcongr]
 have hdiff : DOn (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) (ball 0 (1 / 8)) := by
  refine (((dOnC (1 : ℂ)).sub dOnI).pow 2).inv ?_
  intro z hz; rw [mb0] at hz; refine pow_ne_zero 2 fun h0 ↦ ?_; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 rw [tcoeff_zpow_mul (r := 1 / 8) (by norm_num) hdiff k N hk]
 have hhs : ∀ z ∈ ball (0 : ℂ) (1 / 8), HasSum (fun m ↦ (lSqC m 1 : ℂ) * z ^ m) (((1 - z) ^ 2)⁻¹) := by
  intro z hz; rw [mb0] at hz; have h := hasSum_legendreSqCoeff (t := 1) (by norm_num) (by linarith : ‖z‖ < 1 / 4)
  have hsq : (1 : ℂ) - 2 * ((1 : ℝ) : ℂ) * z + z ^ 2 = (1 - z) ^ 2 := by push_cast; ring
  rwa [hsq] at h
 rw [tcoeff_eq_of_hasSum (R := 1 / 8) (by norm_num) hdiff hhs (N - k), legendreSqCoeff_one_val]
 have hnat : (N - k + 1 : ℕ) = N + 1 - k := by omega
 rw [← hnat]; push_cast; rfl

lemma sigmaCoeff_zero {N k : ℕ} (hk : k ≤ N) :
 sigC N k 0 = (N + 1 - k : ℝ) := by
 rw [sigC, sigmaCoeffC_zero hk, natCast_re, Nat.cast_sub (by omega)]; push_cast; ring

lemma sigmaCoeffC_sub_succ (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
 sigCC N k t - sigCC N (k + 1) t =
  lamCC N k t + lamCC N (k + 1) t := by
 have h1z_ne : ∀ z ∈ ball (0 : ℂ) (1 / 8), (1 - z) ^ 2 ≠ 0 := by intro z hz; rw [mb0] at hz; refine pow_ne_zero 2 fun h0 ↦ ?_; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have h1pw_ne : ∀ z ∈ ball (0 : ℂ) (1 / 8), 1 + wW t z ≠ 0 := by
  intro z hz; rw [mb0] at hz; intro h0; have hw := wWh ht hz.le; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw; norm_num at hw
 have hd_w : DOn (wW t) (ball 0 (1 / 8)) :=
  weinsteinW_differentiableOn_z (by linarith)
 have hd_1z : DOn (fun z : ℂ ↦ (1 - z) ^ 2) (ball 0 (1 / 8)) := ((dOnC (1 : ℂ)).sub dOnI).pow 2; have hd_s : ∀ j : ℕ, DOn (fun z ↦ wW t z ^ j / (1 - z) ^ 2) (ball 0 (1 / 8)) := fun j ↦ (hd_w.pow j).div hd_1z h1z_ne
 have hd_l : ∀ j : ℕ, DOn
  (fun z ↦ wW t z ^ j * (1 - wW t z) / ((1 + wW t z) * (1 - z) ^ 2))
  (ball 0 (1 / 8)) :=
  fun j ↦ ((hd_w.pow j).mul ((dOnC 1).sub hd_w)).div
   (((dOnC 1).add hd_w).mul hd_1z)
   (fun z hz ↦ mul_ne_zero (h1pw_ne z hz) (h1z_ne z hz))
 rw [sigCC, sigCC, lamCC, lamCC,
  ← tcoeff_sub (R := 1 / 8) (by norm_num) (hd_s k) (hd_s (k + 1)),
  ← tcoeff_add (R := 1 / 8) (by norm_num) (hd_l k) (hd_l (k + 1))]
 refine tcoeff_congr (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun z hz ↦ ?_) N
 have hne1 := h1z_ne z hz; have hne2 := h1pw_ne z hz; field_simp [hne1, hne2]; rw [pow_succ]; ring

lemma sigmaCoeff_sub_succ (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
 sigC N k t - sigC N (k + 1) t =
  lamC N k t + lamC N (k + 1) t := by
 have h := congr_arg Complex.re (sigmaCoeffC_sub_succ N k ht); simpa [sigC, lamC] using h

lemma lambdaCoeffC_eq_tcoeff_weinstein (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
 lamCC N k t =
  tc (fun z ↦ (Real.exp t : ℂ) * wW t z ^ (k + 1) / (1 - wW t z ^ 2))
   (N + 1) := by
 have hd_w : DOn (wW t) (ball 0 (1 / 8)) :=
  weinsteinW_differentiableOn_z (by linarith)
 have hd_1z : DOn (fun z : ℂ ↦ (1 - z) ^ 2) (ball 0 (1 / 8)) := ((dOnC (1 : ℂ)).sub dOnI).pow 2
 have hd_l : DOn
  (fun z ↦ wW t z ^ k * (1 - wW t z) / ((1 + wW t z) * (1 - z) ^ 2))
  (ball 0 (1 / 8)) := by
  refine ((hd_w.pow k).mul ((dOnC 1).sub hd_w)).div
   (((dOnC 1).add hd_w).mul hd_1z) ?_
  intro z hz; rw [mb0] at hz; refine mul_ne_zero ?_ (pow_ne_zero 2 ?_)
  · intro h0; have hw := wWh ht hz.le; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw; norm_num at hw
  · intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 rw [lamCC, ← tcoeff_id_mul (R := 1 / 8) (by norm_num) hd_l N]; refine tcoeff_congr (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun z hz ↦ ?_) (N + 1)
 rw [mb0] at hz; have hw := wWh ht hz.le
 have h1z_ne : (1 : ℂ) - z ≠ 0 := by intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have h1w_ne : 1 - wW t z ≠ 0 := by intro h0; have : wW t z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hw; norm_num at hw
 have h1pw_ne : 1 + wW t z ≠ 0 := by intro h0; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw; norm_num at hw
 have h1w2_ne : 1 - wW t z ^ 2 ≠ 0 := by
  have : 1 - wW t z ^ 2 = (1 - wW t z) * (1 + wW t z) := by ring
  rw [this]; exact mul_ne_zero h1w_ne h1pw_ne
 have hweq := weinsteinW_eq (t := t) (by linarith) hz.le
 have hrel : z / (1 - z) ^ 2 = (Real.exp t : ℂ) * (wW t z / (1 - wW t z) ^ 2) := by
  rw [hweq, wZ]
  have hexp : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  calc z / (1 - z) ^ 2
      = ((Real.exp t : ℂ) * (Real.exp (-t) : ℂ)) * (z / (1 - z) ^ 2) := by rw [hexp, one_mul]
    _ = (Real.exp t : ℂ) * ((Real.exp (-t) : ℂ) * z / (1 - z) ^ 2) := by ring
 calc z * (wW t z ^ k * (1 - wW t z) / ((1 + wW t z) * (1 - z) ^ 2))
     = (z / (1 - z) ^ 2) * (wW t z ^ k * (1 - wW t z) / (1 + wW t z)) := by
         rw [← div_div]; ring
   _ = ((Real.exp t : ℂ) * (wW t z / (1 - wW t z) ^ 2)) *
         (wW t z ^ k * (1 - wW t z) / (1 + wW t z)) := by rw [hrel]
   _ = (Real.exp t : ℂ) * wW t z ^ (k + 1) / (1 - wW t z ^ 2) := by
         field_simp [h1w_ne, h1pw_ne, h1w2_ne]
         rw [pow_succ]; ring

lemma weinstein_identity {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
 let w := wW t z; let y := Real.sqrt (1 - Real.exp (-t))
 (Real.exp t : ℂ) * w / (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) =
  z / (1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) := by
 intro w y; have hy2 : y ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt (by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]); have hw : ‖w‖ ≤ 1 / 2 := wWh ht hz
 have h1z_ne : (1 : ℂ) - z ≠ 0 := by intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have h1w_ne : (1 : ℂ) - w ≠ 0 := by intro h0; have : w = 1 := (sez.mp h0).symm; rw [this, norm_one] at hw; norm_num at hw
 have h6 : 1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2 ≠ 0 := by
  have hfac : 1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2 = (1 - w * exp ((φ : ℂ) * I)) * (1 - w * exp (-(φ : ℂ) * I)) := by
   have hcos : (Real.cos φ : ℂ) = (exp ((φ : ℂ) * I) + exp (-(φ : ℂ) * I)) / 2 := by rw [Complex.ofReal_cos, Complex.cos]
   rw [hcos]
   have hmul : exp ((φ : ℂ) * I) * exp (-(φ : ℂ) * I) = 1 := by rw [← exp_add]; simp
   linear_combination -w ^ 2 * hmul
  rw [hfac]; refine mul_ne_zero ?_ ?_ <;> intro h0
  · have : ‖w * exp ((φ : ℂ) * I)‖ = 1 := by rw [← sez.mp h0, norm_one]
    rw [norm_mul, neom, mul_one] at this; linarith
  · have : ‖w * exp (-(φ : ℂ) * I)‖ = 1 := by rw [← sez.mp h0, norm_one]
    rw [norm_mul, show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
     neom, mul_one] at this; linarith
 have hξ_abs : |y ^ 2 + (1 - y ^ 2) * Real.cos φ| ≤ 1 := by
  have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have h0 : 0 ≤ y ^ 2 := sq_nonneg y
  have h1 : 0 ≤ 1 - y ^ 2 := by rw [hy2]; linarith [Real.exp_pos (-t)]
  rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
 have h5 : 1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2 ≠ 0 := by
  intro h0
  have hsub : 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z - z ^ 2 = 1 := by linear_combination -h0
  have hle : ‖2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z - z ^ 2‖ ≤ 17 / 64 := by
   calc ‖2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z - z ^ 2‖
       ≤ ‖2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z‖ + ‖z ^ 2‖ := norm_sub_le _ _
     _ = 2 * |y ^ 2 + (1 - y ^ 2) * Real.cos φ| * ‖z‖ + ‖z‖ ^ 2 := by
         rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real,
           Real.norm_eq_abs, norm_pow]
     _ ≤ 2 * 1 * (1 / 8) + (1 / 8) ^ 2 := by nlinarith [nnn z]
     _ = 17 / 64 := by norm_num
  rw [hsub, norm_one] at hle; norm_num at hle
 have hweq : w / (1 - w) ^ 2 = (Real.exp (-t) : ℂ) * z / (1 - z) ^ 2 :=
  weinsteinW_eq (by linarith) hz
 have hexp : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
 have hratio : (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) / (1 - w) ^ 2 = (1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) / (1 - z) ^ 2 := by
  calc (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) / (1 - w) ^ 2
      = 1 + 2 * (1 - (Real.cos φ : ℂ)) * (w / (1 - w) ^ 2) := by
          field_simp [h1w_ne]; ring
    _ = 1 + 2 * (1 - (Real.cos φ : ℂ)) * ((Real.exp (-t) : ℂ) * z / (1 - z) ^ 2) := by
          rw [hweq]
    _ = (1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) / (1 - z) ^ 2 := by
          rw [hy2]; push_cast
          field_simp [h1z_ne]; ring
 rw [div_eq_div_iff h6 h5]
 have h1 : (Real.exp t : ℂ) * (w / (1 - w) ^ 2) = z / (1 - z) ^ 2 := by
  rw [hweq]
  calc (Real.exp t : ℂ) * ((Real.exp (-t) : ℂ) * z / (1 - z) ^ 2)
      = ((Real.exp t : ℂ) * (Real.exp (-t) : ℂ)) * (z / (1 - z) ^ 2) := by ring
    _ = z / (1 - z) ^ 2 := by rw [hexp, one_mul]
 have h2 : (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) * (1 - z) ^ 2 = (1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) * (1 - w) ^ 2 := by
  rwa [div_eq_div_iff (pow_ne_zero 2 h1w_ne) (pow_ne_zero 2 h1z_ne)] at hratio
 have h3 : (Real.exp t : ℂ) * w * (1 - z) ^ 2 = z * (1 - w) ^ 2 := by
  have h1' : ((Real.exp t : ℂ) * w) / (1 - w) ^ 2 = z / (1 - z) ^ 2 := by rw [mul_div_assoc, h1]
  exact (div_eq_div_iff (pow_ne_zero 2 h1w_ne) (pow_ne_zero 2 h1z_ne)).mp h1'
 have h4 : (1 - w) ^ 2 * ((Real.exp t : ℂ) * w * (1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) - z * (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2)) = 0 := by
  have h7 : (Real.exp t : ℂ) * w * ((1 - 2 * ((y ^ 2 + (1 - y ^ 2) * Real.cos φ : ℝ) : ℂ) * z + z ^ 2) * (1 - w) ^ 2) =
   (Real.exp t : ℂ) * w * ((1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) * (1 - z) ^ 2) := by rw [← h2]
  linear_combination h7 + (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) * h3
 exact sez.mp ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 h1w_ne))

lemma weinstein_trig_decomp (N : ℕ) (φ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
 let u := exp ((φ : ℂ) * I)
 w / (1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2) =
  (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (w ^ (k.natAbs + 1) / (1 - w ^ 2)) * u ^ k) +
   w ^ (N + 2) / (1 - w ^ 2) *
    (u ^ (N + 1) / (1 - w * u) + (u⁻¹) ^ (N + 1) / (1 - w * u⁻¹)) := by
 intro u; have hu_norm : ‖u‖ = 1 := neom φ; have hu_ne : u ≠ 0 := exp_ne_zero _
 have h5 : 1 - w * u ≠ 0 := by
  intro h0; have : ‖w * u‖ = 1 := by rw [← sez.mp h0, norm_one]
  rw [norm_mul, hu_norm, mul_one] at this; linarith
 have h1 : 1 - w * u⁻¹ ≠ 0 := by
  intro h0; have : ‖w * u⁻¹‖ = 1 := by rw [← sez.mp h0, norm_one]
  rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one] at this; linarith
 have h1w2_ne : 1 - w ^ 2 ≠ 0 := by
  intro h0; have : ‖w ^ 2‖ = 1 := by rw [← sez.mp h0, norm_one]
  rw [norm_pow] at this; nlinarith [nnn w]
 have hden : 1 - 2 * (Real.cos φ : ℂ) * w + w ^ 2 = (1 - w * u) * (1 - w * u⁻¹) := by
  have hcos : (Real.cos φ : ℂ) = (u + u⁻¹) / 2 := by rw [Complex.ofReal_cos, Complex.cos]; dsimp only [u]; rw [← exp_neg, neg_mul]
  rw [hcos]; field_simp [hu_ne]; ring
 have hsplit : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, w ^ k.natAbs * u ^ k = (∑ j ∈ range (N + 1), (w * u) ^ j) + (∑ j ∈ Finset.Icc 1 N, (w * u⁻¹) ^ j) := by
  have h12 : Finset.Icc (-(N : ℤ)) (N : ℤ) = Finset.Icc (0 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1 : ℤ) := by ext k; simp only [Finset.mem_union, fmi]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1 : ℤ)) := by rw [Finset.disjoint_left]; intro k hk1 hk2; rw [fmi] at hk1 hk2; omega
  rw [h12, Finset.sum_union hdisj]; congr 1
  · refine sum_bij (fun (k : ℤ) _ ↦ k.toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [fmi] at hk; rw [fmr]; omega
    · intro k1 hk1 k2 hk2 h; rw [fmi] at hk1 hk2; omega
    · intro j hj; rw [fmr] at hj; exact ⟨(j : ℤ), fmi.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [fmi] at hk
      have hnat : k.natAbs = k.toNat := by omega
      have hk_eq : k = (k.toNat : ℤ) := by omega
      rw [hnat, mul_pow]; congr 1
      conv_lhs => rw [hk_eq]
      rw [zpow_natCast]
  · refine sum_bij (fun (k : ℤ) _ ↦ (-k).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [fmi] at hk; rw [fmi]; omega
    · intro k1 hk1 k2 hk2 h; rw [fmi] at hk1 hk2; omega
    · intro j hj; rw [fmi] at hj; exact ⟨-(j : ℤ), fmi.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [fmi] at hk
      have hnat : k.natAbs = (-k).toNat := by omega
      have hk_eq : k = -((-k).toNat : ℤ) := by omega
      rw [hnat, mul_pow]; congr 1
      conv_lhs => rw [hk_eq]
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
 have h3 : ∀ q : ℂ, 1 - q ≠ 0 → ∑ j ∈ range (N + 1), q ^ j = (1 - q ^ (N + 1)) / (1 - q) := by
  intro q hq; have hne : q ≠ 1 := fun h ↦ hq (by rw [h, sub_self]); rw [geom_sum_eq hne]
  have h14 : q - 1 = -(1 - q) := by ring
  have h13 : q ^ (N + 1) - 1 = -(1 - q ^ (N + 1)) := by ring
  rw [h14, h13, neg_div_neg_eq]
 have h11 : ∑ j ∈ range (N + 1), (w * u) ^ j = (1 - (w * u) ^ (N + 1)) / (1 - w * u) := h3 (w * u) h5
 have h10 : ∑ j ∈ Finset.Icc 1 N, (w * u⁻¹) ^ j = (w * u⁻¹ - (w * u⁻¹) ^ (N + 1)) / (1 - w * u⁻¹) := by
  have hsum0 : ∑ j ∈ range (N + 1), (w * u⁻¹) ^ j = 1 + ∑ j ∈ Finset.Icc 1 N, (w * u⁻¹) ^ j := by
   rw [sum_range_succ', pow_zero, add_comm]; congr 1; refine sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
   · intro j hj; rw [fmr] at hj; exact fmi.mpr ⟨by omega, by omega⟩
   · intro j1 _ j2 _ h; omega
   · intro j hj; rw [fmi] at hj; exact ⟨j - 1, fmr.mpr (by omega), by omega⟩
   · intro _ _; rfl
  have h15 := h3 (w * u⁻¹) h1
  have hsub : ∑ j ∈ Finset.Icc 1 N, (w * u⁻¹) ^ j =
   (1 - (w * u⁻¹) ^ (N + 1)) / (1 - w * u⁻¹) - 1 := by linear_combination h15 - hsum0
  rw [hsub]; rw [div_sub_one h1]; congr 1; ring
 have h2 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (w ^ (k.natAbs + 1) / (1 - w ^ 2)) * u ^ k = (w / (1 - w ^ 2)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, w ^ k.natAbs * u ^ k := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
 rw [hden, h2, hsplit, h11, h10, mul_pow, mul_pow]; set v : ℂ := u⁻¹; have huv : u * v = 1 := mul_inv_cancel₀ hu_ne
 have hw_eq : w ^ (N + 2) = w * w ^ (N + 1) := by rw [pow_succ']
 rw [hw_eq]
 have hpart1 : (1 - w ^ (N + 1) * u ^ (N + 1)) / (1 - w * u) +
  (w * v - w ^ (N + 1) * v ^ (N + 1)) / (1 - w * v) +
  w ^ (N + 1) * (u ^ (N + 1) / (1 - w * u) + v ^ (N + 1) / (1 - w * v)) =
  (1 - w ^ 2) / ((1 - w * u) * (1 - w * v)) := by
  have h8 : (1 - w ^ (N + 1) * u ^ (N + 1)) / (1 - w * u) + w ^ (N + 1) * (u ^ (N + 1) / (1 - w * u)) = 1 / (1 - w * u) := by rw [mul_div_assoc', ← add_div]; congr 1; ring
  have h7 : (w * v - w ^ (N + 1) * v ^ (N + 1)) / (1 - w * v) + w ^ (N + 1) * (v ^ (N + 1) / (1 - w * v)) = w * v / (1 - w * v) := by rw [mul_div_assoc', ← add_div]; congr 1; ring
  have h6 : 1 / (1 - w * u) + w * v / (1 - w * v) = (1 - w ^ 2) / ((1 - w * u) * (1 - w * v)) := by rw [div_add_div _ _ h5 h1]; congr 1; linear_combination -w ^ 2 * huv
  linear_combination h8 + h7 + h6
 have h4 :
  w / (1 - w ^ 2) * ((1 - w ^ (N + 1) * u ^ (N + 1)) / (1 - w * u) + (w * v - w ^ (N + 1) * v ^ (N + 1)) / (1 - w * v)) +
  w * w ^ (N + 1) / (1 - w ^ 2) * (u ^ (N + 1) / (1 - w * u) + v ^ (N + 1) / (1 - w * v)) =
  w / (1 - w ^ 2) * ((1 - w ^ (N + 1) * u ^ (N + 1)) / (1 - w * u) + (w * v - w ^ (N + 1) * v ^ (N + 1)) / (1 - w * v) +
   w ^ (N + 1) * (u ^ (N + 1) / (1 - w * u) + v ^ (N + 1) / (1 - w * v))) := by ring
 rw [h4, hpart1]
 have h9 : w / (1 - w ^ 2) * ((1 - w ^ 2) / ((1 - w * u) * (1 - w * v))) = w / ((1 - w * u) * (1 - w * v)) := by rw [div_mul_div_comm, mul_comm w (1 - w ^ 2), mul_div_mul_left _ _ h1w2_ne]
 exact h9.symm

theorem lambdaCoeff_nonneg_and_real (N k : ℕ) (hk : k ≤ N) {t : ℝ} (ht : 0 ≤ t) :
 0 ≤ lamC N k t ∧ (lamC N k t : ℂ) = lamCC N k t := by
 let y : ℝ := Real.sqrt (1 - Real.exp (-t)); have hy0 : 0 ≤ y := Real.sqrt_nonneg _
 have hy1 : y ≤ 1 := by rw [Real.sqrt_le_one]; linarith [Real.exp_pos (-t)]
 have h5 : ∃ C : ℤ → ℝ, (∀ j : ℤ, 0 ≤ C j) ∧
  ∀ φ : ℝ, (lSqC N (y ^ 2 + (1 - y ^ 2) * Real.cos φ) : ℂ) =
   ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (C j : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I) := by
  choose B hB_nn hB_eq using fun m : ℕ ↦ legendreP_fourier_nonneg m y hy0 hy1
  let Bext : ℕ → ℤ → ℝ := fun m r ↦ if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then B m r else 0
  have h9 : ∀ m r, 0 ≤ Bext m r := fun m r ↦ by
   dsimp only [Bext]; split_ifs
   · exact hB_nn m r
   · exact le_rfl
  let C : ℤ → ℝ := fun j ↦
   ∑ a ∈ range (N + 1), ∑ r ∈ Finset.Icc (-(a : ℤ)) a, Bext a r * Bext (N - a) (j - r)
  refine ⟨C, fun j ↦ sum_nonneg fun a _ ↦ sum_nonneg fun r _ ↦ mul_nonneg (h9 _ _) (h9 _ _), fun φ ↦ ?_⟩
  rw [lSqC, ofReal_sum]
  have hprod : ∀ a ∈ range (N + 1),
   ((legP a (y ^ 2 + (1 - y ^ 2) * Real.cos φ) * legP (N - a) (y ^ 2 + (1 - y ^ 2) * Real.cos φ) : ℝ) : ℂ) =
   ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    ((∑ r ∈ Finset.Icc (-(a : ℤ)) a, Bext a r * Bext (N - a) (j - r) : ℝ) : ℂ) *
     exp ((j : ℂ) * (φ : ℂ) * I) := by
   intro a ha; rw [fmr] at ha; rw [ofReal_mul, hB_eq a φ, hB_eq (N - a) φ, sum_mul]; simp_rw [mul_sum]
   have hinner : ∀ r ∈ Finset.Icc (-(a : ℤ)) a,
    ∑ s ∈ Finset.Icc (-((N - a : ℕ) : ℤ)) (N - a : ℕ), ((B a r : ℂ) * exp ((r : ℂ) * (φ : ℂ) * I)) * ((B (N - a) s : ℂ) * exp ((s : ℂ) * (φ : ℂ) * I)) =
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
     ((Bext a r * Bext (N - a) (j - r) : ℝ) : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I) := by
    intro r hr; rw [fmi] at hr; symm
    rw [← sum_filter_of_ne (p := fun j : ℤ ↦ -((N - a : ℕ) : ℤ) ≤ j - r ∧ j - r ≤ ((N - a : ℕ) : ℤ))
     (fun j _ hne ↦ by
      by_contra h
      exact hne (by simp only [Bext, if_neg h, mul_zero, ofReal_zero, zero_mul]))]
    symm
    refine sum_bij (fun s _ ↦ r + s) ?_ ?_ ?_ ?_
    · intro s hs; rw [fmi] at hs; rw [mem_filter, fmi]; omega
    · intro s1 _ s2 _ h; omega
    · intro j hj; rw [mem_filter, fmi] at hj; exact ⟨j - r, fmi.mpr hj.2, by omega⟩
    · intro s hs; rw [fmi] at hs; simp only [Bext, add_sub_cancel_left, if_pos hr, if_pos hs, ofReal_mul]
      rw [show ((r + s : ℤ) : ℂ) * (φ : ℂ) * I =
       (r : ℂ) * (φ : ℂ) * I + (s : ℂ) * (φ : ℂ) * I by push_cast; ring, exp_add]
      ring
   rw [sum_congr rfl hinner, sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [ofReal_sum, sum_mul]
  rw [sum_congr rfl hprod, sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; dsimp only [C]; rw [ofReal_sum, sum_mul]
 obtain ⟨C, hC_nn, hC_eq⟩ := h5
 have h17 : ∀ φ : ℝ,
  (lSqC N (y ^ 2 + (1 - y ^ 2) * Real.cos φ) : ℂ) =
   ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    lamCC N j.natAbs t * exp ((j : ℂ) * (φ : ℂ) * I) := by
  intro φ; set ξ : ℝ := y ^ 2 + (1 - y ^ 2) * Real.cos φ; have hy2 : y ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt (by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)])
  have hξ_abs : |ξ| ≤ 1 := by
   have hc := abs_le.mp (Real.abs_cos_le_one φ); have h0 : 0 ≤ y ^ 2 := sq_nonneg y
   have h1 : 0 ≤ 1 - y ^ 2 := by rw [hy2]; linarith [Real.exp_pos (-t)]
   rw [abs_le]; constructor <;> nlinarith
  have h8 :
   tc (fun z : ℂ ↦ z / (1 - 2 * (ξ : ℂ) * z + z ^ 2)) (N + 1) =
    (lSqC N ξ : ℂ) := by
   have hfeq : (fun z : ℂ ↦ z / (1 - 2 * (ξ : ℂ) * z + z ^ 2)) = fun z : ℂ ↦ z * (1 - 2 * (ξ : ℂ) * z + z ^ 2)⁻¹ := by ext z; rw [div_eq_mul_inv]
   have h6 : DOn (fun z : ℂ ↦ (1 - 2 * (ξ : ℂ) * z + z ^ 2)⁻¹)
    (ball 0 (1 / 8)) := by
    refine (((dOnC 1).sub ((dOnC (2 * (ξ : ℂ))).mul dOnI)).add (dOnI.pow 2)).inv ?_
    intro z hz; rw [mb0] at hz; intro h0; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at h0
    have hsub : 2 * (ξ : ℂ) * z - z ^ 2 = 1 := by linear_combination -h0
    have hle : ‖2 * (ξ : ℂ) * z - z ^ 2‖ ≤ 17 / 64 := by
     calc ‖2 * (ξ : ℂ) * z - z ^ 2‖
         ≤ ‖2 * (ξ : ℂ) * z‖ + ‖z ^ 2‖ := norm_sub_le _ _
       _ = 2 * |ξ| * ‖z‖ + ‖z‖ ^ 2 := by
           rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real,
             Real.norm_eq_abs, norm_pow]
       _ ≤ 2 * 1 * (1 / 8) + (1 / 8) ^ 2 := by nlinarith [nnn z]
       _ = 17 / 64 := by norm_num
    rw [hsub, norm_one] at hle; norm_num at hle
   rw [hfeq, tcoeff_id_mul (R := 1 / 8) (by norm_num) h6 N]
   refine tcoeff_eq_of_hasSum (R := 1 / 8) (a := fun m ↦ (lSqC m ξ : ℂ))
    (by norm_num) h6 (fun z hz ↦ ?_) N
   rw [mb0] at hz; exact hasSum_legendreSqCoeff hξ_abs (by linarith : ‖z‖ < 1 / 4)
  set u : ℂ := exp ((φ : ℂ) * I)
  have h13 : (fun z : ℂ ↦ z / (1 - 2 * (ξ : ℂ) * z + z ^ 2)) =ᶠ[𝓝 0]
   (fun z : ℂ ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) / (1 - wW t z ^ 2)) * u ^ j) + (Real.exp t : ℂ) * wW t z ^ (N + 2) / (1 - wW t z ^ 2) *
     (u ^ (N + 1) / (1 - wW t z * u) + (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) := by
   refine Filter.eventuallyEq_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun z hz ↦ ?_
   rw [mb0] at hz; dsimp only [ξ]; rw [← weinstein_identity ht φ hz.le]; have hw : ‖wW t z‖ < 1 := (wWh ht hz.le).trans_lt (by norm_num); have hd := weinstein_trig_decomp N φ hw
   have hmul : (Real.exp t : ℂ) * wW t z /
    (1 - 2 * (Real.cos φ : ℂ) * wW t z + wW t z ^ 2) =
    (Real.exp t : ℂ) * (wW t z /
     (1 - 2 * (Real.cos φ : ℂ) * wW t z + wW t z ^ 2)) := by ring
   rw [hmul, hd, mul_add, mul_sum]; congr 1
   · refine sum_congr rfl fun j _ ↦ by ring
   · ring
  have hd_w : DOn (wW t) (ball 0 (1 / 8)) :=
   weinsteinW_differentiableOn_z (by linarith)
  have h1w2_ne : ∀ z ∈ ball (0 : ℂ) (1 / 8), 1 - wW t z ^ 2 ≠ 0 := by
   intro z hz; rw [mb0] at hz; have hw := wWh ht hz.le
   intro h0; have : ‖wW t z ^ 2‖ = 1 := by rw [← sez.mp h0, norm_one]
   rw [norm_pow] at this; nlinarith [nnn (wW t z)]
  have h7 : ∀ j : ℤ, DOn
   (fun z ↦ ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) / (1 - wW t z ^ 2)) * u ^ j) (ball 0 (1 / 8)) := fun j ↦
   (((dOnC _).mul (hd_w.pow _)).div ((dOnC 1).sub (hd_w.pow 2)) h1w2_ne).mul (dOnC _)
  have h16 : DOn
   (fun z ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
     (1 - wW t z ^ 2)) * u ^ j) (ball 0 (1 / 8)) := by
   intro z hz; exact DifferentiableWithinAt.fun_sum fun j _ ↦ h7 j z hz
  have h3 : DOn
   (fun z ↦ (Real.exp t : ℂ) * wQ t z ^ (N + 2) / (1 - wW t z ^ 2) * (u ^ (N + 1) / (1 - wW t z * u) +
     (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) (ball 0 (1 / 8)) := by
   have hu_norm : ‖u‖ = 1 := neom φ
   refine (((dOnC _).mul
    ((wQd (by linarith)).pow (N + 2))).div
    ((dOnC 1).sub (hd_w.pow 2)) h1w2_ne).mul ?_
   refine ((dOnC _).div
    ((dOnC 1).sub (hd_w.mul (dOnC u))) ?_).add
    ((dOnC _).div ((dOnC 1).sub (hd_w.mul (dOnC u⁻¹))) ?_)
   · intro z hz; rw [mb0] at hz; have hw := wWh ht hz.le; intro h0; change 1 - wW t z * u = 0 at h0
     have : ‖wW t z * u‖ = 1 := by rw [← sez.mp h0, norm_one]
     rw [norm_mul, hu_norm, mul_one] at this; linarith
   · intro z hz; rw [mb0] at hz; have hw := wWh ht hz.le; intro h0; change 1 - wW t z * u⁻¹ = 0 at h0
     have : ‖wW t z * u⁻¹‖ = 1 := by rw [← sez.mp h0, norm_one]
     rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one] at this; linarith
  have h11 : (fun z : ℂ ↦ (Real.exp t : ℂ) * wW t z ^ (N + 2) / (1 - wW t z ^ 2) *
    (u ^ (N + 1) / (1 - wW t z * u) + (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) =
   fun z : ℂ ↦ z ^ (N + 2) * ((Real.exp t : ℂ) * wQ t z ^ (N + 2) / (1 - wW t z ^ 2) * (u ^ (N + 1) / (1 - wW t z * u) +
      (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) := by
   ext z; rw [weinsteinW_eq_mul_Q, mul_pow]; ring
  have hd_rem : DOn
   (fun z ↦ (Real.exp t : ℂ) * wW t z ^ (N + 2) / (1 - wW t z ^ 2) * (u ^ (N + 1) / (1 - wW t z * u) +
     (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) (ball 0 (1 / 8)) := by
   rw [h11]; exact (dOnI.pow (N + 2)).mul h3
  have h10 : tc
   (fun z ↦ (Real.exp t : ℂ) * wW t z ^ (N + 2) / (1 - wW t z ^ 2) * (u ^ (N + 1) / (1 - wW t z * u) +
     (u⁻¹) ^ (N + 1) / (1 - wW t z * u⁻¹))) (N + 1) = 0 := by
   rw [h11]; exact tcoeff_zpow_mul_eq_zero (r := 1 / 8) (by norm_num) h3 (N + 2) (N + 1) (by omega)
  have h4 : ∀ (S : Finset ℤ),
   tc (fun z ↦ ∑ j ∈ S, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) / (1 - wW t z ^ 2)) * u ^ j) (N + 1) =
   ∑ j ∈ S, tc (fun z ↦ ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
     (1 - wW t z ^ 2)) * u ^ j) (N + 1) := by
   intro S
   induction S using Finset.induction_on with
   | empty => simp only [sum_empty]; rw [tcoeff_def]; simp
   | insert a s ha ih =>
    have hfeq : (fun z ↦ ∑ j ∈ insert a s, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
      (1 - wW t z ^ 2)) * u ^ j) =
     fun z ↦ (((Real.exp t : ℂ) * wW t z ^ (a.natAbs + 1) / (1 - wW t z ^ 2)) * u ^ a) +
     ∑ j ∈ s, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
      (1 - wW t z ^ 2)) * u ^ j := by
     ext z; exact sum_insert ha
    have hds : DOn (fun z ↦ ∑ j ∈ s, ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
      (1 - wW t z ^ 2)) * u ^ j) (ball 0 (1 / 8)) := fun z hz ↦
     DifferentiableWithinAt.fun_sum fun j _ ↦ h7 j z hz
    rw [hfeq, sum_insert ha,
     tcoeff_add (R := 1 / 8) (by norm_num) (h7 a) hds, ih]
  rw [← h8, tcoeff_congr h13,
   tcoeff_add (R := 1 / 8) (by norm_num) h16 hd_rem, h10, add_zero, h4]
  refine sum_congr rfl fun j _ ↦ ?_
  have hpull : (fun z ↦ ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
   (1 - wW t z ^ 2)) * u ^ j) =
   fun z ↦ u ^ j * ((Real.exp t : ℂ) * wW t z ^ (j.natAbs + 1) /
    (1 - wW t z ^ 2)) := by ext z; ring
  rw [hpull, tcoeff_const_mul, ← lambdaCoeffC_eq_tcoeff_weinstein N j.natAbs ht]
  have huz : u ^ j = exp ((j : ℂ) * (φ : ℂ) * I) := by dsimp only [u]; rw [← Complex.exp_int_mul]; congr 1; ring
  rw [huz, mul_comm]
 have h14 : lamCC N k t = (C (k : ℤ) : ℂ) := by
  have h12 :
   ∫ φ in (0 : ℝ)..(2 * π),
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, lamCC N j.natAbs t * exp ((j : ℂ) * (φ : ℂ) * I)) *
    exp (-(k : ℂ) * (φ : ℂ) * I) =
   ∫ φ in (0 : ℝ)..(2 * π),
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (C j : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I)) *
    exp (-(k : ℂ) * (φ : ℂ) * I) := by
   refine intervalIntegral.integral_congr fun φ _ ↦ ?_
   rw [← h17 φ, hC_eq φ]
  have h15 : ∀ (a : ℤ → ℂ),
   ∫ φ in (0 : ℝ)..(2 * π),
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j * exp ((j : ℂ) * (φ : ℂ) * I)) *
     exp (-(k : ℂ) * (φ : ℂ) * I) = (2 * π : ℂ) * a (k : ℤ) := by
   intro a
   have hsimp : (fun φ : ℝ ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j * exp ((j : ℂ) * (φ : ℂ) * I)) *
     exp (-(k : ℂ) * (φ : ℂ) * I)) =
    fun φ : ℝ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
     a j * exp (((j - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ) * I) := by
    ext φ
    rw [sum_mul]; refine sum_congr rfl fun j _ ↦ ?_; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
   rw [hsimp, intervalIntegral.integral_finsetSum]
   · have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) N,
       ∫ φ in (0 : ℝ)..(2 * π), a j * exp (((j - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ) * I) =
       if j = (k : ℤ) then (2 * π : ℂ) * a (k : ℤ) else 0 := by
      intro j _; rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]; split_ifs with h1 h2
      · subst h2; ring
      · omega
      · omega
      · simp
     rw [sum_congr rfl hterm, sum_ite_eq',
      if_pos (fmi.mpr ⟨by omega, by omega⟩)]
   · intro j _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h15, h15] at h12
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hres := mul_left_cancel₀ h2pi_ne h12; simpa using hres
 rw [lamC, h14, ofReal_re]; exact ⟨hC_nn (k : ℤ), rfl⟩

lemma lambdaCoeff_nonneg (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lamC N k t := by
 by_cases hk : k ≤ N
 · exact (lambdaCoeff_nonneg_and_real N k hk ht).1
 · rw [lambdaCoeff_eq_zero_of_gt ht (by omega)]

lemma sigmaCoeff_norm_le (N k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
 |sigC N k t| ≤ 2 * (10 : ℝ) ^ N * Real.exp (-t) := by
 have habs : |sigC N k t| ≤ ‖sigCC N k t‖ := arln _
 refine habs.trans ?_
 have hd_w : DOn (wW t) (ball 0 (1 / 8)) :=
  weinsteinW_differentiableOn_z (by linarith)
 have hd_f : DOn (fun z ↦ wW t z ^ k / (1 - z) ^ 2) (ball 0 (1 / 8)) := by
  refine (hd_w.pow k).div (((dOnC 1).sub dOnI).pow 2) ?_
  intro z hz; rw [mb0] at hz; refine pow_ne_zero 2 fun h0 ↦ ?_; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have hM : ∀ z ∈ closedBall (0 : ℂ) (1 / 10), ‖wW t z ^ k / (1 - z) ^ 2‖ ≤ 2 * Real.exp (-t) := by
  intro z hz; rw [mcb0] at hz
  have hw : ‖wW t z‖ ≤ Real.exp (-t) := by have h1 := weinsteinW_norm_le ht (by linarith : ‖z‖ ≤ 1 / 8); nlinarith [Real.exp_pos (-t)]
  have hpow : ‖wW t z‖ ^ k ≤ Real.exp (-t) := by
   have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
   calc ‖wW t z‖ ^ k
       ≤ Real.exp (-t) ^ k := pow_le_pow_left₀ (nnn _) hw k
     _ ≤ Real.exp (-t) ^ 1 := pow_le_pow_of_le_one (Real.exp_pos _).le hexp1 hk
     _ = Real.exp (-t) := pow_one _
  have h1z : (9 / 10 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by have htri := norm_sub_norm_le (1 : ℂ) z; simp only [norm_one] at htri; linarith
  have h1z2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z‖ ^ 2 := by nlinarith
  rw [norm_div, norm_pow, norm_pow]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < ‖(1 : ℂ) - z‖ ^ 2)]; nlinarith [Real.exp_pos (-t)]
 have hbound := norm_tcoeff_le_of_norm_le (r := 1 / 10) (R := 1 / 8)
  (by norm_num) (by norm_num) hd_f (fun z hz ↦ hM z (sphere_subset_closedBall hz)) N
 have hpow10 : ((1 / 10 : ℝ) ^ N)⁻¹ = (10 : ℝ) ^ N := by rw [one_div, inv_pow, inv_inv]
 rw [sigCC]
 calc ‖tc (fun z ↦ wW t z ^ k / (1 - z) ^ 2) N‖
     ≤ 2 * Real.exp (-t) / (1 / 10 : ℝ) ^ N := hbound
   _ = 2 * (10 : ℝ) ^ N * Real.exp (-t) := by rw [div_eq_mul_inv, hpow10]; ring

lemma sigmaCoeff_taylor_step (N k : ℕ) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ (t h : ℝ), 0 ≤ t → 0 ≤ h →
  |sigC N k (t + h) - sigC N k t - h * (-(k : ℝ) * lamC N k t)| ≤
   C * h ^ 2 := by
 let M : ℝ := 20 * ((k : ℝ) ^ 2 + (k : ℝ) + 1); refine ⟨M * (10 : ℝ) ^ N, by positivity, fun t h ht hh ↦ ?_⟩
 have hre : |sigC N k (t + h) - sigC N k t - h * (-(k : ℝ) * lamC N k t)| ≤
  ‖sigCC N k (t + h) - sigCC N k t -
   (h : ℂ) * (-(k : ℂ) * lamCC N k t)‖ := by
  have heq : (sigCC N k (t + h) - sigCC N k t -
   (h : ℂ) * (-(k : ℂ) * lamCC N k t)).re =
   sigC N k (t + h) - sigC N k t - h * (-(k : ℝ) * lamC N k t) := by
   simp only [sub_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, natCast_re, natCast_im, zero_mul, sub_zero, neg_zero, sigC, lamC]
  rw [← heq]; exact arln _
 refine hre.trans ?_
 let F : ℝ → ℂ → ℂ := fun s z ↦ wW s z ^ k / (1 - z) ^ 2
 let F' : ℝ → ℂ → ℂ := fun s z ↦
  -(k : ℂ) * (wW s z ^ k * (1 - wW s z) / ((1 + wW s z) * (1 - z) ^ 2))
 let G : ℂ → ℂ := fun z ↦ F (t + h) z - F t z - (h : ℂ) * F' t z
 have hd_F : ∀ s : ℝ, 0 ≤ s → DOn (F s) (ball 0 (1 / 8)) := fun s hs ↦ by
  refine ((weinsteinW_differentiableOn_z (by linarith)).pow k).div
   (((dOnC 1).sub dOnI).pow 2) ?_
  intro z hz; rw [mb0] at hz; refine pow_ne_zero 2 fun h0 ↦ ?_; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have hd_F' : DOn (F' t) (ball 0 (1 / 8)) := by
  have hdw := weinsteinW_differentiableOn_z (by linarith : -(1 / 20 : ℝ) ≤ t)
  refine (dOnC _).mul
   (((hdw.pow k).mul ((dOnC 1).sub hdw)).div (((dOnC 1).add hdw).mul (((dOnC 1).sub dOnI).pow 2)) ?_)
  intro z hz; rw [mb0] at hz; refine mul_ne_zero ?_ (pow_ne_zero 2 ?_)
  · intro h0; have hw := wWh ht hz.le; have : wW t z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hw; norm_num at hw
  · intro h0; have : z = 1 := (sez.mp h0).symm; rw [this, norm_one] at hz; norm_num at hz
 have hd_G : DOn G (ball 0 (1 / 8)) :=
  ((hd_F (t + h) (by linarith)).sub (hd_F t ht)).sub ((dOnC _).mul hd_F')
 have h9 : tc G N = sigCC N k (t + h) - sigCC N k t - (h : ℂ) * (-(k : ℂ) * lamCC N k t) := by
  have hd1 : DOn (fun z ↦ F (t + h) z - F t z) (ball 0 (1 / 8)) :=
   (hd_F (t + h) (by linarith)).sub (hd_F t ht)
  have hd2 : DOn (fun z ↦ (h : ℂ) * F' t z) (ball 0 (1 / 8)) := (dOnC _).mul hd_F'; dsimp only [G]
  rw [tcoeff_sub (R := 1 / 8) (by norm_num) hd1 hd2,
   tcoeff_sub (R := 1 / 8) (by norm_num) (hd_F (t + h) (by linarith)) (hd_F t ht),
   tcoeff_const_mul, tcoeff_const_mul]
  rfl
 rw [← h9]
 have h10 : ∀ z ∈ closedBall (0 : ℂ) (1 / 10), ‖G z‖ ≤ M * h ^ 2 := by
  intro z hz; rw [mcb0] at hz
  have hz8 : ‖z‖ ≤ 1 / 8 := by linarith
  have h1z_lb : (9 / 10 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by have := norm_sub_norm_le (1 : ℂ) z; simp only [norm_one] at this; linarith
  have h1z2_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z‖ ^ 2 := by nlinarith
  have h3 : ∀ s ∈ Set.Icc t (t + h), ‖-wW s z * (1 - wW s z) / (1 + wW s z)‖ ≤ 3 / 2 := by
   intro s hs; have hs0 : 0 ≤ s := le_trans ht hs.1; have hw := wWh hs0 hz8
   have h1mw : ‖1 - wW s z‖ ≤ 3 / 2 := by
    calc ‖1 - wW s z‖ ≤ ‖(1 : ℂ)‖ + ‖wW s z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := by simp; linarith
      _ = 3 / 2 := by norm_num
   have h1pw : (1 / 2 : ℝ) ≤ ‖1 + wW s z‖ := by have := norm_sub_norm_le (1 : ℂ) (-wW s z); simp only [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
   rw [norm_div, norm_mul, norm_neg]; rw [div_le_iff₀ (by linarith)]; nlinarith [nnn (wW s z)]
  have h16 : ∀ s ∈ Set.Icc t (t + h), ‖wW s z - wW t z‖ ≤ (3 / 2) * (s - t) := by
   intro s hs; have hsub : Set.Icc t s ⊆ Set.Icc t (t + h) := Icc_subset_Icc_right hs.2
   have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ wW u z)
    (f' := fun u : ℝ ↦ -wW u z * (1 - wW u z) / (1 + wW u z))
    (s := Set.Icc t s) (C := 3 / 2)
    (fun u hu ↦ (weinsteinW_hasDerivAt_t (by linarith [hu.1]) hz8).hasDerivWithinAt)
    (fun u hu ↦ h3 u (hsub hu))
    (convex_Icc t s) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
   simpa [Real.norm_eq_abs, aonn (sub_nonneg.mpr hs.1)] using hbound
  have h15 : ∀ s ∈ Set.Icc t (t + h), ‖F' s z - F' t z‖ ≤ M * h := by
   intro s hs; have hs0 : 0 ≤ s := le_trans ht hs.1; set w1 := wW s z; set w0 := wW t z; have hw1 : ‖w1‖ ≤ 1 / 2 := wWh hs0 hz8; have hw0 : ‖w0‖ ≤ 1 / 2 := wWh ht hz8
   have h20 : (1 / 2 : ℝ) ≤ ‖1 + w1‖ := by have := norm_sub_norm_le (1 : ℂ) (-w1); simp only [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
   have h21 : (1 / 2 : ℝ) ≤ ‖1 + w0‖ := by have := norm_sub_norm_le (1 : ℂ) (-w0); simp only [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
   have h11 : 1 + w1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h20; norm_num at h20
   have h12 : 1 + w0 ≠ 0 := by intro h0; rw [h0, norm_zero] at h21; norm_num at h21
   have h6 : ‖w1 ^ k - w0 ^ k‖ ≤ (k : ℝ) * ‖w1 - w0‖ := by
    have hgeom := geom_sum₂_mul w1 w0 k
    have hmul : w1 ^ k - w0 ^ k = (w1 - w0) * ∑ i ∈ range k, w1 ^ i * w0 ^ (k - 1 - i) := by rw [mul_comm]; exact hgeom.symm
    rw [hmul, norm_mul]
    have h13 : ‖∑ i ∈ range k, w1 ^ i * w0 ^ (k - 1 - i)‖ ≤ (k : ℝ) := by
     calc ‖∑ i ∈ range k, w1 ^ i * w0 ^ (k - 1 - i)‖
         ≤ ∑ i ∈ range k, ‖w1 ^ i * w0 ^ (k - 1 - i)‖ := norm_sum_le _ _
       _ ≤ ∑ _i ∈ range k, (1 : ℝ) := by
           refine sum_le_sum fun i _ ↦ ?_
           rw [norm_mul, norm_pow, norm_pow]
           have h1 : ‖w1‖ ^ i ≤ 1 := pow_le_one₀ (nnn _) (by linarith)
           have h2 : ‖w0‖ ^ (k - 1 - i) ≤ 1 := pow_le_one₀ (nnn _) (by linarith)
           nlinarith [pow_nonneg (nnn w1) i]
       _ = (k : ℝ) := by simp
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h13 (nnn _)
   have h4 : ‖(1 - w1) / (1 + w1) - (1 - w0) / (1 + w0)‖ ≤ 8 * ‖w1 - w0‖ := by
    have hsub : (1 - w1) / (1 + w1) - (1 - w0) / (1 + w0) = -2 * (w1 - w0) / ((1 + w1) * (1 + w0)) := by field_simp [h11, h12]; ring
    rw [hsub, norm_div, norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < ‖1 + w1‖ * ‖1 + w0‖)]
    have h14 : (1 / 4 : ℝ) ≤ ‖1 + w1‖ * ‖1 + w0‖ := by nlinarith
    calc 2 * ‖w1 - w0‖
        = 8 * ‖w1 - w0‖ * (1 / 4 : ℝ) := by ring
      _ ≤ 8 * ‖w1 - w0‖ * (‖1 + w1‖ * ‖1 + w0‖) :=
          mll h14 (by positivity)
   have h8 : ‖(1 - w1) / (1 + w1)‖ ≤ 3 := by rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖1 + w1‖)]; have : ‖1 - w1‖ ≤ 3 / 2 := (norm_sub_le 1 w1).trans (by simp; linarith); nlinarith
   have hprod_diff :
    ‖w1 ^ k * ((1 - w1) / (1 + w1)) - w0 ^ k * ((1 - w0) / (1 + w0))‖ ≤
     (3 * (k : ℝ) + 8) * ‖w1 - w0‖ := by
    have hsplit : w1 ^ k * ((1 - w1) / (1 + w1)) - w0 ^ k * ((1 - w0) / (1 + w0)) =
     (w1 ^ k - w0 ^ k) * ((1 - w1) / (1 + w1)) +
      w0 ^ k * ((1 - w1) / (1 + w1) - (1 - w0) / (1 + w0)) := by ring
    rw [hsplit]
    have hw0k : ‖w0 ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (nnn _) (by linarith)
    calc ‖(w1 ^ k - w0 ^ k) * ((1 - w1) / (1 + w1)) +
          w0 ^ k * ((1 - w1) / (1 + w1) - (1 - w0) / (1 + w0))‖
        ≤ ‖(w1 ^ k - w0 ^ k) * ((1 - w1) / (1 + w1))‖ +
            ‖w0 ^ k * ((1 - w1) / (1 + w1) - (1 - w0) / (1 + w0))‖ := norm_add_le _ _
      _ = ‖w1 ^ k - w0 ^ k‖ * ‖(1 - w1) / (1 + w1)‖ +
            ‖w0 ^ k‖ * ‖(1 - w1) / (1 + w1) - (1 - w0) / (1 + w0)‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((k : ℝ) * ‖w1 - w0‖) * 3 + 1 * (8 * ‖w1 - w0‖) := by
            have hA := mul_le_mul h6 h8 (nnn _) (by positivity)
            have hB := mul_le_mul hw0k h4 (nnn _) zle1
            linarith
      _ = (3 * (k : ℝ) + 8) * ‖w1 - w0‖ := by ring
   have h5 : F' s z - F' t z =
    (-(k : ℂ) / (1 - z) ^ 2) *
     (w1 ^ k * ((1 - w1) / (1 + w1)) - w0 ^ k * ((1 - w0) / (1 + w0))) := by
    dsimp only [F', w1, w0]; rw [← div_div, ← div_div]; ring
   rw [h5, norm_mul, norm_div, norm_neg, norm_natCast, norm_pow]; have h17 : ‖w1 - w0‖ ≤ (3 / 2) * h := (h16 s hs).trans (by linarith [hs.2])
   have hcoeff : (k : ℝ) / ‖(1 : ℂ) - z‖ ^ 2 ≤ 2 * (k : ℝ) := by rw [div_le_iff₀ (by positivity : (0 : ℝ) < ‖(1 : ℂ) - z‖ ^ 2)]; nlinarith
   calc ((k : ℝ) / ‖(1 : ℂ) - z‖ ^ 2) *
         ‖w1 ^ k * ((1 - w1) / (1 + w1)) - w0 ^ k * ((1 - w0) / (1 + w0))‖
       ≤ (2 * (k : ℝ)) * ((3 * (k : ℝ) + 8) * ((3 / 2) * h)) := by
           refine mul_le_mul hcoeff (hprod_diff.trans (mll h17 (by positivity)))
             (nnn _) (by positivity)
     _ = (9 * (k : ℝ) ^ 2 + 24 * (k : ℝ)) * h := by ring
     _ ≤ M * h := by
           dsimp only [M]
           nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have h7 : ∀ s ∈ Set.Icc t (t + h), HasDerivAt (fun u : ℝ ↦ F u z - (u : ℂ) * F' t z) (F' s z - F' t z) s := by
   intro s hs
   have hFd : HasDerivAt (fun u : ℝ ↦ F u z) (F' s z) s := by
    have hw_d := weinsteinW_hasDerivAt_t (by linarith [hs.1] : -(1 / 20 : ℝ) < s) hz8; have h19 := (hw_d.fun_pow k).div_const ((1 - z) ^ 2); refine h19.congr_deriv ?_; dsimp only [F']; cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel]; rw [pow_succ', mul_div_assoc, div_div]; ring
   have h18 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * F' t z) (F' t z) s := by simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const (F' t z)
   exact hFd.sub h18
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f := fun u : ℝ ↦ F u z - (u : ℂ) * F' t z)
   (f' := fun u : ℝ ↦ F' u z - F' t z)
   (s := Set.Icc t (t + h)) (C := M * h)
   (fun s hs ↦ (h7 s hs).hasDerivWithinAt)
   h15 (convex_Icc t (t + h))
   (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have h22 : (F (t + h) z - ((t + h : ℝ) : ℂ) * F' t z) - (F t z - (t : ℂ) * F' t z) = G z := by dsimp only [G]; push_cast; ring
  rw [h22] at hMVT
  have hdist : ‖(t + h) - t‖ = h := by rw [add_sub_cancel_left, Real.norm_eq_abs, aonn hh]
  rw [hdist] at hMVT; linarith [show (M * h) * h = M * h ^ 2 by ring]
 have hbound := norm_tcoeff_le_of_norm_le (r := 1 / 10) (R := 1 / 8)
  (by norm_num) (by norm_num) hd_G (fun z hz ↦ h10 z (sphere_subset_closedBall hz)) N
 have hpow10 : ((1 / 10 : ℝ) ^ N)⁻¹ = (10 : ℝ) ^ N := by rw [one_div, inv_pow, inv_inv]
 calc ‖tc G N‖
     ≤ M * h ^ 2 / (1 / 10 : ℝ) ^ N := hbound
   _ = M * (10 : ℝ) ^ N * h ^ 2 := by rw [div_eq_mul_inv, hpow10]; ring

def sTr (a b : ℂ) : Set ℂ := (fun t : ℝ ↦ a + (t : ℂ) * (b - a)) '' Set.Icc (0 : ℝ) 1

noncomputable def sInt (f : ℂ → ℂ) (a b : ℂ) : ℂ := (b - a) * ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (b - a))

lemma isCompact_segTrace (a b : ℂ) : IsCompact (sTr a b) :=
 isCompact_Icc.image (by fun_prop)

lemma left_mem_segTrace (a b : ℂ) : a ∈ sTr a b :=
 ⟨0, left_mem_Icc.mpr zle1, by simp⟩

lemma segTrace_subset_ball {c a b : ℂ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r) :
 sTr a b ⊆ ball c r := by
 rintro _ ⟨t, ht, rfl⟩; have hconv := convex_ball c r ha hb (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
 have heq : (1 - t) • a + t • b = a + (t : ℂ) * (b - a) := by simp only [real_smul]; push_cast; ring
 dsimp only; rwa [← heq]

lemma segTrace_symm (a b : ℂ) : sTr b a = sTr a b := by
 ext z
 simp only [sTr, mem_image, Set.mem_Icc]; constructor
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring

lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
 sInt (fun z ↦ c * f z) a b = c * sInt f a b := by
 simp only [sInt, intervalIntegral.integral_const_mul]; ring

lemma segIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z + g z) a b = sInt f a b + sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 simp only [sInt, intervalIntegral.integral_add hfi hgi, mul_add]

lemma segIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z - g z) a b = sInt f a b - sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 rw [sInt, sInt, sInt, intervalIntegral.integral_sub hfi hgi, mul_sub]

lemma segIntegral_reverse (f : ℂ → ℂ) (a b : ℂ) :
 sInt f b a = -sInt f a b := by
 simp only [sInt]
 have h1 : ∫ t in (0 : ℝ)..1, f (b + (t : ℂ) * (a - b)) = ∫ t in (0 : ℝ)..1, f (a + ((1 - t : ℝ) : ℂ) * (b - a)) := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1; push_cast; ring
 rw [h1, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ f (a + (s : ℂ) * (b - a))) 1]; simp only [sub_zero, sub_self]; ring

lemma norm_segIntegral_le {f : ℂ → ℂ} {a b : ℂ} {M : ℝ}
 (hM : ∀ z ∈ sTr a b, ‖f z‖ ≤ M) :
 ‖sInt f a b‖ ≤ ‖b - a‖ * M := by
 rw [sInt, norm_mul]; refine mll ?_ (nnn _)
 have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
  (C := M) (f := fun t : ℝ ↦ f (a + (t : ℂ) * (b - a)))
  fun t ht ↦ hM _ ⟨t, by rw [uIoc_of_le zle1] at ht; exact ⟨ht.1.le, ht.2⟩, rfl⟩
 simpa using h

lemma segIntegral_congr {f g : ℂ → ℂ} {a b : ℂ} (h : EqOn f g (sTr a b)) :
 sInt f a b = sInt g a b := by
 simp only [sInt]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le zle1] at ht; exact h ⟨t, ht, rfl⟩

def pTr : List ℂ → Set ℂ
 | [] => ∅
 | [_] => ∅
 | a :: b :: rest => sTr a b ∪ pTr (b :: rest)

noncomputable def pInt (f : ℂ → ℂ) : List ℂ → ℂ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => sInt f a b + pInt f (b :: rest)

noncomputable def pLen : List ℂ → ℝ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => ‖b - a‖ + pLen (b :: rest)

lemma isCompact_polyTrace (l : List ℂ) : IsCompact (pTr l) := by
 induction l with
 | nil => exact isCompact_empty
 | cons a rest ih =>
  cases rest with
  | nil => exact isCompact_empty
  | cons b tail => exact (isCompact_segTrace a b).union ih

lemma polyLength_nonneg (l : List ℂ) : 0 ≤ pLen l := by
 induction l with
 | nil => exact le_rfl
 | cons a rest ih =>
  cases rest with
  | nil => exact le_rfl
  | cons b tail => exact add_nonneg (nnn _) ih

lemma polyIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
 pInt (fun z ↦ c * f z) l = c * pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pInt, segIntegral_const_mul, ih, mul_add]

lemma polyIntegral_add {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z + g z) l = pInt f l + pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_add (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

lemma polyIntegral_sub {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z - g z) l = pInt f l - pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_sub (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

lemma polyIntegral_congr {f g : ℂ → ℂ} {l : List ℂ} (h : EqOn f g (pTr l)) :
 pInt f l = pInt g l := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp only [pTr] at h; simp only [pInt, segIntegral_congr (h.mono subset_union_left), ih (h.mono subset_union_right)]

lemma polyIntegral_zero (l : List ℂ) : pInt (fun _ ↦ 0) l = 0 := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp [pInt, sInt, ih]

lemma norm_polyIntegral_le {f : ℂ → ℂ} {l : List ℂ} {M : ℝ}
 (hM : ∀ z ∈ pTr l, ‖f z‖ ≤ M) :
 ‖pInt f l‖ ≤ pLen l * M := by
 induction l with
 | nil => simp [pInt, pLen]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, pLen]
  | cons b tail =>
   simp only [pTr] at hM; simp only [pInt, pLen, add_mul]
   calc ‖sInt f a b + pInt f (b :: tail)‖
       ≤ ‖sInt f a b‖ + ‖pInt f (b :: tail)‖ := norm_add_le _ _
     _ ≤ ‖b - a‖ * M + pLen (b :: tail) * M :=
         add_le_add (norm_segIntegral_le fun z hz ↦ hM z (Or.inl hz))
           (ih fun z hz ↦ hM z (Or.inr hz))

lemma polyIntegral_append_cons (f : ℂ → ℂ) (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pInt f (l₁ ++ x :: l₂) =
  pInt f (l₁ ++ [x]) + pInt f (x :: l₂) := by
 induction l₁ with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => change sInt f a b + pInt f (b :: tail ++ x :: l₂) = sInt f a b + pInt f (b :: tail ++ [x]) + pInt f (x :: l₂); rw [ih]; ring

lemma polyTrace_append_cons (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pTr (l₁ ++ x :: l₂) = pTr (l₁ ++ [x]) ∪ pTr (x :: l₂) := by
 induction l₁ with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail => change sTr a b ∪ pTr (b :: tail ++ x :: l₂) = (sTr a b ∪ pTr (b :: tail ++ [x])) ∪ pTr (x :: l₂); rw [ih, union_assoc]

lemma polyIntegral_reverse (f : ℂ → ℂ) (l : List ℂ) :
 pInt f l.reverse = -pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyIntegral_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pInt, pInt, pInt, add_zero, segIntegral_reverse]; ring

lemma polyTrace_reverse (l : List ℂ) : pTr l.reverse = pTr l := by
 induction l with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyTrace_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pTr, pTr, pTr, Set.union_empty, segTrace_symm, Set.union_comm]

lemma exp_neg_segIntegral_inv {a b w : ℂ} (hw : w ∉ sTr a b) :
 exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) = a - w := by
 let g : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a) - w
 have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by intro t ht h0; exact hw ⟨t, ht, sez.mp h0⟩
 have hg_cont : ContinuousOn (fun t : ℝ ↦ (g t)⁻¹) (Set.Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) h2
 let Φ : ℝ → ℂ := fun t ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * g t
 have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
  intro t ht
  have hcont_at : ContinuousAt (fun s : ℝ ↦ (g s)⁻¹) t :=
   (Continuous.continuousAt (by fun_prop)).inv₀ (h2 t ht)
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (g s)⁻¹) (𝓝 t) volume :=
   ((by fun_prop : Continuous g).measurable.inv.stronglyMeasurable).stronglyMeasurableAtFilter
  have h3 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, (g s)⁻¹) (g t)⁻¹ t :=
   intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (by
     rw [Set.uIcc_of_le ht.1]
     exact hg_cont.mono (Icc_subset_Icc_right ht.2)))
    hmeas hcont_at
  have hexp_d : HasDerivAt (fun u : ℝ ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..u, (g s)⁻¹))
   (exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * (-(b - a) * (g t)⁻¹)) t :=
   (h3.const_mul (-(b - a))).cexp
  have hg_d : HasDerivAt g (b - a) t := by
   have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (b - a)) (b - a) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)
   simpa [g] using (h1.const_add a).sub_const w
  have hprod := hexp_d.fun_mul hg_d; refine hprod.congr_deriv ?_; have hne := h2 t ht; field_simp [hne]; ring
 have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)
  (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt)
  (fun t ht ↦ by
   have h := (hΦ_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1); rw [h.fderivWithin (uniqueDiffOn_Icc zlt1 t ht)]
   ext; simp)
  (left_mem_Icc.mpr zle1) (right_mem_Icc.mpr zle1)
 have h1 : Φ 1 = exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) := by
  dsimp only [Φ, g, sInt]; congr 1
  · congr 1; ring
  · simp
 have h0 : Φ 0 = a - w := by simp [Φ, g]
 rw [← h1, ← h0]; exact hconst.symm

noncomputable def winding (l : List ℂ) (w : ℂ) : ℂ := (2 * π * I : ℂ)⁻¹ * pInt (fun z ↦ (z - w)⁻¹) l

lemma exists_int_winding {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl)
 {w : ℂ} (hw : w ∉ pTr l) :
 ∃ n : ℤ, winding l w = (n : ℂ) := by
 have h2 : ∀ (m : List ℂ) (hm : m ≠ []), w ∉ pTr m → exp (-pInt (fun z ↦ (z - w)⁻¹) m) * (m.getLast hm - w) = m.head hm - w := by
  intro m
  induction m with
  | nil => intro hm; exact absurd rfl hm
  | cons a rest ih =>
   intro hm hw'; cases rest with
   | nil => simp [pInt]
   | cons b tail =>
    simp only [pTr] at hw'; have hw1 : w ∉ sTr a b := fun h ↦ hw' (Or.inl h); have hw2 : w ∉ pTr (b :: tail) := fun h ↦ hw' (Or.inr h); have hrec := ih (List.cons_ne_nil b tail) hw2
    simp only [List.head_cons] at hrec ⊢; have hlast : (a :: b :: tail).getLast hm = (b :: tail).getLast (List.cons_ne_nil b tail) := rfl; rw [hlast]; simp only [pInt, neg_add, exp_add, mul_assoc]
    rw [hrec, exp_neg_segIntegral_inv hw1]
 have heq := h2 l hl hw; rw [hclosed] at heq; cases l with
 | nil => exact absurd rfl hl
 | cons a rest =>
  cases rest with
  | nil => exact ⟨0, by simp [winding, pInt]⟩
  | cons b tail =>
   have h3 : a - w ≠ 0 := by intro h0; apply hw; have : w = a := (sez.mp h0).symm; rw [this]; exact Or.inl (left_mem_segTrace a b)
   have h1 : (a :: b :: tail).getLast hl = a := hclosed.symm; rw [h1] at heq
   have hexp1 : exp (-pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail)) = 1 :=
    mul_right_cancel₀ h3 (by simpa using heq)
   obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hexp1; refine ⟨-n, ?_⟩; rw [winding]
   have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
   have hpi : pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail) = ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; linear_combination -hn
   rw [hpi, ← mul_assoc, mul_comm (2 * π * I : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ h2pi_ne, mul_one]

lemma continuousOn_intervalIntegral_param {α : Type*} [PseudoMetricSpace α] {S : Set α}
 (hS : IsCompact S) {c d : ℝ} {F : α → ℝ → ℂ}
 (hF : ContinuousOn (Function.uncurry F) (S ×ˢ uIcc c d)) :
 ContinuousOn (fun t ↦ ∫ x in c..d, F t x) S := by
 intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
 by_cases hcd : d = c
 · refine ⟨1, zlt1, fun t _ _ ↦ ?_⟩
   simp [hcd, hε]
 have hlen : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr hcd)
 have hcomp : IsCompact (S ×ˢ uIcc c d) := hS.prod isCompact_uIcc; have huc := hcomp.uniformContinuousOn_of_continuous hF
 rw [uniformContinuousOn_iff] at huc; obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / (2 * |d - c|)) (by positivity)
 refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
 have hint1 : IntervalIntegrable (F t) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht, hx⟩))
 have h2 : IntervalIntegrable (F t₀) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht₀, hx⟩)); rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 h2]
 have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
  (C := ε / (2 * |d - c|)) (f := fun x ↦ F t x - F t₀ x) fun x hx ↦ by
   have hx' : x ∈ uIcc c d := uIoc_subset_uIcc hx; have h1 := hδ_bound (t, x) ⟨ht, hx'⟩ (t₀, x) ⟨ht₀, hx'⟩ ?_
   · rw [dist_eq_norm] at h1; exact h1.le
   · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
 have hcalc : ε / (2 * |d - c|) * |d - c| = ε / 2 := by field_simp [hlen.ne']
 linarith

lemma continuousOn_segIntegral_param {V : Set ℂ} (hV : IsOpen V) {a b : ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ V)) :
 ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) V := by
 intro w₀ hw₀; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV w₀ hw₀; have hcb : closedBall w₀ (r / 2) ⊆ V := (csb (by linarith)).trans hball
 have hcont_cb : ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) (closedBall w₀ (r / 2)) := by
  refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_closedBall w₀ (r / 2)) ?_)
  refine hK.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
  rintro ⟨w, t⟩ ⟨hw, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hcb hw⟩
 exact (hcont_cb.continuousAt (closedBall_mem_nhds w₀ (half_pos hr))).continuousWithinAt

lemma continuousOn_polyIntegral_param {V : Set ℂ} (hV : IsOpen V) {l : List ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V)) :
 ContinuousOn (fun w ↦ pInt (fun z ↦ K z w) l) V := by
 induction l with
 | nil => exact cOnC
 | cons a rest ih =>
  cases rest with
  | nil => exact cOnC
  | cons b tail =>
   simp only [pTr] at hK; simp only [pInt]
   exact (continuousOn_segIntegral_param hV (hK.mono (prod_mono subset_union_left Subset.rfl))).add
    (ih (hK.mono (prod_mono subset_union_right Subset.rfl)))

lemma continuousOn_winding (l : List ℂ) : ContinuousOn (winding l) (pTr l)ᶜ := by
 have hopen : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; refine cOnC.mul (continuousOn_polyIntegral_param hopen ?_); refine ContinuousOn.inv₀ (by fun_prop) ?_
 rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw (sez.mp h0 ▸ hz)

lemma winding_eq_zero_of_large {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) :
 ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → w ∉ pTr l ∧ winding l w = 0 := by
 obtain ⟨M, hM⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ); let R : ℝ := max M 0 + pLen l + 1
 have hR : 0 < R := by linarith [polyLength_nonneg l, lmr M 0]
 refine ⟨R, hR, fun w hw ↦ ?_⟩
 have hnotmem : w ∉ pTr l := by intro hmem; have hle := mcb0.mp (hM hmem); linarith [polyLength_nonneg l, lml M 0]
 refine ⟨hnotmem, ?_⟩
 obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hnotmem
 have hnorm : ‖winding l w‖ < 1 := by
  rw [winding, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
   show ‖(2 : ℂ)‖ = 2 by norm_num, nR,
   aop Real.pi_pos]
  have hbound : ‖pInt (fun z ↦ (z - w)⁻¹) l‖ ≤ pLen l * (pLen l + 1)⁻¹ := by
   refine norm_polyIntegral_le fun z hz ↦ ?_
   have hzM : ‖z‖ ≤ M := mcb0.mp (hM hz)
   have hzw : pLen l + 1 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith [lml M 0]
   rw [norm_inv]; exact inv_anti₀ (by linarith [polyLength_nonneg l]) hzw
  have hlt1 : pLen l * (pLen l + 1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith [polyLength_nonneg l])]; linarith
  have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hinv : (2 * π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2pi
  have h3 : 0 ≤ pLen l * (pLen l + 1)⁻¹ :=
   mul_nonneg (polyLength_nonneg l) (inv_nonneg.mpr (by linarith [polyLength_nonneg l]))
  calc (2 * π)⁻¹ * ‖pInt (fun z ↦ (z - w)⁻¹) l‖
      ≤ (2 * π)⁻¹ * (pLen l * (pLen l + 1)⁻¹) :=
        mll hbound (by positivity)
    _ ≤ 1 * (pLen l * (pLen l + 1)⁻¹) :=
        mul_le_mul_of_nonneg_right hinv.le h3
    _ < 1 := by linarith
 rw [hn, Complex.norm_intCast] at hnorm
 have hn0 : n = 0 := by
  have h1 : |(n : ℝ)| < 1 := hnorm
  have h2 : |n| < 1 := by exact_mod_cast h1
  rcases abs_lt.mp h2 with ⟨ha, hb⟩; omega
 rw [hn, hn0, Int.cast_zero]

lemma winding_eq_zero_on_compl {U : Set ℂ} (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 ∀ w ∈ Uᶜ, winding l w = 0 := by
 have hsub : Uᶜ ⊆ (pTr l)ᶜ := compl_subset_compl.mpr hlU; obtain ⟨R, _, hR⟩ := winding_eq_zero_of_large hl hclosed
 obtain ⟨w₀, hw₀U, hw₀R⟩ : ∃ w₀ ∈ Uᶜ, R ≤ ‖w₀‖ := by
  by_contra h
  push Not at h
  exact hUub (isBounded_closedBall.subset fun w hw ↦ mcb0.mpr (h w hw).le)
 have hw₀0 : winding l w₀ = 0 := (hR w₀ hw₀R).2; have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl
 have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
 have h2 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h3 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ 1 / 2 < ‖winding l w‖} := hcont1.isOpen_inter_preimage hopen1 isOpen_Ioi
 have hint : ∀ w ∈ Uᶜ, winding l w = 0 ∨ 1 ≤ ‖winding l w‖ := by
  intro w hw; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed (hsub hw)
  by_cases hn0 : n = 0
  · left; rw [hn, hn0, Int.cast_zero]
  · right
    rw [hn, Complex.norm_intCast]; have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
 by_contra hnot
 push Not at hnot
 obtain ⟨w₁, hw₁U, hw₁_ne⟩ := hnot
 have hne := hUc.isPreconnected _ _ h2 h3
  (fun w hw ↦ by
   rcases hint w hw with h0 | h1
   · left; exact ⟨hsub hw, by rw [h0, norm_zero]; norm_num⟩
   · right; exact ⟨hsub hw, by linarith⟩)
  ⟨w₀, hw₀U, hsub hw₀U, by rw [hw₀0, norm_zero]; norm_num⟩
  ⟨w₁, hw₁U, hsub hw₁U, by
   rcases hint w₁ hw₁U with h0 | h1
   · exact absurd h0 hw₁_ne
   · linarith⟩
 obtain ⟨w, _, ⟨_, hlt⟩, ⟨_, hgt⟩⟩ := hne; linarith

lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} {K : ℝ → ℝ → ℂ}
 (hK : ContinuousOn (Function.uncurry K) (uIcc a b ×ˢ uIcc c d)) :
 (∫ x in a..b, ∫ y in c..d, K x y) = ∫ y in c..d, ∫ x in a..b, K x y := by
 wlog hab : a ≤ b generalizing a b
 · have hba : b ≤ a := le_of_not_ge hab; rw [intervalIntegral.integral_symm b a]; simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm a b] at hK) hba
 wlog hcd : c ≤ d generalizing c d
 · have hdc : d ≤ c := le_of_not_ge hcd; rw [intervalIntegral.integral_symm d c]; simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm c d] at hK) hdc
 rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; refine integral_integral_swap ?_
 have hint_icc : IntegrableOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
   (by rwa [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hK)
 have hprod_eq : (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) = (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d) := Measure.prod_restrict _ _; rw [hprod_eq]
 exact hint_icc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma wedgeIntegral_polyIntegral_swap {z w : ℂ} {l : List ℂ} {K : ℂ → ℂ → ℂ}
 (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ Rectangle z w)) :
 wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) =
  pInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) l := by
 have hseg : ∀ a b : ℂ,
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ Rectangle z w) →
  wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) =
   sInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) a b := by
  intro a b hKs; simp only [wedgeIntegral, sInt, smul_eq_mul]
  have h5 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑p.2 + ↑z.im * I))
   (Set.Icc 0 1 ×ˢ uIcc z.re w.re) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑p.2 + ↑z.im * I)).continuousOn) ?_
   rintro ⟨t, x⟩ ⟨ht, hx⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
  have h6 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑w.re + ↑p.2 * I))
   (Set.Icc 0 1 ×ˢ uIcc z.im w.im) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑w.re + ↑p.2 * I)).continuousOn) ?_
   rintro ⟨t, y⟩ ⟨ht, hy⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  have h3 :
   (∫ x in z.re..w.re, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h5.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨x, t⟩ ⟨hx, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hx⟩
  have h4 :
   (∫ y in z.im..w.im, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h6.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨y, t⟩ ⟨hy, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hy⟩
  have hint1 : IntervalIntegrable
   (fun t : ℝ ↦ ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) volume 0 1 := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h5
  have h7 : IntervalIntegrable
   (fun t : ℝ ↦ I * ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) volume 0 1 := by
   refine (ContinuousOn.intervalIntegrable ?_).const_mul I
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h6
  rw [h3, h4, intervalIntegral.integral_add hint1 h7, intervalIntegral.integral_const_mul]; ring
 induction l with
 | nil => simp [pInt, wedgeIntegral]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, wedgeIntegral]
  | cons b tail =>
   simp only [pTr] at hK; have hK1 := hK.mono (prod_mono subset_union_left Subset.rfl); have hK2 := hK.mono (prod_mono subset_union_right Subset.rfl)
   have h2 : ContinuousOn (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) (Rectangle z w) := by
    refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
    refine hK1.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
    rintro ⟨u, t⟩ ⟨hu, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hu⟩
   have h1 : ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) (Rectangle z w) := by
    have haux : ∀ m : List ℂ,
     ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr m ×ˢ Rectangle z w) →
     ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) m) (Rectangle z w) := by
     intro m
     induction m with
     | nil => intro _; exact cOnC
     | cons c r ihm =>
      cases r with
      | nil => intro _; exact cOnC
      | cons d t' =>
       intro hm; simp only [pTr] at hm; simp only [pInt]; refine ContinuousOn.add ?_ (ihm (hm.mono (prod_mono subset_union_right Subset.rfl)))
       refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
       refine (hm.mono (prod_mono subset_union_left Subset.rfl)).comp
        (f := fun p : ℂ × ℝ ↦ (c + (p.2 : ℂ) * (d - c), p.1)) (by fun_prop) ?_
       rintro ⟨u, s⟩ ⟨hu, hs⟩; rw [Set.uIcc_of_le zle1] at hs; exact ⟨⟨s, hs, rfl⟩, hu⟩
    exact haux (b :: tail) hK2
   have hwad : wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b +
    pInt (fun ζ ↦ K ζ u) (b :: tail)) =
    wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) +
    wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) := by
    simp only [wedgeIntegral, smul_eq_mul]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ sInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) a b)
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ pInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) (b :: tail))
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hj1 : IntervalIntegrable (fun y : ℝ ↦ sInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) a b)
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    have hj2 : IntervalIntegrable (fun y : ℝ ↦ pInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) (b :: tail))
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hj1 hj2]; ring
   simp only [pInt]; rw [hwad, hseg a b hK1, ih hK2]

lemma continuousOn_dslope_prod {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
 (hg : DOn g U) :
 ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (U ×ˢ U) := by
 have h1 : ContinuousOn (deriv g) U := (hg.analyticOnNhd hU).deriv.continuousOn; rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
 by_cases hzw : z₀ = w₀
 · subst hzw; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
   have h4 : ∀ p ∈ ball z₀ r ×ˢ ball z₀ r, dslope g p.2 p.1 = ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · subst h; simp [dslope_same]
    · rw [dslope_of_ne _ h, slope_def_field]
      have h5 : ∀ t ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun s : ℝ ↦ g (w + (s : ℂ) * (z - w)))
        (deriv g (w + (t : ℂ) * (z - w)) * (z - w)) t := by
       intro t ht; rw [Set.uIcc_of_le zle1] at ht; have hmem : w + (t : ℂ) * (z - w) ∈ ball z₀ r := segTrace_subset_ball hw hz ⟨t, ht, rfl⟩
       have hg' : HasDerivAt g (deriv g (w + (t : ℂ) * (z - w))) (w + (t : ℂ) * (z - w)) := (hg.differentiableAt (hU.mem_nhds (hball hmem))).hasDerivAt
       have hlin : HasDerivAt (fun s : ℝ ↦ w + (s : ℂ) * (z - w)) (z - w) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w
       exact hg'.comp t hlin
      have hint : IntervalIntegrable
       (fun t : ℝ ↦ deriv g (w + (t : ℂ) * (z - w)) * (z - w)) volume 0 1 := by
       refine (ContinuousOn.intervalIntegrable ?_).mul_const (z - w)
       rw [Set.uIcc_of_le zle1]; exact h1.comp (by fun_prop) fun t ht ↦ hball (segTrace_subset_ball hw hz ⟨t, ht, rfl⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h5 hint; simp only [ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero] at hftc
      rw [intervalIntegral.integral_mul_const] at hftc; exact (eq_div_of_mul_eq (sub_ne_zero.mpr h) hftc).symm
   have h2 : ContinuousOn
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)))
    (closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2)) := by
    refine continuousOn_intervalIntegral_param
     ((isCompact_closedBall z₀ (r / 2)).prod (isCompact_closedBall z₀ (r / 2))) ?_
    refine h1.comp (f := fun p : (ℂ × ℂ) × ℝ ↦ p.1.2 + (p.2 : ℂ) * (p.1.1 - p.1.2)) (by fun_prop) ?_
    rintro ⟨⟨z, w⟩, t⟩ ⟨⟨hz, hw⟩, ht⟩; rw [Set.uIcc_of_le zle1] at ht
    exact hball (segTrace_subset_ball
     (csb (by linarith) hw) (csb (by linarith) hz) ⟨t, ht, rfl⟩)
   have hnhds : closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2) ∈ 𝓝 (z₀, z₀) :=
    prod_mem_nhds (closedBall_mem_nhds z₀ (half_pos hr))
     (closedBall_mem_nhds z₀ (half_pos hr))
   have hcont_at : ContinuousAt
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) (z₀, z₀) :=
    h2.continuousAt hnhds
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, z₀)]
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hr) (ball_mem_nhds z₀ hr)] with p hp
    exact h4 p hp
   exact (hcont_at.congr hev.symm).continuousWithinAt
 · have h3 : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, w₀)]
    (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) := by
    filter_upwards [h3.mem_nhds hzw] with p hp
    rw [dslope_of_ne _ hp, slope_def_field]
   have hg1 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.1) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hz₀)).comp continuous_fst.continuousAt
   have hg2 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.2) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hw₀)).comp continuous_snd.continuousAt
   have hq : ContinuousAt (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) (z₀, w₀) :=
    (hg1.sub hg2).div (continuous_fst.continuousAt.sub continuous_snd.continuousAt)
     (sub_ne_zero.mpr hzw)
   exact (hq.congr hev.symm).continuousWithinAt

/-- **Dixon's Homological Cauchy Theorem**: If `U` is open with `Uᶜ` connected and unbounded, `g` is holomorphic on `U`, and `l` is a closed polyline in `U`, then `pInt g l = 0`. - -/
theorem dixon_cauchy_theorem {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected Uᶜ)
 (hUub : ¬Bornology.IsBounded Uᶜ) {g : ℂ → ℂ} (hg : DOn g U)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 pInt g l = 0 := by
 classical
 have h16 : ∀ w ∈ Uᶜ, winding l w = 0 := winding_eq_zero_on_compl hUc hUub hl hclosed hlU; let Ω : Set ℂ := {w : ℂ | w ∉ pTr l ∧ winding l w = 0}
 have hΩ_open : IsOpen Ω := by
  have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
  have heq : Ω = {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := by
   ext w
   simp only [Ω, mem_ofPred_eq, mem_compl_iff]; constructor
   · rintro ⟨hw, h0⟩; exact ⟨hw, by rw [h0, norm_zero]; norm_num⟩
   · rintro ⟨hw, hlt⟩; refine ⟨hw, ?_⟩; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hw; rw [hn, Complex.norm_intCast] at hlt
     have hn0 : n = 0 := by
      have h1 : |n| < 1 := by exact_mod_cast (by linarith : |(n : ℝ)| < 1)
      rcases abs_lt.mp h1 with ⟨ha, hb⟩; omega
     rw [hn, hn0, Int.cast_zero]
  rw [heq]; exact hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h7 : ∀ z w : ℂ, Rectangle w z = Rectangle z w := fun z w ↦ by
  ext u; simp [Rectangle, Set.uIcc_comm]
 let h : ℂ → ℂ := fun w ↦
  if w ∈ U then pInt (fun z ↦ dslope g w z) l
  else pInt (fun z ↦ g z / (z - w)) l
 have hh_U : ∀ w ∈ U, h w = pInt (fun z ↦ dslope g w z) l := fun w hw ↦ if_pos hw
 have hh_Ω : ∀ w ∈ Ω, h w = pInt (fun z ↦ g z / (z - w)) l := by
  intro w hw
  by_cases hwU : w ∈ U
  · rw [hh_U w hwU]
    have hcongr : EqOn (fun z ↦ dslope g w z) (fun z ↦ g z / (z - w) - g w * (z - w)⁻¹) (pTr l) := by intro z hz; have hne : z ≠ w := fun heq ↦ hw.1 (heq ▸ hz); dsimp only; rw [dslope_of_ne _ hne, slope_def_field]; ring
    have h8 : ContinuousOn (fun z ↦ (z - w)⁻¹) (pTr l) :=
     ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h15 : ContinuousOn (fun z ↦ g z / (z - w)) (pTr l) :=
     (hg.continuousOn.mono hlU).div (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h14 : ContinuousOn (fun z ↦ g w * (z - w)⁻¹) (pTr l) := cOnC.mul h8; rw [polyIntegral_congr hcongr, polyIntegral_sub h15 h14, polyIntegral_const_mul]
    have hzero : pInt (fun z ↦ (z - w)⁻¹) l = 0 := by
     have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
     have h := hw.2; rw [winding] at h; exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero h2pi_ne)
    rw [hzero, mul_zero, sub_zero]
  · exact if_neg hwU
 have h4 : ∀ {V : Set ℂ} {K : ℂ → ℂ → ℂ} {f_h : ℂ → ℂ},
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V) →
  (∀ w ∈ V, f_h w = pInt (fun ζ ↦ K ζ w) l) →
  (∀ ζ ∈ pTr l, DOn (fun u ↦ K ζ u) V) →
  IsConservativeOn f_h V := by
  intro V K f_h h3 hf_eq hK_diff z w hrect
  have hrect' : Rectangle w z ⊆ V := by rwa [h7]
  have heq1 : wedgeIntegral z w f_h = wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  have heq2 : wedgeIntegral w z f_h = wedgeIntegral w z (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect' ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect' ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  rw [← add_eq_zero_iff_eq_neg, heq1, heq2, wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect)), wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect'))]
  have h0 : ∀ ζ ∈ pTr l,
   wedgeIntegral z w (fun u ↦ K ζ u) + wedgeIntegral w z (fun u ↦ K ζ u) = 0 :=
   fun ζ hζ ↦ add_eq_zero_iff_eq_neg.mpr ((hK_diff ζ hζ).isConservativeOn z w hrect)
  have h10 : ∀ a b : ℂ, Rectangle a b ⊆ V → ContinuousOn (fun ζ ↦ wedgeIntegral a b (fun u ↦ K ζ u)) (pTr l) := by
   intro a b hab; have hKab := h3.mono (prod_mono Subset.rfl hab)
   refine (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_).add
    (cOnC.mul (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_))
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑p.2 + ↑a.im * I)).continuousOn) ?_
     rintro ⟨ζ, x⟩ ⟨hζ, hx⟩; exact ⟨hζ, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑b.re + ↑p.2 * I)).continuousOn) ?_
     rintro ⟨ζ, y⟩ ⟨hζ, hy⟩; exact ⟨hζ, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  rw [← polyIntegral_add (h10 z w hrect) (h10 w z hrect'), polyIntegral_congr (g := fun _ ↦ 0) h0, polyIntegral_zero]
 have h9 : DOn h U := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (pTr l ×ˢ U) := (continuousOn_dslope_prod hU hg).mono (prod_mono hlU Subset.rfl)
  have hcont : ContinuousOn h U := (continuousOn_polyIntegral_param hU h3).congr hh_U
  have h13 : IsConservativeOn h U := h4 h3 hh_U fun ζ hζ ↦ by
   have hsymm : (fun u ↦ dslope g u ζ) = dslope g ζ := by
    ext u
    by_cases heq : u = ζ
    · subst heq; simp [dslope_same]
    · rw [dslope_of_ne _ heq, dslope_of_ne _ (Ne.symm heq), slope_def_field, slope_def_field]
      have h1 : g ζ - g u = -(g u - g ζ) := by ring
      have h2 : ζ - u = -(u - ζ) := by ring
      rw [h1, h2, neg_div_neg_eq]
   rw [hsymm]; exact (Complex.differentiableOn_dslope (hU.mem_nhds (hlU hζ))).mpr hg
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨h13, hcont⟩
 have hh_diff_Ω : DOn h Ω := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ g p.1 / (p.1 - p.2)) (pTr l ×ˢ Ω) := by
   refine ((hg.continuousOn.mono hlU).comp continuous_fst.continuousOn (fun p hp ↦ hp.1)).div
    (by fun_prop) ?_
   rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw.1 (sez.mp h0 ▸ hz)
  have hcont : ContinuousOn h Ω := (continuousOn_polyIntegral_param hΩ_open h3).congr hh_Ω
  have h13 : IsConservativeOn h Ω := h4 h3 hh_Ω fun ζ hζ ↦
   (dOnC _).div ((dOnC _).sub dOnI)
    fun u hu h0 ↦ hu.1 (sez.mp h0 ▸ hζ)
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ_open).mp ⟨h13, hcont⟩
 have h5 : Differentiable ℂ h := by
  intro w
  by_cases hwU : w ∈ U
  · exact h9.differentiableAt (hU.mem_nhds hwU)
  · exact hh_diff_Ω.differentiableAt (hΩ_open.mem_nhds ⟨fun hmem ↦ hwU (hlU hmem), h16 w hwU⟩)
 obtain ⟨R₀, hR₀_pos, hR₀⟩ := winding_eq_zero_of_large hl hclosed; obtain ⟨M_tr, hM_tr⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ)
 obtain ⟨M_g, hM_g⟩ : ∃ M_g ≥ 0, ∀ z ∈ pTr l, ‖g z‖ ≤ M_g := by
  by_cases hne : (pTr l).Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_polyTrace l).exists_isMaxOn hne
     (continuous_norm.comp_continuousOn (hg.continuousOn.mono hlU))
    exact ⟨‖g z₀‖, nnn _, fun z hz ↦ hmax hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz ↦ by simp [hne] at hz⟩
 let R₁ : ℝ := max R₀ (max M_tr 0 + 1)
 have h6 : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := by
  intro w hw; have hwR₀ : R₀ ≤ ‖w‖ := le_trans (lml _ _) hw; have hwΩ : w ∈ Ω := hR₀ w hwR₀; rw [hh_Ω w hwΩ]
  have hden_pos : 0 < ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  refine norm_polyIntegral_le fun z hz ↦ ?_
  have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : ‖w‖ - max M_tr 0 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith
  rw [norm_div]; exact div_le_div₀ hM_g.1 (hM_g.2 z hz) hden_pos hzw
 have h17 : Bornology.IsBounded (Set.range h) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R₁).image h5.continuous).isBounded.subset_closedBall (0 : ℂ); refine isBounded_closedBall (x := (0 : ℂ)) (r := max C (pLen l * M_g)) |>.subset ?_
  rintro _ ⟨w, rfl⟩; rw [mcb0]
  by_cases hw : ‖w‖ ≤ R₁
  · exact le_trans (mcb0.mp (hC ⟨w, mcb0.mpr hw, rfl⟩))
     (lml _ _)
  · have hw1 : R₁ ≤ ‖w‖ := le_of_not_ge hw
    have h19 : 1 ≤ ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
    have hle : ‖h w‖ ≤ pLen l * M_g := by
     calc ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := h6 w hw1
       _ ≤ pLen l * (M_g / 1) :=
           mll (div_le_div_of_nonneg_left hM_g.1 zlt1 h19)
             (polyLength_nonneg l)
       _ = pLen l * M_g := by rw [div_one]
    exact le_trans hle (lmr _ _)
 have h12 : ∀ w : ℂ, h w = 0 := by
  intro w; have hconst : ∀ u : ℂ, h u = h w := fun u ↦ h5.apply_eq_apply_of_bounded h17 u w; by_contra hne
  have hpos : 0 < ‖h w‖ := norm_pos_iff.mpr hne; let R₂ : ℝ := max R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1); have hR₂_ge : R₁ ≤ R₂ := lml _ _
  have hR₂_norm : ‖(R₂ : ℂ)‖ = R₂ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
  have hbd := h6 (R₂ : ℂ) (by rw [hR₂_norm]; exact hR₂_ge); rw [hconst (R₂ : ℂ), hR₂_norm] at hbd
  have hden_pos : 0 < R₂ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  have hgt : pLen l * M_g / ‖h w‖ < R₂ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1)]
  have hlt : pLen l * (M_g / (R₂ - max M_tr 0)) < ‖h w‖ := by
   rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
   have h1 : pLen l * M_g < (R₂ - max M_tr 0) * ‖h w‖ := by rwa [div_lt_iff₀ hpos] at hgt
   linarith
  linarith
 by_contra hne
 have hpos : 0 < ‖pInt g l‖ := norm_pos_iff.mpr hne; let R₃ : ℝ := max R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1); have hR₃_ge : R₁ ≤ R₃ := lml _ _
 have hR₃_norm : ‖(R₃ : ℂ)‖ = R₃ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
 have hwΩ : (R₃ : ℂ) ∈ Ω := hR₀ (R₃ : ℂ) (by rw [hR₃_norm]; exact le_trans (lml _ _) hR₃_ge)
 have h18 : (-(R₃ : ℂ)) * h (R₃ : ℂ) = 0 := by rw [h12, mul_zero]
 rw [hh_Ω (R₃ : ℂ) hwΩ, ← polyIntegral_const_mul] at h18
 have h11 : pInt g l = pInt (fun z ↦ g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) l := by
  have hc1 : ContinuousOn g (pTr l) := hg.continuousOn.mono hlU
  have hc2 : ContinuousOn (fun z ↦ (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) (pTr l) :=
   cOnC.mul (hc1.div (by fun_prop) fun z hz h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz))
  rw [polyIntegral_sub hc1 hc2, h18, sub_zero]
 have hden_pos : 0 < R₃ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
 have hbound : ‖pInt g l‖ ≤ pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) := by
  rw [h11]; refine norm_polyIntegral_le fun z hz ↦ ?_; have hzne : z - (R₃ : ℂ) ≠ 0 := fun h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz)
  have hsimp : g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ))) = g z * z / (z - (R₃ : ℂ)) := by field_simp [hzne]; ring
  rw [hsimp, norm_div, norm_mul]; have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : R₃ - max M_tr 0 ≤ ‖z - (R₃ : ℂ)‖ := by have htri := norm_sub_norm_le (R₃ : ℂ) z; rw [hR₃_norm] at htri; rw [norm_sub_rev]; linarith
  refine div_le_div₀ (mul_nonneg hM_g.1 (lmr M_tr 0))
   (mul_le_mul (hM_g.2 z hz) hzM (nnn _) hM_g.1) hden_pos hzw
 have hgt : pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ < R₃ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1)]
 have hlt : pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) < ‖pInt g l‖ := by
  rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
  have h1 : pLen l * (M_g * max M_tr 0) < (R₃ - max M_tr 0) * ‖pInt g l‖ := by rwa [div_lt_iff₀ hpos] at hgt
  linarith
 linarith

theorem exists_primitive_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {g : ℂ → ℂ} (hg : DOn g U) :
 ∃ G : ℂ → ℂ, DOn G U ∧ ∀ z ∈ U, deriv G z = g z := by
 classical
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty; let R : Set ℂ := {z ∈ U | ∃ l : List ℂ, ∃ hl : l ≠ [], l.head hl = z₀ ∧ l.getLast hl = z ∧ pTr l ⊆ U}
 have hR_open : IsOpen R := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, l, hl, hhead, hlast, hlU⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lw : List ℂ := l' ++ z :: [w]
  have hlw : lw ≠ [] := by simp [lw]
  have h14 : lw.head hlw = z₀ := by
   cases l' with
   | nil => simp [lw] at *; simpa [hl'] using hhead
   | cons a rest => simp [lw] at *; simpa [hl'] using hhead
  have h13 : lw.getLast hlw = w := by simp [lw]
  have h10 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
  exact ⟨lw, hlw, h14, h13, h10⟩
 have h15 : IsOpen (U \ R) := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzR⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, fun hwR ↦ hzR ?_⟩⟩; obtain ⟨_, l, hl, hhead, hlast, hlU⟩ := hwR
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [w] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lz : List ℂ := l' ++ w :: [z]
  have hlz : lz ≠ [] := by simp [lz]
  have h12 : lz.head hlz = z₀ := by
   cases l' with
   | nil => simp [lz] at *; simpa [hl'] using hhead
   | cons a rest => simp [lz] at *; simpa [hl'] using hhead
  have h11 : lz.getLast hlz = z := by simp [lz]
  have h9 : pTr lz ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball hw (mbs hr)).trans hball
  exact ⟨hzU, lz, hlz, h12, h11, h9⟩
 have hz₀R : z₀ ∈ R := ⟨hz₀, [z₀], List.cons_ne_nil _ _, rfl, rfl, by simp [pTr]⟩
 have h3 : U ⊆ R := by
  intro z hz; by_contra hzR
  have hne := hUconn.isPreconnected R (U \ R) hR_open h15
   (fun w hw ↦ by by_cases h : w ∈ R; exact Or.inl h; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀R⟩ ⟨z, hz, hz, hzR⟩
  obtain ⟨w, _, hwR, _, hwnR⟩ := hne; exact hwnR hwR
 have h16 : ∀ {z : ℂ} {l₁ l₂ : List ℂ} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
  l₁.head hl₁ = z₀ → l₁.getLast hl₁ = z → pTr l₁ ⊆ U →
  l₂.head hl₂ = z₀ → l₂.getLast hl₂ = z → pTr l₂ ⊆ U →
  pInt g l₁ = pInt g l₂ := by
  intro z l₁ l₂ hl₁ hl₂ hh₁ ht₁ hU₁ hh₂ ht₂ hU₂; obtain ⟨l₁', hl₁'⟩ : ∃ l₁', l₁ = l₁' ++ [z] := ⟨l₁.dropLast, by rw [← ht₁]; exact (List.dropLast_append_getLast hl₁).symm⟩
  obtain ⟨l₂', hl₂'⟩ : ∃ l₂', l₂.reverse = z :: l₂' := by
   have hne : l₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hl₂; refine ⟨l₂.reverse.tail, ?_⟩
   have hh : l₂.reverse.head hne = z := by rw [List.head_reverse]; exact ht₂
   rw [← hh]; exact (List.cons_head_tail hne).symm
  let loop : List ℂ := l₁' ++ z :: l₂'
  have h2 : loop ≠ [] := by simp [loop]
  have h7 : loop.head h2 = z₀ := by
   cases l₁' with
   | nil => simp [loop] at *; simpa [hl₁'] using hh₁
   | cons a rest => simp [loop] at *; simpa [hl₁'] using hh₁
  have h6 : loop.getLast h2 = z₀ := by
   have h4 : l₂.reverse.getLast (List.reverse_ne_nil_iff.mpr hl₂) = z₀ := by rw [List.getLast_reverse]; exact hh₂
   cases l₂' with
   | nil =>
    have : l₂.reverse = [z] := hl₂'
    have h17 : z = z₀ := by simpa [this] using h4
    simp [loop, h17]
   | cons a rest =>
    have h1 : (z :: a :: rest).getLast (List.cons_ne_nil _ _) = z₀ := by simpa [hl₂'] using h4
    simpa [loop] using h1
  have h5 : pTr loop ⊆ U := by rw [polyTrace_append_cons, ← hl₁', ← hl₂', polyTrace_reverse]; exact union_subset hU₁ hU₂
  have hzero := dixon_cauchy_theorem hU hUc hUub hg h2 (h7.trans h6.symm) h5; rw [polyIntegral_append_cons, ← hl₁', ← hl₂', polyIntegral_reverse] at hzero; exact sez.mp (by linear_combination hzero)
 let G : ℂ → ℂ := fun z ↦
  if hz : z ∈ U then pInt g (h3 hz).2.choose else 0
 have hG_eq : ∀ {z : ℂ} (l : List ℂ) (hl : l ≠ []),
  l.head hl = z₀ → l.getLast hl = z → pTr l ⊆ U → z ∈ U →
  G z = pInt g l := by
  intro z l hl hh ht hlU hzU; simp only [G, dif_pos hzU]; obtain ⟨hlc, hhc, htc, hUc'⟩ := (h3 hzU).2.choose_spec; exact h16 hlc hl hhc htc hUc' hh ht hlU
 have hG_deriv : ∀ z ∈ U, HasDerivAt G (g z) z := by
  intro z hz; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨_, l, hl, hh, ht, hlU⟩ := h3 hz; obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := ⟨l.dropLast, by rw [← ht]; exact (List.dropLast_append_getLast hl).symm⟩
  have hG_diff : ∀ w ∈ ball z r, G w - G z = sInt g z w := by
   intro w hw; let lw : List ℂ := l' ++ z :: [w]
   have hlw : lw ≠ [] := by simp [lw]
   have h19 : lw.head hlw = z₀ := by
    cases l' with
    | nil => simp [lw] at *; simpa [hl'] using hh
    | cons a rest => simp [lw] at *; simpa [hl'] using hh
   have h18 : lw.getLast hlw = w := by simp [lw]
   have h20 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, Set.union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
   rw [hG_eq lw hlw h19 h18 h20 (hball hw), hG_eq l hl hh ht hlU hz, polyIntegral_append_cons, ← hl']; simp [pInt]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc; have hcont : ContinuousAt g z := hg.continuousOn.continuousAt (hU.mem_nhds hz); obtain ⟨δ, hδ, hδ_bound⟩ := continuousAt_iff.mp hcont c hc
  filter_upwards [ball_mem_nhds z (lt_min hr hδ)] with w hw
  have hw_r : w ∈ ball z r := bsb (min_le_left _ _) hw; have hw_δ : dist w z < δ := lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _); rw [hG_diff w hw_r]
  have h8 : (w - z) • g z = sInt (fun _ ↦ g z) z w := by simp [sInt, smul_eq_mul]
  rw [h8, ← segIntegral_sub (hg.continuousOn.mono ((segTrace_subset_ball (mbs hr) hw_r).trans hball)) cOnC]
  have hle : ‖sInt (fun u ↦ g u - g z) z w‖ ≤ ‖w - z‖ * c := by
   refine norm_segIntegral_le fun u hu ↦ ?_
   rcases hu with ⟨t, ⟨ht0, ht1⟩, rfl⟩
   have hdu : dist (z + (t : ℂ) * (w - z)) z < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, nR, aonn ht0]
    calc t * ‖w - z‖ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right ht1 (nnn _)
      _ = dist w z := by rw [one_mul, dist_eq_norm]
      _ < δ := hw_δ
   rw [← dist_eq_norm]; exact (hδ_bound hdu).le
  simpa [mul_comm] using hle
 exact ⟨G, fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ (hG_deriv z hz).deriv⟩

theorem exists_holomorphic_log_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ L : ℂ → ℂ, DOn L U ∧ ∀ z ∈ U, exp (L z) = f z := by
 have hdf : DOn (deriv f) U := (hf.analyticOnNhd hU).deriv.differentiableOn; have hq : DOn (fun z ↦ deriv f z / f z) U := hdf.div hf hf0
 obtain ⟨G, hG_diff, hG_deriv⟩ := exists_primitive_of_compl_connected_unbounded hU hUconn hUc hUub hq; let φ : ℂ → ℂ := fun z ↦ f z * exp (-G z)
 have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
  intro z hz; have hf' : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hG' : HasDerivAt G (deriv f z / f z) z := by rw [← hG_deriv z hz]; exact (hG_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hexp' := hG'.neg.cexp; refine (hf'.fun_mul hexp').congr_deriv ?_; have hne := hf0 z hz; field_simp [hne]; ring
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty
 have hφ_const : ∀ z ∈ U, φ z = φ z₀ := by
  have hopen1 : IsOpen {z ∈ U | φ z = φ z₀} := by
   rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzeq⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
   have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball z r)
    (fun u hu ↦ (hφ_deriv u (hball hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
     have h := (hφ_deriv u (hball hu)).hasFDerivAt.hasFDerivWithinAt (s := ball z r); rw [h.fderivWithin (iob.uniqueDiffOn u hu)]
     ext; simp)
    (mbs hr) hw
   rw [← hconst, hzeq]
  have hφ_cont : ContinuousOn φ U := fun z hz ↦ (hφ_deriv z hz).differentiableAt.continuousAt.continuousWithinAt; have h3 : IsOpen {z ∈ U | φ z ≠ φ z₀} := hφ_cont.isOpen_inter_preimage hU isOpen_ne
  intro z hz; by_contra hne
  have hcap := hUconn.isPreconnected _ _ hopen1 h3
   (fun w hw ↦ by by_cases h : φ w = φ z₀; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀, rfl⟩ ⟨z, hz, hz, hne⟩
  obtain ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hcap; exact h2 h1
 have hφ0_ne : φ z₀ ≠ 0 := mul_ne_zero (hf0 z₀ hz₀) (exp_ne_zero _); refine ⟨fun z ↦ G z + log (φ z₀), hG_diff.add (dOnC _), fun z hz ↦ ?_⟩; rw [exp_add, exp_log hφ0_ne]; have h := hφ_const z hz; dsimp only [φ] at h
 calc exp (G z) * (f z₀ * exp (-G z₀))
     = exp (G z) * (f z * exp (-G z)) := by rw [← h]
   _ = f z * (exp (G z) * exp (-G z)) := by ring
   _ = f z := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem exists_holomorphic_sqrt_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ s : ℂ → ℂ, DOn s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
 obtain ⟨L, hL_diff, hL_eq⟩ := exists_holomorphic_log_of_compl_connected_unbounded hU hUconn hUc hUub hf hf0; refine ⟨fun z ↦ exp (L z / 2), (hL_diff.div_const 2).cexp, fun z hz ↦ ?_⟩
 rw [sq, ← exp_add, add_halves, hL_eq z hz]

lemma isSimplyConnected_univ_complex : IsSimplyConnected (Set.univ : Set ℂ) := (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace

/-- **Borsuk's Separation Theorem**: If `f : ℂ → ℂ` is continuous and injective on the closed unit disk `closedBall 0 1`, then the complement `(f '' closedBall 0 1)ᶜ` is connected! - -/
theorem borsuk_compl_connected {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall 0 1))
 (hf_inj : InjOn f (closedBall 0 1)) :
 IsConnected (f '' closedBall (0 : ℂ) 1)ᶜ := by
 classical
 set K : Set ℂ := f '' closedBall (0 : ℂ) 1
 have h13 : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf_cont; have hK_closed : IsClosed K := h13.isClosed
 obtain ⟨R, hR_sub⟩ := h13.isBounded.subset_closedBall (0 : ℂ); let R1 : ℝ := max R 0 + 1
 have h12 : 0 < R1 := by positivity
 have h22 : K ⊆ ball (0 : ℂ) R1 := fun w hw ↦ by
  rw [mb0]; have := mcb0.mp (hR_sub hw); linarith [lml R 0]
 have h3 : {w : ℂ | R1 ≤ ‖w‖} ⊆ Kᶜ := fun w hw hK ↦ by
  have hw' : R1 ≤ ‖w‖ := hw; have := mb0.mp (h22 hK); linarith
 have h4 : Kᶜ.Nonempty := ⟨(R1 : ℂ), h3 (by
  simp only [mem_ofPred_eq, nR, aop h12]; rfl)⟩
 refine ⟨h4, ?_⟩
 intro U V hUo hVo hcover hneU hneV; by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
 have h11 : IsPreconnected {w : ℂ | R1 ≤ ‖w‖} := by
  have himg : {w : ℂ | R1 ≤ ‖w‖} = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ici R1 ×ˢ Set.univ) := by
   ext w
   simp only [mem_ofPred_eq, mem_image, mem_prod, Set.mem_Ici, Set.mem_univ, and_true]; constructor
   · intro hw; exact ⟨(‖w‖, w.arg), hw, Complex.norm_mul_exp_arg_mul_I w⟩
   · rintro ⟨⟨r, θ⟩, hr, rfl⟩; rw [norm_mul, nR, aop (lt_of_lt_of_le h12 hr), neom, mul_one]; exact hr
  rw [himg]; exact ((convex_Ici R1).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
 wlog hout_V : {w : ℂ | R1 ≤ ‖w‖} ⊆ V generalizing U V
 · have h24 : {w : ℂ | R1 ≤ ‖w‖} ⊆ U := by
    have hdisj' : {w : ℂ | R1 ≤ ‖w‖} ∩ (U ∩ V) = ∅ := subset_eq_empty (Set.inter_subset_inter_left _ h3) hdisj
    by_contra hnotU
    rw [Set.not_subset] at hout_V hnotU; obtain ⟨w₁, hw₁, hw₁V⟩ := hout_V; obtain ⟨w₂, hw₂, hw₂U⟩ := hnotU; have hw₁U : w₁ ∈ U := (hcover (h3 hw₁)).resolve_right hw₁V
    have hw₂V : w₂ ∈ V := (hcover (h3 hw₂)).resolve_left hw₂U; have hcap := h11 U V hUo hVo (h3.trans hcover) ⟨w₁, hw₁, hw₁U⟩ ⟨w₂, hw₂, hw₂V⟩; rw [hdisj'] at hcap; exact hcap.ne_empty rfl
   exact this V U hVo hUo (by rwa [Set.union_comm]) hneV hneU (by rwa [Set.inter_comm V U]) h24
 let W : Set ℂ := Kᶜ ∩ U; have h18 : IsOpen W := hK_closed.isOpen_compl.inter hUo; obtain ⟨w₀, hw₀W⟩ := hneU
 have h19 : W ⊆ ball (0 : ℂ) R1 := by intro w ⟨hwKc, hwU⟩; by_contra hge; rw [mb0, not_lt] at hge; have hwV : w ∈ V := hout_V hge; have hmem : w ∈ Kᶜ ∩ (U ∩ V) := ⟨hwKc, hwU, hwV⟩; rw [hdisj] at hmem; exact hmem
 have h9 : IsClosed (W ∪ K) := by
  rw [← isOpen_compl_iff]
  have heq : (W ∪ K)ᶜ = Kᶜ ∩ V := by
   ext w
   simp only [mem_compl_iff, Set.mem_union, Set.mem_inter_iff, not_or, not_and, W]; constructor
   · rintro ⟨h1, h2⟩; refine ⟨h2, (hcover h2).resolve_left (h1 h2)⟩
   · rintro ⟨hwKc, hwV⟩; refine ⟨fun _ hwU ↦ ?_, hwKc⟩; have : w ∈ Kᶜ ∩ (U ∩ V) := ⟨hwKc, hwU, hwV⟩; rw [hdisj] at this; exact this
  rw [heq]; exact hK_closed.isOpen_compl.inter hVo
 let ret : ℂ → ℂ := fun z ↦ (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z
 have h10 : Continuous ret := by
  refine Continuous.mul ?_ continuous_id
  refine continuous_ofReal.comp (Continuous.inv₀ (continuous_const.max continuous_norm) fun z ↦ ?_)
  linarith [lml (1 : ℝ) ‖z‖]
 have h7 : ∀ z : ℂ, ret z ∈ closedBall (0 : ℂ) 1 := by
  intro z; rw [mcb0]; dsimp only [ret]
  rw [norm_mul, nR, aop (inv_pos.mpr (by linarith [lml (1 : ℝ) ‖z‖])),
   inv_mul_le_iff₀ (by linarith [lml (1 : ℝ) ‖z‖])]
  linarith [lmr (1 : ℝ) ‖z‖]
 have h15 : ∀ z ∈ closedBall (0 : ℂ) 1, ret z = z := by intro z hz; rw [mcb0] at hz; dsimp only [ret]; rw [max_eq_left hz, inv_one, ofReal_one, one_mul]
 have h14 : (0 : ℂ) ∉ (fun z ↦ f (ret z) - w₀) '' Set.univ := by rintro ⟨z, _, h0⟩; have h26 : f (ret z) ∈ K := ⟨ret z, h7 z, rfl⟩; exact hw₀W.1 ((sez.mp h0).symm ▸ h26)
 have h5 : ContinuousOn (fun z ↦ f (ret z) - w₀) Set.univ := (hf_cont.comp h10.continuousOn (fun z _ ↦ h7 z)).sub cOnC
 obtain ⟨ℓ, hℓ_cont, hℓ_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
  isSimplyConnected_univ_complex isOpen_univ h5 h14
 let e_bij : closedBall (0 : ℂ) 1 ≃ K :=
  Equiv.ofBijective (fun z : closedBall (0 : ℂ) 1 ↦ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩)
   ⟨fun a b h ↦ Subtype.ext (hf_inj a.2 b.2 (congr_arg Subtype.val h)), fun ⟨w, z, hz, hfz⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hfz⟩⟩
 have h16 : Continuous e_bij := Continuous.subtype_mk (hf_cont.comp_continuous continuous_subtype_val fun z ↦ z.2) _
 let e_homeo : closedBall (0 : ℂ) 1 ≃ₜ K :=
  h16.homeoOfEquivCompactToT2 (f := e_bij)
 let L_re_K : C(K, ℝ) := ⟨fun w ↦ (ℓ (e_homeo.symm w).1).re,
  continuous_re.comp ((continuousOn_univ.mp hℓ_cont).comp (continuous_subtype_val.comp e_homeo.symm.continuous))⟩
 let L_im_K : C(K, ℝ) := ⟨fun w ↦ (ℓ (e_homeo.symm w).1).im,
  continuous_im.comp ((continuousOn_univ.mp hℓ_cont).comp (continuous_subtype_val.comp e_homeo.symm.continuous))⟩
 obtain ⟨L_re, hL_re⟩ := L_re_K.exists_restrict_eq hK_closed; obtain ⟨L_im, hL_im⟩ := L_im_K.exists_restrict_eq hK_closed; let L : ℂ → ℂ := fun w ↦ (L_re w : ℂ) + (L_im w : ℂ) * I
 have h21 : Continuous L := by fun_prop
 have h20 : ∀ w ∈ K, exp (L w) = w - w₀ := by
  intro w hw; have h25 : L_re w = (ℓ (e_homeo.symm ⟨w, hw⟩).1).re := congr_arg (fun g : C(K, ℝ) ↦ g ⟨w, hw⟩) hL_re; have h27 : L_im w = (ℓ (e_homeo.symm ⟨w, hw⟩).1).im := congr_arg (fun g : C(K, ℝ) ↦ g ⟨w, hw⟩) hL_im
  have hLw : L w = ℓ (e_homeo.symm ⟨w, hw⟩).1 := by apply Complex.ext <;> simp [L, h25, h27]
  rw [hLw]; have h1 := hℓ_eq (Set.mem_univ (e_homeo.symm ⟨w, hw⟩).1); simp only [Function.comp_apply] at h1; rw [h1, h15 _ (e_homeo.symm ⟨w, hw⟩).2]
  have h2 : f (e_homeo.symm ⟨w, hw⟩).1 = w := congr_arg Subtype.val (e_homeo.apply_symm_apply ⟨w, hw⟩); rw [h2]
 let G : ℂ → ℂ := fun w ↦ if w ∈ W then exp (L w) else w - w₀
 have h30 : EqOn G (fun w ↦ exp (L w)) (W ∪ K) := by
  intro w hw
  by_cases hwW : w ∈ W
  · simp [G, hwW]
  · have hwK : w ∈ K := hw.resolve_left hwW; simp [G, hwW, h20 w hwK]
 have h29 : EqOn G (fun w ↦ w - w₀) Wᶜ := fun w hw ↦ if_neg hw
 have h23 : Continuous G := by
  rw [← continuousOn_univ, show (Set.univ : Set ℂ) = (W ∪ K) ∪ Wᶜ by
   ext w; simp; tauto]
  exact ContinuousOn.union_of_isClosed
   ((continuous_exp.comp h21).continuousOn.congr h30)
   ((continuous_id.sub continuous_const).continuousOn.congr h29)
   h9 h18.isClosed_compl
 have h28 : (0 : ℂ) ∉ G '' Set.univ := by
  rintro ⟨w, _, h0⟩
  by_cases hwW : w ∈ W
  · simp only [G, if_pos hwW] at h0; exact exp_ne_zero _ h0
  · simp only [G, if_neg hwW] at h0; exact hwW (sez.mp h0 ▸ hw₀W)
 obtain ⟨H, hH_cont, hH_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
  isSimplyConnected_univ_complex isOpen_univ h23.continuousOn h28
 let R2 : ℝ := R1 + ‖w₀‖ + 1
 have h6 : 0 < R2 := by positivity
 let γ : ℝ → ℂ := fun θ ↦ w₀ + (R2 : ℂ) * exp ((θ : ℂ) * I); let φ : ℝ → ℂ := fun θ ↦ H (γ θ) - (Real.log R2 : ℂ) - (θ : ℂ) * I
 have hφ_cont : Continuous φ := by
  have hH : Continuous H := continuousOn_univ.mp hH_cont
  have hγ : Continuous γ := by fun_prop
  exact ((hH.comp hγ).sub continuous_const).sub (by fun_prop)
 have hφ_exp : ∀ θ : ℝ, exp (φ θ) = 1 := by
  intro θ
  have hγ_out : γ θ ∉ W := by
   intro hmem; have hlt := mb0.mp (h19 hmem)
   have hge : R1 + 1 ≤ ‖γ θ‖ := by have htri := norm_sub_norm_le ((R2 : ℂ) * exp ((θ : ℂ) * I)) (-w₀); rw [sub_neg_eq_add, add_comm, norm_mul, nR, aop h6, neom, mul_one, norm_neg] at htri; linarith
   linarith
  have hHG : exp (H (γ θ)) = (R2 : ℂ) * exp ((θ : ℂ) * I) := by have h1 := hH_eq (Set.mem_univ (γ θ)); simp only [Function.comp_apply, G, if_neg hγ_out, γ, add_sub_cancel_left] at h1; exact h1
  dsimp only [φ]; rw [exp_sub, exp_sub, hHG, ← Complex.ofReal_exp, Real.exp_log h6]
  have hR2c : (R2 : ℂ) ≠ 0 := by exact_mod_cast h6.ne'
  have hexp_ne : exp ((θ : ℂ) * I) ≠ 0 := exp_ne_zero _; field_simp [hR2c, hexp_ne]
 have hφ_int : ∀ θ : ℝ, ∃ n : ℤ, φ θ = (n : ℂ) * (2 * π * I) := fun θ ↦ exp_eq_one_iff.mp (hφ_exp θ)
 have hφ_const : φ (2 * π) = φ 0 := by
  have h8 : ∀ θ : ℝ, φ θ = φ 0 ∨ 2 * π ≤ ‖φ θ - φ 0‖ := by
   intro θ; obtain ⟨n, hn⟩ := hφ_int θ; obtain ⟨n₀, hn₀⟩ := hφ_int 0
   by_cases hnn : n = n₀
   · left; rw [hn, hn₀, hnn]
   · right
     have hsub : φ θ - φ 0 = ((n - n₀ : ℤ) : ℂ) * (2 * π * I) := by rw [hn, hn₀]; push_cast; ring
     rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      nR, aop Real.pi_pos, Complex.norm_I, mul_one]
     have h1 : (1 : ℝ) ≤ |((n - n₀ : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnn)
     nlinarith [Real.pi_pos]
  by_contra hne
  have h1 : IsOpen {θ : ℝ | ‖φ θ - φ 0‖ < π} := isOpen_Iio.preimage (continuous_norm.comp (hφ_cont.sub continuous_const))
  have h2 : IsOpen {θ : ℝ | π < ‖φ θ - φ 0‖} := isOpen_Ioi.preimage (continuous_norm.comp (hφ_cont.sub continuous_const))
  have hcap := isPreconnected_univ _ _ h1 h2
   (fun θ _ ↦ by
    rcases h8 θ with heq | hge
    · left; simp [heq, Real.pi_pos]
    · right; simp only [mem_ofPred_eq]; linarith [Real.pi_pos])
   ⟨0, Set.mem_univ _, by simp [Real.pi_pos]⟩
   ⟨2 * π, Set.mem_univ _, by
    rcases h8 (2 * π) with heq | hge
    · exact absurd heq hne
    · simp only [mem_ofPred_eq]; linarith [Real.pi_pos]⟩
  obtain ⟨θ, _, hlt, hgt⟩ := hcap; have hlt' : ‖φ θ - φ 0‖ < π := hlt; have hgt' : π < ‖φ θ - φ 0‖ := hgt; linarith
 have hγ_per : γ (2 * π) = γ 0 := by
  simp only [γ, ofReal_zero, zero_mul, exp_zero, mul_one]
  have h1 : ((2 * π : ℝ) : ℂ) * I = 2 * π * I := by push_cast; ring
  rw [h1, Complex.exp_two_pi_mul_I, mul_one]
 have h17 : -(2 * π * I : ℂ) = 0 := by
  have hsub : φ (2 * π) - φ 0 = -(2 * π * I : ℂ) := by dsimp only [φ]; rw [hγ_per]; push_cast; ring
  rw [← hsub, hφ_const, sub_self]
 exact mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero (neg_eq_zero.mp h17)

lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 deriv f z₀ ≠ 0 := by
 intro hderiv0; have hfan : AnalyticAt ℂ (fun z ↦ f z - f z₀) z₀ := (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
 have h3 : ¬∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := by
  intro hev; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hz₀))
  have hmem : z₀ + ((r / 2 : ℝ) : ℂ) ∈ ball z₀ r := by rw [mem_ball_iff_norm, add_sub_cancel_left, nR, aop (half_pos hr)]; linarith
  have ⟨hsub0, hz1U⟩ := hball _ hmem; have hEq := hinj hz1U hz₀ (sez.mp hsub0)
  have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
  exact hne (add_left_cancel (show z₀ + ((r / 2 : ℝ) : ℂ) = z₀ + 0 by simpa using hEq))
 obtain ⟨n, g, hg_an, hg0, heq⟩ := (hfan.exists_eventuallyEq_pow_smul_nonzero_iff).mpr h3
 have hn0 : n ≠ 0 := by intro h0; subst h0; have := heq.self_of_nhds; simp at this; exact hg0 this.symm
 have hn1 : n ≠ 1 := by
  intro h1; subst h1
  have hdg : HasDerivAt (fun z ↦ (z - z₀) ^ 1 • g z) (g z₀) z₀ := by
   have hsub : HasDerivAt (fun z ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀; have hmul := hsub.fun_mul hg_an.differentiableAt.hasDerivAt
   have hfun : (fun z : ℂ ↦ (z - z₀) ^ 1 • g z) = fun z ↦ (z - z₀) * g z := by ext z; simp [smul_eq_mul]
   rw [hfun]; exact hmul.congr_deriv (by simp)
  have hdf0 : HasDerivAt (fun z ↦ f z - f z₀) 0 z₀ := by simpa [hderiv0] using (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.sub_const (f z₀)
  have h4 := hdf0.unique (hdg.congr_of_eventuallyEq heq); exact hg0 h4.symm
 have hn2 : 2 ≤ n := by omega
 have hg_cont : ContinuousAt g z₀ := hg_an.continuousAt
 have h8 : ∀ᶠ z in 𝓝 z₀, ‖g z / g z₀ - 1‖ < 1 / 2 := by
  have h1 : ContinuousAt (fun z ↦ ‖g z / g z₀ - 1‖) z₀ := continuous_norm.continuousAt.comp ((hg_cont.div_const (g z₀)).sub continuousAt_const)
  have h0 : ‖g z₀ / g z₀ - 1‖ < 1 / 2 := by rw [div_self hg0, sub_self, norm_zero]; norm_num
  exact h1.eventually (gt_mem_nhds h0)
 have hall : ∀ᶠ z in 𝓝 z₀, ((z ∈ U ∧ f z - f z₀ = (z - z₀) ^ n • g z) ∧ ‖g z / g z₀ - 1‖ < 1 / 2) ∧ AnalyticAt ℂ g z :=
  (((Filter.Eventually.and (hU.mem_nhds hz₀) heq).and h8).and ((isOpen_analyticAt ℂ g).mem_nhds hg_an))
 obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall; let c : ℂ := exp (log (g z₀) / (n : ℂ))
 have h12 : c ^ n = g z₀ := by
  dsimp only [c]; rw [← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log hg0]
 have h16 : c ≠ 0 := exp_ne_zero _; let k : ℂ → ℂ := fun z ↦ c * exp (log (g z / g z₀) / (n : ℂ)); let φ : ℂ → ℂ := fun z ↦ (z - z₀) * k z
 have hslit : ∀ z ∈ ball z₀ r, g z / g z₀ ∈ slitPlane := by
  intro z hz; have hlt := (hball z hz).1.2
  have hre : 0 < (g z / g z₀).re := by
   have habs : |(g z / g z₀ - 1).re| ≤ ‖g z / g z₀ - 1‖ := arln _
   have hlo := (abs_le.mp habs).1; simp only [sub_re, one_re] at hlo; linarith
  exact mem_slitPlane_iff.mpr (Or.inl hre)
 have h10 : ∀ z ∈ ball z₀ r, k z ^ n = g z := by
  intro z hz; dsimp only [k]; rw [mul_pow, h12, ← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log (slitPlane_ne_zero (hslit z hz))]; exact mul_div_cancel₀ (g z) hg0
 have hφ_pow : ∀ z ∈ ball z₀ r, φ z ^ n = f z - f z₀ := by intro z hz; dsimp only [φ]; rw [mul_pow, h10 z hz]; simpa [smul_eq_mul] using (hball z hz).1.1.2.symm
 have h7 : DifferentiableAt ℂ k z₀ := by
  have h1 : DifferentiableAt ℂ (fun z ↦ g z / g z₀) z₀ := hg_an.differentiableAt.div_const (g z₀)
  exact (differentiableAt_const c).mul
   (((h1.clog (hslit z₀ (mbs hr))).div_const (n : ℂ)).cexp)
 have hφ_strict : HasStrictDerivAt φ (k z₀) z₀ := by
  have h15 : AnalyticAt ℂ k z₀ := by
   have h5 : DOn k (ball z₀ r) := by
    intro z hz; have hg_d : DifferentiableAt ℂ g z := (hball z hz).2.differentiableAt; exact (((differentiableAt_const c).mul (((hg_d.div_const (g z₀)).clog (hslit z hz)).div_const (n : ℂ)).cexp)).differentiableWithinAt
   exact h5.analyticAt (ball_mem_nhds z₀ hr)
  have hφ_an : AnalyticAt ℂ φ z₀ := (analyticAt_id.sub analyticAt_const).mul h15
  have hφ_d : HasDerivAt φ (k z₀) z₀ := by have hmul := ((hasDerivAt_id z₀).sub_const z₀).fun_mul h7.hasDerivAt; exact hmul.congr_deriv (by simp)
  rw [← hφ_d.deriv]; exact hφ_an.hasStrictDerivAt
 have h11 : k z₀ ≠ 0 := mul_ne_zero h16 (exp_ne_zero _)
 have hnhds : φ '' ball z₀ r ∈ 𝓝 (0 : ℂ) := by
  have hφ0 : φ z₀ = 0 := by simp [φ]
  rw [← hφ0, ← hφ_strict.map_nhds_eq h11]; exact Filter.image_mem_map (ball_mem_nhds z₀ hr)
 obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds; let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ); let ζ : ℂ := exp ((2 * π / (n : ℝ) : ℝ) * I); let w₂ : ℂ := w₁ * ζ
 have hw₁_mem : w₁ ∈ ball (0 : ℂ) δ := by rw [mb0, nR, aop (half_pos hδ)]; linarith
 have hw₂_mem : w₂ ∈ ball (0 : ℂ) δ := by rw [mb0, norm_mul, nR, aop (half_pos hδ), neom, mul_one]; linarith
 obtain ⟨z₁, hz₁, hφ₁⟩ := hδ_sub hw₁_mem; obtain ⟨z₂, hz₂, hφ₂⟩ := hδ_sub hw₂_mem
 have hζ_ne1 : ζ ≠ 1 := by
  intro h1; obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h1; have him := congr_arg Complex.im hm
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
   show (2 * π * I : ℂ).re = 0 by simp, show (2 * π * I : ℂ).im = 2 * π by simp] at him
  have h2pi_ne : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hmn : (m : ℝ) * (n : ℝ) = 1 := by
   have hdiv : (2 * π) / (n : ℝ) = (m : ℝ) * (2 * π) := him
   have h6 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
   field_simp [h6] at hdiv; linarith
  have hmnZ : m * (n : ℤ) = 1 := by exact_mod_cast hmn
  have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩; have habs := Int.le_of_dvd zlt1 hdvd; omega
 have h14 : w₁ ≠ w₂ := by
  intro heq
  have h9 : w₁ ≠ 0 := by dsimp only [w₁]; exact_mod_cast (half_pos hδ).ne'
  exact hζ_ne1 (mul_left_cancel₀ h9 (by simpa [w₂] using heq.symm))
 have h13 : z₁ ≠ z₂ := fun h ↦ h14 (by rw [← hφ₁, ← hφ₂, h])
 have hζ_pow : ζ ^ n = 1 := by
  dsimp only [ζ]; rw [← exp_nat_mul]
  have h6 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have harg : (n : ℂ) * (((2 * π / (n : ℝ) : ℝ) : ℂ) * I) = 2 * π * I := by push_cast; field_simp [h6]
  rw [harg, Complex.exp_two_pi_mul_I]
 have hf_eq : f z₁ = f z₂ := by have h1 := hφ_pow z₁ hz₁; have h2 := hφ_pow z₂ hz₂; rw [hφ₁] at h1; rw [hφ₂, mul_pow, hζ_pow, mul_one] at h2; exact sub_left_inj.mp (h1.symm.trans h2)
 exact h13 (hinj (hball z₁ hz₁).1.1.1 (hball z₂ hz₂).1.1.1 hf_eq)

lemma open_image_and_invFunOn_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) :
 IsOpen (f '' U) ∧
 DOn (Function.invFunOn f U) (f '' U) ∧
 (∀ z ∈ U, deriv (Function.invFunOn f U) (f z) = (deriv f z)⁻¹) := by
 have hstrict : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z := fun z hz ↦ (hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt; have hne : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz ↦ deriv_ne_zero_of_injOn hU hf hinj hz
 have hopen : IsOpen (f '' U) := by rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩; rw [← (hstrict z hz).map_nhds_eq (hne z hz)]; exact Filter.image_mem_map (hU.mem_nhds hz)
 have hinv_d : ∀ z ∈ U, HasStrictDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z) := by
  intro z hz; refine (hstrict z hz).to_local_left_inverse (hne z hz) ?_; filter_upwards [hU.mem_nhds hz] with x hx; exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
 refine ⟨hopen, ?_, fun z hz ↦ (hinv_d z hz).hasDerivAt.deriv⟩
 rintro _ ⟨z, hz, rfl⟩; exact (hinv_d z hz).hasDerivAt.differentiableAt.differentiableWithinAt

theorem montel_subseq {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
 (hF_diff : ∀ n, DOn (F n) U) (hF_bdd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M) :
 ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
 classical
 obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℚ × ℚ); let q : ℕ → ℂ := fun k ↦ ((e k).1 : ℂ) + ((e k).2 : ℂ) * I
 have h11 : ∀ (z : ℂ) (ε : ℝ), 0 < ε → ∃ k : ℕ, q k ∈ ball z ε := by
  intro z ε hε; obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith); obtain ⟨k, hk⟩ := he_surj (a, b); refine ⟨k, ?_⟩; rw [mem_ball_iff_norm]
  have hre : (q k - z).re = (a : ℝ) - z.re := by simp [q, hk]
  have him : (q k - z).im = (b : ℝ) - z.im := by simp [q, hk]
  have h1 : |(q k - z).re| < ε / 2 := by rw [hre, abs_lt]; constructor <;> linarith
  have h2 : |(q k - z).im| < ε / 2 := by rw [him, abs_lt]; constructor <;> linarith
  have hle : ‖q k - z‖ ≤ |(q k - z).re| + |(q k - z).im| := Complex.norm_le_abs_re_add_abs_im _
  linarith
 have hstep : ∀ (k : ℕ) (s : {a : ℕ → ℕ // StrictMono a}), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (s.1 (ψ n)) (q k)) atTop (𝓝 c)) := by
  intro k s
  by_cases hqk : q k ∈ U
  · obtain ⟨c, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
     (x := fun n ↦ F (s.1 n) (q k)) fun n ↦ mcb0.mpr (hF_bdd (s.1 n) (q k) hqk)
    exact ⟨ψ, hψ_mono, fun _ ↦ ⟨c, hψ_tend⟩⟩
  · exact ⟨id, strictMono_id, fun h ↦ absurd h hqk⟩
 let sub : ℕ → {a : ℕ → ℕ // StrictMono a} :=
  Nat.rec ⟨id, strictMono_id⟩ fun k s ↦ ⟨s.1 ∘ (hstep k s).choose, s.2.comp (hstep k s).choose_spec.1⟩
 have h8 : ∀ k d : ℕ, ∃ α : ℕ → ℕ, StrictMono α ∧ (sub (k + d)).1 = (sub k).1 ∘ α := by
  intro k d
  induction d with
  | zero => exact ⟨id, strictMono_id, rfl⟩
  | succ d ih =>
   obtain ⟨α, hα_mono, hα_eq⟩ := ih; have h14 : (sub (k + (d + 1))).1 = (sub (k + d)).1 ∘ (hstep (k + d) (sub (k + d))).choose := rfl
   exact ⟨α ∘ (hstep (k + d) (sub (k + d))).choose, hα_mono.comp (hstep (k + d) (sub (k + d))).choose_spec.1,
    by rw [h14]; ext m; exact congr_fun hα_eq _⟩
 let φ : ℕ → ℕ := fun n ↦ (sub n).1 n
 have hφ_mono : StrictMono φ := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [φ]; have h14 : (sub (n + 1)).1 (n + 1) = (sub n).1 ((hstep n (sub n)).choose (n + 1)) := rfl; rw [h14]; apply (sub n).2
  have hge : n + 1 ≤ (hstep n (sub n)).choose (n + 1) := (hstep n (sub n)).choose_spec.1.id_le (n + 1); omega
 have hφ_conv_q : ∀ k : ℕ, q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (φ n) (q k)) atTop (𝓝 c) := by
  intro k hqk; obtain ⟨c, hc⟩ := (hstep k (sub k)).choose_spec.2 hqk; refine ⟨c, ?_⟩; rw [Metric.tendsto_atTop] at hc ⊢; intro ε hε; obtain ⟨N, hN⟩ := hc ε hε; refine ⟨max N (k + 1), fun n hn ↦ ?_⟩
  have hnk : k + 1 ≤ n := le_of_max_le_right hn; obtain ⟨α, hα_mono, hα_eq⟩ := h8 (k + 1) (n - (k + 1))
  have hkn : k + 1 + (n - (k + 1)) = n := by omega
  rw [hkn] at hα_eq; have hφn : φ n = (sub (k + 1)).1 (α n) := congr_fun hα_eq n; rw [hφn]; have hgeN : N ≤ α n := le_trans (le_of_max_le_left hn) (hα_mono.id_le n); exact hN (α n) hgeN
 have hlip : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U →
  ∀ (n : ℕ) (w₁ w₂ : ℂ), w₁ ∈ closedBall z r → w₂ ∈ closedBall z r →
   ‖F n w₁ - F n w₂‖ ≤ (M / r) * ‖w₁ - w₂‖ := by
  intro z r hr h2r n w₁ w₂ hw₁ hw₂
  have h10 : ∀ w ∈ closedBall z r, ‖deriv (F n) w‖ ≤ M / r := by
   intro w hw
   have h15 : closedBall w r ⊆ U := by
    refine Subset.trans ?_ h2r
    intro u hu; rw [mem_closedBall] at hw hu ⊢
    calc dist u z ≤ dist u w + dist w z := dist_triangle u w z
      _ ≤ r + r := add_le_add hu hw
      _ = 2 * r := by ring
   rw [← cderiv_eq_deriv hU (hF_diff n) hr h15]; exact norm_cderiv_le hr fun u hu ↦ hF_bdd n u (h15 (sphere_subset_closedBall hu))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f := F n) (f' := deriv (F n)) (s := closedBall z r) (C := M / r)
   (fun w hw ↦ ((hF_diff n).differentiableAt (hU.mem_nhds (h2r (closedBall_subset_closedBall (by linarith) hw)))).hasDerivAt.hasDerivWithinAt)
   h10 (convex_closedBall z r) hw₂ hw₁
  simpa [mul_comm] using h
 have h5 : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U → UniformCauchySeqOn (F ∘ φ) atTop (closedBall z r) := by
  intro z r hr h2r; rw [Metric.uniformCauchySeqOn_iff]; intro ε hε; let L : ℝ := M / r + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := min (r / 2) (ε / (6 * L)); have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
  have h9 : ∀ x ∈ closedBall z r, ∃ k : ℕ, q k ∈ closedBall z r ∧ dist (q k) x < δ := by
   intro x hx; let θ : ℝ := min (1 / 2) (δ / (4 * r)); have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity); have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num); let x' : ℂ := x + (θ : ℂ) * (z - x)
   have hx'_dist_z : dist x' z ≤ (1 - θ) * r := by
    have hsub : x' - z = ((1 - θ : ℝ) : ℂ) * (x - z) := by dsimp only [x']; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, nR,
     aop (by linarith), ← dist_eq_norm]
    exact mll (mem_closedBall.mp hx) (by linarith)
   have hx'_dist_x : dist x' x ≤ δ / 4 := by
    have hsub : x' - x = (θ : ℂ) * (z - x) := by dsimp only [x']; ring
    rw [dist_eq_norm, hsub, norm_mul, nR, aop hθ0, norm_sub_rev, ← dist_eq_norm]; have hle1 : θ ≤ δ / (4 * r) := min_le_right _ _; have hle2 : dist x z ≤ r := mem_closedBall.mp hx
    calc θ * dist x z ≤ (δ / (4 * r)) * r := mul_le_mul hle1 hle2 dist_nonneg (by positivity)
      _ = δ / 4 := by field_simp [hr.ne']
   let ρ : ℝ := min (θ * r) (δ / 4); have hρ_pos : 0 < ρ := lt_min (mul_pos hθ0 hr) (by positivity); obtain ⟨k, hk⟩ := h11 x' ρ hρ_pos; refine ⟨k, ?_, ?_⟩
   · rw [mem_closedBall]; have h1 : dist (q k) z ≤ dist (q k) x' + dist x' z := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ θ * r := min_le_left _ _; linarith
   · have h1 : dist (q k) x ≤ dist (q k) x' + dist x' x := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ δ / 4 := min_le_right _ _; linarith
  obtain ⟨s_fin, hs_sub, hs_cov⟩ := (isCompact_closedBall z r).elim_nhds_subcover
   (fun x ↦ ball x (δ / 2)) (fun x _ ↦ ball_mem_nhds x (half_pos hδ_pos))
  choose k_of hk_mem hk_dist using fun x (hx : x ∈ s_fin) ↦ h9 x (hs_sub x hx)
  have h6 : ∀ x (hx : x ∈ s_fin), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ < ε / 3 := by
   intro x hx; have hqU : q (k_of x hx) ∈ U := h2r (closedBall_subset_closedBall (by linarith) (hk_mem x hx)); obtain ⟨c, hc⟩ := hφ_conv_q (k_of x hx) hqU; rw [Metric.tendsto_atTop] at hc
   obtain ⟨N, hN⟩ := hc (ε / 6) (by positivity); refine ⟨N, fun m n hm hn ↦ ?_⟩; have h1 := hN m hm; have h2 := hN n hn; rw [dist_eq_norm] at h1 h2
   calc ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖
       ≤ ‖F (φ m) (q (k_of x hx)) - c‖ + ‖F (φ n) (q (k_of x hx)) - c‖ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - c) (F (φ n) (q (k_of x hx)) - c)
         simpa using this
     _ < ε / 6 + ε / 6 := add_lt_add h1 h2
     _ = ε / 3 := by ring
  choose N_of hN_of using h6
  let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; refine ⟨N, fun m hm n hn w hw ↦ ?_⟩; have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨x, hx, hwx⟩ := hcov
  have h12 : ‖w - q (k_of x hx)‖ < 2 * δ := by
   rw [← dist_eq_norm]
   have hdx : dist x (q (k_of x hx)) < δ := by rw [dist_comm]; exact hk_dist x hx
   calc dist w (q (k_of x hx)) ≤ dist w x + dist x (q (k_of x hx)) := dist_triangle _ _ _
     _ < δ / 2 + δ := add_lt_add (mem_ball.mp hwx) hdx
     _ < 2 * δ := by linarith
  have h4 : (M / r) * ‖w - q (k_of x hx)‖ < ε / 3 := by
   have h1 : M / r < L := by dsimp only [L]; linarith
   have h2 : 2 * δ ≤ ε / (3 * L) := by
    have hmin : δ ≤ ε / (6 * L) := min_le_right _ _
    calc 2 * δ ≤ 2 * (ε / (6 * L)) := by linarith
      _ = ε / (3 * L) := by field_simp [hL_pos.ne']; ring
   calc (M / r) * ‖w - q (k_of x hx)‖
       ≤ L * ‖w - q (k_of x hx)‖ := mul_le_mul_of_nonneg_right h1.le (nnn _)
     _ < L * (2 * δ) := mul_lt_mul_of_pos_left h12 hL_pos
     _ ≤ L * (ε / (3 * L)) := mll h2 hL_pos.le
     _ = ε / 3 := by field_simp [hL_pos.ne']
  have h13 : N_of x hx ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
   (mem_attach s_fin ⟨x, hx⟩)
  have hmid := hN_of x hx m n (le_trans h13 hm) (le_trans h13 hn); have hl1 := (hlip hr h2r (φ m) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4
  have hl2 := (hlip hr h2r (φ n) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4; rw [dist_eq_norm]
  have htri : ‖F (φ m) w - F (φ n) w‖ ≤
   ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
   ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ +
   ‖F (φ n) w - F (φ n) (q (k_of x hx))‖ := by
   calc ‖F (φ m) w - F (φ n) w‖
       = ‖(F (φ m) w - F (φ m) (q (k_of x hx))) +
           ((F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx))))‖ := by congr 1; ring
     _ ≤ ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
           ‖(F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx)))‖ := norm_add_le _ _
     _ ≤ _ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx)))
           (F (φ n) w - F (φ n) (q (k_of x hx)))
         linarith
  dsimp only [Function.comp_apply]; linarith
 let f : ℂ → ℂ := fun w ↦ limUnder atTop fun n ↦ F (φ n) w; refine ⟨φ, f, hφ_mono, ?_⟩; rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]; intro K hKU hK
 have hrad : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ U := by intro z hz; obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU z (hKU hz); exact ⟨R / 3, by positivity, (csb (by linarith)).trans hRsub⟩
 choose r_of hr_pos hr_sub using hrad
 obtain ⟨s_fin, hs_sub, hs_cov⟩ := hK.elim_nhds_subcover
  (fun z ↦ if hz : z ∈ K then ball z (r_of z hz) else ∅)
  (fun z hz ↦ by simp only [dif_pos hz]; exact ball_mem_nhds z (hr_pos z hz))
 have h7 : ∀ z (hz : z ∈ K), TendstoUniformlyOn (F ∘ φ) f atTop (closedBall z (r_of z hz)) := by
  intro z hz; have hc := h5 (hr_pos z hz) (hr_sub z hz)
  have hpt : ∀ w ∈ closedBall z (r_of z hz), Tendsto (fun n ↦ F (φ n) w) atTop (𝓝 (f w)) := by
   intro w hw; obtain ⟨c, hc_t⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hw); have hfc : f w = c := hc_t.limUnder_eq; rwa [hfc]
  rw [tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (ε / 2) (half_pos hε); rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
  have hle : dist (f w) (F (φ n) w) ≤ ε / 2 := by
   rw [dist_comm]
   exact le_of_tendsto (tendsto_const_nhds.dist (hpt w hw))
    (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN n hn m hm w hw).le⟩)
  dsimp only [Function.comp_apply]; linarith
 rw [tendstoUniformlyOn_iff]; intro ε hε
 have h6 : ∀ z (hz : z ∈ s_fin), ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ closedBall z (r_of z (hs_sub z hz)), dist (f w) (F (φ n) w) < ε := by
  intro z hz; have h := tendstoUniformlyOn_iff.mp (h7 z (hs_sub z hz)) ε hε; rw [Filter.eventually_atTop] at h; exact h
 choose N_of hN_of using h6
 let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
 have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨z, hz, hwz⟩ := hcov; have hzK : z ∈ K := hs_sub z hz; simp only [dif_pos hzK] at hwz
 have h13 : N_of z hz ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
  (mem_attach s_fin ⟨z, hz⟩)
 exact hN_of z hz n (le_trans h13 hn) w (bscb hwz)

theorem hurwitz_injOn_or_const {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
 (hF_diff : ∀ n, DOn (F n) U) (hF_inj : ∀ n, InjOn (F n) U)
 (htend : TendstoLocallyUniformlyOn F f atTop U) :
 InjOn f U ∨ ∃ c : ℂ, ∀ z ∈ U, f z = c := by
 by_cases hconst : ∃ c : ℂ, ∀ z ∈ U, f z = c
 · exact Or.inr hconst
 left
 have hf_diff : DOn f U := htend.differentiableOn (Eventually.of_forall hF_diff) hU; have h13 : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU; intro z₁ hz₁ z₂ hz₂ hfeq; by_contra hne
 have h9 : ∀ᶠ z in 𝓝[≠] z₂, f z ≠ f z₁ := by
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  have hfreq' : ∃ᶠ z in 𝓝[≠] z₂, f z = f z₁ := by simpa only [not_not] using hfreq
  have h11 := h13.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
   hUconn.isPreconnected hz₂ hfreq'
  exact hconst ⟨f z₁, fun z hz ↦ h11 hz⟩
 obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU z₂ hz₂; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h9; obtain ⟨r₁, hr₁, hball₁⟩ := h9; let r : ℝ := min (r₀ / 2) (min (r₁ / 2) (‖z₁ - z₂‖ / 2))
 have hr : 0 < r := lt_min (half_pos hr₀) (lt_min (half_pos hr₁) (half_pos (norm_sub_pos_iff.mpr hne))); have h5 : closedBall z₂ r ⊆ U := (csb (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))).trans hball₀
 have hz₁_notmem : z₁ ∉ closedBall z₂ r := by intro hmem; have h1 := mem_closedBall_iff_norm.mp hmem; have h2 : r ≤ ‖z₁ - z₂‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith [norm_sub_pos_iff.mpr hne]
 have h7 : ∀ z ∈ sphere z₂ r, f z ≠ f z₁ := by
  intro z hz
  have h1 : z ∈ ball z₂ r₁ := by rw [mem_ball, mem_sphere.mp hz]; exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₁)
  exact hball₁ z h1 (ne_of_mem_sphere hz hr.ne')
 obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere z₂ r).exists_isMinOn
  (NormedSpace.sphere_nonempty.mpr hr.le)
  (continuous_norm.comp_continuousOn ((hf_diff.continuousOn.mono (sphere_subset_closedBall.trans h5)).sub cOnC))
 let m : ℝ := ‖f z_min - f z₁‖; have hm : 0 < m := norm_sub_pos_iff.mpr (h7 z_min hz_min)
 have h8 := tendstoUniformlyOn_iff.mp
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp htend (closedBall z₂ r) h5 (isCompact_closedBall z₂ r))
  (m / 4) (by positivity)
 have ht1 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₁) (m / 4) (by positivity); have ht2 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₂) (m / 4) (by positivity)
 rw [Filter.eventually_atTop] at h8; obtain ⟨N₁, hN₁⟩ := h8; obtain ⟨N₂, hN₂⟩ := ht1; obtain ⟨N₃, hN₃⟩ := ht2
 let n : ℕ := max N₁ (max N₂ N₃); have h1 := hN₁ n (lml _ _); have h2 := hN₂ n (le_trans (lml _ _) (lmr _ _)); have h3 := hN₃ n (le_trans (lmr _ _) (lmr _ _))
 rw [dist_eq_norm] at h2 h3; have h6 : ∀ z ∈ closedBall z₂ r, F n z - F n z₁ ≠ 0 := fun z hz h0 ↦ hz₁_notmem (hF_inj n (h5 hz) hz₁ (sez.mp h0) ▸ hz)
 have h4 : DiffContOnCl ℂ (fun z ↦ (F n z - F n z₁)⁻¹) (ball z₂ r) := by
  have hd : DOn (fun z ↦ (F n z - F n z₁)⁻¹) (closedBall z₂ r) := (((hF_diff n).mono h5).sub (dOnC _)).inv h6; exact ⟨hd.mono bscb, by rw [closure_ball z₂ hr.ne']; exact hd.continuousOn⟩
 have h10 : ∀ z ∈ frontier (ball z₂ r), ‖(F n z - F n z₁)⁻¹‖ ≤ 2 / m := by
  intro z hz; rw [frontier_ball z₂ hr.ne'] at hz; have hfz : m ≤ ‖f z - f z₁‖ := hmin hz
  have hFnz : ‖f z - F n z‖ < m / 4 := by have := h1 z (sphere_subset_closedBall hz); rwa [dist_eq_norm] at this
  have hge : m / 2 ≤ ‖F n z - F n z₁‖ := by
   have htri : ‖f z - f z₁‖ ≤ ‖f z - F n z‖ + ‖F n z - F n z₁‖ + ‖F n z₁ - f z₁‖ := by
    calc ‖f z - f z₁‖ = ‖(f z - F n z) + ((F n z - F n z₁) + (F n z₁ - f z₁))‖ := by congr 1; ring
      _ ≤ ‖f z - F n z‖ + ‖(F n z - F n z₁) + (F n z₁ - f z₁)‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (F n z - F n z₁) (F n z₁ - f z₁)]
   linarith
  rw [norm_inv, show (2 : ℝ) / m = (m / 2)⁻¹ by field_simp [hm.ne']]; exact inv_anti₀ (by positivity) hge
 have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h4 h10
  (subset_closure (mbs hr))
 have hlt : ‖F n z₂ - F n z₁‖ < m / 2 := by
  calc ‖F n z₂ - F n z₁‖ = ‖(F n z₂ - f z₂) - (F n z₁ - f z₁)‖ := by rw [hfeq]; congr 1; ring
    _ ≤ ‖F n z₂ - f z₂‖ + ‖F n z₁ - f z₁‖ := norm_sub_le _ _
    _ < m / 4 + m / 4 := add_lt_add h3 h2
    _ = m / 2 := by ring
 have h12 : 0 < ‖F n z₂ - F n z₁‖ := norm_pos_iff.mpr (h6 z₂ (mem_closedBall_self hr.le)); rw [norm_inv, inv_le_iff_one_le_mul₀ h12] at hmax
 have hcontr : (1 : ℝ) < (2 / m) * (m / 2) := by
  have : (2 / m) * ‖F n z₂ - F n z₁‖ < (2 / m) * (m / 2) :=
   mul_lt_mul_of_pos_left hlt (by positivity)
  linarith
 have h1 : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
 linarith

noncomputable def dAut (a z : ℂ) : ℂ := (z - a) / (1 - starRingEnd ℂ a * z)

lemma diskAut_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 1 - starRingEnd ℂ a * z ≠ 0 := by
 intro h0
 have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [← sez.mp h0, norm_one]
 rw [norm_mul, Complex.norm_conj] at h1; nlinarith [nnn a, nnn z]

lemma diskAut_mapsTo {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (dAut a) (ball 0 1) (ball 0 1) := by
 intro z hz; rw [mb0] at hz ⊢; have hden := diskAut_den_ne_zero ha hz; have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hden; rw [dAut, norm_div, div_lt_one hden_pos]
 have hsq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]; ring
 have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  mul_pos (by nlinarith [nnn a]) (by nlinarith [nnn z])
 nlinarith [nnn (z - a), nnn (1 - starRingEnd ℂ a * z)]

lemma diskAut_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 dAut (-a) (dAut a z) = z := by
 have h1 := diskAut_den_ne_zero ha hz; have ha1 : 1 - starRingEnd ℂ a * a ≠ 0 := diskAut_den_ne_zero ha ha; dsimp only [dAut]; rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
 have hnum : (z - a) / (1 - starRingEnd ℂ a * z) + a = z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [div_add' _ _ _ h1]; congr 1; ring
 have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) = (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [mul_div_assoc', add_div' _ _ _ h1]; congr 1; ring
 rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ z ha1]

lemma diskAut_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (dAut a) (ball 0 1) := by intro z₁ hz₁ z₂ hz₂ heq; rw [mb0] at hz₁ hz₂; have h := congr_arg (dAut (-a)) heq; rwa [diskAut_inv ha hz₁, diskAut_inv ha hz₂] at h

lemma diskAut_hasDerivAt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 HasDerivAt (dAut a) ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
 have hden := diskAut_den_ne_zero ha hz; have h1 : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
 have h2 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1
 refine (h1.div h2 hden).congr_deriv ?_
 have hca : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
 congr 1
 linear_combination -hca

lemma diskAut_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
 DOn (dAut a) (ball 0 1) :=
 fun _ hz ↦ (diskAut_hasDerivAt ha (mb0.mp hz)).differentiableAt.differentiableWithinAt

/-- **Homological Riemann Mapping Theorem**: If `U ⊆ ℂ` is open and connected with `Uᶜ` connected and unbounded, and `z₀ ∈ U`, then there exist holomorphic biholomorphisms `ψ : U → ball 0 1` and `F : ball 0 1 → U` inverse to each other, with `ψ z₀ = 0`, `F 0 = z₀`, and positive real derivatives at `z₀` and `0`. - -/
theorem exists_riemann_map {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 ∃ (ψ F : ℂ → ℂ),
  DOn ψ U ∧ MapsTo ψ U (ball 0 1) ∧ InjOn ψ U ∧
  ψ z₀ = 0 ∧ 0 < (deriv ψ z₀).re ∧ (deriv ψ z₀).im = 0 ∧
  DOn F (ball 0 1) ∧ MapsTo F (ball 0 1) U ∧ InjOn F (ball 0 1) ∧
  F 0 = z₀ ∧ 0 < (deriv F 0).re ∧ (deriv F 0).im = 0 ∧
  (∀ z ∈ U, F (ψ z) = z) ∧ (∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w) := by
 let ℱ : Set (ℂ → ℂ) := {f | DOn f U ∧ MapsTo f U (ball 0 1) ∧ InjOn f U ∧ f z₀ = 0}
 have hℱ_nonempty : ∃ φ₀ ∈ ℱ, deriv φ₀ z₀ ≠ 0 := by
  obtain ⟨a, ha⟩ := hUc.nonempty
  obtain ⟨s, hs_diff, hs_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   (f := fun z ↦ z - a) (dOnI.sub (dOnC a))
   fun z hz h0 ↦ ha (sez.mp h0 ▸ hz)
  have h8 : InjOn s U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hs_sq z₁ hz₁; have h2 := hs_sq z₂ hz₂; rw [heq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
  have h11 : IsOpen (s '' U) := (open_image_and_invFunOn_differentiableOn hU hs_diff h8).1; obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp h11 (s z₀) ⟨z₀, hz₀, rfl⟩
  have hdisj : ∀ z ∈ U, δ ≤ ‖s z + s z₀‖ := by
   intro z hz; by_contra hlt; push Not at hlt
   have hmem : -s z ∈ ball (s z₀) δ := by
    rw [mem_ball_iff_norm]
    have heq : -s z - s z₀ = -(s z + s z₀) := by ring
    rw [heq, norm_neg]; exact hlt
   obtain ⟨w, hw, hsw⟩ := hδ_sub hmem
   have h9 : w = z := by have h1 := hs_sq w hw; have h2 := hs_sq z hz; rw [hsw, neg_sq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
   rw [h9] at hsw
   have hsz0 : s z = 0 := by
    have : (2 : ℂ) * s z = 0 := by linear_combination hsw
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
   have hza : z - a = 0 := by rw [← hs_sq z hz, hsz0, zero_pow two_ne_zero]
   exact ha (sez.mp hza ▸ hz)
  let h : ℂ → ℂ := fun z ↦ ((δ / 2 : ℝ) : ℂ) / (s z + s z₀)
  have hh_diff : DOn h U :=
   (dOnC _).div (hs_diff.add (dOnC _)) fun z hz h0 ↦ by
    have := hdisj z hz; rw [h0, norm_zero] at this; linarith
  have h3 : MapsTo h U (ball 0 1) := by intro z hz; rw [mb0, norm_div, nR, aop (half_pos hδ)]; rw [div_lt_one (lt_of_lt_of_le hδ (hdisj z hz))]; linarith [hdisj z hz]
  have hh_inj : InjOn h U := by
   intro z₁ hz₁ z₂ hz₂ heq
   have hne1 : s z₁ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₁ hz₁; rw [h0, norm_zero] at this; linarith
   have hne2 : s z₂ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₂ hz₂; rw [h0, norm_zero] at this; linarith
   have hδc : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hδ).ne'
   have hinv := mul_left_cancel₀ hδc (by simpa [h, div_eq_mul_inv] using heq); exact h8 hz₁ hz₂ hinv
  let b := h z₀; have hb : ‖b‖ < 1 := mb0.mp (h3 hz₀); let φ₀ := dAut b ∘ h; have hφ₀_diff : DOn φ₀ U := (diskAut_differentiableOn hb).comp hh_diff h3
  have hφ₀_maps : MapsTo φ₀ U (ball 0 1) := (diskAut_mapsTo hb).comp h3; have hφ₀_inj : InjOn φ₀ U := (diskAut_injOn hb).comp hh_inj h3
  have hφ₀_0 : φ₀ z₀ = 0 := by simp [φ₀, dAut, b]
  exact ⟨φ₀, ⟨hφ₀_diff, hφ₀_maps, hφ₀_inj, hφ₀_0⟩, deriv_ne_zero_of_injOn hU hφ₀_diff hφ₀_inj hz₀⟩
 let S_set : Set ℝ := (fun f ↦ ‖deriv f z₀‖) '' ℱ
 have hS_ne : S_set.Nonempty := by obtain ⟨φ₀, hφ₀, _⟩ := hℱ_nonempty; exact ⟨‖deriv φ₀ z₀‖, φ₀, hφ₀, rfl⟩
 obtain ⟨r₀, hr₀, hcb₀⟩ := Metric.isOpen_iff.mp hU z₀ hz₀; have hcb_sub : closedBall z₀ (r₀ / 2) ⊆ U := (csb (half_lt_self hr₀)).trans hcb₀
 have hS_bdd : BddAbove S_set := by
  refine ⟨1 / (r₀ / 2), ?_⟩
  rintro _ ⟨f, ⟨hf_diff, hf_maps, _, _⟩, rfl⟩; dsimp only
  rw [← cderiv_eq_deriv hU hf_diff (half_pos hr₀) hcb_sub]; exact norm_cderiv_le (half_pos hr₀) fun w hw ↦ (mb0.mp (hf_maps (hcb_sub (sphere_subset_closedBall hw)))).le
 let S : ℝ := sSup S_set
 have hS_pos : 0 < S := by obtain ⟨φ₀, hφ₀, hne⟩ := hℱ_nonempty; exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (le_csSup hS_bdd ⟨φ₀, hφ₀, rfl⟩)
 have hseq : ∀ n : ℕ, ∃ f ∈ ℱ, S - 1 / ((n + 1 : ℕ) : ℝ) < ‖deriv f z₀‖ := by
  intro n
  have hlt : S - 1 / ((n + 1 : ℕ) : ℝ) < S := by
   have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
   linarith
  obtain ⟨x, ⟨f, hf, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact ⟨f, hf, hx⟩
 choose fn hfn_mem hfn_gt using hseq
 obtain ⟨φ, ψ₀, hφ_mono, hψ₀_tend⟩ := montel_subseq hU zle1
  (fun n ↦ (hfn_mem n).1) (fun n z hz ↦ (mb0.mp ((hfn_mem n).2.1 hz)).le)
 have hψ₀_diff : DOn ψ₀ U := hψ₀_tend.differentiableOn (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU
 have hψ₀_0 : ψ₀ z₀ = 0 := by
  have ht : Tendsto (fun n ↦ fn (φ n) z₀) atTop (𝓝 (ψ₀ z₀)) := hψ₀_tend.tendsto_at hz₀
  have hconst0 : (fun n ↦ fn (φ n) z₀) = fun _ ↦ (0 : ℂ) := by ext n; exact (hfn_mem (φ n)).2.2.2
  rw [hconst0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
 have hψ₀_deriv_norm : ‖deriv ψ₀ z₀‖ = S := by
  have ht_d := (hψ₀_tend.deriv (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU).tendsto_at hz₀
  have h10 : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 ‖deriv ψ₀ z₀‖) := continuous_norm.continuousAt.tendsto.comp ht_d
  have ht_S : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 S) := by
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ S - 1 / ((n + 1 : ℕ) : ℝ))
    (h := fun _ ↦ S) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ le_csSup hS_bdd ⟨fn (φ n), hfn_mem (φ n), rfl⟩)
   · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
     simpa using tendsto_const_nhds.sub h0
   · have h1 : (n + 1 : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by
      have := hφ_mono.id_le n; exact_mod_cast Nat.succ_le_succ this
     have h2 : 1 / ((φ n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
     linarith [hfn_gt (φ n)]
  exact tendsto_nhds_unique h10 ht_S
 have hψ₀_inj : InjOn ψ₀ U := by
  rcases hurwitz_injOn_or_const hU hUconn (fun n ↦ (hfn_mem (φ n)).1)
   (fun n ↦ (hfn_mem (φ n)).2.2.1) hψ₀_tend with hinj | ⟨c, hc⟩
  · exact hinj
  · exfalso
    have hd0 : deriv ψ₀ z₀ = 0 := by have hev : ψ₀ =ᶠ[𝓝 z₀] fun _ ↦ c := Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) hc; rw [hev.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hψ₀_deriv_norm; linarith
 have hψ₀_maps : MapsTo ψ₀ U (ball 0 1) := by
  have hcb : ∀ z ∈ U, ‖ψ₀ z‖ ≤ 1 := by
   intro z hz
   exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hψ₀_tend.tendsto_at hz))
    (Eventually.of_forall fun n ↦ (mb0.mp ((hfn_mem (φ n)).2.1 hz)).le)
  have h6 : IsOpen (ψ₀ '' U) := (open_image_and_invFunOn_differentiableOn hU hψ₀_diff hψ₀_inj).1; intro z hz
  have hsub : ψ₀ '' U ⊆ closedBall (0 : ℂ) 1 := by rintro _ ⟨w, hw, rfl⟩; exact mcb0.mpr (hcb w hw)
  have hint : ψ₀ z ∈ interior (closedBall (0 : ℂ) 1) := interior_maximal hsub h6 ⟨z, hz, rfl⟩; rw [interior_closedBall (0 : ℂ) one_ne_zero] at hint; exact hint
 have hψ₀_surj : ψ₀ '' U = ball (0 : ℂ) 1 := by
  refine Subset.antisymm hψ₀_maps.image_subset ?_
  intro α hα; by_contra hα_notmem; have hα_lt : ‖α‖ < 1 := mb0.mp hα; have hα_ne : α ≠ 0 := fun h0 ↦ hα_notmem ⟨z₀, hz₀, by rw [hψ₀_0, h0]⟩
  have hTαψ_ne : ∀ z ∈ U, dAut α (ψ₀ z) ≠ 0 := by
   intro z hz h0
   have h1 : ψ₀ z = α := by have hden := diskAut_den_ne_zero hα_lt (mb0.mp (hψ₀_maps hz)); exact sez.mp ((div_eq_zero_iff.mp h0).resolve_right hden)
   exact hα_notmem ⟨z, hz, h1⟩
  obtain ⟨g, hg_diff, hg_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   ((diskAut_differentiableOn hα_lt).comp hψ₀_diff hψ₀_maps) hTαψ_ne
  have h4 : MapsTo g U (ball 0 1) := by
   intro z hz; rw [mb0]
   have hsq : ‖g z‖ ^ 2 < 1 := by rw [← norm_pow, hg_sq z hz]; exact mb0.mp (diskAut_mapsTo hα_lt (hψ₀_maps hz))
   nlinarith [nnn (g z)]
  have hg_inj : InjOn g U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hg_sq z₁ hz₁; have h2 := hg_sq z₂ hz₂; rw [heq] at h1; exact hψ₀_inj hz₁ hz₂ (diskAut_injOn hα_lt (hψ₀_maps hz₁) (hψ₀_maps hz₂) (h1.symm.trans h2))
  let β : ℂ := g z₀; have hβ_lt : ‖β‖ < 1 := mb0.mp (h4 hz₀)
  have hβ_sq : β ^ 2 = -α := by have h := hg_sq z₀ hz₀; simp [dAut, hψ₀_0] at h; exact h
  have hβ_ne : β ≠ 0 := fun h0 ↦ hα_ne (by rw [h0, zero_pow two_ne_zero] at hβ_sq; exact neg_eq_zero.mp hβ_sq.symm); have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne; let ψ₁ : ℂ → ℂ := dAut β ∘ g
  have hψ₁_mem : ψ₁ ∈ ℱ :=
   ⟨(diskAut_differentiableOn hβ_lt).comp hg_diff h4, (diskAut_mapsTo hβ_lt).comp h4, (diskAut_injOn hβ_lt).comp hg_inj h4,
    by simp [ψ₁, dAut, β]⟩
  have h7 : 2 * β * deriv g z₀ = (1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀ := by
   have h1 : HasDerivAt (fun z ↦ g z ^ 2) (2 * β * deriv g z₀) z₀ := by have hg' := (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt; simpa [β, pow_one] using hg'.fun_pow 2
   have h2 : HasDerivAt (dAut α ∘ ψ₀) ((1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀) z₀ := by
    have hT' := diskAut_hasDerivAt hα_lt (show ‖ψ₀ z₀‖ < 1 by rw [hψ₀_0, norm_zero]; exact zlt1); simp only [hψ₀_0, mul_zero, sub_zero, one_pow, div_one] at hT'
    rw [← hψ₀_0] at hT'; exact hT'.comp z₀ (hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) fun z hz ↦ hg_sq z hz))
  have hderiv_ψ₁ : deriv ψ₁ z₀ = ((1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹) * deriv g z₀ := by
   have hT' := diskAut_hasDerivAt hβ_lt hβ_lt
   have h12 : 1 - starRingEnd ℂ β * β = 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
   rw [h12] at hT'
   have hne1 : 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast (show (1 : ℝ) - ‖β‖ ^ 2 ≠ 0 by nlinarith)
   have h13 : (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) / (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) ^ 2 = (1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by field_simp [hne1]
   have hcomp := (hT'.congr_deriv h13).comp z₀
    (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact hcomp.deriv
  have hα_norm : ‖α‖ = ‖β‖ ^ 2 := by have h := congr_arg norm hβ_sq; simpa [norm_pow, norm_neg] using h.symm
  have hnorm_ψ₁ : ‖deriv ψ₁ z₀‖ = ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * S := by
   have h1 : 2 * ‖β‖ * ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S := by
    have hn := congr_arg norm h7; simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hψ₀_deriv_norm] at hn
    rw [← ofReal_one, ← ofReal_sub, nR,
     aop (by nlinarith [nnn α]), hα_norm] at hn
    have : (‖β‖ ^ 2) ^ 2 = ‖β‖ ^ 4 := by ring
    rwa [this] at hn
   have h2 : ‖deriv ψ₁ z₀‖ = (1 - ‖β‖ ^ 2)⁻¹ * ‖deriv g z₀‖ := by
    rw [hderiv_ψ₁, norm_mul, norm_inv, ← ofReal_one, ← ofReal_sub,
     nR, aop (by nlinarith)]
   have h1mb : 1 - ‖β‖ ^ 2 ≠ 0 := by nlinarith
   have h2b : 2 * ‖β‖ ≠ 0 := by positivity
   have hdg : ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S / (2 * ‖β‖) := eq_div_of_mul_eq h2b (by linarith); rw [h2, hdg]; field_simp [h1mb, h2b]; ring
  have hleS : ‖deriv ψ₁ z₀‖ ≤ S := le_csSup hS_bdd ⟨ψ₁, hψ₁_mem, rfl⟩; rw [hnorm_ψ₁] at hleS
  have hgt1 : 1 < (1 + ‖β‖ ^ 2) / (2 * ‖β‖) := by rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hβ_lt.ne)]
  nlinarith
 have hd₀_ne : deriv ψ₀ z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hψ₀_deriv_norm; linarith
 let u : ℂ := ((‖deriv ψ₀ z₀‖ : ℝ) : ℂ) / deriv ψ₀ z₀
 have hu_norm : ‖u‖ = 1 := by rw [norm_div, nR, aop (norm_pos_iff.mpr hd₀_ne), div_self (norm_pos_iff.mpr hd₀_ne).ne']
 have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
 let ψ : ℂ → ℂ := fun z ↦ u * ψ₀ z; have hψ_diff : DOn ψ U := (dOnC u).mul hψ₀_diff
 have hψ_maps : MapsTo ψ U (ball 0 1) := fun z hz ↦ by
  rw [mb0, norm_mul, hu_norm, one_mul]; exact mb0.mp (hψ₀_maps hz)
 have hψ_inj : InjOn ψ U := fun z₁ hz₁ z₂ hz₂ h ↦ hψ₀_inj hz₁ hz₂ (mul_left_cancel₀ hu_ne h)
 have hψ_0 : ψ z₀ = 0 := by simp [ψ, hψ₀_0]
 have hψ_deriv : deriv ψ z₀ = (S : ℂ) := by have hd := ((hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.const_mul u).deriv; dsimp only [ψ]; rw [hd]; dsimp only [u]; rw [div_mul_cancel₀ _ hd₀_ne, hψ₀_deriv_norm]
 have hψ_surj : ψ '' U = ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hψ_maps hz
  · intro hw
    have hw' : u⁻¹ * w ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_mul, norm_inv, hu_norm, inv_one, one_mul]; exact mb0.mp hw
    rw [← hψ₀_surj] at hw'; obtain ⟨z, hz, hzw⟩ := hw'; exact ⟨z, hz, by dsimp only [ψ]; rw [hzw, mul_inv_cancel_left₀ hu_ne]⟩
 let F : ℂ → ℂ := Function.invFunOn ψ U; obtain ⟨_, hF_diff_img, hF_deriv_img⟩ := open_image_and_invFunOn_differentiableOn hU hψ_diff hψ_inj
 rw [hψ_surj] at hF_diff_img; have hFψ : ∀ z ∈ U, F (ψ z) = z := fun z hz ↦ hψ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
 have hψF : ∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_eq hw
 have hF_maps : MapsTo F (ball 0 1) U := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_mem hw
 have hF_inj : InjOn F (ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
  have h := congr_arg ψ heq; rwa [hψF w₁ hw₁, hψF w₂ hw₂] at h
 have hF_0 : F 0 = z₀ := by rw [← hψ_0, hFψ z₀ hz₀]
 have h5 : deriv F 0 = ((S⁻¹ : ℝ) : ℂ) := by have h := hF_deriv_img z₀ hz₀; rw [hψ_0, hψ_deriv] at h; simpa using h
 refine ⟨ψ, F, hψ_diff, hψ_maps, hψ_inj, hψ_0,
  by rw [hψ_deriv, ofReal_re]; exact hS_pos,
  by rw [hψ_deriv, ofReal_im],
  hF_diff_img, hF_maps, hF_inj, hF_0,
  by rw [h5, ofReal_re]; exact inv_pos.mpr hS_pos,
  by rw [h5, ofReal_im],
  hFψ, hψF⟩

def ClassS (g : ℂ → ℂ) : Prop := DOn g (ball 0 1) ∧ InjOn g (ball 0 1) ∧ g 0 = 0 ∧ deriv g 0 = 1

lemma isPValent_one_props {f : ℂ → ℂ} (hp : GoodmanConjecture.IsPValent f 1)
 (hn : GoodmanConjecture.IsNormalized f) :
 DOn f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 := by
 have hdiff : DOn f (ball 0 1) := hp.analyticOn.differentiableOn
 have hinj : InjOn f (ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq; by_contra hne
  have hsub : ({z₁, z₂} : Set ℂ) ⊆ {z ∈ ball (0 : ℂ) 1 | f z = f z₁} := by
   intro z hz; rcases hz with rfl | rfl
   · exact ⟨hz₁, rfl⟩
   · exact ⟨hz₂, heq.symm⟩
  have hle := (Set.encard_le_encard hsub).trans (hp.atMost (f z₁)); rw [Set.encard_pair hne] at hle; norm_num at hle
 exact ⟨hdiff, hinj, hn.map_zero, deriv_ne_zero_of_injOn iob hdiff hinj (mbs zlt1)⟩

lemma iteratedDeriv_comp_const_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hc : c ≠ 0)
 (hf : DOn f (ball 0 R)) (n : ℕ) :
 ∀ z ∈ ball (0 : ℂ) (R / ‖c‖),
  iteratedDeriv n (fun w ↦ f (c * w)) z = c ^ n * iteratedDeriv n f (c * z) := by
 have h1 : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) (ball 0 R) := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf.analyticOnNhd iob
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
 induction n with
 | zero => intro z _; simp [iteratedDeriv_zero]
 | succ n ih =>
  intro z hz; have hopen : IsOpen (ball (0 : ℂ) (R / ‖c‖)) := iob
  have hev : iteratedDeriv n (fun w ↦ f (c * w)) =ᶠ[𝓝 z] fun w ↦ c ^ n * iteratedDeriv n f (c * w) := Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) ih; rw [iteratedDeriv_succ, hev.deriv_eq]
  have hcz : c * z ∈ ball (0 : ℂ) R := by
   rw [mb0] at hz ⊢; rw [norm_mul]; have h2 : 0 < ‖c‖ := norm_pos_iff.mpr hc
   calc ‖c‖ * ‖z‖ < ‖c‖ * (R / ‖c‖) := mul_lt_mul_of_pos_left hz h2
     _ = R := mul_div_cancel₀ R h2.ne'
  have hdn : DifferentiableAt ℂ (iteratedDeriv n f) (c * z) := (h1 n (c * z) hcz).differentiableAt
  have hd : HasDerivAt (fun w ↦ c ^ n * iteratedDeriv n f (c * w))
   (c ^ n * (deriv (iteratedDeriv n f) (c * z) * c)) z := by
   have hmul : HasDerivAt (fun w ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
   exact (hdn.hasDerivAt.comp z hmul).const_mul (c ^ n)
  rw [hd.deriv, iteratedDeriv_succ, pow_succ]; ring

lemma tcoeff_dilation {f : ℂ → ℂ} {r : ℝ} {c : ℂ} (hr0 : 0 < r)
 (hf : DOn f (ball 0 1)) (n : ℕ) :
 tc (fun z ↦ f ((r : ℂ) * z) / c) n = ((r : ℂ) ^ n / c) * tc f n := by
 have hr_ne : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr0.ne'
 have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / ‖(r : ℂ)‖) := by rw [mb0, norm_zero, nR, aop hr0]; positivity
 have hfun : (fun z ↦ f ((r : ℂ) * z) / c) = fun z ↦ c⁻¹ * f ((r : ℂ) * z) := by ext z; rw [div_eq_inv_mul]
 rw [hfun, tcoeff_const_mul, tcoeff_def, iteratedDeriv_comp_const_mul hr_ne hf n 0 h0mem, mul_zero, tcoeff_def]; ring

lemma dilation_isClassS {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
 (hf_diff : DOn f (ball 0 1)) (hf_inj : InjOn f (ball 0 1))
 (hf0 : f 0 = 0) (hf'0 : deriv f 0 ≠ 0) :
 let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z) / ((r : ℂ) * deriv f 0)
 DOn g (ball 0 (1 / r)) ∧ InjOn g (ball 0 (1 / r)) ∧
  ClassS g ∧ ∀ n, tc g n = ((r : ℂ) ^ n / ((r : ℂ) * deriv f 0)) * tc f n := by
 intro g; have h3 : ((r : ℂ) * deriv f 0) ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hf'0
 have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 (1 / r)) (ball 0 1) := by
  intro z hz; rw [mb0] at hz ⊢; rw [norm_mul, nR, aop hr0]
  calc r * ‖z‖ < r * (1 / r) := mul_lt_mul_of_pos_left hz hr0
    _ = 1 := mul_one_div_cancel hr0.ne'
 have hg_diff : DOn g (ball 0 (1 / r)) := (hf_diff.comp ((dOnC _).mul dOnI) hmaps).div_const _
 have hg_inj : InjOn g (ball 0 (1 / r)) := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := (div_left_inj' h3).mp heq; have h2 := hf_inj (hmaps hz₁) (hmaps hz₂) h1; exact mul_left_cancel₀ (by exact_mod_cast hr0.ne') h2
 have hg0 : g 0 = 0 := by simp [g, hf0]
 have hg'0 : deriv g 0 = 1 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ f ((r : ℂ) * z)) (deriv f 0 * (r : ℂ)) 0 := by
   have hm : HasDerivAt (fun z : ℂ ↦ (r : ℂ) * z) (r : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
   have hf0d : HasDerivAt f (deriv f 0) ((r : ℂ) * 0) := by rw [mul_zero]; exact (hf_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
   exact hf0d.comp 0 hm
  have h2 : HasDerivAt g ((deriv f 0 * (r : ℂ)) / ((r : ℂ) * deriv f 0)) 0 := h1.div_const _; rw [h2.deriv, mul_comm, div_self h3]
 have hsub : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / r) :=
  bsb (by rw [le_div_iff₀ hr0]; linarith)
 exact ⟨hg_diff, hg_inj, ⟨hg_diff.mono hsub, hg_inj.mono hsub, hg0, hg'0⟩, fun n ↦ tcoeff_dilation hr0 hf_diff n⟩

lemma isConnected_norm_mem {J : Set ℝ} (hJ_ne : J.Nonempty) (hJ_conv : Convex ℝ J)
 (hJ_pos : ∀ x ∈ J, 0 < x) :
 IsConnected {z : ℂ | ‖z‖ ∈ J} := by
 obtain ⟨r₀, hr₀⟩ := hJ_ne; have hr₀_pos : 0 < r₀ := hJ_pos r₀ hr₀
 have hmem₀ : (r₀ : ℂ) ∈ {z : ℂ | ‖z‖ ∈ J} := by simp only [mem_ofPred_eq, nR, aop hr₀_pos]; exact hr₀
 refine IsPathConnected.isConnected ⟨(r₀ : ℂ), hmem₀, fun z hz ↦ ?_⟩
 refine ⟨{
  toFun := fun t ↦ (((1 - (t : ℝ)) * r₀ + (t : ℝ) * ‖z‖ : ℝ) : ℂ) * exp (((t : ℝ) * Complex.arg z : ℝ) * I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact Complex.norm_mul_exp_arg_mul_I z
 }, fun t ↦ ?_⟩
 simp only [mem_ofPred_eq, Path.coe_mk_mk, norm_mul, neom, mul_one, nR]
 have hcomb_mem : (1 - (t : ℝ)) * r₀ + (t : ℝ) * ‖z‖ ∈ J := by have h0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2; have h1 : 0 ≤ (t : ℝ) := t.2.1; simpa [smul_eq_mul] using hJ_conv hr₀ hz h0 h1 (by ring)
 rw [aop (hJ_pos _ hcomb_mem)]; exact hcomb_mem

lemma isConnected_closedBall_diff_zero {ρ : ℝ} (hρ : 0 < ρ) :
 IsConnected (closedBall (0 : ℂ) ρ \ {0}) := by
 have heq : closedBall (0 : ℂ) ρ \ {0} = {z : ℂ | ‖z‖ ∈ Set.Ioc (0 : ℝ) ρ} := by
  ext z
  simp [Set.mem_Ioc, norm_pos_iff, and_comm]
 rw [heq]; exact isConnected_norm_mem ⟨ρ, hρ, le_rfl⟩ (convex_Ioc 0 ρ) fun _ hx ↦ hx.1

lemma isConnected_compl_ball_one : IsConnected (ball (0 : ℂ) 1)ᶜ := by
 have heq : (ball (0 : ℂ) 1)ᶜ = {z : ℂ | ‖z‖ ∈ Ici (1 : ℝ)} := by
  ext z
  simp
 rw [heq]; exact isConnected_norm_mem ⟨(1 : ℝ), Set.mem_Ici.mpr le_rfl⟩ (convex_Ici 1) fun _ hx ↦ lt_of_lt_of_le zlt1 hx

lemma isConnected_annulus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
 IsConnected (ball (0 : ℂ) 1 \ closedBall 0 ρ) := by
 have heq : ball (0 : ℂ) 1 \ closedBall 0 ρ = {z : ℂ | ‖z‖ ∈ Ioo ρ 1} := by
  ext z
  simp [Set.mem_Ioo, not_le, and_comm]
 rw [heq]
 exact isConnected_norm_mem ⟨(ρ + 1) / 2, by linarith, by linarith⟩ (convex_Ioo ρ 1)
  fun _ hx ↦ lt_trans hρ0 hx.1

noncomputable def mCLM (c : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ

lemma det_mulLeftCLM_real (c : ℂ) : (mCLM c).det = ‖c‖ ^ 2 := by
 rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]; simp [mCLM, LinearMap.toMatrix_apply, Complex.sq_norm, normSq_apply]

lemma hasFDerivWithinAt_mulLeftCLM_real {f : ℂ → ℂ} {c z : ℂ} {s : Set ℂ}
 (hf : HasDerivAt f c z) : HasFDerivWithinAt f (mCLM c) s z :=
 (hf.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- **Non-Sharp Area Bound**: Every `g` in class `S` satisfies `‖tc g 2‖ ≤ 5`. -/
theorem norm_tcoeff_two_le_five {g : ℂ → ℂ} (hg : ClassS g) : ‖tc g 2‖ ≤ 5 := by
 rcases hg with ⟨hg_diff, hg_inj, hg0, hg'0⟩; have hd_diff : DOn (dslope g 0) (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hg_diff
 have h55 : ∀ z ∈ ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hg'0]
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg0, sub_zero]; exact div_ne_zero (fun h0 ↦ hz0 (hg_inj hz (mbs zlt1) (h0.trans hg0.symm))) hz0
 have h25 : ¬Bornology.IsBounded (ball (0 : ℂ) 1)ᶜ := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ); let w : ℂ := ((max 1 (R + 1) : ℝ) : ℂ); have h28 : (0 : ℝ) < max (1 : ℝ) (R + 1) := lt_of_lt_of_le zlt1 (lml 1 (R + 1))
  have hw_not : w ∈ (ball (0 : ℂ) 1)ᶜ := by simp only [mem_compl_iff, mb0, w, nR, not_lt, aop h28]; exact lml _ _
  have hw_le := mcb0.mp (hR hw_not); simp only [w, nR, aop h28] at hw_le; linarith [lmr (1 : ℝ) (R + 1)]
 have h16 : IsConnected (ball (0 : ℂ) 1) := ⟨⟨0, mbs zlt1⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
 obtain ⟨s₀, hs₀_diff, hs₀_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded
  iob h16 isConnected_compl_ball_one h25 hd_diff h55
 have hs₀_0_sq : s₀ 0 ^ 2 = 1 := by rw [hs₀_sq 0 (mbs zlt1), dslope_same, hg'0]
 have hs₀_0_ne : s₀ 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs₀_0_sq; exact zero_ne_one hs₀_0_sq
 let s : ℂ → ℂ := fun z ↦ (s₀ 0)⁻¹ * s₀ z; have hs_diff : DOn s (ball 0 1) := (dOnC _).mul hs₀_diff
 have hs_sq : ∀ z ∈ ball (0 : ℂ) 1, s z ^ 2 = dslope g 0 z := fun z hz ↦ by
  dsimp only [s]; rw [mul_pow, inv_pow, hs₀_0_sq, inv_one, one_mul, hs₀_sq z hz]
 have hs0 : s 0 = 1 := by simp [s, inv_mul_cancel₀ hs₀_0_ne]
 have h47 : ∀ z ∈ ball (0 : ℂ) 1, s z ≠ 0 := fun z hz h0 ↦
  h55 z hz (by rw [← hs_sq z hz, h0, zero_pow two_ne_zero])
 let u : ℂ → ℂ := fun z ↦ (s z)⁻¹; have hu_diff : DOn u (ball 0 1) := hs_diff.inv h47
 have hu0 : u 0 = 1 := by simp [u, hs0]
 let b₁ : ℂ := deriv u 0
 have hb₁_eq : b₁ = -(1 / 2 : ℂ) * tc g 2 := by
  have hds0 : 2 * deriv s 0 = deriv (dslope g 0) 0 := by
   have h1 : HasDerivAt (fun z ↦ s z ^ 2) (2 * deriv s 0) 0 := by have hsd := (hs_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt; simpa [hs0, pow_one] using hsd.fun_pow 2
   have h2 : HasDerivAt (dslope g 0) (deriv (dslope g 0) 0) 0 := (hd_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
   exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun z hz ↦ hs_sq z hz))
  have hdu0 : deriv u 0 = -deriv s 0 := by have hsd := (hs_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt; have hinv := hsd.fun_inv (by rw [hs0]; exact one_ne_zero); simpa [u, hs0] using hinv.deriv
  have hdg2 : deriv (dslope g 0) 0 = tc g 2 := by
   have hgz : g =ᶠ[𝓝 0] fun z ↦ z * dslope g 0 z :=
    Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun z _ ↦ by
     by_cases hz : z = 0
     · subst hz; simp [hg0]
     · simp [dslope_of_ne _ hz, slope_def_field, hg0, mul_div_cancel₀ _ hz]
   rw [tcoeff_congr hgz, tcoeff_id_mul (R := 1) zlt1 hd_diff 1, tcoeff_def]; simp [iteratedDeriv_one]
  dsimp only [b₁]; rw [hdu0]; linear_combination -(1 / 2 : ℂ) * hds0 - (1 / 2 : ℂ) * hdg2
 let u₁ : ℂ → ℂ := dslope u 0; have hu₁_diff : DOn u₁ (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hu_diff; have hu₁_0 : u₁ 0 = b₁ := dslope_same u 0; let v : ℂ → ℂ := dslope u₁ 0
 have h11 : DOn v (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hu₁_diff
 have h17 : ∀ z : ℂ, u z = 1 + b₁ * z + z ^ 2 * v z := by
  intro z
  have h1 : z * u₁ z = u z - 1 := by have := sub_smul_dslope u 0 z; simpa [u₁, hu0, smul_eq_mul] using this
  have h2 : z * v z = u₁ z - b₁ := by have := sub_smul_dslope u₁ 0 z; simpa [v, hu₁_0, smul_eq_mul] using this
  linear_combination -h1 - z * h2
 let h : ℂ → ℂ := fun ζ ↦ ζ⁻¹ * u (ζ ^ 2)
 have h9 : ∀ ζ : ℂ, ζ ≠ 0 → h ζ = ζ⁻¹ + b₁ * ζ + ζ ^ 3 * v (ζ ^ 2) := by intro ζ hζ; dsimp only [h]; rw [h17 (ζ ^ 2)]; field_simp [hζ]
 have hh_diff : DOn h (ball 0 1 \ {0}) := by
  intro ζ ⟨hζb, hζ0⟩
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; have hlt := mb0.mp hζb; nlinarith [nnn ζ]
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) ζ := differentiableAt_id.inv hζ0
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ u (w ^ 2)) ζ :=
   DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := u) ζ
    (hu_diff.differentiableAt (iob.mem_nhds hζ2)) (differentiableAt_id.fun_pow 2)
  exact (hd1.mul hd2).differentiableWithinAt
 have hh_inj : InjOn h (ball 0 1 \ {0}) := by
  intro ζ₁ ⟨hζ₁b, hζ₁0⟩ ζ₂ ⟨hζ₂b, hζ₂0⟩ heq
  have hζ₁2 : ζ₁ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ₁b, nnn ζ₁]
  have hζ₂2 : ζ₂ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ₂b, nnn ζ₂]
  have hmul : ζ₁ * s (ζ₁ ^ 2) = ζ₂ * s (ζ₂ ^ 2) := by dsimp only [h, u] at heq; rw [← mul_inv, ← mul_inv] at heq; exact inv_injective heq
  have h68 : g (ζ₁ ^ 2) = g (ζ₂ ^ 2) := by
   have hsq := congr_arg (fun w : ℂ ↦ w ^ 2) hmul; simp only [mul_pow, hs_sq _ hζ₁2, hs_sq _ hζ₂2] at hsq
   have heq1 : ζ₁ ^ 2 * dslope g 0 (ζ₁ ^ 2) = g (ζ₁ ^ 2) := by simpa [hg0, smul_eq_mul] using sub_smul_dslope g 0 (ζ₁ ^ 2)
   have heq2 : ζ₂ ^ 2 * dslope g 0 (ζ₂ ^ 2) = g (ζ₂ ^ 2) := by simpa [hg0, smul_eq_mul] using sub_smul_dslope g 0 (ζ₂ ^ 2)
   rwa [heq1, heq2] at hsq
  have h46 : ζ₁ ^ 2 = ζ₂ ^ 2 := hg_inj hζ₁2 hζ₂2 h68; rw [h46] at hmul; exact mul_right_cancel₀ (h47 _ hζ₂2) hmul
 let qtilde : ℂ → ℂ := fun ζ ↦ 3 * v (ζ ^ 2) + 2 * ζ ^ 2 * deriv v (ζ ^ 2)
 have h5 : DOn qtilde (ball 0 1) := by
  intro ζ hζ
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ, nnn ζ]
  have hvan := h11.analyticOnNhd iob (ζ ^ 2) hζ2
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 3 * v (w ^ 2)) ζ :=
   (differentiableAt_const _).mul
    (DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := v) ζ hvan.differentiableAt (differentiableAt_id.fun_pow 2))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w ^ 2 * deriv v (w ^ 2)) ζ :=
   ((differentiableAt_const _).mul (differentiableAt_id.fun_pow 2)).mul
    (DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := deriv v) ζ hvan.deriv.differentiableAt (differentiableAt_id.fun_pow 2))
  exact (hd1.add hd2).differentiableWithinAt
 have h23 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ζ * deriv h ζ = -ζ⁻¹ + b₁ * ζ + ζ ^ 3 * qtilde ζ := by
  intro ζ ⟨hζb, hζ0⟩; have hζ_ne : ζ ≠ 0 := hζ0
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζb, nnn ζ]
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := iob.sdiff isClosed_singleton; have hev : h =ᶠ[𝓝 ζ] fun w ↦ w⁻¹ + b₁ * w + w ^ 3 * v (w ^ 2) := Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hζb, hζ0⟩) fun w hw ↦ h9 w hw.2
  have h57 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ_ne
  have h56 : HasDerivAt (fun w : ℂ ↦ b₁ * w) b₁ ζ := by simpa using (hasDerivAt_id ζ).const_mul b₁
  have hvd : HasDerivAt v (deriv v (ζ ^ 2)) (ζ ^ 2) := (h11.differentiableAt (iob.mem_nhds hζ2)).hasDerivAt
  have h54 : HasDerivAt (fun w : ℂ ↦ v (w ^ 2)) (deriv v (ζ ^ 2) * (2 * ζ)) ζ := by
   have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * ζ) ζ := by simpa using (hasDerivAt_id ζ).fun_pow 2
   exact hvd.comp ζ hsq
  have h39 : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * ζ ^ 2) ζ := by simpa using (hasDerivAt_id ζ).fun_pow 3
  have hd_rem := h39.fun_mul h54; have h58 := (h57.fun_add h56).fun_add hd_rem; rw [hev.deriv_eq, h58.deriv]; dsimp only [qtilde]; field_simp [hζ_ne]
 have h35 : ∀ r : ℝ, 1 / 2 < r → r < 1 → ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2 ≤ 2 * ‖b₁‖ := by
  intro r hr_half hr1
  have hr0 : 0 < r := by linarith
  have h31 : ContinuousOn (fun ζ ↦ v (ζ ^ 2)) (closedBall 0 r) := by
   refine h11.continuousOn.comp (continuous_pow 2).continuousOn fun ζ hζ ↦ ?_
   rw [mb0, norm_pow]; have hle : ‖ζ‖ ≤ r := mcb0.mp hζ; nlinarith [nnn ζ]
  obtain ⟨Cv, hCv_ge⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn h31; let C : ℝ := max Cv 0
  have hC_nn : 0 ≤ C := lmr _ _; have hCv : ∀ ζ ∈ closedBall (0 : ℂ) r, ‖v (ζ ^ 2)‖ ≤ C := fun ζ hζ ↦ (hCv_ge ζ hζ).trans (lml _ _)
  have h12 : ContinuousOn h (sphere 0 r) :=
   hh_diff.continuousOn.mono fun ζ hζ ↦
    ⟨mb0.mpr (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr1),
     ne_of_mem_sphere hζ hr0.ne'⟩
  obtain ⟨Kr, hKr_ge⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn h12; let K : ℝ := max Kr 0; have hK_nn : 0 ≤ K := lmr _ _
  have h18 : ∀ ε : ℝ, 0 < ε → ε < min (r / 2) (1 / (K + 1)) →
   ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) - r⁻¹ ^ 2 ≤
    2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6 := by
   intro ε hε0 hε_lt; have hεr : ε < r := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (by linarith))
   have hεK : K < ε⁻¹ := by
    have h1 : ε < 1 / (K + 1) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have h2 : K + 1 < ε⁻¹ := by rw [lt_inv_comm₀ (by positivity) hε0]; simpa [one_div] using h1
    linarith
   let M : ℝ := ε⁻¹ + ‖b₁‖ * ε + C * ε ^ 3
   have hM_pos : 0 < M := by positivity
   let A : Set ℂ := ball (0 : ℂ) r \ closedBall 0 ε
   have h10 : A ⊆ ball (0 : ℂ) 1 \ {0} := by intro ζ ⟨h1, h2⟩; refine ⟨mb0.mpr ((mb0.mp h1).trans hr1), fun h0 ↦ h2 ?_⟩; rw [h0, mcb0, norm_zero]; exact hε0.le
   have h20 : closure A ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro ζ hζ
    have hle : ‖ζ‖ ≤ r := by have hsub : closure A ⊆ closedBall (0 : ℂ) r := closure_minimal (sdiff_subset.trans bscb) isClosed_closedBall; exact mcb0.mp (hsub hζ)
    have hge : ε ≤ ‖ζ‖ := by
     by_contra hlt
     push Not at hlt
     have hdisj : Disjoint (ball (0 : ℂ) ε) A := disjoint_left.mpr fun w hw hA ↦ hA.2 (bscb hw); exact (mem_closure_iff_nhds.mp hζ (ball (0 : ℂ) ε) (iob.mem_nhds (mb0.mpr hlt))).not_disjoint hdisj
    exact ⟨mb0.mpr (lt_of_le_of_lt hle hr1),
     fun h0 ↦ by rw [h0, norm_zero] at hge; linarith⟩
   have h44 : DiffContOnCl ℂ h A := ⟨hh_diff.mono h10, hh_diff.continuousOn.mono h20⟩
   have h27 : ∀ ζ ∈ frontier A, ‖h ζ‖ ≤ M := by
    intro ζ hζ; have hcl : ζ ∈ closure A := hζ.1
    have hle : ‖ζ‖ ≤ r := by have hsub : closure A ⊆ closedBall (0 : ℂ) r := closure_minimal (sdiff_subset.trans bscb) isClosed_closedBall; exact mcb0.mp (hsub hcl)
    have hge : ε ≤ ‖ζ‖ := by
     by_contra hlt
     push Not at hlt
     have hdisj : Disjoint (ball (0 : ℂ) ε) A := disjoint_left.mpr fun w hw hA ↦ hA.2 (bscb hw); exact (mem_closure_iff_nhds.mp hcl (ball (0 : ℂ) ε) (iob.mem_nhds (mb0.mpr hlt))).not_disjoint hdisj
    have h42 : IsOpen A := iob.sdiff isClosed_closedBall
    have h64 : ζ ∉ A := by have h2 := hζ.2; rwa [h42.interior_eq] at h2
    have h61 : ‖ζ‖ = r ∨ ‖ζ‖ = ε := by
     by_cases hlt : ‖ζ‖ < r
     · right
       by_contra hne
       exact h64 ⟨mb0.mpr hlt, fun hm ↦ hne (le_antisymm (mcb0.mp hm) hge)⟩
     · exact Or.inl (le_antisymm hle (not_lt.mp hlt))
    rcases h61 with hnorm_r | hnorm_eps
    · have h1 : ‖h ζ‖ ≤ K := (hKr_ge ζ (mem_sphere_zero_iff_norm.mpr hnorm_r)).trans (lml Kr 0); dsimp only [M]
      have : 0 ≤ ‖b₁‖ * ε + C * ε ^ 3 := by positivity
      linarith
    · have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_eps; linarith
      rw [h9 ζ hζ0]; have hζcb : ζ ∈ closedBall (0 : ℂ) r := mcb0.mpr (by linarith)
      calc ‖ζ⁻¹ + b₁ * ζ + ζ ^ 3 * v (ζ ^ 2)‖
          ≤ ‖ζ⁻¹ + b₁ * ζ‖ + ‖ζ ^ 3 * v (ζ ^ 2)‖ := norm_add_le _ _
        _ ≤ ‖ζ⁻¹‖ + ‖b₁ * ζ‖ + ‖ζ ^ 3 * v (ζ ^ 2)‖ := by linarith [norm_add_le ζ⁻¹ (b₁ * ζ)]
        _ = ε⁻¹ + ‖b₁‖ * ε + ε ^ 3 * ‖v (ζ ^ 2)‖ := by
            rw [norm_inv, norm_mul, norm_mul, norm_pow, hnorm_eps]
        _ ≤ ε⁻¹ + ‖b₁‖ * ε + C * ε ^ 3 := by
            have := mll (hCv ζ hζcb) (pow_nonneg hε0.le 3)
            linarith
   have h63 : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
   have h43 : h '' A ⊆ closedBall (0 : ℂ) M := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact mcb0.mpr
     (Complex.norm_le_of_forall_mem_frontier_norm_le h63 h44 h27 (subset_closure hζ))
   let S_rect : Set (ℝ × ℝ) := Ioo (Real.log ε) (Real.log r) ×ˢ Ioo 0 (2 * π); let R_set : Set ℂ := measurableEquivRealProd.symm '' S_rect; let H : ℂ → ℂ := fun w ↦ h (exp w)
   have hR_open : IsOpen R_set := by
    have heq : R_set = ({w : ℂ | Real.log ε < w.re} ∩ {w : ℂ | w.re < Real.log r}) ∩
     ({w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < 2 * π}) := by
     ext w
     constructor
     · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
       exact ⟨⟨by simpa [measurableEquivRealProd_symm_apply] using hx1,
        by simpa [measurableEquivRealProd_symm_apply] using hx2⟩,
        ⟨by simpa [measurableEquivRealProd_symm_apply] using hy1,
         by simpa [measurableEquivRealProd_symm_apply] using hy2⟩⟩
     · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; refine ⟨(w.re, w.im), ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
    rw [heq]
    exact ((isOpen_lt continuous_const continuous_re).inter
     (isOpen_lt continuous_re continuous_const)).inter
     ((isOpen_lt continuous_const continuous_im).inter
     (isOpen_lt continuous_im continuous_const))
   have h3 : MapsTo exp R_set A := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, _⟩, rfl⟩
    have hnorm : ‖exp (measurableEquivRealProd.symm (x, y))‖ = Real.exp x := by rw [norm_exp, measurableEquivRealProd_symm_apply]
    refine ⟨mb0.mpr ?_, fun hm ↦ ?_⟩
    · rw [hnorm]; exact (Real.exp_lt_exp.mpr hx2).trans_eq (Real.exp_log hr0)
    · have hle := mcb0.mp hm; rw [hnorm] at hle; have hgt : ε < Real.exp x := (Real.exp_log hε0).symm.trans_lt (Real.exp_lt_exp.mpr hx1); linarith
   have h62 : InjOn H R_set := by
    intro w₁ hw₁ w₂ hw₂ heq; have hexp_eq : exp w₁ = exp w₂ := hh_inj (h10 (h3 hw₁)) (h10 (h3 hw₂)) heq; obtain ⟨⟨x₁, y₁⟩, ⟨_, hy₁⟩, rfl⟩ := hw₁; obtain ⟨⟨x₂, y₂⟩, ⟨_, hy₂⟩, rfl⟩ := hw₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq; have hre := congr_arg Complex.re hk; have him := congr_arg Complex.im hk
    simp only [measurableEquivRealProd_symm_apply, add_re, add_im, mul_re, mul_im, Complex.intCast_re, Complex.intCast_im,
     show (2 * π * I : ℂ).re = 0 by simp, show (2 * π * I : ℂ).im = 2 * π by simp,
     mul_zero, sub_zero, add_zero, zero_mul] at hre him
    have hk0 : k = 0 := by
     have h1 : -2 * π < (k : ℝ) * (2 * π) := by linarith [hy₁.1, hy₂.2]
     have h2 : (k : ℝ) * (2 * π) < 2 * π := by linarith [hy₁.2, hy₂.1]
     have h2pi := Real.two_pi_pos
     have h66 : (-1 : ℝ) < (k : ℝ) := by nlinarith
     have h65 : (k : ℝ) < 1 := by nlinarith
     have hk1 : (-1 : ℤ) < k := by exact_mod_cast h66
     have hk2 : k < 1 := by exact_mod_cast h65
     omega
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him; rw [hre, him]
   have h26 : ∀ w ∈ R_set, HasDerivAt H (deriv h (exp w) * exp w) w := by
    intro w hw; have h51 : IsOpen (ball (0 : ℂ) 1 \ {0}) := iob.sdiff isClosed_singleton; have hhd := (hh_diff.differentiableAt (h51.mem_nhds (h10 (h3 hw)))).hasDerivAt; exact hhd.comp w (hasDerivAt_exp w)
   have h30 : volume (H '' R_set) = ∫⁻ w in R_set, ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2) ∂volume := by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
     hR_open.measurableSet
     (fun w hw ↦ hasFDerivWithinAt_mulLeftCLM_real (h26 w hw))
     h62 (fun _ ↦ 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at h; rw [h]; refine MeasureTheory.setLIntegral_congr_fun hR_open.measurableSet fun w _ ↦ ?_; rw [det_mulLeftCLM_real, aonn (sq_nonneg _)]
   have h29 : volume (H '' R_set) ≤ ENNReal.ofReal M ^ 2 * ↑NNReal.pi := by
    have hsub : H '' R_set ⊆ closedBall (0 : ℂ) M := by rintro _ ⟨w, hw, rfl⟩; exact h43 ⟨exp w, h3 hw, rfl⟩
    exact (MeasureTheory.measure_mono hsub).trans_eq (Complex.volume_closedBall 0 M)
   have hmp := Complex.volume_preserving_equiv_real_prod.symm; have hemb := measurableEquivRealProd.symm.measurableEmbedding
   have h67 : ∫⁻ w in R_set, ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2) ∂volume =
    ∫⁻ x in Ioo (Real.log ε) (Real.log r),
     ∫⁻ y in Ioo (0 : ℝ) (2 * π),
      ENNReal.ofReal (‖deriv h (exp ((x : ℂ) + (y : ℂ) * I)) *
       exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ∂volume ∂volume := by
    have h1 := hmp.setLIntegral_comp_emb hemb
     (fun w ↦ ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2)) S_rect
    rw [← h1]
    have h41 : ContinuousOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖deriv h (exp (measurableEquivRealProd.symm p)) * exp (measurableEquivRealProd.symm p)‖ ^ 2)) S_rect := by
     have h40 : ContinuousOn (deriv h) (ball (0 : ℂ) 1 \ {0}) := ((hh_diff.analyticOnNhd (iob.sdiff isClosed_singleton)).deriv).continuousOn
     have h7 : Continuous measurableEquivRealProd.symm := Complex.equivRealProdCLM.symm.continuous
     have h34 : MapsTo (fun p : ℝ × ℝ ↦ exp (measurableEquivRealProd.symm p))
      S_rect (ball (0 : ℂ) 1 \ {0}) :=
      fun p hp ↦ h10 (h3 ⟨p, hp, rfl⟩)
     have hcomp := (h40.comp (continuous_exp.continuousOn.comp h7.continuousOn
      (mapsTo_univ _ _)) h34).mul
      (continuous_exp.continuousOn.comp h7.continuousOn (mapsTo_univ _ _))
     exact ENNReal.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn hcomp).pow 2)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖deriv h (exp (measurableEquivRealProd.symm p)) *
      exp (measurableEquivRealProd.symm p)‖ ^ 2))
     ((volume.prod volume).restrict S_rect) :=
     h41.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas]; refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have hxy : measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
    rw [hxy]
   have hinner : ∀ x ∈ Ioo (Real.log ε) (Real.log r),
    ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) ≤
    ∫⁻ y in Ioo (0 : ℝ) (2 * π),
     ENNReal.ofReal (‖deriv h (exp ((x : ℂ) + (y : ℂ) * I)) *
      exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ∂volume := by
    intro x ⟨hx1, hx2⟩; let ρ : ℝ := Real.exp x; have hρ0 : 0 < ρ := Real.exp_pos x; have hρ1 : ρ < 1 := lt_trans ((Real.exp_lt_exp.mpr hx2).trans_eq (Real.exp_log hr0)) hr1
    let ζ : ℝ → ℂ := fun y ↦ (ρ : ℂ) * exp ((y : ℂ) * I)
    have hζ_eq : ∀ y : ℝ, exp ((x : ℂ) + (y : ℂ) * I) = ζ y := fun y ↦ by
     dsimp only [ζ, ρ]; rw [exp_add, Complex.ofReal_exp]
    have hζ_mem : ∀ y : ℝ, ζ y ∈ ball (0 : ℂ) 1 \ {0} := fun y ↦ by
     refine ⟨mb0.mpr ?_, mul_ne_zero (by exact_mod_cast hρ0.ne') (exp_ne_zero _)⟩
     rw [norm_mul, nR, aop hρ0, neom, mul_one]; exact hρ1
    let P : ℝ → ℂ := fun y ↦ -(ζ y)⁻¹ + b₁ * ζ y; let E : ℝ → ℂ := fun y ↦ (ζ y) ^ 3 * qtilde (ζ y)
    have hG_eq : ∀ y : ℝ,
     deriv h (exp ((x : ℂ) + (y : ℂ) * I)) * exp ((x : ℂ) + (y : ℂ) * I) =
      P y + E y := fun y ↦ by
     rw [hζ_eq y, mul_comm, h23 (ζ y) (hζ_mem y)]
    have h48 : ∀ y : ℝ, ‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re ≤ ‖P y + E y‖ ^ 2 := by
     intro y
     have hexp : ‖P y + E y‖ ^ 2 = ‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re + ‖E y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring
     linarith [sq_nonneg ‖E y‖]
    have h33 : Continuous (fun y : ℝ ↦ qtilde (ζ y)) := by refine h5.continuousOn.comp_continuous (by fun_prop) fun y ↦ (hζ_mem y).1
    have h4 : Continuous P := by
     have hinv : Continuous (fun y : ℝ ↦ (ζ y)⁻¹) :=
      (by fun_prop : Continuous ζ).inv₀ fun y ↦ (hζ_mem y).2
     exact hinv.neg.add (continuous_const.mul (by fun_prop))
    have h6 : Continuous E := ((by fun_prop : Continuous ζ).pow 3).mul h33
    have h53 : ∫ y in (0 : ℝ)..(2 * π), ‖P y‖ ^ 2 = 2 * π * (ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2) := by
     have h71 : ∀ y : ℝ, ‖P y‖ ^ 2 = ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2 - 2 * (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re := by
      intro y
      have h1 : ‖P y‖ ^ 2 = ‖-(ζ y)⁻¹‖ ^ 2 + ‖b₁ * ζ y‖ ^ 2 + 2 * (starRingEnd ℂ (-(ζ y)⁻¹) * (b₁ * ζ y)).re := by
       dsimp only [P]; rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring
      have hnorm_ζ : ‖ζ y‖ = ρ := by dsimp only [ζ]; rw [norm_mul, nR, aop hρ0, neom, mul_one]
      have h45 : ‖-(ζ y)⁻¹‖ ^ 2 = ρ⁻¹ ^ 2 := by rw [norm_neg, norm_inv, hnorm_ζ]
      have hterm2 : ‖b₁ * ζ y‖ ^ 2 = ‖b₁‖ ^ 2 * ρ ^ 2 := by rw [norm_mul, hnorm_ζ, mul_pow]
      have hconj_ζ : starRingEnd ℂ (ζ y)⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * exp ((y : ℂ) * I) := by
       dsimp only [ζ]; rw [mul_inv, map_mul, map_inv₀, conj_ofReal, ← exp_neg, ← exp_conj, map_neg, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg, ofReal_inv]
      have h59 : starRingEnd ℂ (-(ζ y)⁻¹) * (b₁ * ζ y) = -(b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)) := by
       rw [map_neg, hconj_ζ]; dsimp only [ζ]
       have hρinv : ((ρ⁻¹ : ℝ) : ℂ) * (ρ : ℂ) = 1 := by rw [← ofReal_mul, inv_mul_cancel₀ hρ0.ne', ofReal_one]
       have h69 : exp ((y : ℂ) * I) * exp ((y : ℂ) * I) = exp (((2 : ℤ) : ℂ) * (y : ℂ) * I) := by rw [← exp_add]; congr 1; push_cast; ring
       calc -(((ρ⁻¹ : ℝ) : ℂ) * exp ((y : ℂ) * I)) * (b₁ * ((ρ : ℂ) * exp ((y : ℂ) * I)))
           = -(b₁ * (((ρ⁻¹ : ℝ) : ℂ) * (ρ : ℂ)) *
               (exp ((y : ℂ) * I) * exp ((y : ℂ) * I))) := by ring
         _ = -(b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)) := by rw [hρinv, mul_one, h69]
      rw [h1, h45, hterm2, h59, neg_re]; ring
     simp_rw [h71]
     have hc1 : IntervalIntegrable (fun _ : ℝ ↦ ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2) volume 0 (2 * π) := intervalIntegrable_const
     have hc2 : IntervalIntegrable (fun y : ℝ ↦ 2 * (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re)
      volume 0 (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
     rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
     have h32 : ∫ y in (0 : ℝ)..(2 * π), (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re = 0 := by
      have h1 := (Complex.reCLM.intervalIntegral_comp_comm
       ((by fun_prop : Continuous (fun y : ℝ ↦ b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I))).intervalIntegrable (μ := volume) 0 (2 * π)))
      simp only [Complex.reCLM_apply] at h1
      rw [h1, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I (2 : ℤ),
       if_neg (by norm_num), mul_zero, zero_re]
     rw [h32, mul_zero, sub_zero]
    have h15 : ∫ y in (0 : ℝ)..(2 * π), (starRingEnd ℂ (P y) * E y).re = 0 := by
     have h24 : Continuous (fun y : ℝ ↦ starRingEnd ℂ (P y) * E y) := (Complex.continuous_conj.comp h4).mul h6
     have h1 := Complex.reCLM.intervalIntegral_comp_comm
      (h24.intervalIntegrable (μ := volume) 0 (2 * π))
     simp only [Complex.reCLM_apply] at h1; rw [h1]
     suffices hzero : ∫ y in (0 : ℝ)..(2 * π), starRingEnd ℂ (P y) * E y = 0 by
      rw [hzero, zero_re]
     have hconj_ζ : ∀ y : ℝ, starRingEnd ℂ (ζ y) = ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)⁻¹ := fun y ↦ by
      dsimp only [ζ]; rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg, mul_inv]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      push_cast; field_simp [hρc]
     have h19 : ∀ y : ℝ, starRingEnd ℂ (ζ y)⁻¹ = ((ρ⁻¹ ^ 2 : ℝ) : ℂ) * ζ y := fun y ↦ by
      dsimp only [ζ]; rw [map_inv₀, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg, mul_inv, inv_inv]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      push_cast; field_simp [hρc]
     have h14 : ∀ y : ℝ, starRingEnd ℂ (P y) * E y =
      (I : ℂ)⁻¹ * (((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * (ζ y) ^ 3 + starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)) * qtilde (ζ y)) *
       (deriv (circleMap 0 ρ) y)) := by
      intro y
      have hcm : circleMap 0 ρ y = ζ y := by simp [circleMap, ζ]
      have hdcm : deriv (circleMap 0 ρ) y = ζ y * I := by rw [deriv_circleMap, hcm]
      rw [hdcm]; dsimp only [P, E]; rw [map_add, map_neg, map_mul, h19 y, hconj_ζ y]; have hζ0 : ζ y ≠ 0 := (hζ_mem y).2; field_simp [I_ne_zero, hζ0]
     simp_rw [h14]
     rw [intervalIntegral.integral_const_mul]
     have h60 : ∫ y in (0 : ℝ)..(2 * π),
      (((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * (ζ y) ^ 3 + starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)) * qtilde (ζ y)) * deriv (circleMap 0 ρ) y) =
      ∮ z in C(0, ρ), ((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * z ^ 3 +
       starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * z) * qtilde z) := by
      simp only [circleIntegral, circleMap, zero_add, smul_eq_mul, ζ]; congr 1; ext y; ring
     rw [h60]; have hcb_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := csb hρ1
     have h8 : DOn (fun z : ℂ ↦ (-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * z ^ 3 +
       starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * z) * qtilde z) (ball 0 1) :=
      ((((dOnC _).mul (dOnI.pow 3)).add ((dOnC _).mul dOnI))).mul h5
     have h21 := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (s := ∅)
      hρ0.le Set.countable_empty (h8.continuousOn.mono hcb_sub)
      fun z hz ↦ h8.differentiableAt (iob.mem_nhds (hcb_sub (bscb hz.1)))
     rw [h21, mul_zero]
    have h13 : 2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)) ≤ ∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2 := by
     have hexp_eq : ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2 = Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x) := by dsimp only [ρ]; rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; ring
     rw [← hexp_eq, ← h53]
     have h1 : ∫ y in (0 : ℝ)..(2 * π), (‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re) = ∫ y in (0 : ℝ)..(2 * π), ‖P y‖ ^ 2 := by
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ ‖P y‖ ^ 2) volume 0 (2 * π) := ((continuous_norm.comp h4).pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ 2 * (starRingEnd ℂ (P y) * E y).re) volume 0 (2 * π) := (continuous_const.mul (continuous_re.comp ((Complex.continuous_conj.comp h4).mul h6))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h15, mul_zero, add_zero]
     rw [← h1]
     exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((continuous_norm.comp h4).pow 2).add (continuous_const.mul (continuous_re.comp ((Complex.continuous_conj.comp h4).mul h6)))
       |>.intervalIntegrable _ _)
      (((continuous_norm.comp (h4.add h6)).pow 2).intervalIntegrable _ _)
      fun y _ ↦ h48 y
    have h38 : IntegrableOn (fun y : ℝ ↦ ‖P y + E y‖ ^ 2) (Set.Ioc 0 (2 * π)) volume := ((continuous_norm.comp (h4.add h6)).pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h22 : ENNReal.ofReal (∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2) = ∫⁻ y in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (‖P y + E y‖ ^ 2) ∂volume := by
     rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h38 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    calc ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)))
        ≤ ENNReal.ofReal (∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h13
      _ = ∫⁻ y in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (‖P y + E y‖ ^ 2) ∂volume := h22
      _ = _ := MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [hG_eq y]
   have h36 : Real.log ε < Real.log r := Real.log_lt_log hε0 hεr
   have h50 : ENNReal.ofReal (π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2))) ≤ volume (H '' R_set) := by
    rw [h30, h67]
    have h70 : ∫ x in (Real.log ε)..(Real.log r),
     2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)) =
     π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2)) := by
     let F_ant : ℝ → ℝ := fun x ↦ π * (-Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))
     have hFd : ∀ x ∈ uIcc (Real.log ε) (Real.log r), HasDerivAt F_ant (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-2 * t)) (2 * Real.exp (-2 * x)) x := by
       have hlin : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t) (-2) x := by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
       exact ((hlin.exp).fun_neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ ‖b₁‖ ^ 2 * Real.exp (2 * t))
       (‖b₁‖ ^ 2 * (2 * Real.exp (2 * x))) x := by
       have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
       exact ((hlin.exp).const_mul (‖b₁‖ ^ 2)).congr_deriv (by ring)
      exact ((h1.fun_add h2).const_mul π).congr_deriv (by ring)
     rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
     dsimp only [F_ant]
     have he1 : Real.exp (2 * Real.log r) = r ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hr0]; norm_cast
     have he2 : Real.exp (2 * Real.log ε) = ε ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hε0]; norm_cast
     have he3 : Real.exp (-2 * Real.log r) = r⁻¹ ^ 2 := by rw [show (-2 : ℝ) * Real.log r = -(2 * Real.log r) by ring, Real.exp_neg, he1, inv_pow]
     have he4 : Real.exp (-2 * Real.log ε) = ε⁻¹ ^ 2 := by rw [show (-2 : ℝ) * Real.log ε = -(2 * Real.log ε) by ring, Real.exp_neg, he2, inv_pow]
     rw [he1, he2, he3, he4]; ring
    have h52 : IntegrableOn (fun x : ℝ ↦ 2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)))
     (Set.Ioc (Real.log ε) (Real.log r)) volume :=
     (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h37 : ENNReal.ofReal (π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2))) =
     ∫⁻ x in Ioo (Real.log ε) (Real.log r),
      ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) ∂volume := by
     rw [← h70, intervalIntegral.integral_of_le h36.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h52
       (Eventually.of_forall fun _ ↦ by positivity)]
    rw [h37]; exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo hinner
   have hcomb := h50.trans h29
   have h49 : (↑NNReal.pi : ENNReal) = ENNReal.ofReal π := by rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
   rw [h49, ← ENNReal.ofReal_pow hM_pos.le, ← ENNReal.ofReal_mul (sq_nonneg M)] at hcomb; have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
   have hdiv : ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) ≤ M ^ 2 := by nlinarith [Real.pi_pos]
   have hM2 : M ^ 2 = ε⁻¹ ^ 2 + 2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6 := by dsimp only [M]; have hε_ne : ε ≠ 0 := hε0.ne'; field_simp [hε_ne]; ring
   linarith
  let f_lhs : ℝ → ℝ := fun ε ↦ ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) - r⁻¹ ^ 2; let f_rhs : ℝ → ℝ := fun ε ↦ 2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6
  have ht_l : Tendsto f_lhs (𝓝[>] 0) (𝓝 (‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2)) := by
   have hc : Continuous f_lhs := by fun_prop
   simpa [f_lhs] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_r : Tendsto f_rhs (𝓝[>] 0) (𝓝 (2 * ‖b₁‖)) := by
   have hc : Continuous f_rhs := by fun_prop
   simpa [f_rhs] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f_lhs ε ≤ f_rhs ε := by have hδ : 0 < min (r / 2) (1 / (K + 1)) := lt_min (by positivity) (by positivity); filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε; exact h18 ε hε.1 hε.2
  exact le_of_tendsto_of_tendsto ht_l ht_r hev
 have hb₁_ineq : ‖b₁‖ ^ 2 - 1 ≤ 2 * ‖b₁‖ := by
  have ht : Tendsto (fun r : ℝ ↦ ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2) (𝓝[<] 1) (𝓝 (‖b₁‖ ^ 2 - 1)) := by
   have hc : ContinuousAt (fun r : ℝ ↦ ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2) 1 := (continuousAt_const.mul (continuousAt_id.pow 2)).sub ((continuousAt_id.inv₀ one_ne_zero).pow 2); simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2 ≤ 2 * ‖b₁‖ := by
   filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
   exact h35 r hr.1 hr.2
  exact le_of_tendsto ht hev
 have hb₁_le : ‖b₁‖ ≤ 5 / 2 := by nlinarith [sq_nonneg (‖b₁‖ - 1)]
 have hnorm_b₁ : ‖b₁‖ = (1 / 2 : ℝ) * ‖tc g 2‖ := by rw [hb₁_eq, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
 linarith

lemma norm_log_deriv_le {g : ℂ → ℂ} (hg : ClassS g) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
 ‖deriv (deriv g) z₀ / deriv g z₀‖ ≤ 12 / (1 - ‖z₀‖) := by
 rcases hg with ⟨hg_diff, hg_inj, hg0, hg'0⟩; have hz₀_lt : ‖z₀‖ < 1 := mb0.mp hz₀
 have hnz₀_lt : ‖-z₀‖ < 1 := by simpa using hz₀_lt
 have h7 : deriv g z₀ ≠ 0 := deriv_ne_zero_of_injOn iob hg_diff hg_inj hz₀; let α : ℂ := ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)
 have hα_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [nnn z₀]
 have hα_ne : α ≠ 0 := by dsimp only [α]; exact_mod_cast hα_pos.ne'
 let denom : ℂ := α * deriv g z₀; have h3 : denom ≠ 0 := mul_ne_zero hα_ne h7; let T : ℂ → ℂ := dAut (-z₀); let G : ℂ → ℂ := fun w ↦ (g (T w) - g z₀) / denom
 have hT0 : T 0 = z₀ := by simp [T, dAut]
 have h2 : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt T (α / (1 + starRingEnd ℂ z₀ * w) ^ 2) w := by intro w hw; have hd := diskAut_hasDerivAt hnz₀_lt (mb0.mp hw); simpa [T, α, map_neg, neg_mul, sub_neg_eq_add] using hd
 have hT'_0 : deriv T 0 = α := by have h := (h2 0 (mbs zlt1)).deriv; simpa using h
 have h5 : ClassS G := by
  refine ⟨(((hg_diff.comp (diskAut_differentiableOn hnz₀_lt) (diskAut_mapsTo hnz₀_lt)).sub (dOnC _)).div_const _), ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq; have h1 := sub_left_inj.mp ((div_left_inj' h3).mp heq); exact diskAut_injOn hnz₀_lt hw₁ hw₂ (hg_inj (diskAut_mapsTo hnz₀_lt hw₁) (diskAut_mapsTo hnz₀_lt hw₂) h1)
  · simp [G, hT0]
  · have hd1 : HasDerivAt (fun w ↦ g (T w)) (deriv g z₀ * α) 0 := by
     have hgd : HasDerivAt g (deriv g z₀) (T 0) := by rw [hT0]; exact (hg_diff.differentiableAt (iob.mem_nhds hz₀)).hasDerivAt
     have hTd : HasDerivAt T α 0 := by simpa using h2 0 (mbs zlt1)
     exact hgd.comp 0 hTd
    have hd2 : HasDerivAt G ((deriv g z₀ * α) / denom) 0 := (hd1.sub_const _).div_const _; rw [hd2.deriv, mul_comm]; exact div_self h3
 have h4 : tc G 2 = (α / 2) * (deriv (deriv g) z₀ / deriv g z₀) - starRingEnd ℂ z₀ := by
  have h6 : ∀ w ∈ ball (0 : ℂ) 1, deriv G w = (deriv g (T w) * (α / (1 + starRingEnd ℂ z₀ * w) ^ 2)) / denom := by
   intro w hw; have hgd := (hg_diff.differentiableAt (iob.mem_nhds (diskAut_mapsTo hnz₀_lt hw))).hasDerivAt; exact (((hgd.comp w (h2 w hw)).sub_const _).div_const _).deriv
  have hev : deriv G =ᶠ[𝓝 0] fun w ↦
   (deriv g (T w) * (α / (1 + starRingEnd ℂ z₀ * w) ^ 2)) / denom :=
   Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) h6
  have hd_g' : HasDerivAt (fun w ↦ deriv g (T w)) (deriv (deriv g) z₀ * α) 0 := by
   have hg'd : HasDerivAt (deriv g) (deriv (deriv g) z₀) (T 0) := by rw [hT0]; exact ((hg_diff.analyticOnNhd iob z₀ hz₀).deriv.differentiableAt).hasDerivAt
   exact hg'd.comp 0 (by simpa using h2 0 (mbs zlt1))
  have h8 : HasDerivAt (fun w ↦ α / (1 + starRingEnd ℂ z₀ * w) ^ 2)
   (-2 * α * starRingEnd ℂ z₀) 0 := by
   have hden_d : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z₀ * w) ^ 2) (2 * starRingEnd ℂ z₀) 0 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ z₀ * w) (starRingEnd ℂ z₀) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    simpa [pow_one] using hlin.fun_pow 2
   have hq := (hasDerivAt_const (0 : ℂ) α).div hden_d (by simp); exact hq.congr_deriv (by simp; ring)
  have hprod := (hd_g'.fun_mul h8).div_const denom
  have hd2 : iteratedDeriv 2 G 0 = ((deriv (deriv g) z₀ * α) * α + deriv g z₀ * (-2 * α * starRingEnd ℂ z₀)) / denom := by rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]; simpa [hT0] using hprod.deriv
  rw [tcoeff_def, hd2]; dsimp only [denom]; norm_num [Nat.factorial]; field_simp [hα_ne, h7]; ring
 have hle5 := norm_tcoeff_two_le_five h5; rw [h4] at hle5
 have htri : ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀)‖ ≤ 6 := by
  have hsub : ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀)‖ - ‖starRingEnd ℂ z₀‖ ≤ ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀) - starRingEnd ℂ z₀‖ := norm_sub_norm_le _ _; rw [Complex.norm_conj] at hsub; linarith
 rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
  show ‖α‖ = 1 - ‖z₀‖ ^ 2 by
   dsimp only [α]; rw [nR, aop hα_pos]] at htri
 have h1m : 0 < 1 - ‖z₀‖ := by linarith
 have hfac : 1 - ‖z₀‖ ≤ 1 - ‖z₀‖ ^ 2 := by nlinarith [nnn z₀]
 rw [le_div_iff₀ h1m]
 have : ((1 - ‖z₀‖) / 2) * ‖deriv (deriv g) z₀ / deriv g z₀‖ ≤ 6 :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith) (nnn _)) htri
 linarith

lemma norm_cexp_sub_one_le (w : ℂ) : ‖exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
 have hftc : exp w - 1 = ∫ t in (0 : ℝ)..1, w * exp ((t : ℂ) * w) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) * w)) (w * exp ((t : ℂ) * w)) t := by
   intro t _
   have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
   simpa [mul_comm] using hlin.cexp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
   ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  simpa only [ofReal_one, one_mul, ofReal_zero, zero_mul, exp_zero] using h.symm
 rw [hftc]
 have hreal : Real.exp ‖w‖ - 1 = ∫ t in (0 : ℝ)..1, ‖w‖ * Real.exp (t * ‖w‖) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.exp (s * ‖w‖)) (‖w‖ * Real.exp (t * ‖w‖)) t := by
   intro t _
   have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖w‖) ‖w‖ t := by simpa using (hasDerivAt_id t).mul_const ‖w‖
   simpa [mul_comm] using hlin.exp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
   ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  simpa only [one_mul, zero_mul, Real.exp_zero] using h.symm
 rw [hreal]
 refine (intervalIntegral.norm_integral_le_of_norm_le zle1 (f := fun t : ℝ ↦ w * exp ((t : ℂ) * w)) (g := fun t : ℝ ↦ ‖w‖ * Real.exp (t * ‖w‖)) (Eventually.of_forall fun t ht ↦ ?_)
  ((by fun_prop : Continuous _).intervalIntegrable 0 1))
 rw [norm_mul, norm_exp]; refine mll (Real.exp_le_exp.mpr ?_) (nnn w)
 calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := re_le_norm _
   _ = t * ‖w‖ := by rw [norm_mul, nR, aonn ht.1.le]

/-- **Koebe Distortion & Growth Bounds** (non-sharp exponent 12, uniform over all `g ∈ S`). - -/
theorem koebe_distortion_bounds {g : ℂ → ℂ} (hg : ClassS g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
 ‖deriv g z‖ ≤ (1 - ‖z‖)⁻¹ ^ 12 ∧
 ‖deriv g z - 1‖ ≤ (1 - ‖z‖)⁻¹ ^ 12 - 1 ∧
 ‖g z‖ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ ^ 12 ∧
 ‖g z - z‖ ≤ ‖z‖ * ((1 - ‖z‖)⁻¹ ^ 12 - 1) := by
 have hstep : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ (1 - ‖w‖)⁻¹ ^ 12 ∧ ‖deriv g w - 1‖ ≤ (1 - ‖w‖)⁻¹ ^ 12 - 1 := by
  intro w hw; have hw_lt : ‖w‖ < 1 := mb0.mp hw; let δ : ℝ := (1 - ‖w‖) / (2 * (‖w‖ + 1))
  have hδ_pos : 0 < δ := by
   have : 0 < 1 - ‖w‖ := by linarith
   positivity
  have h6 : ∀ t ∈ Ioo (-δ) (1 + δ), (t : ℂ) * w ∈ ball (0 : ℂ) 1 := by
   intro t ⟨ht1, ht2⟩; rw [mb0, norm_mul, nR]; have habs : |t| < 1 + δ := abs_lt.mpr ⟨by linarith, ht2⟩
   have hδ_le : δ * ‖w‖ ≤ (1 - ‖w‖) / 2 := by
    dsimp only [δ]
    have hpos : 0 < 2 * (‖w‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos two_pos]; nlinarith [nnn w]
   have h1 : |t| * ‖w‖ ≤ (1 + δ) * ‖w‖ := mul_le_mul_of_nonneg_right habs.le (nnn w)
   linarith
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ⟨ht0, ht1⟩ ↦
   h6 t ⟨by linarith, by linarith⟩
  let q : ℝ → ℂ := fun t ↦ w * (deriv (deriv g) ((t : ℂ) * w) / deriv g ((t : ℂ) * w))
  have h5 : ContinuousOn q (Ioo (-δ) (1 + δ)) := by
   have hg_an := hg.1.analyticOnNhd iob
   have h1 : ContinuousOn (fun t : ℝ ↦ deriv (deriv g) ((t : ℂ) * w)) (Ioo (-δ) (1 + δ)) :=
    hg_an.deriv.deriv.continuousOn.comp
     (continuous_ofReal.continuousOn.mul cOnC) h6
   have h2 : ContinuousOn (fun t : ℝ ↦ deriv g ((t : ℂ) * w)) (Ioo (-δ) (1 + δ)) :=
    hg_an.deriv.continuousOn.comp
     (continuous_ofReal.continuousOn.mul cOnC) h6
   exact cOnC.mul (h1.div h2 fun t ht ↦ deriv_ne_zero_of_injOn iob hg.1 hg.2.1 (h6 t ht))
  let I : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g ((t : ℂ) * w) * exp (-I t) = 1 := by
   let φ : ℝ → ℂ := fun t ↦ deriv g ((t : ℂ) * w) * exp (-I t)
   have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
    intro t ht
    have hgd : HasDerivAt (fun s : ℝ ↦ deriv g ((s : ℂ) * w)) (deriv (deriv g) ((t : ℂ) * w) * w) t := by
     have h1 : HasDerivAt (deriv g) (deriv (deriv g) ((t : ℂ) * w)) ((t : ℂ) * w) := ((hg.1.analyticOnNhd iob _ (hseg t ht)).deriv.differentiableAt).hasDerivAt
     have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
     exact h1.comp t h2
    have h8 : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hId : HasDerivAt I (q t) t := by
     have hcont_at : ContinuousAt q t := h5.continuousAt (isOpen_Ioo.mem_nhds h8)
     have h12 : uIcc (0 : ℝ) t ⊆ Ioo (-δ) (1 + δ) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
     have hint : IntervalIntegrable q volume 0 t := (h5.mono h12).intervalIntegrable; have h11 : StronglyMeasurableAtFilter q (𝓝 t) volume := h5.stronglyMeasurableAtFilter isOpen_Ioo t h8
     exact intervalIntegral.integral_hasDerivAt_right hint h11 hcont_at
    have hEd : HasDerivAt (fun s : ℝ ↦ exp (-I s))
     (exp (-I t) * (-q t)) t := (hId.fun_neg).cexp
    have hprod := hgd.fun_mul hEd; refine hprod.congr_deriv ?_; have hne : deriv g ((t : ℂ) * w) ≠ 0 := deriv_ne_zero_of_injOn iob hg.1 hg.2.1 (hseg t ht); dsimp only [q]; field_simp [hne]; ring
   intro t ht
   have h0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hφ_deriv s hs).hasFDerivAt.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
     have := (hφ_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc zlt1 s hs)
     simpa using this)
    ht ⟨le_rfl, zle1⟩
   have hφ0 : φ 0 = 1 := by simp [φ, I, hg.2.2.2]
   exact h0.trans hφ0
  have hexp_eq : deriv g w = exp (I 1) := by
   have h1 := hconst 1 ⟨zle1, le_rfl⟩; simp only [ofReal_one, one_mul] at h1
   calc deriv g w = (deriv g w * exp (-I 1)) * exp (I 1) := by
         rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
     _ = exp (I 1) := by rw [h1, one_mul]
  have h14 : ‖I 1‖ ≤ -12 * Real.log (1 - ‖w‖) := by
   have hreal : -12 * Real.log (1 - ‖w‖) = ∫ s in (0 : ℝ)..1, 12 * ‖w‖ / (1 - s * ‖w‖) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ -12 * Real.log (1 - t * ‖w‖)) (12 * ‖w‖ / (1 - s * ‖w‖)) s := by
     intro s hs; rw [Set.uIcc_of_le zle1] at hs
     have hpos : 0 < 1 - s * ‖w‖ := by nlinarith [hs.1, hs.2, nnn w]
     have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * ‖w‖) (-‖w‖) s := by simpa using ((hasDerivAt_id s).mul_const ‖w‖).const_sub 1
     refine ((hlin.log hpos.ne').const_mul (-12)).congr_deriv ?_
     field_simp [hpos.ne']
    have hcont : ContinuousOn (fun s : ℝ ↦ 12 * ‖w‖ / (1 - s * ‖w‖)) (uIcc 0 1) := by
     refine cOnC.div (cOnC.sub (continuousOn_id.mul cOnC)) ?_
     intro s hs; rw [Set.uIcc_of_le zle1] at hs; nlinarith [hs.1, hs.2, nnn w]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable; simpa using h.symm
   rw [hreal]
   refine intervalIntegral.norm_integral_le_of_norm_le zle1
    (Eventually.of_forall fun s hs ↦ ?_) ?_
   · dsimp only [q]; rw [norm_mul]; have h1 := norm_log_deriv_le hg (hseg s ⟨hs.1.le, hs.2⟩); rw [norm_mul, nR, aonn hs.1.le] at h1
     calc ‖w‖ * ‖deriv (deriv g) ((s : ℂ) * w) / deriv g ((s : ℂ) * w)‖
         ≤ ‖w‖ * (12 / (1 - s * ‖w‖)) := mll h1 (nnn w)
       _ = 12 * ‖w‖ / (1 - s * ‖w‖) := by ring
   · refine (cOnC.div (cOnC.sub (continuousOn_id.mul cOnC)) ?_).intervalIntegrable
     intro s hs h0; rw [Set.uIcc_of_le zle1] at hs; simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h0; nlinarith [hs.1, hs.2, nnn w]
  have h7 : Real.exp ‖I 1‖ ≤ (1 - ‖w‖)⁻¹ ^ 12 := by
   have h1m : 0 < 1 - ‖w‖ := by linarith
   calc Real.exp ‖I 1‖ ≤ Real.exp (-12 * Real.log (1 - ‖w‖)) := Real.exp_le_exp.mpr h14
     _ = (Real.exp (-Real.log (1 - ‖w‖))) ^ 12 := by
         rw [← Real.exp_nat_mul]; congr 1; ring
     _ = (1 - ‖w‖)⁻¹ ^ 12 := by rw [Real.exp_neg, Real.exp_log h1m]
  refine ⟨?_, ?_⟩
  · rw [hexp_eq, norm_exp]; exact (Real.exp_le_exp.mpr (re_le_norm _)).trans h7
  · rw [hexp_eq]; have hce := norm_cexp_sub_one_le (I 1); linarith
 have h1 := hstep z hz
 have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by intro t ⟨ht0, ht1⟩; rw [mb0, norm_mul, nR, aonn ht0]; nlinarith [mb0.mp hz, nnn z]
 have h10 : g z = ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (z * deriv g ((t : ℂ) * z)) t := by
   intro t ht; rw [Set.uIcc_of_le zle1] at ht; have hgd := (hg.1.differentiableAt (iob.mem_nhds (hseg t ht))).hasDerivAt
   have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const z
   exact (hgd.comp t hlin).congr_deriv (mul_comm _ _)
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z)) (uIcc 0 1) := by
   rw [Set.uIcc_of_le zle1]; exact cOnC.mul ((hg.1.analyticOnNhd iob).deriv.continuousOn.comp (continuous_ofReal.continuousOn.mul cOnC) hseg)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable; simpa [hg.2.2.1] using h.symm
 have h13 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t * ‖z‖)⁻¹ ^ 12 ≤ (1 - ‖z‖)⁻¹ ^ 12 := by
  intro t ⟨ht0, ht1⟩
  have h1m : 0 < 1 - ‖z‖ := by linarith [mb0.mp hz]
  have hle : 1 - ‖z‖ ≤ 1 - t * ‖z‖ := by nlinarith [nnn z]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ h1m hle) 12
 have h3 : ‖g z‖ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ ^ 12 := by
  rw [h10]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖ * (1 - ‖z‖)⁻¹ ^ 12)
   (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ z * deriv g ((t : ℂ) * z)) fun t ht ↦ by
    rw [uIoc_of_le zle1] at ht; rw [norm_mul]; have hst := (hstep ((t : ℂ) * z) (hseg t ⟨ht.1.le, ht.2⟩)).1; rw [norm_mul, nR, aonn ht.1.le] at hst; exact mll (hst.trans (h13 t ht)) (nnn z)
  simpa using hbound
 have h4 : ‖g z - z‖ ≤ ‖z‖ * ((1 - ‖z‖)⁻¹ ^ 12 - 1) := by
  have h9 : g z - z = ∫ t in (0 : ℝ)..1, z * (deriv g ((t : ℂ) * z) - 1) := by
   have h1z : ∫ _ in (0 : ℝ)..1, z = z := by simp
   have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zle1]; exact cOnC.mul ((hg.1.analyticOnNhd iob).deriv.continuousOn.comp (continuous_ofReal.continuousOn.mul cOnC) hseg)
   calc g z - z = (∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z)) - ∫ _ in (0 : ℝ)..1, z := by
         rw [h10, h1z]
     _ = ∫ t in (0 : ℝ)..1, (z * deriv g ((t : ℂ) * z) - z) :=
         (intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const).symm
     _ = _ := by congr 1; ext t; ring
  rw [h9]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖ * ((1 - ‖z‖)⁻¹ ^ 12 - 1))
   (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ z * (deriv g ((t : ℂ) * z) - 1)) fun t ht ↦ by
    rw [uIoc_of_le zle1] at ht; rw [norm_mul]; have hst := (hstep ((t : ℂ) * z) (hseg t ⟨ht.1.le, ht.2⟩)).2; rw [norm_mul, nR, aonn ht.1.le] at hst; exact mll (by linarith [h13 t ht]) (nnn z)
  simpa using hbound
 exact ⟨h1.1, h1.2, h3, h4⟩

lemma norm_clog_le_two_mul_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
 ‖log w‖ ≤ 2 * ‖w - 1‖ := by
 have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * (w - 1) ∈ slitPlane := by
  intro t ⟨ht0, ht1⟩; apply mem_slitPlane_iff.mpr; left
  have hre_ge : -‖w - 1‖ ≤ (w - 1).re := (abs_le.mp (arln _)).1; simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith [nnn (w - 1)]
 have hnorm_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * (w - 1)‖ := by
  intro t ⟨ht0, ht1⟩; have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * (w - 1))); rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, nR, aonn ht0] at h1; nlinarith [nnn (w - 1)]
 have hftc : log w = ∫ t in (0 : ℝ)..1, (w - 1) / (1 + (t : ℂ) * (w - 1)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
   HasDerivAt (fun s : ℝ ↦ log (1 + (s : ℂ) * (w - 1)))
    ((w - 1) / (1 + (t : ℂ) * (w - 1))) t := by
   intro t ht; rw [Set.uIcc_of_le zle1] at ht
   have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * (w - 1)) (w - 1) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (w - 1)).const_add 1
   exact ((hasDerivAt_log (hslit t ht)).comp t hlin).congr_deriv
    (div_eq_inv_mul (w - 1) (1 + (t : ℂ) * (w - 1))).symm
  have hcont : ContinuousOn (fun t : ℝ ↦ (w - 1) / (1 + (t : ℂ) * (w - 1))) (uIcc 0 1) := by
   rw [Set.uIcc_of_le zle1]; refine cOnC.div (cOnC.add (continuous_ofReal.continuousOn.mul cOnC)) fun t ht h0 ↦ ?_; have := hnorm_ge t ht; rw [h0, norm_zero] at this; linarith
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable; simpa using h.symm
 rw [hftc]
 have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖w - 1‖)
  (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ (w - 1) / (1 + (t : ℂ) * (w - 1))) fun t ht ↦ by
   rw [uIoc_of_le zle1] at ht; rw [norm_div]; have hge := hnorm_ge t ⟨ht.1.le, ht.2⟩; rw [div_le_iff₀ (by linarith)]; nlinarith [nnn (w - 1)]
 simpa using hbound

theorem classS_log_small_disk_bounds {g : ℂ → ℂ} (hg : ClassS g) :
 let L : ℂ → ℂ := fun z ↦ log (dslope g 0 z); DOn L (ball 0 (1 / 40)) ∧
 L 0 = 0 ∧
 (∀ z ∈ ball (0 : ℂ) (1 / 40), g z = z * exp (L z)) ∧
 (∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖L z‖ ≤ 1) ∧
 (∀ k : ℕ, ‖tc L k‖ ≤ (50 : ℝ) ^ k) ∧
 (∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖deriv L z‖ ≤ 100) ∧
 (∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖deriv (deriv L) z‖ ≤ 50000) ∧
 (∀ z ∈ closedBall (0 : ℂ) (1 / 100), ∀ w ∈ closedBall (0 : ℂ) (1 / 100),
  ‖L w - L z - deriv L z * (w - z)‖ ≤ 50000 * ‖w - z‖ ^ 2) := by
 intro L
 have hnum : ((1 - (1 / 40 : ℝ))⁻¹ : ℝ) ^ 12 - 1 ≤ 1 / 2 := by norm_num
 have h5 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖dslope g 0 z - 1‖ ≤ 1 / 2 := by
  intro z hz; have hz1 : z ∈ ball (0 : ℂ) 1 := (csb (by norm_num : (1 / 40 : ℝ) < 1)) hz
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hg.2.2.2]
  · have h4 := (koebe_distortion_bounds hg hz1).2.2.2; rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.2.1, sub_zero]
    have hdiv : g z / z - 1 = (g z - z) / z := by field_simp [hz0]
    rw [hdiv, norm_div]; have h11 : 0 < ‖z‖ := norm_pos_iff.mpr hz0; have hle : ‖z‖ ≤ 1 / 40 := mcb0.mp hz
    have h1m : 0 < 1 - ‖z‖ := by linarith
    have hpow : (1 - ‖z‖)⁻¹ ^ 12 - 1 ≤ (1 - (1 / 40 : ℝ))⁻¹ ^ 12 - 1 := by
     have h1 : (1 - ‖z‖)⁻¹ ≤ (1 - (1 / 40 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
     have := pow_le_pow_left₀ (inv_nonneg.mpr h1m.le) h1 12; linarith
    calc ‖g z - z‖ / ‖z‖ ≤ (‖z‖ * ((1 - ‖z‖)⁻¹ ^ 12 - 1)) / ‖z‖ :=
          div_le_div_of_nonneg_right h4 h11.le
      _ = (1 - ‖z‖)⁻¹ ^ 12 - 1 := mul_div_cancel_left₀ _ h11.ne'
      _ ≤ 1 / 2 := hpow.trans hnum
 have h9 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), dslope g 0 z ∈ slitPlane := by
  intro z hz; apply mem_slitPlane_iff.mpr; left; have hre := (abs_le.mp (arln (dslope g 0 z - 1))).1; simp only [sub_re, one_re] at hre; linarith [h5 z hz]
 have hd_diff : DOn (dslope g 0) (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hg.1
 have hL_diff : DOn L (ball 0 (1 / 40)) := fun z hz ↦
  ((hd_diff.differentiableAt (iob.mem_nhds (bsb (by norm_num) hz))).clog
   (h9 z (bscb hz))).differentiableWithinAt
 have hL0 : L 0 = 0 := by simp [L, dslope_same, hg.2.2.2]
 have hL_exp : ∀ z ∈ ball (0 : ℂ) (1 / 40), g z = z * exp (L z) := by
  intro z hz; dsimp only [L]; rw [exp_log (slitPlane_ne_zero (h9 z (bscb hz)))]
  by_cases hz0 : z = 0
  · subst hz0; simp [hg.2.2.1]
  · simp [dslope_of_ne _ hz0, slope_def_field, hg.2.2.1, mul_div_cancel₀ _ hz0]
 have h6 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖L z‖ ≤ 1 := fun z hz ↦
  (norm_clog_le_two_mul_sub_one (h5 z hz)).trans (by linarith [h5 z hz])
 have h7 : ∀ k : ℕ, ‖tc L k‖ ≤ (50 : ℝ) ^ k := by
  intro k
  have h := norm_tcoeff_le_of_norm_le (R := 1 / 40) (r := 1 / 50) (M := 1)
   (by norm_num) (by norm_num) hL_diff
   (fun z hz ↦ h6 z (mcb0.mpr (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num))) k
  simpa [one_div, inv_pow] using h
 have h10 : ∀ z ∈ closedBall (0 : ℂ) (1 / 50), ‖deriv L z‖ ≤ 250 := by
  intro z hz
  have hcb : closedBall z (1 / 250) ⊆ ball (0 : ℂ) (1 / 40) := by
   intro w hw; rw [mb0]; have h1 : ‖w - z‖ ≤ 1 / 250 := mem_closedBall_iff_norm.mp hw; have h2 : ‖z‖ ≤ 1 / 50 := mcb0.mp hz
   calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
     _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
     _ < 1 / 40 := by linarith
  rw [← cderiv_eq_deriv iob hL_diff (by norm_num) hcb]
  have h := norm_cderiv_le (M := 1) (by norm_num : (0 : ℝ) < 1 / 250)
   (fun w hw ↦ h6 w (bscb (hcb (sphere_subset_closedBall hw))))
  linarith [show (1 : ℝ) / (1 / 250) = 250 by norm_num]
 have h8 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖deriv L z‖ ≤ 100 := by
  intro z hz
  have hcb : closedBall z (1 / 100) ⊆ ball (0 : ℂ) (1 / 40) := by
   intro w hw; rw [mb0]; have h1 : ‖w - z‖ ≤ 1 / 100 := mem_closedBall_iff_norm.mp hw; have h2 : ‖z‖ ≤ 1 / 100 := mcb0.mp hz
   calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
     _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
     _ < 1 / 40 := by linarith
  rw [← cderiv_eq_deriv iob hL_diff (by norm_num) hcb]
  have h := norm_cderiv_le (M := 1) (by norm_num : (0 : ℝ) < 1 / 100)
   (fun w hw ↦ h6 w (bscb (hcb (sphere_subset_closedBall hw))))
  linarith [show (1 : ℝ) / (1 / 100) = 100 by norm_num]
 have h3 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖deriv (deriv L) z‖ ≤ 50000 := by
  intro z hz
  have hcb : closedBall z (1 / 200) ⊆ ball (0 : ℂ) (1 / 50) := by
   intro w hw; rw [mb0]; have h1 : ‖w - z‖ ≤ 1 / 200 := mem_closedBall_iff_norm.mp hw; have h2 : ‖z‖ ≤ 1 / 100 := mcb0.mp hz
   calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
     _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
     _ < 1 / 50 := by linarith
  have hL'_diff : DOn (deriv L) (ball 0 (1 / 50)) :=
   ((hL_diff.analyticOnNhd iob).deriv.differentiableOn).mono (bsb (by norm_num))
  rw [← cderiv_eq_deriv iob hL'_diff (by norm_num) hcb]
  have h := norm_cderiv_le (M := 250) (by norm_num : (0 : ℝ) < 1 / 200)
   (fun w hw ↦ h10 w (bscb (hcb (sphere_subset_closedBall hw))))
  linarith [show (250 : ℝ) / (1 / 200) = 50000 by norm_num]
 have h13 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ∀ w ∈ closedBall (0 : ℂ) (1 / 100), ‖L w - L z - deriv L z * (w - z)‖ ≤ 50000 * ‖w - z‖ ^ 2 := by
  intro z hz w hw
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ closedBall (0 : ℂ) (1 / 100) := by
   intro t ⟨ht0, ht1⟩
   have hcomb : z + (t : ℂ) * (w - z) = (1 - t) • z + t • w := by simp [real_smul]; ring
   rw [hcomb]; exact convex_closedBall (0 : ℂ) (1 / 100) hz hw (by linarith) ht0 (by ring)
  have h12 : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ ball (0 : ℂ) (1 / 40) := fun t ht ↦
   csb (by norm_num) (hseg t ht)
  have hftc : L w - L z - deriv L z * (w - z) = ∫ t in (0 : ℝ)..1, (deriv L (z + (t : ℂ) * (w - z)) - deriv L z) * (w - z) := by
   have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
    HasDerivAt (fun s : ℝ ↦ L (z + (s : ℂ) * (w - z)) - (s : ℂ) * (deriv L z * (w - z)))
     ((deriv L (z + (t : ℂ) * (w - z)) - deriv L z) * (w - z)) t := by
    intro t ht; rw [Set.uIcc_of_le zle1] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) (w - z) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
    have hLd := (hL_diff.differentiableAt (iob.mem_nhds (h12 t ht))).hasDerivAt.comp t hlin
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (deriv L z * (w - z))) (deriv L z * (w - z)) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const (deriv L z * (w - z))
    exact (hLd.sub h2).congr_deriv (by ring)
   have hcont : ContinuousOn (fun t : ℝ ↦ (deriv L (z + (t : ℂ) * (w - z)) - deriv L z) * (w - z))
    (uIcc 0 1) := by
    rw [Set.uIcc_of_le zle1]; exact (((hL_diff.analyticOnNhd iob).deriv.continuousOn.comp (cOnC.add (continuous_ofReal.continuousOn.mul cOnC)) h12).sub cOnC).mul cOnC
   have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable; simp only [ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero, sub_zero] at h; linear_combination -h
  rw [hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := 50000 * ‖w - z‖ ^ 2)
   (a := (0 : ℝ)) (b := 1)
   (f := fun t : ℝ ↦ (deriv L (z + (t : ℂ) * (w - z)) - deriv L z) * (w - z)) fun t ht ↦ by
    rw [uIoc_of_le zle1] at ht; rw [norm_mul]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (f := deriv L) (f' := deriv (deriv L)) (s := closedBall (0 : ℂ) (1 / 100)) (C := 50000)
     (fun u hu ↦ ((hL_diff.analyticOnNhd iob u
      (csb (by norm_num) hu)).deriv.differentiableAt).hasDerivAt.hasDerivWithinAt)
     h3 (convex_closedBall 0 (1 / 100)) hz (hseg t ⟨ht.1.le, ht.2⟩)
    have hdist : ‖(z + (t : ℂ) * (w - z)) - z‖ ≤ ‖w - z‖ := by rw [add_sub_cancel_left, norm_mul, nR, aonn ht.1.le]; nlinarith [ht.2, nnn (w - z)]
    have h1 : ‖deriv L (z + (t : ℂ) * (w - z)) - deriv L z‖ ≤ 50000 * ‖w - z‖ :=
     hlip.trans (mll hdist (by norm_num))
    calc ‖deriv L (z + (t : ℂ) * (w - z)) - deriv L z‖ * ‖w - z‖
        ≤ (50000 * ‖w - z‖) * ‖w - z‖ := mul_le_mul_of_nonneg_right h1 (nnn _)
      _ = 50000 * ‖w - z‖ ^ 2 := by ring
  simpa using hbound
 exact ⟨hL_diff, hL0, hL_exp, h6, h7, h8, h3, h13⟩

lemma conformal_radius_le_of_subset {F ψ : ℂ → ℂ} {V : Set ℂ} {R_F R_ψ : ℝ}
 (hRF : 0 < R_F) (hRψ : 0 < R_ψ) (hV : IsOpen V)
 (hF_diff : DOn F (ball 0 1)) (hF0 : F 0 = 0) (hF' : deriv F 0 = (R_F : ℂ))
 (hψ_diff : DOn ψ V) (hψ_maps : MapsTo ψ V (ball 0 1))
 (_hψ0 : ψ 0 = 0) (hψ' : deriv ψ 0 = ((R_ψ⁻¹ : ℝ) : ℂ))
 (hmaps : MapsTo F (ball 0 1) V) : R_F ≤ R_ψ := by
 let φ : ℂ → ℂ := ψ ∘ F; have hφ_diff : DOn φ (ball 0 1) := hψ_diff.comp hF_diff hmaps; have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := hψ_maps.comp hmaps
 have hφ' : deriv φ 0 = ((R_F / R_ψ : ℝ) : ℂ) := by
  have h1 : HasDerivAt ψ ((R_ψ⁻¹ : ℝ) : ℂ) (F 0) := by
   rw [hF0, ← hψ']
   have h0V : (0 : ℂ) ∈ V := by rw [← hF0]; exact hmaps (mbs zlt1)
   exact (hψ_diff.differentiableAt (hV.mem_nhds h0V)).hasDerivAt
  have h2 : HasDerivAt F (R_F : ℂ) 0 := by rw [← hF']; exact (hF_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
  rw [(h1.comp 0 h2).deriv]; push_cast; ring
 by_contra hlt
 push Not at hlt
 let r : ℝ := (R_ψ / R_F + 1) / 2
 have hr0 : 0 < r := by have : 0 < R_ψ / R_F := div_pos hRψ hRF; dsimp only [r]; linarith
 have hr1 : r < 1 := by have : R_ψ / R_F < 1 := (div_lt_one hRF).mpr hlt; dsimp only [r]; linarith
 have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := csb hr1
 have hle : ‖deriv φ 0‖ ≤ 1 / r := by rw [← cderiv_eq_deriv iob hφ_diff hr0 hcb]; exact norm_cderiv_le hr0 fun w hw ↦ (mb0.mp (hφ_maps (hcb (sphere_subset_closedBall hw)))).le
 rw [hφ', nR, aop (div_pos hRF hRψ)] at hle
 have hmul : R_F * r ≤ R_ψ := by rw [div_le_div_iff₀ hRψ hr0] at hle; linarith
 have hcalc : R_F * r = (R_ψ + R_F) / 2 := by dsimp only [r]; field_simp [hRF.ne']
 linarith

lemma exists_riemann_map_at_zero {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ) (h0 : (0 : ℂ) ∈ U) :
 ∃ (ψ F : ℂ → ℂ) (R_c : ℝ),
  0 < R_c ∧ DOn ψ U ∧ MapsTo ψ U (ball 0 1) ∧ InjOn ψ U ∧
  ψ 0 = 0 ∧ deriv ψ 0 = ((R_c⁻¹ : ℝ) : ℂ) ∧
  DOn F (ball 0 1) ∧ MapsTo F (ball 0 1) U ∧ InjOn F (ball 0 1) ∧
  F 0 = 0 ∧ deriv F 0 = (R_c : ℂ) ∧
  (∀ z ∈ U, F (ψ z) = z) ∧ (∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w) := by
 obtain ⟨ψ, F, hψ_diff, hψ_maps, hψ_inj, hψ_0, _, _,
  hF_diff, hF_maps, hF_inj, hF_0, hF'_re, hF'_im, hFψ, hψF⟩ :=
  exists_riemann_map hU hUconn hUc hUub h0
 let R_c : ℝ := (deriv F 0).re
 have hF' : deriv F 0 = (R_c : ℂ) := by apply Complex.ext <;> simp [R_c, hF'_im]
 have hψ' : deriv ψ 0 = ((R_c⁻¹ : ℝ) : ℂ) := by
  have h1 : HasDerivAt ψ (deriv ψ 0) (F 0) := by rw [hF_0]; exact (hψ_diff.differentiableAt (hU.mem_nhds h0)).hasDerivAt
  have h2 : HasDerivAt F (R_c : ℂ) 0 := by rw [← hF']; exact (hF_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
  have hev : (ψ ∘ F) =ᶠ[𝓝 0] id := Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun w hw ↦ hψF w hw
  have hmul : deriv ψ 0 * (R_c : ℂ) = 1 := ((h1.comp 0 h2).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ)); rw [ofReal_inv]; exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hmul)
 exact ⟨ψ, F, R_c, hF'_re, hψ_diff, hψ_maps, hψ_inj, hψ_0, hψ', hF_diff, hF_maps, hF_inj, hF_0, hF', hFψ, hψF⟩

lemma isOpen_zero_or_inv_not_mem {C : Set ℂ} (hC : IsCompact C) (h0C : (0 : ℂ) ∈ C) :
 IsOpen {w : ℂ | w = 0 ∨ w⁻¹ ∉ C} := by
 obtain ⟨M, hM⟩ := hC.isBounded.subset_closedBall (0 : ℂ); let M₁ : ℝ := max M 0 + 1
 have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
 rw [isOpen_iff_mem_nhds]; intro w hw; rcases hw with rfl | hw_out
 · refine Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM₁_pos)) fun u hu ↦ ?_
   by_cases hu0 : u = 0
   · exact Or.inl hu0
   · right; intro huC
     have hle := mcb0.mp (hM huC)
     have hgt : M₁ < ‖u⁻¹‖ := by rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.mpr hu0) hM₁_pos).mp (mb0.mp hu)
     dsimp only [M₁] at hgt; linarith [lml M 0]
 · have hw0 : w ≠ 0 := fun h0 ↦ hw_out (by simpa [h0] using h0C)
   exact Filter.mem_of_superset
    ((continuousAt_inv₀ hw0).preimage_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds hw_out))
    fun u hu ↦ Or.inr hu

/-- **Löwner Chain Embedding**: Every normalized univalent function `f` holomorphic and injective on a slightly larger disk `ball 0 R` (`1 < R`) embeds as `F 0` into a normalized increasing Löwner chain `F : ℝ → ℂ → ℂ` with `deriv (F t) 0 = exp t` and holomorphic inverses `ψ t`. - -/
theorem exists_loewner_chain {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
 (hf_diff : DOn f (ball 0 R)) (hf_inj : InjOn f (ball 0 R))
 (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
 ∃ (F ψ : ℝ → ℂ → ℂ),
  (∀ z ∈ ball (0 : ℂ) 1, F 0 z = f z) ∧
  (∀ t ≥ 0, DOn (F t) (ball 0 1)) ∧
  (∀ t ≥ 0, InjOn (F t) (ball 0 1)) ∧
  (∀ t ≥ 0, F t 0 = 0) ∧
  (∀ t ≥ 0, deriv (F t) 0 = ((Real.exp t : ℝ) : ℂ)) ∧
  (∀ t ≥ 0, DOn (ψ t) (F t '' ball 0 1)) ∧
  (∀ t ≥ 0, MapsTo (ψ t) (F t '' ball 0 1) (ball 0 1)) ∧
  (∀ t ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ψ t (F t z) = z) ∧
  (∀ t ≥ 0, ∀ w ∈ F t '' ball 0 1, F t (ψ t w) = w) ∧
  (∀ s t, 0 ≤ s → s ≤ t → F s '' ball 0 1 ⊆ F t '' ball 0 1) := by
 classical
 have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := csb hR; have h16 : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := bsb hR.le; let K : Set ℂ := f '' closedBall (0 : ℂ) 1
 have h13 : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
  (hf_diff.continuousOn.mono hcb_sub)
 have hK_closed : IsClosed K := h13.isClosed; have h61 : Bornology.IsBounded K := h13.isBounded; have h5 : (0 : ℂ) ∈ K := ⟨0, mem_closedBall_self zle1, hf0⟩
 have h70 : IsConnected K := ⟨⟨0, h5⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected.image f (hf_diff.continuousOn.mono hcb_sub)⟩
 obtain ⟨hf_open, hfinv_diff, hfinv_deriv⟩ := open_image_and_invFunOn_differentiableOn iob (hf_diff.mono h16) (hf_inj.mono h16); have h7 : (0 : ℂ) ∈ f '' ball (0 : ℂ) 1 := ⟨0, mbs zlt1, hf0⟩
 have h88 : interior K = f '' ball (0 : ℂ) 1 := by
  refine Subset.antisymm ?_ (interior_maximal (Set.image_mono bscb) hf_open)
  intro w hw; obtain ⟨z, hz_cb, rfl⟩ := interior_subset hw; have h40 : IsOpen (ball (0 : ℂ) R ∩ f ⁻¹' interior K) := hf_diff.continuousOn.isOpen_inter_preimage iob isOpen_interior
  have h50 : ball (0 : ℂ) R ∩ f ⁻¹' interior K ⊆ closedBall (0 : ℂ) 1 := by intro u ⟨huR, huK⟩; obtain ⟨v, hv_cb, hfv⟩ := interior_subset huK; rwa [hf_inj huR (hcb_sub hv_cb) hfv.symm]
  have h59 : z ∈ interior (closedBall (0 : ℂ) 1) := interior_maximal h50 h40 ⟨hcb_sub hz_cb, hw⟩; rw [interior_closedBall (0 : ℂ) one_ne_zero] at h59; exact ⟨z, h59, rfl⟩
 have h56 : IsConnected Kᶜ := borsuk_compl_connected (hf_diff.continuousOn.mono hcb_sub) (hf_inj.mono hcb_sub)
 have h87 : ¬Bornology.IsBounded Kᶜ := by
  intro hbdd; obtain ⟨M₁, hM₁⟩ := h61.subset_closedBall (0 : ℂ); obtain ⟨M₂, hM₂⟩ := hbdd.subset_closedBall (0 : ℂ); let M : ℝ := max (max M₁ M₂) 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hnot1 : (M : ℂ) ∉ K := fun h ↦ by
   have hle := mcb0.mp (hM₁ h); rw [nR, aop hM_pos] at hle; dsimp only [M] at hle; linarith [lml M₁ M₂, lml (max M₁ M₂) 0]
  have hle2 := mcb0.mp (hM₂ hnot1); rw [nR, aop hM_pos] at hle2; dsimp only [M] at hle2; linarith [lmr M₁ M₂, lml (max M₁ M₂) 0]
 let U_ext : Set ℂ := {ζ : ℂ | ζ = 0 ∨ ζ⁻¹ ∉ K}
 have h35 : IsOpen U_ext := isOpen_zero_or_inv_not_mem h13 h5
 have h36 : IsConnected U_ext := by
  let S_inv : Set ℂ := (fun w : ℂ ↦ w⁻¹) '' Kᶜ; have h68 : IsConnected S_inv := h56.image _ (continuousOn_inv₀.mono fun w hw h0 ↦ hw (h0 ▸ h5))
  have h102 : (0 : ℂ) ∈ closure S_inv := by
   rw [Metric.mem_closure_iff]; intro ε hε; have h51 : ¬Kᶜ ⊆ closedBall (0 : ℂ) ε⁻¹ := fun hsub ↦ h87 (isBounded_closedBall.subset hsub); obtain ⟨w, hw_Kc, hw_not⟩ := Set.not_subset.mp h51
   have hgt : ε⁻¹ < ‖w‖ := not_le.mp (by simpa [mcb0] using hw_not); have hw0 : w ≠ 0 := fun h0 ↦ hw_Kc (h0 ▸ h5); refine ⟨w⁻¹, ⟨w, hw_Kc, rfl⟩, ?_⟩
   rw [dist_zero_left, norm_inv]; exact (inv_lt_comm₀ hε (norm_pos_iff.mpr hw0)).mp hgt
  have hsub1 : S_inv ⊆ U_ext := by rintro _ ⟨w, hw, rfl⟩; right; simpa using hw
  have h94 : U_ext ⊆ closure S_inv := by
   intro ζ hζ; rcases hζ with rfl | hζ_out
   · exact h102
   · exact subset_closure ⟨ζ⁻¹, hζ_out, inv_inv ζ⟩
  exact ⟨⟨0, Or.inl rfl⟩, h68.isPreconnected.subset_closure hsub1 h94⟩
 have h8 : U_extᶜ = (fun w : ℂ ↦ w⁻¹) '' (K \ {0}) := by
  ext ζ
  constructor
  · intro hζ; simp only [mem_compl_iff, U_ext, mem_ofPred_eq, not_or, not_not] at hζ; exact ⟨ζ⁻¹, ⟨hζ.2, inv_ne_zero hζ.1⟩, inv_inv ζ⟩
  · rintro ⟨w, ⟨hwK, hw0⟩, rfl⟩; simp only [mem_compl_iff, U_ext, mem_ofPred_eq, not_or, not_not]; exact ⟨inv_ne_zero hw0, by simpa using hwK⟩
 have h27 : IsConnected U_extᶜ := by
  have h89 : K \ {0} = f '' (closedBall (0 : ℂ) 1 \ {0}) := by
   ext w
   constructor
   · rintro ⟨⟨z, hz, rfl⟩, hw0⟩; exact ⟨z, ⟨hz, fun hz0 ↦ hw0 (by rw [mem_singleton_iff.mp hz0, hf0]; rfl)⟩, rfl⟩
   · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩; refine ⟨⟨z, hz, rfl⟩, fun h0 ↦ hz0 ?_⟩
     exact hf_inj (hcb_sub hz) (hcb_sub (mem_closedBall_self zle1))
      ((mem_singleton_iff.mp h0).trans hf0.symm)
  have h57 : IsConnected (K \ {0}) := by
   rw [h89]
   exact (isConnected_closedBall_diff_zero zlt1).image f
    (hf_diff.continuousOn.mono (sdiff_subset.trans hcb_sub))
  rw [h8]; exact h57.image _ (continuousOn_inv₀.mono fun w hw ↦ hw.2)
 have h37 : ¬Bornology.IsBounded U_extᶜ := by
  intro hbdd; obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ); obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hf_open 0 h7; let ε : ℝ := min (δ / 2) (1 / (max M 0 + 2))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hε_ne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε_pos.ne'
  have hε_K : (ε : ℂ) ∈ K \ {0} := by
   refine ⟨(Set.image_mono bscb) (hδ_sub ?_), hε_ne⟩
   rw [mb0, nR, aop hε_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h53 : ((ε : ℂ))⁻¹ ∈ U_extᶜ := by rw [h8]; exact ⟨(ε : ℂ), hε_K, rfl⟩
  have hle := mcb0.mp (hM h53); rw [norm_inv, nR, aop hε_pos] at hle; have hle2 : ε ≤ 1 / (max M 0 + 2) := min_le_right _ _
  have hgt : max M 0 + 2 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by positivity) hε_pos]; simpa [one_div] using hle2
  linarith [lml M 0]
 obtain ⟨ψ_ext, Φ_ext, _, _, hψe_diff, hψe_maps, _, _, _,
  hΦe_diff, hΦe_maps, hΦe_inj, hΦe_0, _, hΦψe, _⟩ :=
  exists_riemann_map_at_zero h35 h36 h27 h37 (Or.inl rfl)
 let g_ext : ℂ → ℂ := fun ζ ↦ (Φ_ext ζ)⁻¹; have hΦe_ne0 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, Φ_ext ζ ≠ 0 := fun ζ ⟨hζb, hζ0⟩ h0 ↦ hζ0 (hΦe_inj hζb (mbs zlt1) (h0.trans hΦe_0.symm))
 have hg_diff : DOn g_ext (ball 0 1 \ {0}) := (hΦe_diff.mono sdiff_subset).inv hΦe_ne0; have hg_inj : InjOn g_ext (ball 0 1 \ {0}) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ hΦe_inj hζ₁.1 hζ₂.1 (inv_injective heq)
 have h23 : MapsTo g_ext (ball 0 1 \ {0}) Kᶜ := by
  intro ζ hζ; rcases hΦe_maps hζ.1 with h0 | hout
  · exact absurd h0 (hΦe_ne0 ζ hζ)
  · exact hout
 have h22 : g_ext '' (ball (0 : ℂ) 1 \ {0}) = Kᶜ := by
  refine Subset.antisymm h23.image_subset fun w hw ↦ ?_
  have h30 : w⁻¹ ∈ U_ext := Or.inr (by simpa using hw); refine ⟨ψ_ext w⁻¹, ⟨hψe_maps h30, fun h0 ↦ ?_⟩, ?_⟩
  · have hw0 : w⁻¹ = 0 := by rw [← hΦψe w⁻¹ h30, mem_singleton_iff.mp h0, hΦe_0]
    exact hw ((inv_eq_zero.mp hw0) ▸ h5)
  · dsimp only [g_ext]; rw [hΦψe w⁻¹ h30, inv_inv]
 let E_set : ℝ → Set ℂ := fun ρ ↦ g_ext '' (closedBall (0 : ℂ) ρ \ {0}); let Ω : ℝ → Set ℂ := fun ρ ↦ (E_set ρ)ᶜ
 have h73 : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → E_set ρ = {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ Φ_ext '' closedBall (0 : ℂ) ρ} := by
  intro ρ hρ0 hρ1; ext w; constructor
  · rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩; have hζb : ζ ∈ ball (0 : ℂ) 1 := csb hρ1 hζcb; exact ⟨inv_ne_zero (hΦe_ne0 ζ ⟨hζb, hζ0⟩), by simp only [g_ext, inv_inv]; exact ⟨ζ, hζcb, rfl⟩⟩
  · rintro ⟨hw0, ζ, hζcb, hΦζ⟩; have hζ0 : ζ ≠ 0 := fun h0 ↦ inv_ne_zero hw0 (by rw [← hΦζ, h0, hΦe_0]); exact ⟨ζ, ⟨hζcb, hζ0⟩, by dsimp only [g_ext]; rw [hΦζ, inv_inv]⟩
 have hΩ_open : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → IsOpen (Ω ρ) := by
  intro ρ hρ0 hρ1
  have hCρ_comp : IsCompact (Φ_ext '' closedBall (0 : ℂ) ρ) :=
   (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (hΦe_diff.continuousOn.mono (csb hρ1))
  have hΩ_char : Ω ρ = {w : ℂ | w = 0 ∨ w⁻¹ ∉ Φ_ext '' closedBall (0 : ℂ) ρ} := by
   ext w
   simp only [Ω, mem_compl_iff, h73 hρ0 hρ1, mem_ofPred_eq, not_and_or, not_not]
  rw [hΩ_char]; exact isOpen_zero_or_inv_not_mem hCρ_comp ⟨0, mem_closedBall_self hρ0.le, hΦe_0⟩
 have h72 : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → IsConnected (E_set ρ) := fun hρ0 hρ1 ↦
  (isConnected_closedBall_diff_zero hρ0).image g_ext
   (hg_diff.continuousOn.mono fun _ h ↦ ⟨csb hρ1 h.1, h.2⟩)
 have h101 : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → ¬Bornology.IsBounded (E_set ρ) := by
  intro ρ hρ0 hρ1 hbdd; obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ); have h41 : ContinuousAt Φ_ext 0 := hΦe_diff.continuousOn.continuousAt (iob.mem_nhds (mbs zlt1))
  have h45 : 0 < max M 0 + 2 := by positivity
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.mp h41.tendsto _ (inv_pos.mpr h45); let r₁ : ℝ := min (ρ / 2) (δ / 2); have hr₁_pos : 0 < r₁ := lt_min (half_pos hρ0) (half_pos hδ)
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁_pos.ne'
  have hr₁_mem : (r₁ : ℂ) ∈ closedBall (0 : ℂ) ρ \ {0} :=
   ⟨mcb0.mpr (by
    rw [nR, aop hr₁_pos]
    linarith [min_le_left (ρ / 2) (δ / 2)]),
    hr₁_ne⟩
  have hdist : ‖Φ_ext (r₁ : ℂ)‖ < (max M 0 + 2)⁻¹ := by
   have h := hδ_ball (show dist (r₁ : ℂ) 0 < δ by
    rw [dist_zero_right, nR, aop hr₁_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
   rwa [hΦe_0, dist_zero_right] at h
  have hΦ_pos : 0 < ‖Φ_ext (r₁ : ℂ)‖ := norm_pos_iff.mpr (hΦe_ne0 _ ⟨csb hρ1 hr₁_mem.1, hr₁_mem.2⟩); have hle := mcb0.mp (hM ⟨(r₁ : ℂ), hr₁_mem, rfl⟩)
  dsimp only [g_ext] at hle; rw [norm_inv] at hle; have hgt : max M 0 + 2 < ‖Φ_ext (r₁ : ℂ)‖⁻¹ := (lt_inv_comm₀ hΦ_pos h45).mp hdist; linarith [lml M 0]
 have hK_sub_Ω : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → K ⊆ Ω ρ := by intro ρ hρ0 hρ1 w hwK ⟨ζ, hζ, hζw⟩; exact h23 ⟨csb hρ1 hζ.1, hζ.2⟩ (hζw.symm ▸ hwK)
 have hΩ_eq_union : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → Ω ρ = K ∪ g_ext '' (ball (0 : ℂ) 1 \ closedBall 0 ρ) := by
  intro ρ hρ0 hρ1; ext w; constructor
  · intro hw
    by_cases hwK : w ∈ K
    · exact Or.inl hwK
    · right
      have hwKc : w ∈ Kᶜ := hwK; rw [← h22] at hwKc; obtain ⟨ζ, ⟨hζb, hζ0⟩, rfl⟩ := hwKc; refine ⟨ζ, ⟨hζb, fun hζcb ↦ hw ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩⟩, rfl⟩
  · rintro (hwK | ⟨ζ, ⟨hζb, hζnot⟩, rfl⟩)
    · exact hK_sub_Ω hρ0 hρ1 hwK
    · intro ⟨ζ', hζ', heq⟩; have hζ0 : ζ ≠ 0 := fun h0 ↦ hζnot (by rw [h0, mcb0, norm_zero]; exact hρ0.le); have hEq := hg_inj ⟨csb hρ1 hζ'.1, hζ'.2⟩ ⟨hζb, hζ0⟩ heq; exact hζnot (hEq ▸ hζ'.1)
 have hΩ_conn : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → IsConnected (Ω ρ) := by
  intro ρ hρ0 hρ1; let A_img : Set ℂ := g_ext '' (ball (0 : ℂ) 1 \ closedBall 0 ρ)
  have h76 : IsConnected A_img :=
   (isConnected_annulus hρ0 hρ1).image g_ext
    (hg_diff.continuousOn.mono fun ζ ⟨h1, h2⟩ ↦
     ⟨h1, fun h0 ↦ h2 (by rw [mem_singleton_iff.mp h0, mcb0, norm_zero]; exact hρ0.le)⟩)
  let S_real : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : ℂ) ∈ K}
  have hS_ne : S_real.Nonempty := ⟨0, le_rfl, by simpa using h5⟩
  have hS_bdd : BddAbove S_real := by obtain ⟨M, hM⟩ := h61.subset_closedBall (0 : ℂ); refine ⟨M, fun t ⟨ht0, htK⟩ ↦ ?_⟩; have hle := mcb0.mp (hM htK); rwa [nR, aonn ht0] at hle
  let r_max : ℝ := sSup S_real
  have hr_K : (r_max : ℂ) ∈ K := by
   have hcl : (r_max : ℂ) ∈ closure K := by
    rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨t, ⟨ht0, htK⟩, hgt⟩ := exists_lt_of_lt_csSup hS_ne (show r_max - ε < r_max by linarith); have hle : t ≤ r_max := le_csSup hS_bdd ⟨ht0, htK⟩; refine ⟨(t : ℂ), htK, ?_⟩
    rw [dist_eq_norm, ← ofReal_sub, nR,
     aonn (by linarith)]
    linarith
   rwa [hK_closed.closure_eq] at hcl
  have h62 : (r_max : ℂ) ∈ closure A_img := by
   rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hΩ_open hρ0 hρ1) (r_max : ℂ) (hK_sub_Ω hρ0 hρ1 hr_K); let η : ℝ := min (ε / 2) (δ / 2)
   have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ)
   have hmem_Ω : ((r_max + η : ℝ) : ℂ) ∈ Ω ρ := by
    refine hδ_sub ?_
    rw [mem_ball_iff_norm, ← ofReal_sub, show r_max + η - r_max = η by ring,
     nR, aop hη_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
   have h82 : ((r_max + η : ℝ) : ℂ) ∉ K := fun hm ↦ by
    have h0le : 0 ≤ r_max := le_csSup hS_bdd ⟨le_rfl, by simpa using h5⟩; have hle := le_csSup hS_bdd ⟨by linarith, hm⟩; linarith
   have h83 : ((r_max + η : ℝ) : ℂ) ∈ A_img := by rw [hΩ_eq_union hρ0 hρ1] at hmem_Ω; exact hmem_Ω.resolve_left h82
   refine ⟨((r_max + η : ℝ) : ℂ), h83, ?_⟩
   rw [dist_eq_norm, ← ofReal_sub, show r_max - (r_max + η) = -η by ring,
    nR, abs_neg, aop hη_pos]
   exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h29 : IsPreconnected ({(r_max : ℂ)} ∪ A_img) :=
   h76.isPreconnected.subset_closure Set.subset_union_right
    (Set.union_subset (Set.singleton_subset_iff.mpr h62) subset_closure)
  rw [hΩ_eq_union hρ0 hρ1]
  have h77 : K ∪ A_img = K ∪ ({(r_max : ℂ)} ∪ A_img) := by
   ext z; simp only [Set.mem_union, mem_singleton_iff]
   constructor
   · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
   · rintro (h | rfl | h) <;> [exact Or.inl h; exact Or.inl hr_K; exact Or.inr h]
  rw [h77]; exact ⟨⟨0, Or.inl h5⟩, h70.isPreconnected.union (r_max : ℂ) hr_K (Or.inl rfl) h29⟩
 have hΩ_anti : ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → Ω ρ₂ ⊆ Ω ρ₁ := by intro ρ₁ ρ₂ _ hle _ w hw ⟨ζ, hζ, hζw⟩; exact hw ⟨ζ, ⟨closedBall_subset_closedBall hle hζ.1, hζ.2⟩, hζw⟩
 have hΩ_cl_sub : ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 → closure (Ω ρ₂) ⊆ Ω ρ₁ := by
  intro ρ₁ ρ₂ hρ₁ hlt hρ₂ w hw; let V_open : Set ℂ := g_ext '' (ball (0 : ℂ) ρ₂ \ {0}); have hsub_ρ₂ : ball (0 : ℂ) ρ₂ \ {0} ⊆ ball (0 : ℂ) 1 \ {0} := fun _ h ↦ ⟨bsb hρ₂.le h.1, h.2⟩
  have h43 : IsOpen V_open := (open_image_and_invFunOn_differentiableOn (iob.sdiff isClosed_singleton) (hg_diff.mono hsub_ρ₂) (hg_inj.mono hsub_ρ₂)).1
  have h49 : E_set ρ₁ ⊆ V_open := Set.image_mono fun _ h ↦ ⟨csb hlt h.1, h.2⟩
  have h67 : Disjoint V_open (Ω ρ₂) := by
   refine disjoint_left.mpr fun u huV huΩ ↦ ?_
   dsimp only [Ω] at huΩ; obtain ⟨ζ, ⟨hζb, hζ0⟩, hζu⟩ := huV; exact huΩ ⟨ζ, ⟨bscb hζb, hζ0⟩, hζu⟩
  intro hwE1; exact (mem_closure_iff_nhds.mp hw V_open (h43.mem_nhds (h49 hwE1))).not_disjoint h67
 have hRM : ∀ ρ : ℝ, ∃ (ψ_ρ F_ρ : ℂ → ℂ) (R_ρ : ℝ),
  ρ ∈ Ioo (0 : ℝ) 1 →
  0 < R_ρ ∧ DOn ψ_ρ (Ω ρ) ∧ MapsTo ψ_ρ (Ω ρ) (ball 0 1) ∧ InjOn ψ_ρ (Ω ρ) ∧
  ψ_ρ 0 = 0 ∧ deriv ψ_ρ 0 = ((R_ρ⁻¹ : ℝ) : ℂ) ∧
  DOn F_ρ (ball 0 1) ∧ MapsTo F_ρ (ball 0 1) (Ω ρ) ∧ InjOn F_ρ (ball 0 1) ∧
  F_ρ 0 = 0 ∧ deriv F_ρ 0 = (R_ρ : ℂ) ∧
  (∀ z ∈ Ω ρ, F_ρ (ψ_ρ z) = z) ∧ (∀ w ∈ ball (0 : ℂ) 1, ψ_ρ (F_ρ w) = w) := by
  intro ρ
  by_cases hρ : ρ ∈ Ioo (0 : ℝ) 1
  · obtain ⟨ψ_ρ, F_ρ, R_ρ, hsp⟩ := exists_riemann_map_at_zero (hΩ_open hρ.1 hρ.2)
     (hΩ_conn hρ.1 hρ.2) (by simpa [Ω] using h72 hρ.1 hρ.2)
     (by simpa [Ω] using h101 hρ.1 hρ.2) (hK_sub_Ω hρ.1 hρ.2 h5)
    exact ⟨ψ_ρ, F_ρ, R_ρ, fun _ ↦ hsp⟩
  · exact ⟨id, id, 1, fun h ↦ absurd h hρ⟩
 choose ψ_fam F_fam R_conf hfam using hRM
 have h11 : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → 0 < R_conf ρ := fun h ↦ (hfam _ h).1; have hψ_diff : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → DOn (ψ_fam ρ) (Ω ρ) := fun h ↦ (hfam _ h).2.1
 have hψ_maps : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → MapsTo (ψ_fam ρ) (Ω ρ) (ball 0 1) := fun h ↦ (hfam _ h).2.2.1; have hψ_0 : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → ψ_fam ρ 0 = 0 := fun h ↦ (hfam _ h).2.2.2.2.1
 have hψ' : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → deriv (ψ_fam ρ) 0 = (((R_conf ρ)⁻¹ : ℝ) : ℂ) := fun h ↦ (hfam _ h).2.2.2.2.2.1
 have hF_diff : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → DOn (F_fam ρ) (ball 0 1) := fun h ↦ (hfam _ h).2.2.2.2.2.2.1; have hF_maps : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → MapsTo (F_fam ρ) (ball 0 1) (Ω ρ) := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.1
 have hF_inj : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → InjOn (F_fam ρ) (ball 0 1) := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.2.1; have hF_0 : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → F_fam ρ 0 = 0 := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.2.2.1
 have hF' : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → deriv (F_fam ρ) 0 = (R_conf ρ : ℂ) := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.2.2.2.1
 have hFψ : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → ∀ z ∈ Ω ρ, F_fam ρ (ψ_fam ρ z) = z := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.2.2.2.2.1
 have hψF : ∀ {ρ}, ρ ∈ Ioo (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) 1, ψ_fam ρ (F_fam ρ w) = w := fun h ↦ (hfam _ h).2.2.2.2.2.2.2.2.2.2.2.2
 have h19 : ∀ {ρ₁ ρ₂ : ℝ}, ρ₁ ∈ Ioo (0 : ℝ) 1 → ρ₂ ∈ Ioo (0 : ℝ) 1 →
  ρ₁ ≤ ρ₂ → R_conf ρ₂ ≤ R_conf ρ₁ := fun h1 h2 hle ↦
  conformal_radius_le_of_subset (h11 h2) (h11 h1) (hΩ_open h1.1 h1.2)
   (hF_diff h2) (hF_0 h2) (hF' h2) (hψ_diff h1) (hψ_maps h1) (hψ_0 h1) (hψ' h1)
   ((hF_maps h2).mono_right (hΩ_anti h1.1 hle h2.2))
 have h44 : ∀ {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 → 1 ≤ R_conf ρ := fun hρ ↦
  conformal_radius_le_of_subset zlt1 (h11 hρ) (hΩ_open hρ.1 hρ.2)
   (hf_diff.mono h16) hf0 (by simpa using hf'0)
   (hψ_diff hρ) (hψ_maps hρ) (hψ_0 hρ) (hψ' hρ)
   fun z hz ↦ hK_sub_Ω hρ.1 hρ.2 ⟨z, bscb hz, rfl⟩
 have h55 : ∀ M : ℝ, ∃ ρ ∈ Ioo (0 : ℝ) 1, M < R_conf ρ := by
  intro M; let M₁ : ℝ := max M 0 + 1
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have h41 : ContinuousAt Φ_ext 0 := hΦe_diff.continuousOn.continuousAt (iob.mem_nhds (mbs zlt1)); obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.mp h41.tendsto M₁⁻¹ (inv_pos.mpr hM₁_pos)
  let ρ : ℝ := min (1 / 2) (δ / 2); have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (half_pos hδ), by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]⟩
  have h42 : ball (0 : ℂ) M₁ ⊆ Ω ρ := by
   intro w hw ⟨ζ, ⟨hζcb, hζ0⟩, hζw⟩
   have hdist : ‖Φ_ext ζ‖ < M₁⁻¹ := by
    have h := hδ_ball (show dist ζ 0 < δ by
     rw [dist_zero_right]
     exact (mcb0.mp hζcb).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
    rwa [hΦe_0, dist_zero_right] at h
   have hΦpos : 0 < ‖Φ_ext ζ‖ := norm_pos_iff.mpr (hΦe_ne0 ζ ⟨csb hρ_mem.2 hζcb, hζ0⟩)
   have hgt : M₁ < ‖w‖ := by rw [← hζw]; dsimp only [g_ext]; rw [norm_inv]; exact (lt_inv_comm₀ hΦpos hM₁_pos).mp hdist
   linarith [mb0.mp hw]
  have hdm : deriv (fun w : ℂ ↦ (M₁ : ℂ) * w) 0 = (M₁ : ℂ) := by
   have hd : HasDerivAt (fun w : ℂ ↦ (M₁ : ℂ) * w) (M₁ : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (M₁ : ℂ)
   exact hd.deriv
  have hle : M₁ ≤ R_conf ρ := conformal_radius_le_of_subset hM₁_pos (h11 hρ_mem)
   (hΩ_open hρ_mem.1 hρ_mem.2)
   (show DOn (fun w : ℂ ↦ (M₁ : ℂ) * w) (ball 0 1) from (dOnC _).mul dOnI)
   (by simp) hdm
   (hψ_diff hρ_mem) (hψ_maps hρ_mem) (hψ_0 hρ_mem) (hψ' hρ_mem)
   fun z hz ↦ h42 (by
    rw [mb0, norm_mul, nR, aop hM₁_pos]
    nlinarith [mb0.mp hz])
  exact ⟨ρ, hρ_mem, by dsimp only [M₁] at hle; linarith [lml M 0]⟩
 have h21 : ∀ {ρ₀ : ℝ} (_ : 0 < ρ₀) (_ : ρ₀ ≤ 1)
  {a : ℕ → ℝ} (_ : ∀ n, a n ∈ Ioo (0 : ℝ) ρ₀) (_ : Tendsto a atTop (𝓝 ρ₀))
  {c₀ : ℝ} (_ : c₀ ∈ Ioo (0 : ℝ) 1) (_ : ∀ n, c₀ ≤ a n)
  {V : Set ℂ} {ψ_V : ℂ → ℂ} {R_V : ℝ}
  (_ : IsOpen V) (_ : 0 < R_V)
  (_ : DOn ψ_V V) (_ : MapsTo ψ_V V (ball 0 1))
  (_ : ψ_V 0 = 0) (_ : deriv ψ_V 0 = ((R_V⁻¹ : ℝ) : ℂ))
  (_ : interior (⋂ ρ ∈ Ioo (0 : ℝ) ρ₀, Ω ρ) ⊆ V)
  {L : ℝ} (_ : ∀ n, L ≤ R_conf (a n)), L ≤ R_V := by
  intro ρ₀ hρ₀0 hρ₀1 a h15 h17 c₀ hc₀ hac V ψ_V R_V hV hRV hψV_diff hψV_maps hψV_0 hψV' h10 L hL_le
  suffices hs_bound : ∀ s : ℝ, 0 < s → s < 1 → s * L ≤ R_V by
   by_contra hgt; push Not at hgt
   have hL_pos : 0 < L := lt_trans hRV hgt; let s : ℝ := (R_V / L + 1) / 2
   have hs0 : 0 < s := by have := div_pos hRV hL_pos; dsimp only [s]; linarith
   have hs1 : s < 1 := by have := (div_lt_one hL_pos).mpr hgt; dsimp only [s]; linarith
   have h1 := hs_bound s hs0 hs1
   have h2 : s * L = (R_V + L) / 2 := by dsimp only [s]; field_simp [hL_pos.ne']
   linarith
  intro s hs0 hs1; let B : ℝ := R_conf c₀; have h91 : 0 < B := h11 hc₀; have h4 : ∀ n, a n ∈ Ioo (0 : ℝ) 1 := fun n ↦ ⟨(h15 n).1, lt_of_lt_of_le (h15 n).2 hρ₀1⟩
  have h85 : ∀ n, R_conf (a n) ≤ B := fun n ↦ h19 hc₀ (h4 n) (hac n); let M_s : ℝ := B * (1 - s)⁻¹ ^ 12
  have h86 : 0 ≤ M_s := by
   have h1ms : 0 < 1 - s := by linarith
   dsimp only [M_s]; positivity
  have hF_bdd : ∀ n, ∀ z ∈ ball (0 : ℂ) s, ‖F_fam (a n) z‖ ≤ M_s := by
   intro n z hz; have han := h4 n; have h18 : 0 < R_conf (a n) := h11 han; let gn : ℂ → ℂ := fun w ↦ ((R_conf (a n))⁻¹ : ℂ) * F_fam (a n) w
   have h99 : ClassS gn := by
    refine ⟨(dOnC _).mul (hF_diff han), fun w₁ hw₁ w₂ hw₂ heq ↦ (hF_inj han) hw₁ hw₂
      (mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast h18.ne')) heq),
     by simp [gn, hF_0 han], ?_⟩
    have hd := (((hF_diff han).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt.const_mul ((R_conf (a n))⁻¹ : ℂ)).deriv; dsimp only [gn]; rw [hd, hF' han]; exact inv_mul_cancel₀ (by exact_mod_cast h18.ne')
   have hkb := (koebe_distortion_bounds h99 (bsb hs1.le hz)).2.2.1
   have h54 : ‖gn z‖ = (R_conf (a n))⁻¹ * ‖F_fam (a n) z‖ := by dsimp only [gn]; rw [norm_mul, norm_inv, nR, aop h18]
   rw [h54] at hkb
   have h90 : ‖F_fam (a n) z‖ ≤ R_conf (a n) * (‖z‖ * (1 - ‖z‖)⁻¹ ^ 12) := by have := mll hkb h18.le; rwa [← mul_assoc, mul_inv_cancel₀ h18.ne', one_mul] at this
   have h92 : ‖z‖ < s := mb0.mp hz
   have h1ms : 0 < 1 - s := by linarith
   have h63 : (1 - ‖z‖)⁻¹ ^ 12 ≤ (1 - s)⁻¹ ^ 12 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ h1ms (by linarith)) 12
   calc ‖F_fam (a n) z‖ ≤ R_conf (a n) * (‖z‖ * (1 - ‖z‖)⁻¹ ^ 12) := h90
     _ ≤ B * (1 * (1 - s)⁻¹ ^ 12) := by
         refine mul_le_mul (h85 n) ?_ (by positivity) h91.le
         exact mul_le_mul (h92.le.trans hs1.le) h63 (by positivity) zle1
     _ = M_s := by dsimp only [M_s]; ring
  obtain ⟨φ, F_lim, hφ_mono, hF_tend⟩ := montel_subseq iob h86
   (fun n ↦ (hF_diff (h4 n)).mono (bsb hs1.le)) hF_bdd
  have h14 : DOn F_lim (ball 0 s) := hF_tend.differentiableOn (Eventually.of_forall fun n ↦ (hF_diff (h4 (φ n))).mono (bsb hs1.le)) iob
  have h71 : F_lim 0 = 0 := by
   have ht := hF_tend.tendsto_at (mbs hs0)
   have hconst0 : (fun n ↦ F_fam (a (φ n)) 0) = fun _ ↦ (0 : ℂ) := by ext n; exact hF_0 (h4 (φ n))
   dsimp only [Function.comp_apply] at ht; rw [hconst0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have h12 := (hF_tend.deriv (Eventually.of_forall fun n ↦ (hF_diff (h4 (φ n))).mono (bsb hs1.le)) iob).tendsto_at (mbs hs0)
  have h81 : (fun n ↦ (deriv (F_fam (a (φ n))) 0).re) = fun n ↦ R_conf (a (φ n)) := by ext n; rw [hF' (h4 (φ n)), ofReal_re]
  have h78 : Tendsto (fun n ↦ R_conf (a (φ n))) atTop (𝓝 (deriv F_lim 0).re) := by have h := continuous_re.continuousAt.tendsto.comp h12; simpa only [Function.comp_def, h81] using h
  have hFlim'_re_ge : L ≤ (deriv F_lim 0).re := ge_of_tendsto h78 (Eventually.of_forall fun n ↦ hL_le (φ n))
  have h47 : (deriv F_lim 0).im = 0 := by
   have h79 := continuous_im.continuousAt.tendsto.comp h12
   have h0 : (fun n ↦ (deriv (F_fam (a (φ n))) 0).im) = fun _ ↦ (0 : ℝ) := by ext n; rw [hF' (h4 (φ n)), ofReal_im]
   simp only [Function.comp_def, h0] at h79; exact tendsto_nhds_unique h79 tendsto_const_nhds
  have h24 : 0 < (deriv F_lim 0).re := by
   have hge1 : 1 ≤ (deriv F_lim 0).re := ge_of_tendsto h78
    (Eventually.of_forall fun n ↦ h44 (h4 (φ n)))
   linarith
  have h46 : InjOn F_lim (ball 0 s) := by
   have h26 : IsConnected (ball (0 : ℂ) s) := ⟨⟨0, mbs hs0⟩, (convex_ball (0 : ℂ) s).isPreconnected⟩
   rcases hurwitz_injOn_or_const iob h26
    (fun n ↦ (hF_diff (h4 (φ n))).mono (bsb hs1.le))
    (fun n ↦ (hF_inj (h4 (φ n))).mono (bsb hs1.le))
    hF_tend with hinj | ⟨c, hc⟩
   · exact hinj
   · exfalso
     have hd0 : deriv F_lim 0 = 0 := by have hev : F_lim =ᶠ[𝓝 0] fun _ ↦ c := Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs hs0)) hc; rw [hev.deriv_eq, deriv_const]
     rw [hd0, zero_re] at h24; linarith
  have h38 : IsOpen (F_lim '' ball 0 s) := (open_image_and_invFunOn_differentiableOn iob h14 h46).1
  have h20 : F_lim '' ball (0 : ℂ) s ⊆ ⋂ ρ ∈ Ioo (0 : ℝ) ρ₀, Ω ρ := by
   rintro _ ⟨w, hw, rfl⟩; simp only [mem_iInter]; intro ρ ⟨hρ1, hρ2⟩; let ρ' : ℝ := (ρ + ρ₀) / 2
   have hρ'_gt : ρ < ρ' := by dsimp only [ρ']; linarith
   have hρ'_lt : ρ' < ρ₀ := by dsimp only [ρ']; linarith
   have h100 : ∀ᶠ k in atTop, ρ' < a (φ k) := (h17.comp hφ_mono.tendsto_atTop).eventually (Ioi_mem_nhds hρ'_lt)
   have hcl : F_lim w ∈ closure (Ω ρ') := by
    refine mem_closure_of_tendsto (hF_tend.tendsto_at hw) ?_
    filter_upwards [h100] with k hk
    exact hΩ_anti (by linarith) hk.le (h4 (φ k)).2 (hF_maps (h4 (φ k)) (bsb hs1.le hw))
   exact hΩ_cl_sub hρ1 hρ'_gt (lt_of_lt_of_le hρ'_lt hρ₀1) hcl
  have h28 : MapsTo (fun w : ℂ ↦ F_lim ((s : ℂ) * w)) (ball 0 1) V := by
   intro w hw
   have hsw : (s : ℂ) * w ∈ ball (0 : ℂ) s := by rw [mb0, norm_mul, nR, aop hs0]; nlinarith [mb0.mp hw]
   exact h10 (interior_maximal h20 h38 ⟨(s : ℂ) * w, hsw, rfl⟩)
  have h48 : deriv F_lim 0 = ((deriv F_lim 0).re : ℂ) := by apply Complex.ext <;> simp [h47]
  have h9 : DOn (fun w : ℂ ↦ F_lim ((s : ℂ) * w)) (ball 0 1) :=
   h14.comp ((dOnC _).mul dOnI) fun w hw ↦ by
    rw [mb0, norm_mul, nR, aop hs0]; nlinarith [mb0.mp hw]
  have h6 : deriv (fun w : ℂ ↦ F_lim ((s : ℂ) * w)) 0 = ((s * (deriv F_lim 0).re : ℝ) : ℂ) := by
   have hd1 : HasDerivAt F_lim (deriv F_lim 0) ((s : ℂ) * 0) := by rw [mul_zero]; exact (h14.differentiableAt (iob.mem_nhds (mbs hs0))).hasDerivAt
   have hd2 : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ)
   have hcomp : HasDerivAt (fun w : ℂ ↦ F_lim ((s : ℂ) * w)) (deriv F_lim 0 * (s : ℂ)) 0 := hd1.comp 0 hd2
   rw [hcomp.deriv]; conv_lhs => rw [h48]
   push_cast; ring
  have hle_RV := conformal_radius_le_of_subset (mul_pos hs0 h24) hRV hV
   h9 (by simp [h71]) h6 hψV_diff hψV_maps hψV_0 hψV' h28
  nlinarith
 have h31 : ∀ ε : ℝ, 0 < ε → ∃ ρ ∈ Ioo (0 : ℝ) 1, R_conf ρ < 1 + ε := by
  intro ε hε; by_contra hall; push Not at hall; let a : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have h15 : ∀ n, a n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
   have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
   have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
   have h3 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h1; exact ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have h17 : Tendsto a atTop (𝓝 1) := by
   have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1); refine h.congr fun n ↦ ?_; dsimp only [Function.comp_apply]; push_cast; ring_nf
   simpa [a] using tendsto_const_nhds.sub h0
  have h10 : interior (⋂ ρ ∈ Ioo (0 : ℝ) 1, Ω ρ) ⊆ f '' ball (0 : ℂ) 1 := by
   rw [← h88]; refine interior_mono fun w hw ↦ ?_; by_contra hwK; have hwKc : w ∈ Kᶜ := hwK; rw [← h22] at hwKc; obtain ⟨ζ, ⟨hζb, hζ0⟩, rfl⟩ := hwKc; let ρ : ℝ := (‖ζ‖ + 1) / 2
   have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [ρ]; linarith [nnn ζ], by dsimp only [ρ]; linarith [mb0.mp hζb]⟩
   have h96 : g_ext ζ ∈ Ω ρ := mem_iInter.mp (mem_iInter.mp hw ρ) hρ_mem; exact h96 ⟨ζ, ⟨mcb0.mpr (by dsimp only [ρ]; linarith [mb0.mp hζb]), hζ0⟩, rfl⟩
  have h34 : MapsTo (Function.invFunOn f (ball 0 1)) (f '' ball 0 1) (ball 0 1) := fun _ hw ↦ Function.invFunOn_mem hw
  have h64 : Function.invFunOn f (ball 0 1) 0 = 0 :=
   (hf_inj.mono h16) (Function.invFunOn_mem h7) (mbs zlt1)
    ((Function.invFunOn_eq h7).trans hf0.symm)
  have h65 : deriv (Function.invFunOn f (ball 0 1)) 0 = ((1⁻¹ : ℝ) : ℂ) := by have h := hfinv_deriv 0 (mbs zlt1); rw [hf0, hf'0] at h; simpa using h
  have hle := h21 zlt1 le_rfl h15 h17 (c₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
   (fun n ↦ by
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h1
    dsimp only [a]; linarith)
   hf_open zlt1 hfinv_diff h34 h64 h65 h10
   (L := 1 + ε) fun n ↦ hall (a n) (h15 n)
  linarith
 have h69 : ContinuousOn R_conf (Ioo (0 : ℝ) 1) := by
  intro ρ₀ hρ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have h97 : ∃ δ₁ > 0, ∀ ρ ∈ Ioo (0 : ℝ) 1, ρ₀ - δ₁ < ρ → ρ ≤ ρ₀ → R_conf ρ < R_conf ρ₀ + ε := by
   by_contra hno
   push Not at hno
   have hseq : ∀ n : ℕ, ∃ ρ ∈ Ioo (0 : ℝ) ρ₀, ρ₀ - ρ₀ / ((n : ℝ) + 2) < ρ ∧ R_conf ρ₀ + ε ≤ R_conf ρ := by
    intro n; have hδ : 0 < ρ₀ / ((n : ℝ) + 2) := div_pos hρ₀.1 (by positivity); obtain ⟨ρ, hρ1, hρ_gt, hρ_le, hR_ge⟩ := hno (ρ₀ / ((n : ℝ) + 2)) hδ
    have hρ_lt : ρ < ρ₀ := lt_of_le_of_ne hρ_le fun heq ↦ by rw [heq] at hR_ge; linarith
    exact ⟨ρ, ⟨hρ1.1, hρ_lt⟩, hρ_gt, hR_ge⟩
   choose a h15 ha_gt ha_R using hseq
   have h17 : Tendsto a atTop (𝓝 ρ₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
     (g := fun n : ℕ ↦ ρ₀ - ρ₀ / ((n : ℝ) + 2)) (h := fun _ ↦ ρ₀) ?_ tendsto_const_nhds
     (fun n ↦ (ha_gt n).le) (fun n ↦ (h15 n).2.le)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
     have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1); refine h.congr fun n ↦ ?_; dsimp only [Function.comp_apply]; push_cast; ring_nf
    have hmul : Tendsto (fun n : ℕ ↦ ρ₀ * (1 / ((n : ℝ) + 2))) atTop (𝓝 (ρ₀ * 0)) := tendsto_const_nhds.mul h0; simp only [mul_zero, mul_one_div] at hmul; simpa using tendsto_const_nhds.sub hmul
   have h10 : interior (⋂ ρ ∈ Ioo (0 : ℝ) ρ₀, Ω ρ) ⊆ Ω ρ₀ := by
    intro w hw ⟨ζ, ⟨hζcb, hζ0⟩, hζw⟩; obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have h66 : ContinuousAt g_ext ζ := hg_diff.continuousOn.continuousAt ((iob.sdiff isClosed_singleton).mem_nhds ⟨csb hρ₀.2 hζcb, hζ0⟩)
    obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp h66.tendsto δ hδ; let t : ℝ := max (1 / 2) (1 - η / (2 * (‖ζ‖ + 1))); have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (lml _ _)
    have ht1 : t < 1 := by
     have hq : 0 < η / (2 * (‖ζ‖ + 1)) := by positivity
     exact max_lt (by norm_num) (by linarith)
    have hdist_ζ : dist ((t : ℂ) * ζ) ζ < η := by
     rw [dist_eq_norm, show (t : ℂ) * ζ - ζ = (((t - 1 : ℝ) : ℂ)) * ζ by push_cast; ring,
      norm_mul, nR, abs_of_neg (by linarith), neg_sub]
     have hle1 : 1 - t ≤ η / (2 * (‖ζ‖ + 1)) := by have : 1 - η / (2 * (‖ζ‖ + 1)) ≤ t := lmr _ _; linarith
     have hpos : 0 < 2 * (‖ζ‖ + 1) := by positivity
     calc (1 - t) * ‖ζ‖ ≤ (η / (2 * (‖ζ‖ + 1))) * ‖ζ‖ := mul_le_mul_of_nonneg_right hle1 (nnn ζ)
       _ < η := by rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith [nnn ζ]
    have h84 : g_ext ((t : ℂ) * ζ) ∈ ball w δ := by rw [mem_ball, ← hζw]; exact hη_ball hdist_ζ
    have htζ_lt : ‖(t : ℂ) * ζ‖ < ρ₀ := by rw [norm_mul, nR, aop ht0]; have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0; nlinarith [mcb0.mp hζcb]
    let ρ₁ : ℝ := (‖(t : ℂ) * ζ‖ + ρ₀) / 2
    have hρ₁_mem : ρ₁ ∈ Ioo (0 : ℝ) ρ₀ :=
     ⟨by dsimp only [ρ₁]; linarith [nnn ((t : ℂ) * ζ)], by dsimp only [ρ₁]; linarith⟩
    have hin_Ω : g_ext ((t : ℂ) * ζ) ∈ Ω ρ₁ := mem_iInter.mp (mem_iInter.mp (interior_subset (hδ_sub h84)) ρ₁) hρ₁_mem; have htζ_ne : (t : ℂ) * ζ ≠ 0 := mul_ne_zero (by exact_mod_cast ht0.ne') hζ0
    exact hin_Ω ⟨(t : ℂ) * ζ, ⟨mcb0.mpr (by dsimp only [ρ₁]; linarith), htζ_ne⟩, rfl⟩
   have hle := h21 hρ₀.1 hρ₀.2.le h15 h17 (c₀ := ρ₀ / 2)
    ⟨half_pos hρ₀.1, by linarith [hρ₀.2]⟩
    (fun n ↦ by
     have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
     have h2 : ρ₀ / ((n : ℝ) + 2) ≤ ρ₀ / 2 := div_le_div_of_nonneg_left hρ₀.1.le two_pos h1
     linarith [ha_gt n])
    (hΩ_open hρ₀.1 hρ₀.2) (h11 hρ₀) (hψ_diff hρ₀) (hψ_maps hρ₀) (hψ_0 hρ₀) (hψ' hρ₀)
    h10 (L := R_conf ρ₀ + ε) ha_R
   linarith
  have h80 : ∃ δ₂ > 0, ∀ ρ ∈ Ioo (0 : ℝ) 1, ρ₀ ≤ ρ → ρ < ρ₀ + δ₂ → R_conf ρ₀ - ε < R_conf ρ := by
   have h32 : 0 < R_conf ρ₀ := h11 hρ₀; let s : ℝ := max (1 / 2) (1 - ε / (2 * R_conf ρ₀)); have h39 : 0 < s := lt_of_lt_of_le (by norm_num) (lml _ _)
   have h60 : s < 1 := by
    have hq : 0 < ε / (2 * R_conf ρ₀) := by positivity
    exact max_lt (by norm_num) (by linarith)
   let C_s : Set ℂ := F_fam ρ₀ '' closedBall (0 : ℂ) s
   have h58 : IsCompact C_s :=
    (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
     ((hF_diff hρ₀).continuousOn.mono (csb h60))
   have h75 : C_s ⊆ ⋃ (ρ : {x : ℝ // x ∈ Ioo ρ₀ 1}), Ω ρ.1 := by
    rintro _ ⟨w, hw, rfl⟩; have hwΩ : F_fam ρ₀ w ∈ Ω ρ₀ := hF_maps hρ₀ (csb h60 hw); rw [hΩ_eq_union hρ₀.1 hρ₀.2] at hwΩ; rcases hwΩ with hwK | ⟨ζ, ⟨hζb, hζnot⟩, hζw⟩
    · refine mem_iUnion.mpr ⟨⟨(ρ₀ + 1) / 2, by linarith [hρ₀.2], by linarith [hρ₀.2]⟩, ?_⟩
      exact hK_sub_Ω (by linarith [hρ₀.1]) (by linarith [hρ₀.2]) hwK
    · have hgt : ρ₀ < ‖ζ‖ := not_le.mp (by simpa [mcb0] using hζnot); let ρ₁ : ℝ := (ρ₀ + ‖ζ‖) / 2
      have hρ₁_mem : ρ₁ ∈ Ioo ρ₀ 1 := ⟨by dsimp only [ρ₁]; linarith, by dsimp only [ρ₁]; linarith [mb0.mp hζb]⟩; refine mem_iUnion.mpr ⟨⟨ρ₁, hρ₁_mem⟩, ?_⟩; rw [hΩ_eq_union (lt_trans hρ₀.1 hρ₁_mem.1) hρ₁_mem.2]; right
      exact ⟨ζ, ⟨hζb, fun hm ↦ by have := mcb0.mp hm; dsimp only [ρ₁] at this; linarith⟩, hζw⟩
   obtain ⟨T_fin, hT_cov⟩ := h58.elim_finite_subcover
    (fun ρ : {x : ℝ // x ∈ Ioo ρ₀ 1} ↦ Ω ρ.1)
    (fun ρ ↦ hΩ_open (lt_trans hρ₀.1 ρ.2.1) ρ.2.2) h75
   let ρ_min : ℝ := if hT : T_fin.Nonempty then T_fin.inf' hT (fun x ↦ x.1) else (ρ₀ + 1) / 2
   have hρmin_gt : ρ₀ < ρ_min := by
    dsimp only [ρ_min]; split_ifs with hT
    · exact (Finset.lt_inf'_iff hT).mpr fun x _ ↦ x.2.1
    · linarith [hρ₀.2]
   have hρmin_lt : ρ_min < 1 := by
    dsimp only [ρ_min]; split_ifs with hT
    · obtain ⟨x, hx⟩ := hT; exact lt_of_le_of_lt (inf'_le (fun y : {x : ℝ // x ∈ Ioo ρ₀ 1} ↦ y.1) hx) x.2.2
    · linarith [hρ₀.2]
   have h74 : C_s ⊆ Ω ρ_min := by
    intro w hw; have hmem := hT_cov hw; simp only [mem_iUnion] at hmem; obtain ⟨x, hxT, hwx⟩ := hmem; have hTne : T_fin.Nonempty := ⟨x, hxT⟩
    have hle : ρ_min ≤ x.1 := by dsimp only [ρ_min]; rw [dif_pos hTne]; exact inf'_le (fun y : {x : ℝ // x ∈ Ioo ρ₀ 1} ↦ y.1) hxT
    exact hΩ_anti (lt_trans hρ₀.1 hρmin_gt) hle x.2.2 hwx
   refine ⟨ρ_min - ρ₀, sub_pos.mpr hρmin_gt, fun ρ hρ hge hlt ↦ ?_⟩
   have hmaps_ρ : MapsTo (fun w : ℂ ↦ F_fam ρ₀ ((s : ℂ) * w)) (ball 0 1) (Ω ρ) := fun w hw ↦ by
    have hsw : (s : ℂ) * w ∈ closedBall (0 : ℂ) s := by rw [mcb0, norm_mul, nR, aop h39]; nlinarith [mb0.mp hw]
    exact hΩ_anti hρ.1 (by linarith) hρmin_lt (h74 ⟨(s : ℂ) * w, hsw, rfl⟩)
   have h9 : DOn (fun w : ℂ ↦ F_fam ρ₀ ((s : ℂ) * w)) (ball 0 1) :=
    (hF_diff hρ₀).comp ((dOnC _).mul dOnI) fun w hw ↦ by
     rw [mb0, norm_mul, nR, aop h39]; nlinarith [mb0.mp hw]
   have h6 : deriv (fun w : ℂ ↦ F_fam ρ₀ ((s : ℂ) * w)) 0 = ((s * R_conf ρ₀ : ℝ) : ℂ) := by
    have hd1 : HasDerivAt (F_fam ρ₀) (R_conf ρ₀ : ℂ) ((s : ℂ) * 0) := by rw [mul_zero, ← hF' hρ₀]; exact ((hF_diff hρ₀).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ F_fam ρ₀ ((s : ℂ) * w)) ((R_conf ρ₀ : ℂ) * (s : ℂ)) 0 := hd1.comp 0 hd2; rw [hcomp.deriv]; push_cast; ring
   have h98 := conformal_radius_le_of_subset (mul_pos h39 h32) (h11 hρ)
    (hΩ_open hρ.1 hρ.2) h9 (by simp [hF_0 hρ₀]) h6
    (hψ_diff hρ) (hψ_maps hρ) (hψ_0 hρ) (hψ' hρ) hmaps_ρ
   have h95 : 1 - ε / (2 * R_conf ρ₀) ≤ s := lmr _ _
   have hmul_gt : R_conf ρ₀ - ε < s * R_conf ρ₀ := by
    have h1 : (1 - ε / (2 * R_conf ρ₀)) * R_conf ρ₀ = R_conf ρ₀ - ε / 2 := by field_simp [h32.ne']
    have h2 := mul_le_mul_of_nonneg_right h95 h32.le; linarith
   linarith
  obtain ⟨δ₁, hδ₁, hL⟩ := h97; obtain ⟨δ₂, hδ₂, hR_r⟩ := h80; refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ρ hρ hdist ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : ρ₀ - δ₁ < ρ := by linarith [min_le_left δ₁ δ₂]
  have h2 : ρ < ρ₀ + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rcases le_total ρ ρ₀ with hle | hge
  · have hge_R := h19 hρ hρ₀ hle; have hlt_R := hL ρ hρ h1 hle; constructor <;> linarith
  · have h98 := h19 hρ₀ hρ hge; have hgt_R := hR_r ρ hρ hge h2; constructor <;> linarith
 have hexists_ρ : ∀ t : ℝ, 0 < t → ∃ ρ ∈ Ioo (0 : ℝ) 1, R_conf ρ = Real.exp t := by
  intro t ht; obtain ⟨ρ_lo, hρlo, hgt⟩ := h55 (Real.exp t); have hexp_gt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht; obtain ⟨ρ_hi, hρhi, hlt⟩ := h31 (Real.exp t - 1) (by linarith)
  have hlt' : R_conf ρ_hi < Real.exp t := by linarith
  have hle_ρ : ρ_lo ≤ ρ_hi := by
   by_contra hlt_ρ; push Not at hlt_ρ
   have := h19 hρhi hρlo hlt_ρ.le; linarith
  have h33 : Set.Icc ρ_lo ρ_hi ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨lt_of_lt_of_le hρlo.1 hx.1, lt_of_le_of_lt hx.2 hρhi.2⟩
  have h52 : Real.exp t ∈ R_conf '' Set.Icc ρ_lo ρ_hi := intermediate_value_Icc' hle_ρ (h69.mono h33) ⟨hlt'.le, hgt.le⟩; obtain ⟨ρ, hρ_icc, hρ_eq⟩ := h52; exact ⟨ρ, h33 hρ_icc, hρ_eq⟩
 let F : ℝ → ℂ → ℂ := fun t ↦ if ht : 0 < t then F_fam (hexists_ρ t ht).choose else f; let ψ : ℝ → ℂ → ℂ := fun t ↦ if ht : 0 < t then ψ_fam (hexists_ρ t ht).choose else Function.invFunOn f (ball 0 1)
 have h25 : ∀ t : ℝ, ∀ ht : 0 < t, F t '' ball (0 : ℂ) 1 = Ω (hexists_ρ t ht).choose := by
  intro t ht; have hρ := (hexists_ρ t ht).choose_spec.1; dsimp only [F]; rw [dif_pos ht]; refine Subset.antisymm (hF_maps hρ).image_subset fun w hw ↦ ?_; exact ⟨ψ_fam _ w, hψ_maps hρ hw, hFψ hρ w hw⟩
 refine ⟨F, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro z _; simp [F]
 · intro t _; dsimp only [F]; split_ifs with ht
   · exact hF_diff (hexists_ρ t ht).choose_spec.1
   · exact hf_diff.mono h16
 · intro t _; dsimp only [F]; split_ifs with ht
   · exact hF_inj (hexists_ρ t ht).choose_spec.1
   · exact hf_inj.mono h16
 · intro t _; dsimp only [F]; split_ifs with ht
   · exact hF_0 (hexists_ρ t ht).choose_spec.1
   · exact hf0
 · intro t ht0; dsimp only [F]; split_ifs with ht
   · rw [hF' (hexists_ρ t ht).choose_spec.1, (hexists_ρ t ht).choose_spec.2]
   · have h93 : t = 0 := le_antisymm (not_lt.mp ht) ht0; subst h93; simpa using hf'0
 · intro t _; dsimp only [ψ]; split_ifs with ht
   · rw [h25 t ht]; exact hψ_diff (hexists_ρ t ht).choose_spec.1
   · rw [show F t = f from dif_neg ht]; exact hfinv_diff
 · intro t _; dsimp only [ψ]; split_ifs with ht
   · rw [h25 t ht]; exact hψ_maps (hexists_ρ t ht).choose_spec.1
   · rw [show F t = f from dif_neg ht]; exact fun _ hw ↦ Function.invFunOn_mem hw
 · intro t _ z hz; dsimp only [F, ψ]; split_ifs with ht
   · exact hψF (hexists_ρ t ht).choose_spec.1 z hz
   · exact (hf_inj.mono h16) (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz
      (Function.invFunOn_eq ⟨z, hz, rfl⟩)
 · intro t _ w hw; dsimp only [F, ψ] at hw ⊢; split_ifs with ht
   · rw [dif_pos ht] at hw; exact hFψ (hexists_ρ t ht).choose_spec.1 w ((hF_maps (hexists_ρ t ht).choose_spec.1).image_subset hw)
   · rw [dif_neg ht] at hw; exact Function.invFunOn_eq hw
 · intro s t hs0 hst; rcases eq_or_lt_of_le hst with rfl | hlt
   · exact Subset.rfl
   · have ht : 0 < t := lt_of_le_of_lt hs0 hlt; rw [h25 t ht]
     by_cases hs : 0 < s
     · rw [h25 s hs]; have hρs := (hexists_ρ s hs).choose_spec.1; have hρt := (hexists_ρ t ht).choose_spec.1
       have hR_lt : R_conf (hexists_ρ s hs).choose < R_conf (hexists_ρ t ht).choose := by rw [(hexists_ρ s hs).choose_spec.2, (hexists_ρ t ht).choose_spec.2]; exact Real.exp_lt_exp.mpr hlt
       have hρ_le : (hexists_ρ t ht).choose ≤ (hexists_ρ s hs).choose := by
        by_contra hgt; push Not at hgt
        have := h19 hρs hρt hgt.le; linarith
       exact hΩ_anti hρt.1 hρ_le hρs.2
     · rw [show F s = f from dif_neg hs]; have hρt := (hexists_ρ t ht).choose_spec.1; exact (Set.image_mono bscb).trans (hK_sub_Ω hρt.1 hρt.2)

lemma exp_neg_taylor_bounds {h : ℝ} (hh0 : 0 ≤ h) (_hh1 : h ≤ 1) :
 1 - h ≤ Real.exp (-h) ∧
 Real.exp (-h) ≤ 1 - h + h ^ 2 / 2 ∧
 1 - h + h ^ 2 / 2 - h ^ 3 / 6 ≤ Real.exp (-h) := by
 have h1 : ∀ s : ℝ, 0 ≤ s → 1 - s ≤ Real.exp (-s) := fun s _ ↦ by
  have := Real.add_one_le_exp (-s); linarith
 have h4 : ∀ s : ℝ, 1 - Real.exp (-s) = ∫ u in (0 : ℝ)..s, Real.exp (-u) := by
  intro s
  have hd : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u := by
   intro u _; have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).fun_neg; exact (hneg.exp.fun_neg).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 s); simp only [neg_zero, Real.exp_zero] at h; linarith
 have h2 : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  intro s hs
  have hint_ge : ∫ u in (0 : ℝ)..s, (1 - u) ≤ ∫ u in (0 : ℝ)..s, Real.exp (-u) :=
   intervalIntegral.integral_mono_on hs ((by fun_prop : Continuous _).intervalIntegrable 0 s)
    ((by fun_prop : Continuous _).intervalIntegrable 0 s) fun u hu ↦ h1 u hu.1
  have hval : ∫ u in (0 : ℝ)..s, (1 - u) = s - s ^ 2 / 2 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := by intro u _; have h := (hasDerivAt_id u).fun_sub (((hasDerivAt_id u).fun_pow 2).div_const 2); exact h.congr_deriv (by simp)
   have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 s); simpa using h
  linarith [h4 s]
 have h3 : 1 - h + h ^ 2 / 2 - h ^ 3 / 6 ≤ Real.exp (-h) := by
  have hint_le : ∫ u in (0 : ℝ)..h, Real.exp (-u) ≤ ∫ u in (0 : ℝ)..h, (1 - u + u ^ 2 / 2) :=
   intervalIntegral.integral_mono_on hh0 ((by fun_prop : Continuous _).intervalIntegrable 0 h)
    ((by fun_prop : Continuous _).intervalIntegrable 0 h) fun u hu ↦ h2 u hu.1
  have hval : ∫ u in (0 : ℝ)..h, (1 - u + u ^ 2 / 2) = h - h ^ 2 / 2 + h ^ 3 / 6 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) h, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 6) (1 - u + u ^ 2 / 2) u := by
    intro u _
    have h := ((hasDerivAt_id u).fun_sub (((hasDerivAt_id u).fun_pow 2).div_const 2)).fun_add
     (((hasDerivAt_id u).fun_pow 3).div_const 6)
    exact h.congr_deriv (by simp; ring)
   have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 h); simpa using h
  linarith [h4 h]
 exact ⟨h1 h hh0, h2 h hh0, h3⟩

lemma norm_clog_sub_sub_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
 ‖log w - (w - 1)‖ ≤ 2 * ‖w - 1‖ ^ 2 := by
 have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * (w - 1) ∈ slitPlane := by
  intro t ⟨ht0, ht1⟩; apply mem_slitPlane_iff.mpr; left; have hre_ge : -‖w - 1‖ ≤ (w - 1).re := (abs_le.mp (arln _)).1; simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [nnn (w - 1)]
 have hnorm_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * (w - 1)‖ := by
  intro t ⟨ht0, ht1⟩; have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * (w - 1))); rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, nR, aonn ht0] at h1; nlinarith [nnn (w - 1)]
 have hftc : log w - (w - 1) = ∫ t in (0 : ℝ)..1, -((t : ℂ) * (w - 1) ^ 2) / (1 + (t : ℂ) * (w - 1)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
   HasDerivAt (fun s : ℝ ↦ log (1 + (s : ℂ) * (w - 1)) - (s : ℂ) * (w - 1))
    (-((t : ℂ) * (w - 1) ^ 2) / (1 + (t : ℂ) * (w - 1))) t := by
   intro t ht; rw [Set.uIcc_of_le zle1] at ht
   have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * (w - 1)) (w - 1) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (w - 1)).const_add 1
   have hlog : HasDerivAt (fun s : ℝ ↦ log (1 + (s : ℂ) * (w - 1)))
    ((w - 1) / (1 + (t : ℂ) * (w - 1))) t :=
    ((hasDerivAt_log (hslit t ht)).comp t hlin).congr_deriv
     (div_eq_inv_mul (w - 1) (1 + (t : ℂ) * (w - 1))).symm
   have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (w - 1)) (w - 1) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const (w - 1)
   have hne : 1 + (t : ℂ) * (w - 1) ≠ 0 := slitPlane_ne_zero (hslit t ht); exact (hlog.fun_sub h2).congr_deriv (by rw [div_sub' hne]; congr 1; ring)
  have hcont : ContinuousOn (fun t : ℝ ↦ -((t : ℂ) * (w - 1) ^ 2) / (1 + (t : ℂ) * (w - 1)))
   (uIcc 0 1) := by
   rw [Set.uIcc_of_le zle1]
   refine ((continuous_ofReal.continuousOn.mul cOnC).neg).div
    (cOnC.add (continuous_ofReal.continuousOn.mul cOnC))
    fun t ht ↦ slitPlane_ne_zero (hslit t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable; simpa using h.symm
 rw [hftc]
 have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖w - 1‖ ^ 2)
  (a := (0 : ℝ)) (b := 1)
  (f := fun t : ℝ ↦ -((t : ℂ) * (w - 1) ^ 2) / (1 + (t : ℂ) * (w - 1))) fun t ht ↦ by
   rw [uIoc_of_le zle1] at ht; rw [norm_div, norm_neg, norm_mul, nR, aonn ht.1.le, norm_pow]; have hge := hnorm_ge t ⟨ht.1.le, ht.2⟩; rw [div_le_iff₀ (by linarith)]
   have h1 : t * ‖w - 1‖ ^ 2 ≤ ‖w - 1‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖w - 1‖]
   nlinarith [sq_nonneg ‖w - 1‖]
 simpa using hbound

lemma caratheodory_harnack_bound {u : ℂ → ℂ} (hu_diff : DOn u (ball 0 1))
 (hu0 : u 0 = 1) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (u z).re)
 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
 ‖u z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
 let w : ℂ → ℂ := fun ζ ↦ (u ζ - 1) / (u ζ + 1)
 have h1 : ∀ ζ ∈ ball (0 : ℂ) 1, u ζ + 1 ≠ 0 := fun ζ hζ h0 ↦ by
  have := congr_arg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith [hre ζ hζ]
 have h4 : DOn w (ball 0 1) := (hu_diff.sub (dOnC 1)).div (hu_diff.add (dOnC 1)) h1
 have h3 : MapsTo w (ball 0 1) (closedBall 0 1) := by
  intro ζ hζ; rw [mcb0, norm_div, div_le_one (norm_pos_iff.mpr (h1 ζ hζ))]
  have hdiff_sq : ‖u ζ + 1‖ ^ 2 - ‖u ζ - 1‖ ^ 2 = 4 * (u ζ).re := by rw [Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]; ring
  nlinarith [hre ζ hζ, nnn (u ζ - 1), nnn (u ζ + 1)]
 have hw_le : ‖w z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball h4 h3 (by simp [w, hu0]) (mb0.mp hz)
 have h2 : 1 - w z ≠ 0 := fun h0 ↦ by
  have hnorm := congr_arg norm (sez.mp h0); rw [norm_one] at hnorm; linarith [mb0.mp hz]
 have h5 : u z = (1 + w z) / (1 - w z) := by dsimp only [w] at h2 ⊢; have hne := h1 z hz; field_simp [hne, h2]; ring
 rw [h5, norm_div]; have hnum : ‖1 + w z‖ ≤ 1 + ‖z‖ := (norm_add_le 1 (w z)).trans (by rw [norm_one]; linarith)
 have hden_ge : 1 - ‖z‖ ≤ ‖1 - w z‖ := by have := norm_sub_norm_le (1 : ℂ) (w z); rw [norm_one] at this; linarith
 have h1mz : 0 < 1 - ‖z‖ := by linarith [mb0.mp hz]
 calc ‖1 + w z‖ / ‖1 - w z‖ ≤ (1 + ‖z‖) / ‖1 - w z‖ :=
       div_le_div_of_nonneg_right hnum (nnn _)
   _ ≤ (1 + ‖z‖) / (1 - ‖z‖) :=
       div_le_div_of_nonneg_left (by linarith [nnn z]) h1mz hden_ge

lemma sigmaCoeff_eq_sum_lambdaCoeff (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
 ∀ k : ℕ, 1 ≤ k → k ≤ N →
  sigC N k t = lamC N k t + 2 * ∑ j ∈ Finset.Ioc k N, lamC N j t := by
 suffices ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ N → N - k = d →
  sigC N k t = lamC N k t + 2 * ∑ j ∈ Finset.Ioc k N, lamC N j t from
  fun k hk1 hkN ↦ this (N - k) k hk1 hkN rfl
 intro d
 induction d with
 | zero =>
  intro k _ hkN hsub
  have hk_eq : k = N := by omega
  rw [hk_eq]; have h1 := sigmaCoeff_sub_succ N N ht; rw [sigmaCoeff_eq_zero_of_gt ht (Nat.lt_succ_self N), lambdaCoeff_eq_zero_of_gt ht (Nat.lt_succ_self N), sub_zero, add_zero] at h1; simp [h1]
 | succ d ih =>
  intro k hk1 hkN hsub
  have hk1_le : k + 1 ≤ N := by omega
  have hih := ih (k + 1) (by omega) hk1_le (by omega); have hdiff := sigmaCoeff_sub_succ N k ht
  have hIoc : Finset.Ioc k N = insert (k + 1) (Finset.Ioc (k + 1) N) := by ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : k + 1 ∉ Finset.Ioc (k + 1) N := by simp
  rw [hIoc, sum_insert hnotmem]; linarith

lemma tcoeff_loewner_generator {L u : ℂ → ℂ} (hL : DOn L (ball 0 (1 / 40)))
 (hu : DOn u (ball 0 1)) (k : ℕ) (hk : 1 ≤ k) :
 let d : ℕ → ℂ := fun j ↦ if j = 0 then 1 else (j : ℂ) * tc L j
 tc (fun z : ℂ ↦ (1 + z * deriv L z) * u z - 1) k =
  ∑ a ∈ Finset.range (k + 1), d a * tc u (k - a) := by
 intro d; have hL'_diff : DOn (deriv L) (ball 0 (1 / 40)) := (hL.analyticOnNhd iob).deriv.differentiableOn
 have h2 : DOn (fun z : ℂ ↦ z * deriv L z) (ball 0 (1 / 40)) := dOnI.mul hL'_diff; have h4 : DOn (fun z : ℂ ↦ 1 + z * deriv L z) (ball 0 (1 / 40)) := (dOnC 1).add h2
 have h1 : ∀ m : ℕ, tc (fun _ : ℂ ↦ (1 : ℂ)) (m + 1) = 0 := by
  intro m
  have hd0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext z; exact deriv_const z 1
  rw [tcoeff_def, iteratedDeriv_succ', hd0, iteratedDeriv_const_zero]; simp
 have h3 : ∀ a : ℕ, tc (fun z : ℂ ↦ 1 + z * deriv L z) a = d a := by
  intro a; rw [tcoeff_add (R := 1 / 40) (by norm_num) (dOnC 1) h2]; cases a with
  | zero => simp [d, tcoeff_def, iteratedDeriv_zero]
  | succ m =>
   rw [h1 m, zero_add, tcoeff_id_mul (R := 1 / 40) (by norm_num) hL'_diff m,
    tcoeff_deriv L m]
   dsimp only [d]; simp [Nat.cast_add, Nat.cast_one]
 have hprod_diff : DOn (fun z : ℂ ↦ (1 + z * deriv L z) * u z) (ball 0 (1 / 40)) :=
  h4.mul (hu.mono (bsb (by norm_num)))
 have h10 : tc (fun _ : ℂ ↦ (1 : ℂ)) k = 0 := by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact h1 m
 rw [tcoeff_sub (R := 1 / 40) (by norm_num) hprod_diff (dOnC 1), h10, sub_zero,
  tcoeff_mul (R := 1 / 40) (by norm_num) h4 (hu.mono (bsb (by norm_num)))]
 exact sum_congr rfl fun a _ ↦ by rw [h3 a]

set_option maxHeartbeats 400000 in
lemma loewner_step_tcoeff_approx {F ψ : ℝ → ℂ → ℂ}
 (hF_diff : ∀ t ≥ 0, DOn (F t) (ball 0 1))
 (hF_inj : ∀ t ≥ 0, InjOn (F t) (ball 0 1))
 (hF0 : ∀ t ≥ 0, F t 0 = 0)
 (hF' : ∀ t ≥ 0, deriv (F t) 0 = ((Real.exp t : ℝ) : ℂ))
 (hψ_diff : ∀ t ≥ 0, DOn (ψ t) (F t '' ball 0 1))
 (hψ_maps : ∀ t ≥ 0, MapsTo (ψ t) (F t '' ball 0 1) (ball 0 1))
 (hψF : ∀ t ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ψ t (F t z) = z)
 (hFψ : ∀ t ≥ 0, ∀ w ∈ F t '' ball 0 1, F t (ψ t w) = w)
 (hinc : ∀ s t, 0 ≤ s → s ≤ t → F s '' ball 0 1 ⊆ F t '' ball 0 1)
 {t h : ℝ} (ht : 0 ≤ t) (hh0 : 0 < h) (hh_le : h ≤ 1 / 10000) :
 let L : ℝ → ℂ → ℂ := fun s z ↦ log (dslope (fun w ↦ ((Real.exp (-s) : ℝ) : ℂ) * F s w) 0 z); let c : ℕ → ℂ := fun k ↦ tc (L t) k; let d : ℕ → ℂ := fun j ↦ if j = 0 then 1 else (j : ℂ) * c j
 ∃ u : ℂ → ℂ,
  DOn u (ball 0 1) ∧ u 0 = 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (u z).re) ∧
  (∀ m : ℕ, ‖tc u m‖ ≤ 2 * (40 : ℝ) ^ m) ∧
  (∀ k : ℕ, 1 ≤ k → ‖tc (L (t + h)) k - c k - (h : ℂ) * ∑ a ∈ Finset.range (k + 1), d a * tc u (k - a)‖ ≤
    600000 * (400 : ℝ) ^ k * h ^ 2) := by
 intro L c d
 have hth : 0 ≤ t + h := by linarith
 have hh1 : h ≤ 1 := by linarith
 let g : ℝ → ℂ → ℂ := fun s w ↦ ((Real.exp (-s) : ℝ) : ℂ) * F s w
 have hg_classS : ∀ s ≥ 0, ClassS (g s) := by
  intro s hs
  have hexp_ne : ((Real.exp (-s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-s)).ne'
  refine ⟨(dOnC _).mul (hF_diff s hs), fun z₁ hz₁ z₂ hz₂ heq ↦ hF_inj s hs hz₁ hz₂ (mul_left_cancel₀ hexp_ne heq),
   by simp [g, hF0 s hs], ?_⟩
  have hd := (((hF_diff s hs).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt.const_mul ((Real.exp (-s) : ℝ) : ℂ)).deriv
  dsimp only [g]; rw [hd, hF' s hs, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
 let φ : ℂ → ℂ := fun z ↦ ψ (t + h) (F t z)
 have h10 : MapsTo (F t) (ball 0 1) (F (t + h) '' ball 0 1) :=
  fun z hz ↦ hinc t (t + h) ht (by linarith) ⟨z, hz, rfl⟩
 have hφ_diff : DOn φ (ball 0 1) := (hψ_diff (t + h) hth).comp (hF_diff t ht) h10; have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := (hψ_maps (t + h) hth).comp h10
 have hφ0 : φ 0 = 0 := by
  dsimp only [φ]
  calc ψ (t + h) (F t 0) = ψ (t + h) (F (t + h) 0) := by rw [hF0 t ht, hF0 (t + h) hth]
    _ = 0 := hψF (t + h) hth 0 (mbs zlt1)
 have hφ_norm_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ ‖z‖ := fun z hz ↦
  Complex.norm_le_norm_of_mapsTo_ball hφ_diff (hφ_maps.mono_right bscb)
   hφ0 (mb0.mp hz)
 have hφ'0 : deriv φ 0 = ((Real.exp (-h) : ℝ) : ℂ) := by
  have hψ_open : IsOpen (F (t + h) '' ball 0 1) := (open_image_and_invFunOn_differentiableOn iob (hF_diff (t + h) hth) (hF_inj (t + h) hth)).1; have h42 : (0 : ℂ) ∈ F (t + h) '' ball 0 1 := ⟨0, mbs zlt1, hF0 (t + h) hth⟩
  have hψ'0 : deriv (ψ (t + h)) 0 = ((Real.exp (-(t + h)) : ℝ) : ℂ) := by
   have hd1 : HasDerivAt (ψ (t + h)) (deriv (ψ (t + h)) 0) (F (t + h) 0) := by rw [hF0 (t + h) hth]; exact ((hψ_diff (t + h) hth).differentiableAt (hψ_open.mem_nhds h42)).hasDerivAt
   have hd2 : HasDerivAt (F (t + h)) ((Real.exp (t + h) : ℝ) : ℂ) 0 := by rw [← hF' (t + h) hth]; exact ((hF_diff (t + h) hth).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
   have hev : (ψ (t + h) ∘ F (t + h)) =ᶠ[𝓝 0] id := Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) (hψF (t + h) hth)
   have hmul : deriv (ψ (t + h)) 0 * ((Real.exp (t + h) : ℝ) : ℂ) = 1 := ((hd1.comp 0 hd2).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ)); rw [Real.exp_neg, ofReal_inv]
   exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hmul)
  have hd1 : HasDerivAt (ψ (t + h)) ((Real.exp (-(t + h)) : ℝ) : ℂ) (F t 0) := by rw [hF0 t ht, ← hψ'0]; exact ((hψ_diff (t + h) hth).differentiableAt (hψ_open.mem_nhds h42)).hasDerivAt
  have hd2 : HasDerivAt (F t) ((Real.exp t : ℝ) : ℂ) 0 := by rw [← hF' t ht]; exact ((hF_diff t ht).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
  have hcomp : HasDerivAt φ (((Real.exp (-(t + h)) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ)) 0 := hd1.comp 0 hd2; rw [hcomp.deriv, ← ofReal_mul, ← Real.exp_add]; congr 2; ring
 let q : ℂ → ℂ := dslope φ 0; have h17 : DOn q (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hφ_diff
 have hq0 : q 0 = ((Real.exp (-h) : ℝ) : ℂ) := by dsimp only [q]; rw [dslope_same, hφ'0]
 have hφ_eq_zq : ∀ z : ℂ, φ z = z * q z := fun z ↦ by
  have := sub_smul_dslope φ 0 z; simpa [q, hφ0, smul_eq_mul] using this.symm
 have h32 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1 := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; rw [hq0, nR, aop (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  · dsimp only [q]; rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hφ0, sub_zero, norm_div]; exact (div_le_one (norm_pos_iff.mpr hz0)).mpr (hφ_norm_le z hz)
 have h41 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ < 1 := by
  intro z hz; refine lt_of_le_of_ne (h32 z hz) fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ q) (ball (0 : ℂ) 1) z := fun w hw ↦ by
   dsimp only [Function.comp_apply]; rw [heq]; exact h32 w hw
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
   (convex_ball (0 : ℂ) 1).isPreconnected iob h17 hz hmax
  have h0eq := hconst (mbs zlt1); dsimp only [Function.const_apply] at h0eq
  have h57 : ‖q 0‖ = 1 := by rw [h0eq, heq]
  rw [hq0, nR, aop (Real.exp_pos _)] at h57; have : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
 let lam : ℝ := (2 / h) * (1 - Real.exp (-h)) / (1 + Real.exp (-h)); obtain ⟨hexp_lo1, hexp_hi, hexp_lo3⟩ := exp_neg_taylor_bounds hh0.le hh1
 have h18 : 0 < 1 + Real.exp (-h) := by linarith [Real.exp_pos (-h)]
 have h1me_pos : 0 < 1 - Real.exp (-h) := by linarith [Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)]
 have h12 : 0 < lam := by dsimp only [lam]; positivity
 have h14 : |lam - 1| ≤ h ^ 2 := by
  have hden_ge : h ≤ h * (1 + Real.exp (-h)) := by
   have : 1 ≤ 1 + Real.exp (-h) := by linarith [Real.exp_pos (-h)]
   nlinarith
  have h44 : lam - 1 = (2 * (1 - Real.exp (-h)) - h * (1 + Real.exp (-h))) / (h * (1 + Real.exp (-h))) := by dsimp only [lam]; field_simp [hh0.ne', h18.ne']
  rw [h44, abs_div, aop (mul_pos hh0 h18), div_le_iff₀ (mul_pos hh0 h18)]
  have h37 : |2 * (1 - Real.exp (-h)) - h * (1 + Real.exp (-h))| ≤ h ^ 3 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
  calc |2 * (1 - Real.exp (-h)) - h * (1 + Real.exp (-h))| ≤ h ^ 3 := h37
    _ = h ^ 2 * h := by ring
    _ ≤ h ^ 2 * (h * (1 + Real.exp (-h))) := mll hden_ge (sq_nonneg h)
 have hlam_le : lam ≤ 3 / 2 := by have := (abs_le.mp h14).2; nlinarith
 let u₀ : ℂ → ℂ := fun z ↦ ((2 / h : ℝ) : ℂ) * ((1 - q z) / (1 + q z)); let u : ℂ → ℂ := fun z ↦ ((lam⁻¹ : ℝ) : ℂ) * u₀ z
 have h26 : ∀ z ∈ ball (0 : ℂ) 1, 1 + q z ≠ 0 := fun z hz h0 ↦ by
  have h56 : q z = -1 := eq_neg_of_add_eq_zero_right h0; have := h41 z hz; rw [h56, norm_neg, norm_one] at this; linarith
 have hu_diff : DOn u (ball 0 1) := (dOnC _).mul ((dOnC _).mul (((dOnC 1).sub h17).div ((dOnC 1).add h17) h26))
 have hu0 : u 0 = 1 := by
  dsimp only [u, u₀]; rw [hq0, ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ← ofReal_mul, ← ofReal_mul]
  have heq : lam⁻¹ * (2 / h * ((1 - Real.exp (-h)) / (1 + Real.exp (-h)))) = 1 := by
   have : 2 / h * ((1 - Real.exp (-h)) / (1 + Real.exp (-h))) = lam := by dsimp only [lam]; ring
   rw [this, inv_mul_cancel₀ h12.ne']
  rw [heq, ofReal_one]
 have hu_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (u z).re := by
  intro z hz
  have h45 : 0 ≤ ((1 - q z) / (1 + q z)).re := by
   rw [Complex.div_re]
   have hnum : (1 - q z).re * (1 + q z).re + (1 - q z).im * (1 + q z).im = 1 - ‖q z‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]; ring
   have h47 : 0 < Complex.normSq (1 + q z) := normSq_pos.mpr (h26 z hz)
   have hsq_lt : ‖q z‖ ^ 2 < 1 := by nlinarith [h41 z hz, nnn (q z)]
   have heq : (1 - q z).re * (1 + q z).re / Complex.normSq (1 + q z) +
    (1 - q z).im * (1 + q z).im / Complex.normSq (1 + q z) =
    (1 - ‖q z‖ ^ 2) / Complex.normSq (1 + q z) := by
    rw [← add_div, hnum]
   rw [heq]; exact div_nonneg (by linarith) h47.le
  dsimp only [u, u₀]; rw [← mul_assoc, ← ofReal_mul, re_ofReal_mul]; exact mul_nonneg (by positivity) h45
 have h7 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖u z‖ ≤ 2 := by
  intro z hz; have hb := caratheodory_harnack_bound hu_diff hu0 hu_re (csb (by norm_num) hz); have hle : ‖z‖ ≤ 1 / 40 := mcb0.mp hz; refine hb.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
 have hp_bound : ∀ m : ℕ, ‖tc u m‖ ≤ 2 * (40 : ℝ) ^ m := by
  intro m
  have hbd := norm_tcoeff_le_of_norm_le (R := 1) (r := 1 / 40) (M := 2)
   (by norm_num) (by norm_num) hu_diff
   (fun z hz ↦ h7 z (mcb0.mpr (mem_sphere_zero_iff_norm.mp hz).le)) m
  simpa [one_div, inv_pow, mul_comm] using hbd
 have hu₀_norm_40 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖u₀ z‖ ≤ 3 := by
  intro z hz
  have heq : u₀ z = (lam : ℂ) * u z := by dsimp only [u]; rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h12.ne', ofReal_one, one_mul]
  rw [heq, norm_mul, nR, aop h12]; nlinarith [h7 z hz]
 have h13 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40), ‖q z - (1 - (h : ℂ) * u z)‖ ≤ 11 * h ^ 2 ∧ ‖q z - 1‖ ≤ 3 * h := by
  intro z hz; let x : ℂ := ((h / 2 : ℝ) : ℂ) * u₀ z
  have hx_le : ‖x‖ ≤ 3 / 2 * h := by dsimp only [x]; rw [norm_mul, nR, aop (half_pos hh0)]; nlinarith [hu₀_norm_40 z hz]
  have h54 : 1 / 2 ≤ ‖1 + x‖ := by have := norm_sub_norm_le (1 : ℂ) (-x); rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
  have h25 : 1 + x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h54; linarith
  have h33 : q z = (1 - x) / (1 + x) := by
   have hne := h26 z (csb (by norm_num) hz)
   have h55 : x = (1 - q z) / (1 + q z) := by
    dsimp only [x, u₀]; rw [← mul_assoc, ← ofReal_mul]
    have h1 : h / 2 * (2 / h) = 1 := by field_simp [hh0.ne']
    rw [h1, ofReal_one, one_mul]
   rw [h55] at h25 ⊢; field_simp [hne, h25]; ring
  have h58 : q z - (1 - 2 * x) = 2 * x ^ 2 / (1 + x) := by rw [h33]; field_simp [h25]; ring
  have h60 : 2 * x = (h : ℂ) * u₀ z := by dsimp only [x]; push_cast; ring
  have h1_bound : ‖q z - (1 - (h : ℂ) * u₀ z)‖ ≤ 9 * h ^ 2 := by
   rw [← h60, h58, norm_div, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
    div_le_iff₀ (by linarith)]
   nlinarith [sq_nonneg h, nnn x]
  have hu_diff_u₀ : u₀ z - u z = ((lam - 1 : ℝ) : ℂ) * u z := by
   have heq : u₀ z = (lam : ℂ) * u z := by dsimp only [u]; rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h12.ne', ofReal_one, one_mul]
   rw [heq]; push_cast; ring
  have h40 : ‖q z - (1 - (h : ℂ) * u z)‖ ≤ 11 * h ^ 2 := by
   have hsplit : q z - (1 - (h : ℂ) * u z) =
    (q z - (1 - (h : ℂ) * u₀ z)) - (h : ℂ) * (u₀ z - u z) := by ring
   rw [hsplit]
   have hterm2 : ‖(h : ℂ) * (u₀ z - u z)‖ ≤ 2 * h ^ 2 := by
    rw [hu_diff_u₀, norm_mul, norm_mul, norm_real, nR, Real.norm_eq_abs, aop hh0]; have h1 : |lam - 1| * ‖u z‖ ≤ h ^ 2 * 2 := mul_le_mul h14 (h7 z hz) (nnn _) (sq_nonneg h)
    calc h * (|lam - 1| * ‖u z‖) ≤ h * (h ^ 2 * 2) := mll h1 hh0.le
      _ ≤ 2 * h ^ 2 := by nlinarith [sq_nonneg h]
   linarith [norm_sub_le (q z - (1 - (h : ℂ) * u₀ z)) ((h : ℂ) * (u₀ z - u z))]
  have h39 : ‖q z - 1‖ ≤ 3 * h := by
   have hsplit : q z - 1 = (q z - (1 - (h : ℂ) * u z)) - (h : ℂ) * u z := by ring
   rw [hsplit]
   have hhu : ‖(h : ℂ) * u z‖ ≤ 2 * h := by rw [norm_mul, nR, aop hh0]; nlinarith [h7 z hz]
   have h11 : 11 * h ^ 2 ≤ h := by nlinarith
   linarith [norm_sub_le (q z - (1 - (h : ℂ) * u z)) ((h : ℂ) * u z)]
  exact ⟨h40, h39⟩
 have h28 : |Real.exp h - (1 + h)| ≤ 2 * h ^ 2 := by
  have h1 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have h2 : Real.exp h ≤ 1 + h + 2 * h ^ 2 := by
   have hmul : Real.exp h * (1 - h) ≤ 1 := by have := mll hexp_lo1 (Real.exp_pos h).le; rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
   have h1mh : 0 < 1 - h := by linarith
   have hge1 : 1 ≤ (1 + h + 2 * h ^ 2) * (1 - h) := by nlinarith [sq_nonneg h]
   nlinarith
  rw [abs_le]; constructor <;> linarith
 have h6 : ∀ z ∈ closedBall (0 : ℂ) (1 / 40),
  ‖((Real.exp h : ℝ) : ℂ) * q z - 1‖ ≤ 5 * h ∧
  ‖log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z)‖ ≤ 70 * h ^ 2 := by
  intro z hz; obtain ⟨hq2, hq1⟩ := h13 z hz
  have h1 : ‖((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z)‖ ≤ 20 * h ^ 2 := by
   have hsplit : ((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z) = (((Real.exp h - (1 + h) : ℝ) : ℂ)) * q z + (h : ℂ) * (q z - 1) + (q z - (1 - (h : ℂ) * u z)) := by push_cast; ring
   rw [hsplit]; have h46 : ‖q z‖ ≤ 1 := h32 z (csb (by norm_num) hz)
   have ha : ‖(((Real.exp h - (1 + h) : ℝ) : ℂ)) * q z‖ ≤ 2 * h ^ 2 := by
    rw [norm_mul, nR]
    calc |Real.exp h - (1 + h)| * ‖q z‖ ≤ (2 * h ^ 2) * 1 := mul_le_mul h28 h46 (nnn _) (by positivity)
      _ = 2 * h ^ 2 := mul_one _
   have hb : ‖(h : ℂ) * (q z - 1)‖ ≤ 3 * h ^ 2 := by rw [norm_mul, nR, aop hh0]; nlinarith [hq1]
   have htri := norm_add_le ((((Real.exp h - (1 + h) : ℝ) : ℂ)) * q z + (h : ℂ) * (q z - 1))
    (q z - (1 - (h : ℂ) * u z))
   have htri2 := norm_add_le ((((Real.exp h - (1 + h) : ℝ) : ℂ)) * q z) ((h : ℂ) * (q z - 1)); linarith
  have h2 : ‖((Real.exp h : ℝ) : ℂ) * q z - 1‖ ≤ 5 * h := by
   have hsplit : ((Real.exp h : ℝ) : ℂ) * q z - 1 =
    (((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z)) + (h : ℂ) * (1 - u z) := by ring
   rw [hsplit]
   have h1mu : ‖1 - u z‖ ≤ 3 := by have := norm_sub_le (1 : ℂ) (u z); rw [norm_one] at this; linarith [h7 z hz]
   have hb : ‖(h : ℂ) * (1 - u z)‖ ≤ 3 * h := by rw [norm_mul, nR, aop hh0]; nlinarith
   have h20 : 20 * h ^ 2 ≤ h := by nlinarith
   linarith [norm_add_le (((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z)) ((h : ℂ) * (1 - u z))]
  have h3 : ‖log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z)‖ ≤ 70 * h ^ 2 := by
   have hlog_rem := norm_clog_sub_sub_one_le (w := ((Real.exp h : ℝ) : ℂ) * q z) (by linarith)
   have hsplit : log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z) =
    (log (((Real.exp h : ℝ) : ℂ) * q z) - (((Real.exp h : ℝ) : ℂ) * q z - 1)) +
    (((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z)) := by ring
   rw [hsplit]
   have h5sq : 2 * ‖((Real.exp h : ℝ) : ℂ) * q z - 1‖ ^ 2 ≤ 50 * h ^ 2 := by nlinarith [nnn (((Real.exp h : ℝ) : ℂ) * q z - 1)]
   linarith [norm_add_le (log (((Real.exp h : ℝ) : ℂ) * q z) - (((Real.exp h : ℝ) : ℂ) * q z - 1)) (((Real.exp h : ℝ) : ℂ) * q z - 1 - (h : ℂ) * (1 - u z))]
  exact ⟨h2, h3⟩
 obtain ⟨hLt_diff_raw, hLt0_raw, hLt_exp_raw, _, _, _, _, _⟩ := classS_log_small_disk_bounds (hg_classS t ht)
 obtain ⟨hLth_diff_raw, hLth0_raw, hLth_exp_raw, _, _, hLth'_100_raw, _, hLth_taylor_raw⟩ := classS_log_small_disk_bounds (hg_classS (t + h) hth); have h9 : DOn (L t) (ball 0 (1 / 40)) := hLt_diff_raw
 have h8 : DOn (L (t + h)) (ball 0 (1 / 40)) := hLth_diff_raw; have hLt0 : L t 0 = 0 := hLt0_raw; have h59 : L (t + h) 0 = 0 := hLth0_raw; have h48 : ∀ z ∈ ball (0 : ℂ) (1 / 40), g t z = z * exp (L t z) := hLt_exp_raw
 have h38 : ∀ z ∈ ball (0 : ℂ) (1 / 40), g (t + h) z = z * exp (L (t + h) z) := hLth_exp_raw; have h21 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖deriv (L (t + h)) z‖ ≤ 100 := hLth'_100_raw
 have h22 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ∀ w ∈ closedBall (0 : ℂ) (1 / 100), ‖L (t + h) w - L (t + h) z - deriv (L (t + h)) z * (w - z)‖ ≤ 50000 * ‖w - z‖ ^ 2 := hLth_taylor_raw
 have h16 : ∀ z ∈ ball (0 : ℂ) (1 / 40), L t z = L (t + h) (φ z) + log (((Real.exp h : ℝ) : ℂ) * q z) := by
  let D : ℂ → ℂ := fun z ↦ L t z - (L (t + h) (φ z) + log (((Real.exp h : ℝ) : ℂ) * q z))
  have h52 : ∀ z ∈ ball (0 : ℂ) (1 / 40), exp (D z) = 1 := by
   intro z hz; have hz1 : z ∈ ball (0 : ℂ) 1 := bsb (by norm_num) hz; have hφz40 : φ z ∈ ball (0 : ℂ) (1 / 40) := mb0.mpr ((hφ_norm_le z hz1).trans_lt (mb0.mp hz))
   have h19 : ((Real.exp h : ℝ) : ℂ) * q z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr; left
    have h5 := (h6 z (bscb hz)).1; have hre := (abs_le.mp (arln (((Real.exp h : ℝ) : ℂ) * q z - 1))).1; simp only [sub_re, one_re] at hre; linarith
   dsimp only [D]; rw [exp_sub, exp_add, exp_log (slitPlane_ne_zero h19)]
   by_cases hz0 : z = 0
   · subst hz0; rw [hLt0, hφ0, h59, hq0, exp_zero, one_mul, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, div_one]
   · have h61 : F t z = F (t + h) (φ z) := (hFψ (t + h) hth (F t z) (h10 hz1)).symm; have h1 : g t z = z * exp (L t z) := h48 z hz; have h2 : g (t + h) (φ z) = φ z * exp (L (t + h) (φ z)) := h38 (φ z) hφz40
     have h3 : g t z = ((Real.exp h : ℝ) : ℂ) * g (t + h) (φ z) := by dsimp only [g]; rw [h61, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, show h + -(t + h) = -t by ring]
     have h4 : z * exp (L t z) = z * (exp (L (t + h) (φ z)) * (((Real.exp h : ℝ) : ℂ) * q z)) := by rw [← h1, h3, h2, hφ_eq_zq z]; ring
     have h5 := mul_left_cancel₀ hz0 h4; have hne : exp (L (t + h) (φ z)) * (((Real.exp h : ℝ) : ℂ) * q z) ≠ 0 := mul_ne_zero (exp_ne_zero _) (slitPlane_ne_zero h19); rw [h5, div_self hne]
  have h53 : ContinuousOn D (ball 0 (1 / 40)) := by
   have hφ_maps40 : MapsTo φ (ball 0 (1 / 40)) (ball 0 (1 / 40)) := fun z hz ↦
    mb0.mpr ((hφ_norm_le z (bsb (by norm_num) hz)).trans_lt (mb0.mp hz))
   have h34 : ContinuousOn (fun z ↦ log (((Real.exp h : ℝ) : ℂ) * q z)) (ball 0 (1 / 40)) := by
    intro z hz
    have hslit : ((Real.exp h : ℝ) : ℂ) * q z ∈ slitPlane := by
     apply mem_slitPlane_iff.mpr; left
     have h5 := (h6 z (bscb hz)).1; have hre := (abs_le.mp (arln (((Real.exp h : ℝ) : ℂ) * q z - 1))).1; simp only [sub_re, one_re] at hre; linarith
    have hqc : ContinuousAt (fun w ↦ ((Real.exp h : ℝ) : ℂ) * q w) z :=
     continuousAt_const.mul (h17.continuousOn.continuousAt (iob.mem_nhds (bsb (by norm_num) hz)))
    exact (ContinuousAt.comp (f := fun w ↦ ((Real.exp h : ℝ) : ℂ) * q w) (g := log) (hasDerivAt_log hslit).continuousAt hqc).continuousWithinAt
   exact h9.continuousOn.sub
    ((h8.continuousOn.comp (hφ_diff.continuousOn.mono (bsb (by norm_num))) hφ_maps40).add h34)
  have hD0 : D 0 = 0 := by dsimp only [D]; rw [hLt0, hφ0, h59, hq0, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, log_one, add_zero, sub_self]
  have h51 : ∀ z ∈ ball (0 : ℂ) (1 / 40), D z = 0 := by
   have hdisj : ∀ z ∈ ball (0 : ℂ) (1 / 40), D z = 0 ∨ 2 * π ≤ ‖D z‖ := by
    intro z hz; obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (h52 z hz)
    by_cases hk0 : k = 0
    · left; rw [hk, hk0, Int.cast_zero, zero_mul]
    · right
      rw [hk, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
       show ‖(2 * π : ℂ)‖ = 2 * π by
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
         nR, aop Real.two_pi_pos]]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.two_pi_pos]
   by_contra hnot; push Not at hnot
   obtain ⟨z₁, hz₁, hDz₁⟩ := hnot; have h35 : IsPreconnected (D '' ball (0 : ℂ) (1 / 40)) := (convex_ball (0 : ℂ) (1 / 40)).isPreconnected.image D h53
   have hcap := h35 (ball (0 : ℂ) π) {w : ℂ | π < ‖w‖} iob
    (isOpen_lt continuous_const continuous_norm)
    (by
     rintro _ ⟨z, hz, rfl⟩; rcases hdisj z hz with h0 | hge
     · left; rw [h0, mb0, norm_zero]; exact Real.pi_pos
     · right; simp only [mem_ofPred_eq]; linarith [Real.pi_pos])
    ⟨0, ⟨0, mbs (by norm_num), hD0⟩, mbs Real.pi_pos⟩
    ⟨D z₁, ⟨z₁, hz₁, rfl⟩, by
     rcases hdisj z₁ hz₁ with h0 | hge
     · exact absurd h0 hDz₁
     · simp only [mem_ofPred_eq]; linarith [Real.pi_pos]⟩
   obtain ⟨w, _, hw1, hw2⟩ := hcap; have h1 : ‖w‖ < π := mb0.mp hw1; have h2 : π < ‖w‖ := hw2; linarith
  intro z hz; exact sez.mp (h51 z hz)
 have h30 : ∀ z ∈ closedBall (0 : ℂ) (1 / 100), ‖L (t + h) z - L t z‖ ≤ 310 * h := by
  intro z hz; have hz40 : z ∈ ball (0 : ℂ) (1 / 40) := csb (by norm_num) hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := bsb (by norm_num) hz40; have hφz100 : φ z ∈ closedBall (0 : ℂ) (1 / 100) := mcb0.mpr ((hφ_norm_le z hz1).trans (mcb0.mp hz))
  have hsplit : L (t + h) z - L t z = (L (t + h) z - L (t + h) (φ z)) - log (((Real.exp h : ℝ) : ℂ) * q z) := by rw [h16 z hz40]; ring
  rw [hsplit]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f := L (t + h)) (f' := deriv (L (t + h))) (s := closedBall (0 : ℂ) (1 / 100)) (C := 100)
   (fun w hw ↦ (h8.differentiableAt (iob.mem_nhds (csb (by norm_num) hw))).hasDerivAt.hasDerivWithinAt)
   h21 (convex_closedBall 0 (1 / 100)) hφz100 hz
  have hz_sub_φ : ‖z - φ z‖ ≤ 3 * h := by
   rw [hφ_eq_zq z, show z - z * q z = -z * (q z - 1) by ring, norm_mul, norm_neg]; have hq1 := (h13 z (bscb hz40)).2; have hzl : ‖z‖ ≤ 1 := (mcb0.mp hz).trans (by norm_num)
   calc ‖z‖ * ‖q z - 1‖ ≤ 1 * (3 * h) := mul_le_mul hzl hq1 (nnn _) zle1
     _ = 3 * h := one_mul _
  have hlog_le : ‖log (((Real.exp h : ℝ) : ℂ) * q z)‖ ≤ 10 * h := by have h5 := (h6 z (bscb hz40)).1; exact (norm_clog_le_two_mul_sub_one (by linarith)).trans (by linarith)
  linarith [norm_sub_le (L (t + h) z - L (t + h) (φ z)) (log (((Real.exp h : ℝ) : ℂ) * q z)),
   mll hz_sub_φ (by norm_num : (0 : ℝ) ≤ 100)]
 have h24 : ∀ z ∈ closedBall (0 : ℂ) (1 / 300), ‖deriv (L (t + h)) z - deriv (L t) z‖ ≤ 62000 * h := by
  intro z hz
  have hcb : closedBall z (1 / 200) ⊆ ball (0 : ℂ) (1 / 100) := by
   intro w hw; rw [mb0]; have h1 : ‖w - z‖ ≤ 1 / 200 := mem_closedBall_iff_norm.mp hw; have h2 : ‖z‖ ≤ 1 / 300 := mcb0.mp hz
   calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
     _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
     _ < 1 / 100 := by linarith
  have h31 : DOn (fun w ↦ L (t + h) w - L t w) (ball 0 (1 / 100)) :=
   (h8.mono (bsb (by norm_num))).sub (h9.mono (bsb (by norm_num)))
  have h29 : deriv (fun w ↦ L (t + h) w - L t w) z = deriv (L (t + h)) z - deriv (L t) z := by
   have h1 := (h8.differentiableAt (iob.mem_nhds (csb (by norm_num) hz))).hasDerivAt; have h2 := (h9.differentiableAt (iob.mem_nhds (csb (by norm_num) hz))).hasDerivAt; exact (h1.fun_sub h2).deriv
  rw [← h29, ← cderiv_eq_deriv iob h31 (by norm_num) hcb]
  have hbd := norm_cderiv_le (M := 310 * h) (by norm_num : (0 : ℝ) < 1 / 200)
   fun w hw ↦ h30 w (bscb (hcb (sphere_subset_closedBall hw)))
  have heq : 310 * h / (1 / 200) = 62000 * h := by ring
  linarith
 let G_step : ℂ → ℂ := fun z ↦ (1 + z * deriv (L t) z) * u z - 1
 have h23 : ∀ z ∈ closedBall (0 : ℂ) (1 / 300), ‖(L (t + h) z - L t z) - (h : ℂ) * G_step z‖ ≤ 600000 * h ^ 2 := by
  intro z hz; have h43 : z ∈ closedBall (0 : ℂ) (1 / 100) := closedBall_subset_closedBall (by norm_num) hz
  have hz40 : z ∈ ball (0 : ℂ) (1 / 40) := csb (by norm_num) hz; have hz1 : z ∈ ball (0 : ℂ) 1 := bsb (by norm_num) hz40
  have hφz100 : φ z ∈ closedBall (0 : ℂ) (1 / 100) := mcb0.mpr ((hφ_norm_le z hz1).trans (mcb0.mp h43))
  have hsplit : (L (t + h) z - L t z) - (h : ℂ) * G_step z =
   -(L (t + h) (φ z) - L (t + h) z - deriv (L (t + h)) z * (φ z - z)) +
   deriv (L (t + h)) z * ((z - φ z) - (h : ℂ) * z * u z) +
   (deriv (L (t + h)) z - deriv (L t) z) * ((h : ℂ) * z * u z) -
   (log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z)) := by
   rw [h16 z hz40]; dsimp only [G_step]; ring
  rw [hsplit]; obtain ⟨hq2, hq1⟩ := h13 z (bscb hz40); have hzl : ‖z‖ ≤ 1 := (mcb0.mp hz).trans (by norm_num)
  have hφ_sub_z : ‖φ z - z‖ ≤ 3 * h := by
   rw [hφ_eq_zq z, show z * q z - z = z * (q z - 1) by ring, norm_mul]
   calc ‖z‖ * ‖q z - 1‖ ≤ 1 * (3 * h) := mul_le_mul hzl hq1 (nnn _) zle1
     _ = 3 * h := one_mul _
  have hT1 : ‖-(L (t + h) (φ z) - L (t + h) z - deriv (L (t + h)) z * (φ z - z))‖ ≤ 450000 * h ^ 2 := by
   rw [norm_neg]; have htay := h22 z h43 (φ z) hφz100; have hsq : ‖φ z - z‖ ^ 2 ≤ (3 * h) ^ 2 := pow_le_pow_left₀ (nnn _) hφ_sub_z 2
   have h50 : 50000 * ‖φ z - z‖ ^ 2 ≤ 50000 * (3 * h) ^ 2 :=
    mll hsq (by norm_num)
   have hcalc : 50000 * (3 * h) ^ 2 = 450000 * h ^ 2 := by ring
   linarith
  have hT2 : ‖deriv (L (t + h)) z * ((z - φ z) - (h : ℂ) * z * u z)‖ ≤ 1100 * h ^ 2 := by
   rw [norm_mul, hφ_eq_zq z,
    show z - z * q z - (h : ℂ) * z * u z = -z * (q z - (1 - (h : ℂ) * u z)) by ring,
    norm_mul, norm_neg]
   have h1 : ‖z‖ * ‖q z - (1 - (h : ℂ) * u z)‖ ≤ 11 * h ^ 2 := by simpa using mul_le_mul hzl hq2 (nnn _) zle1
   have h2 := h21 z h43
   calc ‖deriv (L (t + h)) z‖ * (‖z‖ * ‖q z - (1 - (h : ℂ) * u z)‖)
       ≤ 100 * (11 * h ^ 2) := mul_le_mul h2 h1 (by positivity) (by norm_num)
     _ = 1100 * h ^ 2 := by ring
  have hT3 : ‖(deriv (L (t + h)) z - deriv (L t) z) * ((h : ℂ) * z * u z)‖ ≤ 124000 * h ^ 2 := by
   rw [norm_mul, norm_mul, norm_mul, nR, aop hh0]; have h1 := h24 z hz; have h2 := h7 z (bscb hz40)
   have h3 : h * ‖z‖ * ‖u z‖ ≤ 2 * h := by
    have hhz : h * ‖z‖ ≤ h := by simpa using mll hzl hh0.le
    calc h * ‖z‖ * ‖u z‖ ≤ h * 2 := mul_le_mul hhz h2 (nnn _) hh0.le
      _ = 2 * h := mul_comm _ _
   calc ‖deriv (L (t + h)) z - deriv (L t) z‖ * (h * ‖z‖ * ‖u z‖)
       ≤ (62000 * h) * (2 * h) := mul_le_mul h1 h3 (by positivity) (by positivity)
     _ = 124000 * h ^ 2 := by ring
  have hT4 : ‖log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z)‖ ≤ 70 * h ^ 2 := (h6 z (bscb hz40)).2
  have ha := norm_sub_le
   (-(L (t + h) (φ z) - L (t + h) z - deriv (L (t + h)) z * (φ z - z)) + deriv (L (t + h)) z * ((z - φ z) - (h : ℂ) * z * u z) + (deriv (L (t + h)) z - deriv (L t) z) * ((h : ℂ) * z * u z))
   (log (((Real.exp h : ℝ) : ℂ) * q z) - (h : ℂ) * (1 - u z))
  have hb := norm_add_le
   (-(L (t + h) (φ z) - L (t + h) z - deriv (L (t + h)) z * (φ z - z)) + deriv (L (t + h)) z * ((z - φ z) - (h : ℂ) * z * u z))
   ((deriv (L (t + h)) z - deriv (L t) z) * ((h : ℂ) * z * u z))
  have hc := norm_add_le
   (-(L (t + h) (φ z) - L (t + h) z - deriv (L (t + h)) z * (φ z - z)))
   (deriv (L (t + h)) z * ((z - φ z) - (h : ℂ) * z * u z))
  linarith
 refine ⟨u, hu_diff, hu0, hu_re, hp_bound, fun k hk ↦ ?_⟩
 let E_fun : ℂ → ℂ := fun z ↦ (L (t + h) z - L t z) - (h : ℂ) * G_step z
 have hG_diff : DOn G_step (ball 0 (1 / 300)) :=
  (((dOnC 1).add (dOnI.mul
   ((h9.analyticOnNhd iob).deriv.differentiableOn.mono (bsb (by norm_num))))).mul
   (hu_diff.mono (bsb (by norm_num)))).sub (dOnC 1)
 have h15 : DOn (fun z : ℂ ↦ L (t + h) z - L t z) (ball 0 (1 / 300)) :=
  (h8.mono (bsb (by norm_num))).sub (h9.mono (bsb (by norm_num)))
 have h27 : DOn (fun z : ℂ ↦ (h : ℂ) * G_step z) (ball 0 (1 / 300)) := (dOnC _).mul hG_diff; have h49 : DOn E_fun (ball 0 (1 / 300)) := h15.sub h27
 have h36 : tc E_fun k = tc (L (t + h)) k - c k - (h : ℂ) * ∑ a ∈ Finset.range (k + 1), d a * tc u (k - a) := by
  dsimp only [E_fun, c]
  rw [tcoeff_sub (R := 1 / 300) (by norm_num) h15 h27,
   tcoeff_sub (R := 1 / 300) (by norm_num)
    (show DOn (L (t + h)) (ball 0 (1 / 300)) from h8.mono (bsb (by norm_num)))
    (show DOn (L t) (ball 0 (1 / 300)) from h9.mono (bsb (by norm_num))),
   tcoeff_const_mul, tcoeff_loewner_generator h9 hu_diff k hk]
 rw [← h36]
 have hbd := norm_tcoeff_le_of_norm_le (R := 1 / 300) (r := 1 / 400) (M := 600000 * h ^ 2)
  (by norm_num) (by norm_num) h49
  (fun z hz ↦ h23 z (mcb0.mpr (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num))) k
 simpa [one_div, inv_pow, mul_comm, mul_left_comm, mul_assoc] using hbd

theorem loewner_step_functional_bound {F ψ : ℝ → ℂ → ℂ}
 (hF_diff : ∀ t ≥ 0, DOn (F t) (ball 0 1))
 (hF_inj : ∀ t ≥ 0, InjOn (F t) (ball 0 1))
 (hF0 : ∀ t ≥ 0, F t 0 = 0)
 (hF' : ∀ t ≥ 0, deriv (F t) 0 = ((Real.exp t : ℝ) : ℂ))
 (hψ_diff : ∀ t ≥ 0, DOn (ψ t) (F t '' ball 0 1))
 (hψ_maps : ∀ t ≥ 0, MapsTo (ψ t) (F t '' ball 0 1) (ball 0 1))
 (hψF : ∀ t ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ψ t (F t z) = z)
 (hFψ : ∀ t ≥ 0, ∀ w ∈ F t '' ball 0 1, F t (ψ t w) = w)
 (hinc : ∀ s t, 0 ≤ s → s ≤ t → F s '' ball 0 1 ⊆ F t '' ball 0 1)
 (N : ℕ) :
 let L : ℝ → ℂ → ℂ := fun t z ↦ log (dslope (fun w ↦ ((Real.exp (-t) : ℝ) : ℂ) * F t w) 0 z)
 let Ψ : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 N,
  (4 / (k : ℝ) - (k : ℝ) * ‖tc (L t) k‖ ^ 2) * sigC N k t
 ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ t h : ℝ, 0 ≤ t → 0 < h → h ≤ 1 / 10000 →
  Ψ (t + h) - Ψ t ≤ C_N * h ^ 2 := by
 intro L Ψ; choose Cσ hCσ_nn hCσ_bound using fun k : ℕ ↦ sigmaCoeff_taylor_step N k
 let M_c : ℕ → ℝ := fun k ↦ 600000 * (400 : ℝ) ^ k; let M_cp : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) * ((k : ℝ) + 1)) * (50 : ℝ) ^ k * (2 * (40 : ℝ) ^ k)
 let B_A : ℕ → ℝ := fun k ↦ 4 + (k : ℝ) * (50 : ℝ) ^ (2 * k); let B_σ : ℝ := 2 * (10 : ℝ) ^ N; let B_dσ : ℕ → ℝ := fun k ↦ (k : ℝ) * (4 * (10 : ℝ) ^ N)
 let C_k : ℕ → ℝ := fun k ↦
  let Msq := 2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2; let MdA := 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k; let MeA := (k : ℝ) * Msq; MdA * B_dσ k + MeA * (B_σ + B_dσ k + Cσ k) + Cσ k * (B_A k + MdA)
 let C_N : ℝ := ∑ k ∈ Finset.Icc 1 N, C_k k
 have h22 : ∀ k, 0 ≤ C_k k := fun k ↦ by
  have h1 : 0 ≤ M_c k := by dsimp only [M_c]; positivity
  have h2 : 0 ≤ M_cp k := by dsimp only [M_cp]; positivity
  have h3 : 0 ≤ B_A k := by dsimp only [B_A]; positivity
  have h4 : 0 ≤ B_σ := by dsimp only [B_σ]; positivity
  have h5 : 0 ≤ B_dσ k := by dsimp only [B_dσ]; positivity
  have h6 : 0 ≤ Cσ k := hCσ_nn k; dsimp only [C_k]; positivity
 refine ⟨C_N, sum_nonneg fun k _ ↦ h22 k, fun t h ht hh0 hh_le ↦ ?_⟩
 obtain ⟨u, hu_diff, hu0, hu_re, hp_bound, hc_step⟩ := loewner_step_tcoeff_approx hF_diff hF_inj hF0 hF' hψ_diff hψ_maps hψF hFψ hinc ht hh0 hh_le
 have hg_classS : ClassS (fun w ↦ ((Real.exp (-t) : ℝ) : ℂ) * F t w) := by
  have hexp_ne : ((Real.exp (-t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-t)).ne'
  refine ⟨(dOnC _).mul (hF_diff t ht), fun z₁ hz₁ z₂ hz₂ heq ↦ hF_inj t ht hz₁ hz₂ (mul_left_cancel₀ hexp_ne heq),
   by simp [hF0 t ht], ?_⟩
  have hd := (((hF_diff t ht).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt.const_mul ((Real.exp (-t) : ℝ) : ℂ)).deriv; rw [hd, hF' t ht, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
 have h7 : ∀ k : ℕ, ‖tc (L t) k‖ ≤ (50 : ℝ) ^ k := (classS_log_small_disk_bounds hg_classS).2.2.2.2.1; let c : ℕ → ℂ := fun k ↦ tc (L t) k; let c_next : ℕ → ℂ := fun k ↦ tc (L (t + h)) k; let p : ℕ → ℂ := fun m ↦ tc u m
 let d : ℕ → ℂ := fun j ↦ if j = 0 then 1 else (j : ℂ) * c j; let cp : ℕ → ℂ := fun j ↦ ∑ a ∈ Finset.range (j + 1), d a * p (j - a)
 have h10 : ∀ k : ℕ, ‖cp k‖ ≤ M_cp k := by
  intro k; dsimp only [cp]; refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a ∈ Finset.range (k + 1), ‖d a * p (k - a)‖ ≤ ((k : ℝ) + 1) * (50 : ℝ) ^ k * (2 * (40 : ℝ) ^ k) := by
   intro a ha; have hak : a ≤ k := Nat.lt_succ_iff.mp (fmr.mp ha)
   have hda : ‖d a‖ ≤ ((k : ℝ) + 1) * (50 : ℝ) ^ k := by
    dsimp only [d]; split_ifs with ha0
    · rw [norm_one]
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (1 : ℝ) ≤ (50 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith
    · rw [norm_mul, norm_natCast]; have hca : ‖c a‖ ≤ (50 : ℝ) ^ a := h7 a; have hpow : (50 : ℝ) ^ a ≤ (50 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hak
      have ha_le : (a : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ k + 1)
      exact mul_le_mul ha_le (hca.trans hpow) (nnn _) (by positivity)
   have hpm : ‖p (k - a)‖ ≤ 2 * (40 : ℝ) ^ k :=
    (hp_bound (k - a)).trans (mll (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k a)) two_pos.le)
   rw [norm_mul]; exact mul_le_mul hda hpm (nnn _) (by positivity)
  calc ∑ a ∈ Finset.range (k + 1), ‖d a * p (k - a)‖
      ≤ ∑ _ ∈ Finset.range (k + 1), (((k : ℝ) + 1) * (50 : ℝ) ^ k * (2 * (40 : ℝ) ^ k)) :=
        sum_le_sum hterm
    _ = M_cp k := by rw [sum_const, card_range, nsmul_eq_mul]; dsimp only [M_cp]; push_cast; ring
 let A_t : ℕ → ℝ := fun k ↦ 4 / (k : ℝ) - (k : ℝ) * ‖c k‖ ^ 2; let A_next : ℕ → ℝ := fun k ↦ 4 / (k : ℝ) - (k : ℝ) * ‖c_next k‖ ^ 2; let dA : ℕ → ℝ := fun k ↦ -2 * (k : ℝ) * (cp k * star (c k)).re
 have h8 : ∀ k ∈ Finset.Icc 1 N,
  A_next k * sigC N k (t + h) - A_t k * sigC N k t ≤
   h * (dA k * sigC N k t + A_t k * (-(k : ℝ) * lamC N k t)) + C_k k * h ^ 2 := by
  intro k hk; have hk1 : 1 ≤ k := (fmi.mp hk).1; have h11 : ‖c k‖ ≤ (50 : ℝ) ^ k := h7 k; have h19 : ‖cp k‖ ≤ M_cp k := h10 k
  have h13 : ‖c_next k - c k - (h : ℂ) * cp k‖ ≤ M_c k * h ^ 2 := hc_step k hk1; let e_c : ℂ := c_next k - c k - (h : ℂ) * cp k
  have hδ_le : ‖c_next k - c k‖ ≤ (M_cp k + M_c k) * h := by
   have hsplit : c_next k - c k = (h : ℂ) * cp k + e_c := by dsimp only [e_c]; ring
   rw [hsplit]
   have h1 : ‖(h : ℂ) * cp k‖ ≤ M_cp k * h := by rw [norm_mul, nR, aop hh0]; nlinarith
   have h2 : M_c k * h ^ 2 ≤ M_c k * h :=
    mll (by nlinarith) (by dsimp only [M_c]; positivity)
   linarith [norm_add_le ((h : ℂ) * cp k) e_c]
  have h16 : |‖c_next k‖ ^ 2 - ‖c k‖ ^ 2 - 2 * h * (cp k * star (c k)).re| ≤ (2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2) * h ^ 2 := by
   have hid : ‖c_next k‖ ^ 2 - ‖c k‖ ^ 2 - 2 * h * (cp k * star (c k)).re = 2 * (e_c * star (c k)).re + ‖c_next k - c k‖ ^ 2 := by
    have h2 : ‖c_next k‖ ^ 2 = ‖c k‖ ^ 2 + 2 * (((c_next k - c k) * star (c k)).re) + ‖c_next k - c k‖ ^ 2 := by
     have hs : c_next k = c k + (c_next k - c k) := by ring
     conv_lhs => rw [hs]
     rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, mul_re, star_def, conj_re, conj_im]; ring
    have h3 : ((c_next k - c k) * star (c k)).re = h * (cp k * star (c k)).re + (e_c * star (c k)).re := by
     have hsp : c_next k - c k = (h : ℂ) * cp k + e_c := by dsimp only [e_c]; ring
     rw [hsp, add_mul, add_re, mul_assoc, re_ofReal_mul]
    linarith
   rw [hid]
   have h1 : |2 * (e_c * star (c k)).re| ≤ 2 * M_c k * (50 : ℝ) ^ k * h ^ 2 := by
    rw [abs_mul, aop two_pos]
    have h14 : |(e_c * star (c k)).re| ≤ ‖e_c‖ * ‖c k‖ := by
     calc |(e_c * star (c k)).re| ≤ ‖e_c * star (c k)‖ := arln _
       _ = ‖e_c‖ * ‖c k‖ := by rw [norm_mul, norm_star]
    have hprod : ‖e_c‖ * ‖c k‖ ≤ (M_c k * h ^ 2) * (50 : ℝ) ^ k :=
     mul_le_mul h13 h11 (nnn _) (by dsimp only [M_c]; positivity)
    linarith
   have h2 : ‖c_next k - c k‖ ^ 2 ≤ (M_cp k + M_c k) ^ 2 * h ^ 2 := by have := pow_le_pow_left₀ (nnn _) hδ_le 2; simpa [mul_pow] using this
   calc |2 * (e_c * star (c k)).re + ‖c_next k - c k‖ ^ 2|
       ≤ |2 * (e_c * star (c k)).re| + |‖c_next k - c k‖ ^ 2| := abs_add_le _ _
     _ = |2 * (e_c * star (c k)).re| + ‖c_next k - c k‖ ^ 2 := by
         rw [aonn (sq_nonneg ‖c_next k - c k‖)]
     _ ≤ _ := by linarith
  let eA : ℝ := A_next k - A_t k - h * dA k
  have h21 : |eA| ≤ (k : ℝ) * (2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2) * h ^ 2 := by
   have heq : eA = -(k : ℝ) * (‖c_next k‖ ^ 2 - ‖c k‖ ^ 2 - 2 * h * (cp k * star (c k)).re) := by dsimp only [eA, A_next, A_t, dA]; ring
   rw [heq, abs_mul, abs_neg, aonn (Nat.cast_nonneg k)]
   calc (k : ℝ) * |‖c_next k‖ ^ 2 - ‖c k‖ ^ 2 - 2 * h * (cp k * star (c k)).re|
       ≤ (k : ℝ) * ((2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2) * h ^ 2) :=
         mll h16 (Nat.cast_nonneg k)
     _ = _ := by ring
  let dσ : ℝ := -(k : ℝ) * lamC N k t; let eσ : ℝ := sigC N k (t + h) - sigC N k t - h * dσ; have heσ_le : |eσ| ≤ Cσ k * h ^ 2 := hCσ_bound k t h ht hh0.le
  have hAt_le : |A_t k| ≤ B_A k := by
   dsimp only [A_t, B_A]
   have h1 : |(4 : ℝ) / (k : ℝ)| ≤ 4 := by
    rw [aop (by positivity)]
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
   have h2 : (k : ℝ) * ‖c k‖ ^ 2 ≤ (k : ℝ) * (50 : ℝ) ^ (2 * k) := by
    have hsq : ‖c k‖ ^ 2 ≤ (50 : ℝ) ^ (2 * k) := by have := pow_le_pow_left₀ (nnn _) h11 2; rwa [← pow_mul, mul_comm] at this
    exact mll hsq (Nat.cast_nonneg k)
   calc |4 / (k : ℝ) - (k : ℝ) * ‖c k‖ ^ 2|
       ≤ |4 / (k : ℝ)| + |(k : ℝ) * ‖c k‖ ^ 2| := abs_sub _ _
     _ = |4 / (k : ℝ)| + (k : ℝ) * ‖c k‖ ^ 2 := by rw [aonn (show 0 ≤ (k : ℝ) * ‖c k‖ ^ 2 by positivity)]
     _ ≤ 4 + (k : ℝ) * (50 : ℝ) ^ (2 * k) := by linarith
  have h15 : |dA k| ≤ 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k := by
   dsimp only [dA]
   rw [show -2 * (k : ℝ) * (cp k * star (c k)).re = -(2 * (k : ℝ)) * (cp k * star (c k)).re by ring,
    abs_mul, abs_neg, aonn (by positivity)]
   have h14 : |(cp k * star (c k)).re| ≤ M_cp k * (50 : ℝ) ^ k := by
    calc |(cp k * star (c k)).re| ≤ ‖cp k * star (c k)‖ := arln _
      _ = ‖cp k‖ * ‖c k‖ := by rw [norm_mul, norm_star]
      _ ≤ M_cp k * (50 : ℝ) ^ k := mul_le_mul h19 h11 (nnn _) (by dsimp only [M_cp]; positivity)
   calc 2 * (k : ℝ) * |(cp k * star (c k)).re| ≤ 2 * (k : ℝ) * (M_cp k * (50 : ℝ) ^ k) :=
         mll h14 (by positivity)
     _ = _ := by ring
  have hσ_le : |sigC N k t| ≤ B_σ := by
   have h1 := sigmaCoeff_norm_le N k hk1 ht; have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
   have h3 : 0 ≤ 2 * (10 : ℝ) ^ N := by positivity
   calc |sigC N k t| ≤ 2 * (10 : ℝ) ^ N * Real.exp (-t) := h1
     _ ≤ 2 * (10 : ℝ) ^ N * 1 := mll h2 h3
     _ = B_σ := by dsimp only [B_σ]; ring
  have h9 : |lamC N k t| ≤ 4 * (10 : ℝ) ^ N := by
   have hnn := lambdaCoeff_nonneg N k ht; have hsub := sigmaCoeff_sub_succ N k ht; have hnn2 := lambdaCoeff_nonneg N (k + 1) ht
   have hσ2 : |sigC N (k + 1) t| ≤ 2 * (10 : ℝ) ^ N := by
    have h1 := sigmaCoeff_norm_le N (k + 1) (by omega) ht; have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc |sigC N (k + 1) t| ≤ 2 * (10 : ℝ) ^ N * Real.exp (-t) := h1
      _ ≤ 2 * (10 : ℝ) ^ N * 1 := mll h2 (by positivity)
      _ = 2 * (10 : ℝ) ^ N := mul_one _
   rw [aonn hnn]; linarith [(abs_le.mp hσ_le).2, (abs_le.mp hσ2).1]
  have hdσ_le : |dσ| ≤ B_dσ k := by dsimp only [dσ, B_dσ]; rw [abs_mul, abs_neg, aonn (Nat.cast_nonneg k)]; exact mll h9 (Nat.cast_nonneg k)
  have h12 : A_next k * sigC N k (t + h) - A_t k * sigC N k t -
   h * (dA k * sigC N k t + A_t k * dσ) =
   h ^ 2 * (dA k * dσ) + eA * (sigC N k t + h * dσ + eσ) + eσ * (A_t k + h * dA k) := by
   have h25 : A_next k = A_t k + h * dA k + eA := by dsimp only [eA]; ring
   have hσ_eq : sigC N k (t + h) = sigC N k t + h * dσ + eσ := by dsimp only [eσ]; ring
   rw [h25, hσ_eq]; ring
  have hT1 : |h ^ 2 * (dA k * dσ)| ≤ (2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k * B_dσ k) * h ^ 2 := by
   rw [abs_mul, abs_mul, aonn (sq_nonneg h), mul_comm (h ^ 2)]
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul h15 hdσ_le (abs_nonneg _) (by dsimp only [M_cp]; positivity)) (sq_nonneg h)
  have hT2 : |eA * (sigC N k t + h * dσ + eσ)| ≤ ((k : ℝ) * (2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2) * (B_σ + B_dσ k + Cσ k)) * h ^ 2 := by
   rw [abs_mul]
   have hfac : |sigC N k t + h * dσ + eσ| ≤ B_σ + B_dσ k + Cσ k := by
    have h1 : |h * dσ| ≤ B_dσ k := by
     rw [abs_mul, aop hh0]
     calc h * |dσ| ≤ 1 * B_dσ k := mul_le_mul (by linarith) hdσ_le (abs_nonneg _) zle1
       _ = B_dσ k := one_mul _
    have h2 : |eσ| ≤ Cσ k := heσ_le.trans
     (by calc Cσ k * h ^ 2 ≤ Cσ k * 1 := mll (by nlinarith) (hCσ_nn k)
           _ = Cσ k := mul_one _)
    have ha := abs_add_le (sigC N k t + h * dσ) eσ; have hb := abs_add_le (sigC N k t) (h * dσ); linarith
   have hmul := mul_le_mul h21 hfac (abs_nonneg _) (by dsimp only [M_c, M_cp]; positivity); linarith
  have hT3 : |eσ * (A_t k + h * dA k)| ≤ (Cσ k * (B_A k + 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k)) * h ^ 2 := by
   rw [abs_mul]
   have hfac : |A_t k + h * dA k| ≤ B_A k + 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k := by
    have h1 : |h * dA k| ≤ 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k := by
     rw [abs_mul, aop hh0]
     calc h * |dA k| ≤ 1 * (2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k) :=
           mul_le_mul (by linarith) h15 (abs_nonneg _) zle1
       _ = 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k := one_mul _
    linarith [abs_add_le (A_t k) (h * dA k)]
   have hmul := mul_le_mul heσ_le hfac (abs_nonneg _) (by have := hCσ_nn k; positivity); linarith
  have htot : |A_next k * sigC N k (t + h) - A_t k * sigC N k t - h * (dA k * sigC N k t + A_t k * dσ)| ≤ C_k k * h ^ 2 := by
   rw [h12]; have ha := abs_add_le (h ^ 2 * (dA k * dσ) + eA * (sigC N k t + h * dσ + eσ)) (eσ * (A_t k + h * dA k)); have hb := abs_add_le (h ^ 2 * (dA k * dσ)) (eA * (sigC N k t + h * dσ + eσ))
   have hsum : (2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k * B_dσ k) * h ^ 2 +
    ((k : ℝ) * (2 * M_c k * (50 : ℝ) ^ k + (M_cp k + M_c k) ^ 2) * (B_σ + B_dσ k + Cσ k)) * h ^ 2 +
    (Cσ k * (B_A k + 2 * (k : ℝ) * M_cp k * (50 : ℝ) ^ k)) * h ^ 2 = C_k k * h ^ 2 := by
    dsimp only [C_k]; ring
   linarith
  linarith [(abs_le.mp htot).2]
 have hfirst_le_zero :
  ∑ k ∈ Finset.Icc 1 N, (dA k * sigC N k t + A_t k * (-(k : ℝ) * lamC N k t)) ≤ 0 := by
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (dA k * sigC N k t + A_t k * (-(k : ℝ) * lamC N k t)) =
   -∑ m ∈ Finset.Icc 1 N, lamC N m t *
    (4 - ‖d m‖ ^ 2 + 2 * (((m : ℂ) * cp m) * star (c m)).re +
     4 * ∑ j ∈ Finset.Ico 1 m, (((j : ℂ) * cp j) * star (c j)).re) := by
   have h17 : ∀ j : ℕ, (((j : ℂ) * cp j) * star (c j)).re = (j : ℝ) * (cp j * star (c j)).re := fun j ↦ by
    rw [mul_assoc, show ((j : ℂ)) = ((j : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
   have hpart1 : ∑ k ∈ Finset.Icc 1 N, A_t k * (-(k : ℝ) * lamC N k t) = -∑ m ∈ Finset.Icc 1 N, lamC N m t * (4 - ‖d m‖ ^ 2) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun m hm ↦ ?_; have hm1 : 1 ≤ m := (fmi.mp hm).1
    have h23 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hdm : ‖d m‖ ^ 2 = (m : ℝ) ^ 2 * ‖c m‖ ^ 2 := by dsimp only [d]; rw [if_neg (by omega), norm_mul, norm_natCast, mul_pow]
    dsimp only [A_t]; rw [hdm]; field_simp [h23]
   have h20 : ∑ k ∈ Finset.Icc 1 N, dA k * sigC N k t =
    -∑ m ∈ Finset.Icc 1 N, lamC N m t *
     (2 * (((m : ℂ) * cp m) * star (c m)).re +
      4 * ∑ j ∈ Finset.Ico 1 m, (((j : ℂ) * cp j) * star (c j)).re) := by
    let w : ℕ → ℝ := fun k ↦ (k : ℝ) * (cp k * star (c k)).re
    have h24 : ∀ k, dA k = -2 * w k := fun k ↦ by dsimp only [dA, w]; ring
    have hσ_sub : ∀ k ∈ Finset.Icc 1 N,
     dA k * sigC N k t = -2 * w k * lamC N k t -
      4 * ∑ m ∈ Finset.Ioc k N, w k * lamC N m t := by
     intro k hk; rw [h24 k, sigmaCoeff_eq_sum_lambdaCoeff N ht k (fmi.mp hk).1 (fmi.mp hk).2, ← mul_sum]; ring
    rw [sum_congr rfl hσ_sub, sum_sub_distrib, ← mul_sum]
    have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ioc k N, w k * lamC N m t = ∑ m ∈ Finset.Icc 1 N, lamC N m t * ∑ j ∈ Finset.Ico 1 m, w j := by
     calc ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ioc k N, w k * lamC N m t
         = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, if k < m then w k * lamC N m t else 0 := by
           refine sum_congr rfl fun k hk ↦ ?_
           rw [← sum_filter]
           refine sum_congr ?_ fun _ _ ↦ rfl
           ext m; simp only [Finset.mem_Ioc, mem_filter, fmi]; omega
       _ = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if k < m then w k * lamC N m t else 0 :=
           sum_comm
       _ = ∑ m ∈ Finset.Icc 1 N, lamC N m t * ∑ j ∈ Finset.Ico 1 m, w j := by
           refine sum_congr rfl fun m hm ↦ ?_
           rw [← sum_filter, mul_sum]
           have hmN : m ≤ N := (fmi.mp hm).2
           have hfilt : (Finset.Icc 1 N).filter (fun k ↦ k < m) = Finset.Ico 1 m := by
             ext k; simp only [mem_filter, fmi, Finset.mem_Ico]; omega
           rw [hfilt]; exact sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hswap, ← sum_neg_distrib]
    rw [show (∑ x ∈ Finset.Icc 1 N, -2 * w x * lamC N x t) - 4 * ∑ m ∈ Finset.Icc 1 N, lamC N m t * ∑ j ∈ Finset.Ico 1 m, w j = ∑ m ∈ Finset.Icc 1 N, (-2 * w m * lamC N m t -
      4 * (lamC N m t * ∑ j ∈ Finset.Ico 1 m, w j)) by
     rw [sum_sub_distrib, ← mul_sum]]
    refine sum_congr rfl fun m _ ↦ ?_
    simp_rw [h17]; dsimp only [w]; ring
   rw [sum_add_distrib, h20, hpart1, ← neg_add, ← sum_add_distrib]
   congr 1; exact sum_congr rfl fun m _ ↦ by ring
  rw [hsplit]; refine neg_nonpos.mpr (sum_nonneg fun m hm ↦ ?_); have hm1 : 1 ≤ m := (fmi.mp hm).1; have h18 : 0 ≤ lamC N m t := lambdaCoeff_nonneg N m ht
  have hp0 : p 0 = 1 := by dsimp only [p]; rw [tcoeff_def]; simp [iteratedDeriv_zero, hu0]
  have hez := ekhad_zeilberger_fact1 c p hp0 m hm1; have hpos := ekhad_zeilberger_nonneg hu_diff hu0 hu_re (ezQ d m) m; exact mul_nonneg h18 (hez ▸ hpos)
 have hsum_step : Ψ (t + h) - Ψ t ≤
  h * ∑ k ∈ Finset.Icc 1 N, (dA k * sigC N k t + A_t k * (-(k : ℝ) * lamC N k t)) +
   C_N * h ^ 2 := by
  dsimp only [Ψ, C_N]; rw [← sum_sub_distrib, mul_sum, sum_mul, ← sum_add_distrib]; exact sum_le_sum fun k hk ↦ h8 k hk
 nlinarith

/-- **Milin's Inequality for Dilated Univalent Functions**: If `f` is holomorphic and injective on `ball 0 R` (`1 < R`) with `f 0 = 0` and `deriv f 0 = 1`, then its small-disk logarithm `L z = log (dslope f 0 z)` satisfies Milin's inequality for every `N ≥ 1`. - -/
theorem milin_inequality_of_dilation {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
 (hf_diff : DOn f (ball 0 R)) (hf_inj : InjOn f (ball 0 R))
 (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) (N : ℕ) :
 let L : ℂ → ℂ := fun z ↦ log (dslope f 0 z)
 0 ≤ ∑ k ∈ Finset.Icc 1 N,
  ((N + 1 - k : ℕ) : ℝ) * (4 / (k : ℝ) - (k : ℝ) * ‖tc L k‖ ^ 2) := by
 intro L; obtain ⟨F, ψ, hF0_eq, hF_diff, hF_inj, hF0, hF', hψ_diff, hψ_maps, hψF, hFψ, hinc⟩ := exists_loewner_chain hR hf_diff hf_inj hf0 hf'0
 obtain ⟨C_N, hCN_nn, hstep⟩ := loewner_step_functional_bound hF_diff hF_inj hF0 hF' hψ_diff hψ_maps hψF hFψ hinc N; let L_t : ℝ → ℂ → ℂ := fun t z ↦ log (dslope (fun w ↦ ((Real.exp (-t) : ℝ) : ℂ) * F t w) 0 z)
 let Ψ : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 N,
  (4 / (k : ℝ) - (k : ℝ) * ‖tc (L_t t) k‖ ^ 2) * sigC N k t
 have hΨ_le : ∀ T : ℝ, 0 < T → Ψ T ≤ Ψ 0 := by
  intro T hT
  have htele : ∀ M : ℕ, 1 ≤ M → T / (M : ℝ) ≤ 1 / 10000 → Ψ T - Ψ 0 ≤ C_N * T ^ 2 / (M : ℝ) := by
   intro M hM hh_le; let h : ℝ := T / (M : ℝ)
   have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
   have hh0 : 0 < h := div_pos hT hM_pos
   have h5 : Ψ T - Ψ 0 = ∑ j ∈ Finset.range M, (Ψ (((j + 1 : ℕ) : ℝ) * h) - Ψ ((j : ℝ) * h)) := by
    have h1 := Finset.sum_range_sub (fun j : ℕ ↦ Ψ ((j : ℝ) * h)) M; have hMT : (M : ℝ) * h = T := mul_div_cancel₀ T hM_pos.ne'; simpa [hMT] using h1.symm
   rw [h5]
   have hterm : ∀ j ∈ Finset.range M, Ψ (((j + 1 : ℕ) : ℝ) * h) - Ψ ((j : ℝ) * h) ≤ C_N * h ^ 2 := by
    intro j _
    have heq : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
    rw [heq]; exact hstep ((j : ℝ) * h) h (by positivity) hh0 hh_le
   calc ∑ j ∈ Finset.range M, (Ψ (((j + 1 : ℕ) : ℝ) * h) - Ψ ((j : ℝ) * h))
       ≤ ∑ _ ∈ Finset.range M, (C_N * h ^ 2) := sum_le_sum hterm
     _ = (M : ℝ) * (C_N * (T / (M : ℝ)) ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]
     _ = C_N * T ^ 2 / (M : ℝ) := by field_simp [hM_pos.ne']
  by_contra hgt; push Not at hgt
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (10000 * T) (C_N * T ^ 2 / (Ψ T - Ψ 0))); let M : ℕ := max M₀ 1; have hM1 : 1 ≤ M := lmr _ _
  have h12 : max (10000 * T) (C_N * T ^ 2 / (Ψ T - Ψ 0)) < (M : ℝ) :=
   lt_of_lt_of_le hM₀ (by exact_mod_cast lml M₀ 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hh_le : T / (M : ℝ) ≤ 1 / 10000 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith [lml (10000 * T) (C_N * T ^ 2 / (Ψ T - Ψ 0))]
  have h1 := htele M hM1 hh_le
  have h2 : C_N * T ^ 2 / (M : ℝ) < Ψ T - Ψ 0 := by rw [div_lt_iff₀ hM_pos]; have h3 : C_N * T ^ 2 / (Ψ T - Ψ 0) < (M : ℝ) := lt_of_le_of_lt (lmr _ _) h12; have h4 := (div_lt_iff₀ (sub_pos.mpr hgt)).mp h3; linarith
  linarith
 let B : ℝ := ∑ k ∈ Finset.Icc 1 N, (4 + (k : ℝ) * (50 : ℝ) ^ (2 * k)) * (2 * (10 : ℝ) ^ N)
 have hΨ_decay : ∀ T : ℝ, 0 < T → |Ψ T| ≤ B * Real.exp (-T) := by
  intro T hT
  have hg_S : ClassS (fun w ↦ ((Real.exp (-T) : ℝ) : ℂ) * F T w) := by
   have hne : ((Real.exp (-T) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-T)).ne'
   refine ⟨(dOnC _).mul (hF_diff T hT.le), fun z₁ hz₁ z₂ hz₂ heq ↦ hF_inj T hT.le hz₁ hz₂ (mul_left_cancel₀ hne heq),
    by simp [hF0 T hT.le], ?_⟩
   have hd := (((hF_diff T hT.le).differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt.const_mul ((Real.exp (-T) : ℝ) : ℂ)).deriv
   rw [hd, hF' T hT.le, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  have h6 := (classS_log_small_disk_bounds hg_S).2.2.2.2.1; dsimp only [Ψ, B]; rw [sum_mul]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_); have hk1 : 1 ≤ k := (fmi.mp hk).1; rw [abs_mul]
  have h13 : |4 / (k : ℝ) - (k : ℝ) * ‖tc (L_t T) k‖ ^ 2| ≤ 4 + (k : ℝ) * (50 : ℝ) ^ (2 * k) := by
   have h1 : |(4 : ℝ) / (k : ℝ)| ≤ 4 := by
    rw [aop (by positivity)]
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
   have h2 : ‖tc (L_t T) k‖ ^ 2 ≤ (50 : ℝ) ^ (2 * k) := by have := pow_le_pow_left₀ (nnn _) (h6 k) 2; rwa [← pow_mul, mul_comm] at this
   calc |4 / (k : ℝ) - (k : ℝ) * ‖tc (L_t T) k‖ ^ 2|
       ≤ |4 / (k : ℝ)| + |(k : ℝ) * ‖tc (L_t T) k‖ ^ 2| := abs_sub _ _
     _ = |4 / (k : ℝ)| + (k : ℝ) * ‖tc (L_t T) k‖ ^ 2 := by
         rw [aonn (show 0 ≤ (k : ℝ) * ‖tc (L_t T) k‖ ^ 2 by positivity)]
     _ ≤ 4 + (k : ℝ) * (50 : ℝ) ^ (2 * k) := by nlinarith [mll h2 (Nat.cast_nonneg k)]
  have hσ_bd : |sigC N k T| ≤ 2 * (10 : ℝ) ^ N * Real.exp (-T) := sigmaCoeff_norm_le N k hk1 hT.le
  calc |4 / (k : ℝ) - (k : ℝ) * ‖tc (L_t T) k‖ ^ 2| * |sigC N k T|
      ≤ (4 + (k : ℝ) * (50 : ℝ) ^ (2 * k)) * (2 * (10 : ℝ) ^ N * Real.exp (-T)) :=
        mul_le_mul h13 hσ_bd (abs_nonneg _) (by positivity)
    _ = _ := by ring
 have hΨ0_nn : 0 ≤ Ψ 0 := by
  by_contra hlt; push Not at hlt
  have hB_nn : 0 ≤ B := sum_nonneg fun k _ ↦ by positivity
  have h9 : 0 < (B + 1) / (-Ψ 0) := div_pos (by linarith) (by linarith); let T : ℝ := max 1 (Real.log ((B + 1) / (-Ψ 0)) + 1)
  have h7 : 0 < T := lt_of_lt_of_le zlt1 (lml _ _); have h11 : Real.log ((B + 1) / (-Ψ 0)) < T := lt_of_lt_of_le (by linarith) (lmr _ _)
  have h8 : Real.exp (-T) < (-Ψ 0) / (B + 1) := by
   have h1 : Real.exp (-T) < Real.exp (-Real.log ((B + 1) / (-Ψ 0))) := Real.exp_lt_exp.mpr (neg_lt_neg h11)
   have h2 : Real.exp (-Real.log ((B + 1) / (-Ψ 0))) = (-Ψ 0) / (B + 1) := by rw [Real.exp_neg, Real.exp_log h9, inv_div]
   exact h1.trans_eq h2
  have h1 := hΨ_le T h7; have h2 := (abs_le.mp (hΨ_decay T h7)).1
  have h3 : B * Real.exp (-T) < -Ψ 0 := by
   have hB1 : B * Real.exp (-T) ≤ (B + 1) * Real.exp (-T) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-T)).le
   have hB2 : (B + 1) * Real.exp (-T) < (B + 1) * ((-Ψ 0) / (B + 1)) :=
    mul_lt_mul_of_pos_left h8 (by linarith)
   rw [mul_div_cancel₀ _ (by linarith : B + 1 ≠ 0)] at hB2; linarith
  linarith
 have h10 : L_t 0 =ᶠ[𝓝 0] L := by
  refine Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun z hz ↦ ?_
  dsimp only [L_t, L]; congr 1
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, dslope_same]
    have hev : (fun w ↦ ((Real.exp (-0 : ℝ) : ℝ) : ℂ) * F 0 w) =ᶠ[𝓝 0] f :=
     Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun w hw ↦ by
      simp [hF0_eq w hw]
    exact hev.deriv_eq
  · simp only [dslope_of_ne _ hz0, slope_def_field, sub_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul, hF0_eq z hz, hF0_eq 0 (mbs zlt1)]
 have hΨ0_eq : Ψ 0 = ∑ k ∈ Finset.Icc 1 N, ((N + 1 - k : ℕ) : ℝ) * (4 / (k : ℝ) - (k : ℝ) * ‖tc L k‖ ^ 2) := by
  dsimp only [Ψ]; refine sum_congr rfl fun k hk ↦ ?_; have hkN : k ≤ N := (fmi.mp hk).2; rw [tcoeff_congr h10, sigmaCoeff_zero hkN, mul_comm]; congr 1; rw [Nat.cast_sub (by omega : k ≤ N + 1)]; push_cast; ring
 rwa [← hΨ0_eq]

/-- **de Branges's Theorem (The Bieberbach Conjecture)**: Every normalized `1`-valent (univalent) holomorphic function `f` on the open unit disk satisfies `‖coeff f n‖ ≤ n * ‖coeff f 1‖` for all `n > 1`. - -/
theorem bieberbach_conjecture {f : ℂ → ℂ} {n : ℕ}
 (hp : GoodmanConjecture.IsPValent f 1) (hn : GoodmanConjecture.IsNormalized f) (hgt : 1 < n) :
 ‖GoodmanConjecture.coeff f n‖ ≤ (n : ℝ) * ‖GoodmanConjecture.coeff f 1‖ := by
 obtain ⟨hf_diff, hf_inj, hf0, hf'0⟩ := isPValent_one_props hp hn
 have h1 : GoodmanConjecture.coeff f 1 = deriv f 0 := by rw [GoodmanConjecture.coeff]; simp [iteratedDeriv_one]
 have h2 : ∀ r : ℝ, 0 < r → r < 1 → r ^ (n - 1) * ‖GoodmanConjecture.coeff f n‖ ≤ (n : ℝ) * ‖GoodmanConjecture.coeff f 1‖ := by
  intro r hr0 hr1; obtain ⟨hg_diff, hg_inj, hg_S, hg_coeff⟩ := dilation_isClassS hr0 hr1 hf_diff hf_inj hf0 hf'0
  let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z) / ((r : ℂ) * deriv f 0); have h6 : 1 < 1 / r := (one_lt_div hr0).mpr hr1; have hmilin := milin_inequality_of_dilation h6 hg_diff hg_inj hg_S.2.2.1 hg_S.2.2.2 (n - 1)
  have hmilin' : 0 ≤ ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ) * (4 / (k : ℝ) - (k : ℝ) * ‖tc (fun z ↦ log (dslope g 0 z)) k‖ ^ 2) := by
   have heq : n - 1 + 1 = n := by omega
   simpa only [heq] using hmilin
  obtain ⟨hL_diff, hL0, hL_exp, _, _, _, _, _⟩ := classS_log_small_disk_bounds hg_S; have h4 := milin_implies_bieberbach (R := 1 / 40) (by norm_num) hL_diff hL0 hL_exp n (by omega) hmilin'
  rw [hg_coeff n, norm_mul, norm_div, norm_mul, norm_pow, nR, aop hr0, ← h1] at h4
  have h5 : r ^ n / (r * ‖GoodmanConjecture.coeff f 1‖) = r ^ (n - 1) / ‖GoodmanConjecture.coeff f 1‖ := by
   have hpow : r ^ n = r * r ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
   rw [hpow, mul_div_mul_left _ _ hr0.ne']
  rw [h5, div_mul_eq_mul_div] at h4; have h3 : 0 < ‖GoodmanConjecture.coeff f 1‖ := norm_pos_iff.mpr (h1.symm ▸ hf'0); exact (div_le_iff₀ h3).mp h4
 have ht : Tendsto (fun r : ℝ ↦ r ^ (n - 1) * ‖GoodmanConjecture.coeff f n‖) (𝓝[<] 1)
  (𝓝 (‖GoodmanConjecture.coeff f n‖)) := by
  have hc : Continuous (fun r : ℝ ↦ r ^ (n - 1) * ‖GoodmanConjecture.coeff f n‖) := by fun_prop
  simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
 have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ^ (n - 1) * ‖GoodmanConjecture.coeff f n‖ ≤ (n : ℝ) * ‖GoodmanConjecture.coeff f 1‖ := by
  filter_upwards [Ioo_mem_nhdsLT zlt1] with r hr
  exact h2 r hr.1 hr.2
 exact le_of_tendsto ht hev

end Bieberbach

/-- Final solution closing `OMA.R_GoodmanConjecture_goodman_conjecture_R1.H1` (de Branges's Theorem / the Bieberbach Conjecture). - -/
theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R1.H1 := fun _ _ hp hn hgt ↦ Bieberbach.bieberbach_conjecture hp hn hgt
