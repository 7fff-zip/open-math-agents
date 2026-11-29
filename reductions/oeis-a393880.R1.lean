import OMAStatements.S_oeis_a393880

/-!
STATUS: PARTIAL

Hanna's inverse theta series, OEIS A393880. Kotěšovec conjectured the root
growth constant 1 + √3. The ring-theoretic part proves that every formal
solution with zero constant term has precisely the registered coefficients,
which use a different finite iteration at each degree. The analytic residuals
are a slit-disk continuation with a logarithmic derivative singularity from
Jacobi inversion, and a general logarithmic coefficient transfer in the sense
of Flajolet and Odlyzko (SIAM J. Discrete Math. 3 (1990), 216–240).
-/

namespace Hanna
open PowerSeries

private noncomputable def truncStep {R : Type*} [CommRing R] (m : ℕ) (F : PowerSeries R) :=
  X + X^2 + ∑ j ∈ Finset.range (m+1), (-1 : PowerSeries R)^j * F^((j+2)^2)

private def IsThetaSeries {R : Type*} [CommRing R] (F : PowerSeries R) : Prop :=
  constantCoeff F = 0 ∧ ∀ n, coeff n F = coeff n (truncStep n F)

private theorem raise_pow {R : Type*} [CommRing R] {F G : PowerSeries R} {k e : ℕ}
    (hF : X ∣ F) (hG : X ∣ G) (hd : X^k ∣ F-G) (he : 2 ≤ e) :
    X^(k+1) ∣ F^e-G^e := by
  obtain ⟨j, rfl⟩ : ∃ j, e=j+2 := ⟨e-2,by omega⟩
  rw [show F^(j+2)-G^(j+2)= (F^(j+1)-G^(j+1))*F + (F-G)*G^(j+1) by ring,pow_succ]
  apply dvd_add
  · exact mul_dvd_mul (hd.trans (sub_dvd_pow_sub_pow ..)) hF
  · exact mul_dvd_mul hd (hG.trans (dvd_pow_self _ (by omega)))

private theorem raise_step {R : Type*} [CommRing R] {F G : PowerSeries R} {k : ℕ} (m : ℕ)
    (hF : X ∣ F) (hG : X ∣ G) (hd : X^k ∣ F-G) :
    X^(k+1) ∣ truncStep m F - truncStep m G := by
  simp only [truncStep,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (raise_pow hF hG hd ((show 2 ≤ i+2 by omega).trans (Nat.le_self_pow (by decide) _))) _

private theorem trunc_zero {R : Type*} [CommRing R] {F : PowerSeries R} (m : ℕ)
    (hF : constantCoeff F=0) : constantCoeff (truncStep m F)=0 := by
  simp [truncStep,hF]

private theorem trunc_precision {R : Type*} [CommRing R] {F : PowerSeries R}
    (hF : IsThetaSeries F) {m i : ℕ} (hi : i ≤ m) : coeff i (truncStep m F) = coeff i F := by
  rw [hF.2 i]
  -- Terms beyond the degree in question vanish.
  simp only [truncStep,map_add,map_sum]
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : i+1 ≤ m+1)) _ _
  · intro j hj
    have hj' : i<j := by simpa using (Finset.mem_sdiff.mp hj).2
    have hd : X^(i+1) ∣ F^((j+2)^2) :=
      (pow_dvd_pow X ((show i+1 ≤ j+2 by omega).trans (Nat.le_self_pow (by decide) _))).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hF.1) _)
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd _) i (by omega)
  · intro j hj; rfl

private theorem agrees {R : Type*} [CommRing R] {F : PowerSeries R} (hF : IsThetaSeries F)
    (m : ℕ) (k : ℕ) (hk : k ≤ m+1) : X^k ∣ F-(truncStep m)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have orig : X^(k+1) ∣ F-truncStep m F := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      simp [trunc_precision hF (by omega : j ≤ m)]
    have iter0 (j : ℕ) : constantCoeff ((truncStep m)^[j] (0:PowerSeries R))=0 := by
      induction j with
      | zero => simp
      | succ j hj => rw [Function.iterate_succ_apply']; exact trunc_zero _ hj
    have hd := raise_step m (X_dvd_iff.mpr hF.1) (X_dvd_iff.mpr (iter0 k)) (ih (by omega))
    rw [Function.iterate_succ_apply']
    convert dvd_add orig hd using 1; ring

private theorem map_iter (n j : ℕ) :
    PowerSeries.map (Int.castRingHom ℝ) ((OMA.S_oeis_a393880.step n)^[j] 0)
    = (truncStep n)^[j] 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp [truncStep,OMA.S_oeis_a393880.step,ih]

theorem source_coeff (F : PowerSeries ℝ) (hF : IsThetaSeries F) (n : ℕ) :
    (OMA.S_oeis_a393880.a n : ℝ) = coeff n F := by
  have hc := X_pow_dvd_iff.mp (agrees hF n (n+1) le_rfl) n (by omega)
  rw [map_sub,sub_eq_zero] at hc
  rw [hc,←map_iter,coeff_map]
  rfl

end Hanna

open Filter Topology

namespace HannaTheta

theorem rootRate (a : ℕ → ℝ) (b K : ℝ) (hb : 0 < b) (hK : 0 < K)
    (h : Tendsto (fun n : ℕ => a n * n * (Real.log n)^2 / b^n) atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (𝓝 b) := by
  let c := fun n : ℕ => a n * n * (Real.log n)^2 / b^n
  let e := fun n : ℕ => 1 / (n : ℝ)
  have hc : Tendsto c atTop (𝓝 K) := h
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcroot : Tendsto (fun n => (c n)^(e n)) atTop (𝓝 1) := by
    simpa using hc.rpow he (Or.inl hK.ne')
  have hnroot : Tendsto (fun n : ℕ => (n : ℝ)^(e n)) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(e n)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnroot
    · filter_upwards [hl] with n hn using Real.one_le_rpow hn (by dsimp [e]; positivity)
    · filter_upwards [hl] with n hn
      exact Real.rpow_le_rpow (by linarith) (Real.log_le_self (by positivity)) (by dsimp [e]; positivity)
  have hquot := ((hcroot.mul (tendsto_const_nhds (x:=b))).div
    (hnroot.mul (ht.pow 2)) (by norm_num))
  apply (show Tendsto (fun n : ℕ => c n ^ e n * b / ((n:ℝ)^e n * ((Real.log n)^e n)^2))
      atTop (𝓝 b) by simpa [Pi.div_def] using hquot).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),hl,hc.eventually (lt_mem_nhds hK)] with n hn hl' hc'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log n := by linarith
  have hbase : (b^n)^(e n) = b := by
    rw [← Real.rpow_natCast_mul hb.le]
    simp [e,hn'.ne']
  have hprod : a n = c n * b^n / ((n:ℝ)*(Real.log n)^2) := by
    dsimp [c]
    field_simp
  have heq := Real.div_rpow (mul_nonneg hc'.le (pow_nonneg hb.le n))
    (mul_nonneg hn'.le (sq_nonneg (Real.log n))) (e n)
  change _ = (a n)^(e n)
  conv_rhs => rw [hprod, heq, Real.mul_rpow hc'.le (pow_nonneg hb.le n),
    hbase, Real.mul_rpow hn'.le (sq_nonneg _)]
  have hs := Real.rpow_natCast_mul hlog.le 2 (e n)
  have hr := Real.rpow_mul_natCast hlog.le (e n) 2
  rw [mul_comm] at hr
  rw [← hs, hr]

end HannaTheta

namespace OMA.R_oeis_a393880_R1
open Hanna Filter Topology PowerSeries

/-- Inverting the Jacobi theta function through its positive cusp gives the normalized
derivative of the zero-constant solution this slit-disk logarithmic behavior. -/
def H1 : Prop := ∃ (F : PowerSeries ℝ) (g : ℂ → ℂ),
  (constantCoeff F = 0 ∧ ∀ n, coeff n F = coeff n
    (X + X^2 + ∑ j ∈ Finset.range (n+1), (-1 : PowerSeries ℝ)^j * F^((j+2)^2))) ∧
  let c := fun n : ℕ => (coeff (n+1) F) * (n+1) / (1+Real.sqrt 3)^(n+1)
  let S := {u : ℂ | ‖u‖ < 1001/1000 ∧ 1-u ∈ Complex.slitPlane}
  DifferentiableOn ℂ g S ∧
    (∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u^n) (g u)) ∧
    Tendsto (fun u : ℂ => g u * (1-u) * (1-Complex.log (1-u))^2) (𝓝[S] 1)
      (𝓝 ((Real.pi^2/4 : ℝ) : ℂ))

/-- A logarithmic singularity-analysis transfer at pole exponent one. -/
def H2 : Prop := ∀ (c : ℕ → ℝ) (g : ℂ → ℂ) (K : ℝ),
  let S := {u : ℂ | ‖u‖ < 1001/1000 ∧ 1-u ∈ Complex.slitPlane}
  (DifferentiableOn ℂ g S ∧
    (∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u^n) (g u)) ∧
    Tendsto (fun u : ℂ => g u * (1-u) * (1-Complex.log (1-u))^2) (𝓝[S] 1) (𝓝 (K : ℂ))) →
    Tendsto (fun n : ℕ => c n * (Real.log (n+1))^2) atTop (𝓝 K)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393880.main := by
  rintro ⟨F,g,hF,hg⟩ ht
  apply HannaTheta.rootRate _ _ (Real.pi^2/4) (by positivity) (by positivity)
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert ht _ g _ hg using 1
  ext n
  rw [source_coeff F hF]
  push_cast
  ring
end OMA.R_oeis_a393880_R1
