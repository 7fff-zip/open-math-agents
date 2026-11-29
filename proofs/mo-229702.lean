import OMAStatements.S_mo_229702
import Mathlib

open UniqueFactorizationMonoid

namespace Mo229702

noncomputable def F (n : ℕ) : ℂ := 1 / ((n : ℂ) * ((radical n : ℕ) : ℂ))

theorem F_zero : F 0 = 0 := by simp [F]

theorem F_one : F 1 = 1 := by simp [F]

theorem F_mul {m n : ℕ} (h : Nat.Coprime m n) : F (m * n) = F m * F n := by
  simp only [F]
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp h), div_mul_div_comm, one_mul]
  push_cast
  ring_nf

theorem radical_le_of_squarefree_dvd {a n : ℕ} (ha : Squarefree a) (hn : n ≠ 0) (h : a ∣ n) :
    a ≤ radical n := by
  have h1 : radical a = a := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree ha]
  have h2 : radical a ∣ radical n := radical_dvd_radical h hn
  rw [h1] at h2
  exact Nat.le_of_dvd (Nat.radical_pos n) h2

theorem F_summable : Summable (fun n => ‖F n‖) := by
  choose a b hab hsq using Nat.sq_mul_squarefree
  let φ : ℕ → ℕ × ℕ := fun n => (a n, b n)
  have hφ : Function.Injective φ := by
    intro m n h
    simp only [φ, Prod.mk.injEq] at h
    calc m = b m ^ 2 * a m := (hab m).symm
      _ = b n ^ 2 * a n := by rw [h.1, h.2]
      _ = n := hab n
  let g : ℕ × ℕ → ℝ := fun x => (1 / (x.1 : ℝ) ^ 2) * (1 / (x.2 : ℝ) ^ 2)
  have hg : Summable g := by
    have h2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
    have h0 : (0 : ℕ → ℝ) ≤ fun k : ℕ => 1 / (k : ℝ) ^ 2 := fun k => by
      show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2
      positivity
    have := Summable.mul_of_nonneg h2 h2 h0 h0
    exact this
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hg.comp_injective hφ)
  simp only [Function.comp, g, φ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [F_zero, norm_zero]; positivity
  have ha0 : a n ≠ 0 := fun h => by simpa [h] using hsq n
  have hb0 : b n ≠ 0 := by
    intro h; have := hab n; rw [h] at this; simp at this; omega
  have hrad : a n ≤ radical n :=
    radical_le_of_squarefree_dvd (hsq n) hn.ne' (Dvd.intro_left _ (hab n))
  have hnorm : ‖F n‖ = 1 / ((n : ℝ) * ((radical n : ℕ) : ℝ)) := by
    simp only [F]
    rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [hnorm, div_mul_div_comm, one_mul]
  have hapos : (0 : ℝ) < a n := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbpos : (0 : ℝ) < b n := by exact_mod_cast Nat.pos_of_ne_zero hb0
  apply one_div_le_one_div_of_le (by positivity)
  have hn' : (n : ℝ) = (b n : ℝ) ^ 2 * a n := by exact_mod_cast (hab n).symm
  have hr : (a n : ℝ) ≤ ((radical n : ℕ) : ℝ) := by exact_mod_cast hrad
  rw [hn']
  have : (b n : ℝ) ^ 2 * a n * a n ≤ (b n : ℝ) ^ 2 * a n * ((radical n : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  nlinarith

theorem F_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p ^ (e + 1)) = ((p : ℂ)⁻¹) ^ 2 * ((p : ℂ)⁻¹) ^ e := by
  have hr : radical (p ^ (e + 1)) = p := by
    rw [radical_pow _ (Nat.succ_ne_zero e), Nat.radical_eq_prod_primeFactors,
      hp.primeFactors, Finset.prod_singleton]
  simp only [F, hr]
  push_cast
  rw [one_div, inv_pow, inv_pow, ← mul_inv]
  congr 1
  ring

theorem F_euler_factor {p : ℕ} (hp : p.Prime) :
    ∑' e, F (p ^ e) = 1 + ((p : ℂ)⁻¹) ^ 2 * (1 - (p : ℂ)⁻¹)⁻¹ := by
  have hlt : ‖(p : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_left (((p : ℂ)⁻¹) ^ 2)
  have h : HasSum (fun e => F (p ^ e)) (1 + ((p : ℂ)⁻¹) ^ 2 * (1 - (p : ℂ)⁻¹)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, F_one, add_sub_cancel_left]
    simpa only [F_prime_pow_succ hp] using hgeo
  exact h.tsum_eq

theorem factor_identity (x : ℂ) (hx : x ≠ 0) (h1 : x - 1 ≠ 0) (h2 : x ^ 2 - 1 ≠ 0)
    (h3 : x ^ 3 - 1 ≠ 0) (h6 : x ^ 6 - 1 ≠ 0) :
    (1 + x⁻¹ ^ 2 * (1 - x⁻¹)⁻¹) * (1 - (x ^ 6)⁻¹)⁻¹ = (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ := by
  have e1 : 1 - x⁻¹ = (x - 1) / x := by field_simp
  have e2 : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have e3 : 1 - (x ^ 3)⁻¹ = (x ^ 3 - 1) / x ^ 3 := by field_simp
  have e6 : 1 - (x ^ 6)⁻¹ = (x ^ 6 - 1) / x ^ 6 := by field_simp
  rw [e1, e2, e3, e6, inv_div, inv_div, inv_div, inv_div]
  field_simp
  ring

theorem pow_sub_one_ne {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) : (p : ℂ) ^ k - 1 ≠ 0 := by
  rw [sub_ne_zero]
  have : 1 < p ^ k := Nat.one_lt_pow hk hp.one_lt
  exact_mod_cast this.ne'

theorem cpow_neg_nat (x : ℂ) (k : ℕ) : x ^ (-(k : ℂ)) = (x ^ k)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

end Mo229702

open Mo229702 in
theorem OMA.solution : type_of% @OMA.S_mo_229702.main := by
  have hρ := EulerProduct.eulerProduct_hasProd F_one (fun h => F_mul h) F_summable F_zero
  have hz : ∀ k : ℕ, 1 < k → HasProd (fun p : Nat.Primes => (1 - ((p : ℂ) ^ k)⁻¹)⁻¹)
      (riemannZeta k) := by
    intro k hk
    have := riemannZeta_eulerProduct_hasProd (s := (k : ℂ)) (by simpa using (by exact_mod_cast hk : (1 : ℝ) < k))
    simpa only [cpow_neg_nat] using this
  have h2 := hz 2 (by norm_num)
  have h3 := hz 3 (by norm_num)
  have h6 := hz 6 (by norm_num)
  have hL := hρ.mul h6
  have hR := h2.mul h3
  have hfun : (fun p : Nat.Primes => (∑' e, F (p ^ e)) * (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹) =
      (fun p : Nat.Primes => (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹) := by
    funext p
    rw [F_euler_factor p.prop]
    exact factor_identity _ (by exact_mod_cast p.prop.ne_zero)
      (by simpa using pow_sub_one_ne p.prop 1 one_ne_zero) (pow_sub_one_ne p.prop 2 two_ne_zero)
      (pow_sub_one_ne p.prop 3 (by norm_num)) (pow_sub_one_ne p.prop 6 (by norm_num))
  rw [hfun] at hL
  have heq : (∑' n, F n) * riemannZeta 6 = riemannZeta 2 * riemannZeta 3 := by
    have := hL.unique hR
    simpa using this
  have h6ne : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hval : ∑' n, F n = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by
    rw [eq_div_iff h6ne, heq]
  have hsum : HasSum F (riemannZeta 2 * riemannZeta 3 / riemannZeta 6) := by
    rw [← hval]; exact (F_summable.of_norm).hasSum
  have hinj : Function.Injective (fun n : ℕ+ => (n : ℕ)) := PNat.coe_injective
  rw [← hinj.hasSum_iff] at hsum
  · exact hsum
  · intro x hx
    have : x = 0 := by
      by_contra h
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    rw [this, F_zero]
