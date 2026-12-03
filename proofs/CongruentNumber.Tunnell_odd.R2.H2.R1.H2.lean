import OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H2_R1
import Mathlib

namespace CongruentTraceAux

open Finset

lemma trace_eq_neg_sum (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x) := by
  let f (x : ZMod p.val) := x^3 - (n : ZMod p.val)^2*x
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hf (x : ZMod p.val) : ((univ.filter fun y : ZMod p.val => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p.val) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  change (p.val : ℤ) - ((univ.filter fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = f xy.1).card : ℤ) = - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (f x)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
  simp [ZMod.card]

theorem traceOfFrobenius_twist (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p.val ≠ 2) (hn : ¬ p.val ∣ n) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) -
        (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2 = xy.1^3 - ((1 : ℕ) : ZMod p.val)^2 * xy.1)).card) := by
  have hn0 : (n : ZMod p.val) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  rw [trace_eq_neg_sum n p hp, trace_eq_neg_sum 1 p hp, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p.val) hn0)
    (fun x : ZMod p.val => quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x))]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar (ZMod p.val) (((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x)) = _
  rw [show ((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x) =
    (n : ZMod p.val)^2 * ((n : ZMod p.val)*(x^3-x)) by ring, map_mul, quadraticChar_sq_one' hn0]
  simp [map_mul]

lemma weight_prime_power (p : Nat.Primes) (s : ℝ) (k : ℕ) (a : ℂ) :
    a / ((p.val ^ k : ℕ) : ℂ) ^ (s : ℂ) = a * ((p.val : ℂ) ^ (-(s : ℂ))) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]

theorem tsum_of_euler_recurrence (c : ℕ → ℂ) (A B : ℂ) (hs : Summable c)
    (h0 : c 0 = 1) (h1 : c 1 = A)
    (hr : ∀ r, c (r + 2) = A * c (r + 1) - B * c r) :
    HasSum c ((1 - A + B)⁻¹) := by
  let S := ∑' k, c k
  let S1 := ∑' k : ℕ, c (k + 1)
  let S2 := ∑' k : ℕ, c (k + 2)
  have hs1 : Summable (fun k : ℕ => c (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hS0 : S = 1 + S1 := by simpa only [S, S1, h0] using hs.tsum_eq_zero_add
  have hS1 : S1 = A + S2 := by simpa only [S1, S2, h1] using hs1.tsum_eq_zero_add
  have hS2 : S2 = A * S1 - B * S := by
    dsimp only [S2, S1, S]
    simp_rw [hr]
    rw [Summable.tsum_sub (hs1.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have heq : (1 - A + B) * S = 1 := by
    linear_combination (1 - A) * hS0 + hS1 + hS2
  have hne : 1 - A + B ≠ 0 := by
    intro hz
    simp [hz] at heq
  have hS : S = (1 - A + B)⁻¹ := by
    field_simp [hne]
    simpa [mul_comm] using heq
  exact hS ▸ hs.hasSum

end CongruentTraceAux


/-! The Gaussian Euler product and the holomorphic regularization of its weight-one kernel. -/

section

/-
# The base curve and its eta product

The coefficients of η(4z)²η(8z)² are sums of primary Gaussian integers of
fixed norm. Finite Gaussian binomial identities prove the theta expansion,
including Jacobi's cubic identity by differentiation. Coprime factorization
and prime-power recurrences on the Gaussian integers give the Hecke relations.
For split primes the quartic Jacobi sum has norm p, and the rational subgroup
of order eight determines the primary generator giving the Frobenius trace.
-/

/- Primary generators in the Gaussian coefficient formula for η(4τ)²η(8τ)². -/


/-
# The base curve and its eta product

The coefficients of η(4z)²η(8z)² are sums of primary Gaussian integers of
fixed norm. Finite Gaussian binomial identities prove the theta expansion,
including Jacobi's cubic identity by differentiation. Coprime factorization
and prime-power recurrences on the Gaussian integers give the Hecke relations.
For split primes the quartic Jacobi sum has norm p, and the rational subgroup
of order eight determines the primary generator giving the Frobenius trace.
-/

/- Primary generators in the Gaussian coefficient formula for η(4τ)²η(8τ)². -/

namespace TunnellGaussian

open GaussianInt

def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1

lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega

lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]

lemma primary_star {z : GaussianInt} (hz : Primary z) : Primary (star z) := by
  rw [primary_iff] at hz ⊢
  change (-z.im) % 2 = 0 ∧ (z.re - z.im) % 4 = 1
  omega

lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring

lemma units_cases {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [norm_sq] at h
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.re+1), sq_nonneg (u.re-1), sq_nonneg u.im]
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.im+1), sq_nonneg (u.im-1), sq_nonneg u.re]
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨hi₁, hi₂⟩ := hi
  interval_cases h₁ : u.re <;> interval_cases h₂ : u.im <;> simp_all

lemma primary_unit_eq_one {u : GaussianInt} (h : Primary u) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  rcases units_cases hu with h | h | h | h <;> rcases h with ⟨hr, hi⟩ <;> simp [hr,hi] at h'
  ext <;> assumption

lemma primary_associated_eq {z w : GaussianInt} (hz : Primary z) (hw : Primary w) (h : Associated z w) :
    z = w := by
  obtain ⟨u,rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide

lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, Primary w ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, Primary w ∧ Associated w v := by
    by_cases hs : (v.re + v.im) % 4 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hi,hs⟩, Associated.refl _⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · change (-v.im)%2 = 0 ∧ (-v.re + -v.im)%4 = 1
        omega
      · simpa using associated_mul_unit_left v (-1) (isUnit_neg.mpr isUnit_one)
  by_cases he : z.im % 2 = 0
  · exact orient _ he (by omega)
  · let i : GaussianInt := ⟨0,1⟩
    have hu : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) i).mp (by decide)
    obtain ⟨w,hw,hwz⟩ := orient (z*i)
      (by change (z.re * 1 + z.im * 0)%2 = 0; omega)
      (by change (z.re * 0 + -1*z.im*1)%2 = 1; omega)
    exact ⟨w,hw,hwz.trans (associated_mul_unit_left z i hu)⟩

lemma primary_odd_norm {z : GaussianInt} (h : Primary z) : z.norm % 2 = 1 := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two]
  have := (primary_iff _).mp h
  omega

lemma coprime_of_norms {z w : GaussianInt} (hc : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have h := hc.isCoprime.map (Int.castRingHom GaussianInt)
  have hz : z ∣ (z.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hw : w ∣ (w.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  apply IsCoprime.of_isCoprime_of_dvd_right _ hw
  apply IsCoprime.of_isCoprime_of_dvd_left _ hz
  simpa using h

lemma norm_dvd_sq {z : GaussianInt} {m : ℕ} (h : z ∣ (m : GaussianInt)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.norm.natAbs, ?_⟩
  have he := congrArg (fun t : GaussianInt => t.norm.natAbs) hw
  simpa [sq, Int.natAbs_mul] using he

lemma scalar_split {a b m n : ℕ} (h : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m := by
  apply Nat.dvd_antisymm
  · apply ((h.pow_left 2).coprime_dvd_left ha).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply ((h.pow_right 2).coprime_dvd_right hb).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _

lemma primary_factor {z : GaussianInt} {m n : ℕ} (hz : Primary z) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : GaussianInt, Primary v ∧ Primary w ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by
    rw [← Nat.cast_mul, ← hn, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have hvm := scalar_split hc (norm_dvd_sq hv) (norm_dvd_sq hw) hn
  have hwn := scalar_split hc.symm (norm_dvd_sq hw) (norm_dvd_sq hv)
    (by simpa only [mul_comm] using hn)
  have ho := primary_odd_norm hz
  rw [Zsqrtd.norm_mul, Int.mul_emod] at ho
  have hvodd : v.norm % 2 = 1 := by
    by_contra he
    have e : v.norm % 2 = 0 := by omega
    simp [e] at ho
  obtain ⟨t,ht,htv⟩ := exists_primary_associate v hvodd
  have htvn := Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ) ≤ 0) htv
  obtain ⟨u,hu⟩ := htv
  have he : v*w = t*(u*w) := by rw [← hu, mul_assoc]
  have hwu := (primary_mul_iff ht).mp (he ▸ hz)
  have hun := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) (u:GaussianInt)).mpr u.isUnit
  refine ⟨t, u*w, ht, hwu, by simpa only [htvn] using hvm, ?_, he⟩
  simpa only [Zsqrtd.norm_mul, hun, one_mul] using hwn

lemma primary_factor_unique {v w v' w' : GaussianInt} (hv : Primary v) (hv' : Primary v')
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; simp [e] at hv; have := primary_odd_norm hv; simp at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : GaussianInt | Primary z ∧ z.norm.natAbs = n}.Finite := by
  let box := Set.Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
  have hf : box.Finite := Set.finite_Icc _ _
  apply ((hf.prod hf).image (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt))).subset
  rintro ⟨a,b⟩ ⟨-, hn⟩
  have h := GaussianInt.abs_natCast_norm (⟨a,b⟩ : GaussianInt)
  rw [hn, norm_sq] at h
  change (n:ℤ) = a^2 + b^2 at h
  refine ⟨(a,b), ⟨?_,?_⟩,rfl⟩
  · constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg b,sq_nonneg a]
  · constructor <;> nlinarith [sq_nonneg (b-1),sq_nonneg (b+1),sq_nonneg b,sq_nonneg a]

noncomputable def shell (n : ℕ) : Finset GaussianInt := (shell_finite n).toFinset

lemma mem_shell {z : GaussianInt} {n : ℕ} : z ∈ shell n ↔ Primary z ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset

noncomputable def mass (n : ℕ) : GaussianInt := ∑ z ∈ shell n, z

theorem mass_mul {m n : ℕ} (hc : m.Coprime n) : mass (m*n) = mass m * mass n := by
  classical
  unfold mass
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1*p.2)
  · rintro ⟨v,w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨hvp,hvn⟩ := mem_shell.mp hv
    obtain ⟨hwp,hwn⟩ := mem_shell.mp hw
    exact mem_shell.mpr ⟨(primary_mul_iff hvp).mpr hwp, by simp [hvn,hwn,Int.natAbs_mul,mul_comm]⟩
  · rintro ⟨v,w⟩ hvw ⟨v',w'⟩ hvw' he
    simp only [Finset.mem_product,mem_shell] at hvw hvw'
    have h := primary_factor_unique hvw.1.1 hvw'.1.1 (by simpa only [hvw.1.2,hvw.2.2] using hc.symm)
      (hvw.1.2.trans hvw'.1.2.symm) (hvw.2.2.trans hvw'.2.2.symm) he
    exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    obtain ⟨v,w,hv,hw,hvm,hwn,he⟩ := primary_factor hP hc.symm (by simpa only [mul_comm] using hn)
    exact ⟨(v,w),Finset.mem_product.mpr ⟨mem_shell.mpr ⟨hv,hvm⟩,mem_shell.mpr ⟨hw,hwn⟩⟩,he.symm⟩
  · intro p _
    exact mul_comm _ _

theorem mass_real (n : ℕ) : (mass n).im = 0 := by
  have hs : star (mass n) = mass n := by
    unfold mass
    rw [star_sum]
    apply Finset.sum_bij (fun z _ => star z)
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact mem_shell.mpr ⟨primary_star hP, by simpa using hn⟩
    · intro _ _ _ _ h
      exact star_injective h
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact ⟨star z,mem_shell.mpr ⟨primary_star hP,by simpa using hn⟩,star_star _⟩
    · intro _ _; rfl
  have := congrArg Zsqrtd.im hs
  change -(mass n).im = (mass n).im at this
  omega

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) :
    (mass (m*n)).re = (mass m).re * (mass n).re := by simp [mass_mul hc,mass_real]

end TunnellGaussian

namespace TunnellGaussian

open GaussianInt Finset

lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm

lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))

lemma mem_shell_image {r : GaussianInt} {p n : ℕ} (hr : Primary r) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : GaussianInt) :
    z ∈ (shell n).image (r * ·) ↔ z ∈ shell (p*n) ∧ r ∣ z := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw, hwn⟩ := mem_shell.mp hw
    exact ⟨mem_shell.mpr ⟨(primary_mul_iff hr).mpr hw, by simp [Int.natAbs_mul, hrn, hwn]⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨hz, w, rfl⟩
    obtain ⟨hz, hn⟩ := mem_shell.mp hz
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hrn] at hn
    exact Finset.mem_image.mpr ⟨w, mem_shell.mpr ⟨(primary_mul_iff hr).mp hz,
      Nat.eq_of_mul_eq_mul_left hp hn⟩, rfl⟩

lemma shell_sum_image (r : GaussianInt) (hr : r ≠ 0) (n : ℕ) :
    ∑ z ∈ (shell n).image (r * ·), z = r * mass n := by
  rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hr h)]
  exact (Finset.mul_sum ..).symm

lemma norm_dvd_by_prime {p : ℕ} {r z : GaussianInt} (hr : Prime r) (hrp : r ∣ (p : GaussianInt))
    (hz : p ∣ z.norm.natAbs) : r ∣ z ∨ star r ∣ z := by
  have h : r ∣ z * star z := (norm_product z).symm ▸ hrp.trans (Nat.cast_dvd_cast hz)
  rcases hr.dvd_mul.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha⟩ := h
    right
    exact ⟨star a, by simpa [mul_comm] using congrArg star ha⟩

lemma split_recurrence {r : GaussianInt} {p : ℕ} (hp : p.Prime) (hr : r ∈ shell p)
    (hne : r ≠ star r) (hsm : mass p = r + star r) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : GaussianInt) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := (shell (p^(k+1))).image (r * ·)
  let C := (shell (p^(k+1))).image (star r * ·)
  have hmB (z : GaussianInt) : z ∈ B ↔ z ∈ shell (p^(k+2)) ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : GaussianInt) : z ∈ C ↔ z ∈ shell (p^(k+2)) ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = shell (p^(k+2)) := by
    ext z
    rw [mem_union,hmB,hmC]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hnz := (mem_shell.mp hz).2
      rcases norm_dvd_by_prime hprime (fact ▸ dvd_mul_right r (star r)) (z := z)
          (by rw [hnz]; exact dvd_pow_self p (by omega)) with hv | hv
      · exact Or.inl ⟨hz,hv⟩
      · exact Or.inr ⟨hz,hv⟩
  have hInt : B ∩ C = (shell (p^k)).image ((p : GaussianInt) * ·) := by
    have hpP : Primary (p : GaussianInt) := fact ▸ (primary_mul_iff hP).mpr hPs
    have hpn : (p : GaussianInt).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
    ext z
    rw [mem_inter,hmB,hmC,mem_shell_image hpP hpn (pow_pos hp.pos 2), ← pow_add,
        add_comm 2 k]
    constructor
    · rintro ⟨⟨hz, a, rfl⟩, _, h⟩
      obtain ⟨w, rfl⟩ := (hsprime.dvd_mul.mp h).resolve_left hno
      exact ⟨hz, w, by rw [← fact, mul_assoc]⟩
    · rintro ⟨hz, h⟩
      rw [← fact] at h
      exact ⟨⟨hz,(dvd_mul_right _ _).trans h⟩,hz,(dvd_mul_left _ _).trans h⟩
  have eqn := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun z => z)
  rw [hUnion, hInt, shell_sum_image _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at eqn
  change mass _ + _ = _ + _ at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image _ hprime.ne_zero, shell_sum_image _ hsprime.ne_zero] at eqn
  rw [hsm, add_mul]
  exact eq_sub_of_add_eq eqn

lemma inert_recurrence (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hprime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hall (z : GaussianInt) (h : p ∣ z.norm.natAbs) : (p : GaussianInt) ∣ z := by
    rcases norm_dvd_by_prime hprime dvd_rfl h with h' | h'
    · exact h'
    · simpa using h'
  have hP : Primary (-(p : GaussianInt)) := by
    rw [primary_iff]
    change (-(0 : ℤ)) % 2 = 0 ∧ (-(p:ℤ) + -0) % 4 = 1
    omega
  have hN : (-(p : GaussianInt)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have h0 : shell p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,hn⟩ := mem_shell.mp hz
    obtain ⟨a,ha⟩ := hall z (hn ▸ dvd_rfl)
    have h : p^2 ∣ p := by
      refine ⟨a.norm.natAbs, ?_⟩
      rw [ha] at hn
      simpa [sq, Int.natAbs_mul] using hn.symm
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have hi : shell (p^(k+2)) = (shell (p^k)).image ((-(p : GaussianInt)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply hall
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  have hem : mass p = 0 := by simp [mass,h0]
  have hmass : mass (p^(k+2)) = -(p : GaussianInt) * mass (p^k) := by
    unfold mass at *
    rw [hi, shell_sum_image _ (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rfl
  simp [hmass,hem]


lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ shell p) :
    shell p = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ shell p := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hwn⟩ := mem_shell.mp hw
    have hwprim := norm_prime hp hwn
    have hzprim := norm_prime hp hn
    have hstprim := norm_prime hp (mem_shell.mp hstar).2
    have H : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.natCast_natAbs_norm, hn, ← hwn,
        GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hwprim.dvd_or_dvd H with h | h
    · have := primary_associated_eq hwP hzP (hwprim.associated_of_dvd hzprim h)
      simp [this]
    · have := primary_associated_eq hwP (primary_star hzP)
        (hwprim.associated_of_dvd hstprim h)
      simp [this]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> assumption

lemma distinct_star_of_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hn : z.norm.natAbs = p) :
    z ≠ star z := by
  intro e
  have h := congrArg Zsqrtd.im e
  change z.im = -z.im at h
  have hi : z.im = 0 := by omega
  rw [norm_sq, hi, zero_pow (by decide : 2 ≠ 0), add_zero, Int.natAbs_pow] at hn
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (show (z.re.natAbs ^ 2).Prime by rwa [hn])

theorem mass_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  by_cases h3 : p % 4 = 3
  · exact inert_recurrence p hp h3 k
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq h3
  let w : GaussianInt := ⟨a,b⟩
  have hw : w.norm = p := by
    rw [norm_sq]
    change (a : ℤ)^2 + (b : ℤ)^2 = p
    exact_mod_cast hab
  obtain ⟨r, hr, he⟩ := exists_primary_associate w (by
    rw [hw]; exact_mod_cast hp.eq_two_or_odd.resolve_left hodd)
  have hn : r.norm.natAbs = p := by
    rw [Zsqrtd.norm_eq_of_associated (by decide : (-1 : ℤ) ≤ 0) he,hw,Int.natAbs_natCast]
  have hr' := mem_shell.mpr (And.intro hr hn)
  have hne := distinct_star_of_prime hp hn
  apply split_recurrence hp hr' hne _ k
  simp [mass, shell_split_prime hp hr', hne]

theorem coefficient_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    (mass (p^(k+2))).re =
      (mass p).re * (mass (p^(k+1))).re - (p : ℤ) * (mass (p^k)).re := by
  rw [mass_prime_power p hp hodd k]
  simp [mass_real]

end TunnellGaussian

/-
# Local properties of the congruent-number curves
-/

namespace TunnellPeriodCoates

open WeierstrassCurve WeierstrassCurve.Affine

def E {K : Type*} [CommRing K] (n : K) : WeierstrassCurve K := ⟨0,0,0,-n^2,0⟩

lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (E n).Δ = 64*n^6 := by
  simp [E, Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (E n).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff, E, sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (E n).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(E n).IsElliptic] : Nat.card (E n).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (E n).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma eight_dvd_of_four_two {G : Type*} [AddCommGroup G] (P Q : G)
    (h4 : (4:ℕ) • P = 0) (hp : (2:ℕ) • P ≠ 0) (hq : (2:ℕ) • Q = 0)
    (hq0 : Q ≠ 0) (hdiff : Q ≠ (2:ℕ) • P) : 8 ∣ Nat.card G := by
  have hord : addOrderOf P = 4 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide) h4
    intro p hp' hdiv
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
      (hp'.dvd_of_dvd_pow (by simpa using hdiv : p ∣ 2^2))
    subst p
    exact hp
  let H := AddSubgroup.zmultiples P
  have hnon : Q ∉ H := by
    rintro ⟨m,hm⟩
    have hred : (m % 4) • P = Q := by
      simpa [hord, hm] using (mod_addOrderOf_zsmul P m)
    have hlo := Int.emod_nonneg m (by decide : (4:ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos m (by decide : 0 < (4:ℤ))
    generalize hr : m % 4 = a at hred hlo hhi
    interval_cases a
    · exact hq0 (by simpa using hred.symm)
    · have hPQ : P = Q := by simpa using hred
      exact hp (hPQ ▸ hq)
    · exact hdiff (by exact_mod_cast hred.symm)
    · have h6 : (6:ℕ) • P = 0 := by
        calc _ = (2:ℕ) • ((3:ℕ) • P) := by rw [← mul_smul]; rfl
             _ = (2:ℕ) • Q := by rw [show (3:ℕ) • P = Q by exact_mod_cast hred]
             _ = 0 := hq
      change (4+2:ℕ) • P = 0 at h6
      rw [add_smul, h4, zero_add] at h6
      exact hp h6
  have hco : addOrderOf (Q : G ⧸ H) = 2 :=
    addOrderOf_eq_prime (by simpa only [← QuotientAddGroup.mk_nsmul, hq, QuotientAddGroup.mk_zero])
      (fun h => hnon ((QuotientAddGroup.eq_zero_iff _).mp h))
  have hdiv := addOrderOf_dvd_natCard (Q : G ⧸ H)
  rw [hco] at hdiv
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H, Nat.card_zmultiples, hord]
  omega


lemma eight_dvd_points_base (p : ℕ) [Fact p.Prime] (hp : p%4=1) :
    8 ∣ ((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2^2 = xy.1^3-xy.1)).card + 1) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W := E (1 : ZMod p)
  have : W.IsElliptic := E_elliptic h2 one_ne_zero
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi2 : i^2 = -1 := by simpa [pow_two] using hi.symm
  have hy : (1-i : ZMod p) ≠ 0 := by
    intro h
    have hii : i=1 := (sub_eq_zero.mp h).symm
    rw [hii, one_pow] at hi2
    apply h2
    linear_combination hi2
  have H0 : W.toAffine.Equation 0 0 := by simp [W, E]
  have HQ : W.toAffine.Equation 1 0 := by simp [W, E_equation]
  have HP : W.toAffine.Equation i (1-i) := by
    rw [E_equation]; linear_combination -(i-1)*hi2
  let R := Affine.Point.mk H0
  let Q := Affine.Point.mk HQ
  let P := Affine.Point.mk HP
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have hQ : Q ≠ 0 := Affine.Point.some_ne_zero _
  have hQR : Q ≠ R := by
    change Affine.Point.some _ _ _ ≠ Affine.Point.some _ _ _
    simp
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have q2 : (2:ℕ) • Q=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have hneg : 1-i ≠ W.toAffine.negY i (1-i) := by
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
    intro h
    apply (mul_ne_zero h2 hy)
    linear_combination h
  have hs : W.toAffine.slope i i (1-i) (1-i) = -(1+i) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    apply (div_eq_iff (sub_ne_zero.mpr hneg)).mpr
    simp only [W,E,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,one_pow]
    linear_combination hi2
  have hx : W.toAffine.addX i i (-(1+i)) = 0 := by
    simp only [W,E,Affine.addX,zero_mul,add_zero,sub_zero]
    linear_combination hi2
  have hh : (2:ℕ) • P = R := by
    rw [two_nsmul]
    change Affine.Point.some _ _ _ + Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.add_self_of_Y_ne hneg]
    simp only [Affine.Point.some.injEq, hs, hx, true_and]
    simp only [Affine.addY, Affine.negAddY, hx]
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
    linear_combination -hi2
  have h4 : (4:ℕ) • P = 0 := by simpa only [show (4:ℕ)=2*2 by decide, mul_smul, hh] using r2
  have he := eight_dvd_of_four_two P Q h4 (hh ▸ hR) q2 hQ (hh ▸ hQR)
  rw [card_points] at he
  simpa using he

end TunnellPeriodCoates

/- The quartic Jacobi sum for the split primes of the congruent-number base curve. -/

namespace TunnellSplit

open Finset
open scoped ComplexConjugate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def phi (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

@[simp] lemma phi_apply (a : F) : phi F a = (quadraticChar F a : ℂ) := rfl

lemma phi_square : phi F ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, phi_apply, MulChar.one_apply x.isUnit]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

lemma quadratic_unique {χ ψ : MulChar F ℂ}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hc : χ ≠ 1) (hd : ψ ≠ 1) : χ = ψ := by
  let e := MulChar.equiv_rootsOfUnity F ℂ
  let h : MulChar F ℂ →* ℂ := (Units.coeHom ℂ).comp
    ((rootsOfUnity (Fintype.card Fˣ) ℂ).subtype.comp e.toMonoidHom)
  have hi : Function.Injective h := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hn (a : MulChar F ℂ) (ha : a^2 = 1) (hb : a ≠ 1) : h a = -1 := by
    apply (sq_eq_one_iff.mp (show (h a)^2 = 1 by rw [← map_pow, ha, map_one])).resolve_left
    exact fun he => hb (hi (he.trans h.map_one.symm))
  exact hi ((hn χ hχ hc).trans (hn ψ hψ hd).symm)

theorem quartic_exists (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = phi (ZMod p) := by
  have hd : 4 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd Complex.isPrimitiveRoot_I
  refine ⟨χ, hχ, quadratic_unique ?_ phi_square ?_ ?_⟩
  · rw [← pow_mul, show 2 * 2 = 4 by decide, ← hχ, pow_orderOf_eq_one]
  · intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this
    omega
  · apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]; omega

lemma square_grouping (hc : ringChar F ≠ 2) (f : F → ℂ) :
    ∑ x : F, f (x^2) = ∑ y : F, (1 + phi F y) * f y := by
  classical
  calc
    _ = ∑ y : F, ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) := by
      rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (x^2))]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) =
          ∑ _x ∈ univ.filter (fun x : F => x^2 = y), f y :=
        sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      rw [he, sum_const, nsmul_eq_mul]
      have h := quadraticChar_card_sqrts hc y
      rw [Set.toFinset_ofPred] at h
      have hc' : ((univ.filter (fun x : F => x^2 = y)).card : ℂ) = phi F y + 1 := by
        rw [phi_apply]; exact_mod_cast h
      rw [hc', add_comm]

theorem trace_jacobi (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1)
    (χ : MulChar (ZMod p.val) ℂ) (hχ : χ ^ 2 = phi (ZMod p.val)) :
    let a : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    (a : ℂ) = -(jacobiSum χ (phi (ZMod p.val)) + jacobiSum (χ^3) (phi (ZMod p.val))) := by
  let F := ZMod p.val
  have hp2 : p.val ≠ 2 := by omega
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hn : quadraticChar (ZMod p.val) (-1) = 1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      (legendreSym.at_neg_one hp2).trans (ZMod.χ₄_nat_one_mod_four hp)
  have hφ (x : ZMod p.val) : phi (ZMod p.val) x = χ x ^ 2 := by
    rw [← hχ, MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  have hf (x : ZMod p.val) : (quadraticChar (ZMod p.val) (x^3 - x) : ℂ) =
      χ (x^2) * phi (ZMod p.val) (1-x^2) := by
    rw [show x^3 - x = (-1) * x * (1-x^2) by ring, map_mul, map_mul, hn, one_mul, Int.cast_mul,
      ← phi_apply, ← phi_apply, hφ x, map_pow]
  have ht := CongruentTraceAux.trace_eq_neg_sum 1 p hp2
  simp only [Nat.cast_one, one_pow, one_mul] at ht
  dsimp only
  rw [ht, Int.cast_neg, Int.cast_sum]
  simp_rw [hf]
  rw [square_grouping hc (fun x => χ x * phi (ZMod p.val) (1-x))]
  congr 1
  rw [jacobiSum, jacobiSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [hφ y, MulChar.pow_apply' _ (by decide : 3 ≠ 0)]
  ring

open GaussianInt in
lemma jacobi_is_gaussian {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) :
    ∃ g : GaussianInt, (g : ℂ) = jacobiSum χ (phi F) := by
  have hφ : (phi F) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, phi_square, one_pow]
  have hm := jacobiSum_mem_algebraAdjoin_of_pow_eq_one hχ hφ Complex.isPrimitiveRoot_I
  let e := GaussianInt.toComplex.toIntAlgHom
  have H : Algebra.adjoin ℤ ({Complex.I} : Set ℂ) ≤ e.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨⟨0, 1⟩, ?_⟩
    change ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  exact H hm

omit [DecidableEq F] in
lemma conj_jacobi (χ ψ : MulChar F ℂ) :
    conj (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  unfold jacobiSum
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_mul]
  exact congrArg₂ (· * ·) (χ.star_apply' _) (ψ.star_apply' _)

theorem split_trace_norm (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    let t : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    ∃ a b : ℤ, t = 2 * a ∧ a^2 + b^2 = p.val := by
  dsimp only
  obtain ⟨χ, ho, hχ⟩ := quartic_exists p.val hp
  let ψ := phi (ZMod p.val)
  have h4 : χ ^ 4 = 1 := ho ▸ pow_orderOf_eq_one χ
  have h3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact h4
  have hψ : ψ⁻¹ = ψ := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_two]; exact phi_square
  have hne {k : ℕ} (hk : ¬ 4 ∣ k) : χ ^ k ≠ 1 := by
    intro h
    exact hk (ho ▸ orderOf_dvd_of_pow_eq_one h)
  have hc : ringChar ℂ ≠ ringChar (ZMod p.val) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact p.property.ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv (F' := ℂ) hc
    (χ := χ) (φ := ψ) (by simpa using hne (k := 1) (by decide))
    (by simpa only [ψ, ← hχ] using hne (k := 2) (by decide))
    (by change χ * phi (ZMod p.val) ≠ 1; rw [← hχ, ← pow_succ']; exact hne (by decide))
  rw [← conj_jacobi, ZMod.card] at hn
  have ht := trace_jacobi p hp χ hχ
  change _ = -(jacobiSum χ ψ + jacobiSum (χ^3) ψ) at ht
  have hh : jacobiSum χ⁻¹ ψ = conj (jacobiSum χ ψ) := by rw [conj_jacobi, hψ]
  rw [h3, hh] at ht
  obtain ⟨g, hg⟩ := jacobi_is_gaussian h4
  change (g : ℂ) = jacobiSum χ ψ at hg
  rw [← hg, GaussianInt.toComplex_def₂] at hn ht
  refine ⟨-g.re, g.im, ?_, ?_⟩
  · have ht' := congrArg Complex.re ht
    simp only [Complex.intCast_re, Complex.neg_re, Complex.add_re, Complex.conj_re] at ht'
    norm_cast at ht'
    rw [Int.subNatNat_eq_coe] at ht'
    linarith
  · have hn' := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.natCast_re] at hn'
    norm_cast at hn'
    nlinarith

end TunnellSplit

/- The Frobenius trace of every congruent-number twist vanishes at primes 3 modulo 4. -/

namespace TunnellInert

open Finset Polynomial

theorem eta_zero_of_mod_four {m : ℕ} (hm : m % 4 ≠ 1) :
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m = 0 := by
  cases m with
  | zero => simp
  | succ d =>
    let P : ℤ[X] := ∏ k ∈ Icc 1 (d+1), ((1-X^k)^2 * (1-X^(2*k))^2)
    have hP : (expand ℤ 4) P =
        ∏ k ∈ Icc 1 (d+1), ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2) := by
      dsimp only [P]
      simp only [map_prod, map_mul, map_pow, map_sub, map_one, expand_X, ← pow_mul,
        ← Nat.mul_assoc]
    rw [← hP, Polynomial.coeff_X_mul, Polynomial.coeff_expand (by decide : 0 < 4)]
    exact if_neg (by omega)

theorem inert_trace_zero (n : ℕ) (p : Nat.Primes) (hp : p.val % 4 = 3) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card = 0 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hp' : p.val ≠ 2 := by omega
  let f (x : ZMod p.val) := quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x)
  have hchi : quadraticChar (ZMod p.val) (-1) = -1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      ((legendreSym.at_neg_one hp').trans (ZMod.χ₄_nat_three_mod_four hp))
  have hf (x : ZMod p.val) : f (-x) = - f x := by
    dsimp only [f]
    rw [show (-x)^3-(n : ZMod p.val)^2 * (-x) = (-1)*(x^3-(n : ZMod p.val)^2*x) by ring,
      map_mul, hchi, neg_one_mul]
  have hsum := Equiv.sum_comp (Equiv.neg (ZMod p.val)) f
  change (∑ x : ZMod p.val, f (-x)) = ∑ x : ZMod p.val, f x at hsum
  simp_rw [hf, Finset.sum_neg_distrib] at hsum
  have ht := CongruentTraceAux.trace_eq_neg_sum n p hp'
  change _ = - ∑ x : ZMod p.val, f x at ht
  omega

theorem inert_coefficient_eq_trace (p : Nat.Primes) (hp : p.val % 4 = 3) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (X * ∏ k ∈ Icc 1 p.val, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff p.val =
    (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  rw [eta_zero_of_mod_four (by omega)]
  simpa only [Nat.cast_one, one_pow, one_mul] using (inert_trace_zero 1 p hp).symm

end TunnellInert

/- Identification of the coefficient of the Gaussian Hecke theta series at every odd prime. -/

namespace TunnellSplitMass

open Finset TunnellGaussian

lemma trace_primary {a b : ℤ} (h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a) :
    Primary (⟨a,b⟩ : GaussianInt) := by
  rw [primary_iff]
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h
  push_cast at hh
  have finite_check : ∀ x y : ZMod 8, x^2 + y^2 + 1 - 2*x = 0 →
      y.val % 2 = 0 ∧ (x.val + y.val) % 4 = 1 := by decide
  obtain ⟨he,hr⟩ := finite_check _ _ hh
  have ha := ZMod.val_intCast (n := 8) a
  have hb := ZMod.val_intCast (n := 8) b
  change b%2 = 0 ∧ (a+b)%4 = 1
  omega

lemma primary_trace_exists (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    ∃ z ∈ shell p.val,
      (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - xy.1)).card = 2 * z.re := by
  obtain ⟨a,b,ht,hn⟩ := TunnellSplit.split_trace_norm p hp
  have hd := TunnellPeriodCoates.eight_dvd_points_base p.val hp
  have h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k, ?_⟩
    rw [hn, ← ht]
    omega
  have hz : (⟨a,b⟩ : GaussianInt).norm = p.val := by rw [norm_sq]; exact hn
  exact ⟨⟨a,b⟩, mem_shell.mpr ⟨trace_primary h, by simp [hz]⟩, ht⟩

theorem trace_mass_split (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  classical
  obtain ⟨z,hz,ht⟩ := primary_trace_exists p hp
  unfold mass
  rw [shell_split_prime p.property hz, sum_pair (distinct_star_of_prime p.property (mem_shell.mp hz).2), ht]
  change z.re + z.re = 2 * z.re
  ring

lemma shell_mod_four {n : ℕ} (hn : n % 4 = 3) : shell n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := GaussianInt.abs_natCast_norm z
  rw [(mem_shell.mp hz).2, norm_sq] at hh
  have h : ((n : ℕ) : ZMod 4) = 3 := by
    apply ZMod.val_injective 4
    rw [ZMod.val_natCast, hn]
    decide
  have hx := congrArg (fun k : ℤ => (k : ZMod 4)) hh
  push_cast at hx
  rw [h] at hx
  have no_three : ∀ a b : ZMod 4, (3 : ZMod 4) ≠ a^2 + b^2 := by decide
  exact no_three _ _ hx

theorem trace_mass_odd (p : Nat.Primes) (hp : p.val ≠ 2) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two hp
  rcases (show p.val % 4 = 1 ∨ p.val % 4 = 3 by obtain ⟨k,hk⟩ := ho; omega) with h|h
  · exact trace_mass_split p h
  · have ht := TunnellInert.inert_trace_zero 1 p h
    simp only [Nat.cast_one, one_pow, one_mul] at ht
    simp [mass, shell_mod_four h, ht]

end TunnellSplitMass

/- Truncated unary theta identities imply the signed two-dimensional lattice expansion. -/

namespace TunnellJacobiFiniteBridge

open Polynomial Finset

def H1 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
    ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)

def H2 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
    (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
    ∏ t ∈ Icc 1 d, (1-X^(8*t))

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma unary_to_lattice (h₁ : H1) (h₂ : H2) (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  let f (a : ℕ) : ℤ[X] := ∏ t ∈ Icc 1 d, (1-X^(a*t))
  let c (k : ℕ) : ℤ[X] := C ((-1:ℤ)^k*(2*k+1))*X^(8*(k+1).choose 2)
  let g (j : ℤ) : ℤ[X] := C (j.negOnePow:ℤ)*X^(4*j.natAbs^2)
  let S := ∑ k ∈ range (d+1), c k
  let T := ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), g j
  have hc : X^(d+1) ∣ f 8 ^ 3 - S := h₁ d
  have ht : X^(d+1) ∣ f 4 ^ 2 - T * f 8 := h₂ d
  have hd : X^(d+1) ∣ X*f 4^2*f 8^2 - X*S*T := by
    have h := dvd_add (ht.mul_left (X * f 8 ^2)) (hc.mul_left (X*T))
    convert h using 1
    ring
  have he := X_pow_dvd_iff.1 hd d (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hf : (∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)) =
      f 4^2 * f 8^2 := by simp only [f, prod_mul_distrib, prod_pow]
  rw [hf, ←mul_assoc, he]
  have hm (k : ℕ) (j : ℤ) : (X*c k*g j).coeff d =
    if (2*k+1)^2+4*j.natAbs^2=d then (((k:ℤ)+j).negOnePow:ℤ)*(2*k+1) else 0 := by
    have hp : X*c k*g j = C (((-1:ℤ)^k*(2*k+1))*(j.negOnePow:ℤ)) *
      X^(1+8*(k+1).choose 2+4*j.natAbs^2) := by
      simp only [c,g,map_mul,pow_add,pow_one]
      ring
    rw [hp,exponent_eq,coeff_C_mul_X_pow]
    simp only [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
  simp only [S,T,mul_sum,sum_mul,finsetSum_coeff,hm]
  exact Finset.sum_comm

end TunnellJacobiFiniteBridge

/- The signed lattice parametrization of the primary Gaussian integers of a fixed norm. -/

namespace TunnellEtaLattice

open Finset TunnellGaussian

def weight (k : ℕ) (j : ℤ) : ℤ := (Int.negOnePow ((k:ℤ)+j) : ℤ) * (2*(k:ℤ)+1)

def encode (k : ℕ) (j : ℤ) : GaussianInt := ⟨weight k j, 2*j⟩

lemma weight_cases (k : ℕ) (j : ℤ) :
    (weight k j = 2*(k:ℤ)+1 ∧ ((k:ℤ)+j)%2=0) ∨
    (weight k j = -(2*(k:ℤ)+1) ∧ ((k:ℤ)+j)%2=1) := by
  rcases Int.even_or_odd ((k:ℤ)+j) with h|h
  · left; rw [weight, Int.negOnePow_even _ h]; simp only [Units.val_one,one_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega
  · right; rw [weight, Int.negOnePow_odd _ h]; simp only [Units.val_one,one_mul,Units.val_neg,neg_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega

lemma primary_encode (k : ℕ) (j : ℤ) : Primary (encode k j) := by
  rw [primary_iff]
  change (2*j)%2=0 ∧ (weight k j+2*j)%4=1
  rcases weight_cases k j with ⟨h,he⟩|⟨h,he⟩ <;> omega

lemma norm_encode (k : ℕ) (j : ℤ) :
    (encode k j).norm = (2*(k:ℤ)+1)^2 + 4*j^2 := by
  rw [norm_sq]
  change (weight k j)^2+(2*j)^2 = _
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> ring

lemma abs_encode (k : ℕ) (j : ℤ) : (encode k j).re.natAbs = 2*k+1 := by
  change (weight k j).natAbs = _
  have hc : 2*(k:ℤ)+1 = ((2*k+1:ℕ):ℤ) := by push_cast; ring
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h,hc] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma encode_injective {k l : ℕ} {j h : ℤ} (e : encode k j = encode l h) : k=l ∧ j=h := by
  have a := congrArg (fun z : GaussianInt => z.re.natAbs) e
  simp only [abs_encode] at a
  have b := congrArg Zsqrtd.im e
  change 2*j=2*h at b
  omega

lemma encode_surjective {z : GaussianInt} (hz : Primary z) :
    ∃ k : ℕ, ∃ j : ℤ, encode k j = z := by
  obtain ⟨hi,hr⟩ := (primary_iff _).mp hz
  let k := z.re.natAbs/2
  let j := z.im/2
  have hj : 2*j = z.im := by dsimp [j]; omega
  have habs : z.re = (z.re.natAbs : ℤ) ∨ z.re = -(z.re.natAbs : ℤ) := Int.natAbs_eq z.re
  have hk : z.re.natAbs = 2*k+1 := by dsimp [k]; omega
  refine ⟨k,j, ?_⟩
  have hp := (primary_iff _).mp (primary_encode k j)
  change _ ∧ (weight k j + 2*j)%4=1 at hp
  ext
  · change weight k j = z.re
    rcases weight_cases k j with ⟨he,-⟩|⟨he,-⟩ <;> omega
  · exact hj

def indices (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range (n+1)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter (fun kj =>
    (2*(kj.1:ℤ)+1)^2+4*kj.2^2 = n)

lemma indices_iff (n k : ℕ) (j : ℤ) :
    (k,j) ∈ indices n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
  simp only [indices,mem_filter,mem_product,mem_range,mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_,?_,?_⟩,h⟩⟩
  · have hk : (k:ℤ) ≤ n := by nlinarith [sq_nonneg (k:ℤ),sq_nonneg j]
    omega
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j+1)]
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j-1)]

theorem mass_eq_lattice (n : ℕ) :
    (mass n).re = ∑ kj ∈ indices n, weight kj.1 kj.2 := by
  let re : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change re (∑ z ∈ shell n, z) = _
  rw [map_sum]
  symm
  apply sum_bij (fun kj _ => encode kj.1 kj.2)
  · rintro ⟨k,j⟩ h
    have hn := (indices_iff _ _ _).mp h
    exact mem_shell.mpr ⟨primary_encode k j, by simp [norm_encode,hn]⟩
  · rintro ⟨k,j⟩ _ ⟨l,h⟩ _ e
    exact Prod.ext (encode_injective e).1 (encode_injective e).2
  · intro z h
    obtain ⟨hz,hn⟩ := mem_shell.mp h
    obtain ⟨k,j,e⟩ := encode_surjective hz
    have h := GaussianInt.abs_natCast_norm z
    rw [hn, ← e, norm_encode] at h
    exact ⟨(k,j),(indices_iff _ _ _).mpr h.symm,e⟩
  · intro _ _; rfl

end TunnellEtaLattice

/- Finite Gaussian binomials and their stabilized coefficients. -/

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced

/- Finite Jacobi cubic identity by differentiating the Gaussian binomial theorem. -/

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
  have left : ∏ j ∈ range n, (f j).eval t =
      (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
    have hr := prod_range_reflect (fun j => (f j).eval t) n
    rw [← hr]
    convert reflected_fac n using 1
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
  calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
       _ = _ := by rw [ht,pow_succ]; ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp


end TunnellCubicFinite

/- Truncate the centered finite Jacobi identities at arbitrary degree. -/

namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
    (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
      ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
  let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
  change _ = ∑ k ∈ range (d+1), f k
  change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
  have htail (k : ℕ) (hk : d < k) : f k = 0 := by
    have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
    simp [f,hpow]
  have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
      ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range,not_lt] at hk
    rw [htail k (by omega),zero_mul,zero_mul]
  rw [fac_stable q hq (n:=N) (by omega)] at h
  calc
    _ = (fac q d)^2 * fac q d := by ring
    _ = _ := by
      rw [h,sum_mul,hs]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

lemma map_fac {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (fac q n) = fac (f q) n := by simp [fac]

lemma poly_fac (s n : ℕ) :
    fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

noncomputable def trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

lemma nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
  rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

theorem cubic_congruence
    (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
      fac q N ^ 2 = ∑ k ∈ range (N+1),
        ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    TunnellJacobiFiniteBridge.H1 := by
  intro d
  let t := trunc d
  let q := (X:ℤ[X])^8
  apply (AdjoinRoot.mk_eq_mk).mp
  change t _ = t _
  have he := congrArg t (hc (2*d))
  change t (fac q (2*d)^2) = t (∑ k ∈ range (2*d+1),
    ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2)*choose q (2*(2*d)+1) (2*d+1+k)) at he
  simp only [map_pow,map_fac,map_sum,map_mul,map_add,map_neg,map_one,map_ofNat,map_natCast,map_choose] at he
  have hh := cubic_stabilized (t q) d (2*d) (by omega) (trunc_pow d 8 (by decide)) he
  rw [← poly_fac]
  simp only [map_pow,map_fac,map_sum,map_mul]
  apply hh.trans
  apply sum_congr rfl
  intro k _
  have hcst (a : ℤ) : t (C a) = (a : _) := by
    rw [show C a = (a : ℤ[X]) by simp, map_intCast]
  simp only [hcst]
  push_cast
  dsimp only [q]
  rw [map_pow,← pow_mul]

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega

theorem theta_congruence
    (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
      (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
        (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
          choose (t^2) (2*N) k) : TunnellJacobiFiniteBridge.H2 := by
  intro d
  apply (AdjoinRoot.mk_eq_mk).mp
  change trunc d _ = trunc d _
  have he := theta_stabilized (trunc d (X^4)) d (2*d) (by omega) (trunc_pow d 4 (by decide)) (hc d (2*d))
  rw [← poly_fac,← poly_fac]
  have hh : trunc d (X^8) = (trunc d (X^4))^2 := by rw [← map_pow,← pow_mul]
  simp only [map_pow,map_mul,map_sum,map_fac] at he ⊢
  rw [he]
  congr 1
  · apply sum_congr rfl
    intro j _
    have hC : trunc d (C (j.negOnePow : ℤ)) = ((j.negOnePow:ℤ) : _) := by
      rw [show C (j.negOnePow:ℤ) = ((j.negOnePow:ℤ):ℤ[X]) by simp, map_intCast]
    rw [hC,← pow_mul]
  · rw [← pow_mul]

end TunnellTruncated

/- The arithmetic of the base congruent-number cusp form. -/

namespace TunnellArithmetic

open Polynomial Finset TunnellGaussian TunnellEtaLattice

theorem eta_eq_mass (h₁ : TunnellJacobiFiniteBridge.H1) (h₂ : TunnellJacobiFiniteBridge.H2) (n : ℕ) :
    (X * ∏ i ∈ Icc 1 n, ((1-(X:ℤ[X])^(4*i))^2*(1-X^(8*i))^2)).coeff n = (mass n).re := by
  rw [TunnellJacobiFiniteBridge.unary_to_lattice h₁ h₂, mass_eq_lattice]
  unfold indices
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have hsq : ((j.natAbs : ℤ)^2) = j^2 := by
    rcases Int.natAbs_eq j with h|h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
  have hiff : (2*k+1)^2+4*j.natAbs^2 = n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
    rw [← hsq]
    exact_mod_cast Iff.rfl
  simp only [hiff,weight]

end TunnellArithmetic



/- The absolutely convergent Gaussian lattice expansion of the twisted L-series. -/

namespace TunnellCMLSeries

open Finset TunnellGaussian

noncomputable def gaussianTerm (s : ℝ) (z : GaussianInt) : ℂ :=
  (z:ℂ) / (((z.norm.natAbs:ℝ)^s : ℝ):ℂ)

lemma norm_sq_real (z : GaussianInt) : (z.norm.natAbs:ℝ) = ‖(z:ℂ)‖^2 := by
  have h := congrArg Complex.re (GaussianInt.intCast_complex_norm z)
  simp only [Complex.intCast_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  rw [GaussianInt.natCast_natAbs_norm]
  exact h

lemma norm_term (s : ℝ) (hs : 3/2 < s) (z : GaussianInt) :
    ‖gaussianTerm s z‖ = ‖(z:ℂ)‖^(-(2*s-1)) := by
  rw [gaussianTerm,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),norm_sq_real]
  by_cases h : z=0
  · subst z; simp [Real.zero_rpow (by linarith : 1-2*s≠0)]
  have hz := norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr h)
  rw [← Real.rpow_natCast,← Real.rpow_mul hz.le,
    show -(2*s-1) = 1-(2:ℝ)*s by ring,Real.rpow_sub hz,Real.rpow_one]
  rfl

lemma summable_gaussianTerm (s : ℝ) (hs : 3/2 < s) : Summable (gaussianTerm s) := by
  let coords (z : GaussianInt) : Fin 2 → ℤ := ![z.re,z.im]
  have hi : Function.Injective coords := by
    intro z w h
    exact Zsqrtd.ext (congrFun h 0) (congrFun h 1)
  have h := (EisensteinSeries.summable_one_div_norm_rpow (show 2 < 2*s-1 by linarith)).comp_injective hi
  apply Summable.of_norm
  apply h.of_nonneg_of_le (fun z => norm_nonneg _)
  intro z
  rw [norm_term s hs]
  change _ ≤ ‖coords z‖^(-(2*s-1))
  have hc0 : coords 0 = 0 := by funext i; fin_cases i <;> rfl
  by_cases hz : z=0
  · subst z; rw [hc0]; simp
  have hpos : 0 < ‖coords z‖ := by
    apply norm_pos_iff.mpr
    exact fun he => hz (hi (he.trans hc0.symm))
  apply Real.rpow_le_rpow_of_nonpos hpos _ (by linarith)
  rw [EisensteinSeries.norm_eq_max_natAbs, Nat.cast_max,max_le_iff]
  constructor
  · have h := Complex.abs_re_le_norm (z:ℂ)
    simpa only [coords,Matrix.cons_val_zero,Nat.cast_max,← GaussianInt.intCast_re,
      Nat.cast_natAbs,Int.cast_abs] using h
  · have h := Complex.abs_im_le_norm (z:ℂ)
    simpa only [coords,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_max,← GaussianInt.intCast_im,
      Nat.cast_natAbs,Int.cast_abs] using h

noncomputable def twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

lemma norm_twist_le (n m : ℕ) : ‖((twistSign n m : ℤ):ℂ)‖ ≤ 1 := by
  unfold twistSign
  split
  · rcases jacobiSym.trichotomy (n:ℤ) m with h|h|h <;> simp [h]
  · simp

noncomputable def term (n : ℕ) (s : ℝ) (z : GaussianInt) : ℂ :=
  by classical exact if Primary z then (twistSign n z.norm.natAbs : ℂ) * gaussianTerm s z else 0

theorem summable_lattice (n : ℕ) (s : ℝ) (hs : 3/2<s) : Summable (term n s) := by
  classical
  apply Summable.of_norm
  apply (summable_gaussianTerm s hs).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  unfold term
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_twist_le _ _)
  · simp

noncomputable def shellEquiv : (Σ n : ℕ, ↥(shell n)) ≃ {z : GaussianInt // Primary z} where
  toFun x := ⟨x.2.val,(mem_shell.mp x.2.property).1⟩
  invFun z := ⟨z.val.norm.natAbs, z.val, mem_shell.mpr ⟨z.property,rfl⟩⟩
  left_inv := by rintro ⟨n,z,hz⟩; obtain rfl := (mem_shell.mp hz).2; rfl
  right_inv := by intro z; rfl

noncomputable def latticeValue (n : ℕ) (s : ℝ) : ℂ :=
  ∑' z : {z : GaussianInt // Primary z},
    (twistSign n z.val.norm.natAbs : ℂ) * gaussianTerm s z.val

theorem shell_expansion (n : ℕ) (s : ℝ) (hs : 3/2<s) :
    HasSum (fun m : ℕ => (twistSign n m : ℂ) * ((mass m).re : ℂ) / ((m:ℂ)^(s:ℂ)))
      (latticeValue n s) := by
  classical
  let f (z : {z : GaussianInt // Primary z}) : ℂ :=
    (twistSign n z.val.norm.natAbs : ℂ) * gaussianTerm s z.val
  have hf : Summable f := by
    simpa only [Function.comp_def,f,term,Subtype.property,if_true] using (summable_lattice n s hs).subtype Primary
  have hsum : HasSum (fun c => f (shellEquiv c)) (latticeValue n s) :=
    shellEquiv.hasSum_iff.mpr hf.hasSum
  apply hsum.sigma
  intro m
  convert hasSum_fintype (fun v : ↥(shell m) => f (shellEquiv ⟨m,v⟩)) using 1
  have cst (v : ↥(shell m)) : f (shellEquiv ⟨m,v⟩) =
      (twistSign n m : ℂ) * ((v.val : GaussianInt) : ℂ) / (m:ℂ)^(s:ℂ) := by
    change _ * (_ / _) = _
    dsimp [f,shellEquiv,gaussianTerm]
    rw [(mem_shell.mp v.property).2,Complex.ofReal_cpow (Nat.cast_nonneg m)]
    push_cast
    ring
  simp only [cst,← Finset.sum_div,← Finset.mul_sum]
  have hc := (map_sum GaussianInt.toComplex (fun z => z) (shell m))
  change (↑(mass m) : ℂ) = ∑ z ∈ shell m, (z : ℂ) at hc
  have hre : (↑(mass m) : ℂ) = ((mass m).re : ℂ) := by simp [GaussianInt.toComplex_def,mass_real]
  rw [← hre,hc,← Finset.sum_attach (shell m) (fun z => (z : ℂ))]
  rfl

end TunnellCMLSeries


/- Euler product of the Gaussian Hecke L-series for the congruent-number twists. -/

namespace TunnellCMLSeries

open TunnellGaussian CongruentTraceAux Finset

lemma mass_one : mass 1 = 1 := by
  have e : shell 1 = {1} := by
    ext z
    rw [mem_shell,mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      exact primary_unit_eq_one hz (Zsqrtd.norm_eq_one_iff.mp hn)
    · rintro rfl
      exact ⟨(primary_iff _).mpr (by decide),by simp⟩
  simp [mass,e]

lemma twistSign_one (n : ℕ) : twistSign n 1 = 1 := by simp [twistSign]

lemma twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

lemma twistSign_pow (n a k : ℕ) : twistSign n (a^k) = twistSign n a ^ k := by
  induction k with
  | zero => simp [twistSign_one]
  | succ k ih => rw [pow_succ,twistSign_mul,ih,pow_succ]

lemma twistSign_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    twistSign n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
  have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
  dsimp only [twistSign]
  rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp

lemma twistSign_bad (n : ℕ) (p : Nat.Primes) (hp : p.val ∣ 2*n) : twistSign n p.val = 0 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases h : p.val = 2
  · simp [twistSign,h]
  · have hd : p.val ∣ n := (p.property.dvd_mul.mp hp).resolve_left
      (fun e => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp e))
    rw [twistSign_prime n p h, (ZMod.natCast_eq_zero_iff n _).mpr hd, quadraticChar_zero]

noncomputable def gaussCoeff (n m : ℕ) : ℂ := (twistSign n m:ℂ) * ((mass m).re : ℂ)

noncomputable def curveTrace (n : ℕ) (p : Nat.Primes) : ℤ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  (p.val:ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card

lemma gaussCoeff_prime (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
    gaussCoeff n p.val = (curveTrace n p : ℂ) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
  have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
  rw [gaussCoeff,twistSign_prime n p hp2,TunnellSplitMass.trace_mass_odd p hp2]
  simpa only [curveTrace,Int.cast_mul,Nat.cast_one,one_pow,one_mul] using congrArg (fun z : ℤ => (z:ℂ)) (traceOfFrobenius_twist n p hp2 hpn).symm

lemma gaussCoeff_rec (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) (k : ℕ) :
    gaussCoeff n (p.val^(k+2)) = gaussCoeff n p.val * gaussCoeff n (p.val^(k+1)) -
      (p.val : ℂ)*gaussCoeff n (p.val^k) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
  have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
  have hs : ((twistSign n p.val : ℤ):ℂ)^2 = 1 := by
    rw [twistSign_prime n p hp2]; exact_mod_cast quadraticChar_sq_one ((ZMod.natCast_eq_zero_iff n p.val).not.mpr hpn)
  simp only [gaussCoeff,twistSign_pow,Int.cast_pow,coefficient_prime_power p.val p.property hp2 k,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  linear_combination -((twistSign n p.val:ℂ)^k*p.val*((mass (p.val^k)).re:ℂ))*hs

theorem lattice_euler (n : ℕ) (s : ℝ) (hs : 3/2 < s) :
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      let T : ℂ := (p.val : ℂ)^(-(s:ℂ))
      (1-(curveTrace n p:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (latticeValue n s) := by
  classical
  let g (m : ℕ) := gaussCoeff n m / (m:ℂ)^(s:ℂ)
  have hsum : HasSum g (latticeValue n s) := shell_expansion n s hs
  have hfirst : gaussCoeff n 1 = 1 := by simp [gaussCoeff,mass_one,twistSign_one]
  have hf : g 1 = 1 := by simp [g,hfirst]
  have hz : g 0 = 0 := by simp [g, Complex.zero_cpow (by exact_mod_cast (by linarith : s≠0) : (s:ℂ)≠0)]
  have hm {a b : ℕ} (hc : a.Coprime b) : g (a*b) = g a * g b := by
    dsimp only [g,gaussCoeff]
    rw [twistSign_mul,coefficient_mul hc,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    push_cast
    ring
  have h := EulerProduct.eulerProduct_hasProd hf (fun {_ _} h => hm h) hsum.summable.norm hz
  rw [hsum.tsum_eq] at h
  convert h using 2 with p
  let T := (p.val:ℂ)^(-(s:ℂ))
  let c (e : ℕ) := gaussCoeff n (p.val^e)*T^e
  have he (e : ℕ) : g (p.val^e) = c e := weight_prime_power p s e (gaussCoeff n (p.val^e))
  simp_rw [he]
  have hc0 : c 0 = 1 := by simp [c,hfirst]
  by_cases hp : p.val ∣ 2*n
  · rw [if_pos hp]
    symm
    apply (hasSum_single (0 : ℕ) ?_).tsum_eq.trans hc0
    rintro (_|e) he0
    · exact False.elim (he0 rfl)
    · simp [c,gaussCoeff,twistSign_pow,twistSign_bad n p hp]
  · rw [if_neg hp]
    symm
    have hc : Summable c := by
      simpa only [Function.comp_def,he] using hsum.summable.comp_injective (Nat.pow_right_injective p.property.one_lt)
    refine (tsum_of_euler_recurrence c ((curveTrace n p:ℂ)*T) ((p.val:ℂ)*T^2) hc hc0 ?_ ?_).tsum_eq
    · simp [c,gaussCoeff_prime n p hp]
    · intro r
      simp only [c,gaussCoeff_rec n p hp r,gaussCoeff_prime n p hp]
      ring

end TunnellCMLSeries

end

section

namespace TunnellBaseTranslations
open MatrixGroups UpperHalfPlane Finset

namespace TunnellTranslate

open Matrix MatrixGroups ConjAct Pointwise UpperHalfPlane ModularForm
open Matrix.GeneralLinearGroup

lemma rational_translation_map (r : ℚ) :
    (upperRightHom r).map (Rat.castHom ℝ) = upperRightHom (r : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma translate_apply {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : CuspForm Γ k)
    (r : ℝ) (τ : ℍ) : (CuspForm.translate F (upperRightHom r)) τ = F (r +ᵥ τ) := by
  change (⇑F ∣[k] (upperRightHom r)) τ = _
  have hact : upperRightHom r • τ = r +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [slash_def, hact]
  simp [σ, denom, val_det_apply]

theorem exists_sum_rational_translates {ι : Type*} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1)
    {k : ℤ} (F : CuspForm Γ k) (r : ι → ℚ) (c : ι → ℂ) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H k, ∀ τ : ℍ, G τ = ∑ i, c i * F ((r i : ℝ) +ᵥ τ) := by
  classical
  let T (i : ι) := upperRightHom (r i : ℝ)
  let C (i : ι) := (toConjAct (T i)⁻¹) • Γ
  have hC (i : ι) : (C i).IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj Γ (upperRightHom (r i))⁻¹
    simpa only [map_inv, rational_translation_map, C, T] using h
  let H := 𝒮ℒ ⊓ Finset.univ.inf C
  have hH (s : Finset ι) : (𝒮ℒ ⊓ s.inf C).IsArithmetic := by
    induction s using Finset.induction_on with
    | empty => simpa using (inferInstance : Subgroup.IsArithmetic 𝒮ℒ)
    | insert i s hi ih =>
      rw [Finset.inf_insert, inf_left_comm]
      exact @Subgroup.IsArithmetic.inter _ _ (hC i) ih
  have harith : H.IsArithmetic := hH Finset.univ
  have hHC (i : ι) : H ≤ C i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hunit : upperRightHom (1 : ℝ) ∈ Γ := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [hwidth, Subgroup.mem_strictPeriods_iff] at h
  have hcunit (i : ι) : upperRightHom (1 : ℝ) ∈ C i := by
    change upperRightHom 1 ∈ toConjAct (T i)⁻¹ • Γ
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
    have hcomm : T i * upperRightHom 1 = upperRightHom 1 * T i := by
      simp only [T, ← AddChar.map_add_eq_mul, add_comm]
    rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hperiods : H.strictPeriods = AddSubgroup.zmultiples 1 := by
    apply le_antisymm
    · rw [← Subgroup.strictPeriods_SL2Z]
      exact fun x hx => Subgroup.mem_strictPeriods_iff.mpr
        ((Subgroup.mem_strictPeriods_iff.mp hx).1)
    · apply AddSubgroup.zmultiples_le.mpr
      apply Subgroup.mem_strictPeriods_iff.mpr
      constructor
      · have h := (AddSubgroup.mem_zmultiples (1 : ℝ))
        rwa [← Subgroup.strictPeriods_SL2Z, Subgroup.mem_strictPeriods_iff] at h
      · simpa [Finset.inf_eq_iInf] using hcunit
  have hHW : H.strictWidthInfty = 1 := by
    rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty, Eq.comm,
      AddSubgroup.zmultiples_eq_zmultiples_iff
        (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)] at hperiods
    grind [Subgroup.strictWidthInfty_nonneg]
  let restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ} (F : CuspForm Γ k) :
      CuspForm H k := {
    toFun := F
    slash_action_eq' g hg := F.slash_action_eq' g (h hg)
    holo' := F.holo'
    zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h) }
  let forms (i : ι) : CuspForm H k := restrictCusp (hHC i) (CuspForm.translate F (T i))
  refine ⟨H, harith, hHW, ∑ i, c i • forms i, ?_⟩
  intro τ
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (translate_apply F _ τ))

end TunnellTranslate

namespace TunnellTwistFourier
open UpperHalfPlane MatrixGroups
open scoped Real

lemma translated_qpow {N : ℕ} [NeZero N] (j : ZMod N) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 (((-(j.val : ℝ) / (N : ℝ)) +ᵥ z : ℍ) : ℂ) ^ m =
      ZMod.stdAddChar (-(j * (m : ZMod N))) * Function.Periodic.qParam 1 (z : ℂ) ^ m := by
  have h := ZMod.stdAddChar_coe (N := N) (-((j.val : ℤ) * m))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem twist_coefficients {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (hΓ : Γ.strictWidthInfty = 1) (hΓ' : Γ'.strictWidthInfty = 1)
    (F : CuspForm Γ 2) (G : CuspForm Γ' 2)
    (heq : ∀ z : ℍ, G z = ∑ j : ZMod N,
      (ZMod.dft.symm w) j * F ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)) (m : ℕ) :
    (qExpansion 1 G).coeff m = w (m : ZMod N) * (qExpansion 1 F).coeff m := by
  let c := ZMod.dft.symm w
  have hper : (1 : ℝ) ∈ Γ.strictPeriods := hΓ ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hper' : (1 : ℝ) ∈ Γ'.strictPeriods := hΓ' ▸ Γ'.strictWidthInfty_mem_strictPeriods
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos hper' _ m
  intro z
  rw [heq z]
  have hterm (j : ZMod N) := (ModularForm.hasSum_qExpansion F one_pos hper
    ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)).mul_left (c j)
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hterm j)
  apply hsum.congr_fun
  intro k
  simp only [translated_qpow, smul_eq_mul]
  have heval : ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * c j = w k := by
    simpa only [ZMod.dft_apply, smul_eq_mul] using congrFun (ZMod.dft.apply_symm_apply w) (k : ZMod N)
  rw [← heval, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TunnellTwistFourier
end TunnellBaseTranslations

end

section

/- Disk primitive and level-two Fricke transformation for the conductor-32 eta product. -/

namespace TunnellFricke

open Complex hiding eta
open Function ModularForm Set Filter Metric
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable def h (z : ℂ) := eta z ^2 * eta (2*z)^2
noncomputable def W (z : ℂ) := -1/(2*z)
noncomputable def disk (q : ℂ) := (∏' n : ℕ, (1-(q^4)^(n+1)))^2 *
  (∏' n : ℕ, (1-(q^8)^(n+1)))^2

lemma disk_hol : DifferentiableOn ℂ disk (ball 0 1) := by
  have hc (a : ℕ) (ha : 0<a) : MapsTo (fun q : ℂ => q^a) (ball 0 1) (ball 0 1) := by
    intro q hq
    simpa [mem_ball,norm_pow] using pow_lt_one₀ (norm_nonneg q) (by simpa using hq) ha.ne'
  have hf (a : ℕ) (ha : 0<a) := differentiableOn_tprod_one_sub_pow.comp
    (show DifferentiableOn ℂ (fun q : ℂ => q^a) (ball 0 1) by fun_prop) (hc a ha)
  exact ((hf 4 (by decide)).pow 2).mul ((hf 8 (by decide)).pow 2)

lemma disk_rot (q : ℂ) : disk (I*q) = disk q := by
  simp [disk,mul_pow,I_pow_four,show Complex.I^8=1 by rw [show 8=4*2 by decide,pow_mul,I_pow_four,one_pow]]

lemma present (z : ℂ) : h z = Periodic.qParam 4 z * disk (Periodic.qParam 4 z) := by
  have h1 : Periodic.qParam 1 z = Periodic.qParam 4 z ^4 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : Periodic.qParam 1 (2*z) = Periodic.qParam 4 z ^8 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h0 : Periodic.qParam 24 z ^2 * Periodic.qParam 24 (2*z)^2 = Periodic.qParam 4 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; congr 1; ring
  simp only [h,eta,eta_q,h1,h2,mul_pow,disk]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 8)^(k+1)))^2 * h0

lemma sq_csqrt (z : ℂ) (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz,← exp_nat_mul]
  convert Complex.exp_log hz using 2 <;> ring

lemma eta_S_sq (z : ℂ) (hz : 0<z.im) : eta (-1/z)^2 = (-I)*z*eta z^2 := by
  have e : eta (-1/z) = (sqrt I)⁻¹*(sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  rw [e,mul_pow,mul_pow,inv_pow,sq_csqrt I I_ne_zero,sq_csqrt z (ne_zero (⟨z,hz⟩:ℍ)),inv_I]
  ring

lemma h_fricke (z : ℂ) (hz : 0<z.im) : h (W z) = -2*z^2*h z := by
  have hz' : 0<(2*z).im := by simpa [mul_im] using hz
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  simp only [h,W,eta_S_sq _ hz',show 2*(-1/(2*z)) = -1/z by field_simp,eta_S_sq _ hz]
  linear_combination 2*z^2*eta z^2*eta (2*z)^2*I_sq

lemma W_mem {z : ℂ} (hz : 0<z.im) : 0<(W z).im := by
  have h2 : 0<(2*z).im := by simpa [mul_im] using hz
  simpa [W,neg_div] using (⟨2*z,h2⟩:ℍ).im_inv_neg_coe_pos

noncomputable def c : ℂ := 2*(Real.pi:ℂ)*I/4

lemma hasDeriv_q (z : ℂ) : HasDerivAt (Periodic.qParam 4) (c*Periodic.qParam 4 z) z := by
  have e : Periodic.qParam 4 = fun z => exp (c*z) := by
    ext z
    simp only [Periodic.qParam,c]
    push_cast
    congr 1
    ring
  rw [e]
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cexp

lemma q_T (z : ℂ) : Periodic.qParam 4 (z+1) = I*Periodic.qParam 4 z := by
  simp only [Periodic.qParam]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*(z+1)/4 = Real.pi/2*I + 2*Real.pi*I*z/4 by ring,
    exp_add,exp_pi_div_two_mul_I]

theorem primitive :
    ∃ J : ℂ → ℂ, (∀ z, 0<z.im → HasDerivAt J (c*h z) z) ∧
      Tendsto J (comap Complex.im atTop) (𝓝 0) ∧
      (∀ z, 0<z.im → J (z+1) = I*J z) ∧
      ∃ C : ℂ, ∀ z, 0<z.im → J (W z) = C-J z := by
  obtain ⟨G,hG0,hG⟩ := disk_hol.isExactOn_ball.with_val_at 0 0
  let J (z : ℂ) := G (Periodic.qParam 4 z)
  have qmem {z : ℂ} (hz : 0<z.im) : Periodic.qParam 4 z ∈ ball 0 1 := by
    simpa using Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ)<4) hz
  have hJ (z : ℂ) (hz : 0<z.im) : HasDerivAt J (c*h z) z := by
    rw [show c*h z = disk (Periodic.qParam 4 z)*(c*Periodic.qParam 4 z) by rw [present]; ring]
    exact (hG _ (qmem hz)).comp z (hasDeriv_q z)
  have h0 : Tendsto J (comap Complex.im atTop) (𝓝 0) := by
    have hh := (hG 0 (mem_ball_self (by norm_num))).continuousAt.tendsto
    rw [hG0] at hh
    exact hh.comp ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<4)).mono_right nhdsWithin_le_nhds)
  have hA {q : ℂ} (hq : q ∈ ball 0 1) : I*q ∈ ball 0 1 := by simpa [mem_ball] using hq
  have da {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => G (I*w)) (I*disk q) q := by
    simpa only [Function.comp_def,id_eq, mul_one,disk_rot, mul_comm (disk q) I] using (hG _ (hA hq)).comp q ((hasDerivAt_id q).const_mul I)
  have db {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => I*G w) (I*disk q) q := (hG _ hq).const_mul I
  have rot : (ball 0 1).EqOn (fun w => G (I*w)) (fun w => I*G w) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected
      (fun q hq => (da hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (db hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (da hq).deriv.trans (db hq).deriv.symm) (x:=0) (by simp) ?_
    simp [hG0]
  refine ⟨J,hJ,h0,fun z hz => ?_,?_⟩
  · simpa [J,q_T] using rot (qmem hz)
  · have dW (z : ℂ) (hz : 0<z.im) : HasDerivAt W (1/(2*z^2)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      have hh := (hasDerivAt_const z (-1:ℂ)).div ((hasDerivAt_id z).const_mul 2) (mul_ne_zero two_ne_zero hz0)
      change HasDerivAt W ((0*(2*z)-(-1)*(2*1))/(2*z)^2) z at hh
      rwa [show (0*(2*z)-(-1)*(2*1))/(2*z)^2 = 1/(2*z^2) by field_simp; ring] at hh
    have da (z : ℂ) (hz : 0<z.im) : HasDerivAt (fun w => J (W w)) (-(c*h z)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      rw [show -(c*h z) = c*h (W z)*(1/(2*z^2)) by rw [h_fricke z hz]; field_simp]
      exact (hJ (W z) (W_mem hz)).comp z (dW z hz)
    have db (z : ℂ) (hz : 0<z.im) := (hJ z hz).neg
    obtain ⟨C,hC⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (da z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (db z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (da z hz).deriv.trans (db z hz).deriv.symm)
    exact ⟨C,fun z hz => by simpa [sub_eq_add_neg,add_comm] using hC hz⟩

end TunnellFricke

end

section

/-
# The base cusp form for the congruent-number curves

The twelfth power of the eta product is a product of two rational dilates of
the modular discriminant. Its multiplier therefore has finite image, and on
the kernel the eta product is a weight-two cusp form. Its period is one.
Uniform convergence of the truncated products on compact subsets of the disk
identifies the Fourier coefficients with the prescribed integer coefficients.
-/

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open scoped Manifold Topology

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n*k : ℕ) : ℤ)] g = (f ∣[(k:ℤ)] g) ^ n := by
  induction n with
  | zero =>
    ext z
    simp [SL_slash_apply]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, mul_slash_SL2, ih, pow_succ]

lemma zero_of_twelfth_power {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 12)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b,hb⟩ := h (ε^12) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hε.le ht

lemma constant_of_twelfth_power (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 12 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 12 (1:ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) 1).mpr (hp z)

theorem exists_cusp_root {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2 : ℤ)] ModularGroup.T = f)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24) (hpow : ⇑F = f ^ 12) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ ModularGroup.T ∈ H ∧
      ∃ G : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) 2, ⇑G = f := by
  classical
  let base : ℍ := UpperHalfPlane.I
  let ratio (g : Γ) (z : ℍ) := (f ∣[(2 : ℤ)] (g.val)) z / f z
  have hpowg (g : Γ) : (f ∣[(2 : ℤ)] (g.val)) ^ 12 = f^12 := by
    have hh : (f^12) ∣[(24:ℤ)] g.val = (f∣[(2:ℤ)]g.val)^12 := pow_slash f g.val 2 12
    rw [← hh, ← hpow]
    exact F.slash_action_eq' _ ⟨g.val,g.property,rfl⟩
  have hrpow (g : Γ) (z : ℍ) : ratio g z ^ 12 = 1 := by
    have ht := congrFun (hpowg g) z
    change ((f ∣[(2 : ℤ)] (g.val)) z)^12 = f z ^12 at ht
    dsimp only [ratio]
    rw [div_pow, ht, div_self (pow_ne_zero _ (hf z))]
  have hrc (g : Γ) (z : ℍ) : ratio g z = ratio g base := by
    apply constant_of_twelfth_power _ _ (hrpow g)
    exact (hhol.slash 2 (g.val : GL (Fin 2) ℝ)).continuous.div hhol.continuous hf
  have hslash (g : Γ) : f ∣[(2 : ℤ)] g.val = ratio g base • f := by
    funext z
    exact (div_eq_iff (hf z)).mp (hrc g z)
  let χ : Γ →* ℂ := {
    toFun := fun g => ratio g base
    map_one' := by simp [ratio, hf]
    map_mul' := by
      intro g h
      have heq : (f ∣[(2 : ℤ)] ((g*h).val)) = (ratio g base * ratio h base) • f := by
        rw [Subgroup.coe_mul, SlashAction.slash_mul, hslash g, SL_slash,
          smul_slash, ← SL_slash, hslash h]
        simp [σ, smul_smul]
      exact (div_eq_iff (hf base)).mpr (congrFun heq base) }
  let χ' : Γ →* rootsOfUnity 12 ℂ := χ.toHomUnits.codRestrict _ (fun g => by
    change χ.toHomUnits g ^ 12 = 1
    ext
    exact hrpow g base)
  let H := χ'.ker.map Γ.subtype
  have hH : H.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := χ'.ker)) (Subgroup.FiniteIndex.index_ne_zero (H := Γ))
  have hker (g : Γ) : g ∈ χ'.ker ↔ ratio g base = 1 := by
    change χ' g = 1 ↔ _
    simp only [Subtype.ext_iff, Units.ext_iff]
    rfl
  have hsH (γ : SL(2, ℤ)) (hγ : γ ∈ H) : f ∣[(2 : ℤ)] γ = f := by
    obtain ⟨g,hg,rfl⟩ := hγ
    change f ∣[(2:ℤ)] g.val = f
    rw [hslash g, hker g |>.mp hg, one_smul]
  have hT' : ModularGroup.T ∈ H := by
    refine ⟨⟨_,hT⟩, (hker _).mpr ?_, rfl⟩
    simp [ratio, hperiod, hf]
  refine ⟨H,hH,hT', { toFun := f, slash_action_eq' := ?_, holo' := hhol, zero_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact hsH γ hγ
  · intro c hc
    have hsub : (H : Subgroup (GL (Fin 2) ℝ)) ≤ (Γ : Subgroup (GL (Fin 2) ℝ)) := by
      apply Subgroup.map_mono
      rintro γ ⟨g,-,rfl⟩
      exact g.property
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (Subgroup.map_le_range _ _)
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr
    intro γ hγ
    apply zero_of_twelfth_power
    have hh : (f^12) ∣[(24:ℤ)] γ = (f∣[(2:ℤ)]γ)^12 := pow_slash f γ 2 12
    rw [← hh, ← hpow]
    exact ((OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mp (F.zero_at_cusps' (hc.mono hsub))) γ hγ

end TunnellRoot

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ConjAct Pointwise
open scoped Manifold

noncomputable def dilation (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![(d:ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two, hd.ne'])

noncomputable def dilR (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  (dilation d hd).map (Rat.castHom ℝ)

lemma val_dilR (d : ℕ) (hd : 0 < d) : ((dilR d hd : GL (Fin 2) ℝ) : Matrix _ _ _) =
    !![(d:ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilR, dilation, mkOfDetNeZero]

lemma det_dilR (d : ℕ) (hd : 0 < d) : (dilR d hd).det.val = d := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two]
  simp

lemma delta_dilate_slash (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    CuspForm.translate CuspForm.discriminant (dilR d hd) τ =
    ModularForm.eta ((d:ℂ) * (τ : ℂ)) ^ 24 * (d : ℂ)^11 := by
  let g := dilR d hd
  have hdet : g.det.val = (d : ℝ) := det_dilR d hd
  have hpos : 0 < g.det.val := hdet ▸ (by exact_mod_cast hd)
  have hz : ↑(g • τ) = (d : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.coe_smul_of_det_pos hpos, num, denom, g,
      val_dilR]
  change (⇑CuspForm.discriminant ∣[(12:ℤ)] g) τ = _
  simp only [slash_apply, σ, hdet,
    CuspForm.coe_discriminant, ModularForm.discriminant, hz]
  simp [denom, g, val_dilR]
  norm_num [hd]

noncomputable def dilConj (d : ℕ) (hd : 0 < d) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (dilR d hd)⁻¹ • 𝒮ℒ

lemma arith_dilConj (d : ℕ) (hd : 0 < d) : (dilConj d hd).IsArithmetic := by
  simpa only [map_inv, dilConj, dilR] using Subgroup.IsArithmetic.conj 𝒮ℒ (dilation d hd)⁻¹

lemma T_mem_dilConj (d : ℕ) (hd : 0 < d) : mapGL ℝ ModularGroup.T ∈ dilConj d hd := by
  change _ ∈ toConjAct (dilR d hd)⁻¹ • 𝒮ℒ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  refine ⟨ModularGroup.T ^ (d:ℤ), ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  change (mapGL ℝ (ModularGroup.T ^ (d:ℤ))).val * (dilR d hd).val = (dilR d hd).val * (mapGL ℝ ModularGroup.T).val
  simp only [val_dilR, mapGL_coe_matrix, map_apply_coe, ModularGroup.coe_T_zpow, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private def restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ}
    (F : CuspForm Γ k) : CuspForm H k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)

theorem exists_eta_base_cusp (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2:ℤ)] ModularGroup.T = f)
    (hpow : ∀ z : ℍ, f z ^ 12 =
      ModularForm.eta (4 * (z : ℂ))^24 * ModularForm.eta (8 * (z : ℂ))^24) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H 2, ⇑G = f := by
  let A := dilConj 4 (by decide)
  let B := dilConj 8 (by decide)
  have : A.IsArithmetic := arith_dilConj _ _
  have : B.IsArithmetic := arith_dilConj _ _
  let Γ := (A ⊓ B).comap (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)
  have : Γ.FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap _
  have hT : ModularGroup.T ∈ Γ := ⟨T_mem_dilConj _ _, T_mem_dilConj _ _⟩
  have hsub : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ A ⊓ B := Subgroup.map_comap_le _ _
  let Fa := restrictCusp (hsub.trans inf_le_left)
    (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)))
  let Fb := restrictCusp (hsub.trans inf_le_right)
    (CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)))
  let F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24 :=
    (((4:ℝ)^11 * 8^11)⁻¹) • Fa.mulModularForm (CuspForm.toModularFormₗ Fb)
  have hF : ⇑F = f^12 := by
    funext τ
    change (((4:ℝ)^11 * 8^11)⁻¹) •
      (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)) τ *
       CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)) τ) = f τ ^ 12
    rw [delta_dilate_slash, delta_dilate_slash, hpow]
    norm_num [Complex.real_smul]
    ring
  obtain ⟨H,hH,hHT,G,hG⟩ := exists_cusp_root hT f hhol hf hperiod F hF
  let : H.FiniteIndex := hH
  exact ⟨H, inferInstance, Subgroup.strictWidthInfty_eq_one_of_T_mem hHT, G, hG⟩

end TunnellRoot

namespace TunnellEtaUniform

open Filter Finset Polynomial
open scoped Topology

lemma eval_base_partial (D : ℕ) (q : ℂ) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q =
      q * (∏ k ∈ range D, (1-(q^4)^(k+1)))^2 * (∏ k ∈ range D, (1-(q^8)^(k+1)))^2 := by
  simp only [eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ d+1), prod_range_succ, prod_range_succ,
      ← mul_assoc, ih]
    simp only [← pow_mul]
    ring

theorem base_locallyUniform :
    TendstoLocallyUniformlyOn
      (fun (D : ℕ) (q : ℂ) =>
        (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q)
      (fun q => q * (∏' k : ℕ, (1 - (q^4)^(k+1)))^2 * (∏' k : ℕ, (1 - (q^8)^(k+1)))^2)
      atTop (Metric.ball 0 1) := by
  let U := Metric.ball (0 : ℂ) 1
  let E (a : ℕ) (q : ℂ) : ℂ := ∏' k : ℕ, (1 - (q^a)^(k+1))
  let P (a D : ℕ) (q : ℂ) : ℂ := ∏ k ∈ range D, (1 - (q^a)^(k+1))
  have maps (a : ℕ) (ha : 0 < a) : Set.MapsTo (fun q : ℂ => q^a) U U := by
    intro q hq
    simp only [U, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have h (a : ℕ) (ha : 0 < a) : TendstoLocallyUniformlyOn (P a) (E a) atTop U := by
    dsimp only [P, E]
    exact (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ (maps a ha)
      (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc (a : ℕ) (ha : 0 < a) : ContinuousOn (E a) U := by
    dsimp only [E]
    exact ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.comp (by fun_prop) (maps a ha)
  have hi : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) id atTop U := by
    intro u hu x _
    exact ⟨Set.univ, univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hs (a : ℕ) (ha : 0 < a) := (h a ha).mul₀ (h a ha) (hc a ha) (hc a ha)
  have hu := (hi.mul₀ (hs 4 (by decide)) continuousOn_id ((hc 4 (by decide)).mul (hc 4 (by decide)))).mul₀
    (hs 8 (by decide)) (continuousOn_id.mul ((hc 4 (by decide)).mul (hc 4 (by decide))))
    ((hc 8 (by decide)).mul (hc 8 (by decide)))
  simp_rw [eval_base_partial]
  simp only [pow_two]
  exact hu

end TunnellEtaUniform

namespace TunnellTaylor

open Filter Polynomial Finset
open scoped Topology

lemma deriv_eval (p : ℂ[X]) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → ℂ[X]) (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) f atTop (Metric.ball 0 1))
    (m : ℕ) (b : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = b) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 = b := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (derivative^[j] (P D)).eval z) (iteratedDeriv j f)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D => (derivative^[j] (P D)).differentiableOn)
        Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def, deriv_eval, Function.iterate_succ_apply'] using h'
  have ht := (iter m).tendsto_at (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)
  have hconst : ∀ᶠ D in atTop, (derivative^[m] (P D)).eval 0 = (m.factorial : ℂ) * b := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m f 0 = (m.factorial : ℂ) * b :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (p : R[X]) {m k : ℕ} (hk : m < k) :
    (p * (1 - X ^ k)).coeff m = p.coeff m := by
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega : ¬k ≤ m), sub_zero]

lemma base_stable {R : Type*} [CommRing R] (m D : ℕ) (hD : m ≤ D) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m =
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D+1)]
    simp only [pow_two, ← mul_assoc]
    rw [coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1))]
    simpa only [pow_two, ← mul_assoc] using ih

lemma base_taylor (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn
      (fun (D : ℕ) (z : ℂ) => z * ∏ k ∈ Icc 1 D, ((1-z^(4*k))^2 * (1-z^(8*k))^2))
      f atTop (Metric.ball 0 1)) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 =
      (((X * ∏ k ∈ Icc 1 m, ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m : ℤ) : ℂ) := by
  let P (D : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 D, ((1-X^(4*k))^2 * (1-X^(8*k))^2)
  apply taylor_of_convergent_polynomials (fun D => (P D).map (Int.castRingHom ℂ))
  · simpa only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X] using h
  · intro D hD
    rw [Polynomial.coeff_map]
    exact congrArg (fun z : ℤ => (z : ℂ)) (base_stable (R := ℤ) m D hD)

end TunnellTaylor

namespace TunnellEtaValue
open UpperHalfPlane Function MatrixGroups ModularForm
open scoped Manifold Real Topology

noncomputable def etaValue (z : ℍ) : ℂ :=
  eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2

noncomputable def diskValue (q : ℂ) : ℂ :=
  q * (∏' k : ℕ, (1-(q^4)^(k+1)))^2 * (∏' k : ℕ, (1-(q^8)^(k+1)))^2

lemma etaValue_hol : MDiff etaValue := by
  have h (a : ℕ) (ha : 0 < a) : MDiff (fun z : ℍ => eta ((a:ℂ)*z)) := by
    intro z
    have hz : (a:ℂ)*(z:ℂ) ∈ upperHalfPlaneSet := by
      change 0 < ((a:ℂ)*(z:ℂ)).im
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a : ℝ)) z.im_pos
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt.comp z
      (mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe z))
  exact ((h 4 (by decide)).pow 2).mul ((h 8 (by decide)).pow 2)

lemma etaValue_ne (z : ℍ) : etaValue z ≠ 0 := by
  have h (a : ℕ) (ha : 0 < a) : eta ((a:ℂ)*z) ≠ 0 := by
    apply eta_ne_zero
    change 0 < ((a:ℂ)*(z:ℂ)).im
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a:ℝ)) z.im_pos
  exact mul_ne_zero (pow_ne_zero 2 (h 4 (by decide))) (pow_ne_zero 2 (h 8 (by decide)))

lemma etaValue_pow (z : ℍ) :
    etaValue z ^ 12 = eta (4*(z:ℂ)) ^ 24 * eta (8*(z:ℂ)) ^ 24 := by
  simp only [etaValue, mul_pow, ← pow_mul]

lemma qparam_dilate (a : ℕ) (z : ℂ) :
    Periodic.qParam 1 ((a:ℂ)*z) = (Periodic.qParam 1 z)^a := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma etaValue_eq (z : ℍ) : etaValue z = diskValue (Periodic.qParam 1 z) := by
  have hlead : Periodic.qParam 24 (4*(z:ℂ))^2 * Periodic.qParam 24 (8*(z:ℂ))^2 =
      Periodic.qParam 1 z := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold etaValue diskValue eta eta_q
  rw [show (4:ℂ) = (4:ℕ) by norm_num, qparam_dilate,
    show (8:ℂ) = (8:ℕ) by norm_num, qparam_dilate]
  rw [mul_pow, mul_pow]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 8)^(k+1)))^2 * hlead

lemma etaValue_period : etaValue ∣[(2:ℤ)] ModularGroup.T = etaValue := by
  funext z
  have hd : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    simp [denom, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T]
  rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
  simp only [etaValue_eq]
  have h : Periodic.qParam 1 (1+(z:ℂ)) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add]
    rw [show 2*(Real.pi:ℂ)*Complex.I = (2*Real.pi:ℝ)*Complex.I by push_cast; rfl]
    simp
  change diskValue (Periodic.qParam 1 (1+(z:ℂ))) = _
  rw [h]

lemma cusp_disk_near_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hwidth : Γ.strictWidthInfty = 1) (G : CuspForm Γ 2) (hg : ⇑G = etaValue) :
    UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] diskValue := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ))] with q hq
  by_cases h0 : q=0
  · subst q
    rw [CuspFormClass.cuspFunction_apply_zero G one_pos (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods)]
    simp [diskValue]
  have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq : ‖q‖ < 1) h0
  let z : ℍ := ⟨Periodic.invQParam 1 q, him⟩
  have hqz : Periodic.qParam 1 (z:ℂ) = q := Periodic.qParam_right_inv one_ne_zero h0
  rw [← hqz, SlashInvariantFormClass.eq_cuspFunction G z
    (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods) one_ne_zero, hg, etaValue_eq]

end TunnellEtaValue

open UpperHalfPlane MatrixGroups
open TunnellEtaValue

theorem TunnellEtaValue.actual_form :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (F : CuspForm H 2), (∀ z : ℍ, F z = TunnellFricke.h (4*(z:ℂ))) ∧
      ∀ m : ℕ, (qExpansion 1 F).coeff m = (((Polynomial.X *
        ∏ i ∈ Finset.Icc 1 m, ((1-(Polynomial.X:Polynomial ℤ)^(4*i))^2*(1-Polynomial.X^(8*i))^2)).coeff m:ℤ):ℂ) := by
  obtain ⟨H, hH, hw, G, hg⟩ := TunnellRoot.exists_eta_base_cusp etaValue
    etaValue_hol etaValue_ne etaValue_period etaValue_pow
  let _ := hH
  refine ⟨H, hH, hw, G, ?_, ?_⟩
  · intro z
    rw [hg]
    simp only [etaValue,TunnellFricke.h,show 2*(4*(z:ℂ)) = 8*z by ring]
  intro m
  rw [qExpansion_coeff, (cusp_disk_near_zero hw G hg).iteratedDeriv_eq]
  apply TunnellTaylor.base_taylor
  unfold diskValue
  convert TunnellEtaUniform.base_locallyUniform using 1
  funext D z
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]

end

section

/- Uniqueness of analytic continuation and the normalized central Mellin integral. -/

namespace TunnellMellin

open Filter Set Complex UpperHalfPlane MatrixGroups MeasureTheory
open scoped Topology ModularForm

theorem entire_unique {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (B : ℝ) (h : ∀ x : ℝ, B<x → f x = g x) : f = g := by
  let a : ℝ := B+1
  have hm : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
    exact continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ _ => by simp_all)
  apply hf.eq_of_frequently_eq hg (hm.frequently ?_)
  apply Filter.Eventually.frequently
  filter_upwards [(eventually_gt_nhds (show B<a by dsimp [a]; linarith)).filter_mono nhdsWithin_le_nhds] with x hx
  exact h x hx

theorem unique_euler_product {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) {I : Type*} (u : ℝ → I → ℂ) (B : ℝ)
    (h₁ : ∀ x : ℝ, B<x → HasProd (u x) (f x))
    (h₂ : ∀ x : ℝ, B<x → HasProd (u x) (g x)) : f = g :=
  entire_unique hf hg B (fun x hx => (h₁ x hx).unique (h₂ x hx))

theorem central_integral {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    ModularForm.L (by decide : (0:ℤ)<2) F 1 =
      (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (ofComplex (Complex.I*t)) := by
  rw [ModularForm.L,CuspForm.Λ_eq_mellin,Complex.Gammaℂ_one]
  simp [mellin, smul_eq_mul, mul_comm, div_eq_mul_inv]

end TunnellMellin

end

section

/- The central value of a twist as vertical integrals at rational cusps. -/

namespace TunnellModularSymbol

open TunnellBaseTranslations TunnellMellin
open MatrixGroups UpperHalfPlane MeasureTheory Set
open scoped ModularForm

lemma integrable_vertical {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    IntegrableOn (fun t : ℝ => F (ofComplex (Complex.I*t))) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair (by decide : (0:ℤ)<2) F).hasMellin 1).1
  simpa [MellinConvergent, ModularForm.weakFEPair] using h

lemma integrable_translate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2) (r : ℚ) :
    IntegrableOn (fun t : ℝ => F ((r:ℝ)+ᵥ ofComplex (Complex.I*t))) (Ioi 0) := by
  obtain ⟨H, hH, _, G, heq⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun _ : Unit => r) (fun _ => 1)
  letI := hH
  simpa [heq] using integrable_vertical G

theorem twist_central_integral {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = w m * (qExpansion 1 F).coeff m) ∧
      ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod N, ZMod.dft.symm w j *
          ((2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F ((-(j.val:ℝ)/N)+ᵥ ofComplex (Complex.I*t))) := by
  obtain ⟨H,hH,hW,G,he⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun j : ZMod N => -(j.val:ℚ)/N) (ZMod.dft.symm w)
  letI := hH
  have he' (z : ℍ) : G z = ∑ j : ZMod N, ZMod.dft.symm w j * F ((-(j.val:ℝ)/N)+ᵥ z) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using he z
  refine ⟨H,hH,hW,G,TunnellTwistFourier.twist_coefficients w hw hW F G he',?_⟩
  have hi (j : ZMod N) := (integrable_translate hw F (-(j.val:ℚ)/N)).const_mul (ZMod.dft.symm w j)
  rw [central_integral]
  simp_rw [he']
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro j _
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using hi j

theorem gauss_sq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) :
    gaussSum χ ZMod.stdAddChar ^ 2 = (N:ℂ) := by
  have h (k : ZMod N) := hχ.fourierTransform_eq_inv_mul_gaussSum k
  simp only [hq.inv,he.eval_neg] at h
  have h2 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [funext h, ZMod.dft_mul_const] at h2
  dsimp only at h2
  rw [h] at h2
  simpa [pow_two,he.eval_neg] using h2

theorem primitive_weights {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) (j : ZMod N) :
    (gaussSum χ ZMod.stdAddChar) * ZMod.dft.symm (χ : ZMod N → ℂ) j = χ j := by
  rw [ZMod.invDFT_apply',hχ.fourierTransform_eq_inv_mul_gaussSum,neg_neg,hq.inv, smul_eq_mul]
  have h := gauss_sq hχ hq he
  field_simp [NeZero.ne (N:ℂ)]
  linear_combination χ j * h

end TunnellModularSymbol

end

section

namespace TunnellTwistCharacter

def weight (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

lemma weight_one (n : ℕ) : weight n 1 = 1 := by simp [weight]

lemma weight_mul (n a b : ℕ) : weight n (a*b) = weight n a * weight n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [weight, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

lemma weight_mod (n m : ℕ) : weight n (m % (4*n)) = weight n m := by
  have he : Even (4*n) := Even.mul_right (by decide) _
  have h : Odd (m % (4*n)) ↔ Odd m := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ he.two_dvd]
  by_cases hm : Odd m
  · simpa [weight, h, hm] using (jacobiSym.mod_right' n hm).symm
  · simp [weight, h, hm]

lemma weight_periodic (n : ℕ) : Function.Periodic (weight n) (4*n) := by
  intro m
  rw [← weight_mod n (m+4*n), Nat.add_mod_right, weight_mod]

lemma weight_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    weight n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
  have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
  rw [weight, if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp

lemma weight_bad_prime (n : ℕ) (p : Nat.Primes) (hp : p.val ∣ 2*n) :
    weight n p.val = 0 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases h : p.val = 2
  · simp [weight, h]
  · have hd : p.val ∣ n := (p.property.dvd_mul.mp hp).resolve_left
      (fun e => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp e))
    rw [weight_prime n p h, (ZMod.natCast_eq_zero_iff n _).mpr hd, quadraticChar_zero]

lemma weight_zero_of_not_coprime (n m : ℕ) (h : ¬m.Coprime (4*n)) :
    weight n m = 0 := by
  by_cases hm : Odd m
  · letI : NeZero m := ⟨fun e => by simp [e] at hm⟩
    rw [weight, if_pos hm, jacobiSym.eq_zero_iff_not_coprime]
    intro h'
    apply h
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · exact hm.coprime_two_right.pow_right 2
    · apply Nat.Coprime.symm
      simpa [Nat.coprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] using h'
  · simp [weight, hm]

noncomputable def character (n : ℕ) (hn : n ≠ 0) : DirichletCharacter ℂ (4*n) where
  toFun z := (weight n z.val : ℂ)
  map_one' := by rw [ZMod.val_one_eq_one_mod, weight_mod, weight_one]; norm_num
  map_mul' a b := by rw [ZMod.val_mul, weight_mod, weight_mul]; push_cast; rfl
  map_nonunit' a ha := by
    letI : NeZero (4*n) := ⟨Nat.mul_ne_zero (by decide) hn⟩
    have h : ¬a.val.Coprime (4*n) := fun hc => ha (by
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    rw [weight_zero_of_not_coprime n a.val h]
    norm_num

lemma character_apply_nat (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    character n hn (m : ZMod (4*n)) = (weight n m : ℂ) := by
  change (weight n (m : ZMod (4*n)).val : ℂ) = _
  rw [ZMod.val_natCast, weight_mod]

end TunnellTwistCharacter

end

section

/- The Jacobi character of conductor 8d, for squarefree d congruent to one modulo four. -/

namespace TunnellTwistCharacter

lemma character_quadratic (n : ℕ) (hn : n ≠ 0) : (character n hn).IsQuadratic := by
  intro a
  change (weight n a.val : ℂ) = 0 ∨ (weight n a.val : ℂ) = 1 ∨ (weight n a.val : ℂ) = -1
  by_cases ha : Odd a.val
  · rw [weight, if_pos ha]
    exact_mod_cast jacobiSym.trichotomy n a.val
  · simp [weight,ha]

lemma weight_two_mul {d a : ℕ} (hd : d%4=1) (ha : Odd a) :
    weight (2*d) a = ZMod.χ₈ a * jacobiSym a d := by
  rw [weight,if_pos ha,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_two ha,
    jacobiSym.quadratic_reciprocity_one_mod_four hd ha]

lemma character_even {d : ℕ} (hd : d%4=1) :
    (character (2*d) (by omega)).Even := by
  let a := 8*d - 1
  have hz : (-1 : ZMod (4*(2*d))) = (a : ℕ) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega), show 8*d = 4*(2*d) by ring]
    simp
  change character (2*d) _ (-1) = 1
  rw [hz, character_apply_nat, weight_two_mul hd (Nat.odd_iff.mpr (by dsimp [a]; omega))]
  have hj : jacobiSym (a:ℤ) d = jacobiSym (-1) d := by
    apply jacobiSym.mod_left'
    dsimp [a]
    rw [Nat.cast_sub (by omega)]
    push_cast
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-8,by ring⟩
  rw [hj,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_mod_four,hd,
    ZMod.χ₈_nat_mod_eight, show a%8 = 7 by dsimp [a]; omega]
  exact_mod_cast (by decide : ZMod.χ₈ (7:ℕ) * ZMod.χ₄ (1:ℕ) = 1)

lemma primitive_of_witness {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hw : ∀ p : ℕ, p.Prime → p ∣ N → ∃ a : ℕ, a ≡ 1 [MOD N/p] ∧ χ a = -1) :
    χ.IsPrimitive := by
  change χ.conductor = N
  by_contra h
  obtain ⟨q,heq⟩ := χ.conductor_dvd_level
  have hq : q ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd hq
  have hn : N = (χ.conductor*r)*p := heq.trans (by rw [hr]; ring)
  have hdiv : N/p = χ.conductor*r := (congrArg (· / p) hn).trans (Nat.mul_div_cancel _ hp.pos)
  obtain ⟨a,ha,hval⟩ := hw p hp (hn ▸ dvd_mul_left _ _)
  have hunit : IsUnit (a : ZMod N) := by
    by_contra hu
    rw [χ.map_nonunit hu] at hval
    norm_num at hval
  have hsmall : (a : ZMod χ.conductor) = 1 := by
    have h := ha.of_dvd (show χ.conductor ∣ N/p by rw [hdiv]; exact dvd_mul_right _ _)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hc := ((ZMod.isUnit_iff_coprime a N).mp hunit).isCoprime
  have hv := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hc
  rw [χ.changeLevel_primitiveCharacter] at hv
  simp only [Int.cast_natCast] at hv
  rw [hsmall,map_one,hval] at hv
  norm_num at hv

lemma jacobi_congr {a b d : ℕ} (h : a ≡ b [MOD d]) : jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

lemma primitive_witness {d : ℕ} (hd : d%4=1) (hs : Squarefree d)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ 4*(2*d)) :
    ∃ a : ℕ, a ≡ 1 [MOD 4*(2*d)/p] ∧ weight (2*d) a = -1 := by
  have hd0 : 0 < d := by omega
  by_cases ht : p = 2
  · subst p
    refine ⟨4*d+1, ?_, ?_⟩
    · rw [show 4*(2*d)/2 = 4*d by omega]
      simp [Nat.ModEq]
    · rw [weight_two_mul hd (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,
        show (4*d+1)%8=5 by omega, jacobi_congr (b:=1) (by simp [Nat.ModEq]),
        Nat.cast_one,jacobiSym.one_left,mul_one]
      decide
  have h8 : p.Coprime 8 := by
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hc.pow_right 3
  have hpd : p ∣ d := (hp.dvd_mul.mp (show p ∣ 8*d by rwa [show 8*d = 4*(2*d) by ring])).resolve_left
    (hp.coprime_iff_not_dvd.mp h8)
  obtain ⟨v,hv⟩ := hpd
  have hpv : p.Coprime v := Nat.coprime_of_squarefree_mul (hv ▸ hs)
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using ht)
  obtain ⟨a,hab,ha1⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_right.mpr ⟨h8,hpv⟩) b.val 1
  have ht8 : a ≡ 1 [MOD 8] := ha1.of_dvd (dvd_mul_right ..)
  have hv1 : a ≡ 1 [MOD v] := ha1.of_dvd (dvd_mul_left ..)
  have ha : Odd a := Nat.odd_iff.mpr (ht8.of_dvd (by decide : 2 ∣ 8))
  have hj : jacobiSym a p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simpa only [ZMod.natCast_eq_natCast_iff, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab,ZMod.natCast_zmod_val] using hb
  refine ⟨a, ?_, ?_⟩
  · convert ha1 using 1
    rw [hv,show 4*(2*(p*v)) = (8*v)*p by ring, Nat.mul_div_cancel _ hp.pos]
  · rw [weight_two_mul hd ha,ZMod.χ₈_nat_mod_eight,show a%8=1 from ht8,hv,
      jacobiSym.mul_right' _ hp.ne_zero hv0,hj,jacobi_congr hv1]
    simp

theorem character_primitive {d : ℕ} (hd : d%4=1) (hs : Squarefree d) :
    (character (2*d) (by omega)).IsPrimitive := by
  letI : NeZero (4*(2*d)) := ⟨by omega⟩
  apply primitive_of_witness
  intro p hp hpn
  obtain ⟨a,ha,hw⟩ := primitive_witness hd hs hp hpn
  refine ⟨a,ha,?_⟩
  rw [character_apply_nat,hw]
  norm_num


end TunnellTwistCharacter

end

section

/- Normalize the modular-symbol formula for the primitive positive even quadratic twists. -/

namespace TunnellModularSymbol

open MatrixGroups UpperHalfPlane MeasureTheory Set TunnellTwistCharacter
open scoped ModularForm

noncomputable def periodSymbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (r : ℝ) : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (r +ᵥ ofComplex (Complex.I*t))

lemma reflected_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hw : Γ.strictWidthInfty = 1) {N : ℕ} [NeZero N] (a : ZMod N) :
    periodSymbol F (-((-a).val:ℝ)/N) = periodSymbol F ((a.val:ℝ)/N) := by
  by_cases ha : a=0
  · simp [ha]
  have hN : (N:ℝ) ≠ 0 := NeZero.ne _
  have he : -((-a).val:ℝ)/N = -1 + (a.val:ℝ)/N := by
    rw [ZMod.neg_val,if_neg ha,Nat.cast_sub (ZMod.val_lt _).le]
    field_simp
    ring
  have hper : (-1:ℝ) ∈ Γ.strictPeriods :=
    Γ.strictPeriods.neg_mem (hw ▸ Γ.strictWidthInfty_mem_strictPeriods)
  simp only [he,periodSymbol, add_vadd, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods F _ hper]

theorem scaled_twist_integral {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = χ m * (qExpansion 1 F).coeff m) ∧
      gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod N, χ j * periodSymbol F ((j.val:ℝ)/N) := by
  obtain ⟨H,hH,hW,G,hcf,hV⟩ := twist_central_integral (χ : ZMod N → ℂ) hw F
  refine ⟨H,hH,hW,G,hcf,?_⟩
  rw [hV,Finset.mul_sum]
  simp_rw [←mul_assoc,primitive_weights hχ hq he]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by
    simp only [Equiv.neg_apply,he.eval_neg]
    simpa only [neg_neg,periodSymbol,mul_assoc] using congrArg (χ j * ·) (reflected_symbol F hw (-j)))

theorem gauss_sign {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧ (Real.sqrt N:ℂ) = ε * gaussSum χ ZMod.stdAddChar := by
  have h := gauss_sq hχ hq he
  have hsq : (Real.sqrt N:ℂ)^2 = (N:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans h.symm) with e|e
  · exact ⟨1,Or.inl rfl,by simpa using e⟩
  · exact ⟨-1,Or.inr rfl,by simpa using e⟩

theorem jacobi_twist_integral {n : ℕ} (hn : n%8=2) (hs : Squarefree n)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    haveI : NeZero (4*n) := ⟨by omega⟩
    let χ := character n (by omega)
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = (weight n m:ℂ) * (qExpansion 1 F).coeff m) ∧
      gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod (4*n), (weight n j.val:ℂ) * periodSymbol F ((j.val:ℝ)/(4*n)) ∧
      gaussSum χ ZMod.stdAddChar ^ 2 = (4*n:ℂ) := by
  obtain ⟨d,hd⟩ : 2 ∣ n := by exact Nat.dvd_of_mod_eq_zero (by omega)
  subst n
  have hd4 : d%4=1 := by omega
  have hsd := hs.squarefree_of_dvd (dvd_mul_left d 2)
  letI : NeZero (4*(2*d)) := ⟨by omega⟩
  let χ := character (2*d) (by omega)
  let hh := character_primitive hd4 hsd
  let hq := character_quadratic (2*d) (by omega)
  let he := character_even hd4
  obtain ⟨H,hH,hW,G,hcf,hV⟩ := scaled_twist_integral hh hq he hw F
  refine ⟨H,hH,hW,G,fun m => ?_,?_,?_⟩
  · simpa only [character_apply_nat] using hcf m
  · have hc (j : ZMod (4*(2*d))) : character (2*d) (by omega) j = (weight (2*d) j.val:ℂ) := rfl
    simpa only [Nat.cast_mul,Nat.cast_ofNat,hc] using hV
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using gauss_sq hh hq he

theorem rational_period_of_paired_symbols {n : ℕ} (hn : n%8=2) (hs : Squarefree n)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty=1)
    (F : CuspForm Γ 2) (Ω : ℂ)
    (hper : ∀ r : ℚ, ∃ c : ℚ, periodSymbol F (r:ℝ) + periodSymbol F (-(r:ℝ)) = c*Ω) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty=1)
      (G : CuspForm H 2) (c : ℚ),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = (weight n m:ℂ) * (qExpansion 1 F).coeff m) ∧
      (Real.sqrt n:ℂ)*ModularForm.L (by decide : (0:ℤ)<2) G 1 = c*Ω := by
  classical
  obtain ⟨d,hd⟩ : 2 ∣ n := by exact Nat.dvd_of_mod_eq_zero (by omega)
  subst n
  have hd4 : d%4=1 := by omega
  have hsd := hs.squarefree_of_dvd (dvd_mul_left d 2)
  let n := 2*d
  let χ := character n (by dsimp [n]; omega)
  letI : NeZero (4*n) := ⟨by dsimp [n]; omega⟩
  have he : χ.Even := character_even hd4
  obtain ⟨ε,hε,hg⟩ := gauss_sign (character_primitive hd4 hsd) (character_quadratic n _) he
  obtain ⟨H,hH,hW,G,hcf,hV,_⟩ := jacobi_twist_integral hn hs hw F
  let P (j : ZMod (4*n)) := periodSymbol F ((j.val:ℝ)/(4*n))
  let M (j : ZMod (4*n)) := periodSymbol F (-(j.val:ℝ)/(4*n))
  have hsym : ∑ j, χ j * P j = ∑ j, χ j * M j := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro j
    rw [Equiv.neg_apply,he.eval_neg]
    congr 1
    simpa only [P,M,Nat.cast_mul,Nat.cast_ofNat] using (reflected_symbol F hw j).symm
  choose c hc using hper
  let r (j : ZMod (4*n)) : ℚ := (j.val:ℚ)/(4*n)
  let C : ℚ := ∑ j : ZMod (4*n), (weight n j.val:ℚ)*c (r j)
  have hc' (j : ZMod (4*n)) : P j + M j = (c (r j):ℂ)*Ω := by
    simpa only [P,M,r,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,neg_div]
      using hc (r j)
  have hC : (2:ℂ) * (∑ j, χ j*P j) = C*Ω := by
    calc _ = (∑ j, χ j*P j) + ∑ j, χ j*M j := by rw [←hsym,two_mul]
         _ = ∑ j, χ j*(P j+M j) := by simp [mul_add,Finset.sum_add_distrib]
         _ = _ := by
           simp only [hc',C,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.sum_mul,mul_assoc]
           rfl
  have hv : gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 = ∑ j, χ j*P j := hV
  have hgs : (2:ℂ)*(Real.sqrt n:ℂ) = ε * gaussSum χ ZMod.stdAddChar := by
    have heq : (Real.sqrt (((4*n:ℕ):ℝ)):ℂ) = 2*(Real.sqrt n:ℂ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Complex.ofReal_mul]
      norm_num
    rw [←heq]
    exact hg
  refine ⟨H,hH,hW,G,((ε:ℚ)*C/4),hcf,?_⟩
  change (Real.sqrt n:ℂ) * _ = _
  push_cast
  linear_combination (ModularForm.L (by decide : (0:ℤ)<2) G 1 / 2)*hgs +
    (ε:ℂ)/2*hv + (ε:ℂ)/4*hC


end TunnellModularSymbol

end

section

/- Generation of all rational cusps by translation and the level-two Fricke involution. -/

namespace TunnellFrickeOrbit

theorem rational_cusps (P : ℚ → Prop) (hzero : P 0)
    (hT : ∀ x k, P x → P (x + (k:ℤ)))
    (hW : ∀ x, x ≠ 0 → P x → P (-1/(2*x))) (x : ℚ) : P x := by
  have hnegHalf : P (-1/2) := by
    simpa using hW 1 one_ne_zero (by simpa using hT 0 1 hzero)
  have hfrac (d : ℕ) : ∀ a : ℤ, 0<d → P ((a:ℚ)/d) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a hd
      let r := a.bmod d
      have hdq : (d:ℚ) ≠ 0 := by positivity
      have bound := (Int.bmod_eq_iff (a:=a) hd).mp (rfl : a.bmod d = r)
      have eqr : (a:ℚ)/d = (r:ℚ)/d + (a.bdiv d:ℚ) := by
        field_simp
        exact_mod_cast (Int.bmod_add_bdiv a d).symm
      rw [eqr]
      apply hT
      by_cases hr0 : r = 0
      · simpa [hr0] using hzero
      have hrq : (r:ℚ) ≠ 0 := by exact_mod_cast hr0
      by_cases hedge : 2*r = -(d:ℤ)
      · have e : (r:ℚ)/d = -1/2 := by
          have hh : 2*(r:ℚ) = -(d:ℚ) := by exact_mod_cast hedge
          field_simp
          linarith
        rwa [e]
      have hsmall : 2*r.natAbs < d := by omega
      have hpos : 0<2*r.natAbs := by omega
      by_cases hrpos : 0 ≤ r
      · have ee : (r.natAbs : ℚ) = r := by
          have e : (r.natAbs : ℤ) = r := by omega
          simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℚ)) e
        have hh := ih (2*r.natAbs) hsmall (-(d:ℤ)) hpos
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_neg,Int.cast_natCast] at hh
        convert hW _ (div_ne_zero (neg_ne_zero.mpr hdq) (mul_ne_zero (by norm_num) hrq)) hh using 1 <;> field_simp <;> ring
      · have ee : (r.natAbs : ℚ) = -r := by
          have e : (r.natAbs : ℤ) = -r := by omega
          simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun a : ℤ => (a:ℚ)) e
        have hh := ih (2*r.natAbs) hsmall (d:ℤ) hpos
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_natCast] at hh
        convert hW _ (div_ne_zero hdq (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hrq))) hh using 1 <;> field_simp <;> ring
  simpa only [Rat.num_div_den] using hfrac x.den x.num x.den_pos

noncomputable def integralMultiple (a b : ℂ) : Prop := ∃ c : GaussianInt, a = (c:ℂ)*b

theorem symbols_are_gaussian_multiples (J : ℚ → ℂ)
    (hT : ∀ x (k : ℤ), ∃ u : GaussianInt, J (x+k) = (u:ℂ)*J x)
    (hW : ∀ x, x≠0 → J (-1/(2*x)) = J 0-J x) (x : ℚ) :
    integralMultiple (J x) (J 0) := by
  apply rational_cusps (fun q => integralMultiple (J q) (J 0)) _ _ _ x
  · exact ⟨1,by simp⟩
  · rintro q k ⟨b,hb⟩
    obtain ⟨a,ha⟩ := hT q k
    exact ⟨a*b,by rw [ha,hb]; simp [mul_assoc]⟩
  · rintro q hq ⟨a,ha⟩
    exact ⟨1-a,by rw [hW q hq,ha]; rw [map_sub,map_one]; ring⟩

end TunnellFrickeOrbit

end

section

/- Boundary values of the conductor-32 primitive at all rational cusps. -/

namespace TunnellFricke

open Complex Function Filter Set
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def height (r : ℝ) (z : ℂ) : ℝ := z.im / normSq (z-r)

noncomputable def cusp (r : ℝ) : Filter ℂ := comap (height r) atTop

lemma eventually_upper (r : ℝ) : ∀ᶠ z in cusp r, 0<z.im := by
  filter_upwards [(tendsto_comap (f:=height r) (x:=atTop)).eventually (eventually_gt_atTop 0)] with z hz
  exact (div_pos_iff.mp hz).elim (fun h => h.1) (fun h => False.elim ((normSq_nonneg _).not_gt h.2))

lemma W_involution {z : ℂ} (hz : z ≠ 0) : W (W z) = z := by
  unfold W
  field_simp

lemma W_im (z : ℂ) : (W z).im = height 0 z / 2 := by
  simp [W,height,Complex.div_im,Complex.mul_im,Complex.normSq_mul,pow_two]
  ring

lemma height_add (r t : ℝ) (z : ℂ) : height (r+t) (z+t) = height r z := by
  simp [height,add_sub_add_right_eq_sub]

lemma height_W (r : ℝ) (hr : r≠0) (z : ℂ) (hz : 0<z.im) :
    height (-1/(2*r)) (W z) = 2*r^2*height r z := by
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  have hrC : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hz' : z-(r:ℂ)≠0 := by
    intro he
    have e := congrArg Complex.im (sub_eq_zero.mp he)
    simp at e
    linarith
  have dif : W z - ((-1/(2*r):ℝ):ℂ) = (z-r)/(2*z*r) := by
    unfold W
    push_cast
    field_simp
    ring
  rw [height,W_im,dif,normSq_div,height,height]
  simp only [ofReal_zero,sub_zero,map_mul,normSq_ofReal]
  field_simp [Complex.normSq_eq_zero.not.mpr hz0,Complex.normSq_eq_zero.not.mpr hz',hr]
  norm_num [normSq_apply]
  <;> ring

lemma move_W (r : ℝ) (hr : r≠0) : Tendsto W (cusp r) (cusp (-1/(2*r))) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_comap (f:=height r) (x:=atTop) |>.const_mul_atTop (show 0<2*r^2 by positivity))
  filter_upwards [eventually_upper r] with z hz
  exact (height_W r hr z hz).symm

lemma move_add (r t : ℝ) : Tendsto (fun z : ℂ => z+t) (cusp r) (cusp (r+t)) := by
  apply tendsto_comap_iff.mpr
  exact tendsto_comap.congr (fun z => (height_add r t z).symm)

lemma move_zero : Tendsto W (cusp 0) (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  exact ((tendsto_comap (f:=height 0) (x:=atTop)).atTop_mul_const (by norm_num : (0:ℝ)<2⁻¹)).congr (fun z => by simp [Function.comp_def,W_im,div_eq_mul_inv])

lemma integer_steps (P : ℚ → Prop)
    (hp : ∀ x, P x → P (x+1)) (hm : ∀ x, P x → P (x-1))
    (x : ℚ) (k : ℤ) (hx : P x) : P (x+k) := by
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ i ih => simpa [Int.cast_add,add_assoc] using hp (x+i) ih
  | pred i ih => simpa [Int.cast_sub,sub_eq_add_neg,add_assoc] using hm (x+(-(i:ℤ):ℚ)) ih

noncomputable def gi : GaussianInt := ⟨0,1⟩
lemma coe_gi : (gi:ℂ) = I := by simp [gi,GaussianInt.toComplex_def]

def Bound (J : ℂ → ℂ) (C : ℂ) (x : ℚ) (a : GaussianInt) : Prop :=
  Tendsto J (cusp x) (𝓝 ((a:ℂ)*C))

theorem cusp_rules {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) :
    Bound J C 0 1 ∧
    (∀ x a, Bound J C x a → Bound J C (x+1) (gi*a)) ∧
    (∀ x a, Bound J C x a → Bound J C (x-1) (-gi*a)) ∧
    (∀ x, x≠0 → ∀ a, Bound J C x a → Bound J C (-1/(2*x)) (1-a)) := by
  unfold Bound
  refine ⟨?_,?_,?_,?_⟩
  · simp only [map_one,one_mul,Rat.cast_zero]
    have ht := tendsto_const_nhds (x:=C) |>.sub (h0.comp move_zero)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_upper 0] with z hz
    simp [Function.comp_def,hW z hz]
  · intro x a ha
    simp only [Rat.cast_add,Rat.cast_one,map_mul,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)+1) (-1)
    simp only [add_neg_cancel_right] at ht
    apply (ha.comp ht |>.const_mul I).congr'
    filter_upwards [eventually_upper ((x:ℝ)+1)] with z hz
    have he := hT (z-1) (by simpa using hz)
    simpa [Function.comp_def,sub_eq_add_neg] using he.symm
  · intro x a ha
    simp only [Rat.cast_sub,Rat.cast_one,map_mul,map_neg,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)-1) 1
    simp only [sub_add_cancel] at ht
    apply (ha.comp ht |>.const_mul (-I)).congr'
    filter_upwards [eventually_upper ((x:ℝ)-1)] with z hz
    change (-I)*J (z+(1:ℝ)) = J z
    simp [hT z hz,← mul_assoc]
  · intro x hx a ha
    have hr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
    have ht := move_W (-1/(2*(x:ℝ))) (by positivity)
    rw [show -1 / (2 * (-1/(2*(x:ℝ)))) = x by field_simp] at ht
    simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,map_sub,map_one,sub_mul,one_mul]
    apply (tendsto_const_nhds (x:=C) |>.sub (ha.comp ht)).congr'
    filter_upwards [eventually_upper (-1/(2*(x:ℝ)))] with z hz
    simp [Function.comp_def,hW z hz]


theorem paired_cusp_values {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) (r : ℚ) :
    ∃ a : GaussianInt, Bound J C r a ∧ Bound J C (-r) (star a) := by
  obtain ⟨hz,hp,hm,hw⟩ := cusp_rules h0 hT hW
  have hi : star gi = -gi := by rfl
  apply TunnellFrickeOrbit.rational_cusps (fun x => ∃ a : GaussianInt, Bound J C x a ∧ Bound J C (-x) (star a)) _ _ _ r
  · exact ⟨1,hz,by simpa using hz⟩
  · apply integer_steps
    · rintro x ⟨a,h,k⟩
      refine ⟨gi*a,hp x a h,?_⟩
      simpa [star_mul,hi,mul_comm,add_comm,sub_eq_add_neg] using hm (-x) (star a) k
    · rintro x ⟨a,h,k⟩
      refine ⟨-gi*a,hm x a h,?_⟩
      simpa [star_mul,hi,mul_comm,add_comm,sub_eq_add_neg] using hp (-x) (star a) k
  · rintro x hx ⟨a,h,k⟩
    refine ⟨1-a,hw x hx a h,?_⟩
    simpa [div_eq_mul_inv] using hw (-x) (neg_ne_zero.mpr hx) (star a) k

end TunnellFricke

end

section

/- The actual paired vertical integrals are integral multiples of the base central value. -/


namespace TunnellFricke

open Complex Filter Set MeasureTheory TunnellModularSymbol
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def path (r : ℝ) (t : ℂ) := 4*((r:ℂ)+I*t)

lemma path_im (r t : ℝ) : (path r t).im = 4*t := by simp [path,mul_im]

lemma tendsto_path_bottom (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) (𝓝[>] 0) (cusp (4*r)) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_inv_nhdsGT_zero |>.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (1/4)*t⁻¹ = height (4*r) (path r t)
  rw [height,path_im,show path r t-(↑(4*r):ℂ) = 4*I*t by simp [path,mul_add,mul_assoc]]
  simp only [map_mul,normSq_I,normSq_ofReal]
  norm_num [normSq_apply]
  have ht' : 0<t := ht
  field_simp <;> norm_num

lemma tendsto_path_top (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) atTop (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  simpa only [Function.comp_def,path_im,id_eq] using
    (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (by norm_num : (0:ℝ)<4)

lemma path_deriv (r : ℝ) (z : ℂ) : HasDerivAt (path r) (4*I) z := by
  unfold path
  simpa using (((hasDerivAt_id z).const_mul I).const_add (r:ℂ)).const_mul 4

theorem symbol_eq_boundary {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) (r : ℚ) {J : ℂ → ℂ} {A : ℂ}
    (hJ : ∀ z, 0<z.im → HasDerivAt J (c*h z) z)
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hb : Tendsto J (cusp (4*(r:ℝ))) (𝓝 A)) : periodSymbol F r = A := by
  let f (t : ℝ) := F ((r:ℝ) +ᵥ ofComplex (I*t))
  let g (t : ℝ) := if t=0 then A else J (path r t)
  have hfall (t : ℝ) (ht : 0<t) : f t = h (path r t) := by
    unfold f
    rw [hF,coe_vadd,ofComplex_apply_of_im_pos (by simpa using ht)]
    rfl
  have hder (t : ℝ) (ht : 0<t) : HasDerivAt g (-(2*(Real.pi:ℂ))*f t) t := by
    have hd := (hJ (path r t) (by rw [path_im]; positivity)).comp (t:ℂ) (path_deriv r t) |>.comp_ofReal
    have hh : c*h (path r t)*(4*I) = -(2*(Real.pi:ℂ))*f t := by
      rw [hfall t ht,c]
      linear_combination (2*(Real.pi:ℂ)*h (path r t))*I_sq
    rw [hh] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.ne'] with u hu
    simp [g,hu,Function.comp_def]
  have hg : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto g _ (𝓝 (g 0))
    simp only [g,if_pos rfl]
    apply (hb.comp (tendsto_path_bottom r)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ne_of_gt (show 0<t from ht)]
  have hg' : Tendsto g atTop (𝓝 0) := by
    apply (h0.comp (tendsto_path_top r)).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [g,ht.ne',Function.comp_def]
  have hi : IntegrableOn f (Ioi 0) := integrable_translate hw F r
  have e := integral_Ioi_of_hasDerivAt_of_tendsto hg hder (hi.const_mul (-(2*(Real.pi:ℂ)))) hg'
  rw [integral_const_mul,show g 0 = A by simp [g],zero_sub] at e
  change 2*(Real.pi:ℂ)*(∫ t in Ioi (0:ℝ), f t) = A
  linear_combination -e

theorem paired_symbols {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) (r : ℚ) :
    ∃ m : ℤ, periodSymbol F r + periodSymbol F (-(r:ℝ)) = m*periodSymbol F 0 := by
  obtain ⟨J,hJ,h0,hT,C,hW⟩ := primitive
  obtain ⟨a,ha,hb⟩ := paired_cusp_values h0 hT hW (4*r)
  obtain ⟨hz,_,_,_⟩ := cusp_rules h0 hT hW
  have e₀ := symbol_eq_boundary hw F hF 0 hJ h0 (A:=C) (by simpa [Bound] using hz)
  have e₁ := symbol_eq_boundary hw F hF r hJ h0 (A:=(a:ℂ)*C) (by simpa [Bound] using ha)
  have e₂ := symbol_eq_boundary hw F hF (-r) hJ h0 (A:=(star a:ℂ)*C) (by simpa [Bound] using hb)
  simp only [Rat.cast_neg,Rat.cast_zero] at e₂ e₀
  refine ⟨2*a.re,?_⟩
  rw [e₀,e₁,e₂,← add_mul]
  congr 1
  simp [GaussianInt.toComplex_def]
  ring

end TunnellFricke

end

section

/- Algebraicity of every normalized positive even twist relative to one explicit eta integral. -/

namespace TunnellFricke

open MeasureTheory Set TunnellCMLSeries TunnellGaussian TunnellModularSymbol Finset
open UpperHalfPlane hiding I

noncomputable def baseConstant : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), h (4*(Complex.I*t))

lemma zero_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) : periodSymbol F 0 = baseConstant := by
  unfold periodSymbol baseConstant
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [zero_vadd,hF,ofComplex_apply_of_im_pos (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)]

theorem normalized_twists (n : ℕ) (hn : n%8=2) (hs : Squarefree n) (L : ℂ → ℂ)
    (he : AnalyticOnNhd ℂ L univ) (hprod : ∀ s : ℝ, 2<s →
      HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
        let T := (p.val:ℂ)^(-(s:ℂ))
        (1-(curveTrace n p:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) :
    ∃ c : ℚ, (Real.sqrt n:ℂ)*L 1 = c*baseConstant := by
  obtain ⟨H,hH,hw,F,hF,hfc⟩ := TunnellEtaValue.actual_form
  letI : H.IsArithmetic := hH
  have hper (r : ℚ) : ∃ c : ℚ, periodSymbol F (r:ℝ)+periodSymbol F (-(r:ℝ)) = c*baseConstant := by
    obtain ⟨m,hm⟩ := paired_symbols hw F hF r
    exact ⟨m,by simpa only [Rat.cast_intCast,zero_symbol F hF] using hm⟩
  obtain ⟨K,hK,kw,G,r,ht,hr⟩ := rational_period_of_paired_symbols hn hs hw F baseConstant hper
  letI : K.IsArithmetic := hK
  let M := ModularForm.L (by decide : (0:ℤ)<2) G
  have a (m : ℕ) : (qExpansion 1 G).coeff m = gaussCoeff n m := by
    rw [ht,hfc,TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X^8) N))
      (TunnellTruncated.theta_congruence (fun d N =>
        TunnellBalanced.balanced (TunnellTruncated.trunc d (Polynomial.X^4)) N))]
    rfl
  have hM : AnalyticOnNhd ℂ M univ := fun z _ =>
    (CuspForm.differentiable_L (by decide : (0:ℤ)<2) G).analyticAt z
  have eqM := TunnellMellin.entire_unique he hM 2 (fun s hgt => by
    have hl := (hprod s hgt).unique (lattice_euler n s (by linarith))
    have hsum : HasSum (fun m : ℕ => gaussCoeff n m / (m:ℂ)^(s:ℂ)) (M s) := by
      have h := CuspForm.hasSum_L (by decide : (0:ℤ)<2) G (s:=(s:ℂ)) (by norm_num; linarith)
      simpa only [kw,Complex.ofReal_one,Complex.one_cpow,one_mul,a,M] using h
    exact hl.trans ((shell_expansion n s (by linarith)).unique hsum))
  exact ⟨r,eqM ▸ hr⟩

end TunnellFricke

end

section

/- # The real-period integral for the congruent-number family -/

namespace TunnellPeriodCoates

open MeasureTheory Set Filter
open scoped Topology

noncomputable def realPeriod (n : ℝ) : ℝ :=
  ∫ x in Ioi n, (Real.sqrt (x^3-n^2*x))⁻¹

end TunnellPeriodCoates

end

section

/- Identification of the Fermat-quartic differential with the real period of y²=x³−x. -/

namespace TunnellPeriodCoates

open MeasureTheory Set

theorem realPeriod_fermat :
    realPeriod 1 = ∫ u in Ioo (0:ℝ) 1, (1-u^2)^(-(3/4):ℝ) := by
  let f (u : ℝ) := (1-u^2)^(-(1/2):ℝ)
  let D (u : ℝ) := u*(1-u^2)^(-(3/2):ℝ)
  have pos {u : ℝ} (hu : u∈Ioo 0 1) : 0<1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0<1+u)]
  have hd {u : ℝ} (hu : u∈Ioo 0 1) : HasDerivAt f (D u) u := by
    have h := (((hasDerivAt_id u).pow 2).const_sub 1).rpow_const (p:=-(1/2:ℝ)) (Or.inl (pos hu).ne')
    change HasDerivAt f (-(2*u^1*1)* -(1/2)*(1-u^2)^(-(1/2:ℝ)-1)) u at h
    rw [show -(1/2:ℝ)-1= -(3/2) by norm_num,show -(2*u^1*1)* -(1/2)=u by ring] at h
    exact h
  have hi : StrictMonoOn f (Ioo 0 1) := by
    intro u hu v hv huv
    exact (Real.rpow_lt_rpow_iff_of_neg (pos hu) (pos hv) (by norm_num : -(1/2:ℝ)<0)).mpr (by nlinarith [mul_pos (sub_pos.mpr huv) (add_pos hu.1 hv.1)])
  have him : f '' (Ioo 0 1) = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (pos hu) (by nlinarith [sq_pos_of_pos hu.1]) (by norm_num)
    · intro hx
      change 1<x at hx
      let v := x ^ (-2:ℝ)
      have hv : 0<v := Real.rpow_pos_of_pos (by linarith) _
      have hv1 : v<1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
      have he := Real.sq_sqrt (sub_pos.mpr hv1).le
      refine ⟨Real.sqrt (1-v),⟨Real.sqrt_pos.mpr (sub_pos.mpr hv1),by nlinarith [Real.sqrt_nonneg (1-v)]⟩,?_⟩
      dsimp only [f]
      rw [he,sub_sub_cancel]
      dsimp only [v]
      rw [← Real.rpow_mul (by linarith : 0≤x)]
      norm_num
  let g (x : ℝ) := (Real.sqrt (x^3-x))⁻¹
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x hx => (hd hx).hasDerivWithinAt) hi.injOn g
  change (∫ x in Ioi 1, (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) = _
  simp only [one_pow,one_mul]
  change (∫ x in Ioi 1, g x) = _
  rw [← him,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  let v := 1-u^2
  have hv : 0<v := pos hu
  have hpow (k : ℕ) : (f u)^k = v^(-(1/2:ℝ)*k) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hv.le]
  have hmul : f u ^2*v=1 := by
    rw [hpow,show -(1/2:ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ hv.ne']
  have hcube : f u ^3 - f u = (f u)^3*u^2 := by
    dsimp [v] at hmul
    linear_combination (f u)*hmul
  have hc : Real.sqrt ((f u)^3) = v^(-(3/4):ℝ) := by
    rw [hpow,Real.sqrt_eq_rpow,← Real.rpow_mul hv.le]
    norm_num
  have hD : 0≤D u := mul_nonneg hu.1.le (Real.rpow_nonneg hv.le _)
  change |D u| * (Real.sqrt ((f u)^3-f u))⁻¹ = _
  rw [abs_of_nonneg hD,hcube,Real.sqrt_mul (by have : 0<f u := Real.rpow_pos_of_pos hv _; positivity),hc,Real.sqrt_sq hu.1.le]
  change u * v^(-(3/2):ℝ) * (v^(-(3/4):ℝ)*u)⁻¹ = v^(-(3/4):ℝ)
  have hp : 0 < v^(-(3/4):ℝ) := Real.rpow_pos_of_pos hv _
  have he : v^(-(3/2):ℝ) = v^(-(3/4):ℝ)*v^(-(3/4):ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  rw [he]
  field_simp [hu.1.ne',hp.ne']

open Filter
open scoped Topology

theorem realPeriod_of_fermat_parameter {f X : ℝ → ℝ}
    (hf : ∀ t, 0<t → 0<f t) (hX : ∀ t, 0<t → X t∈Ioo 0 1)
    (hd : ∀ t, 0<t → HasDerivAt X (-8*Real.pi*f t*(1-X t^2)^(3/4:ℝ)) t)
    (hzero : Tendsto X (𝓝[>] 0) (𝓝 1)) (htop : Tendsto X atTop (𝓝 0)) :
    (2*Real.pi)*(∫ t in Ioi (0:ℝ), f t) = realPeriod 1/4 := by
  let d t := -8*Real.pi*f t*(1-X t^2)^(3/4:ℝ)
  have hpos {t : ℝ} (ht : 0<t) : 0<1-X t^2 := by
    have h := hX t ht
    nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith [h.1] : 0<1+X t)]
  have hneg {t : ℝ} (ht : 0<t) : d t < 0 := by
    dsimp [d]
    have := hf t ht
    have := hpos ht
    have HH : 0<8*Real.pi*f t*(1-X t^2)^(3/4:ℝ) := by positivity
    linarith
  have hc : ContinuousOn X (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ)) hc (fun t ht =>
    (hd t (interior_subset ht)).deriv ▸ hneg (interior_subset ht))
  have him : X '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨t,ht,rfl⟩
      exact hX t ht
    apply isPreconnected_Ioi.intermediate_value_Ioo _ _ hc htop hzero
    · exact Filter.le_principal_iff.mpr (Ioi_mem_atTop 0)
    · exact inf_le_right
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hd t ht).hasDerivWithinAt) ha.injOn (fun u : ℝ => (1-u^2)^(-(3/4):ℝ))
  rw [him,← realPeriod_fermat] at he
  have ei : realPeriod 1 = (8*Real.pi)*(∫ t in Ioi (0:ℝ), f t) := by
    rw [he,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change |d t| * (1-X t^2)^(-(3/4):ℝ) = _
    rw [abs_of_neg (hneg ht),Real.rpow_neg (hpos ht).le]
    have H : (1-X t^2)^(3/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hpos ht) _).ne'
    dsimp [d]
    field_simp
    <;> ring
  rw [ei]
  ring

end TunnellPeriodCoates

end

section

/- Eta quotients for the Fermat-quartic modular parameter. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Set Function Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexOrder

noncomputable def U (z : ℂ) : ℂ := 16*(eta (8*z)/eta (2*z))^8
noncomputable def X (z : ℂ) : ℂ := 4*eta (2*z)^4*eta (8*z)^8/eta (4*z)^12
noncomputable def Y (z : ℂ) : ℂ := eta (2*z)^4*eta (8*z)^2/eta (4*z)^6

lemma scale_mem {z : ℂ} (hz : 0<z.im) (a : ℕ) (ha : 0<a) : (a:ℂ)*z∈upperHalfPlaneSet := by
  change 0 < ((a:ℂ)*z).im
  simpa [mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0<(a:ℝ)) hz

lemma eta_deriv {z : ℂ} (hz : 0<z.im) (a : ℕ) (ha : 0<a) :
    HasDerivAt (fun w : ℂ => eta ((a:ℂ)*w))
      (eta ((a:ℂ)*z) * ((a:ℂ)*Real.pi*I/12*E2 ⟨(a:ℂ)*z,scale_mem hz a ha⟩)) z := by
  have hm := scale_mem hz a ha
  have h := logDeriv_eta_eq_E2 ⟨(a:ℂ)*z,hm⟩
  change deriv eta ((a:ℂ)*z) / eta ((a:ℂ)*z) = _ at h
  have he := (div_eq_iff (eta_ne_zero hm)).mp h
  apply (((differentiableAt_eta_of_mem_upperHalfPlaneSet hm).hasDerivAt).comp z
    ((hasDerivAt_id z).const_mul (a:ℂ))).congr_deriv
  change deriv eta ((a:ℂ)*z) * ((a:ℂ)*1) = _
  rw [he]
  ring

lemma hasDerivAt_U {z : ℂ} (hz : 0<z.im) : HasDerivAt U
    (U z * (4*Real.pi*I/3*(4*E2 ⟨8*z,scale_mem hz 8 (by decide)⟩ -
      E2 ⟨2*z,scale_mem hz 2 (by decide)⟩))) z := by
  have h₂ := eta_deriv hz 2 (by decide)
  have h₈ := eta_deriv hz 8 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₈
  have ha : eta (2*z) ≠ 0 := eta_ne_zero (scale_mem hz 2 (by decide))
  apply (((h₈.div h₂ ha).pow 8).const_mul 16).congr_deriv
  simp only [U,Pi.div_apply]
  field_simp
  ring

lemma square_ratio (z : ℂ) (hz : 0<z.im) : X z^2 = U z*Y z^4 := by
  have ha : eta (2*z) ≠ 0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z) ≠ 0 := eta_ne_zero (scale_mem hz 4 (by decide))
  unfold X U Y
  field_simp
  ring

lemma qParam_imag (h t : ℝ) : Periodic.qParam h (I*t) = (Real.exp (-2*Real.pi*t/h):ℝ) := by
  rw [Periodic.qParam,ofReal_exp]
  congr 1
  push_cast
  linear_combination (2*(Real.pi:ℂ)*t/h)*I_sq

noncomputable def etaR (t : ℝ) : ℝ := Real.exp (-2*Real.pi*t/24)*∏' n : ℕ, (1-Real.exp (-2*Real.pi*t)^(n+1))

lemma eta_imag (t : ℝ) : eta (I*t) = (etaR t:ℂ) := by
  have hh := (RCLike.isUniformEmbedding_ofReal (𝕜:=ℂ)).isClosedEmbedding.map_tprod
    (L:=SummationFilter.unconditional ℕ) (g:=Complex.ofRealHom.toMonoidHom) (fun n : ℕ => 1-Real.exp (-2*Real.pi*t)^(n+1))
  unfold eta etaR eta_q
  rw [qParam_imag,qParam_imag,ofReal_mul]
  simp only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,ofRealHom_eq_coe] at hh
  simp only [ofReal_sub,ofReal_one,ofReal_pow] at hh
  simpa only [div_one] using congrArg (fun w : ℂ => (Real.exp (-2*Real.pi*t/24):ℂ)*w) hh.symm

lemma etaR_pos {t : ℝ} (ht : 0<t) : 0<etaR t := by
  have hq : Real.exp (-2*Real.pi*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have h0 : 0 ≤ etaR t := mul_nonneg (Real.exp_pos _).le (tprod_nonneg (fun n =>
    sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hq.le)))
  apply lt_of_le_of_ne h0
  intro h
  have hn : eta (I*t) ≠ 0 := eta_ne_zero (show I*t∈upperHalfPlaneSet by change 0<(I*t).im; simpa [mul_im])
  exact hn (by rw [eta_imag,←h,ofReal_zero])

end TunnellLambda

end

section

/- Both cusp limits for the Fermat-quartic eta parametrization. -/

namespace TunnellLambda

open Complex hiding eta
open ModularForm Function Filter Set Metric
open scoped Topology

noncomputable def eprod (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))

noncomputable def tailEta (a : ℕ) (t : ℝ) := eprod (Periodic.qParam 1 ((a:ℂ)*(I*t)))

lemma tail_limit {a : ℕ} (ha : 0<a) : Tendsto (tailEta a) atTop (𝓝 1) := by
  have tm : Tendsto (fun t : ℝ => (a:ℂ)*(I*t)) atTop (comap Complex.im atTop) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def,mul_im,natCast_re,natCast_im,I_re,I_im,ofReal_im,ofReal_re,
      zero_mul,one_mul,zero_add,add_zero,id_eq] using
      (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (Nat.cast_pos.mpr ha : 0<(a:ℝ))
  have tc : ContinuousAt eprod 0 := (differentiableOn_tprod_one_sub_pow.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
  have e0 : eprod 0=1 := by simp [eprod]
  exact e0 ▸ tc.tendsto.comp (((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<1)).mono_right nhdsWithin_le_nhds).comp tm)

noncomputable def front (t : ℝ) := Periodic.qParam 24 (I*t)

lemma front_ne (t : ℝ) : front t ≠ 0 := exp_ne_zero _

lemma front_limit : Tendsto front atTop (𝓝 0) := by
  apply ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<24)).mono_right nhdsWithin_le_nhds).comp
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,Complex.mul_im] using (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)

lemma expand_eta (a : ℕ) (t : ℝ) : eta ((a:ℂ)*(I*t)) = front t^a*tailEta a t := by
  simp only [eta,eta_q,front,tailEta,eprod]
  congr 1
  simp only [Periodic.qParam,← exp_nat_mul]
  congr 1
  ring

noncomputable def Xdual (z : ℂ) := eta (4*z)^4*eta z^8/eta (2*z)^12

lemma X_atTop : Tendsto (fun t : ℝ => X (I*t)) atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x:=(4:ℂ))).mul (front_limit.pow 24) |>.mul ((tail_limit (a:=2) (by decide)).pow 4) |>.mul ((tail_limit (a:=8) (by decide)).pow 8)).div ((tail_limit (a:=4) (by decide)).pow 12) (by norm_num)
  simp only [zero_pow (by decide : 24≠0),one_pow,mul_zero,zero_mul,zero_div] at hh
  apply hh.congr
  intro t
  simp only [X,← Nat.cast_ofNat (R:=ℂ) (n:=2),← Nat.cast_ofNat (R:=ℂ) (n:=4),← Nat.cast_ofNat (R:=ℂ) (n:=8),expand_eta]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma Xdual_atTop : Tendsto (fun t : ℝ => Xdual (I*t)) atTop (𝓝 1) := by
  have hh := (((tail_limit (a:=4) (by decide)).pow 4).mul ((tail_limit (a:=1) (by decide)).pow 8)).div ((tail_limit (a:=2) (by decide)).pow 12) (by norm_num)
  simp only [one_pow,one_mul,div_one] at hh
  apply hh.congr
  intro t
  unfold Xdual
  rw [← Nat.cast_ofNat (R:=ℂ) (n:=4),← Nat.cast_ofNat (R:=ℂ) (n:=2),expand_eta,expand_eta,
    show eta (I*t) = front t^1*tailEta 1 t by simpa using expand_eta 1 t]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma eta_opposite_sq {t : ℝ} (ht : 0<t) :
    eta (I*(t⁻¹:ℝ))^2 = (t:ℂ)*eta (I*t)^2 := by
  have hr : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have he : -1/(I*t) = I*(t⁻¹:ℝ) := by
    push_cast
    field_simp
    <;> simp [← mul_assoc]
  have h := TunnellFricke.eta_S_sq (I*t) (by simpa using ht)
  simpa [he,← mul_assoc] using h

lemma X_inversion (t : ℝ) (ht : 0<t) : X (I*t) = Xdual (I*((8*t)⁻¹:ℝ)) := by
  have h1 := eta_opposite_sq (show 0<2*t by positivity)
  have h2 := eta_opposite_sq (show 0<8*t by positivity)
  have h3 := eta_opposite_sq (show 0<4*t by positivity)
  have ha : 4*(I*(((8*t)⁻¹:ℝ):ℂ)) = I*(((2*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  have hb : 2*(I*(((8*t)⁻¹:ℝ):ℂ)) = I*(((4*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  unfold X Xdual
  rw [ha,hb,show (4:ℕ)=2*2 by decide,show (8:ℕ)=2*4 by decide,show (12:ℕ)=2*6 by decide]
  simp only [pow_mul,h1,h2,h3]
  push_cast
  rw [show I*(2*(t:ℂ)) = 2*(I*t) by ring,show I*(8*(t:ℂ)) = 8*(I*t) by ring,
    show I*(4*(t:ℂ)) = 4*(I*t) by ring]
  field_simp [ht.ne']
  <;> ring

theorem X_atZero : Tendsto (fun t : ℝ => X (I*t)) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<8⁻¹)
  have h' : Tendsto (fun t : ℝ => (8*t)⁻¹) (𝓝[>] 0) atTop := by simpa [mul_comm] using h
  apply (Xdual_atTop.comp h').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (X_inversion t ht).symm

lemma U_atTop : Tendsto (fun t : ℝ => U (I*t)) atTop (𝓝 0) := by
  have hh := (((tendsto_const_nhds (x:=(16:ℂ))).mul (front_limit.pow 48)).mul
    (((tail_limit (a:=8) (by decide)).div (tail_limit (a:=2) (by decide)) (by norm_num)).pow 8))
  simp only [zero_pow (by decide : 48≠0),one_div,inv_one,one_pow,mul_zero,zero_mul] at hh
  apply hh.congr
  intro t
  simp only [U,← Nat.cast_ofNat (R:=ℂ) (n:=2),← Nat.cast_ofNat (R:=ℂ) (n:=8),expand_eta]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma U_inversion (t : ℝ) (ht : 0<t) : (U (I*t))⁻¹ = U (I*((16*t)⁻¹:ℝ)) := by
  have h1 := eta_opposite_sq (show 0<2*t by positivity)
  have h2 := eta_opposite_sq (show 0<8*t by positivity)
  have ha : 8*(I*(((16*t)⁻¹:ℝ):ℂ)) = I*(((2*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  have hb : 2*(I*(((16*t)⁻¹:ℝ):ℂ)) = I*(((8*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  unfold U
  rw [ha,hb]
  simp only [div_pow,show (8:ℕ)=2*4 by decide,pow_mul,h1,h2]
  push_cast
  rw [show I*(2*(t:ℂ)) = 2*(I*t) by ring,show I*(8*(t:ℂ)) = 8*(I*t) by ring]
  have he1 : eta (2*(I*(t:ℂ))) ≠ 0 := eta_ne_zero (scale_mem (by simpa using ht : 0<(I*(t:ℂ)).im) 2 (by decide))
  have he2 : eta (8*(I*(t:ℂ))) ≠ 0 := eta_ne_zero (scale_mem (by simpa using ht : 0<(I*(t:ℂ)).im) 8 (by decide))
  field_simp [ht.ne',he1,he2]
  <;> ring

theorem inv_U_atZero : Tendsto (fun t : ℝ => (U (I*t))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<16⁻¹)
  have h' : Tendsto (fun t : ℝ => (16*t)⁻¹) (𝓝[>] 0) atTop := by simpa [mul_comm] using h
  apply (U_atTop.comp h').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (U_inversion t ht).symm

end TunnellLambda

end

section

/- Reality and positivity of the eta differential on the imaginary axis. -/

namespace TunnellFricke

open Complex hiding eta
open ModularForm Function MeasureTheory Set Filter
open scoped Topology

lemma eta_imag {t : ℝ} (ht : 0<t) : ∃ x : ℝ, 0<x ∧ eta (I*t) = x :=
  ⟨TunnellLambda.etaR t,TunnellLambda.etaR_pos ht,TunnellLambda.eta_imag t⟩

noncomputable def imaginaryValue (t : ℝ) := (h (4*(I*t))).re

lemma imaginary_cast {t : ℝ} (ht : 0<t) :
    0 < imaginaryValue t ∧ h (4*(I*t)) = (imaginaryValue t:ℂ) := by
  obtain ⟨a,ha,he⟩ := eta_imag (show 0<4*t by positivity)
  obtain ⟨b,hb,hf⟩ := eta_imag (show 0<8*t by positivity)
  have v : h (4*(I*t)) = ((a^2*b^2:ℝ):ℂ) := by
    rw [h,show 4*(I*(t:ℂ)) = I*((4*t:ℝ):ℂ) by push_cast; ring,
      show 2*(I*(((4*t:ℝ):ℂ))) = I*((8*t:ℝ):ℂ) by push_cast; ring,he,hf]
    push_cast
    rfl
  simp only [imaginaryValue,v,ofReal_re]
  exact ⟨by positivity,trivial⟩

lemma baseConstant_real : baseConstant = ((2*Real.pi*(∫ t in Ioi (0:ℝ), imaginaryValue t):ℝ):ℂ) := by
  unfold baseConstant
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => (imaginary_cast ht).2

theorem baseConstant_from_fermat {X : ℝ → ℝ}
    (hX : ∀ t, 0<t → X t∈Ioo 0 1)
    (hd : ∀ t, 0<t → HasDerivAt X (-8*Real.pi*imaginaryValue t*(1-X t^2)^(3/4:ℝ)) t)
    (hzero : Tendsto X (𝓝[>] 0) (𝓝 1)) (htop : Tendsto X atTop (𝓝 0)) :
    baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  rw [baseConstant_real,TunnellPeriodCoates.realPeriod_of_fermat_parameter (fun t ht => (imaginary_cast ht).1) hX hd hzero htop]
  push_cast
  rfl

end TunnellFricke

end

section

/- The Fermat differential gives the precise central-value-to-real-period comparison. -/

namespace TunnellLambda

open Complex hiding eta
open ModularForm Set Filter TunnellFricke
open scoped Topology

noncomputable def xReal (t : ℝ) := (X (I*t)).re
noncomputable def yReal (t : ℝ) := (Y (I*t)).re

lemma XY_real {t : ℝ} (ht : 0<t) : 0<xReal t ∧ X (I*t)=(xReal t:ℂ) ∧
    0<yReal t ∧ Y (I*t)=(yReal t:ℂ) := by
  let A := etaR (2*t)
  let B := etaR (4*t)
  let C := etaR (8*t)
  have hA : 0<A := etaR_pos (by positivity)
  have hB : 0<B := etaR_pos (by positivity)
  have hC : 0<C := etaR_pos (by positivity)
  have ev (a : ℝ) : eta ((a:ℂ)*(I*t)) = (etaR (a*t):ℂ) := by
    rw [show (a:ℂ)*(I*t) = I*((a*t:ℝ):ℂ) by push_cast; ring,eta_imag]
  have ex : X (I*t) = ((4*A^4*C^8/B^12:ℝ):ℂ) := by
    unfold X
    push_cast
    norm_num only [ofReal_ofNat] at ev
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,show (4:ℂ)=((4:ℝ):ℂ) by norm_num,
      show (8:ℂ)=((8:ℝ):ℂ) by norm_num,ev,ev,ev]
  have ey : Y (I*t) = ((A^4*C^2/B^6:ℝ):ℂ) := by
    unfold Y
    push_cast
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,show (4:ℂ)=((4:ℝ):ℂ) by norm_num,
      show (8:ℂ)=((8:ℝ):ℂ) by norm_num,ev,ev,ev]
  simp only [xReal,yReal,ex,ey,ofReal_re]
  exact ⟨by positivity,trivial,by positivity,trivial⟩

theorem critical_from_differential
    (hquart : ∀ t : ℝ, 0<t → X (I*t)^2+Y (I*t)^4=1)
    (hder : ∀ t : ℝ, 0<t → HasDerivAt X
      (8*(Real.pi:ℂ)*I*TunnellFricke.h (4*(I*t))*Y (I*t)^3) (I*t)) :
    TunnellFricke.baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  have quart {t : ℝ} (ht : 0<t) : xReal t^2+yReal t^4=1 := by
    obtain ⟨_,hx,_,hy⟩ := XY_real ht
    have eq := hquart t ht
    rw [hx,hy] at eq
    exact_mod_cast eq
  apply baseConstant_from_fermat (X:=xReal)
  · intro t ht
    obtain ⟨hx,_,hy,_⟩ := XY_real ht
    exact ⟨hx,by nlinarith [quart ht,pow_pos hy 4]⟩
  · intro t ht
    obtain ⟨_,hx,hy,hey⟩ := XY_real ht
    have e := ((hder t ht).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul I)).real_of_complex
    have hw : ((8*(Real.pi:ℂ)*I*h (4*(I*t))*Y (I*t)^3*(I*1)).re) =
        -8*Real.pi*imaginaryValue t*yReal t^3 := by
      have ec : 8*(Real.pi:ℂ)*I*h (4*(I*t))*Y (I*t)^3*(I*1) =
          ((-8*Real.pi*imaginaryValue t*yReal t^3:ℝ):ℂ) := by
        rw [hey,(imaginary_cast ht).2]
        push_cast
        linear_combination (8*(Real.pi:ℂ)*imaginaryValue t*(yReal t:ℂ)^3)*I_sq
      exact congrArg re ec
    have hp : (1-xReal t^2)^(3/4:ℝ) = yReal t^3 := by
      rw [show 1-xReal t^2 = yReal t^4 by linarith [quart ht],← Real.rpow_natCast_mul hy.le]
      norm_num
    rw [hp]
    exact e.congr_deriv hw
  · unfold xReal
    simpa only [Function.comp_def,one_re] using continuous_re.continuousAt.tendsto.comp X_atZero
  · unfold xReal
    simpa only [Function.comp_def,zero_re] using continuous_re.continuousAt.tendsto.comp X_atTop

end TunnellLambda

end

section

/- The signed four-square theta series in a nilpotent quotient. -/

namespace TunnellQuaternionTheta

open Finset TunnellQBin TunnellTruncated

variable {R : Type*} [CommRing R]

lemma nil_pow {u : R} {d : ℕ} (hu : u^(d+1) = 0) {k : ℕ} (hk : k ≠ 0) :
    (u^k)^(d+1)=0 := by rw [←pow_mul,mul_comm,pow_mul,hu,zero_pow hk]

lemma fac_neg_product {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    fac t d * fac (-t) d * fac (t^4) d = fac (t^2) d ^ 3 := by
  have he (s : R) (hs : s^(d+1)=0) : fac s d =
       fac (s^2) d * ∏ i ∈ range d, (1-s^(2*i+1)) := by
    simpa only [fac_stable s hs (show d ≤ 2*d by omega)] using fac_even_odd s d
  let u := t^2
  let A := ∏ i ∈ range d, (1-t^(2*i+1))
  let B := ∏ i ∈ range d, (1-(-t)^(2*i+1))
  have hAB : A*B = ∏ i ∈ range d, (1-u^(2*i+1)) := by
    rw [show A*B = ∏ i ∈ range d, (1-t^(2*i+1))*(1-(-t)^(2*i+1)) by exact prod_mul_distrib.symm]
    apply prod_congr rfl
    intro i _
    rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩)]
    rw [show u^(2*i+1) = (t^(2*i+1))^2 by dsimp [u]; rw [←pow_mul,mul_comm,pow_mul]]
    ring
  have hplus : fac t d = fac u d * A := he _ ht
  have hminus : fac (-t) d = fac u d * B := by
    simpa only [neg_sq] using he (-t) (by rw [neg_eq_neg_one_mul t,mul_pow,ht,mul_zero])
  have hdouble : fac u d = fac (t^4) d * (A*B) := by
    rw [hAB,←show u^2 = t^4 by dsimp [u]; rw [←pow_mul]]
    exact he _ (nil_pow ht (by decide))
  rw [hplus,hminus,hdouble]
  ring

lemma unsign (t : R) (j : ℤ) : ((j.negOnePow:ℤ):R)*(-t)^j.natAbs^2 = t^j.natAbs^2 := by
  rw [Int.coe_negOnePow,neg_eq_neg_one_mul t,mul_pow,←mul_assoc,←pow_add]
  have he (k : ℕ) : Even (k+k^2) := by
    obtain ⟨l,rfl|rfl⟩ := Nat.even_or_odd' k
    · exact ⟨l+2*l^2,by ring⟩
    · exact ⟨2*l^2+3*l+1,by ring⟩
  rw [(he _).neg_one_pow,one_mul]

end TunnellQuaternionTheta

end

section

/- Analytic Jacobi products from their finite polynomial congruences. -/

namespace TunnellDiskJacobi
open Finset Filter Polynomial TunnellQBin TunnellTruncated
open scoped Topology

abbrev disk := Metric.ball (0:ℂ) 1
noncomputable def E (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))
noncomputable def S (q : ℂ) := ∑' j : ℤ, ((j.negOnePow:ℤ):ℂ)*q^(j.natAbs^2)
noncomputable def SP (n : ℕ) : ℂ[X] := ∑ j ∈ Icc (-(n:ℤ)) (n:ℤ), (((j.negOnePow:ℤ):ℂ[X]))*X^(j.natAbs^2)

def Approx (P : ℕ → ℂ[X]) (f : ℂ → ℂ) :=
  TendstoLocallyUniformlyOn (fun n z => (P n).eval z) f atTop disk

lemma Approx.cont {P : ℕ → ℂ[X]} {f} (h : Approx P f) : ContinuousOn f disk :=
  h.continuousOn (.of_forall fun k => (P k).continuous.continuousOn)

lemma Approx.mul {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g) :
    Approx (fun n => P n * Q n) (fun z => f z * g z) := by
  simpa only [Approx,eval_mul,Pi.mul_def] using hP.mul₀ hQ hP.cont hQ.cont

lemma Approx.sub {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g) :
    Approx (fun n => P n - Q n) (fun z => f z - g z) := by
  simpa only [Approx,eval_sub,Pi.sub_def] using (show TendstoLocallyUniformlyOn _ _ _ _ from hP).sub hQ

lemma Approx.eqOn {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g)
    (hD : ∀ n : ℕ, (X:ℂ[X])^(n+1) ∣ P n - Q n) : Set.EqOn f g disk := by
  let F (z : ℂ) := f z - g z
  have hc := hP.sub hQ
  have hd : DifferentiableOn ℂ F disk := hc.differentiableOn
    (.of_forall fun n => (P n-Q n).differentiableOn) Metric.isOpen_ball
  have hco (m : ℕ) : (m.factorial:ℂ)⁻¹*iteratedDeriv m F 0=0 :=
    TunnellTaylor.taylor_of_convergent_polynomials _ _ hc m 0 fun n hn =>
      X_pow_dvd_iff.mp (hD n) m (by omega)
  intro z hz
  apply sub_eq_zero.mp
  change F z=0
  rw [←Complex.taylorSeries_eq_on_ball' hz hd]
  simp only [hco,zero_mul,tsum_zero]

lemma approx_fac (p : ℂ[X]) (hp : Set.MapsTo p.eval disk disk) :
    Approx (fun n => fac p n) (fun z => E (p.eval z)) := by
  have h := (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ hp p.continuous.continuousOn).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  simpa only [Approx,E,fac,eval_prod,eval_sub,eval_one,eval_pow,Function.comp_def] using h

lemma approx_S : Approx SP S := by
  unfold Approx SP S
  simp only [eval_finsetSum,eval_mul,eval_intCast,eval_pow,eval_X]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with rfl | hN
  · exact tendstoUniformlyOn_empty
  obtain ⟨q₀,hq₀,_,hb⟩ := hcK.exists_sSup_image_eq_and_ge hN (show ContinuousOn (fun q : ℂ => ‖q‖) K by fun_prop)
  have hlt : ‖q₀‖<1 := by simpa [disk] using hK hq₀
  have hs : Summable (fun j : ℤ => ‖q₀‖^j.natAbs) := by
    apply Summable.of_nat_of_neg <;> simpa using summable_geometric_of_lt_one (norm_nonneg _) hlt
  have ht := tendstoUniformlyOn_tsum (f:=fun (j : ℤ) (q : ℂ) => ((j.negOnePow:ℤ):ℂ)*q^(j.natAbs^2)) (s:=K) hs (by
    intro j q hq
    simp only [Int.coe_negOnePow,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb q hq) _).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hlt.le (by nlinarith [Nat.le_mul_self j.natAbs])))
  intro u hu
  exact (Finset.tendsto_Icc_neg (R:=ℤ)).eventually (ht u hu)

lemma maps_pow (k : ℕ) (hk : k≠0) : Set.MapsTo (X^k:ℂ[X]).eval disk disk := by
  intro q hq
  simpa [disk,norm_pow] using pow_lt_one₀ (norm_nonneg q) (by simpa [disk] using hq) hk

theorem theta_four {q : ℂ} (hq : q∈disk) : E q^2 = S q*E (q^2) := by
  let PF (k n : ℕ) := fac ((X:ℂ[X])^k) n
  have hF (k : ℕ) (hk : k≠0) : Approx (PF k) (fun z => E (z^k)) := by
    simpa [PF] using approx_fac _ (maps_pow k hk)
  have H := ((hF 1 (by decide)).mul (hF 1 (by decide))).eqOn (approx_S.mul (hF 2 (by decide))) (fun n => ?_) hq
  · simpa only [pow_one,←sq] using H
  · let f := AdjoinRoot.mk ((X:ℂ[X])^(n+1))
    have hn : (f X)^(n+1)=0 := by rw [←map_pow]; exact AdjoinRoot.mk_self
    have he := theta_stabilized (f X) n (2*n) (by omega) hn (TunnellBalanced.balanced _ _)
    apply AdjoinRoot.mk_eq_mk.mp
    change f _ = f _
    simpa only [PF,SP,map_mul,map_fac,map_sum,map_pow,map_intCast,pow_one,sq] using he

theorem euler_neg {q : ℂ} (hq : q∈disk) : E q * E (-q) * E (q^4) = E (q^2)^3 := by
  have hF (k : ℕ) (hk : k≠0) := approx_fac _ (maps_pow k hk)
  have hm : Set.MapsTo (-X:ℂ[X]).eval disk disk := by intro z hz; simpa [disk] using hz
  have hN := approx_fac _ hm
  have hP := ((hF 1 (by decide)).mul hN).mul (hF 4 (by decide))
  have hQ := ((hF 2 (by decide)).mul (hF 2 (by decide))).mul (hF 2 (by decide))
  have H := hP.eqOn hQ (fun n => ?_) hq
  · simpa [pow_succ] using H
  · let f := AdjoinRoot.mk ((X:ℂ[X])^(n+1))
    have hn : (f X)^(n+1)=0 := by rw [←map_pow]; exact AdjoinRoot.mk_self
    have he := TunnellQuaternionTheta.fac_neg_product hn
    apply AdjoinRoot.mk_eq_mk.mp
    change f _ = f _
    simpa only [map_mul,map_fac,map_pow,map_neg,pow_one,pow_succ,pow_zero,one_mul] using he

noncomputable def theta (q : ℂ) := ∑' j : ℤ, q^(j.natAbs^2)

lemma S_neg (q : ℂ) : S (-q) = theta q :=
  tsum_congr (TunnellQuaternionTheta.unsign q)

theorem theta_three {q : ℂ} (hq : q∈disk) : theta q * E (q^2) * E q^2 * E (q^4)^2 = E (q^2)^6 := by
  have h := theta_four (q:=-q) (by simpa [disk] using hq)
  rw [S_neg,neg_sq] at h
  rw [←h,show (6:ℕ)=3*2 by decide,pow_mul,←euler_neg hq]
  ring

end TunnellDiskJacobi

end

section

/- The two theta constants in the eta parametrization. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm hiding E
open Function TunnellDiskJacobi
open scoped Real

lemma theta_disk (z : ℂ) : jacobiTheta z = theta (Periodic.qParam 2 z) := by
  unfold jacobiTheta theta
  apply tsum_congr
  intro j
  rw [Periodic.qParam,←Complex.exp_nat_mul]
  have hj : (j.natAbs:ℂ)^2=(j:ℂ)^2 := by
    have h : ((j.natAbs:ℤ)^2)=j^2 := by simpa only [Int.natAbs_sq]
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℂ)) h
  push_cast
  rw [hj]
  congr 1
  ring

lemma qparam_shift (z : ℂ) : Periodic.qParam 2 (2*z+1) = -Periodic.qParam 1 z := by
  simp only [Periodic.qParam,ofReal_ofNat,ofReal_one,div_one]
  rw [show 2*(Real.pi:ℂ)*I*(2*z+1)/2=2*(Real.pi:ℂ)*I*z+Real.pi*I by ring,exp_add,exp_pi_mul_I]
  ring

lemma theta_eta (z : ℂ) (hz : 0<z.im) :
    jacobiTheta (2*z) * eta z^2 * eta (4*z)^2 = eta (2*z)^5 ∧
    jacobiTheta (2*z+1) * eta (2*z) = eta z ^2 := by
  let q := Periodic.qParam 1 z
  let w := Periodic.qParam 24 z
  have hq : q∈disk := by simpa [disk,q] using UpperHalfPlane.norm_qParam_lt_one 1 (⟨z,hz⟩ : UpperHalfPlane)
  have hq2 : Periodic.qParam 2 (2*z) = q := by dsimp [Periodic.qParam,q]; congr 1; push_cast; ring
  have hp (h : ℝ) (n : ℕ) : Periodic.qParam h ((n:ℂ)*z) = Periodic.qParam h z ^ n := by
    simp only [Periodic.qParam,←Complex.exp_nat_mul]; congr 1; ring
  have he (n : ℕ) : eta ((n:ℂ)*z) = w^n * E (q^n) := by simp only [eta,eta_q,E,q,w,hp]
  have he₁ : eta z = w*E q := by simpa using he 1
  have he₂ : eta (2*z) = w^2*E (q^2) := he 2
  have he₄ : eta (4*z) = w^4*E (q^4) := he 4
  have hn : E (q^2)≠0 := by
    apply right_ne_zero_of_mul
    rw [←he₂]
    exact eta_ne_zero (scale_mem hz 2 (by decide))
  have h3 := mul_right_cancel₀ hn (show theta q*E q^2*E (q^4)^2*E (q^2)=E (q^2)^5*E (q^2) by
    linear_combination theta_three hq)
  have h4 := theta_four hq
  have hs : theta (-q) = S q := by simpa only [neg_neg] using (S_neg (-q)).symm
  rw [theta_disk,theta_disk,hq2,qparam_shift,←show q = Periodic.qParam 1 z from rfl,hs,he₁,he₂,he₄]
  constructor
  · linear_combination w^10*h3
  · linear_combination -w^2*h4

end TunnellLambda

end

section

/- Integral quaternion norm shells, rotations, and the weight on a coordinate. -/

namespace TunnellQuaternion

open Finset Quaternion


abbrev QInt := Quaternion ℤ

lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:QInt) = a^2+b^2+c^2+d^2 := Quaternion.normSq_def' _

lemma neg_mk (a b c d : ℤ) : -(⟨a,b,c,d⟩:QInt) = ⟨-a,-b,-c,-d⟩ := rfl

abbrev coordsEquiv := Quaternion.equivProd ℤ

def quatShell (N : ℕ) : Finset QInt :=
  let I := Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)

@[simp] lemma mem_quatShell {q : QInt} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N := by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a ∧ a ≤ N) ∧ (- (N:ℤ) ≤ b ∧ b ≤ N) ∧
    (- (N:ℤ) ≤ c ∧ c ≤ N) ∧ - (N:ℤ) ≤ d ∧ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> by_contra! he
    · have := mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

end TunnellQuaternion

end

section

/- Explicit splitting of the Hamilton quaternion algebra at odd primes. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {K : Type*} [Field K]

def matrixOf (a b : K) (x : Quaternion K) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + a*x.imJ + b*x.imK, x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK, x.re-a*x.imJ-b*x.imK]

def splitHom (a b : K) (hab : a^2+b^2 = -1) : Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun := matrixOf a b
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
  map_mul' x y := by
    have hb : b^2= -1-a^2 := by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring

lemma split_det (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).det = normSq x := by
  change (matrixOf a b x).det = _
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab

lemma split_trace (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).trace = 2*x.re := by
  change (matrixOf a b x).trace = _
  simp [Matrix.trace_fin_two,matrixOf]
  ring

lemma split_star (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    splitHom a b hab (star x) = (splitHom a b hab x).adjugate := by
  change matrixOf a b (star x) = (matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring

def quaternionOf (a b : K) (m : Matrix (Fin 2) (Fin 2) K) : Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩

lemma split_iso (a b : K) (hab : a^2+b^2 = -1) (htwo : (2:K) ≠ 0) :
    Function.Bijective (splitHom a b hab) := by
  have hb : b^2 = -1-a^2 := by linear_combination hab
  have left : Function.LeftInverse (quaternionOf a b) (splitHom a b hab) := by
    intro x
    change quaternionOf a b (matrixOf a b x) = x
    ext <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (quaternionOf a b) (splitHom a b hab) := by
    intro M
    change matrixOf a b (quaternionOf a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩

lemma exists_splitting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : ZMod p, a^2+b^2 = -1 ∧ (2:ZMod p) ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := (Nat.dvd_prime Nat.prime_two).mp hh
    have := (Fact.out : p.Prime).ne_one
    tauto

end TunnellQuaternion

end

section

/- Projective lines and rank-one quaternion reductions modulo an odd prime. -/

namespace TunnellQuaternion

open Matrix

variable {K : Type*} [Field K]
abbrev M2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V2 (K : Type*) := Fin 2 → K

def inLine (l : Option K) (M : M2 K) : Prop :=
  match l with
  | none => ∀ j, M 0 j = 0
  | some r => ∀ j, M 1 j = r*M 0 j

def direction (l : Option K) : V2 K := match l with
  | none => ![0,1]
  | some r => ![1,r]

def rowOf (l : Option K) (M : M2 K) : V2 K := match l with
  | none => M 1
  | some _ => M 0

lemma line_factored {l : Option K} {M : M2 K} (h : inLine l M) :
    vecMulVec (direction l) (rowOf l M) = M := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [inLine,rowOf,direction,vecMulVec]

lemma line_mul {l : Option K} {M : M2 K} (h : inLine l M) (B : M2 K) :
    inLine l (M*B) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j, M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]

lemma line_smul {l : Option K} {M : M2 K} (h : inLine l M) (t : K) :
    inLine l (t • M) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [h]
  | some r => intro j; change ∀ j, M 1 j = r*M 0 j at h; simp [h,mul_left_comm]

lemma det_line {l : Option K} {M : M2 K} (h : inLine l M) : M.det=0 := by
  cases l <;> simp_all [inLine, Matrix.det_fin_two] <;> ring

lemma line_unique (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l, inLine l M := by
  by_cases h0 : ∀ j, M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j, M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm

lemma adj_mul_zero_iff {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : inLine l A) (B : M2 K) : A.adjugate * B = 0 ↔ inLine l B := by
  by_cases hr : rowOf l A = 0
  · have := line_factored hdl
    rw [hr, Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j, B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j, A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j, B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring

lemma reversed_product_zero {A B : M2 K} (ha : A.det=0) (hb : B.det=0)
    (hab : A*B≠0) (htr : (A*B).trace=0) : B*A=0 := by
  obtain ⟨l,hl,_⟩ := line_unique A (by rintro rfl; simp at hab) ha
  obtain ⟨m,hm,_⟩ := line_unique B (by rintro rfl; simp at hab) hb
  rw [←line_factored hl,←line_factored hm] at hab htr ⊢
  let u := direction l
  let v := rowOf l A
  let x := direction m
  let y := rowOf m B
  have mul (a b c d : V2 K) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [mul_left_comm]
  rw [mul] at hab htr ⊢
  have hd : (v ⬝ᵥ x) ≠ 0 := by intro h; exact hab (by rw [show rowOf l A ⬝ᵥ direction m = 0 from h,zero_smul])
  rw [Matrix.trace_smul,Matrix.trace_vecMulVec] at htr
  have e := (mul_eq_zero.mp htr).resolve_left hd
  rw [dotProduct_comm, e,zero_smul]

end TunnellQuaternion

end

section

/- Descent of integral Hamilton quaternions inside specified right ideals modulo an odd prime. -/

namespace TunnellQuaternion

open Quaternion


def redFun (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) := ⟨q.re,q.imI,q.imJ,q.imK⟩

def red (p : ℕ) : Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun := redFun p
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [redFun]
  map_mul' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [redFun]
  map_zero' := by ext <;> simp [redFun]
  map_one' := by ext <;> simp [redFun]

lemma red_apply (p : ℕ) (x : Quaternion ℤ) : red p x = redFun p x := rfl

lemma red_star (p : ℕ) (x : Quaternion ℤ) : red p (star x) = star (red p x) := by
  change redFun p (star x) = star (redFun p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [redFun]

lemma red_norm (p : ℕ) (x : Quaternion ℤ) : ((normSq x:ℤ) : ZMod p) = normSq (red p x) := by
  rw [normSq_def',normSq_def']
  simp [red_apply,redFun]

lemma red_smul (p : ℕ) (t : ℤ) (x : Quaternion ℤ) :
    red p (t • x) = (t:ZMod p) • red p x := by
  change redFun p (t • x) = (t:ZMod p) • redFun p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [redFun,smul_eq_mul]

lemma norm_smul (t : ℤ) (x : Quaternion ℤ) : normSq (t • x) = t^2*normSq x := by
  rw [← coe_mul_eq_smul, map_mul, normSq_coe]

lemma div_iff (m : ℕ) (q : Quaternion ℤ) : red m q = 0 ↔ ∃ v : Quaternion ℤ, q = (m:ℤ) • v := by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:ZMod m)=0) : a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Quaternion (ZMod m) => q.re) h)) (hd b (congrArg (fun q : Quaternion (ZMod m) => q.imI) h))
        (hd c (congrArg (fun q : Quaternion (ZMod m) => q.imJ) h)) (hd d (congrArg (fun q : Quaternion (ZMod m) => q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [red_smul]; simp

def lift (m : ℕ) (x : Quaternion (ZMod m)) : Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩

@[simp] lemma red_lift (m : ℕ) (x : Quaternion (ZMod m)) : red m (lift m x)=x := by
  change redFun m (lift m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [redFun,lift] <;> simp

lemma norm_lift_lt {m : ℕ} [NeZero m] (hm : Odd m) (x : Quaternion (ZMod m)) :
    normSq (lift m x) < (m:ℤ)^2 := by
  have hn : 0<(m:ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : ZMod m) : 4*a.valMinAbs^2 < (m:ℤ)^2 := by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm' := hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]

lemma even_descent (x : Quaternion ℤ) (h : Even (normSq x)) :
    ∃ r : Quaternion ℤ, normSq r=2 ∧ red 2 (x*r)=0 := by
  let i : Quaternion ℤ := ⟨1,1,0,0⟩
  let j : Quaternion ℤ := ⟨1,0,1,0⟩
  let k : Quaternion ℤ := ⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0 := by rw [←red_norm]; exact h.intCast_zmod_two
  letI : DecidableEq (Quaternion (ZMod 2)) := (Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Quaternion (ZMod 2), normSq w=0 →
      w*red 2 i=0 ∨ w*red 2 j=0 ∨ w*red 2 k=0 := by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide, by simpa using h⟩
  · exact ⟨j,by decide, by simpa using h⟩
  · exact ⟨k,by decide, by simpa using h⟩

theorem find_generator {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Quaternion (ZMod p)))
    (hS : ∀ a ∈ S, ∀ b, a*b ∈ S)
    (hSc : ∀ (r : ZMod p) a, a ∈ S → r • a ∈ S)
    (hzero : ∀ a ∈ S, normSq a=0) (hne : ∃ a ∈ S, a≠0) :
    ∃ q : Quaternion ℤ, normSq q = p ∧ red p q ∈ S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two ho
  have initial : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ x : Quaternion ℤ, normSq x = (m:ℤ)*p ∧ red p x ∈ S := by
    obtain ⟨a,ha,ha0⟩ := hne
    let x := lift p a
    have hr : red p x = a := red_lift p a
    have hd : (p:ℤ) ∣ normSq x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [red_norm,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx : 0 < normSq x := (normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he => ha0 (by rw [←hr,he,map_zero])))
    have hpos : 0 < v := pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt := norm_lift_lt hodd a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m := by omega
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have preserve {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Quaternion ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S := by
    have hd0 : (d:ZMod p)≠0 := fun hh =>
      have hh' := (ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs := hS _ hxs (red p r)
    rw [←map_mul,hy,red_smul] at hs
    have := hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩ := he
    have hx2 : Even (normSq x) := by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := even_descent x hx2
    obtain ⟨y,hy⟩ := (div_iff 2 _).mp hr0
    have hnorm := congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu' : (m:ℤ)=u+u := by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd := Nat.not_even_iff_odd.mp he
    letI : NeZero m := ⟨hm0.ne'⟩
    let r := lift m (red m x)
    have hr : red m r = red m x := red_lift m _
    have hm_norm : ((normSq x:ℤ):ZMod m)=0 := by simp [hx]
    have hd : (m:ℤ) ∣ normSq r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [red_norm,hr,←red_norm]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0 : r≠0 := by
      intro hz
      have hz' : red m x=0 := by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (div_iff m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv : (m:ℤ) ∣ p := ⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b := (p:ℤ))
        nlinarith [hx]⟩
      have hdvd : m ∣ p := by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee <;> omega
    have hupos : 0 < u := pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless := norm_lift_lt hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt := lt_of_mul_lt_mul_left hless hm0'.le
    have hz : red m (x*star r)=0 := by
      rw [map_mul,red_star,hr,self_mul_star,←red_norm,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (div_iff m _).mp hz
    have hnorm := congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b := normSq y)
    linear_combination -hnorm


end TunnellQuaternion

end

section

namespace TunnellEigenlines

open Matrix

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

def vec {p : ℕ} : Option (ZMod p) → Fin 2 → ZMod p
  | none => ![0, 1]
  | some r => ![1, r]

def invariant {p : ℕ} (W : Mat p) : Option (ZMod p) → Prop
  | none => W 0 1 = 0
  | some r => W 1 0 + W 1 1 * r = r * (W 0 0 + W 0 1 * r)

instance {p : ℕ} [NeZero p] (W : Mat p) (l : Option (ZMod p)) : Decidable (invariant W l) := by
  cases l <;> unfold invariant <;> infer_instance

theorem invariant_iff {p : ℕ} (W : Mat p) (l : Option (ZMod p)) : invariant W l ↔
    ∃ k : ZMod p, W.mulVec (vec l) = k • vec l := by
  cases l with
  | none =>
    constructor
    · intro h
      refine ⟨W 1 1, ?_⟩
      ext i
      fin_cases i <;> simp_all [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    · rintro ⟨k, h⟩
      simpa [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] using congrFun h 0
  | some r =>
    constructor
    · intro h
      refine ⟨W 0 0 + W 0 1 * r, ?_⟩
      ext i
      fin_cases i <;> simp_all [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, mul_comm]
    · rintro ⟨k, h⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [vec, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] at h0 h1
      rw [← h0] at h1
      simpa [invariant, mul_comm] using h1

theorem card_invariant {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : Mat p)
    (ht : W.trace = 0) :
    ((Finset.univ.filter (invariant W)).card : ℤ) =
      if W = 0 then (p : ℤ) + 1 else 1 + quadraticChar (ZMod p) (-W.det) := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  by_cases hW : W = 0
  · subst W
    have hall : (Finset.univ.filter (invariant (0 : Mat p))) = Finset.univ := by
      ext l
      cases l <;> simp [invariant]
    simp [hall, ZMod.card]
  rw [if_neg hW]
  have hd : W 1 1 = -W 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    linear_combination ht
  have hdet : -W.det = (W 0 0)^2 + W 0 1 * W 1 0 := by
    rw [Matrix.det_fin_two, hd]
    ring
  by_cases hb : W 0 1 = 0
  · rw [hdet, hb, zero_mul, add_zero]
    by_cases ha : W 0 0 = 0
    · have hc' : W 1 0 ≠ 0 := by
        intro h
        apply hW
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
      have heq : Finset.univ.filter (invariant W) = {none} := by
        ext l
        cases l <;> simp [invariant, hb, hd, ha, hc']
      simp [heq, ha]
    · have hden := mul_ne_zero h2 ha
      set r : ZMod p := W 1 0 / (2 * W 0 0) with hr
      have hi (s : ZMod p) : invariant W (some s) ↔ s = r := by
        change W 1 0 + W 1 1*s = s*(W 0 0 + W 0 1*s) ↔ _
        rw [hd, hb, zero_mul, add_zero, hr, eq_div_iff hden]
        constructor <;> intro h <;> linear_combination -h
      have heq : Finset.univ.filter (invariant W) = {none, some r} := by
        ext l
        cases l with
        | none => simp [invariant,hb]
        | some s => simpa using hi s
      simp [heq, quadraticChar_sq_one' ha]
  · have hi (r : ZMod p) : invariant W (some r) ↔ (W 0 1*r+W 0 0)^2 = -W.det := by
      change W 1 0 + W 1 1*r = r*(W 0 0 + W 0 1*r) ↔ _
      rw [hd,hdet]
      constructor
      · intro h
        linear_combination -W 0 1*h
      · intro h
        have e : W 0 1*(W 1 0 + -W 0 0*r-r*(W 0 0 + W 0 1*r))=0 := by
          linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hb)
    have hcard : (Finset.univ.filter (invariant W)).card =
        {x : ZMod p | x^2 = -W.det}.toFinset.card := by
      apply Finset.card_nbij' (fun l => W 0 1*l.getD 0 + W 0 0)
        (fun s => some ((s-W 0 0)/W 0 1))
      · intro l hl
        cases l with
        | none => simp [invariant,hb] at hl
        | some r => simpa using (hi r).mp (Finset.mem_filter.mp hl).2
      · intro s hs
        have hs' : s^2 = -W.det := by simpa using hs
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi _).mpr ?_⟩
        have h : W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s := by field_simp; ring
        rw [h, hs']
      · intro l hl
        cases l with
        | none => simp [invariant,hb] at hl
        | some r => simp [hb]
      · intro s _
        change W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s
        field_simp
        ring
    rw [hcard, quadraticChar_card_sqrts hc, add_comm]

end TunnellEigenlines

end

section

/- Norm-prime right divisors parameterized by the projective line at an odd prime. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {p : ℕ} [Fact p.Prime]

structure Model (p : ℕ) where
  f : Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x) : (f x).det=normSq x
  trace (x) : (f x).trace=2*x.re
  bar (x) : f (star x) = (f x).adjugate
  smul (t : ZMod p) (x) : f (t • x)=t • f x

noncomputable def localModel (hp : p≠2) : Model p := Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := exists_splitting p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (splitHom a b hab) (split_iso a b hab h2),split_det a b hab,
    split_trace a b hab,split_star a b hab,fun t x => by
      change matrixOf a b (t • x) = t • matrixOf a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring⟩

variable (M : Model p)

def residue : Quaternion ℤ →+* M2 (ZMod p) := M.f.toRingHom.comp (red p)

lemma residue_zero (x : Quaternion ℤ) : residue M x = 0 ↔ red p x = 0 :=
  M.f.map_eq_zero_iff

lemma residue_star (x : Quaternion ℤ) : residue M (star x) = (residue M x).adjugate := by
  change M.f (red p (star x)) = _
  rw [red_star,M.bar]
  rfl

lemma residue_det (x : Quaternion ℤ) : (residue M x).det = (normSq x : ℤ) :=
  (M.det _).trans (red_norm p x).symm

lemma norm_prime_nonzero {x : Quaternion ℤ} (hx : normSq x = p) : residue M x ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := (div_iff p x).mp ((residue_zero M x).mp h)
  have pp := Fact.out (p:=p.Prime)
  have hh := congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq := mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1 := ⟨_,eq⟩
  have hdn : p ∣ 1 := by exact_mod_cast hd
  exact pp.not_dvd_one hdn

lemma exists_at_line (hp : p≠2) (l : Option (ZMod p)) :
    ∃ x : Quaternion ℤ, normSq x = p ∧ inLine l (residue M x) := by
  let S := {a : Quaternion (ZMod p) | inLine l (M.f a)}
  apply find_generator Fact.out hp S
  · intro a ha b; change inLine l (M.f (a*b)); rw [map_mul]; exact line_mul ha _
  · intro r a ha; change inLine l (M.f (r • a)); rw [M.smul]; exact line_smul ha _
  · intro a ha; rw [←M.det]; exact det_line ha
  · let B : M2 (ZMod p) := vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change inLine l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,direction]
    · intro h
      have := congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 1 0) this
      | some r => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 0 0) this

lemma scalar_cancel (d : ℤ) (hd : d≠0) {x y : Quaternion ℤ} (h : d • x = d • y) : x=y := by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)

lemma divide_left {q w : Quaternion ℤ} (hq : normSq q=p) {l : Option (ZMod p)}
    (hl : inLine l (residue M q)) (hw : inLine l (residue M w)) :
    ∃ x, w=q*x := by
  have hz := (adj_mul_zero_iff (norm_prime_nonzero M hq) hl (residue M w)).mpr hw
  rw [←residue_star,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (div_iff p _).mp hz
  refine ⟨x,?_⟩
  apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he := congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he

lemma same_line_iff {q w : Quaternion ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (ZMod p)} (hl : inLine l (residue M q)) :
    inLine l (residue M w) ↔ ∃ u : Quaternion ℤ, normSq u=1 ∧ w=q*u := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := divide_left M hq hl hh
    have h := hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact line_mul hl _

lemma invariant_criterion {l : Option (ZMod p)} {A : M2 (ZMod p)} (hn : A ≠ 0) (hl : inLine l A)
    (W : M2 (ZMod p)) : A.adjugate*W*A=0 ↔ TunnellEigenlines.invariant W l := by
  rw [mul_assoc,adj_mul_zero_iff hn hl]
  obtain ⟨i,hi⟩ : ∃ i, rowOf l A i ≠ 0 := by
    by_contra! hh
    have hr : rowOf l A=0 := funext hh
    have h := line_factored hl
    rw [hr,vecMulVec_zero] at h
    exact hn h.symm
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hl
    change A 1 i≠0 at hi
    change (∀ j, (W*A) 0 j=0) ↔ W 0 1=0
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,mul_zero,zero_add]
    exact ⟨fun h => (mul_eq_zero.mp (h i)).resolve_right hi,by rintro h j; simp [h]⟩
  | some a =>
    change ∀ j, A 1 j=a*A 0 j at hl
    change A 0 i≠0 at hi
    change (∀ j, (W*A) 1 j = a*(W*A) 0 j) ↔ W 1 0+W 1 1*a=a*(W 0 0+W 0 1*a)
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,←mul_assoc,←add_mul]
    exact ⟨fun h => mul_right_cancel₀ hi (by simpa [mul_assoc] using h i),
      fun h j => by rw [h,mul_assoc]⟩

end TunnellQuaternion

end

section

/- Eight integral quaternions represent each projective line at an odd prime. -/

namespace TunnellQuaternion

open Finset Quaternion

variable {p : ℕ} [Fact p.Prime] (M : Model p)

lemma unique_class {q : QInt} (hq : normSq q=p) : ∃! l, inLine l (residue M q) := by
  apply line_unique _ (norm_prime_nonzero M hq)
  rw [residue_det,hq]
  simp

noncomputable def classOf (q : QInt) : Option (ZMod p) :=
  if h : normSq q = p then (unique_class M h).exists.choose else none

lemma class_eq_iff {q : QInt} (hq : normSq q=p) (l : Option (ZMod p)) :
    classOf M q=l ↔ inLine l (residue M q) := by
  rw [classOf,dif_pos hq]
  have h := (unique_class M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h' => (unique_class M hq).unique h h'

lemma quatShell_one_card : (quatShell 1).card = 8 := by decide

lemma fiber_class_card (hp : p≠2) (l : Option (ZMod p)) :
    ((quatShell p).filter (fun q => classOf M q = l)).card = 8 := by
  classical
  obtain ⟨q,hq,hl⟩ := exists_at_line M hp l
  rw [←quatShell_one_card]
  symm
  apply card_nbij (fun u => q*u)
  · intro u hu
    have hu' := mem_quatShell.mp hu
    have hqu : normSq (q*u)=p := by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(class_eq_iff M hqu l).mpr ?_⟩
    rw [map_mul]
    exact line_mul hl _
  · intro u hu v hv h
    apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he := congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩ := mem_filter.mp hw
    have hn' := mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩ := (same_line_iff M hq hn' hl).mp ((class_eq_iff M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩

lemma card_class_mem (hp : p≠2) (L : Finset (Option (ZMod p))) :
    ((quatShell p).filter (fun q => classOf M q ∈ L)).card = 8*L.card := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter (quatShell p) L (classOf M) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [fiber_class_card M hp,mul_comm] using h.symm

end TunnellQuaternion

end

section

/- The odd-prime recurrence for the number of representations by four squares. -/

namespace TunnellQuaternion

open Finset Quaternion
open scoped Classical

noncomputable section

lemma quat_left_cancel {q u v : QInt} (hq : normSq q≠0) (h : q*u=q*v) : u=v := by
  apply scalar_cancel (normSq q) hq
  have he := congrArg (star q * ·) h
  simpa only [←mul_assoc, star_mul_self,coe_mul_eq_smul] using he

lemma count_left_factors {α : Type*} [DecidableEq α] (D : Finset α) (q : α→QInt) {d : ℕ}
    (hd : d≠0) (hq : ∀ a ∈ D, normSq (q a)=d) (n : ℕ) :
    D.card*(quatShell n).card = ∑ w ∈ quatShell (d*n),
      (D.filter (fun a => ∃ u : QInt, w=q a*u)).card := by
  classical
  let S := D ×ˢ quatShell n
  let f (a : α × QInt) := q a.1 * a.2
  have h : (S:Set _).MapsTo f (quatShell (d*n)) := by
    rintro ⟨a,u⟩ h
    obtain ⟨ha,hu⟩ := mem_product.mp h
    exact mem_quatShell.mpr (by simp [f,hq a ha,mem_quatShell.mp hu])
  rw [←card_product,card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro w hw
  apply card_nbij Prod.fst
  · rintro ⟨a,u⟩ h
    obtain ⟨hu,hf⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_product.mp hu).1,u,hf.symm⟩
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv he
    change a=b at he
    subst b
    obtain ⟨hau,hw'⟩ := mem_filter.mp hu
    have ha := (mem_product.mp hau).1
    exact Prod.ext rfl (quat_left_cancel (by rw [hq a ha]; exact_mod_cast hd) (hw'.trans (mem_filter.mp hv).2.symm))
  · intro a ha
    obtain ⟨ha',u,rfl⟩ := mem_filter.mp ha
    have hw' := mem_quatShell.mp hw
    rw [map_mul,hq a ha',Nat.cast_mul] at hw'
    have hu := mul_left_cancel₀ (by exact_mod_cast hd : (d:ℤ)≠0) hw'
    exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨ha',mem_quatShell.mpr hu⟩,rfl⟩,rfl⟩

lemma quatShell_prime_card {p : ℕ} [Fact p.Prime] (hp : p≠2) : (quatShell p).card=8*(p+1) := by
  simpa using card_class_mem (localModel hp) hp univ

lemma odd_factors_card {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) (w : QInt)
    (hw : w∈quatShell (p*n)) :
    ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card =
      if red p w=0 then 8*(p+1) else 8 := by
  classical
  let M := localModel hp
  have hdet : (residue M w).det=0 := by
    rw [residue_det,mem_quatShell.mp hw]
    simp
  split_ifs with h
  · have hw0 := (residue_zero M w).mpr h
    have hall : ∀ q ∈ quatShell p, ∃ u : QInt, w=q*u := by
      intro q hq
      have hqn := mem_quatShell.mp hq
      apply divide_left M hqn ((class_eq_iff M hqn _).mp rfl)
      rw [hw0]
      cases classOf M q <;> simp [inLine]
    simpa [filter_eq_self.mpr hall] using quatShell_prime_card hp
  · obtain ⟨l,hl,hu⟩ := line_unique _ (fun he => h ((residue_zero M w).mp he)) hdet
    rw [←fiber_class_card M hp l]
    congr 1
    apply filter_congr
    intro q hq
    have hqn := mem_quatShell.mp hq
    constructor
    · rintro ⟨u,rfl⟩
      apply hu
      rw [map_mul]
      exact line_mul ((class_eq_iff M hqn _).mp rfl) _
    · intro hq'
      exact divide_left M hqn ((class_eq_iff M hqn l).mp hq') hl

lemma imprimitive_quat_card {p : ℕ} (hp : p≠0) (n : ℕ) :
    ((quatShell (p*n)).filter (fun w => red p w=0)).card =
      if p∣n then (quatShell (n/p)).card else 0 := by
  classical
  split_ifs with h
  · symm
    apply card_nbij (fun u => (p:ℤ) • u)
    · intro u hu
      apply mem_filter.mpr ⟨mem_quatShell.mpr ?_,by rw [red_smul]; simp⟩
      rw [norm_smul,mem_quatShell.mp hu,pow_two,mul_assoc,←Nat.cast_mul, Nat.mul_div_cancel' h]
      simp
    · intro u _ v _ huv
      exact scalar_cancel p (by exact_mod_cast hp) huv
    · intro w hw
      obtain ⟨hn,hred⟩ := mem_filter.mp hw
      obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
      refine ⟨u, mem_quatShell.mpr ?_,rfl⟩
      have hh := mem_quatShell.mp hn
      rw [norm_smul,Nat.cast_mul,←Nat.mul_div_cancel' h] at hh
      simp only [Nat.cast_mul] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp : (p:ℤ)≠0))
      simpa [pow_two,mul_assoc] using hh
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn,hred⟩ := mem_filter.mp hw
    obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
    have hh := mem_quatShell.mp hn
    rw [norm_smul,pow_two,mul_assoc,Nat.cast_mul] at hh
    have e := mul_left_cancel₀ (by exact_mod_cast hp : (p:ℤ)≠0) hh
    exact h (by exact_mod_cast (show (p:ℤ)∣(n:ℤ) from ⟨_, e.symm⟩))

theorem quatShell_odd_recurrence {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) :
    (p+1)*(quatShell n).card = (quatShell (p*n)).card +
      (if p∣n then p*(quatShell (n/p)).card else 0) := by
  classical
  have h := count_left_factors (quatShell p) id (Fact.out:p.Prime).ne_zero (fun q hq => mem_quatShell.mp hq) n
  change _ = ∑ w ∈ quatShell (p*n), ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card at h
  rw [sum_congr rfl (odd_factors_card hp n),quatShell_prime_card hp] at h
  have split (w : QInt) : (if red p w=0 then 8*(p+1) else 8) = 8 + (if red p w=0 then 8*p else 0) := by
    split_ifs <;> omega
  simp_rw [split] at h
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,imprimitive_quat_card (Fact.out:p.Prime).ne_zero] at h
  simp only [nsmul_eq_mul] at h
  split_ifs at h ⊢ <;> nlinarith

end
end TunnellQuaternion

end

section

/- The dyadic recurrence for four squares, by counting the three norm-two left factors. -/

namespace TunnellQuaternion

open Finset Quaternion

def dyadic (i : Fin 3) : QInt := ![⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩] i

lemma norm_dyadic (i : Fin 3) : normSq (dyadic i)=2 := by fin_cases i <;> decide

lemma dyadic_dvd_iff (i : Fin 3) (w : QInt) :
    (∃ u : QInt, w=dyadic i*u) ↔ red 2 (star (dyadic i)*w)=0 := by
  rw [div_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,by rw [←mul_assoc,star_mul_self,norm_dyadic,coe_mul_eq_smul]; rfl⟩
  · rintro ⟨u,hu⟩
    refine ⟨u,scalar_cancel 2 (by decide) ?_⟩
    have hh := congrArg (dyadic i * ·) hu
    simpa only [←mul_assoc,self_mul_star,norm_dyadic,coe_mul_eq_smul,Algebra.mul_smul_comm, Nat.cast_ofNat] using hh

def reduceFour (w : Quaternion (ZMod 4)) : Quaternion (ZMod 2) :=
  let f := ZMod.castHom (by decide : 2∣4) (ZMod 2)
  ⟨f w.re,f w.imI,f w.imJ,f w.imK⟩

lemma reduceFour_red (w : QInt) : reduceFour (red 4 w)=red 2 w := by
  change reduceFour (redFun 4 w)=redFun 2 w
  apply QuaternionAlgebra.ext <;> simp [reduceFour,redFun]

instance finiteQuatDecEq {n : ℕ} : DecidableEq (Quaternion (ZMod n)) :=
  (Quaternion.equivProd _).decidableEq

def dyadicCount (w : Quaternion (ZMod 4)) : ℕ :=
  (univ.filter (fun i : Fin 3 => red 2 (star (dyadic i))*reduceFour w=0)).card

lemma dyadic_table (w : Quaternion (ZMod 4)) :
    (normSq w=0 → dyadicCount w=3) ∧ (normSq w=2 → dyadicCount w=1) := by
  obtain ⟨a,b,c,d⟩ := w
  revert a b c d
  decide

open scoped Classical in
theorem quatShell_two_recurrence (n : ℕ) :
    (quatShell (2*n)).card = if Even n then (quatShell n).card else 3*(quatShell n).card := by
  classical
  have h := count_left_factors (univ : Finset (Fin 3)) dyadic (d:=2) (by decide)
    (fun i _ => norm_dyadic i) n
  simp only [card_univ,Fintype.card_fin] at h
  have hf (w : QInt) (hw : w∈quatShell (2*n)) :
      (univ.filter (fun i : Fin 3 => ∃ u : QInt, w=dyadic i*u)).card = if Even n then 3 else 1 := by
    have hq := dyadic_table (red 4 w)
    rw [←red_norm,mem_quatShell.mp hw] at hq
    have heq : (univ.filter (fun i : Fin 3 => ∃ u : QInt, w=dyadic i*u)).card = dyadicCount (red 4 w) := by
      unfold dyadicCount
      congr 1
      apply filter_congr
      intro i _
      rw [dyadic_dvd_iff,map_mul,reduceFour_red]
    rw [heq]
    split_ifs with he
    · apply hq.1
      rcases he with ⟨t,ht⟩
      rw [ht]
      push_cast
      have hz : (4:ZMod 4)=0 := by decide
      linear_combination (t:ZMod 4)*hz
    · apply hq.2
      obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp he
      rw [ht]
      push_cast
      have hz : (4:ZMod 4)=0 := by decide
      linear_combination (t:ZMod 4)*hz
  rw [sum_congr rfl hf,sum_const] at h
  split_ifs at h ⊢ <;> simp_all <;> omega

end TunnellQuaternion

end

section

/- Jacobi's four-square theorem, obtained from the quaternion counts at every prime. -/

namespace TunnellQuaternion

open Finset Quaternion
open scoped Pointwise

def divisorWeight (d : ℕ) : ℕ := if 4∣d then 0 else d

def fourDivSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, divisorWeight d

lemma divisorWeight_mul {a b : ℕ} (h : a.Coprime b) :
    divisorWeight (a*b) = divisorWeight a*divisorWeight b := by
  have hodd : ¬(2∣a ∧ 2∣b) := by
    rintro ⟨ha,hb⟩
    have hc := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at hc
    omega
  have hd : 4∣a*b ↔ 4∣a ∨ 4∣b := by
    simp only [Nat.dvd_iff_mod_eq_zero] at hodd ⊢
    rw [Nat.mul_mod]
    have ha := Nat.mod_lt a (by decide : 0<4)
    have hb := Nat.mod_lt b (by decide : 0<4)
    interval_cases ha' : a%4 <;> interval_cases hb' : b%4 <;> omega
  unfold divisorWeight
  simp only [hd]
  split_ifs <;> simp_all

lemma fourDivSum_mul {a b : ℕ} (h : a.Coprime b) :
    fourDivSum (a*b) = fourDivSum a * fourDivSum b := by
  unfold fourDivSum
  rw [Nat.divisors_mul,Finset.mul_def,Finset.sum_image h.mul_injOn_divisors]
  calc
    _ = ∑ v ∈ a.divisors ×ˢ b.divisors, divisorWeight v.1 * divisorWeight v.2 := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨hm,hn⟩ := mem_product.mp hv
      exact divisorWeight_mul ((h.coprime_dvd_left (Nat.mem_divisors.mp hm).1).coprime_dvd_right (Nat.mem_divisors.mp hn).1)
    _ = _ := by rw [sum_product]; simp only [←mul_sum,←sum_mul]

lemma oddDivSum_pow {p : ℕ} (h : p.Prime) (hp : p≠2) (r : ℕ) :
    fourDivSum (p^r) = ∑ i ∈ range (r+1), p^i := by
  rw [fourDivSum,Nat.sum_divisors_prime_pow h]
  apply sum_congr rfl
  intro i _
  apply if_neg
  intro hd
  have he := dvd_trans (by decide : 2∣4) hd
  exact (Nat.not_even_iff_odd.mpr ((h.odd_of_ne_two hp).pow (n:=i))) (even_iff_two_dvd.mpr he)

lemma evenDivSum_pow {r : ℕ} (hr : 0<r) : fourDivSum (2^r)=3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [fourDivSum,Nat.sum_divisors_prime_pow Nat.prime_two]
  clear hr
  induction r with
  | zero => decide
  | succ r ih =>
    rw [sum_range_succ,ih]
    have hd : 4∣2^(r+2) := by rw [pow_add]; exact dvd_mul_left _ _
    simp [divisorWeight,hd]

lemma quatShell_odd_pow_mul {p : ℕ} (h : p.Prime) (hp : p≠2) (m : ℕ) (hm : ¬p∣m) (r : ℕ) :
    (quatShell (p^r*m)).card = (∑ i ∈ range (r+1),p^i) * (quatShell m).card := by
  let : Fact p.Prime := ⟨h⟩
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hh := quatShell_odd_recurrence hp m
    simpa [sum_range_succ,hm,Nat.add_comm] using hh.symm
  | more r hr hr' =>
    have hd : p∣p^(r+1)*m := by rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hdiv : p^(r+1)*m/p=p^r*m := by
      rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ h.pos]
    have hh := quatShell_odd_recurrence hp (p^(r+1)*m)
    rw [if_pos hd,hdiv,hr,hr'] at hh
    have he : p*(p^(r+1)*m)=p^(r+2)*m := by rw [pow_succ' p (r+1),mul_assoc]
    rw [he] at hh
    simp only [sum_range_succ, pow_succ] at hh ⊢
    nlinarith

lemma quatShell_two_pow_mul (m : ℕ) (hm : ¬2∣m) {r : ℕ} (hr : 0<r) :
    (quatShell (2^r*m)).card = 3*(quatShell m).card := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  clear hr
  induction r with
  | zero => simpa [even_iff_two_dvd,hm] using quatShell_two_recurrence m
  | succ r ih =>
    have he : Even (2^(r+1)*m) := even_two.pow_of_ne_zero (by omega) |>.mul_right _
    rw [pow_succ' 2 (r+1),mul_assoc,quatShell_two_recurrence,if_pos he,ih]

theorem quatShell_card_divisors {n : ℕ} (hn : n≠0) :
    (quatShell n).card = 8 * ∑ d ∈ n.divisors with ¬4∣d, d := by
  suffices h : ∀ m : ℕ, m≠0 → (quatShell m).card = 8*fourDivSum m by
    rw [h n hn,fourDivSum,sum_filter]
    simp [divisorWeight]
  apply Nat.recOnPrimePow
  · simp
  · intro _
    simpa [fourDivSum,divisorWeight] using quatShell_one_card
  · intro m p r h hm hr ih hne
    have hm0 : m≠0 := by rintro rfl; simp at hm
    rw [fourDivSum_mul ((h.coprime_iff_not_dvd.mpr hm).pow_left r)]
    by_cases hp : p=2
    · subst p
      rw [quatShell_two_pow_mul m hm hr,evenDivSum_pow hr,ih hm0]
      ring
    · rw [quatShell_odd_pow_mul h hp m hm r,oddDivSum_pow h hp r,ih hm0]
      ring

end TunnellQuaternion

end

section

/- The fourth power of the Jacobi theta series as a difference of two weight-two Eisenstein series. -/

namespace TunnellQuaternion

open Finset Quaternion Complex Real
open scoped ArithmeticFunction.sigma

noncomputable section

def qHalf (τ : ℂ) : ℂ := Complex.exp (π*I*τ)

def quatShellEquiv : (Σ n : ℕ, ↥(quatShell n)) ≃ QInt where
  toFun v := v.2.val
  invFun w := ⟨(normSq w).toNat,w,mem_quatShell.mpr (Int.toNat_of_nonneg (normSq_nonneg (a:=w))).symm⟩
  left_inv := by
    rintro ⟨n,w,hw⟩
    obtain rfl : n=(normSq w).toNat := by rw [mem_quatShell.mp hw]; simp
    rfl
  right_inv _ := rfl

private lemma hasSum_mul_prod {α β : Type*} {f : α→ℂ} {g : β→ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) : HasSum (fun v : α×β => f v.1*g v.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma theta_four_shell (τ : UpperHalfPlane) : HasSum (fun n : ℕ => ((quatShell n).card:ℂ)*(qHalf τ)^n)
    (jacobiTheta (τ:ℂ)^4) := by
  classical
  let g (k : ℤ) := Complex.exp (π*I*(k:ℂ)^2*(τ:ℂ))
  have hθ : HasSum g (jacobiTheta (τ:ℂ)) := by
    have h := hasSum_jacobiTheta₂_term 0 τ.im_pos
    simpa [g,jacobiTheta₂_term,←jacobiTheta_eq_jacobiTheta₂] using h
  have h2 := hasSum_mul_prod hθ hθ
  have h3 := hasSum_mul_prod hθ h2
  have h4 := hasSum_mul_prod hθ h3
  let F (q : QInt) := g q.re*(g q.imI*(g q.imJ*g q.imK))
  have hq : HasSum F (jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ))) :=
    coordsEquiv.hasSum_iff.mpr h4
  have hs : HasSum (F ∘ quatShellEquiv) (jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ))) := quatShellEquiv.hasSum_iff.mpr hq
  rw [show jacobiTheta (τ:ℂ)^4=jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ)) by ring]
  apply hs.sigma
  intro n
  have hc (v : ↥(quatShell n)) :
      (g v.val.re * (g v.val.imI * (g v.val.imJ*g v.val.imK))) = qHalf τ^n := by
    have hv := mem_quatShell.mp v.property
    rw [normSq_def'] at hv
    have hv' : (v.val.re:ℂ)^2+(v.val.imI:ℂ)^2+(v.val.imJ:ℂ)^2+(v.val.imK:ℂ)^2=(n:ℂ) := by exact_mod_cast hv
    simp only [g,qHalf,←Complex.exp_add,←Complex.exp_nat_mul]
    congr 1
    linear_combination (π:ℂ)*I*(τ:ℂ)*hv'
  change HasSum (fun v : ↥(quatShell n) => g v.val.re*(g v.val.imI*(g v.val.imJ*g v.val.imK))) _
  simp_rw [hc]
  simpa using hasSum_fintype (fun _ : ↥(quatShell n) => qHalf τ^n)

lemma fourDivSum_split {n : ℕ} (hn : n≠0) :
    fourDivSum n + (if 4∣n then 4*σ 1 (n/4) else 0) = σ 1 n := by
  classical
  simp only [ArithmeticFunction.sigma_one_apply]
  have first : fourDivSum n = ∑ d ∈ n.divisors with ¬4∣d, d := by
    simp [fourDivSum,sum_filter,divisorWeight]
  have second : (∑ d ∈ n.divisors with 4∣d, d) = if 4∣n then 4*∑ d ∈ (n/4).divisors, d else 0 := by
    split_ifs with h
    · rw [mul_sum]
      symm
      apply sum_nbij' (fun d => 4*d) (fun t => t/4)
      · intro d hd
        apply mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
        rw [←Nat.mul_div_cancel' h]
        exact Nat.mul_dvd_mul_left 4 (Nat.mem_divisors.mp hd).1
      · intro t ht
        obtain ⟨htn,hd⟩ := mem_filter.mp ht
        obtain ⟨s,rfl⟩ := hd
        obtain ⟨u,rfl⟩ := (Nat.mem_divisors.mp htn).1
        simp only [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<4), Nat.mem_divisors]
        exact ⟨dvd_mul_right _ _,by intro hz; simp_all⟩
      · intro _ _; simp
      · intro t ht; exact Nat.mul_div_cancel' (mem_filter.mp ht).2
      · intro _ _; rfl
    · apply sum_eq_zero
      intro d hd
      exact (h (dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)).elim
  rw [first,←second,add_comm,sum_filter_add_sum_filter_not]

def eCoeff (n : ℕ) : ℂ := if n=0 then 1 else -24*(σ 1 n:ℂ)

def sieve (d : ℕ) (f : ℕ→ℂ) (n : ℕ) : ℂ := if d∣n then f (n/d) else 0

lemma dilated_hasSum {q z : ℂ} {c : ℕ → ℂ} {d : ℕ} (hd : 0<d)
    (h : HasSum (fun n => c n*(q^d)^n) z) :
    HasSum (fun n => sieve d c n*q^n) z := by
  let g (n : ℕ) := d*n
  have hi : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (hi.hasSum_iff (fun n hn => ?_)).mp
  · simpa [Function.comp_def,g,sieve,Nat.mul_div_cancel_left _ hd,pow_mul] using h
  · have hne : ¬d∣n := fun ⟨a,ha⟩ => hn ⟨a,ha.symm⟩
    simp [sieve,hne]

lemma theta_four_coeff (n : ℕ) : 3*((quatShell n).card:ℂ) = 4*sieve 4 eCoeff n - eCoeff n := by
  by_cases hn : n=0
  · subst n
    have h : (quatShell 0).card=1 := by decide
    norm_num [h,sieve,eCoeff]
  have hs := fourDivSum_split hn
  have hc : (quatShell n).card=8*fourDivSum n := by
    rw [quatShell_card_divisors hn,fourDivSum,sum_filter]
    simp [divisorWeight]
  rw [hc]
  by_cases hd : 4∣n
  · have hn' : n/4≠0 := by obtain ⟨k,rfl⟩:=hd; simp_all
    rw [if_pos hd] at hs
    simp only [sieve,hd,if_true,eCoeff,if_neg hn',if_neg hn,Nat.cast_mul,Nat.cast_ofNat]
    have h : (fourDivSum n:ℂ)+4*(σ 1 (n/4):ℂ)=(σ 1 n:ℂ) := by exact_mod_cast hs
    linear_combination 24*h
  · rw [if_neg hd,add_zero] at hs
    simp [sieve,hd,eCoeff,hn,hs]
    ring

/-- 3θ₃(τ)^4=4E₂(2τ)−E₂(τ/2).  The explicit points allow direct use with any dilation convention. -/
theorem theta_four_E2 (τ z t : UpperHalfPlane) (hz : (z:ℂ)=(τ:ℂ)/2) (ht : (t:ℂ)=2*(τ:ℂ)) :
    3*jacobiTheta (τ:ℂ)^4 = 4*EisensteinSeries.E2 t - EisensteinSeries.E2 z := by
  have eqz : Complex.exp (2*π*I*(z:ℂ)) = qHalf τ := by rw [hz,qHalf]; congr 1; ring
  have eqt : Complex.exp (2*π*I*(t:ℂ)) = (qHalf τ)^4 := by
    rw [ht,qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz' : HasSum (fun n => eCoeff n * (qHalf τ)^n) (EisensteinSeries.E2 z) := by
    simpa only [eqz,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 z
  have ht' : HasSum (fun n => eCoeff n * ((qHalf τ)^4)^n) (EisensteinSeries.E2 t) := by
    simpa only [eqt,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 t
  have hE := ((dilated_hasSum (by decide : 0<4) ht').mul_left 4).sub hz'
  apply ((theta_four_shell τ).mul_left 3).unique
  apply hE.congr_fun
  intro n
  linear_combination (qHalf τ)^n * theta_four_coeff n

end
end TunnellQuaternion

end

section

/- The companion weight-two Eisenstein identity for the theta series at τ+1. -/

namespace TunnellQuaternion

open Finset Quaternion Complex Real
open scoped ArithmeticFunction.sigma

lemma even_divisor_sum {n : ℕ} (hn : n≠0) : (∑ d ∈ n.divisors with 2∣d, d) =
    if 2∣n then 2*σ 1 (n/2) else 0 := by
  rw [ArithmeticFunction.sigma_one_apply]
  split_ifs with h
  · rw [mul_sum]
    symm
    apply sum_nbij' (fun d => 2*d) (fun t => t/2)
    · intro d hd
      apply mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
      rw [←Nat.mul_div_cancel' h]
      exact Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1
    · intro t ht
      obtain ⟨htn,hd⟩ := mem_filter.mp ht
      obtain ⟨s,rfl⟩ := hd
      obtain ⟨u,rfl⟩ := (Nat.mem_divisors.mp htn).1
      simp only [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mem_divisors]
      exact ⟨dvd_mul_right _ _,by intro hz; simp_all⟩
    · intro _ _; simp
    · intro t ht; exact Nat.mul_div_cancel' (mem_filter.mp ht).2
    · intro _ _; rfl
  · apply sum_eq_zero
    intro d hd
    exact (h (dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)).elim

lemma sigma_two_recurrence {n : ℕ} (hn : n≠0) : σ 1 (2*n) + (if 2∣n then 2*σ 1 (n/2) else 0) = 3*σ 1 n := by
  have hodd : (2*n).divisors.filter (fun d => ¬2∣d) = n.divisors.filter (fun d => ¬2∣d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mul_ne_zero (by decide : 2≠0) hn,hn,ne_eq,not_false_eq_true,and_true]
    constructor
    · rintro ⟨hd,he⟩
      exact ⟨(Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun h => he (even_iff_two_dvd.mp h)))).dvd_of_dvd_mul_left hd,he⟩
    · rintro ⟨hd,he⟩
      exact ⟨hd.mul_left _,he⟩
  have hsum (a : ℕ) : (∑ d ∈ a.divisors with 2∣d, d) + (∑ d ∈ a.divisors with ¬2∣d, d) = σ 1 a := by
    rw [sum_filter_add_sum_filter_not,ArithmeticFunction.sigma_one_apply]
  have hn' := mul_ne_zero (by decide : 2≠0) hn
  have ha := hsum (2*n)
  rw [even_divisor_sum hn',if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by decide : 0<2),hodd] at ha
  have hb := hsum n
  rw [even_divisor_sum hn] at hb
  omega

lemma eCoeff_even (n : ℕ) : eCoeff (2*n) + 2*sieve 2 eCoeff n = 3*eCoeff n := by
  by_cases hn : n=0
  · subst n; norm_num [sieve,eCoeff]
  have hs := sigma_two_recurrence hn
  have h2n := mul_ne_zero (by decide : 2≠0) hn
  by_cases hd : 2∣n
  · have hn' : n/2≠0 := by obtain ⟨k,rfl⟩:=hd; simp_all
    rw [if_pos hd] at hs
    simp only [sieve,hd,if_true,eCoeff,if_neg hn',if_neg hn,if_neg h2n]
    have hh : (σ 1 (2*n):ℂ)+2*(σ 1 (n/2):ℂ) =3*(σ 1 n:ℂ) := by exact_mod_cast hs
    linear_combination -24*hh
  · rw [if_neg hd,add_zero] at hs
    simp [sieve,hd,eCoeff,h2n,hn,hs]
    ring

lemma companion_coeff (n : ℕ) : 3*((quatShell n).card:ℂ)*(-1)^n =
    8*sieve 4 eCoeff n + eCoeff n - 6*sieve 2 eCoeff n := by
  rw [theta_four_coeff]
  by_cases hd : 2∣n
  · obtain ⟨r,rfl⟩ := hd
    have he : Even (2*r) := ⟨r,by omega⟩
    rw [he.neg_one_pow,mul_one]
    have h4 : sieve 4 eCoeff (2*r) = sieve 2 eCoeff r := by
      have hdiv : 4∣2*r ↔ 2∣r := by omega
      simp only [sieve, hdiv, show 2*r/4=r/2 by omega]
    have h2 : sieve 2 eCoeff (2*r)=eCoeff r := by simp [sieve]
    rw [h4,h2]
    linear_combination -2*eCoeff_even r
  · have ho := Nat.not_even_iff_odd.mp (fun h => hd (even_iff_two_dvd.mp h))
    have h4 : ¬4∣n := fun h => hd (dvd_trans (by decide : 2∣4) h)
    simp [ho.neg_one_pow,sieve,h4,hd]

/-- 3θ₄(τ)^4=8E₂(2τ)+E₂(τ/2)−6E₂(τ), where θ₄(τ)=θ₃(τ+1). -/
theorem theta_four_E2_companion (τ z t : UpperHalfPlane) (hz : (z:ℂ)=(τ:ℂ)/2) (ht : (t:ℂ)=2*(τ:ℂ)) :
    3*jacobiTheta ((τ:ℂ)+1)^4 = 8*EisensteinSeries.E2 t + EisensteinSeries.E2 z - 6*EisensteinSeries.E2 τ := by
  let τ' : UpperHalfPlane := ⟨(τ:ℂ)+1,by simpa using τ.im_pos⟩
  have hq : qHalf (τ':ℂ) = -qHalf τ := by
    change Complex.exp (π*I*((τ:ℂ)+1)) = -Complex.exp (π*I*(τ:ℂ))
    rw [mul_add,mul_one,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  have eqz : Complex.exp (2*π*I*(z:ℂ)) = qHalf τ := by rw [hz,qHalf]; congr 1; ring
  have eqt : Complex.exp (2*π*I*(t:ℂ)) = (qHalf τ)^4 := by
    rw [ht,qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eqτ : Complex.exp (2*π*I*(τ:ℂ)) = (qHalf τ)^2 := by
    rw [qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz' : HasSum (fun n => eCoeff n * (qHalf τ)^n) (EisensteinSeries.E2 z) := by
    simpa only [eqz,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 z
  have ht' : HasSum (fun n => eCoeff n * ((qHalf τ)^4)^n) (EisensteinSeries.E2 t) := by
    simpa only [eqt,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 t
  have hτ' : HasSum (fun n => eCoeff n * ((qHalf τ)^2)^n) (EisensteinSeries.E2 τ) := by
    simpa only [eqτ,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 τ
  have hE := (((dilated_hasSum (by decide : 0<4) ht').mul_left 8).add hz').sub ((dilated_hasSum (by decide : 0<2) hτ').mul_left 6)
  have hθ := (theta_four_shell τ').mul_left 3
  rw [hq] at hθ
  apply hθ.unique
  apply hE.congr_fun
  intro n
  rw [neg_pow]
  linear_combination (qHalf τ)^n * companion_coeff n

end TunnellQuaternion

end

section

/- The Fermat-quartic equation and holomorphic differential for the conductor-32 eta product. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Filter Set
open UpperHalfPlane hiding I
open scoped Real Topology

private lemma theta_constants {z : ℂ} (hz : 0<z.im) :
    jacobiTheta (4*z) = eta (4*z)^5/(eta (2*z)^2*eta (8*z)^2) ∧
    jacobiTheta (4*z+1) = eta (2*z)^2/eta (4*z) := by
  obtain ⟨h₃,h₄⟩ := theta_eta (2*z) (scale_mem hz 2 (by decide))
  rw [show 2*(2*z)=4*z by ring,show 4*(2*z)=8*z by ring] at h₃
  rw [show 2*(2*z)=4*z by ring] at h₄
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  exact ⟨(eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hc))).mpr (by simpa only [mul_assoc] using h₃),
    (eq_div_iff hb).mpr h₄⟩

private lemma derivs {z : ℂ} (hz : 0<z.im) :
    HasDerivAt U (U z*(4*Real.pi*I*jacobiTheta (4*z)^4)) z ∧
    HasDerivAt X (X z*(2*Real.pi*I*jacobiTheta (4*z+1)^4)) z := by
  let a (k : ℕ) (hk : 0<k) : ℍ := ⟨(k:ℂ)*z,scale_mem hz k hk⟩
  have hτ := TunnellQuaternion.theta_four_E2 (a 4 (by decide)) (a 2 (by decide)) (a 8 (by decide))
    (by dsimp [a]; ring) (by dsimp [a]; ring)
  have hτ' := TunnellQuaternion.theta_four_E2_companion (a 4 (by decide)) (a 2 (by decide)) (a 8 (by decide))
    (by dsimp [a]; ring) (by dsimp [a]; ring)
  change 3*jacobiTheta (4*z)^4 = 4*E2 (a 8 (by decide))-E2 (a 2 (by decide)) at hτ
  change 3*jacobiTheta (4*z+1)^4 = 8*E2 (a 8 (by decide))+E2 (a 2 (by decide))-6*E2 (a 4 (by decide)) at hτ'
  constructor
  · apply (hasDerivAt_U hz).congr_deriv
    change U z*(4*Real.pi*I/3*(4*E2 (a 8 (by decide))-E2 (a 2 (by decide)))) = _
    rw [←hτ]
    ring
  · have ha := eta_deriv hz 2 (by decide)
    have hb := eta_deriv hz 4 (by decide)
    have hc := eta_deriv hz 8 (by decide)
    norm_num only [Nat.cast_ofNat] at ha hb hc
    have hb0 : eta (4*z) ≠ 0 := eta_ne_zero (scale_mem hz 4 (by decide))
    apply (((((ha.pow 4).const_mul 4).mul (hc.pow 8)).div (hb.pow 12) (pow_ne_zero 12 hb0))).congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply,X]
    change _ = _*(2*Real.pi*I*jacobiTheta (4*z+1)^4)
    have h4 : jacobiTheta (4*z+1)^4 = (8*E2 (a 8 (by decide))+E2 (a 2 (by decide))-6*E2 (a 4 (by decide)))/3 := by linear_combination hτ'/3
    rw [h4]
    dsimp only [a]
    norm_num only [Nat.cast_ofNat]
    field_simp
    ring

theorem X_deriv {z : ℂ} (hz : 0<z.im) :
    HasDerivAt X (8*Real.pi*I*(eta (4*z)^2*eta (8*z)^2)*Y z^3) z := by
  apply (derivs hz).2.congr_deriv
  rw [(theta_constants hz).2]
  unfold X Y
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  field_simp
  ring

noncomputable def K (z : ℂ) := (X z^2)⁻¹-(U z)⁻¹

lemma K_deriv {z : ℂ} (hz : 0<z.im) : HasDerivAt K 0 z := by
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  have hx : X z≠0 := by simp [X,ha,hb,hc]
  have hu : U z≠0 := by simp [U,ha,hc]
  obtain ⟨hU,hX⟩ := derivs hz
  have hrel : X z^2 * jacobiTheta (4*z)^4 = U z * jacobiTheta (4*z+1)^4 := by
    rw [(theta_constants hz).1,(theta_constants hz).2]
    unfold X U
    field_simp [ha,hb,hc]
    <;> ring
  apply (((hX.pow 2).inv (pow_ne_zero 2 hx)).sub (hU.inv hu)).congr_deriv
  simp only [Pi.pow_apply]
  calc _ = 4*Real.pi*I*(X z^2 *jacobiTheta (4*z)^4 - U z*jacobiTheta (4*z+1)^4)/(X z^2*U z) := by
          field_simp [hx,hu]
          <;> ring
       _ = 0 := by rw [hrel,sub_self,mul_zero,zero_div]

theorem quartic {z : ℂ} (hz : 0<z.im) : X z^2 + Y z^4 = 1 := by
  obtain ⟨c,hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0))
    (fun w hw => (K_deriv hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (K_deriv hw).deriv)
  have hconst : Tendsto (fun t : ℝ => K (I*t)) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hc _ (by change 0<(I*(t:ℂ)).im; simpa [mul_im] using (show 0<t from ht))
  have hlim : Tendsto (fun t : ℝ => K (I*t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [K] using ((X_atZero.pow 2).inv₀ (by norm_num)).sub inv_U_atZero
  have he := hc z hz
  rw [tendsto_nhds_unique hconst hlim] at he
  change (X z^2)⁻¹-(U z)⁻¹=1 at he
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc' : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  have hx : X z≠0 := by simp [X,ha,hb,hc']
  have hu : U z≠0 := by simp [U,ha,hc']
  have hs := square_ratio z hz
  field_simp [hx,hu] at he
  apply mul_left_cancel₀ hu
  linear_combination -he - hs

end TunnellLambda

end

section

namespace TunnellPeriodEnd

open TunnellCMLSeries TunnellLambda TunnellFricke

theorem exact_base : baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  apply critical_from_differential
  · intro t ht
    exact quartic (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)
  · intro t ht
    simpa only [TunnellFricke.h,show 2*(4*(Complex.I*(t:ℂ))) = 8*(Complex.I*t) by ring] using
      X_deriv (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)

theorem twist_period (n : ℕ) (hs : Squarefree n) (hn : n%8=2) (L : ℂ → ℂ)
    (he : AnalyticOnNhd ℂ L Set.univ) (hp : ∀ s : ℝ, 2<s →
      HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
        let T := (p.val:ℂ)^(-(s:ℂ))
        (1-(curveTrace n p:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) :
    ∃ r : ℚ, L 1 = (r:ℂ)*(TunnellPeriodCoates.realPeriod 1:ℂ)/(Real.sqrt n:ℂ) := by
  obtain ⟨r,hr⟩ := normalized_twists n hn hs L he hp
  rw [exact_base] at hr
  have hn0 : 0<n := by omega
  have hne : (Real.sqrt n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)).ne'
  refine ⟨r/4,(eq_div_iff hne).mpr ?_⟩
  push_cast
  linear_combination hr

end TunnellPeriodEnd

end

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

namespace CongruentEulerBridge

open WeierstrassCurve NumberField IsDedekindDomain TunnellCMLSeries TunnellGaussian
open scoped Classical

private lemma c4_two_dichotomy {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (2 : R) ∣ W.a₁ → (16 : R) ∣ W.c₄ := by
  rintro ⟨k, hk⟩
  refine ⟨(k ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + k * W.a₃), ?_⟩
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hk]
  ring

private lemma c4_not_two_dvd_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    (W : WeierstrassCurve R) (h2p : Prime (2 : R)) (ha₁ : ¬ (2 : R) ∣ W.a₁) :
    ¬ (2 : R) ∣ W.c₄ := by
  intro hc
  have hrel : W.a₁ ^ 4 = W.c₄ - 2 * (4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 24 * W.a₄ - 12 * W.a₁ * W.a₃) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have h2a4 : (2 : R) ∣ W.a₁ ^ 4 := by
    rw [hrel]
    exact dvd_sub hc (dvd_mul_right 2 _)
  exact ha₁ (h2p.dvd_of_dvd_pow h2a4)

private lemma padic_val_int {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (m : ℤ) (hm : m ≠ 0) :
    Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (m : ℚ)) =
      WithZero.exp (-(padicValInt p m : ℤ)) := by
  have hval : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (m : ℚ)) =
      v.valuation ℚ (m : ℚ) := v.valuedAdicCompletion_eq_valuation' (m : ℚ)
  rw [hval]
  have hv_ideal : v.asIdeal = Ideal.span {((p : ℤ) : 𝓞 ℚ)} := by
    have hnotu : ¬ IsUnit ((p : ℕ) : v.adicCompletionIntegers ℚ) := by
      haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      set e : v.adicCompletionIntegers ℚ ≃+*
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
      intro hu
      have hu' : IsUnit (e ((p : ℕ) : v.adicCompletionIntegers ℚ)) := hu.map e
      rw [map_natCast, ← hv] at hu'
      have hmem : (((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)]) ∈
          IsLocalRing.maximalIdeal _ := by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu'
    have hp_lt : v.intValuation ((p : ℤ) : 𝓞 ℚ) < 1 := by
      have hp_val_lt : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) < 1 := by
        have hle : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) ≤ 1 := by
          have : (algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ) =
              (((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) := by
            simp [map_natCast]
          rw [this]; exact ((p : ℕ) : v.adicCompletionIntegers ℚ).2
        refine lt_of_le_of_ne hle (fun h1 => hnotu ?_)
        have hp0 : (((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) ≠ 0 := by
          intro h0
          have : (algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ) = 0 := by simpa [map_natCast] using h0
          rw [this, map_zero] at h1; exact zero_ne_one h1
        have hinv : ((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ))⁻¹ ∈
            v.adicCompletionIntegers ℚ := by
          change Valued.v (((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ))⁻¹) ≤ 1
          rw [map_inv₀]
          have h1' : Valued.v ((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ)) = 1 := by
            simpa [map_natCast] using h1
          rw [h1', inv_one]
        exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hp0)⟩
      have hpv_eq : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) = v.valuation ℚ (p : ℚ) :=
        v.valuedAdicCompletion_eq_valuation' (p : ℚ)
      rw [hpv_eq] at hp_val_lt
      have hp' : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ ((p : ℤ) : 𝓞 ℚ) := by simp
      rw [hp', HeightOneSpectrum.valuation_of_algebraMap] at hp_val_lt
      exact hp_val_lt
    have hp0 : ((p : ℤ) : 𝓞 ℚ) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hle1 : v.intValuation ((p : ℤ) : 𝓞 ℚ) ≤ WithZero.exp (-1) := by
      rw [HeightOneSpectrum.intValuation_if_neg _ hp0] at hp_lt ⊢
      have hpos : 0 < (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {((p : ℤ) : 𝓞 ℚ)})).factors := by
        have := WithZero.exp_lt_exp.mp (show WithZero.exp (-(_ : ℤ)) < WithZero.exp 0 from hp_lt)
        omega
      exact WithZero.exp_le_exp.mpr (by omega)
    have hdvd : v.asIdeal ∣ Ideal.span {((p : ℤ) : 𝓞 ℚ)} := by
      have := (HeightOneSpectrum.intValuation_le_pow_iff_dvd v ((p : ℤ) : 𝓞 ℚ) 1).mp (by simpa using hle1)
      simpa using this
    have hle : Ideal.span {((p : ℤ) : 𝓞 ℚ)} ≤ v.asIdeal := Ideal.le_of_dvd hdvd
    refine le_antisymm ?_ hle
    intro x hx
    rw [Ideal.mem_span_singleton]
    set nx : ℤ := Rat.ringOfIntegersEquiv x
    have hnx : ((nx : ℤ) : 𝓞 ℚ) = x := by
      have := Rat.ringOfIntegersEquiv.symm_apply_apply x
      simpa [nx] using this
    by_cases hd : (p : ℤ) ∣ nx
    · obtain ⟨q, hq⟩ := hd
      refine ⟨(q : 𝓞 ℚ), ?_⟩
      rw [← hnx, hq]; push_cast; rfl
    · exfalso
      have hcop : IsCoprime (p : ℤ) nx :=
        ((Nat.prime_iff_prime_int.mp Fact.out).irreducible.coprime_iff_not_dvd).mpr hd
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 ℚ) * ((p : ℤ) : 𝓞 ℚ) + (b : 𝓞 ℚ) * x) = 1 := by
        rw [← hnx]; exact_mod_cast hab
      have hmem1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← h1]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (hle (Ideal.subset_span rfl)))
          (v.asIdeal.mul_mem_left _ hx)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)
  have hm' : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [hm', HeightOneSpectrum.valuation_of_algebraMap]
  have hm0 : (m : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hm
  rw [HeightOneSpectrum.intValuation_if_neg _ hm0]
  have hle_iff : ∀ k : ℕ, v.asIdeal ^ k ∣ Ideal.span {(m : 𝓞 ℚ)} ↔ (p : ℤ) ^ k ∣ m := by
    intro k
    rw [hv_ideal, Ideal.span_singleton_pow, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      have hq' : (m : ℚ) = (p : ℚ) ^ k * (q : ℚ) := by
        have := congrArg (algebraMap (𝓞 ℚ) ℚ) hq
        simpa using this
      refine ⟨Rat.ringOfIntegersEquiv q, ?_⟩
      have hqr : (q : ℚ) = (Rat.ringOfIntegersEquiv q : ℚ) := by
        simp [Rat.ringOfIntegersEquiv_apply_coe]
      rw [hqr] at hq'
      exact_mod_cast hq'
    · rintro ⟨r, hr⟩
      refine ⟨(r : 𝓞 ℚ), ?_⟩
      exact_mod_cast hr
  have hcount : ∀ k : ℕ, k ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors ↔
      (p : ℤ) ^ k ∣ m := by
    intro k
    rw [← hle_iff k, ← HeightOneSpectrum.intValuation_le_pow_iff_dvd,
      HeightOneSpectrum.intValuation_if_neg _ hm0, WithZero.exp_le_exp]
    omega
  have hpv : ∀ k : ℕ, k ≤ padicValInt p m ↔ (p : ℤ) ^ k ∣ m := fun k => by
    rw [padicValInt, ← Nat.cast_pow, Int.ofNat_dvd_left]
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hm)).symm
  have heq : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors =
      padicValInt p m :=
    le_antisymm ((hpv _).mpr ((hcount _).mp le_rfl)) ((hcount _).mpr ((hpv _).mp le_rfl))
  rw [heq]

private lemma congruent_localPolynomial_bad (n : ℕ) (hs : Squarefree n)
    (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
    (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p)
    (hbad : p ∣ 2 * n) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  intro E
  haveI : Fact p.Prime := ⟨hp⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK := E.baseChange K
  let W' := WK.minimal R
  have hn0 : n ≠ 0 := hs.ne_zero
  have hE_c4 : E.c₄ = (48 * (n : ℤ) ^ 2 : ℤ) := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; push_cast; ring
  have hE_Δ : E.Δ = (64 * (n : ℤ) ^ 6 : ℤ) := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; push_cast; ring
  have hE_rel : E.c₄ ^ 3 = (1728 : ℚ) * E.Δ := by rw [hE_c4, hE_Δ]; push_cast; ring
  have hWK_rel : WK.c₄ ^ 3 = (1728 : K) * WK.Δ := by
    have := congrArg (algebraMap ℚ K) hE_rel
    simpa [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_mul, map_pow, map_ofNat] using this
  let C : WeierstrassCurve.VariableChange K := (WK.exists_isMinimal R).choose
  have hC : C • WK = W' := rfl
  have hW'_rel : W'.c₄ ^ 3 = (1728 : K) * W'.Δ := by
    rw [← hC, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
      Units.val_inv_eq_inv_val]
    calc ((C.u : K)⁻¹ ^ 4 * WK.c₄) ^ 3 = (C.u : K)⁻¹ ^ 12 * WK.c₄ ^ 3 := by ring
      _ = (C.u : K)⁻¹ ^ 12 * ((1728 : K) * WK.Δ) := by rw [hWK_rel]
      _ = (1728 : K) * ((C.u : K)⁻¹ ^ 12 * WK.Δ) := by ring
  -- 1. Never multiplicative reduction: `c₄^3 = 1728 * Δ`.
  have hnot_mult : ¬ W'.HasMultiplicativeReduction R := by
    intro hm
    have hΔlt : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ < 1 :=
      hm.badReduction
    have hc4eq : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.c₄ = 1 :=
      hm.multiplicativeReduction
    have h1728 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (1728 : K) ≤ 1 := by
      have : (1728 : K) = algebraMap R K (1728 : R) := (map_ofNat (algebraMap R K) 1728).symm
      rw [this]
      exact HeightOneSpectrum.valuation_le_one (R := R) (K := K) _ _
    have hpow := congrArg (HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)) hW'_rel
    rw [map_pow, map_mul, hc4eq, one_pow] at hpow
    have hlt : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (1728 : K) *
        HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ < 1 :=
      lt_of_le_of_lt (mul_le_mul' h1728 le_rfl) (by simpa using hΔlt)
    exact lt_irrefl 1 (hpow.symm ▸ hlt)
  -- 2. Never good reduction!
  have hnot_good : ¬ W'.HasGoodReduction R := by
    intro hg
    have hΔ1 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ = 1 :=
      hg.goodReduction
    have hW'Δ_ne0 : W'.Δ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hΔ1; exact zero_ne_one hΔ1
    have hW'Δ_unit : ∃ u : Rˣ, algebraMap R K u = W'.Δ :=
      (OMABridge.val_eq_one_iff_exists_unit (R := R) W'.Δ).mp hΔ1
    obtain ⟨uΔ, huΔ⟩ := hW'Δ_unit
    have hW'Δ_val : Valued.v W'.Δ = 1 := by
      have h1 : Valued.v W'.Δ ≤ 1 := by rw [← huΔ]; exact (uΔ : R).2
      have h2 : Valued.v (W'.Δ)⁻¹ ≤ 1 := by
        have hinv : (W'.Δ)⁻¹ = (((uΔ⁻¹ : Rˣ) : R) : K) := by
          apply mul_right_cancel₀ hW'Δ_ne0
          rw [inv_mul_cancel₀ hW'Δ_ne0, ← huΔ]
          symm
          change (((uΔ⁻¹ : Rˣ) : R) : K) * ((uΔ : R) : K) = 1
          rw [← MulMemClass.coe_mul, Units.inv_mul]
          rfl
        rw [hinv]; exact ((uΔ⁻¹ : Rˣ) : R).2
      have hne0 : Valued.v W'.Δ ≠ 0 := by simp [hW'Δ_ne0]
      rw [map_inv₀] at h2
      exact le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.mpr hne0)] at h2)
    have hΔ_eq : WK.Δ = (C.u : K) ^ 12 * W'.Δ := by
      rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Units.ne_zero C.u), one_pow, one_mul]
    have hval_WK : Valued.v WK.Δ = WithZero.exp (-(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ)) := by
      have h1 : WK.Δ = (algebraMap ℚ K) ((64 * (n : ℤ) ^ 6 : ℤ) : ℚ) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hE_Δ]
      rw [h1]
      exact padic_val_int v hv (64 * (n : ℤ) ^ 6) (by positivity)
    have hval_u12 : Valued.v ((C.u : K) ^ 12) = WithZero.exp (-(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ)) := by
      rw [← hval_WK, hΔ_eq, map_mul, hW'Δ_val, mul_one]
    have hcu0 : Valued.v (C.u : K) ≠ 0 := by simp [Units.ne_zero]
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hcu0
    have hk' : Valued.v (C.u : K) = WithZero.exp (Multiplicative.toAdd k) := by
      simpa [WithZero.exp] using hk.symm
    rw [map_pow, hk', ← WithZero.exp_nsmul, WithZero.exp_inj] at hval_u12
    have h12dvd : 12 ∣ padicValInt p (64 * (n : ℤ) ^ 6) := by
      have : (12 : ℤ) * Multiplicative.toAdd k = -(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ) := by
        simpa [zsmul_eq_mul] using hval_u12
      omega
    have hpn_val : padicValNat p n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2dvd : p ^ 2 ∣ n := (padicValNat_dvd_iff_le hn0).mpr hgt
      exact hp.not_isUnit (hs p (by rwa [sq] at h2dvd))
    have hp64 : padicValInt p (64 * (n : ℤ) ^ 6) = padicValNat p 64 + 6 * padicValNat p n := by
      have h1 : (64 * (n : ℤ) ^ 6) = ((64 * n ^ 6 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
        padicValNat.pow]
    by_cases hp2 : p = 2
    · subst hp2
      have h64 : padicValNat 2 64 = 6 := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, padicValNat.prime_pow]
      rw [hp64, h64] at h12dvd
      have hn2 : padicValNat 2 n = 1 := by omega
      have hk1 : Multiplicative.toAdd k = -1 := by
        rw [hp64, h64, hn2] at hval_u12
        have : (12 : ℤ) * Multiplicative.toAdd k = -12 := by simpa [zsmul_eq_mul] using hval_u12
        omega
      have hval_c4 : Valued.v W'.c₄ = WithZero.exp (-2) := by
        have hc4_WK : Valued.v WK.c₄ = WithZero.exp (-(padicValInt 2 (48 * (n : ℤ) ^ 2) : ℤ)) := by
          have h1 : WK.c₄ = (algebraMap ℚ K) ((48 * (n : ℤ) ^ 2 : ℤ) : ℚ) := by
            simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, hE_c4]
          rw [h1]
          exact padic_val_int v hv (48 * (n : ℤ) ^ 2) (by positivity)
        have h48 : padicValInt 2 (48 * (n : ℤ) ^ 2) = 6 := by
          have h1 : (48 * (n : ℤ) ^ 2) = ((48 * n ^ 2 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
            padicValNat.pow, hn2]
          have : padicValNat 2 48 = 4 := by
            rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, padicValNat.mul (by positivity) (by positivity),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
          omega
        rw [← hC, WeierstrassCurve.variableChange_c₄, map_mul, map_pow,
          Units.val_inv_eq_inv_val, map_inv₀, hk', hk1, hc4_WK, h48]
        simp only [← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        norm_num
      let W0 : WeierstrassCurve R := WeierstrassCurve.integralModel R W'
      have hW0_c4 : (W0.c₄ : K) = W'.c₄ := by
        have h := congrArg WeierstrassCurve.c₄ (WeierstrassCurve.baseChange_integralModel_eq R W')
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] at h
        exact h
      have h2_val : Valued.v ((2 : R) : K) = WithZero.exp (-1) := by
        have h := padic_val_int v hv 2 (by decide)
        have hp2 : padicValInt 2 2 = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, padicValInt.of_nat]
          exact padicValNat.self (by decide)
        rw [hp2] at h
        simpa [show ((2 : R) : K) = (2 : K) by rfl] using h
      have h2_irred : Prime (2 : R) := by
        have h2nu : ¬ IsUnit (2 : R) := by
          intro hu
          obtain ⟨u, hu'⟩ := hu
          have hinv : Valued.v (((u⁻¹ : Rˣ) : R) : K) ≤ 1 := ((u⁻¹ : Rˣ) : R).2
          have hm : Valued.v (((u⁻¹ : Rˣ) : R) : K) * Valued.v ((2 : R) : K) = 1 := by
            rw [← map_mul, ← MulMemClass.coe_mul, ← hu', Units.inv_mul]
            simp
          have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := by
            calc (1 : WithZero (Multiplicative ℤ))
                = Valued.v (((u⁻¹ : Rˣ) : R) : K) * Valued.v ((2 : R) : K) := hm.symm
              _ ≤ 1 * WithZero.exp (-1) := mul_le_mul' hinv (le_of_eq h2_val)
              _ = WithZero.exp (-1) := one_mul _
          have : (0 : ℤ) ≤ -1 := WithZero.exp_le_exp.mp h1
          omega
        rw [← irreducible_iff_prime]
        refine ⟨h2nu, fun a b hab => ?_⟩
        have hvab := congrArg (fun r : R => Valued.v (r : K)) hab
        rw [MulMemClass.coe_mul, map_mul, h2_val] at hvab
        have ha_le : Valued.v (a : K) ≤ 1 := a.2
        have hb_le : Valued.v (b : K) ≤ 1 := b.2
        by_contra hne
        push Not at hne
        have ha_lt : Valued.v (a : K) < 1 := lt_of_le_of_ne ha_le (fun h1 => hne.1 (by
          have ha0 : (a : K) ≠ 0 := fun h0 => by simp [h0] at h1
          have hinv : (a : K)⁻¹ ∈ R := by
            change Valued.v (a : K)⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
          exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩))
        have hb_lt : Valued.v (b : K) < 1 := lt_of_le_of_ne hb_le (fun h1 => hne.2 (by
          have hb0 : (b : K) ≠ 0 := fun h0 => by simp [h0] at h1
          have hinv : (b : K)⁻¹ ∈ R := by
            change Valued.v (b : K)⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
          exact isUnit_iff_exists_inv.mpr ⟨⟨(b : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩))
        have ha_le1 : Valued.v (a : K) ≤ WithZero.exp (-1) := by
          rcases eq_or_ne (Valued.v (a : K)) 0 with h0 | h0
          · rw [h0]; exact zero_le
          · obtain ⟨ja, hja⟩ := WithZero.ne_zero_iff_exists.mp h0
            have hja' : Valued.v (a : K) = WithZero.exp (Multiplicative.toAdd ja) := by
              simpa [WithZero.exp] using hja.symm
            rw [hja'] at ha_lt ⊢
            have : Multiplicative.toAdd ja < 0 := WithZero.exp_lt_exp.mp ha_lt
            exact WithZero.exp_le_exp.mpr (by omega)
        have hb_le1 : Valued.v (b : K) ≤ WithZero.exp (-1) := by
          rcases eq_or_ne (Valued.v (b : K)) 0 with h0 | h0
          · rw [h0]; exact zero_le
          · obtain ⟨jb, hjb⟩ := WithZero.ne_zero_iff_exists.mp h0
            have hjb' : Valued.v (b : K) = WithZero.exp (Multiplicative.toAdd jb) := by
              simpa [WithZero.exp] using hjb.symm
            rw [hjb'] at hb_lt ⊢
            have : Multiplicative.toAdd jb < 0 := WithZero.exp_lt_exp.mp hb_lt
            exact WithZero.exp_le_exp.mpr (by omega)
        have hmul_le : Valued.v (a : K) * Valued.v (b : K) ≤ WithZero.exp (-2) := by
          calc Valued.v (a : K) * Valued.v (b : K)
              ≤ WithZero.exp (-1) * WithZero.exp (-1) := mul_le_mul' ha_le1 hb_le1
            _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
        rw [← hvab] at hmul_le
        have : (-1 : ℤ) ≤ -2 := WithZero.exp_le_exp.mp hmul_le
        omega
      by_cases h2a1 : (2 : R) ∣ W0.a₁
      · obtain ⟨q, hq⟩ := c4_two_dichotomy W0 h2a1
        have hle4 : Valued.v W'.c₄ ≤ WithZero.exp (-4) := by
          rw [← hW0_c4, hq, MulMemClass.coe_mul, map_mul]
          have h16 : Valued.v ((16 : R) : K) = WithZero.exp (-4) := by
            have : ((16 : R) : K) = ((2 : R) : K) ^ 4 := by
              rw [show (16 : R) = 2 ^ 4 by norm_num]
              exact map_pow (algebraMap R K) 2 4
            rw [this, map_pow, h2_val, ← WithZero.exp_nsmul]; norm_num
          rw [h16]
          exact mul_le_of_le_one_right zero_le q.2
        rw [hval_c4] at hle4
        have : (-2 : ℤ) ≤ -4 := WithZero.exp_le_exp.mp hle4
        omega
      · apply c4_not_two_dvd_of_not_dvd W0 h2_irred h2a1
        have hmem : ((W0.c₄ : K) / ((2 : R) : K)) ∈ R := by
          change Valued.v ((W0.c₄ : K) / ((2 : R) : K)) ≤ 1
          rw [map_div₀, hW0_c4, hval_c4, h2_val, ← WithZero.exp_sub]
          exact WithZero.exp_le_exp.mpr (by norm_num)
        refine ⟨⟨(W0.c₄ : K) / ((2 : R) : K), hmem⟩, Subtype.ext ?_⟩
        change (W0.c₄ : K) = ((2 : R) : K) * ((W0.c₄ : K) / ((2 : R) : K))
        have h20 : ((2 : R) : K) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h2_val; exact WithZero.zero_ne_coe h2_val
        exact (mul_div_cancel₀ _ h20).symm
    · have hpn : p ∣ n := (hp.dvd_mul.mp hbad).resolve_left
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      have h64 : padicValNat p 64 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from hd))))
      have hn1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn0 hpn
      rw [hp64, h64] at h12dvd
      omega
  unfold WeierstrassCurve.localPolynomial
  change (if W'.HasGoodReduction R then _ else if W'.HasSplitMultiplicativeReduction R then _
    else if W'.HasMultiplicativeReduction R then _ else 1) = 1
  rw [if_neg hnot_good, if_neg (fun hs => hnot_mult hs.toHasMultiplicativeReduction), if_neg hnot_mult]

theorem congruent_LFunction_eq_gaussCoeff (n : ℕ) (hs : Squarefree n) (m : ℕ) :
    ((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m : ℂ) = gaussCoeff n m := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
  let W : WeierstrassCurve ℤ := ⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : E.Δ = 64 * (n : ℚ) ^ 6 := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hs.ne_zero)))
  let g : ArithmeticFunction ℤ :=
    ⟨fun m => twistSign n m * (mass m).re, by simp [twistSign]⟩
  have hg_cast : ∀ k, (g k : ℂ) = gaussCoeff n k := fun k => by
    simp [g, gaussCoeff]
  rw [← hg_cast m]
  congr 1
  have hmultE := OMAHecke.isMultiplicative_LFunction E
  have hmultg : g.IsMultiplicative := by
    refine ⟨by simp [g, twistSign_one, mass_one], fun {a b} hab => ?_⟩
    change twistSign n (a * b) * (mass (a * b)).re =
      (twistSign n a * (mass a).re) * (twistSign n b * (mass b).re)
    rw [twistSign_mul, coefficient_mul hab]
    ring
  have key : E.LFunction = g := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmultE _ hmultg]
    intro p k hp
    haveI : Fact p.Prime := ⟨hp⟩
    let P : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
    have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by
      dsimp only [v]; rw [Equiv.apply_symm_apply]
    by_cases hbad : p ∣ 2 * n
    · rcases k with _ | j
      · rw [pow_zero, hmultE.map_one, hmultg.map_one]
      · have hpoly := congruent_localPolynomial_bad n hs v hp hv' hbad
        have hL := OMABridge.LFunction_prime_pow E P (j + 1)
        have hps : (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) = 1 := by
          unfold WeierstrassCurve.localPowerSeries
          rw [hpoly, Polynomial.coe_one]
          have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
          rwa [one_mul] at h1
        rw [hL]
        change PowerSeries.coeff (j + 1) ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
          (v.adicCompletionIntegers ℚ)) = g (p ^ (j + 1))
        rw [hps, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]
        change 0 = twistSign n (p ^ (j + 1)) * (mass (p ^ (j + 1))).re
        rw [twistSign_pow, twistSign_bad n P hbad, zero_pow (Nat.succ_ne_zero j), zero_mul]
    · have hp2 : p ≠ 2 := fun h => hbad (h ▸ dvd_mul_right _ _)
      have hpn : ¬ p ∣ n := fun h => hbad (dvd_mul_of_dvd_right h 2)
      have hW_Δ : W.Δ = 64 * (n : ℤ) ^ 6 := by
        simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      have hndvdΔ : ¬ (p : ℤ) ∣ W.Δ := by
        rw [hW_Δ]
        intro hd
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd hd with hd | hd
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by exact_mod_cast hd)))
        · exact hpn (by exact_mod_cast hpZ.dvd_of_dvd_pow hd)
      have hEW : (1 : WeierstrassCurve.VariableChange ℚ) • E = W.map (Int.castRingHom ℚ) := by
        rw [one_smul]; ext <;> simp [E, W]
      have hbr := OMAAE.bridge E W 1 hEW p hp hndvdΔ
      -- Match `p + 1 - Nat.card (W mod p)` with `curveTrace n P`
      have htrace : E.LFunction p = curveTrace n P := by
        rw [hbr.1]
        let Wp := W.map (Int.castRingHom (ZMod p))
        have hWp_ell : Wp.IsElliptic := by
          rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, eq_intCast]
          exact isUnit_iff_ne_zero.mpr (fun h0 => hndvdΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
        let eqv : Wp.toAffine.Point ≃ Option {xy : ZMod p × ZMod p //
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p) ^ 2 * xy.1} :=
          { toFun := fun Q => match Q with
              | .zero => none
              | .some x y h => some ⟨(x, y), by
                  have he := h.1
                  rw [WeierstrassCurve.Affine.equation_iff] at he
                  simp only [Wp, W, WeierstrassCurve.toAffine, WeierstrassCurve.map_a₁,
                    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
                    WeierstrassCurve.map_a₆, map_zero, map_neg, map_pow, map_natCast] at he
                  linear_combination he⟩
            invFun := fun o => match o with
              | none => .zero
              | some ⟨(x, y), h⟩ => .some x y (by
                  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
                  simp only [Wp, W, WeierstrassCurve.toAffine, WeierstrassCurve.map_a₁,
                    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
                    WeierstrassCurve.map_a₆, map_zero, map_neg, map_pow, map_natCast]
                  refine ⟨by linear_combination h, ?_⟩
                  by_cases hy : y = 0
                  · left
                    have hx : x * (x - (n : ZMod p)) * (x + (n : ZMod p)) = 0 := by
                      linear_combination -h + hy * y
                    have h2z : (2 : ZMod p) ≠ 0 := by
                      intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                        ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
                    have hnz : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff n p).not.mpr hpn
                    rcases mul_eq_zero.mp hx with h0 | h0
                    · rcases mul_eq_zero.mp h0 with rfl | h0
                      · simp [hnz]
                      · have hxn : x = (n : ZMod p) := sub_eq_zero.mp h0
                        rw [hxn]
                        intro heq
                        exact mul_ne_zero h2z (pow_ne_zero 2 hnz) (by linear_combination -heq)
                    · have hxn : x = -(n : ZMod p) := eq_neg_of_add_eq_zero_left h0
                      rw [hxn]
                      intro heq
                      exact mul_ne_zero h2z (pow_ne_zero 2 hnz) (by linear_combination -heq)
                  · right
                    have h2z : (2 : ZMod p) ≠ 0 := by
                      intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                        ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
                    intro heq
                    exact mul_ne_zero h2z hy (by linear_combination heq))
            left_inv := fun Q => by cases Q <;> rfl
            right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
        rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
        unfold curveTrace
        change (p : ℤ) + 1 - (((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
          xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p) ^ 2 * xy.1)).card + 1 : ℕ) : ℤ) = _
        push_cast; ring
      have h1 : E.LFunction p = g p := by
        apply Int.cast_injective (α := ℂ)
        rw [htrace, hg_cast p]
        exact (gaussCoeff_prime n P hbad).symm
      induction k using Nat.twoStepInduction with
      | zero => rw [pow_zero, hmultE.map_one, hmultg.map_one]
      | one => rw [pow_one, h1]
      | more j ih0 ih1 =>
        apply Int.cast_injective (α := ℂ)
        rw [hbr.2 j, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
          ih1, ih0, h1, hg_cast, hg_cast, hg_cast, hg_cast]
        exact (gaussCoeff_rec n P hbad j).symm
  exact congrArg (fun f : ArithmeticFunction ℤ => f m) key

theorem congruent_LSeries_eq_latticeValue (n : ℕ) (hs : Squarefree n) (s : ℝ) (hs2 : 2 < s) :
    (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries (s : ℂ) = latticeValue n s := by
  have hsum := shell_expansion n s (by linarith)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
  have heq : LSeries.term (Int.cast ∘ ⇑(⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction) (s : ℂ) =
      fun m : ℕ => (twistSign n m : ℂ) * ((mass m).re : ℂ) / ((m : ℂ) ^ (s : ℂ)) := by
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [LSeries.term_zero, Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hm.ne', Function.comp_apply,
        congruent_LFunction_eq_gaussCoeff n hs m, gaussCoeff]
  unfold WeierstrassCurve.LSeries LSeries
  rw [heq]
  exact hsum.tsum_eq

end CongruentEulerBridge

namespace TunnellOddFEQ

open Complex MatrixGroups MeasureTheory Set Finset
open UpperHalfPlane hiding I
open TunnellFricke TunnellGaussian TunnellCMLSeries TunnellBaseTranslations
open TunnellTwistCharacter CongruentEulerBridge
open scoped Topology ModularForm Real

/-! ### Part 1: Modularity of `h(z) = η(z)² η(2z)²` on `Γ₀(2)` -/

lemma h_add_one (z : ℂ) : h (z + 1) = I * h z := by
  rw [present (z + 1), present z, q_T, disk_rot]
  ring

lemma h_sub_one (z : ℂ) : h (z - 1) = (-I) * h z := by
  have h1 := h_add_one (z - 1)
  rw [sub_add_cancel] at h1
  calc h (z - 1) = (-I) * (I * h (z - 1)) := by
        rw [← mul_assoc]; simp [I_sq]
    _ = (-I) * h z := by rw [← h1]

lemma h_T_int (z : ℂ) (k : ℤ) : h (z + (k : ℂ)) = I ^ k * h z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h_add_one, ih, zpow_add_one₀ I_ne_zero]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    rw [← add_sub_assoc, h_sub_one, ih, zpow_sub_one₀ I_ne_zero, inv_I]
    ring

lemma h_U_int (z : ℂ) (hz : 0 < z.im) (k : ℤ) :
    h (z / (1 - 2 * (k : ℂ) * z)) = I ^ k * (1 - 2 * (k : ℂ) * z) ^ 2 * h z := by
  have hz0 : z ≠ 0 := UpperHalfPlane.ne_zero (⟨z, hz⟩ : ℍ)
  have hW_im : 0 < (W z).im := W_mem hz
  have hWk_im : 0 < (W z + (k : ℂ)).im := by simpa using hW_im
  have hWk_ne : W z + (k : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (⟨W z + k, hWk_im⟩ : ℍ)
  have hdenom_ne : 1 - 2 * (k : ℂ) * z ≠ 0 := by
    intro hd
    apply hWk_ne
    unfold W
    field_simp [hz0]
    linear_combination -hd
  have hW_eq : W (W z + (k : ℂ)) = z / (1 - 2 * (k : ℂ) * z) := by
    unfold W
    have h2 : 2 * (-1 / (2 * z) + (k : ℂ)) = -(1 - 2 * (k : ℂ) * z) / z := by
      field_simp [hz0]; ring
    rw [h2]
    field_simp [hz0, hdenom_ne]
  rw [← hW_eq, h_fricke _ hWk_im, h_T_int _ k, h_fricke _ hz]
  unfold W
  field_simp [hz0]
  ring

private lemma I_zpow_mod_four {m n : ℤ} (h : (4 : ℤ) ∣ m - n) : I ^ m = I ^ n := by
  obtain ⟨q, hq⟩ := h
  have hm : m = n + 4 * q := by omega
  rw [hm, zpow_add₀ I_ne_zero, zpow_mul]
  have h4 : (I : ℂ) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, I_pow_four]
  rw [h4, one_zpow, mul_one]

private lemma mobius_im_pos (a b c d : ℤ) (hdet : a * d - 2 * b * c = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (2 * (c : ℂ) * z + (d : ℂ)) ≠ 0 ∧
      0 < (((a : ℂ) * z + (b : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ))).im := by
  have hden_ne : 2 * (c : ℂ) * z + (d : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [add_im, mul_im, mul_re, intCast_im, intCast_re, re_ofNat, im_ofNat,
      zero_mul, mul_zero, sub_zero, add_zero, zero_im] at him
    have hc0 : c = 0 := by
      have : (c : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    subst hc0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at h0
    have hd0 : d = 0 := by exact_mod_cast h0
    subst hd0
    omega
  refine ⟨hden_ne, ?_⟩
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq (2 * (c : ℂ) * z + (d : ℂ)) :=
    Complex.normSq_pos.mpr hden_ne
  have hnum : ((a : ℂ) * z + (b : ℂ)).im * (2 * (c : ℂ) * z + (d : ℂ)).re -
      ((a : ℂ) * z + (b : ℂ)).re * (2 * (c : ℂ) * z + (d : ℂ)).im = z.im := by
    have hdetR : (a : ℝ) * (d : ℝ) - 2 * (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    simp only [add_im, add_re, mul_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat,
      zero_mul, mul_zero, sub_zero, add_zero]
    linear_combination z.im * hdetR
  have hdiv : ((a : ℂ) * z + (b : ℂ)).im * (2 * (c : ℂ) * z + (d : ℂ)).re /
        Complex.normSq (2 * (c : ℂ) * z + (d : ℂ)) -
      ((a : ℂ) * z + (b : ℂ)).re * (2 * (c : ℂ) * z + (d : ℂ)).im /
        Complex.normSq (2 * (c : ℂ) * z + (d : ℂ)) =
      z.im / Complex.normSq (2 * (c : ℂ) * z + (d : ℂ)) := by
    rw [← sub_div, hnum]
  rw [hdiv]
  exact div_pos hz hns

theorem h_gamma0_2 (a b c d : ℤ) (hdet : a * d - 2 * b * c = 1)
    (z : ℂ) (hz : 0 < z.im) :
    h (((a : ℂ) * z + (b : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ))) =
      I ^ (b * d - a * c + 2 * b * c) * (2 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h z := by
  suffices key : ∀ N : ℕ, ∀ a b c d : ℤ, a.natAbs + c.natAbs = N →
      a * d - 2 * b * c = 1 →
      h (((a : ℂ) * z + (b : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ))) =
        I ^ (b * d - a * c + 2 * b * c) * (2 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h z by
    exact key (a.natAbs + c.natAbs) a b c d rfl hdet
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c d hN hdet
    by_cases hc : c = 0
    · subst hc
      have had : a * d = 1 := by omega
      have hcases : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using h_T_int z b
      · simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
        have harg : (-1 * z + (b : ℂ)) / (2 * 0 * z + -1) = z + ((-b : ℤ) : ℂ) := by
          push_cast; ring
        rw [harg, h_T_int z (-b)]
        have hexp : (-b : ℤ) = b * (-1) - (-1) * 0 + 2 * b * 0 := by ring
        rw [hexp]
        norm_num
    · have had_eq : a * d = 2 * (b * c) + 1 := by linarith
      have had_mod : (a * d) % 2 = 1 := by rw [had_eq]; omega
      rw [Int.mul_emod] at had_mod
      have ha_odd : a % 2 = 1 := by
        have : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases this with h0 | h1
        · rw [h0] at had_mod; omega
        · exact h1
      have hd_odd : d % 2 = 1 := by
        have : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases this with h0 | h1
        · rw [h0] at had_mod; omega
        · exact h1
      have ha_ne : a ≠ 0 := by omega
      have hden_ne : 2 * (c : ℂ) * z + (d : ℂ) ≠ 0 := (mobius_im_pos a b c d hdet hz).1
      by_cases hlt : c.natAbs < a.natAbs
      · let m : ℕ := (2 * c).natAbs
        have hm_pos : 0 < m := by dsimp [m]; omega
        let q : ℤ := a.bdiv m
        let k : ℤ := if 0 < c then q else -q
        let a' : ℤ := a - 2 * k * c
        let b' : ℤ := b - k * d
        have ha'_eq : a' = a.bmod m := by
          have hb := Int.bmod_add_bdiv a m
          dsimp only [a', k, q]
          split_ifs with hcp
          · have h2c : (2 * c : ℤ) = (m : ℤ) := by dsimp [m]; omega
            linear_combination -hb - a.bdiv m * h2c
          · have h2c : (2 * c : ℤ) = -(m : ℤ) := by dsimp [m]; omega
            linear_combination -hb + a.bdiv m * h2c
        have ha'_abs : a'.natAbs ≤ c.natAbs := by
          have hb := (Int.bmod_eq_iff (a := a) hm_pos).mp (ha'_eq.symm)
          have h2m : m = 2 * c.natAbs := by dsimp [m]; omega
          omega
        have hdet' : a' * d - 2 * b' * c = 1 := by dsimp [a', b']; linear_combination hdet
        have hlt' : a'.natAbs + c.natAbs < N := by omega
        have hih := ih (a'.natAbs + c.natAbs) hlt' a' b' c d rfl hdet'
        have hshift : ((a : ℂ) * z + (b : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ)) =
            ((a' : ℂ) * z + (b' : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ)) + (k : ℂ) := by
          apply (div_eq_iff hden_ne).mpr
          rw [add_mul, div_mul_cancel₀ _ hden_ne]
          dsimp [a', b']
          push_cast
          ring
        rw [hshift, h_T_int, hih, ← mul_assoc, ← mul_assoc, ← zpow_add₀ I_ne_zero]
        congr 2
        apply I_zpow_mod_four
        have hd4 : (4 : ℤ) ∣ 1 - d ^ 2 := by
          refine ⟨-(d / 2) * (d / 2 + 1), ?_⟩
          linear_combination -(2 * (d / 2) + 1 + d) * (by omega : d - (2 * (d / 2) + 1) = 0)
        have hcd4 : (4 : ℤ) ∣ 2 * c * (c - d) := by
          have : c % 2 = 0 ∨ c % 2 = 1 := by omega
          rcases this with hc0 | hc1
          · refine ⟨(c / 2) * (c - d), ?_⟩
            linear_combination 2 * (c - d) * (by omega : c - 2 * (c / 2) = 0)
          · refine ⟨c * ((c - d) / 2), ?_⟩
            linear_combination 2 * c * (by omega : (c - d) - 2 * ((c - d) / 2) = 0)
        have hdiff : k + (b' * d - a' * c + 2 * b' * c) - (b * d - a * c + 2 * b * c) =
            k * ((1 - d ^ 2) + 2 * c * (c - d)) := by dsimp [a', b']; ring
        rw [hdiff]
        exact dvd_mul_of_dvd_right (dvd_add hd4 hcd4) k
      · let m : ℕ := a.natAbs
        have hm_pos : 0 < m := by dsimp [m]; omega
        let q : ℤ := c.bdiv m
        let k : ℤ := if 0 < a then q else -q
        let c' : ℤ := c - k * a
        let d' : ℤ := d - 2 * k * b
        have hc'_eq : c' = c.bmod m := by
          have hb := Int.bmod_add_bdiv c m
          dsimp only [c', k, q]
          split_ifs with hap
          · have ha_s : a = (m : ℤ) := by dsimp [m]; omega
            linear_combination -hb - c.bdiv m * ha_s
          · have ha_s : a = -(m : ℤ) := by dsimp [m]; omega
            linear_combination -hb + c.bdiv m * ha_s
        have hc'_abs : c'.natAbs < a.natAbs := by
          have hb := (Int.bmod_eq_iff (a := c) hm_pos).mp (hc'_eq.symm)
          dsimp [m] at hb
          omega
        have hdet' : a * d' - 2 * b * c' = 1 := by dsimp [c', d']; linear_combination hdet
        have hlt' : a.natAbs + c'.natAbs < N := by omega
        have hih := ih (a.natAbs + c'.natAbs) hlt' a b c' d' rfl hdet'
        obtain ⟨hden'_ne, hw_im⟩ := mobius_im_pos a b c' d' hdet' hz
        let w : ℂ := ((a : ℂ) * z + (b : ℂ)) / (2 * (c' : ℂ) * z + (d' : ℂ))
        have h1w : 1 - 2 * ((-k : ℤ) : ℂ) * w =
            (2 * (c : ℂ) * z + (d : ℂ)) / (2 * (c' : ℂ) * z + (d' : ℂ)) := by
          symm
          apply (div_eq_iff hden'_ne).mpr
          dsimp [w]
          rw [sub_mul, one_mul, mul_assoc (2 * ((-k : ℤ) : ℂ)), div_mul_cancel₀ _ hden'_ne]
          dsimp [c', d']
          push_cast
          ring
        have harg : ((a : ℂ) * z + (b : ℂ)) / (2 * (c : ℂ) * z + (d : ℂ)) =
            w / (1 - 2 * ((-k : ℤ) : ℂ) * w) := by
          rw [h1w]
          dsimp [w]
          rw [div_div_div_cancel_right₀ hden'_ne]
        rw [harg, h_U_int w hw_im (-k), h1w, hih]
        have hpow : ((2 * (c : ℂ) * z + (d : ℂ)) / (2 * (c' : ℂ) * z + (d' : ℂ))) ^ 2 *
            (2 * (c' : ℂ) * z + (d' : ℂ)) ^ 2 = (2 * (c : ℂ) * z + (d : ℂ)) ^ 2 := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden'_ne)]
        calc I ^ (-k) * ((2 * (c : ℂ) * z + (d : ℂ)) / (2 * (c' : ℂ) * z + (d' : ℂ))) ^ 2 *
              (I ^ (b * d' - a * c' + 2 * b * c') * (2 * (c' : ℂ) * z + (d' : ℂ)) ^ 2 * h z)
            = (I ^ (-k) * I ^ (b * d' - a * c' + 2 * b * c')) *
                (((2 * (c : ℂ) * z + (d : ℂ)) / (2 * (c' : ℂ) * z + (d' : ℂ))) ^ 2 *
                  (2 * (c' : ℂ) * z + (d' : ℂ)) ^ 2) * h z := by ring
          _ = I ^ (-k + (b * d' - a * c' + 2 * b * c')) * (2 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h z := by
                rw [← zpow_add₀ I_ne_zero, hpow]
          _ = I ^ (b * d - a * c + 2 * b * c) * (2 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h z := by
                congr 2
                apply I_zpow_mod_four
                have ha4 : (4 : ℤ) ∣ a ^ 2 - 1 := by
                  refine ⟨(a / 2) * (a / 2 + 1), ?_⟩
                  linear_combination (a + 2 * (a / 2) + 1) * (by omega : a - (2 * (a / 2) + 1) = 0)
                have hab4 : (4 : ℤ) ∣ 2 * b * (b + a) := by
                  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
                  rcases this with hb0 | hb1
                  · refine ⟨(b / 2) * (b + a), ?_⟩
                    linear_combination 2 * (b + a) * (by omega : b - 2 * (b / 2) = 0)
                  · refine ⟨b * ((b + a) / 2), ?_⟩
                    linear_combination 2 * b * (by omega : (b + a) - 2 * ((b + a) / 2) = 0)
                have hdiff : -k + (b * d' - a * c' + 2 * b * c') - (b * d - a * c + 2 * b * c) =
                    k * ((a ^ 2 - 1) - 2 * b * (b + a)) := by dsimp [c', d']; ring
                rw [hdiff]
                exact dvd_mul_of_dvd_right (dvd_sub ha4 hab4) k

lemma h_gamma0_32 (a b c d : ℤ) (hdet : a * d - 32 * b * c = 1)
    (z : ℂ) (hz : 0 < z.im) :
    h (4 * (((a : ℂ) * z + (b : ℂ)) / (32 * (c : ℂ) * z + (d : ℂ)))) =
      (32 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h (4 * z) := by
  have hz4 : 0 < (4 * z).im := by simp [mul_im]; linarith
  have hdet' : a * d - 2 * (4 * b) * (4 * c) = 1 := by linarith
  have h1 := h_gamma0_2 a (4 * b) (4 * c) d hdet' (4 * z) hz4
  have harg : 4 * (((a : ℂ) * z + (b : ℂ)) / (32 * (c : ℂ) * z + (d : ℂ))) =
      ((a : ℂ) * (4 * z) + ((4 * b : ℤ) : ℂ)) / (2 * ((4 * c : ℤ) : ℂ) * (4 * z) + (d : ℂ)) := by
    push_cast; ring
  have hden : 2 * ((4 * c : ℤ) : ℂ) * (4 * z) + (d : ℂ) = 32 * (c : ℂ) * z + (d : ℂ) := by
    push_cast; ring
  have hexp : I ^ ((4 * b) * d - a * (4 * c) + 2 * (4 * b) * (4 * c)) = (1 : ℂ) := by
    rw [show (1 : ℂ) = I ^ (0 : ℤ) by simp]
    apply I_zpow_mod_four
    refine ⟨b * d - a * c + 8 * b * c, ?_⟩
    ring
  rw [harg, h1, hexp, one_mul, hden]

lemma h_gamma0_64_shift (s : ℤ) (hs : s = 1 ∨ s = -1)
    (a b c d : ℤ) (hdet : a * d - 64 * b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    h (4 * (((a : ℂ) * z + (b : ℂ)) / (64 * (c : ℂ) * z + (d : ℂ))) + (s : ℂ) / 2) =
      (64 * (c : ℂ) * z + (d : ℂ)) ^ 2 * h (4 * z + (s : ℂ) / 2) := by
  have hw_im : 0 < (4 * z + (s : ℂ) / 2).im := by simp [mul_im]; linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have had_mod8 : (8 : ℤ) ∣ d - a := by
    have had_eq : a * d = 8 * (8 * b * c) + 1 := by linarith
    have h1 : (a * d) % 8 = 1 := by rw [had_eq]; omega
    rw [Int.mul_emod] at h1
    have ha8 : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
        a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
    have hd8 : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
        d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
    have hdiff : (d - a) % 8 = 0 := by
      rcases ha8 with ha8 | ha8 | ha8 | ha8 | ha8 | ha8 | ha8 | ha8 <;>
        rcases hd8 with hd8 | hd8 | hd8 | hd8 | hd8 | hd8 | hd8 | hd8 <;>
        simp [ha8, hd8] at h1 <;> omega
    exact Int.dvd_of_emod_eq_zero hdiff
  obtain ⟨q, hq⟩ := had_mod8
  let A : ℤ := a + 8 * s * c
  let B : ℤ := 4 * b + 4 * s * q - 4 * c
  let C : ℤ := 8 * c
  let D : ℤ := d - 8 * s * c
  have hdet' : A * D - 2 * B * C = 1 := by
    dsimp [A, B, C, D]
    linear_combination hdet + 8 * s * c * (by omega : d - a - 8 * q = 0) -
      64 * c ^ 2 * (by rw [hs2]; ring : s ^ 2 - 1 = 0)
  have h1 := h_gamma0_2 A B C D hdet' (4 * z + (s : ℂ) / 2) hw_im
  have hden : 2 * (C : ℂ) * (4 * z + (s : ℂ) / 2) + (D : ℂ) = 64 * (c : ℂ) * z + (d : ℂ) := by
    dsimp [C, D]; push_cast; ring
  have hnum : (A : ℂ) * (4 * z + (s : ℂ) / 2) + (B : ℂ) =
      4 * ((a : ℂ) * z + (b : ℂ)) + ((s : ℂ) / 2) * (64 * (c : ℂ) * z + (d : ℂ)) := by
    dsimp [A, B]
    have hqC : (d : ℂ) - (a : ℂ) = 8 * (q : ℂ) := by exact_mod_cast hq
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
    push_cast
    linear_combination -((s : ℂ) / 2) * hqC + 4 * (c : ℂ) * hsC
  have hden_ne : 64 * (c : ℂ) * z + (d : ℂ) ≠ 0 := by
    rw [← hden]
    exact (mobius_im_pos A B C D hdet' hw_im).1
  have harg : 4 * (((a : ℂ) * z + (b : ℂ)) / (64 * (c : ℂ) * z + (d : ℂ))) + (s : ℂ) / 2 =
      ((A : ℂ) * (4 * z + (s : ℂ) / 2) + (B : ℂ)) /
        (2 * (C : ℂ) * (4 * z + (s : ℂ) / 2) + (D : ℂ)) := by
    rw [hnum, hden]
    apply (eq_div_iff hden_ne).mpr
    rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne]
  have hexp : I ^ (B * D - A * C + 2 * B * C) = (1 : ℂ) := by
    rw [show (1 : ℂ) = I ^ (0 : ℤ) by simp]
    apply I_zpow_mod_four
    have h4B : (4 : ℤ) ∣ B := ⟨b + s * q - c, by dsimp [B]; ring⟩
    have h4C : (4 : ℤ) ∣ C := ⟨2 * c, by dsimp [C]; ring⟩
    obtain ⟨b0, hb0⟩ := h4B
    obtain ⟨c0, hc0⟩ := h4C
    refine ⟨b0 * D - A * c0 + 8 * b0 * c0, ?_⟩
    rw [hb0, hc0]; ring
  rw [harg, h1, hexp, one_mul, hden]

lemma h_fricke_32 (z : ℂ) (hz : 0 < z.im) :
    h (4 * (-1 / (32 * z))) = -32 * z ^ 2 * h (4 * z) := by
  have hz4 : 0 < (4 * z).im := by simp [mul_im]; linarith
  have h1 := h_fricke (4 * z) hz4
  have harg : 4 * (-1 / (32 * z)) = W (4 * z) := by
    unfold W; field_simp; ring
  rw [harg, h1]; ring

lemma h_fricke_64_shift (s : ℤ) (hs : s = 1 ∨ s = -1) (z : ℂ) (hz : 0 < z.im) :
    h (4 * (-1 / (64 * z)) + (s : ℂ) / 2) = -64 * z ^ 2 * h (4 * z + (s : ℂ) / 2) := by
  have hz0 : z ≠ 0 := UpperHalfPlane.ne_zero (⟨z, hz⟩ : ℍ)
  have hw_im : 0 < (4 * z + (s : ℂ) / 2).im := by simp [mul_im]; linarith
  rcases hs with rfl | rfl
  · simp only [Int.cast_one]
    have harg : 4 * (-1 / (64 * z)) + (1 : ℂ) / 2 =
        (4 * z + (1 : ℂ) / 2) / (1 - 2 * ((1 : ℤ) : ℂ) * (4 * z + (1 : ℂ) / 2)) + ((1 : ℤ) : ℂ) := by
      push_cast; field_simp [hz0]; ring
    rw [harg, h_T_int _ 1, h_U_int _ (by simpa using hw_im) 1]
    have hden : 1 - 2 * ((1 : ℤ) : ℂ) * (4 * z + (1 : ℂ) / 2) = -8 * z := by push_cast; ring
    rw [hden]
    linear_combination (64 * z ^ 2 * h (4 * z + 1 / 2)) *
      (by rw [zpow_one, I_mul_I]; ring : (I : ℂ) ^ (1 : ℤ) * (I : ℂ) ^ (1 : ℤ) + 1 = 0)
  · have harg : 4 * (-1 / (64 * z)) + ((-1 : ℤ) : ℂ) / 2 =
        (4 * z + ((-1 : ℤ) : ℂ) / 2) / (1 - 2 * ((-1 : ℤ) : ℂ) * (4 * z + ((-1 : ℤ) : ℂ) / 2)) +
          ((-1 : ℤ) : ℂ) := by
      push_cast; field_simp [hz0]; ring
    rw [harg, h_T_int _ (-1), h_U_int _ hw_im (-1)]
    have hden : 1 - 2 * ((-1 : ℤ) : ℂ) * (4 * z + ((-1 : ℤ) : ℂ) / 2) = 8 * z := by push_cast; ring
    rw [hden]
    have hI2 : (I : ℂ) ^ (-1 : ℤ) * (I : ℂ) ^ (-1 : ℤ) = -1 := by simp [inv_I]
    linear_combination (64 * z ^ 2 * h (4 * z + (-1 : ℤ) / 2)) *
      (by rw [hI2]; ring : (I : ℂ) ^ (-1 : ℤ) * (I : ℂ) ^ (-1 : ℤ) + 1 = 0)

/- ### Part 2: Primitive Quadratic Character of Odd Squarefree Conductor `d` -/

noncomputable def oddChar (d : ℕ) (hd : Odd d) : DirichletCharacter ℂ d where
  toFun z := (jacobiSym (z.val : ℤ) d : ℂ)
  map_one' := by
    have : NeZero d := ⟨by obtain ⟨k, rfl⟩ := hd; omega⟩
    rw [ZMod.val_one_eq_one_mod]
    have h1 : ((1 % d : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (d : ℤ)] := by
      exact_mod_cast Nat.mod_modEq 1 d
    rw [jacobiSym.mod_left' h1, jacobiSym.one_left]
    norm_num
  map_mul' a b := by
    have : NeZero d := ⟨by obtain ⟨k, rfl⟩ := hd; omega⟩
    rw [ZMod.val_mul]
    have hm : (((a.val * b.val) % d : ℕ) : ℤ) ≡ ((a.val * b.val : ℕ) : ℤ) [ZMOD (d : ℤ)] := by
      exact_mod_cast Nat.mod_modEq (a.val * b.val) d
    rw [jacobiSym.mod_left' hm, Nat.cast_mul, jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' a ha := by
    have : NeZero d := ⟨by obtain ⟨k, rfl⟩ := hd; omega⟩
    have hnc : ¬ a.val.Coprime d := fun hc => ha (by
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val d).mpr hc)
    have hgcd : (a.val : ℤ).gcd d ≠ 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hnc
    rw [(jacobiSym.eq_zero_iff_not_coprime (a := (a.val : ℤ)) (b := d)).mpr hgcd]
    norm_num

lemma oddChar_apply_nat (d : ℕ) (hd : Odd d) (m : ℕ) :
    oddChar d hd (m : ZMod d) = (jacobiSym (m : ℤ) d : ℂ) := by
  change (jacobiSym ((m : ZMod d).val : ℤ) d : ℂ) = _
  rw [ZMod.val_natCast]
  have h1 : ((m % d : ℕ) : ℤ) ≡ (m : ℤ) [ZMOD (d : ℤ)] := by
    exact_mod_cast Nat.mod_modEq m d
  rw [jacobiSym.mod_left' h1]

lemma oddChar_apply_int (d : ℕ) (hd : Odd d) (m : ℤ) :
    oddChar d hd (m : ZMod d) = (jacobiSym m d : ℂ) := by
  have : NeZero d := ⟨by obtain ⟨k, rfl⟩ := hd; omega⟩
  change (jacobiSym ((m : ZMod d).val : ℤ) d : ℂ) = _
  have h1 : ((m : ZMod d).val : ℤ) ≡ m [ZMOD (d : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rw [jacobiSym.mod_left' h1]

lemma oddChar_quadratic (d : ℕ) (hd : Odd d) : (oddChar d hd).IsQuadratic := by
  intro a
  change (jacobiSym (a.val : ℤ) d : ℂ) = 0 ∨ (jacobiSym (a.val : ℤ) d : ℂ) = 1 ∨
    (jacobiSym (a.val : ℤ) d : ℂ) = -1
  exact_mod_cast jacobiSym.trichotomy (a.val : ℤ) d

lemma oddChar_primitive (d : ℕ) (hs : Squarefree d) (hd : Odd d) :
    (oddChar d hd).IsPrimitive := by
  have : NeZero d := ⟨hs.ne_zero⟩
  apply primitive_of_witness
  intro p hp hpd
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hd
    omega
  obtain ⟨v, hv⟩ := hpd
  have hpv : p.Coprime v := Nat.coprime_of_squarefree_mul (hv ▸ hs)
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp2)
  obtain ⟨a, hab, hav⟩ := Nat.chineseRemainder hpv b.val 1
  have hj : jacobiSym (a : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simpa only [ZMod.natCast_eq_natCast_iff, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab, ZMod.natCast_zmod_val] using hb
  refine ⟨a, ?_, ?_⟩
  · convert hav using 1
    rw [hv, Nat.mul_div_cancel_left _ hp.pos]
  · rw [oddChar_apply_nat, hv, jacobiSym.mul_right' _ hp.ne_zero hv0, hj, jacobi_congr hav]
    simp

lemma dft_symm_primitive_quadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (j : ZMod N) :
    ZMod.dft.symm (χ : ZMod N → ℂ) j =
      ((N : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j := by
  rw [ZMod.invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, hq.inv, smul_eq_mul]
  ring

lemma gauss_sq_primitive_quadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (N : ℂ) := by
  have h (k : ZMod N) : ZMod.dft (χ : ZMod N → ℂ) k =
      χ (-1) * gaussSum χ ZMod.stdAddChar * χ k := by
    have h1 := hχ.fourierTransform_eq_inv_mul_gaussSum k
    rw [hq.inv] at h1
    have hneg : χ (-k) = χ (-1) * χ k := by rw [← map_mul]; simp
    rw [h1, hneg]; ring
  have h2 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [funext h, ZMod.dft_const_mul] at h2
  dsimp only at h2
  rw [h] at h2
  have hχ1_sq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  calc gaussSum χ ZMod.stdAddChar ^ 2
      = (χ (-1) * χ (-1)) * gaussSum χ ZMod.stdAddChar ^ 2 := by rw [hχ1_sq, one_mul]
    _ = χ (-1) * gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar * χ 1) := by
          rw [map_one]; ring
    _ = (N : ℂ) * χ (-1) := by simpa [smul_eq_mul] using h2
    _ = χ (-1) * (N : ℂ) := by ring

lemma mass_re_ne_zero_mod_four {m : ℕ} (hm : (mass m).re ≠ 0) : m % 4 = 1 := by
  have hne : (shell m).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [mass, hemp] at hm
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hprim, hnorm⟩ := mem_shell.mp hz
  have hpr := (primary_iff z).mp hprim
  have hn : z.norm = z.re ^ 2 + z.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
  have hnonneg : 0 ≤ z.norm := by rw [hn]; positivity
  have hm_eq : (m : ℤ) = z.re ^ 2 + z.im ^ 2 := by
    rw [← hnorm, Int.natAbs_of_nonneg hnonneg, hn]
  have hre : z.re % 4 = 1 ∨ z.re % 4 = 3 := by omega
  have him : z.im % 4 = 0 ∨ z.im % 4 = 2 := by omega
  have hsq_re : z.re ^ 2 % 4 = 1 := by
    rcases hre with h | h
    · have : z.re = 4 * (z.re / 4) + 1 := by omega
      rw [this]; ring_nf; omega
    · have : z.re = 4 * (z.re / 4) + 3 := by omega
      rw [this]; ring_nf; omega
  have hsq_im : z.im ^ 2 % 4 = 0 := by
    rcases him with h | h
    · have : z.im = 4 * (z.im / 4) := by omega
      rw [this]; ring_nf; omega
    · have : z.im = 4 * (z.im / 4) + 2 := by omega
      rw [this]; ring_nf; omega
  omega

/- ### Part 3: Twisted Fricke Involution for `K = 32` (odd) and `K = 64` (even) -/

private lemma twist_fricke_sum {K d : ℕ} [NeZero d] (hK : 0 < K) (hd : Odd d) (hcop : K.Coprime d)
    (φ : ℂ → ℂ)
    (hper : ∀ z, 0 < z.im → φ (z + 1) = φ z)
    (hgam : ∀ a b c e : ℤ, a * e - (K : ℤ) * b * c = 1 → ∀ z, 0 < z.im →
      φ (((a : ℂ) * z + (b : ℂ)) / ((K : ℂ) * (c : ℂ) * z + (e : ℂ))) =
        ((K : ℂ) * (c : ℂ) * z + (e : ℂ)) ^ 2 * φ z)
    (hW : ∀ z, 0 < z.im → φ (-1 / ((K : ℂ) * z)) = -(K : ℂ) * z ^ 2 * φ z)
    (z : ℂ) (hz : 0 < z.im) :
    (∑ a : ZMod d, (oddChar d hd a : ℂ) * φ (-1 / ((K : ℂ) * (d : ℂ) ^ 2 * z) + (a.val : ℂ) / (d : ℂ))) =
      oddChar d hd (-(K : ℤ) : ZMod d) * (-(K : ℂ) * (d : ℂ) ^ 2 * z ^ 2) *
        (∑ b : ZMod d, (oddChar d hd b : ℂ) * φ (z + (b.val : ℂ) / (d : ℂ))) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hz0 : z ≠ 0 := UpperHalfPlane.ne_zero (⟨z, hz⟩ : ℍ)
  have huK : IsUnit (-(K : ℤ) : ZMod d) := by
    have h1 : IsUnit ((K : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime K d).mpr hcop
    simpa using h1.neg
  obtain ⟨uK, huK_eq⟩ := huK
  have hsum_units : ∀ f : ZMod d → ℂ, (∀ a : ZMod d, ¬ IsUnit a → f a = 0) →
      ∑ a : ZMod d, f a = ∑ u : (ZMod d)ˣ, f (u : ZMod d) := by
    intro f hf
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod d => IsUnit a)]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : ZMod d => ¬ IsUnit a), f a = 0 :=
      Finset.sum_eq_zero (fun a ha => hf a (Finset.mem_filter.mp ha).2)
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro a ha; obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2; exact ⟨u, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_units _ (fun a ha => by rw [(oddChar d hd).map_nonunit ha, zero_mul]),
      hsum_units _ (fun b hb => by rw [(oddChar d hd).map_nonunit hb, zero_mul]),
      Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.trans (Equiv.inv (ZMod d)ˣ) (Equiv.mulLeft uK⁻¹)) _ _ ?_
  intro u
  let v : (ZMod d)ˣ := uK⁻¹ * u⁻¹
  change (oddChar d hd (u : ZMod d) : ℂ) *
      φ (-1 / ((K : ℂ) * (d : ℂ) ^ 2 * z) + (((u : ZMod d).val : ℂ) / (d : ℂ))) =
    oddChar d hd (-(K : ℤ) : ZMod d) * (-(K : ℂ) * (d : ℂ) ^ 2 * z ^ 2) *
      ((oddChar d hd (v : ZMod d) : ℂ) * φ (z + (((v : ZMod d).val : ℂ) / (d : ℂ))))
  have hunit_inv : ∀ w : (ZMod d)ˣ, oddChar d hd ((w⁻¹ : (ZMod d)ˣ) : ZMod d) = oddChar d hd (w : ZMod d) := by
    intro w
    have hm : oddChar d hd (w : ZMod d) * oddChar d hd ((w⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rcases oddChar_quadratic d hd (w : ZMod d) with h0 | h1 | h1
    · exfalso; rw [h0, zero_mul] at hm; norm_num at hm
    · rw [h1, one_mul] at hm; rw [h1, hm]
    · rw [h1] at hm; rw [h1]; linear_combination -hm
  have hunit_sq : ∀ w : (ZMod d)ˣ, oddChar d hd (w : ZMod d) * oddChar d hd (w : ZMod d) = 1 := by
    intro w
    have hm : oddChar d hd (w : ZMod d) * oddChar d hd ((w⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hunit_inv w] at hm
  have hchar : oddChar d hd (u : ZMod d) =
      oddChar d hd (-(K : ℤ) : ZMod d) * oddChar d hd (v : ZMod d) := by
    have hv_eq : (v : ZMod d) = ((uK⁻¹ : (ZMod d)ˣ) : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := by
      simp [v]
    rw [hv_eq, map_mul, hunit_inv uK, hunit_inv u, ← huK_eq, ← mul_assoc, hunit_sq uK, one_mul]
  let a : ℤ := ((u : ZMod d).val : ℤ)
  let a' : ℤ := ((v : ZMod d).val : ℤ)
  have hcong : ((((K : ℤ) * a * a' + 1 : ℤ)) : ZMod d) = 0 := by
    have ha : (a : ZMod d) = (u : ZMod d) := by simp [a]
    have ha' : (a' : ZMod d) = (v : ZMod d) := by simp [a']
    have hK_eq : (K : ZMod d) = -(uK : ZMod d) := by rw [huK_eq]; simp
    push_cast
    rw [ha, ha', hK_eq]
    have hmul : (uK : ZMod d) * (u : ZMod d) * (v : ZMod d) = 1 := by
      change ((uK * u * (uK⁻¹ * u⁻¹) : (ZMod d)ˣ) : ZMod d) = 1
      have : uK * u * (uK⁻¹ * u⁻¹) = 1 := by
        rw [mul_comm uK u, mul_assoc, ← mul_assoc uK, mul_inv_cancel, one_mul, mul_inv_cancel]
      rw [this]; rfl
    calc -(uK : ZMod d) * (u : ZMod d) * (v : ZMod d) + 1
        = -((uK : ZMod d) * (u : ZMod d) * (v : ZMod d)) + 1 := by ring
      _ = -1 + 1 := by rw [hmul]
      _ = 0 := by ring
  have hdvd : (d : ℤ) ∣ (K : ℤ) * a * a' + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hcong
  obtain ⟨e, he⟩ := hdvd
  have hdet : (d : ℤ) * e - (K : ℤ) * (-a') * (-a) = 1 := by linarith
  let w : ℂ := z + (a' : ℂ) / (d : ℂ)
  have hw_im : 0 < w.im := by
    simp only [w, add_im]
    have : ((a' : ℂ) / (d : ℂ)).im = 0 := by
      have : ((a' : ℂ) / (d : ℂ)) = (((a' : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ofReal_im]
    linarith
  have hden_eq : (K : ℂ) * ((-a : ℤ) : ℂ) * w + (e : ℂ) = (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) / (d : ℂ) := by
    have heC : (K : ℂ) * (a : ℂ) * (a' : ℂ) + 1 = (d : ℂ) * (e : ℂ) := by exact_mod_cast he
    dsimp [w]
    push_cast
    field_simp [hd_ne]
    linear_combination -heC
  have hden_ne : (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [sub_im, one_im, mul_im, mul_re, natCast_re, natCast_im, intCast_re, intCast_im,
      zero_mul, add_zero, zero_sub, zero_im, mul_zero, sub_zero] at him
    have ha0 : a = 0 := by
      have hprod : (K : ℝ) * (a : ℝ) * (d : ℝ) * z.im = 0 := by linarith
      have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      have : (a : ℝ) = 0 := by
        rcases mul_eq_zero.mp hprod with h1 | hz0'
        · rcases mul_eq_zero.mp h1 with h2 | hd0'
          · rcases mul_eq_zero.mp h2 with hK0' | ha0'
            · linarith
            · exact ha0'
          · linarith
        · linarith
      exact_mod_cast this
    rw [ha0] at h0
    simp at h0
  let u_pt : ℂ := ((d : ℂ) * w + ((-a' : ℤ) : ℂ)) / ((K : ℂ) * ((-a : ℤ) : ℂ) * w + (e : ℂ))
  have hu_pt_eq : u_pt = ((d : ℂ) ^ 2 * z) / (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) := by
    dsimp [u_pt]
    rw [hden_eq]
    dsimp [w]
    push_cast
    field_simp [hd_ne, hden_ne]
    ring
  have hu_im : 0 < u_pt.im := by
    rw [hu_pt_eq, Complex.div_im]
    have hns : 0 < Complex.normSq (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) :=
      Complex.normSq_pos.mpr hden_ne
    have hnum : ((d : ℂ) ^ 2 * z).im * (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z).re -
        ((d : ℂ) ^ 2 * z).re * (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z).im = (d : ℝ) ^ 2 * z.im := by
      simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, pow_two, natCast_re, natCast_im,
        intCast_re, intCast_im, zero_mul, mul_zero, sub_zero, add_zero, zero_sub]
      ring
    rw [← sub_div, hnum]
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    exact div_pos (mul_pos (pow_pos hdp 2) hz) hns
  have hW_arg : -1 / ((K : ℂ) * (d : ℂ) ^ 2 * z) + (a : ℂ) / (d : ℂ) = -1 / ((K : ℂ) * u_pt) := by
    rw [hu_pt_eq]
    field_simp [hK_ne, hd_ne, hz0, hden_ne]
    ring
  have hphi_eq : φ (-1 / ((K : ℂ) * (d : ℂ) ^ 2 * z) + (a : ℂ) / (d : ℂ)) =
      (-(K : ℂ) * (d : ℂ) ^ 2 * z ^ 2) * φ w := by
    rw [hW_arg, hW u_pt hu_im]
    have hgam_eq := hgam d (-a') (-a) e hdet w hw_im
    simp only [Int.cast_natCast] at hgam_eq
    change -(K : ℂ) * u_pt ^ 2 * φ (((d : ℂ) * w + ((-a' : ℤ) : ℂ)) / ((K : ℂ) * ((-a : ℤ) : ℂ) * w + (e : ℂ))) = _
    rw [hgam_eq, hu_pt_eq, hden_eq]
    have hmul_sq : (((d : ℂ) ^ 2 * z) / (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z)) ^ 2 *
        (((1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) / (d : ℂ)) ^ 2) = (d : ℂ) ^ 2 * z ^ 2 := by
      rw [div_pow, div_pow, div_mul_div_comm]
      have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hden2 : (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
      apply (div_eq_iff (mul_ne_zero hden2 hd2)).mpr
      ring
    calc -(K : ℂ) * ((d : ℂ) ^ 2 * z / (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z)) ^ 2 *
          (((1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) / (d : ℂ)) ^ 2 * φ w)
        = -(K : ℂ) * ((((d : ℂ) ^ 2 * z) / (1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z)) ^ 2 *
            (((1 - (K : ℂ) * (a : ℂ) * (d : ℂ) * z) / (d : ℂ)) ^ 2)) * φ w := by ring
      _ = -(K : ℂ) * ((d : ℂ) ^ 2 * z ^ 2) * φ w := by rw [hmul_sq]
      _ = -(K : ℂ) * (d : ℂ) ^ 2 * z ^ 2 * φ w := by ring
  have ha_cast : (((u : ZMod d).val : ℂ) / (d : ℂ)) = (a : ℂ) / (d : ℂ) := by simp [a]
  have ha'_cast : (((v : ZMod d).val : ℂ) / (d : ℂ)) = (a' : ℂ) / (d : ℂ) := by simp [a']
  rw [ha_cast, ha'_cast]
  change (oddChar d hd (u : ZMod d) : ℂ) * φ (-1 / ((K : ℂ) * (d : ℂ) ^ 2 * z) + (a : ℂ) / (d : ℂ)) =
    oddChar d hd (-(K : ℤ) : ZMod d) * (-(K : ℂ) * (d : ℂ) ^ 2 * z ^ 2) *
      ((oddChar d hd (v : ZMod d) : ℂ) * φ w)
  rw [hphi_eq, hchar]
  ring

/- ### Part 4: Constructing the Twisted Cusp Forms with Explicit Fricke Involution -/

private lemma zmod_neg_shift_period {d : ℕ} [NeZero d] (φ : ℂ → ℂ)
    (hper : ∀ z, 0 < z.im → φ (z + 1) = φ z) (j : ZMod d) {z : ℂ} (hz : 0 < z.im) :
    φ ((-(j.val : ℝ) / (d : ℝ) : ℝ) + z) = φ (z + (((-j).val : ℂ) / (d : ℂ))) := by
  by_cases hj : j = 0
  · subst hj; simp
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsub : ((-(j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + z + 1 = z + (((-j).val : ℂ) / (d : ℂ)) := by
    rw [ZMod.neg_val, if_neg hj, Nat.cast_sub (ZMod.val_lt j).le]
    push_cast
    field_simp [hd_ne]
    ring
  rw [← hper ((-(j.val : ℝ) / (d : ℝ) : ℝ) + z) (by simpa using hz), hsub]

theorem twisted_cuspForm_odd (d : ℕ) (hs : Squarefree d) (hd : Odd d) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff d m) ∧
      (∀ t : ℝ, 0 < t →
        G (ofComplex (I * ((32 * d ^ 2 * t : ℝ)⁻¹ : ℝ))) =
          (jacobiSym (-32) d : ℂ) * ((32 * d ^ 2 : ℕ) : ℂ) * (t : ℂ) ^ 2 *
            G (ofComplex (I * (t : ℂ)))) := by
  have : NeZero d := ⟨hs.ne_zero⟩
  obtain ⟨H0, hH0, hw0, F, hF, hfc⟩ := TunnellEtaValue.actual_form
  let _ : H0.IsArithmetic := hH0
  let χ := oddChar d hd
  have hχ_prim : χ.IsPrimitive := oddChar_primitive d hs hd
  have hχ_quad : χ.IsQuadratic := oddChar_quadratic d hd
  obtain ⟨H, hH, hw, G, hG⟩ := TunnellTranslate.exists_sum_rational_translates hw0 F
    (fun j : ZMod d => -(j.val : ℚ) / d) (ZMod.dft.symm (χ : ZMod d → ℂ))
  let _ : H.IsArithmetic := hH
  have hG' : ∀ z : ℍ, G z = ∑ j : ZMod d, ZMod.dft.symm (χ : ZMod d → ℂ) j *
      F ((-(j.val : ℝ) / (d : ℝ)) +ᵥ z) := by
    intro z; simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] using hG z
  have hq : ∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff d m := by
    intro m
    rw [TunnellTwistFourier.twist_coefficients (χ : ZMod d → ℂ) hw0 hw F G hG' m,
      hfc m, TunnellArithmetic.eta_eq_mass
        (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X ^ 8) N))
        (TunnellTruncated.theta_congruence (fun d' N =>
          TunnellBalanced.balanced (TunnellTruncated.trunc d' (Polynomial.X ^ 4)) N))]
    dsimp only [gaussCoeff]
    by_cases hm : (mass m).re = 0
    · simp [hm]
    · have hm4 : m % 4 = 1 := mass_re_ne_zero_mod_four hm
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [oddChar_apply_nat, twistSign, if_pos hm_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 hd]
  refine ⟨H, hH, hw, G, hq, ?_⟩
  let φ : ℂ → ℂ := fun z => h (4 * z)
  have hφ_per : ∀ z, 0 < z.im → φ (z + 1) = φ z := by
    intro z _
    dsimp [φ]
    rw [show 4 * (z + 1) = 4 * z + ((4 : ℤ) : ℂ) by push_cast; ring, h_T_int]
    have h4 : (I : ℂ) ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, I_pow_four]
    rw [h4, one_mul]
  let c₀ : ℂ := (d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar * χ (-1)
  have hG_formula : ∀ z : ℍ, G z = c₀ * ∑ a : ZMod d, χ a * φ ((z : ℂ) + (a.val : ℂ) / (d : ℂ)) := by
    intro z
    rw [hG' z, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun j => ?_
    rw [Equiv.neg_apply, dft_symm_primitive_quadratic hχ_prim hχ_quad j, hF]
    have hneg : χ (-1) * χ (-j) = χ j := by rw [← map_mul]; simp
    have harg : (4 : ℂ) * (((-(j.val : ℝ) / (d : ℝ)) +ᵥ z : ℍ) : ℂ) =
        4 * (((-(j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + (z : ℂ)) := by
      simp [UpperHalfPlane.coe_vadd]
    change _ * h (4 * (((-(j.val : ℝ) / (d : ℝ)) +ᵥ z : ℍ) : ℂ)) =
      c₀ * (χ (-j) * φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ))))
    rw [harg]
    change _ * φ (((-(j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + (z : ℂ)) = _
    rw [zmod_neg_shift_period φ hφ_per j z.im_pos]
    dsimp [c₀]
    calc ((d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j *
            φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ)))
        = ((d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * ((χ (-1) * χ (-j)) *
            φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ)))) := by rw [hneg]; ring
      _ = _ := by ring
  intro t ht
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have ht1_im : 0 < (I * (t : ℂ)).im := by simp [ht]
  have ht2_im : 0 < (I * (((32 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [inv_pos.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 32) (pow_pos hdR 2)) ht)]
  let z1 : ℍ := ofComplex (I * (t : ℂ))
  let z2 : ℍ := ofComplex (I * (((32 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ))
  have hz1_coe : (z1 : ℂ) = I * (t : ℂ) := congrArg (fun u : ℍ => (u : ℂ)) (ofComplex_apply_of_im_pos ht1_im)
  have hz2_coe : (z2 : ℂ) = -1 / ((32 : ℂ) * (d : ℂ) ^ 2 * (I * (t : ℂ))) := by
    have h2 : (z2 : ℂ) = I * (((32 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ) :=
      congrArg (fun u : ℍ => (u : ℂ)) (ofComplex_apply_of_im_pos ht2_im)
    rw [h2]
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    push_cast
    field_simp [htC, hdC, I_ne_zero]
    exact I_sq
  have hcop32 : (32 : ℕ).Coprime d := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact (Nat.coprime_two_left.mpr hd).pow_left 5
  have hfr := twist_fricke_sum (K := 32) (by decide) hd hcop32 φ hφ_per
    (fun a b c e hdet z hz => by simpa [φ] using h_gamma0_32 a b c e hdet z hz)
    (fun z hz => by simpa [φ] using h_fricke_32 z hz) (I * (t : ℂ)) ht1_im
  change G z2 = _ * G z1
  rw [hG_formula z2, hG_formula z1, hz2_coe, hz1_coe]
  dsimp only [χ]
  simp only [Nat.cast_ofNat] at hfr
  rw [hfr]
  have hchi32 : oddChar d hd (-(32 : ℤ) : ZMod d) = (jacobiSym (-32) d : ℂ) := by
    simpa using oddChar_apply_int d hd (-32)
  rw [hchi32]
  push_cast
  have hIt2 : (I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by rw [mul_pow, I_sq]; ring
  rw [hIt2]
  ring

theorem twisted_cuspForm_even (d : ℕ) (hs : Squarefree d) (hd : Odd d) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff (2 * d) m) ∧
      (∀ t : ℝ, 0 < t →
        G (ofComplex (I * ((64 * d ^ 2 * t : ℝ)⁻¹ : ℝ))) =
          (jacobiSym (-64) d : ℂ) * ((64 * d ^ 2 : ℕ) : ℂ) * (t : ℂ) ^ 2 *
            G (ofComplex (I * (t : ℂ)))) := by
  have : NeZero d := ⟨hs.ne_zero⟩
  obtain ⟨H0, hH0, hw0, F, hF, hfc⟩ := TunnellEtaValue.actual_form
  let _ : H0.IsArithmetic := hH0
  let r2 : Bool → ℚ := fun b => if b then 1 / 8 else -1 / 8
  let c2 : Bool → ℂ := fun _ => ((Real.sqrt 2 : ℂ)⁻¹)
  obtain ⟨H1, hH1, hw1, F2, hF2⟩ := TunnellTranslate.exists_sum_rational_translates hw0 F r2 c2
  let _ : H1.IsArithmetic := hH1
  have hF2_val : ∀ z : ℍ, F2 z = ((Real.sqrt 2 : ℂ)⁻¹) *
      (h (4 * (z : ℂ) + 1 / 2) + h (4 * (z : ℂ) + ((-1 : ℤ) : ℂ) / 2)) := by
    intro z
    rw [hF2 z, Fintype.sum_bool]
    dsimp [r2, c2]
    rw [hF, hF]
    simp only [UpperHalfPlane.coe_vadd, Rat.cast_div, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have h1 : 4 * ((1 : ℂ) / 8 + (z : ℂ)) = 4 * (z : ℂ) + 1 / 2 := by ring
    have h2 : 4 * (-(1 : ℂ) / 8 + (z : ℂ)) = 4 * (z : ℂ) + ((-1 : ℤ) : ℂ) / 2 := by push_cast; ring
    rw [h1, h2]
    ring
  have hF2_q : ∀ m : ℕ, (qExpansion 1 F2).coeff m =
      (if Odd m then (jacobiSym 2 m : ℂ) else 0) * ((mass m).re : ℂ) := by
    intro m
    have hper0 : (1 : ℝ) ∈ H0.strictPeriods := hw0 ▸ H0.strictWidthInfty_mem_strictPeriods
    have hper1 : (1 : ℝ) ∈ H1.strictPeriods := hw1 ▸ H1.strictWidthInfty_mem_strictPeriods
    symm
    apply ModularFormClass.qExpansion_coeff_unique one_pos hper1 _ m
    intro z
    rw [hF2 z, Fintype.sum_bool]
    dsimp [r2, c2]
    have hsum1 := (ModularForm.hasSum_qExpansion F one_pos hper0 (((1 / 8 : ℚ) : ℝ) +ᵥ z)).mul_left ((Real.sqrt 2 : ℂ)⁻¹)
    have hsum2 := (ModularForm.hasSum_qExpansion F one_pos hper0 (((-1 / 8 : ℚ) : ℝ) +ᵥ z)).mul_left ((Real.sqrt 2 : ℂ)⁻¹)
    have hsum := hsum1.add hsum2
    apply hsum.congr_fun
    intro k
    have hfc_k : (qExpansion 1 F).coeff k = ((mass k).re : ℂ) := by
      rw [hfc k, TunnellArithmetic.eta_eq_mass
        (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X ^ 8) N))
        (TunnellTruncated.theta_congruence (fun d' N =>
          TunnellBalanced.balanced (TunnellTruncated.trunc d' (Polynomial.X ^ 4)) N))]
    have hqp : ∀ r : ℝ, Function.Periodic.qParam 1 ((r +ᵥ z : ℍ) : ℂ) ^ k =
        Complex.exp (2 * Real.pi * I * (r : ℂ) * (k : ℂ)) * Function.Periodic.qParam 1 (z : ℂ) ^ k := by
      intro r
      simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
    rw [hfc_k, hqp (1 / 8), hqp (-1 / 8)]
    by_cases hk : (mass k).re = 0
    · simp [hk]
    · have hk4 : k % 4 = 1 := mass_re_ne_zero_mod_four hk
      have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
      rw [if_pos hk_odd]
      have hcos : Complex.exp (2 * Real.pi * I * ((1 / 8 : ℝ) : ℂ) * (k : ℂ)) +
          Complex.exp (2 * Real.pi * I * ((-1 / 8 : ℝ) : ℂ) * (k : ℂ)) =
          (Real.sqrt 2 : ℂ) * (jacobiSym 2 k : ℂ) := by
        have hangle : 2 * Real.pi * I * ((1 / 8 : ℝ) : ℂ) * (k : ℂ) = ((k * Real.pi / 4 : ℝ) : ℂ) * I := by
          push_cast; ring
        have hangle' : 2 * Real.pi * I * ((-1 / 8 : ℝ) : ℂ) * (k : ℂ) = -(((k * Real.pi / 4 : ℝ) : ℂ) * I) := by
          push_cast; ring
        have h2cos : Complex.exp (((k * Real.pi / 4 : ℝ) : ℂ) * I) +
            Complex.exp (-(((k * Real.pi / 4 : ℝ) : ℂ) * I)) =
            2 * Complex.cos ((k * Real.pi / 4 : ℝ) : ℂ) := by
          rw [Complex.cos]; ring
        rw [hangle, hangle', h2cos]
        have hk8 : k % 8 = 1 ∨ k % 8 = 5 := by omega
        rw [jacobiSym.at_two hk_odd, ZMod.χ₈_nat_mod_eight]
        rcases hk8 with h1 | h5
        · have hkr : (k : ℝ) * Real.pi / 4 = Real.pi / 4 + (k / 8 : ℕ) * (2 * Real.pi) := by
            have : (k : ℝ) = 8 * (k / 8 : ℕ) + 1 := by exact_mod_cast (by omega : k = 8 * (k / 8) + 1)
            rw [this]; ring
          have hcosR : Real.cos ((k : ℝ) * Real.pi / 4) = Real.sqrt 2 / 2 := by
            rw [hkr, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
          rw [h1, show ZMod.χ₈ (1 : ℕ) = 1 by decide]
          rw [← Complex.ofReal_cos, hcosR]
          push_cast; ring
        · have hkr : (k : ℝ) * Real.pi / 4 = (Real.pi / 4 + Real.pi) + (k / 8 : ℕ) * (2 * Real.pi) := by
            have : (k : ℝ) = 8 * (k / 8 : ℕ) + 5 := by exact_mod_cast (by omega : k = 8 * (k / 8) + 5)
            rw [this]; ring
          have hcosR : Real.cos ((k : ℝ) * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
            rw [hkr, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_four]
          rw [h5, show ZMod.χ₈ (5 : ℕ) = -1 by decide]
          rw [← Complex.ofReal_cos, hcosR]
          push_cast; ring
      have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      symm
      calc (Real.sqrt 2 : ℂ)⁻¹ * (((mass k).re : ℂ) *
              (Complex.exp (2 * Real.pi * I * ((1 / 8 : ℝ) : ℂ) * (k : ℂ)) *
                Function.Periodic.qParam 1 (z : ℂ) ^ k)) +
            (Real.sqrt 2 : ℂ)⁻¹ * (((mass k).re : ℂ) *
              (Complex.exp (2 * Real.pi * I * ((-1 / 8 : ℝ) : ℂ) * (k : ℂ)) *
                Function.Periodic.qParam 1 (z : ℂ) ^ k))
          = (Real.sqrt 2 : ℂ)⁻¹ *
              (Complex.exp (2 * Real.pi * I * ((1 / 8 : ℝ) : ℂ) * (k : ℂ)) +
               Complex.exp (2 * Real.pi * I * ((-1 / 8 : ℝ) : ℂ) * (k : ℂ))) *
              (((mass k).re : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ k) := by ring
        _ = (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (jacobiSym 2 k : ℂ)) *
              (((mass k).re : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ k) := by rw [hcos]
        _ = (jacobiSym 2 k : ℂ) * ((mass k).re : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ k := by
              field_simp [hsq2_ne]
  let χ := oddChar d hd
  have hχ_prim : χ.IsPrimitive := oddChar_primitive d hs hd
  have hχ_quad : χ.IsQuadratic := oddChar_quadratic d hd
  obtain ⟨H, hH, hw, G, hG⟩ := TunnellTranslate.exists_sum_rational_translates hw1 F2
    (fun j : ZMod d => -(j.val : ℚ) / d) (ZMod.dft.symm (χ : ZMod d → ℂ))
  let _ : H.IsArithmetic := hH
  have hG' : ∀ z : ℍ, G z = ∑ j : ZMod d, ZMod.dft.symm (χ : ZMod d → ℂ) j *
      F2 ((-(j.val : ℝ) / (d : ℝ)) +ᵥ z) := by
    intro z; simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] using hG z
  have hq : ∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff (2 * d) m := by
    intro m
    rw [TunnellTwistFourier.twist_coefficients (χ : ZMod d → ℂ) hw1 hw F2 G hG' m, hF2_q m]
    dsimp only [gaussCoeff]
    by_cases hm : (mass m).re = 0
    · simp [hm]
    · have hm4 : m % 4 = 1 := mass_re_ne_zero_mod_four hm
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [if_pos hm_odd, oddChar_apply_nat, twistSign, if_pos hm_odd,
        Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 hd]
      push_cast; ring
  refine ⟨H, hH, hw, G, hq, ?_⟩
  let φ : ℂ → ℂ := fun z => ((Real.sqrt 2 : ℂ)⁻¹) *
    (h (4 * z + 1 / 2) + h (4 * z + ((-1 : ℤ) : ℂ) / 2))
  have hφ_per : ∀ z, 0 < z.im → φ (z + 1) = φ z := by
    intro z _
    dsimp [φ]
    have h4 : (I : ℂ) ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, I_pow_four]
    rw [show 4 * (z + 1) + 1 / 2 = (4 * z + 1 / 2) + ((4 : ℤ) : ℂ) by push_cast; ring,
        show 4 * (z + 1) + ((-1 : ℤ) : ℂ) / 2 = (4 * z + ((-1 : ℤ) : ℂ) / 2) + ((4 : ℤ) : ℂ) by push_cast; ring,
        h_T_int, h_T_int, h4, one_mul, one_mul]
  let c₀ : ℂ := (d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar * χ (-1)
  have hG_formula : ∀ z : ℍ, G z = c₀ * ∑ a : ZMod d, χ a * φ ((z : ℂ) + (a.val : ℂ) / (d : ℂ)) := by
    intro z
    rw [hG' z, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun j => ?_
    rw [Equiv.neg_apply, dft_symm_primitive_quadratic hχ_prim hχ_quad j, hF2_val]
    have hneg : χ (-1) * χ (-j) = χ j := by rw [← map_mul]; simp
    have harg : ((-(j.val : ℝ) / (d : ℝ)) +ᵥ z : ℍ) =
        ⟨((-(j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + (z : ℂ), by simpa using z.im_pos⟩ := by
      ext; simp [UpperHalfPlane.coe_vadd]
    change _ * φ (((-(j.val : ℝ) / (d : ℝ)) +ᵥ z : ℍ) : ℂ) =
      c₀ * (χ (-j) * φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ))))
    rw [harg]
    change _ * φ (((-(j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + (z : ℂ)) = _
    rw [zmod_neg_shift_period φ hφ_per j z.im_pos]
    dsimp [c₀]
    calc ((d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j *
            φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ)))
        = ((d : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * ((χ (-1) * χ (-j)) *
            φ ((z : ℂ) + (((-j).val : ℂ) / (d : ℂ)))) := by rw [hneg]; ring
      _ = _ := by ring
  intro t ht
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have ht1_im : 0 < (I * (t : ℂ)).im := by simp [ht]
  have ht2_im : 0 < (I * (((64 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [inv_pos.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 64) (pow_pos hdR 2)) ht)]
  let z1 : ℍ := ofComplex (I * (t : ℂ))
  let z2 : ℍ := ofComplex (I * (((64 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ))
  have hz1_coe : (z1 : ℂ) = I * (t : ℂ) := congrArg (fun u : ℍ => (u : ℂ)) (ofComplex_apply_of_im_pos ht1_im)
  have hz2_coe : (z2 : ℂ) = -1 / ((64 : ℂ) * (d : ℂ) ^ 2 * (I * (t : ℂ))) := by
    have h2 : (z2 : ℂ) = I * (((64 * (d : ℝ) ^ 2 * t)⁻¹ : ℝ) : ℂ) :=
      congrArg (fun u : ℍ => (u : ℂ)) (ofComplex_apply_of_im_pos ht2_im)
    rw [h2]
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    push_cast
    field_simp [htC, hdC, I_ne_zero]
    exact I_sq
  have hcop64 : (64 : ℕ).Coprime d := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
    exact (Nat.coprime_two_left.mpr hd).pow_left 6
  have hfr := twist_fricke_sum (K := 64) (by decide) hd hcop64 φ hφ_per
    (fun a b c e hdet z hz => by
      dsimp [φ]
      have h1 := h_gamma0_64_shift 1 (Or.inl rfl) a b c e hdet z hz
      simp only [Int.cast_one] at h1
      rw [h1, h_gamma0_64_shift (-1) (Or.inr rfl) a b c e hdet z hz]
      ring)
    (fun z hz => by
      dsimp [φ]
      have h1 := h_fricke_64_shift 1 (Or.inl rfl) z hz
      simp only [Int.cast_one] at h1
      rw [h1, h_fricke_64_shift (-1) (Or.inr rfl) z hz]
      ring)
    (I * (t : ℂ)) ht1_im
  change G z2 = _ * G z1
  rw [hG_formula z2, hG_formula z1, hz2_coe, hz1_coe]
  dsimp only [χ]
  simp only [Nat.cast_ofNat] at hfr
  rw [hfr]
  have hchi64 : oddChar d hd (-(64 : ℤ) : ZMod d) = (jacobiSym (-64) d : ℂ) := by
    simpa using oddChar_apply_int d hd (-64)
  rw [hchi64]
  push_cast
  have hIt2 : (I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by rw [mul_pow, I_sq]; ring
  rw [hIt2]
  ring

/- ### Part 5: Mellin Functional Equation `Λ(2 - s) = -Λ(s)` -/

theorem mellin_odd_feq {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic]
    (G : CuspForm H 2) {N : ℕ} (hN : 0 < N)
    (hfr : ∀ t : ℝ, 0 < t →
      G (ofComplex (I * ((N * t : ℝ)⁻¹ : ℝ))) = -(N : ℂ) * (t : ℂ) ^ 2 * G (ofComplex (I * (t : ℂ))))
    (s : ℂ) (hs0 : 0 < s.re) (hs2 : s.re < 2) :
    let L := ModularForm.L (by decide : (0 : ℤ) < 2) G
    let Λ : ℂ → ℂ := fun z => (N : ℂ) ^ (z / 2) * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z * L z
    Λ (2 - s) = -Λ s := by
  intro L Λ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ_mellin : ∀ z : ℂ, 0 < z.re →
      Λ z = (N : ℂ) ^ (z / 2) *
        mellin (fun t : ℝ => G (ofComplex (I * (t : ℂ)))) z := by
    intro z hz
    dsimp [Λ, L]
    rw [ModularForm.L, CuspForm.Λ_eq_mellin]
    have hGz_ne : Complex.Gammaℂ z ≠ 0 := by
      rw [Complex.Gammaℂ]
      have hGne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
      have hpi_ne : (2 * Real.pi : ℂ) ^ (-z) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hGne
    have hdef : (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z = (2 : ℂ)⁻¹ * Complex.Gammaℂ z := by
      rw [Complex.Gammaℂ]; ring
    rw [mul_assoc ((N : ℂ) ^ (z / 2)), hdef]
    field_simp [hGz_ne]
  rw [hΛ_mellin (2 - s) (by simp; linarith), hΛ_mellin s hs0]
  let f : ℝ → ℂ := fun t => G (ofComplex (I * (t : ℂ)))
  let φ : ℝ → ℝ := fun u => ((N : ℝ) * u)⁻¹
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt φ (-((N : ℝ) * u ^ 2)⁻¹) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have h1 := ((hasDerivAt_id u).const_mul (N : ℝ)).inv (mul_pos hNR hu0).ne'
    have hEq : -((N : ℝ) * 1) / ((N : ℝ) * u) ^ 2 = -((N : ℝ) * u ^ 2)⁻¹ := by
      field_simp [hNR.ne', hu0.ne']
    rw [← hEq]
    exact h1
  have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := by
    intro u hu v hv heq
    have h1 : (N : ℝ) * u = (N : ℝ) * v := inv_inj.mp heq
    exact mul_left_cancel₀ hNR.ne' h1
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact inv_pos.mpr (mul_pos hNR hu)
    · intro ht
      refine ⟨((N : ℝ) * t)⁻¹, inv_pos.mpr (mul_pos hNR ht), ?_⟩
      dsimp [φ]
      rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hNR.ne']
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hφ_deriv u hu).hasDerivWithinAt) hφ_inj
    (fun t : ℝ => (t : ℂ) ^ ((2 - s) - 1) • f t)
  rw [hφ_img] at hsub
  change (N : ℂ) ^ ((2 - s) / 2) * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((2 - s) - 1) • f t) =
    -((N : ℂ) ^ (s / 2) * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) • f u))
  rw [hsub, ← integral_const_mul, ← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hu0 : (0 : ℝ) < u := hu
  have hNu_pos : (0 : ℝ) < (N : ℝ) * u := mul_pos hNR hu0
  have habs : |-((N : ℝ) * u ^ 2)⁻¹| = ((N : ℝ) * u ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hNR (pow_pos hu0 2)))]
  rw [habs, smul_eq_mul, smul_eq_mul, Complex.real_smul]
  dsimp only [f, φ]
  rw [hfr u hu0]
  have hcpow_inv : ((((N : ℝ) * u)⁻¹ : ℝ) : ℂ) ^ (2 - s - 1) =
      (N : ℂ) ^ (s - 1) * (u : ℂ) ^ (s - 1) := by
    have h1 : ((((N : ℝ) * u)⁻¹ : ℝ) : ℂ) = (((N : ℝ) * u : ℝ) : ℂ)⁻¹ := by push_cast; rfl
    rw [h1, Complex.inv_cpow_eq_ite, if_neg (by
      intro harg
      have : (((N : ℝ) * u : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hNu_pos.le
      rw [this] at harg
      exact Real.pi_ne_zero harg.symm)]
    rw [← Complex.cpow_neg, show -(2 - s - 1) = s - 1 by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hNR.le hu0.le]
    push_cast; rfl
  rw [hcpow_inv]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  have hN_pow : (N : ℂ) ^ ((2 - s) / 2) * (N : ℂ) ^ (s - 1) = (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN_ne]
    congr 1; ring
  push_cast
  calc (N : ℂ) ^ ((2 - s) / 2) * (((N : ℂ) * (u : ℂ) ^ 2)⁻¹ *
          ((N : ℂ) ^ (s - 1) * (u : ℂ) ^ (s - 1) * (-(N : ℂ) * (u : ℂ) ^ 2 * G (ofComplex (I * (u : ℂ))))))
      = -(((N : ℂ) ^ ((2 - s) / 2) * (N : ℂ) ^ (s - 1)) *
          (((N : ℂ) * (u : ℂ) ^ 2)⁻¹ * ((N : ℂ) * (u : ℂ) ^ 2)) *
          ((u : ℂ) ^ (s - 1) * G (ofComplex (I * (u : ℂ))))) := by ring
    _ = -((N : ℂ) ^ (s / 2) * ((u : ℂ) ^ (s - 1) * G (ofComplex (I * (u : ℂ))))) := by
          rw [hN_pow, inv_mul_cancel₀ (mul_ne_zero hN_ne (pow_ne_zero 2 hu_ne)), mul_one]

/-- Every entire continuation `L` of `E_n.LSeries` matches `ModularForm.L _ G`. -/
theorem entire_eq_modular_L {n : ℕ} (hs : Squarefree n)
    {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic] (hw : H.strictWidthInfty = 1)
    (G : CuspForm H 2) (hq : ∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff n m)
    {L : ℂ → ℂ} (hdiff : Differentiable ℂ L)
    (hLser : ∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) :
    L = ModularForm.L (by decide : (0 : ℤ) < 2) G := by
  have hk : (0 : ℤ) < 2 := by decide
  have hM : AnalyticOnNhd ℂ (ModularForm.L hk G) univ := fun z _ =>
    (CuspForm.differentiable_L hk G).analyticAt z
  have hL_an : AnalyticOnNhd ℂ L univ := fun z _ => hdiff.analyticAt z
  apply TunnellMellin.entire_unique hL_an hM 2
  intro s hs2
  rw [hLser (s : ℂ) (by simpa using hs2), congruent_LSeries_eq_latticeValue n hs s hs2]
  have hsumG : HasSum (fun m : ℕ => gaussCoeff n m / (m : ℂ) ^ (s : ℂ)) (ModularForm.L hk G (s : ℂ)) := by
    have h := CuspForm.hasSum_L hk G (s := (s : ℂ)) (by norm_num; linarith)
    simpa only [hw, Complex.ofReal_one, Complex.one_cpow, one_mul, hq] using h
  exact (shell_expansion n s (by linarith)).unique hsumG

end TunnellOddFEQ

namespace TunnellOddPeriod

open Complex MatrixGroups MeasureTheory Set Finset Filter
open UpperHalfPlane hiding I
open TunnellFricke TunnellGaussian TunnellCMLSeries TunnellBaseTranslations
open TunnellModularSymbol TunnellTwistCharacter TunnellPeriodCoates TunnellPeriodEnd
open CongruentEulerBridge TunnellOddFEQ
open scoped Topology ModularForm Real

/- ### Part 1: Real Period Scaling & Positivity -/

lemma realPeriod_scale (n : ℕ) (hn : 0 < n) :
    realPeriod (n : ℝ) = realPeriod 1 / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  let φ : ℝ → ℝ := fun u => (n : ℝ) * u
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt φ (n : ℝ) u := fun u _ => by
    simpa using (hasDerivAt_id u).const_mul (n : ℝ)
  have hinj : Set.InjOn φ (Ioi (1 : ℝ)) := fun u _ v _ h => mul_left_cancel₀ hnR.ne' h
  have himg : φ '' Ioi (1 : ℝ) = Ioi (n : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      dsimp [φ]; change (n : ℝ) < (n : ℝ) * u
      have : (1 : ℝ) < u := hu; nlinarith
    · intro hx
      refine ⟨x / (n : ℝ), ?_, mul_div_cancel₀ x hnR.ne'⟩
      change 1 < x / (n : ℝ)
      rwa [one_lt_div hnR]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hderiv u hu).hasDerivWithinAt) hinj
    (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
  rw [himg] at hsub
  change (∫ x in Ioi (n : ℝ), (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹) =
    (∫ u in Ioi (1 : ℝ), (Real.sqrt (u ^ 3 - (1 : ℝ) ^ 2 * u))⁻¹) / Real.sqrt (n : ℝ)
  rw [hsub, div_eq_inv_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu1 : (1 : ℝ) < u := hu
  have hu3 : 0 ≤ u ^ 3 - u := by nlinarith [sq_nonneg u]
  dsimp only [φ]
  rw [abs_of_pos hnR, smul_eq_mul]
  have hfact : ((n : ℝ) * u) ^ 3 - (n : ℝ) ^ 2 * ((n : ℝ) * u) = (n : ℝ) ^ 2 * (n : ℝ) * (u ^ 3 - u) := by
    ring
  rw [hfact, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hnR.le]
  simp only [one_pow, one_mul, mul_inv]
  field_simp [hnR.ne', hsqn.ne']

lemma realPeriod_one_pos : 0 < realPeriod 1 := by
  rw [TunnellPeriodCoates.realPeriod_fermat]
  have hint_dom : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(3 / 4 : ℝ))) (Ioo 0 1) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(3 / 4 : ℝ))) volume 0 1 := by
      simpa using (h1.comp_sub_left 1).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h2
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ (-(3 / 4 : ℝ))) (Ioo 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_
    have : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    exact this.ne'
  have hint : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (-(3 / 4 : ℝ))) (Ioo 0 1) := by
    refine hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hpos1 : 0 < 1 - u := by linarith
    have hpos2 : 0 < 1 - u ^ 2 := by nlinarith
    have hle : 1 - u ≤ 1 - u ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos2.le _)]
    exact Real.rpow_le_rpow_of_nonpos hpos1 hle (by norm_num)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := integrableOn_const (by simp)
  have hmono : (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) ≤ ∫ u in Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ (-(3 / 4 : ℝ)) := by
    apply setIntegral_mono_on hconst hint measurableSet_Ioo
    intro u hu
    have hpos2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hle1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    calc (1 : ℝ) = (1 : ℝ) ^ (-(3 / 4 : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (1 - u ^ 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos hpos2 hle1 (by norm_num)
  have h1 : (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  linarith

lemma baseConstant_ne_zero : baseConstant ≠ 0 := by
  rw [TunnellPeriodEnd.exact_base]
  exact div_ne_zero (ofReal_ne_zero.mpr realPeriod_one_pos.ne') (by norm_num)

/- ### Part 2: Exact `ZMod 4 × ZMod 4` Invariant for Rational Cusp Boundary Multipliers -/

def gMod4 (a d : ZMod 8) : ZMod 4 × ZMod 4 :=
  match d.val with
  | 0 => match a.val with
         | 1 | 7 => (0, 0)
         | _ => (2, 2)
  | 1 => match a.val % 4 with
         | 0 => (1, 0)
         | 1 => (0, 1)
         | 2 => (3, 0)
         | _ => (0, 3)
  | 2 => match a.val with
         | 1 => (1, 1)
         | 3 => (3, 1)
         | 5 => (3, 3)
         | _ => (1, 3)
  | 3 => match a.val % 4 with
         | 0 => (3, 2)
         | 1 => (2, 1)
         | 2 => (1, 2)
         | _ => (2, 3)
  | 4 => match a.val with
         | 1 | 7 => (2, 0)
         | _ => (0, 2)
  | 5 => match a.val % 4 with
         | 0 => (3, 2)
         | 1 => (2, 3)
         | 2 => (1, 2)
         | _ => (2, 1)
  | 6 => match a.val with
         | 1 => (1, 3)
         | 3 => (3, 3)
         | 5 => (3, 1)
         | _ => (1, 1)
  | _ => match a.val % 4 with
         | 0 => (1, 0)
         | 1 => (0, 3)
         | 2 => (3, 0)
         | _ => (0, 1)

private lemma gMod4_T : ∀ a d : ZMod 8, ¬ (a.val % 2 = 0 ∧ d.val % 2 = 0) →
    gMod4 (a + d) d = (-(gMod4 a d).2, (gMod4 a d).1) := by decide

private lemma gMod4_T_inv : ∀ a d : ZMod 8, ¬ (a.val % 2 = 0 ∧ d.val % 2 = 0) →
    gMod4 (a - d) d = ((gMod4 a d).2, -(gMod4 a d).1) := by decide

private lemma gMod4_W_odd : ∀ a d : ZMod 8, d.val % 2 = 1 →
    gMod4 (-d) (2 * a) = (1 - (gMod4 a d).1, -(gMod4 a d).2) ∧
    gMod4 d (-(2 * a)) = (1 - (gMod4 a d).1, -(gMod4 a d).2) := by decide

private lemma gMod4_W_even : ∀ a d : ZMod 16, d.val % 2 = 0 → a.val % 2 = 1 →
    let a8 : ZMod 8 := (a.val : ZMod 8)
    let d8 : ZMod 8 := (d.val : ZMod 8)
    let d2 : ZMod 8 := ((d.val / 2 : ℕ) : ZMod 8)
    gMod4 (-d2) a8 = (1 - (gMod4 a8 d8).1, -(gMod4 a8 d8).2) ∧
    gMod4 d2 (-a8) = (1 - (gMod4 a8 d8).1, -(gMod4 a8 d8).2) := by decide

private lemma rat_num_den_add_int (x : ℚ) (k : ℤ) :
    (x + (k : ℚ)).num = x.num + k * (x.den : ℤ) ∧ (x + (k : ℚ)).den = x.den := by
  have hcop : Nat.Coprime (x.num + k * (x.den : ℤ)).natAbs x.den := by
    have h1 : Int.gcd (x.num + k * (x.den : ℤ)) (x.den : ℤ) = Int.gcd x.num (x.den : ℤ) := by
      rw [add_comm, mul_comm, Int.gcd_mul_left_add_left]
    have h2 : Int.gcd x.num (x.den : ℤ) = 1 := x.reduced
    simpa [Nat.coprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] using h1.trans h2
  let y : ℚ := { num := x.num + k * (x.den : ℤ), den := x.den, den_nz := x.den_nz, reduced := hcop }
  have heq : x + (k : ℚ) = y := by
    rw [← Rat.num_div_den y, ← Rat.num_div_den x]
    dsimp [y]
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    push_cast
    field_simp [hden]
  rw [heq]
  exact ⟨rfl, rfl⟩

private lemma rat_num_den_W {x : ℚ} (hx : x ≠ 0) :
    (x.den % 2 = 1 ∧ 0 < x.num →
      (-1 / (2 * x)).num = -(x.den : ℤ) ∧ (-1 / (2 * x)).den = 2 * x.num.natAbs) ∧
    (x.den % 2 = 1 ∧ x.num < 0 →
      (-1 / (2 * x)).num = (x.den : ℤ) ∧ (-1 / (2 * x)).den = 2 * x.num.natAbs) ∧
    (x.den % 2 = 0 ∧ 0 < x.num →
      (-1 / (2 * x)).num = -((x.den / 2 : ℕ) : ℤ) ∧ (-1 / (2 * x)).den = x.num.natAbs) ∧
    (x.den % 2 = 0 ∧ x.num < 0 →
      (-1 / (2 * x)).num = ((x.den / 2 : ℕ) : ℤ) ∧ (-1 / (2 * x)).den = x.num.natAbs) := by
  have hxnum0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hred : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hq : -1 / (2 * x) = -(x.den : ℚ) / (2 * (x.num : ℚ)) := by
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hnum : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxnum0
    conv_lhs => rw [← Rat.num_div_den x]
    field_simp [hden, hnum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hdodd, hpos⟩
    have hcop : Nat.Coprime (-(x.den : ℤ)).natAbs (2 * x.num.natAbs) := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hdodd)).mul_right hred.symm
    have hden_nz : 2 * x.num.natAbs ≠ 0 := by omega
    have hnum_eq : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      have hZ : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg hpos.le
      simpa using congrArg (Int.cast : ℤ → ℚ) hZ
    have heq : -1 / (2 * x) =
        { num := -(x.den : ℤ), den := 2 * x.num.natAbs, den_nz := hden_nz, reduced := hcop } := by
      rw [hq, ← Rat.num_div_den { num := -(x.den : ℤ), den := 2 * x.num.natAbs, den_nz := hden_nz, reduced := hcop }]
      simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, hnum_eq]
    rw [heq]; exact ⟨rfl, rfl⟩
  · rintro ⟨hdodd, hneg⟩
    have hcop : Nat.Coprime (x.den : ℤ).natAbs (2 * x.num.natAbs) := by
      rw [Int.natAbs_natCast]
      exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hdodd)).mul_right hred.symm
    have hden_nz : 2 * x.num.natAbs ≠ 0 := by omega
    have hnum_eq : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
      have hZ : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by omega
      simpa using congrArg (Int.cast : ℤ → ℚ) hZ
    have heq : -1 / (2 * x) =
        { num := (x.den : ℤ), den := 2 * x.num.natAbs, den_nz := hden_nz, reduced := hcop } := by
      rw [hq, ← Rat.num_div_den { num := (x.den : ℤ), den := 2 * x.num.natAbs, den_nz := hden_nz, reduced := hcop }]
      simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, hnum_eq]
      field_simp [Int.cast_ne_zero.mpr hxnum0]
    rw [heq]; exact ⟨rfl, rfl⟩
  · rintro ⟨hdeven, hpos⟩
    have hd2 : x.den = 2 * (x.den / 2) := by omega
    have hcop : Nat.Coprime (-((x.den / 2 : ℕ) : ℤ)).natAbs x.num.natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact (hred.symm.coprime_dvd_left ⟨2, by omega⟩)
    have hden_nz : x.num.natAbs ≠ 0 := by omega
    have hnum_eq : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      have hZ : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg hpos.le
      simpa using congrArg (Int.cast : ℤ → ℚ) hZ
    have heq : -1 / (2 * x) =
        { num := -((x.den / 2 : ℕ) : ℤ), den := x.num.natAbs, den_nz := hden_nz, reduced := hcop } := by
      rw [hq, ← Rat.num_div_den { num := -((x.den / 2 : ℕ) : ℤ), den := x.num.natAbs, den_nz := hden_nz, reduced := hcop }]
      simp only [Int.cast_neg, Int.cast_natCast, hnum_eq]
      have hd2q : (x.den : ℚ) = 2 * ((x.den / 2 : ℕ) : ℚ) := by exact_mod_cast hd2
      rw [hd2q]
      field_simp [Int.cast_ne_zero.mpr hxnum0]
    rw [heq]; exact ⟨rfl, rfl⟩
  · rintro ⟨hdeven, hneg⟩
    have hd2 : x.den = 2 * (x.den / 2) := by omega
    have hcop : Nat.Coprime (((x.den / 2 : ℕ) : ℤ)).natAbs x.num.natAbs := by
      rw [Int.natAbs_natCast]
      exact (hred.symm.coprime_dvd_left ⟨2, by omega⟩)
    have hden_nz : x.num.natAbs ≠ 0 := by omega
    have hnum_eq : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
      have hZ : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by omega
      simpa using congrArg (Int.cast : ℤ → ℚ) hZ
    have heq : -1 / (2 * x) =
        { num := ((x.den / 2 : ℕ) : ℤ), den := x.num.natAbs, den_nz := hden_nz, reduced := hcop } := by
      rw [hq, ← Rat.num_div_den { num := ((x.den / 2 : ℕ) : ℤ), den := x.num.natAbs, den_nz := hden_nz, reduced := hcop }]
      simp only [Int.cast_natCast, hnum_eq]
      have hd2q : (x.den : ℚ) = 2 * ((x.den / 2 : ℕ) : ℚ) := by exact_mod_cast hd2
      rw [hd2q]
      field_simp [Int.cast_ne_zero.mpr hxnum0]
    rw [heq]; exact ⟨rfl, rfl⟩

theorem paired_cusp_values_mod4 {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0 < z.im → J (z + 1) = I * J z)
    (hW : ∀ z, 0 < z.im → J (W z) = C - J z) (r : ℚ) :
    ∃ a : GaussianInt, Bound J C r a ∧ Bound J C (-r) (star a) ∧
      ((a.re : ZMod 4), (a.im : ZMod 4)) = gMod4 (r.num : ZMod 8) (r.den : ZMod 8) := by
  obtain ⟨hz, hp, hm, hw⟩ := cusp_rules h0 hT hW
  have hi : star gi = -gi := rfl
  let P (x : ℚ) : Prop := ∃ a : GaussianInt, Bound J C x a ∧ Bound J C (-x) (star a) ∧
    ((a.re : ZMod 4), (a.im : ZMod 4)) = gMod4 (x.num : ZMod 8) (x.den : ZMod 8)
  have hnot_both_even : ∀ x : ℚ, ¬ ((x.num : ZMod 8).val % 2 = 0 ∧ (x.den : ZMod 8).val % 2 = 0) := by
    intro x ⟨h1, h2⟩
    have h2d : 2 ∣ x.den := by
      have : x.den % 8 % 2 = 0 := by simpa [ZMod.val_natCast] using h2
      omega
    have h2n : 2 ∣ x.num.natAbs := by
      have hmod : (x.num : ZMod 8).val % 2 = (x.num % 2).toNat := by
        have hval := ZMod.val_intCast (n := 8) x.num
        omega
      have : x.num % 2 = 0 := by omega
      omega
    have hcop := x.reduced
    have h21 : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2n h2d
    rw [hcop] at h21
    omega
  apply TunnellFrickeOrbit.rational_cusps P _ _ _ r
  · refine ⟨1, hz, by simpa using hz, ?_⟩
    decide
  · apply integer_steps P
    · rintro x ⟨a, h1, h2, hmod⟩
      refine ⟨gi * a, hp x a h1, ?_, ?_⟩
      · simpa [star_mul, hi, mul_comm, add_comm, sub_eq_add_neg] using hm (-x) (star a) h2
      · obtain ⟨hnum, hden⟩ := rat_num_den_add_int x 1
        rw [show x + (1 : ℚ) = x + ((1 : ℤ) : ℚ) by ring, hnum, hden]
        simp only [one_mul, Int.cast_add, Int.cast_natCast]
        have hstep := gMod4_T (x.num : ZMod 8) (x.den : ZMod 8) (hnot_both_even x)
        rw [hstep, ← hmod]
        have hre : (gi * a).re = -a.im := by change 0 * a.re + (-1) * 1 * a.im = -a.im; ring
        have him : (gi * a).im = a.re := by change 0 * a.im + 1 * a.re = a.re; ring
        rw [hre, him]; simp
    · rintro x ⟨a, h1, h2, hmod⟩
      refine ⟨-gi * a, hm x a h1, ?_, ?_⟩
      · simpa [star_mul, hi, mul_comm, add_comm, sub_eq_add_neg] using hp (-x) (star a) h2
      · obtain ⟨hnum, hden⟩ := rat_num_den_add_int x (-1)
        rw [show x - (1 : ℚ) = x + ((-1 : ℤ) : ℚ) by ring, hnum, hden]
        simp only [neg_one_mul, ← sub_eq_add_neg, Int.cast_sub, Int.cast_natCast]
        have hstep := gMod4_T_inv (x.num : ZMod 8) (x.den : ZMod 8) (hnot_both_even x)
        rw [hstep, ← hmod]
        have hre : (-gi * a).re = a.im := by change (-0) * a.re + (-1) * (-1) * a.im = a.im; ring
        have him : (-gi * a).im = -a.re := by change (-0) * a.im + (-1) * a.re = -a.re; ring
        rw [hre, him]; simp
  · rintro x hx ⟨a, h1, h2, hmod⟩
    refine ⟨1 - a, hw x hx a h1, ?_, ?_⟩
    · simpa [div_eq_mul_inv] using hw (-x) (neg_ne_zero.mpr hx) (star a) h2
    · obtain ⟨hodd_pos, hodd_neg, heven_pos, heven_neg⟩ := rat_num_den_W hx
      have hx0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
      have hlhs : (((1 - a).re : ZMod 4), ((1 - a).im : ZMod 4)) =
          (1 - (gMod4 (x.num : ZMod 8) (x.den : ZMod 8)).1,
           -(gMod4 (x.num : ZMod 8) (x.den : ZMod 8)).2) := by
        rw [← hmod]
        have hre : (1 - a).re = 1 - a.re := rfl
        have him : (1 - a).im = -a.im := by change 0 - a.im = -a.im; ring
        rw [hre, him]; simp
      rw [hlhs]
      by_cases hpar : x.den % 2 = 1
      · have hdodd : (x.den : ZMod 8).val % 2 = 1 := by
          rw [ZMod.val_natCast]; omega
        obtain ⟨hw1, hw2⟩ := gMod4_W_odd (x.num : ZMod 8) (x.den : ZMod 8) hdodd
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · obtain ⟨hnum, hden⟩ := hodd_neg ⟨hpar, hneg⟩
          rw [hnum, hden]
          have hcast : ((2 * x.num.natAbs : ℕ) : ZMod 8) = -(2 * (x.num : ZMod 8)) := by
            have hZ : ((2 * x.num.natAbs : ℕ) : ℤ) = -(2 * x.num) := by omega
            simpa using congrArg (Int.cast : ℤ → ZMod 8) hZ
          rw [Int.cast_natCast, hcast, hw2]
        · obtain ⟨hnum, hden⟩ := hodd_pos ⟨hpar, hpos⟩
          rw [hnum, hden]
          have hcast : ((2 * x.num.natAbs : ℕ) : ZMod 8) = 2 * (x.num : ZMod 8) := by
            have hZ : ((2 * x.num.natAbs : ℕ) : ℤ) = 2 * x.num := by omega
            simpa using congrArg (Int.cast : ℤ → ZMod 8) hZ
          rw [Int.cast_neg, Int.cast_natCast, hcast, hw1]
      · have hdeven : x.den % 2 = 0 := by omega
        have hdeven16 : (x.den : ZMod 16).val % 2 = 0 := by rw [ZMod.val_natCast]; omega
        have h2notn : ¬ 2 ∣ x.num.natAbs := fun h2n => by
          have h21 : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2n ⟨x.den / 2, by omega⟩
          rw [x.reduced] at h21; omega
        have haodd16 : (x.num : ZMod 16).val % 2 = 1 := by
          have hval := ZMod.val_intCast (n := 16) x.num
          omega
        obtain ⟨hw1, hw2⟩ := gMod4_W_even (x.num : ZMod 16) (x.den : ZMod 16) hdeven16 haodd16
        have ha8 : (((x.num : ZMod 16).val : ℕ) : ZMod 8) = (x.num : ZMod 8) := by
          have hval := ZMod.val_intCast (n := 16) x.num
          have hdiv : (8 : ℤ) ∣ (((x.num : ZMod 16).val : ℕ) : ℤ) - x.num := by omega
          simpa only [Int.cast_natCast] using ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr hdiv).symm
        have hd8 : (((x.den : ZMod 16).val : ℕ) : ZMod 8) = (x.den : ZMod 8) := by
          rw [ZMod.val_natCast]
          have : x.den % 16 ≡ x.den [MOD 8] := (Nat.mod_modEq x.den 16).of_dvd (by decide)
          exact (ZMod.natCast_eq_natCast_iff _ _ 8).mpr this
        have hd2_eq : (((x.den : ZMod 16).val / 2 : ℕ) : ZMod 8) = ((x.den / 2 : ℕ) : ZMod 8) := by
          rw [ZMod.val_natCast]
          have : (x.den % 16) / 2 ≡ x.den / 2 [MOD 8] := by
            rw [Nat.ModEq]; omega
          exact (ZMod.natCast_eq_natCast_iff _ _ 8).mpr this
        rw [ha8, hd8, hd2_eq] at hw1 hw2
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · obtain ⟨hnum, hden⟩ := heven_neg ⟨hdeven, hneg⟩
          rw [hnum, hden]
          have hcast : ((x.num.natAbs : ℕ) : ZMod 8) = -(x.num : ZMod 8) := by
            have hZ : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by omega
            simpa using congrArg (Int.cast : ℤ → ZMod 8) hZ
          rw [Int.cast_natCast, hcast, hw2]
        · obtain ⟨hnum, hden⟩ := heven_pos ⟨hdeven, hpos⟩
          rw [hnum, hden]
          have hcast : ((x.num.natAbs : ℕ) : ZMod 8) = (x.num : ZMod 8) := by
            have hZ : ((x.num.natAbs : ℕ) : ℤ) = x.num := by omega
            simpa using congrArg (Int.cast : ℤ → ZMod 8) hZ
          rw [Int.cast_neg, Int.cast_natCast, hcast, hw1]

/- ### Part 3: Central Value Integrality & Prime `p ≡ 3 (mod 8)` Nonvanishing -/

private lemma gaussian_add_star (z : GaussianInt) :
    (z : ℂ) + (starRingEnd ℂ) (z : ℂ) = 2 * (z.re : ℂ) := by
  simp only [GaussianInt.toComplex_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast]
  ring

private lemma gaussian_sub_star (z : GaussianInt) :
    (z : ℂ) - (starRingEnd ℂ) (z : ℂ) = 2 * (z.im : ℂ) * I := by
  simp only [GaussianInt.toComplex_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast]
  ring

private lemma gaussian_star_eq_conj (z : GaussianInt) :
    ((star z : GaussianInt) : ℂ) = (starRingEnd ℂ) (z : ℂ) := by
  simp only [GaussianInt.toComplex_def, map_add, map_mul, Complex.conj_I, map_intCast]
  change (z.re : ℂ) + ((-z.im : ℤ) : ℂ) * I = _
  push_cast; ring

theorem odd_central_value_integrality (n : ℕ) (hs : Squarefree n) (ho : Odd n) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧
      ∃ z : ℤ, 4 * L 1 = (z : ℂ) * (realPeriod (n : ℝ) : ℂ) := by
  have : NeZero n := ⟨hs.ne_zero⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨H0, hH0, hw0, F, hF, hfc⟩ := TunnellEtaValue.actual_form
  let _ : H0.IsArithmetic := hH0
  let χ := oddChar n ho
  have hχ_prim : χ.IsPrimitive := oddChar_primitive n hs ho
  have hχ_quad : χ.IsQuadratic := oddChar_quadratic n ho
  obtain ⟨H, hH, hw, G, hq_raw, hV⟩ := twist_central_integral (χ : ZMod n → ℂ) hw0 F
  let _ : H.IsArithmetic := hH
  have hq : ∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff n m := by
    intro m
    rw [hq_raw m, hfc m, TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X ^ 8) N))
      (TunnellTruncated.theta_congruence (fun d' N =>
        TunnellBalanced.balanced (TunnellTruncated.trunc d' (Polynomial.X ^ 4)) N))]
    dsimp only [gaussCoeff]
    by_cases hm : (mass m).re = 0
    · simp [hm]
    · have hm4 : m % 4 = 1 := mass_re_ne_zero_mod_four hm
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [oddChar_apply_nat, twistSign, if_pos hm_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 ho]
  let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) G
  have hL_an : ∀ s, AnalyticAt ℂ L s := fun s => (CuspForm.differentiable_L (by decide : (0 : ℤ) < 2) G).analyticAt s
  have hL_ser : ∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s := by
    intro s hs2
    dsimp only [L]
    have hsum := CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) G (s := s) (by norm_num; exact hs2)
    rw [hw, Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
    rw [← hsum.tsum_eq]
    change (∑' m : ℕ, (qExpansion 1 G).coeff m / (m : ℂ) ^ s) =
      ∑' m : ℕ, LSeries.term ((↑) ∘ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction) s m
    refine tsum_congr fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs2; linarith
      simp [LSeries.term_def, Complex.zero_cpow hs_ne, hq, gaussCoeff, twistSign]
    · rw [LSeries.term_def, if_neg hm.ne', hq m, ← congruent_LFunction_eq_gaussCoeff n hs m]
      rfl
  refine ⟨L, hL_an, hL_ser, ?_⟩
  have hgs_sq : gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (n : ℂ) :=
    gauss_sq_primitive_quadratic hχ_prim hχ_quad
  have hgs_L : gaussSum χ ZMod.stdAddChar * L 1 =
      ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) := by
    change gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0 : ℤ) < 2) G 1 = _
    rw [hV, Finset.mul_sum]
    have hcoef : ∀ j : ZMod n, gaussSum χ ZMod.stdAddChar * ZMod.dft.symm (χ : ZMod n → ℂ) j =
        χ (-1) * χ j := by
      intro j
      rw [dft_symm_primitive_quadratic hχ_prim hχ_quad j]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      calc gaussSum χ ZMod.stdAddChar * (((n : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j)
          = (n : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2 * χ j := by ring
        _ = (n : ℂ)⁻¹ * (χ (-1) * (n : ℂ)) * χ j := by rw [hgs_sq]
        _ = χ (-1) * χ j := by field_simp [hnC]
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j => ?_
    rw [Equiv.neg_apply, ← mul_assoc, hcoef j]
    have hneg_sym : periodSymbol F (-(j.val : ℝ) / (n : ℝ)) =
        periodSymbol F (((-j).val : ℝ) / (n : ℝ)) := by
      simpa only [neg_neg] using reflected_symbol F hw0 (-j)
    have hχ_neg : χ (-1) * χ j = χ (-j) := by rw [← map_mul]; simp
    rw [hχ_neg]
    change χ (-j) * periodSymbol F (-(j.val : ℝ) / (n : ℝ)) =
      χ (-j) * periodSymbol F (((-j).val : ℝ) / (n : ℝ))
    rw [hneg_sym]
  obtain ⟨J, hJ, h0, hT, C, hW⟩ := TunnellFricke.primitive
  obtain ⟨hz0, _, _, _⟩ := TunnellFricke.cusp_rules h0 hT hW
  have hC_eq : C = baseConstant := by
    have e0 := TunnellFricke.symbol_eq_boundary hw0 F hF 0 hJ h0 (A := C) (by simpa [Bound] using hz0)
    rw [← zero_symbol F hF, ← e0]; simp
  have hpair_all : ∀ j : ZMod n, ∃ a : GaussianInt,
      periodSymbol F ((j.val : ℝ) / (n : ℝ)) = (a : ℂ) * baseConstant ∧
      periodSymbol F (-(j.val : ℝ) / (n : ℝ)) = (starRingEnd ℂ) (a : ℂ) * baseConstant := by
    intro j
    let r : ℚ := (j.val : ℚ) / (n : ℚ)
    obtain ⟨a, ha, hb, _⟩ := paired_cusp_values_mod4 h0 hT hW (4 * r)
    have e1 := symbol_eq_boundary hw0 F hF r hJ h0 (A := (a : ℂ) * C) (by simpa [Bound] using ha)
    have e2 := symbol_eq_boundary hw0 F hF (-r) hJ h0 (A := (star a : ℂ) * C) (by simpa [Bound] using hb)
    have hr1 : (r : ℝ) = (j.val : ℝ) / (n : ℝ) := by dsimp [r]; push_cast; rfl
    have hr2 : ((-r : ℚ) : ℝ) = -(j.val : ℝ) / (n : ℝ) := by dsimp [r]; push_cast; ring
    rw [hr1, hC_eq] at e1
    rw [hr2, hC_eq] at e2
    exact ⟨a, e1, e2⟩
  choose a ha1 ha2 using hpair_all
  have hsym : ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) =
      χ (-1) * ∑ j : ZMod n, χ j * periodSymbol F (-(j.val : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j => ?_
    rw [Equiv.neg_apply]
    have hχ_neg : χ (-j) = χ (-1) * χ j := by rw [← map_mul]; simp
    have hχ1_sq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    rw [hχ_neg, ← mul_assoc, ← mul_assoc, hχ1_sq, one_mul]
    congr 1
    exact (reflected_symbol F hw0 j).symm
  have hchi_neg1 : χ (-1) = (jacobiSym (-1) n : ℂ) := by
    simpa using oddChar_apply_int n ho (-1)
  have hperiod_eq : (realPeriod (n : ℝ) : ℂ) = 4 * baseConstant / (Real.sqrt (n : ℝ) : ℂ) := by
    rw [realPeriod_scale n hn_pos, TunnellPeriodEnd.exact_base]
    push_cast; ring
  have hsqn_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k, rfl⟩ := ho; omega
  rcases hmod4 with hn1 | hn3
  · have hχ1 : χ (-1) = 1 := by
      rw [hchi_neg1, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_mod_four, hn1]
      norm_num
    rw [hχ1, one_mul] at hgs_sq hsym
    have hsq_eq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = gaussSum χ ZMod.stdAddChar ^ 2 := by
      rw [hgs_sq]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    obtain ⟨ε, hε, hgs⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (Real.sqrt (n : ℝ) : ℂ) = ε * gaussSum χ ZMod.stdAddChar := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    let S : ℤ := ∑ j : ZMod n, jacobiSym (j.val : ℤ) n * (a j).re
    have hsum_eq : ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) = (S : ℂ) * baseConstant := by
      have h2 : (2 : ℂ) * ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) =
          (2 : ℂ) * ((S : ℂ) * baseConstant) := by
        calc (2 : ℂ) * ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ))
            = (∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ))) +
              (∑ j : ZMod n, χ j * periodSymbol F (-(j.val : ℝ) / (n : ℝ))) := by
                rw [← hsym, two_mul]
          _ = ∑ j : ZMod n, χ j * (periodSymbol F ((j.val : ℝ) / (n : ℝ)) +
                periodSymbol F (-(j.val : ℝ) / (n : ℝ))) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = ∑ j : ZMod n, (jacobiSym (j.val : ℤ) n : ℂ) *
                (((a j : ℂ) + (starRingEnd ℂ) (a j : ℂ)) * baseConstant) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [ha1 j, ha2 j]; change (jacobiSym (j.val : ℤ) n : ℂ) * _ = _; ring
          _ = (2 : ℂ) * ((S : ℂ) * baseConstant) := by
                dsimp [S]
                push_cast
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [gaussian_add_star (a j)]; ring
      exact mul_left_cancel₀ two_ne_zero h2
    refine ⟨ε * S, ?_⟩
    rw [hperiod_eq, Int.cast_mul]
    have hmul : (Real.sqrt (n : ℝ) : ℂ) * L 1 = (ε : ℂ) * (S : ℂ) * baseConstant := by
      rw [hgs, mul_assoc, hgs_L, hsum_eq]; ring
    rw [← mul_div_assoc]
    apply (eq_div_iff hsqn_ne).mpr
    linear_combination 4 * hmul
  · have hχ1 : χ (-1) = -1 := by
      rw [hchi_neg1, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_mod_four, hn3]
      norm_num
    rw [hχ1] at hgs_sq hsym
    have hsq_eq : (I * (Real.sqrt (n : ℝ) : ℂ)) ^ 2 = gaussSum χ ZMod.stdAddChar ^ 2 := by
      rw [hgs_sq, mul_pow, I_sq]
      have hsr : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
      rw [hsr]
    obtain ⟨ε, hε, hgs⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        I * (Real.sqrt (n : ℝ) : ℂ) = ε * gaussSum χ ZMod.stdAddChar := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    let S : ℤ := ∑ j : ZMod n, jacobiSym (j.val : ℤ) n * (a j).im
    have hsum_eq : ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) =
        (S : ℂ) * I * baseConstant := by
      have h2 : (2 : ℂ) * ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ)) =
          (2 : ℂ) * ((S : ℂ) * I * baseConstant) := by
        calc (2 : ℂ) * ∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ))
            = (∑ j : ZMod n, χ j * periodSymbol F ((j.val : ℝ) / (n : ℝ))) -
              (∑ j : ZMod n, χ j * periodSymbol F (-(j.val : ℝ) / (n : ℝ))) := by
                linear_combination hsym
          _ = ∑ j : ZMod n, χ j * (periodSymbol F ((j.val : ℝ) / (n : ℝ)) -
                periodSymbol F (-(j.val : ℝ) / (n : ℝ))) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = ∑ j : ZMod n, (jacobiSym (j.val : ℤ) n : ℂ) *
                (((a j : ℂ) - (starRingEnd ℂ) (a j : ℂ)) * baseConstant) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [ha1 j, ha2 j]; change (jacobiSym (j.val : ℤ) n : ℂ) * _ = _; ring
          _ = (2 : ℂ) * ((S : ℂ) * I * baseConstant) := by
                dsimp [S]
                push_cast
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [gaussian_sub_star (a j)]; ring
      exact mul_left_cancel₀ two_ne_zero h2
    refine ⟨ε * S, ?_⟩
    rw [hperiod_eq, Int.cast_mul]
    have hmulI : I * ((Real.sqrt (n : ℝ) : ℂ) * L 1) = I * ((ε : ℂ) * (S : ℂ) * baseConstant) := by
      calc I * ((Real.sqrt (n : ℝ) : ℂ) * L 1)
          = (I * (Real.sqrt (n : ℝ) : ℂ)) * L 1 := by ring
        _ = (ε : ℂ) * (gaussSum χ ZMod.stdAddChar * L 1) := by rw [hgs]; ring
        _ = (ε : ℂ) * ((S : ℂ) * I * baseConstant) := by rw [hgs_L, hsum_eq]
        _ = I * ((ε : ℂ) * (S : ℂ) * baseConstant) := by ring
    have hmul : (Real.sqrt (n : ℝ) : ℂ) * L 1 = (ε : ℂ) * (S : ℂ) * baseConstant :=
      mul_left_cancel₀ I_ne_zero hmulI
    rw [← mul_div_assoc]
    apply (eq_div_iff hsqn_ne).mpr
    linear_combination 4 * hmul

theorem prime_three_mod_eight_nonvanishing (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧ L 1 ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs : Squarefree p := hp.squarefree
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨H0, hH0, hw0, F, hF, hfc⟩ := TunnellEtaValue.actual_form
  let _ : H0.IsArithmetic := hH0
  let χ := oddChar p ho
  have hχ_prim : χ.IsPrimitive := oddChar_primitive p hs ho
  have hχ_quad : χ.IsQuadratic := oddChar_quadratic p ho
  obtain ⟨H, hH, hw, G, hq_raw, hV⟩ := twist_central_integral (χ : ZMod p → ℂ) hw0 F
  let _ : H.IsArithmetic := hH
  have hq : ∀ m : ℕ, (qExpansion 1 G).coeff m = gaussCoeff p m := by
    intro m
    rw [hq_raw m, hfc m, TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X ^ 8) N))
      (TunnellTruncated.theta_congruence (fun d' N =>
        TunnellBalanced.balanced (TunnellTruncated.trunc d' (Polynomial.X ^ 4)) N))]
    dsimp only [gaussCoeff]
    by_cases hm : (mass m).re = 0
    · simp [hm]
    · have hm4 : m % 4 = 1 := mass_re_ne_zero_mod_four hm
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [oddChar_apply_nat, twistSign, if_pos hm_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 ho]
  let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) G
  have hL_an : ∀ s, AnalyticAt ℂ L s := fun s => (CuspForm.differentiable_L (by decide : (0 : ℤ) < 2) G).analyticAt s
  have hL_ser : ∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s := by
    intro s hs2
    dsimp only [L]
    have hsum := CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) G (s := s) (by norm_num; exact hs2)
    rw [hw, Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
    rw [← hsum.tsum_eq]
    change (∑' m : ℕ, (qExpansion 1 G).coeff m / (m : ℂ) ^ s) =
      ∑' m : ℕ, LSeries.term ((↑) ∘ (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction) s m
    refine tsum_congr fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs2; linarith
      simp [LSeries.term_def, Complex.zero_cpow hs_ne, hq, gaussCoeff, twistSign]
    · rw [LSeries.term_def, if_neg hm.ne', hq m, ← congruent_LFunction_eq_gaussCoeff p hs m]
      rfl
  refine ⟨L, hL_an, hL_ser, ?_⟩
  have hgs_sq : gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (p : ℂ) :=
    gauss_sq_primitive_quadratic hχ_prim hχ_quad
  have hχ1 : χ (-1) = -1 := by
    have h1 : χ (-1) = (jacobiSym (-1) p : ℂ) := by simpa using oddChar_apply_int p ho (-1)
    rw [h1, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_mod_four, show p % 4 = 3 by omega]
    norm_num
  have hgs_L : gaussSum χ ZMod.stdAddChar * L 1 =
      ∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ)) := by
    change gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0 : ℤ) < 2) G 1 = _
    rw [hV, Finset.mul_sum]
    have hcoef : ∀ j : ZMod p, gaussSum χ ZMod.stdAddChar * ZMod.dft.symm (χ : ZMod p → ℂ) j =
        χ (-1) * χ j := by
      intro j
      rw [dft_symm_primitive_quadratic hχ_prim hχ_quad j]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      calc gaussSum χ ZMod.stdAddChar * (((p : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j)
          = (p : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2 * χ j := by ring
        _ = (p : ℂ)⁻¹ * (χ (-1) * (p : ℂ)) * χ j := by rw [hgs_sq]
        _ = χ (-1) * χ j := by field_simp [hpC]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun j => ?_
    rw [Equiv.neg_apply, ← mul_assoc, hcoef j]
    have hneg_sym : periodSymbol F (-(j.val : ℝ) / (p : ℝ)) =
        periodSymbol F (((-j).val : ℝ) / (p : ℝ)) := by
      simpa only [neg_neg] using reflected_symbol F hw0 (-j)
    have hχ_neg : χ (-1) * χ j = χ (-j) := by rw [← map_mul]; simp
    rw [hχ_neg]
    change χ (-j) * periodSymbol F (-(j.val : ℝ) / (p : ℝ)) =
      χ (-j) * periodSymbol F (((-j).val : ℝ) / (p : ℝ))
    rw [hneg_sym]
  obtain ⟨J, hJ, h0, hT, C, hW⟩ := TunnellFricke.primitive
  obtain ⟨hz0, _, _, _⟩ := TunnellFricke.cusp_rules h0 hT hW
  have hC_eq : C = baseConstant := by
    have e0 := TunnellFricke.symbol_eq_boundary hw0 F hF 0 hJ h0 (A := C) (by simpa [Bound] using hz0)
    rw [← zero_symbol F hF, ← e0]; simp
  have hpair_all : ∀ j : ZMod p, ∃ a : GaussianInt,
      periodSymbol F ((j.val : ℝ) / (p : ℝ)) = (a : ℂ) * baseConstant ∧
      periodSymbol F (-(j.val : ℝ) / (p : ℝ)) = (starRingEnd ℂ) (a : ℂ) * baseConstant ∧
      (j ≠ 0 → (a.im : ZMod 4) = 2) := by
    intro j
    let r : ℚ := (j.val : ℚ) / (p : ℚ)
    obtain ⟨a, ha, hb, hmod⟩ := paired_cusp_values_mod4 h0 hT hW (4 * r)
    have e1 := symbol_eq_boundary hw0 F hF r hJ h0 (A := (a : ℂ) * C) (by simpa [Bound] using ha)
    have e2 := symbol_eq_boundary hw0 F hF (-r) hJ h0 (A := (star a : ℂ) * C) (by simpa [Bound] using hb)
    have hr1 : (r : ℝ) = (j.val : ℝ) / (p : ℝ) := by dsimp [r]; push_cast; rfl
    have hr2 : ((-r : ℚ) : ℝ) = -(j.val : ℝ) / (p : ℝ) := by dsimp [r]; push_cast; ring
    rw [hr1, hC_eq] at e1
    rw [hr2, hC_eq] at e2
    refine ⟨a, e1, e2, fun hj0 => ?_⟩
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0' => hj0 (by
      have := ZMod.natCast_zmod_val j; rw [h0'] at this; simpa using this.symm))
    have hj_lt : j.val < p := ZMod.val_lt j
    have hcop_jp : Nat.Coprime j.val p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj_pos hj_lt)).symm
    have hcop_4jp : Nat.Coprime (((4 * j.val : ℕ) : ℤ).natAbs) p := by
      rw [Int.natAbs_natCast]
      exact ((Nat.coprime_two_left.mpr ho).pow_left 2).mul_left hcop_jp
    let q4r : ℚ := { num := ((4 * j.val : ℕ) : ℤ), den := p, den_nz := hp.ne_zero, reduced := hcop_4jp }
    have h4r : 4 * r = q4r := by
      dsimp [r]
      rw [← Rat.num_div_den q4r]
      dsimp [q4r]
      push_cast; ring
    rw [h4r] at hmod
    have him := congrArg Prod.snd hmod
    dsimp [q4r] at him
    rw [him]
    have hp8_z : (p : ZMod 8) = 3 := by
      have : p ≡ 3 [MOD 8] := by rw [Nat.ModEq]; omega
      exact (ZMod.natCast_eq_natCast_iff p 3 8).mpr this
    have h4j_z : (4 * (j.val : ZMod 8)) = 0 ∨ (4 * (j.val : ZMod 8)) = 4 := by
      have : (4 * j.val) % 8 = 0 ∨ (4 * j.val) % 8 = 4 := by omega
      rcases this with h40 | h44
      · left; exact_mod_cast (ZMod.natCast_eq_natCast_iff (4 * j.val) 0 8).mpr (by rw [Nat.ModEq]; omega)
      · right; exact_mod_cast (ZMod.natCast_eq_natCast_iff (4 * j.val) 4 8).mpr (by rw [Nat.ModEq]; omega)
    rw [hp8_z]
    push_cast
    rcases h4j_z with h40 | h44
    · rw [h40]; decide
    · rw [h44]; decide
  choose a ha1 ha2 haim using hpair_all
  have hsym : ∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ)) =
      -(∑ j : ZMod p, χ j * periodSymbol F (-(j.val : ℝ) / (p : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun j => ?_
    rw [Equiv.neg_apply]
    have hχ_neg : χ (-j) = -χ j := by rw [← neg_one_mul, map_mul, hχ1]; ring
    rw [hχ_neg, neg_mul, neg_neg]
    congr 1
    exact (reflected_symbol F hw0 j).symm
  let S : ℤ := ∑ j : ZMod p, jacobiSym (j.val : ℤ) p * (a j).im
  have hsum_eq : ∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ)) =
      (S : ℂ) * I * baseConstant := by
    have h2 : (2 : ℂ) * ∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ)) =
        (2 : ℂ) * ((S : ℂ) * I * baseConstant) := by
      calc (2 : ℂ) * ∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ))
          = (∑ j : ZMod p, χ j * periodSymbol F ((j.val : ℝ) / (p : ℝ))) -
            (∑ j : ZMod p, χ j * periodSymbol F (-(j.val : ℝ) / (p : ℝ))) := by
              linear_combination hsym
        _ = ∑ j : ZMod p, χ j * (periodSymbol F ((j.val : ℝ) / (p : ℝ)) -
              periodSymbol F (-(j.val : ℝ) / (p : ℝ))) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ j : ZMod p, (jacobiSym (j.val : ℤ) p : ℂ) *
              (((a j : ℂ) - (starRingEnd ℂ) (a j : ℂ)) * baseConstant) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [ha1 j, ha2 j]; change (jacobiSym (j.val : ℤ) p : ℂ) * _ = _; ring
        _ = (2 : ℂ) * ((S : ℂ) * I * baseConstant) := by
              dsimp [S]
              push_cast
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [gaussian_sub_star (a j)]; ring
    exact mul_left_cancel₀ two_ne_zero h2
  have ha_neg_im : ∀ j : ZMod p, (a (-j)).im = -(a j).im := by
    intro j
    have h1 := ha1 (-j)
    have h2 := ha2 j
    have h3 : periodSymbol F (((-j).val : ℝ) / (p : ℝ)) = periodSymbol F (-(j.val : ℝ) / (p : ℝ)) := by
      simpa only [neg_neg] using (reflected_symbol F hw0 (-j)).symm
    rw [h3, h2] at h1
    have hcoe : ((a (-j) : GaussianInt) : ℂ) = (starRingEnd ℂ) ((a j : GaussianInt) : ℂ) :=
      mul_right_cancel₀ baseConstant_ne_zero h1.symm
    have him := congrArg Complex.im hcoe
    simp only [GaussianInt.toComplex_def, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.conj_im, mul_one, mul_zero,
      zero_add, add_zero] at him
    exact_mod_cast him
  have hterm_neg : ∀ j : ZMod p,
      jacobiSym ((-j).val : ℤ) p * (a (-j)).im = jacobiSym (j.val : ℤ) p * (a j).im := by
    intro j
    have hχ_neg : χ (-j) = -χ j := by rw [← neg_one_mul, map_mul, hχ1]; ring
    have hjac_neg : jacobiSym ((-j).val : ℤ) p = -jacobiSym (j.val : ℤ) p := by
      have : (jacobiSym ((-j).val : ℤ) p : ℂ) = -(jacobiSym (j.val : ℤ) p : ℂ) := hχ_neg
      exact_mod_cast this
    rw [hjac_neg, ha_neg_im j]; ring
  let half : ℕ := (p - 1) / 2
  let S_half : ℤ := ∑ k ∈ Finset.Icc 1 half, jacobiSym (k : ℤ) p * (a (k : ZMod p)).im
  have hS_eq : S = 2 * S_half := by
    have hsplit : Finset.univ = (Finset.image (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 half)) ∪
        (Finset.image (fun k : ℕ => -(k : ZMod p)) (Finset.Icc 1 half)) ∪ {(0 : ZMod p)} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        Finset.mem_singleton, true_iff]
      by_cases hj : j = 0
      · exact Or.inr hj
      · left
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0' => hj (by
          have := ZMod.natCast_zmod_val j; rw [h0'] at this; simpa using this.symm))
        have hj_lt : j.val < p := ZMod.val_lt j
        by_cases hle : j.val ≤ half
        · left; exact ⟨j.val, ⟨hj_pos, hle⟩, ZMod.natCast_zmod_val j⟩
        · right
          refine ⟨p - j.val, ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.cast_sub hj_lt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
    have hdisj1 : Disjoint (Finset.image (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 half))
        (Finset.image (fun k : ℕ => -(k : ZMod p)) (Finset.Icc 1 half)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp hx2
      rw [Finset.mem_Icc] at hk1 hk2
      have hsum0 : ((k1 + k2 : ℕ) : ZMod p) = 0 := by
        push_cast; linear_combination -heq
      have hdvd : p ∣ k1 + k2 := (ZMod.natCast_eq_zero_iff (k1 + k2) p).mp hsum0
      have hpos : 0 < k1 + k2 := by omega
      have hlt : k1 + k2 < p := by omega
      exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
    have h0not1 : (0 : ZMod p) ∉ Finset.image (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 half) := by
      intro hmem
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Icc] at hk
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp heq
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    have h0not2 : (0 : ZMod p) ∉ Finset.image (fun k : ℕ => -(k : ZMod p)) (Finset.Icc 1 half) := by
      intro hmem
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Icc] at hk
      have heq' : (k : ZMod p) = 0 := by linear_combination -heq
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp heq'
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    have hdisj2 : Disjoint ((Finset.image (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 half)) ∪
        (Finset.image (fun k : ℕ => -(k : ZMod p)) (Finset.Icc 1 half))) {(0 : ZMod p)} := by
      simp [h0not1, h0not2]
    have hinj1 : Set.InjOn (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 half) := by
      intro k1 hk1 k2 hk2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
      have hv1 : (k1 : ZMod p).val = k1 := ZMod.val_natCast_of_lt (by omega)
      have hv2 : (k2 : ZMod p).val = k2 := ZMod.val_natCast_of_lt (by omega)
      rw [← hv1, ← hv2, heq]
    have hinj2 : Set.InjOn (fun k : ℕ => -(k : ZMod p)) (Finset.Icc 1 half) := by
      intro k1 hk1 k2 hk2 heq
      exact hinj1 hk1 hk2 (neg_inj.mp heq)
    dsimp only [S]
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
      ZMod.val_zero, Nat.cast_zero, jacobiSym.zero_left hp.one_lt, zero_mul, add_zero,
      Finset.sum_image hinj1, Finset.sum_image hinj2]
    have h1 : ∑ k ∈ Finset.Icc 1 half, jacobiSym ((k : ZMod p).val : ℤ) p * (a (k : ZMod p)).im = S_half := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [ZMod.val_natCast_of_lt (by omega)]
    have h2 : ∑ k ∈ Finset.Icc 1 half, jacobiSym ((-(k : ZMod p)).val : ℤ) p * (a (-(k : ZMod p))).im = S_half := by
      rw [← h1]
      exact Finset.sum_congr rfl fun k _ => hterm_neg (k : ZMod p)
    rw [h1, h2, two_mul]
  have hShalf_ne : S_half ≠ 0 := by
    intro h0'
    have hmod4 : (S_half : ZMod 4) = 0 := by rw [h0']; simp
    have hsum4 : (S_half : ZMod 4) = 2 := by
      dsimp only [S_half]
      push_cast
      have hterm4 : ∀ k ∈ Finset.Icc 1 half,
          (jacobiSym (k : ℤ) p : ZMod 4) * ((a (k : ZMod p)).im : ZMod 4) = 2 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk0 : (k : ZMod p) ≠ 0 := by
          intro hkz
          have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hkz
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
        have him2 : ((a (k : ZMod p)).im : ZMod 4) = 2 := haim (k : ZMod p) hk0
        have hcop_kp : (k : ℤ).gcd p = 1 := by
          have : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
          rw [Int.gcd_natCast_natCast]; exact this
        have hj_ne0 : jacobiSym (k : ℤ) p ≠ 0 := by
          intro hj0
          exact (jacobiSym.eq_zero_iff_not_coprime.mp hj0) hcop_kp
        rw [him2]
        rcases jacobiSym.trichotomy (k : ℤ) p with h | h | h
        · exact (hj_ne0 h).elim
        · rw [h]; decide
        · rw [h]; decide
      rw [Finset.sum_congr rfl hterm4, Finset.sum_const, Nat.card_Icc]
      have hcard : half + 1 - 1 = half := by omega
      rw [hcard, nsmul_eq_mul]
      have hhalf4 : (half : ZMod 4) = 1 := by
        have : half ≡ 1 [MOD 4] := by rw [Nat.ModEq]; dsimp [half]; omega
        exact (ZMod.natCast_eq_natCast_iff half 1 4).mpr this
      rw [hhalf4]; decide
    rw [hsum4] at hmod4
    exact absurd hmod4 (by decide)
  have hS_ne : (S : ℂ) ≠ 0 := by
    have : S ≠ 0 := by rw [hS_eq]; omega
    exact Int.cast_ne_zero.mpr this
  intro hL1
  rw [hL1, mul_zero, hsum_eq] at hgs_L
  exact mul_ne_zero (mul_ne_zero hS_ne I_ne_zero) baseConstant_ne_zero hgs_L.symm

theorem one_nonvanishing :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((1 : ℕ) : ℚ) ^ 2, 0⟩
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧ L 1 ≠ 0 := by
  obtain ⟨H0, hH0, hw0, F, hF, hfc⟩ := TunnellEtaValue.actual_form
  let _ : H0.IsArithmetic := hH0
  let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) F
  have hL_an : ∀ s, AnalyticAt ℂ L s := fun s => (CuspForm.differentiable_L (by decide : (0 : ℤ) < 2) F).analyticAt s
  have hq : ∀ m : ℕ, (qExpansion 1 F).coeff m = gaussCoeff 1 m := by
    intro m
    rw [hfc m, TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X ^ 8) N))
      (TunnellTruncated.theta_congruence (fun d' N =>
        TunnellBalanced.balanced (TunnellTruncated.trunc d' (Polynomial.X ^ 4)) N))]
    dsimp only [gaussCoeff]
    by_cases hm : (mass m).re = 0
    · simp [hm]
    · have hm4 : m % 4 = 1 := mass_re_ne_zero_mod_four hm
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [twistSign, if_pos hm_odd, Nat.cast_one, jacobiSym.one_left]; simp
  have hL_ser : ∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((1 : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s := by
    intro s hs2
    dsimp only [L]
    have hsum := CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) F (s := s) (by norm_num; exact hs2)
    rw [hw0, Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
    rw [← hsum.tsum_eq]
    change (∑' m : ℕ, (qExpansion 1 F).coeff m / (m : ℂ) ^ s) =
      ∑' m : ℕ, LSeries.term ((↑) ∘ (⟨0, 0, 0, -((1 : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction) s m
    refine tsum_congr fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs2; linarith
      simp [LSeries.term_def, Complex.zero_cpow hs_ne, hq, gaussCoeff, twistSign]
    · rw [LSeries.term_def, if_neg hm.ne', hq m, ← congruent_LFunction_eq_gaussCoeff 1 squarefree_one m]
      rfl
  refine ⟨L, hL_an, hL_ser, ?_⟩
  have hL1 : L 1 = baseConstant := by
    dsimp [L]
    rw [TunnellMellin.central_integral F, ← zero_symbol F hF]
    simp [periodSymbol]
  rw [hL1]
  exact baseConstant_ne_zero

lemma halfplane_unique {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {s : ℂ | (1 / 2 : ℝ) < s.re})
    (hg : AnalyticOnNhd ℂ g {s : ℂ | (1 / 2 : ℝ) < s.re})
    (hagree : ∀ s : ℂ, 2 < s.re → f s = g s) :
    f 1 = g 1 := by
  let U : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change (1 / 2 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hx' : (1 / 2 : ℝ) < x.re := hx
    have hy' : (1 / 2 : ℝ) < y.re := hy
    by_cases ha0 : a = 0
    · subst ha0; nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have h3_mem : (3 : ℂ) ∈ U := by change (1 / 2 : ℝ) < (3 : ℂ).re; norm_num
  have h1_mem : (1 : ℂ) ∈ U := by change (1 / 2 : ℝ) < (1 : ℂ).re; norm_num
  have hev : f =ᶠ[𝓝 (3 : ℂ)] g := by
    have hopen : IsOpen {s : ℂ | (2 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (3 : ℂ) ∈ {s : ℂ | (2 : ℝ) < s.re} := by change (2 : ℝ) < (3 : ℂ).re; norm_num
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact hagree s hs
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU_conn h3_mem hev h1_mem

end TunnellOddPeriod

namespace TunnellPrimeCount
/-- Existence of a positive representation `p = 2 * x² + y²` for every prime `p ≡ 3 (mod 8)`,
via `ZMod.exists_sq_eq_neg_two_iff` and Thue's pigeonhole lemma. -/
lemma exists_two_mul_sq_add_sq_of_prime_mod_eight_eq_three {p : ℕ}
    (hp : p.Prime) (hp3 : p % 8 = 3) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2 * x ^ 2 + y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr (Or.inr hp3)
  let K : ℕ := Nat.sqrt p + 1
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin K × Fin K) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  let f : Fin K × Fin K → ZMod p := fun q => a * (q.1 : ZMod p) + (q.2 : ZMod p)
  obtain ⟨q₁, q₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let dx : ℤ := (q₁.1 : ℤ) - (q₂.1 : ℤ)
  let dy : ℤ := (q₁.2 : ℤ) - (q₂.2 : ℤ)
  have hneq : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! hboth
    apply hne
    ext <;> omega
  let u : ℕ := dx.natAbs
  let v : ℕ := dy.natAbs
  have huv_pos : 0 < u ∨ 0 < v := by
    rcases hneq with hx | hy
    · left; exact Int.natAbs_pos.mpr hx
    · right; exact Int.natAbs_pos.mpr hy
  have hu_le : u ≤ Nat.sqrt p := by
    have h1 : (q₁.1 : ℕ) < K := q₁.1.isLt
    have h2 : (q₂.1 : ℕ) < K := q₂.1.isLt
    dsimp [u, dx, K] at *
    omega
  have hv_le : v ≤ Nat.sqrt p := by
    have h1 : (q₁.2 : ℕ) < K := q₁.2.isLt
    have h2 : (q₂.2 : ℕ) < K := q₂.2.isLt
    dsimp [v, dy, K] at *
    omega
  have hu_sq : u ^ 2 < p := by
    have hle : u ^ 2 ≤ p := by
      calc u ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hu_le 2
        _ ≤ p := Nat.sqrt_le' p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdvd : u ∣ p := ⟨u, by rw [← sq, heq]⟩
    rcases hp.eq_one_or_self_of_dvd u hdvd with hu1 | hup
    · rw [hu1] at heq; omega
    · rw [hup] at heq; have : 1 < p := hp.one_lt; nlinarith
  have hv_sq : v ^ 2 < p := by
    have hle : v ^ 2 ≤ p := by
      calc v ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hv_le 2
        _ ≤ p := Nat.sqrt_le' p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdvd : v ∣ p := ⟨v, by rw [← sq, heq]⟩
    rcases hp.eq_one_or_self_of_dvd v hdvd with hv1 | hvp
    · rw [hv1] at heq; omega
    · rw [hvp] at heq; have : 1 < p := hp.one_lt; nlinarith
  have hzmod : ((2 * u ^ 2 + v ^ 2 : ℕ) : ZMod p) = 0 := by
    have h1 : a * (dx : ZMod p) = -(dy : ZMod p) := by
      dsimp [dx, dy]
      push_cast
      have h0 : a * (q₁.1 : ZMod p) + (q₁.2 : ZMod p) =
          a * (q₂.1 : ZMod p) + (q₂.2 : ZMod p) := hfeq
      linear_combination h0
    have h2 : (a * a) * (dx : ZMod p) ^ 2 = (dy : ZMod p) ^ 2 := by
      calc (a * a) * (dx : ZMod p) ^ 2 = (a * (dx : ZMod p)) ^ 2 := by ring
        _ = (-(dy : ZMod p)) ^ 2 := by rw [h1]
        _ = (dy : ZMod p) ^ 2 := by ring
    rw [← ha] at h2
    have h3 : (2 * dx ^ 2 + dy ^ 2 : ZMod p) = 0 := by linear_combination -h2
    have hcast : ((2 * u ^ 2 + v ^ 2 : ℕ) : ZMod p) = (2 * dx ^ 2 + dy ^ 2 : ZMod p) := by
      have hu2 : (u : ℤ) ^ 2 = dx ^ 2 := Int.natAbs_sq dx
      have hv2 : (v : ℤ) ^ 2 = dy ^ 2 := Int.natAbs_sq dy
      have hZ : ((2 * u ^ 2 + v ^ 2 : ℕ) : ℤ) = 2 * dx ^ 2 + dy ^ 2 := by
        push_cast
        rw [hu2, hv2]
      rw [← Int.cast_natCast, hZ]
      push_cast
      rfl
    rw [hcast]
    exact h3
  have hdvd : p ∣ 2 * u ^ 2 + v ^ 2 := (ZMod.natCast_eq_zero_iff (2 * u ^ 2 + v ^ 2) p).mp hzmod
  have hpos : 0 < 2 * u ^ 2 + v ^ 2 := by
    rcases huv_pos with hu | hv <;> nlinarith
  have hlt : 2 * u ^ 2 + v ^ 2 < 3 * p := by omega
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    by_contra! hmle
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hm3 : m < 3 := by nlinarith
  have hm_bounds : m = 1 ∨ m = 2 := by omega
  have hpos_of_eq : ∀ a b : ℕ, 2 * a ^ 2 + b ^ 2 = p → 0 < a ∧ 0 < b := by
    intro a b hab
    constructor
    · by_contra! ha0
      have : a = 0 := by omega
      subst a
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hab
      have hbdvd : b ∣ p := ⟨b, by rw [← sq, hab]⟩
      rcases hp.eq_one_or_self_of_dvd b hbdvd with rfl | rfl
      · omega
      · nlinarith [hp.one_lt]
    · by_contra! hb0
      have : b = 0 := by omega
      subst b
      omega
  rcases hm_bounds with rfl | rfl
  · rw [mul_one] at hm
    obtain ⟨hup, hvp⟩ := hpos_of_eq u v hm
    exact ⟨u, v, hup, hvp, hm⟩
  · have hv_even : 2 ∣ v := by
      have h2v2 : 2 ∣ v ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp2_dvd_self_of_sq h2v2
    rcases hv_even with ⟨w, hw⟩
    rw [hw] at hm
    have h4w : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
    have hwu : 2 * w ^ 2 + u ^ 2 = p := by linarith
    obtain ⟨hwp, hup⟩ := hpos_of_eq w u hwu
    exact ⟨w, u, hwp, hup, hwu⟩
where
  hp2_dvd_self_of_sq {v : ℕ} (h : 2 ∣ v ^ 2) : 2 ∣ v :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two h

/-- Uniqueness of the positive representation `p = 2 * x² + y²` for any odd prime `p`. -/
lemma unique_two_mul_sq_add_sq_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (h₁ : 2 * x₁ ^ 2 + y₁ ^ 2 = p) (h₂ : 2 * x₂ ^ 2 + y₂ ^ 2 = p) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let A : ℤ := (x₁ : ℤ) * y₂ - (x₂ : ℤ) * y₁
  let B : ℤ := (x₁ : ℤ) * y₂ + (x₂ : ℤ) * y₁
  have hz₁ : 2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = p := by exact_mod_cast h₁
  have hz₂ : 2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = p := by exact_mod_cast h₂
  have hBpos : 0 < B := by positivity
  have hidB : ((y₁ : ℤ) * y₂ - 2 * x₁ * x₂) ^ 2 + 2 * B ^ 2 = (p : ℤ) ^ 2 := by
    have hprod : (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) = (p : ℤ) ^ 2 := by
      rw [hz₁, hz₂, sq]
    dsimp [B]
    linarith [hprod]
  have hidA : ((y₁ : ℤ) * y₂ + 2 * x₁ * x₂) ^ 2 + 2 * A ^ 2 = (p : ℤ) ^ 2 := by
    have hprod : (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) = (p : ℤ) ^ 2 := by
      rw [hz₁, hz₂, sq]
    dsimp [A]
    linarith [hprod]
  have hdvd : (p : ℤ) ∣ A * B := by
    refine ⟨(x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2, ?_⟩
    dsimp [A, B]
    nlinarith [hz₁, hz₂]
  have hB_lt : B < p := by
    have hB2 : 2 * B ^ 2 ≤ (p : ℤ) ^ 2 := by linarith [sq_nonneg ((y₁ : ℤ) * y₂ - 2 * x₁ * x₂)]
    nlinarith [show (0 : ℤ) < p by omega]
  have hB_not_dvd : ¬ (p : ℤ) ∣ B := by
    intro ⟨k, hk⟩
    have hk0 : 0 < k := by nlinarith
    nlinarith
  have hdvdA : (p : ℤ) ∣ A := (hpZ.dvd_or_dvd hdvd).resolve_right hB_not_dvd
  have hA_lt : A ^ 2 < (p : ℤ) ^ 2 := by
    have hA2 : 2 * A ^ 2 ≤ (p : ℤ) ^ 2 := by linarith [sq_nonneg ((y₁ : ℤ) * y₂ + 2 * x₁ * x₂)]
    nlinarith [show (0 : ℤ) < p by omega]
  have hA0 : A = 0 := by
    rcases hdvdA with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 1 ≤ k ^ 2 := by
        rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with hk1 | hk1 <;> nlinarith only [hk1]
      rw [hk, mul_pow] at hA_lt
      nlinarith only [hA_lt, h1, show (0 : ℤ) < p by omega]
    simp [hk, hk0]
  have hxy : (x₁ : ℤ) * y₂ = (x₂ : ℤ) * y₁ := by linarith [show A = (x₁ : ℤ) * y₂ - (x₂ : ℤ) * y₁ from rfl]
  have hy_sq : (p : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) * (y₂ : ℤ) ^ 2 := by
    calc (p : ℤ) * (y₁ : ℤ) ^ 2 = (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) * (y₁ : ℤ) ^ 2 := by rw [hz₂]
      _ = 2 * ((x₂ : ℤ) * y₁) ^ 2 + ((y₁ : ℤ) * y₂) ^ 2 := by ring
      _ = 2 * ((x₁ : ℤ) * y₂) ^ 2 + ((y₁ : ℤ) * y₂) ^ 2 := by rw [hxy]
      _ = (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (y₂ : ℤ) ^ 2 := by ring
      _ = (p : ℤ) * (y₂ : ℤ) ^ 2 := by rw [hz₁]
  have hy_eq_sq : (y₁ : ℤ) ^ 2 = (y₂ : ℤ) ^ 2 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hy_sq
  have hy_eq : y₁ = y₂ := by
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg y₁) (Nat.cast_nonneg y₂)).mp hy_eq_sq
  have hx_eq : x₁ = x₂ := by
    have : (x₁ : ℤ) * y₁ = (x₂ : ℤ) * y₁ := by simpa [hy_eq] using hxy
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hy₁.ne') this
  exact ⟨hx_eq, hy_eq⟩

/-- For any prime `p ≡ 3 (mod 8)` and any multiple `c` of `8`, the finite ternary set
`{t : ℤ × ℤ × ℤ | p = 2 * t.1² + t.2.1² + c * t.2.2²}` has cardinality congruent to `4` mod `8`. -/
lemma card_mod_eight_eq_four_of_prime_mod_eight_eq_three {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp3 : p % 8 = 3) (hc : (8 : ℤ) ∣ c)
    (hfin : ({t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}).Finite) :
    ({t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}).ncard % 8 = 4 := by
  let S : Set (ℤ × ℤ × ℤ) :=
    {t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := exists_two_mul_sq_add_sq_of_prime_mod_eight_eq_three hp hp3
  have hxy₀Z : (p : ℤ) = 2 * (x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2 := by exact_mod_cast hxy₀.symm
  have hmem_coords : ∀ {x y z : ℤ}, (x, y, z) ∈ S → x ≠ 0 ∧ y ≠ 0 := by
    intro x y z hmem
    have heq : (p : ℤ) = 2 * x ^ 2 + y ^ 2 + c * z ^ 2 := hmem
    have hy_odd : y % 2 ≠ 0 := by
      intro hy0
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, y = 2 * m := ⟨y / 2, by omega⟩
      rcases hc with ⟨k, rfl⟩
      have hp2 : (p : ℤ) = 2 * (x ^ 2 + 2 * m ^ 2 + 4 * k * z ^ 2) := by rw [heq]; ring
      omega
    have hy_ne : y ≠ 0 := fun h => by simp [h] at hy_odd
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst x
      rcases hc with ⟨k, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, y = 2 * m + 1 := ⟨(y - 1) / 2, by omega⟩
      have hy_sq_mod8 : ∃ Q : ℤ, (2 * m + 1) ^ 2 = 8 * Q + 1 := by
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with hm0 | hm1
        · obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r := ⟨m / 2, by omega⟩
          exact ⟨2 * r ^ 2 + r, by ring⟩
        · obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
          exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩
      obtain ⟨Q, hQ⟩ := hy_sq_mod8
      have hp8 : (p : ℤ) = 8 * (Q + k * z ^ 2) + 1 := by
        calc (p : ℤ) = 2 * (0 : ℤ) ^ 2 + (2 * m + 1) ^ 2 + (8 * k) * z ^ 2 := heq
          _ = (8 * Q + 1) + 8 * (k * z ^ 2) := by rw [hQ]; ring
          _ = 8 * (Q + k * z ^ 2) + 1 := by ring
      omega
    exact ⟨hx_ne, hy_ne⟩
  let S₀ : Set (ℤ × ℤ × ℤ) := {t ∈ S | t.2.2 = 0}
  let S₁ : Set (ℤ × ℤ × ℤ) := {t ∈ S | t.2.2 ≠ 0}
  have hS_split : S = S₀ ∪ S₁ := by
    ext t
    simp [S₀, S₁]
    tauto
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    intro t ht0 ht1
    exact ht1.2 ht0.2
  have hS₀_eq : S₀ = ({((x₀ : ℤ), (y₀ : ℤ), 0), (-(x₀ : ℤ), (y₀ : ℤ), 0),
      ((x₀ : ℤ), -(y₀ : ℤ), 0), (-(x₀ : ℤ), -(y₀ : ℤ), 0)} : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [S₀, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, rfl⟩
      obtain ⟨hx_ne, hy_ne⟩ := hmem_coords hmem
      have hpos : 0 < x.natAbs ∧ 0 < y.natAbs :=
        ⟨Int.natAbs_pos.mpr hx_ne, Int.natAbs_pos.mpr hy_ne⟩
      have heqZ : (p : ℤ) = 2 * x ^ 2 + y ^ 2 + c * 0 ^ 2 := hmem
      have heqN : 2 * x.natAbs ^ 2 + y.natAbs ^ 2 = p := by
        have : 2 * (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 = p := by
          rw [Int.natAbs_sq, Int.natAbs_sq]
          linarith
        exact_mod_cast this
      obtain ⟨hx_eq, hy_eq⟩ :=
        unique_two_mul_sq_add_sq_of_prime hp (by omega) hpos.1 hpos.2 hx₀ hy₀ heqN hxy₀
      rcases Int.natAbs_eq x with hx1 | hx2 <;> rcases Int.natAbs_eq y with hy1 | hy2
      · left; exact ⟨by rw [hx1, hx_eq], by rw [hy1, hy_eq], rfl⟩
      · right; right; left; exact ⟨by rw [hx1, hx_eq], by rw [hy2, hy_eq], rfl⟩
      · right; left; exact ⟨by rw [hx2, hx_eq], by rw [hy1, hy_eq], rfl⟩
      · right; right; right; exact ⟨by rw [hx2, hx_eq], by rw [hy2, hy_eq], rfl⟩
    · intro hcases
      have hsq : ∀ (a b : ℤ), a ^ 2 = (x₀ : ℤ) ^ 2 → b ^ 2 = (y₀ : ℤ) ^ 2 →
          ((a, b, (0 : ℤ)) ∈ S ∧ (0 : ℤ) = 0) := by
        intro a b ha hb
        refine ⟨?_, rfl⟩
        change (p : ℤ) = 2 * a ^ 2 + b ^ 2 + c * 0 ^ 2
        rw [ha, hb]
        linarith [hxy₀Z]
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hsq _ _ rfl rfl
      · exact hsq _ _ (neg_sq _) rfl
      · exact hsq _ _ rfl (neg_sq _)
      · exact hsq _ _ (neg_sq _) (neg_sq _)
  have hx₀0 : (x₀ : ℤ) ≠ 0 := by omega
  have hy₀0 : (y₀ : ℤ) ≠ 0 := by omega
  have hS₀_card : S₀.ncard = 4 := by
    rw [hS₀_eq]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp; omega
    · simp; omega
    · simp; omega
  let P : Set (ℤ × ℤ × ℤ) := {t ∈ S₁ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2}
  have hP_fin : P.Finite := hfin.subset fun _ h => h.1.1
  have hS₁_card : S₁.ncard = 8 * P.ncard := by
    let e : S₁ ≃ P × (Bool × Bool × Bool) :=
      { toFun := fun a =>
          (⟨(|a.1.1|, |a.1.2.1|, |a.1.2.2|),
            ⟨by change (p : ℤ) = 2 * |a.1.1| ^ 2 + |a.1.2.1| ^ 2 + c * |a.1.2.2| ^ 2
                rw [sq_abs, sq_abs, sq_abs]; exact a.2.1,
             abs_ne_zero.mpr a.2.2⟩,
            abs_pos.mpr (hmem_coords a.2.1).1,
            abs_pos.mpr (hmem_coords a.2.1).2,
            abs_pos.mpr a.2.2⟩,
            (decide (a.1.1 < 0), decide (a.1.2.1 < 0), decide (a.1.2.2 < 0)))
        invFun := fun ⟨pt, sx, sy, sz⟩ =>
          ⟨(cond sx (-pt.1.1) pt.1.1,
            cond sy (-pt.1.2.1) pt.1.2.1,
            cond sz (-pt.1.2.2) pt.1.2.2),
            ⟨by change (p : ℤ) = 2 * (cond sx (-pt.1.1) pt.1.1) ^ 2 +
                  (cond sy (-pt.1.2.1) pt.1.2.1) ^ 2 +
                  c * (cond sz (-pt.1.2.2) pt.1.2.2) ^ 2
                have hxsq : (cond sx (-pt.1.1) pt.1.1) ^ 2 = pt.1.1 ^ 2 := by cases sx <;> simp
                have hysq : (cond sy (-pt.1.2.1) pt.1.2.1) ^ 2 = pt.1.2.1 ^ 2 := by cases sy <;> simp
                have hzsq : (cond sz (-pt.1.2.2) pt.1.2.2) ^ 2 = pt.1.2.2 ^ 2 := by cases sz <;> simp
                rw [hxsq, hysq, hzsq]; exact pt.2.1.1,
             by have hzp : pt.1.2.2 ≠ 0 := pt.2.2.2.2.ne'
                cases sz <;> simp [hzp]⟩⟩
        left_inv := fun ⟨⟨x, y, z⟩, hmem, hz⟩ => by
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · by_cases hx : x < 0
            · simp [hx, abs_of_neg hx]
            · simp [hx, abs_of_nonneg (by omega : 0 ≤ x)]
          · by_cases hy : y < 0
            · simp [hy, abs_of_neg hy]
            · simp [hy, abs_of_nonneg (by omega : 0 ≤ y)]
          · by_cases hz' : z < 0
            · simp [hz', abs_of_neg hz']
            · simp [hz', abs_of_nonneg (by omega : 0 ≤ z)]
        right_inv := fun ⟨⟨⟨x, y, z⟩, hS₁, hx, hy, hz⟩, (sx, sy, sz)⟩ => by
          change 0 < x at hx
          change 0 < y at hy
          change 0 < z at hz
          refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) (Prod.ext ?_ (Prod.ext ?_ ?_))
          · cases sx
            · exact abs_of_pos hx
            · exact (abs_neg x).trans (abs_of_pos hx)
          · cases sy
            · exact abs_of_pos hy
            · exact (abs_neg y).trans (abs_of_pos hy)
          · cases sz
            · exact abs_of_pos hz
            · exact (abs_neg z).trans (abs_of_pos hz)
          · cases sx
            · exact decide_eq_false (not_lt.mpr hx.le)
            · exact decide_eq_true (neg_lt_zero.mpr hx)
          · cases sy
            · exact decide_eq_false (not_lt.mpr hy.le)
            · exact decide_eq_true (neg_lt_zero.mpr hy)
          · cases sz
            · exact decide_eq_false (not_lt.mpr hz.le)
            · exact decide_eq_true (neg_lt_zero.mpr hz) }
    have hcard_eq : S₁.ncard = Nat.card S₁ := (Nat.card_coe_set_eq S₁).symm
    have hPcard_eq : P.ncard = Nat.card P := (Nat.card_coe_set_eq P).symm
    rw [hcard_eq, hPcard_eq, Nat.card_congr e, Nat.card_prod]
    have hbool : Nat.card (Bool × Bool × Bool) = 8 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hbool, mul_comm]
  have hS_card : S.ncard = S₀.ncard + S₁.ncard := by
    rw [hS_split]
    exact Set.ncard_union_eq hS_disj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)
  rw [hS_card, hS₀_card, hS₁_card]
  omega

end TunnellPrimeCount


theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R1.H2 := by
  intro p hp hp8
  obtain ⟨L, hLan, hLser, hLne⟩ := TunnellOddPeriod.prime_three_mod_eight_nonvanishing p hp hp8
  refine ⟨L, hLan, hLser, hLne, ?_⟩
  have hA : (CongruentNumber.A p).ncard % 8 = 4 :=
    TunnellPrimeCount.card_mod_eight_eq_four_of_prime_mod_eight_eq_three (c := 32) hp hp8
      ⟨4, by norm_num⟩ (OMA.R_CongruentNumber_Tunnell_odd_R2.A_finite p)
  have hB : (CongruentNumber.B p).ncard % 8 = 4 :=
    TunnellPrimeCount.card_mod_eight_eq_four_of_prime_mod_eight_eq_three (c := 8) hp hp8
      ⟨1, by norm_num⟩ (OMA.R_CongruentNumber_Tunnell_odd_R2.B_finite p)
  omega

