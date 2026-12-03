import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1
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


theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H2 := by
  intro d hs h5 L hdiff hLser
  have hnot4 : ¬ (2 * 2 : ℕ) ∣ d := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have hmod8 : (d % 8 = 5 ∨ d % 8 = 7) ∨ d % 8 = 6 := by omega
  have hvanish : ∀ {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic] (G : CuspForm H 2) {N : ℕ},
      0 < N →
      (∀ t : ℝ, 0 < t →
        G (UpperHalfPlane.ofComplex (Complex.I * (((N : ℕ) * t : ℝ)⁻¹ : ℝ))) =
          -((N : ℕ) : ℂ) * (t : ℂ) ^ 2 * G (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) →
      ModularForm.L (by decide : (0 : ℤ) < 2) G 1 = 0 := by
    intro H _ G N hN hfr
    have hfeq := TunnellOddFEQ.mellin_odd_feq G hN hfr 1 (by norm_num) (by norm_num)
    dsimp only at hfeq
    rw [show (2 : ℂ) - 1 = 1 by norm_num] at hfeq
    set C : ℂ := (N : ℂ) ^ ((1 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1
    have hΛ0 : C * ModularForm.L (by decide : (0 : ℤ) < 2) G 1 = 0 := by
      have : 2 * (C * ModularForm.L (by decide : (0 : ℤ) < 2) G 1) = 0 := by linear_combination hfeq
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hC0 : C ≠ 0 := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hpi0 : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact mul_ne_zero
        (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hN0))
          (Complex.cpow_ne_zero_iff.mpr (.inl hpi0)))
        (by simp [Complex.Gamma_one])
    exact (mul_eq_zero.mp hΛ0).resolve_left hC0
  rcases hmod8 with hodd8 | heven6
  · have ho : Odd d := Nat.odd_iff.mpr (by omega)
    obtain ⟨H, hH, hw, G, hq, hfr⟩ := TunnellOddFEQ.twisted_cuspForm_odd d hs ho
    letI : H.IsArithmetic := hH
    have hL_eq : L = ModularForm.L (by decide : (0 : ℤ) < 2) G :=
      TunnellOddFEQ.entire_eq_modular_L hs hw G hq hdiff hLser
    have hchi : jacobiSym (-32) d = -1 := by
      have h32 : (-32 : ℤ) = (-1) * (2 ^ 5) := by norm_num
      rw [h32, jacobiSym.mul_left, jacobiSym.pow_left,
        jacobiSym.at_neg_one ho, jacobiSym.at_two ho,
        ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight]
      rcases hodd8 with h5_ | h7_
      · rw [show d % 4 = 1 by omega, h5_]; decide
      · rw [show d % 4 = 3 by omega, h7_]; decide
    rw [hL_eq]
    apply hvanish G (N := 32 * d ^ 2) (by have := Nat.pos_of_ne_zero hs.ne_zero; positivity)
    intro t ht
    have h1 := hfr t ht
    rw [hchi] at h1
    push_cast at h1 ⊢
    simpa [mul_assoc] using h1
  · obtain ⟨m, hm⟩ : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    subst hm
    have hsm : Squarefree m := hs.squarefree_of_dvd (dvd_mul_left m 2)
    have hom : Odd m := Nat.odd_iff.mpr (by omega)
    have hm4 : m % 4 = 3 := by omega
    obtain ⟨H, hH, hw, G, hq, hfr⟩ := TunnellOddFEQ.twisted_cuspForm_even m hsm hom
    letI : H.IsArithmetic := hH
    have hL_eq : L = ModularForm.L (by decide : (0 : ℤ) < 2) G :=
      TunnellOddFEQ.entire_eq_modular_L hs hw G hq hdiff hLser
    have hchi : jacobiSym (-64) m = -1 := by
      have h64 : (-64 : ℤ) = (-1) * (2 ^ 6) := by norm_num
      rw [h64, jacobiSym.mul_left, jacobiSym.pow_left,
        jacobiSym.at_neg_one hom, jacobiSym.at_two hom,
        ZMod.χ₄_nat_mod_four, hm4]
      have hsq : ZMod.χ₈ (m : ℕ) ^ 6 = 1 := by
        rw [ZMod.χ₈_nat_mod_eight]
        have : m % 8 = 3 ∨ m % 8 = 7 := by omega
        rcases this with h3 | h7
        · rw [h3]; decide
        · rw [h7]; decide
      rw [hsq]
      decide
    rw [hL_eq]
    apply hvanish G (N := 64 * m ^ 2) (by have := Nat.pos_of_ne_zero hsm.ne_zero; positivity)
    intro t ht
    have h1 := hfr t ht
    rw [hchi] at h1
    push_cast at h1 ⊢
    simpa [mul_assoc] using h1

