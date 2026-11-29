import OMAStatements.S_mo_287560
import Mathlib

/-!
Proof of the claim of MathOverflow 287560.

* Two-root formula: whenever `t + u = 2y` and `t u = -a` in a commutative ring, the image of
  `P_n^{(a)}` under `X ↦ y` satisfies `2 P_n(y) = t^n + u^n` (both `t` and `u` are roots of
  `z^2 = 2yz + a`).
* `n` prime: adjoin `s` with `s^2 = x^2 + a` to `(ZMod n)[x]`; with `t, u = x ± s`, Frobenius gives
  `2 P_n = (x+s)^n + (x-s)^n = 2x^n`.
* `n` odd composite: substitute `x = (T - a T⁻¹)/2` in Laurent polynomials over `ZMod n`
  (`t = T`, `u = -a T⁻¹`). The congruence becomes `(U^2 - a)^n = 2^(n-1) (U^(2n) + (-a)^n)` in
  `(ZMod n)[U]`; the coefficient of `U^(2p)`, `p` the least prime factor of `n`, gives
  `n ∣ C(n, p)`, impossible since `C(n-1, p-1) ≡ 1 (mod p)` by Lucas.
* `n` even: modulo 2 the recurrence is `P_{k+2} ≡ P_k` (as `a` is odd), so `P_n(0) ≡ 1`,
  while `0^n = 0`.
-/

open Polynomial OMA.S_mo_287560

namespace OMA.MO287560

theorem P_add_two (a : ℤ) (n : ℕ) : P a (n + 2) = 2 * X * P a (n + 1) + C a * P a n := by
  simp [P]

theorem key {A : Type*} [CommRing A] (a : ℤ) (g : ℤ[X] →+* A) (t u : A)
    (hy : t + u = 2 * g X) (htu : t * u = -(a : A)) :
    ∀ n, 2 * g (P a n) = t ^ n + u ^ n := by
  have hC : g (C a) = (a : A) := by
    have := RingHom.congr_fun (RingHom.ext_int (g.comp C) (Int.castRingHom A)) a
    simpa using this
  have h : ∀ n, 2 * g (P a n) = t ^ n + u ^ n ∧
      2 * g (P a (n + 1)) = t ^ (n + 1) + u ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [P]
      · simp [P, hy]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * g (P a (n + 2)) = t ^ (n + 2) + u ^ (n + 2)
      rw [P_add_two]
      simp only [map_add, map_mul, map_ofNat, hC]
      linear_combination (2 * g X) * ih.2 + (a : A) * ih.1 - (t ^ (n + 1) + u ^ (n + 1)) * hy +
        (t ^ n + u ^ n) * htu
  exact fun n => (h n).1

theorem unit_of_gcd (a : ℤ) (n : ℕ) (h : Int.gcd a n = 1) : IsUnit (a : ZMod n) := by
  have e := congrArg (Int.cast : ℤ → ZMod n) (Int.gcd_eq_gcd_ab a n)
  rw [h] at e
  push_cast at e
  rw [ZMod.natCast_self, zero_mul, add_zero] at e
  exact IsUnit.of_mul_eq_one _ e.symm

theorem prime_dir (a : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (P a p).map (Int.castRingHom (ZMod p)) = X ^ p := by
  obtain ⟨f, hf⟩ : ∃ f : (ZMod p)[X][X], f = X ^ 2 - C (X ^ 2 + C ((a : ZMod p))) := ⟨_, rfl⟩
  have hdeg : f.degree ≠ 0 := by
    rw [hf, degree_X_pow_sub_C (by norm_num)]
    exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
  have hinj : Function.Injective (AdjoinRoot.of f) := AdjoinRoot.of.injective_of_degree_ne_zero hdeg
  haveI : Nontrivial (AdjoinRoot f) :=
    ⟨⟨AdjoinRoot.of f 0, AdjoinRoot.of f 1, fun h => zero_ne_one (hinj h)⟩⟩
  haveI : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  have hs : AdjoinRoot.root f ^ 2 = AdjoinRoot.of f X ^ 2 + (a : AdjoinRoot f) := by
    have hmk : AdjoinRoot.mk f (X ^ 2 - C (X ^ 2 + C ((a : ZMod p)))) = 0 := by
      rw [← hf]; exact AdjoinRoot.mk_self
    simp [AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hmk
    linear_combination hmk
  let g : ℤ[X] →+* AdjoinRoot f :=
    (AdjoinRoot.of f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hgX : g X = AdjoinRoot.of f X := by simp [g]
  have hk := key a g (AdjoinRoot.of f X + AdjoinRoot.root f) (AdjoinRoot.of f X - AdjoinRoot.root f)
    (by rw [hgX]; ring) (by linear_combination -hs) p
  have h2 : (2 : AdjoinRoot f) * g (P a p) = 2 * g (X ^ p) := by
    rw [hk, map_pow, hgX, add_pow_char, sub_pow_char]
    ring
  have h2p : IsUnit (2 : ZMod p) := by
    refine Ne.isUnit ?_
    intro h0
    have : p ∣ 2 := by
      have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      exact (ZMod.natCast_eq_zero_iff 2 p).mp h0'
    have hle := Nat.le_of_dvd (by norm_num) this
    have := hp.out.two_le
    omega
  have h2u : IsUnit (2 : AdjoinRoot f) := by
    have := h2p.map (algebraMap (ZMod p) (AdjoinRoot f))
    rwa [map_ofNat] at this
  have h3 : g (P a p) = g (X ^ p) := h2u.mul_left_cancel h2
  apply hinj
  simpa [g] using h3

theorem not_dvd_choose (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hn : 0 < n) :
    ¬ n ∣ n.choose p := by
  intro hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp2 := hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e := Nat.add_one_mul_choose_eq m q
  obtain ⟨r, hr⟩ := hd
  rw [hr, mul_assoc] at e
  have hc : m.choose q = r * (q + 1) := Nat.eq_of_mul_eq_mul_left (by omega) e
  have hdvd : (q + 1) ∣ m.choose q := ⟨r, by rw [hc, mul_comm]⟩
  haveI := Fact.mk hp
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := q) (p := q + 1)
  have h1 : (m + 1) ≡ 0 [MOD q + 1] := Nat.modEq_zero_iff_dvd.mpr hpn
  have h2 : (q + 1) ≡ 0 [MOD q + 1] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h3 : m ≡ q [MOD q + 1] := Nat.ModEq.add_right_cancel' 1 (h1.trans h2.symm)
  have hq1 : q % (q + 1) = q := Nat.mod_eq_of_lt (by omega)
  have hm : m % (q + 1) = q := by
    have : m % (q + 1) = q % (q + 1) := h3
    rw [this, hq1]
  have hq2 : q / (q + 1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hm, hq1, hq2, Nat.choose_self, Nat.choose_zero_right, mul_one] at hl
  have h0 : m.choose q ≡ 0 [MOD q + 1] := Nat.modEq_zero_iff_dvd.mpr hdvd
  have h01 : 0 ≡ 1 [MOD q + 1] := h0.symm.trans hl
  unfold Nat.ModEq at h01
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h01
  exact absurd h01 (by norm_num)

theorem comp_dir (a : ℤ) (n : ℕ) (hodd : Odd n) (hnp : ¬ n.Prime) (h3 : 3 ≤ n)
    (ha : IsUnit (a : ZMod n)) (h : (P a n).map (Int.castRingHom (ZMod n)) = X ^ n) : False := by
  have h2 : IsUnit (2 : ZMod n) := by
    have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hodd)).isUnit
    rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
    exact this
  obtain ⟨v, hv⟩ := h2.exists_right_inv
  obtain ⟨t, ht⟩ : ∃ t : LaurentPolynomial (ZMod n), t = LaurentPolynomial.T 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : LaurentPolynomial (ZMod n),
      u = -(a : LaurentPolynomial (ZMod n)) * LaurentPolynomial.T (-1) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : LaurentPolynomial (ZMod n),
      y = (t + u) * algebraMap (ZMod n) _ v := ⟨_, rfl⟩
  have htu : t * u = -(a : LaurentPolynomial (ZMod n)) := by
    have : (LaurentPolynomial.T 1 : LaurentPolynomial (ZMod n)) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    rw [ht, hu]
    linear_combination (-(a : LaurentPolynomial (ZMod n))) * this
  have hy2 : t + u = 2 * y := by
    have h2v : (2 : LaurentPolynomial (ZMod n)) * algebraMap (ZMod n) _ v = 1 := by
      have := congrArg (algebraMap (ZMod n) (LaurentPolynomial (ZMod n))) hv
      rwa [map_mul, map_ofNat, map_one] at this
    rw [hydef]
    linear_combination (-(t + u)) * h2v
  let g : ℤ[X] →+* LaurentPolynomial (ZMod n) :=
    (Polynomial.aeval y).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod n)))
  have hgX : g X = y := by simp [g]
  have hgP : g (P a n) = y ^ n := by
    have : g (P a n) = Polynomial.aeval y ((P a n).map (Int.castRingHom (ZMod n))) := by
      simp [g]
    rw [this, h]; simp
  have hk := key a g t u (by rw [hgX]; exact hy2) htu n
  rw [hgP] at hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (t + u) ^ (m + 1) = 2 ^ m * (t ^ (m + 1) + u ^ (m + 1)) := by
    rw [hy2]
    linear_combination (2 : LaurentPolynomial (ZMod (m + 1))) ^ m * hk
  have E : (t ^ 2 + -(a : LaurentPolynomial (ZMod (m + 1)))) ^ (m + 1) =
      2 ^ m * (t ^ (2 * (m + 1)) + (-(a : LaurentPolynomial (ZMod (m + 1)))) ^ (m + 1)) := by
    have e1 : t ^ 2 + -(a : LaurentPolynomial (ZMod (m + 1))) = t * (t + u) := by
      rw [mul_add, htu]; ring
    rw [e1, mul_pow, h1, ← htu]
    ring
  have EP : (X ^ 2 + C (-((a : ZMod (m + 1))))) ^ (m + 1) =
      C ((2 : ZMod (m + 1)) ^ m) * (X ^ (2 * (m + 1)) + C ((-((a : ZMod (m + 1)))) ^ (m + 1))) := by
    apply Polynomial.toLaurent_injective
    simp only [map_pow, map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_neg,
      map_intCast, map_ofNat]
    rw [ht] at E
    exact E
  set p := (m + 1).minFac with hpdef
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m + 1 := Nat.minFac_dvd _
  have hplt : p < m + 1 := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
  have hp2 := hpp.two_le
  have hc := congrArg (fun q => Polynomial.coeff q (2 * p)) EP
  rw [show (X ^ 2 + C (-((a : ZMod (m + 1)))) : (ZMod (m + 1))[X]) =
      expand (ZMod (m + 1)) 2 (X + C (-((a : ZMod (m + 1))))) by simp [expand_X],
    ← map_pow, coeff_expand (by norm_num), if_pos (dvd_mul_right 2 p),
    Nat.mul_div_cancel_left p (by norm_num), coeff_X_add_C_pow] at hc
  rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, if_neg (by omega), if_neg (by omega),
    add_zero, mul_zero] at hc
  have hch : (((m + 1).choose p : ℕ) : ZMod (m + 1)) = 0 :=
    ((ha.neg.pow _).mul_right_eq_zero).mp hc
  rw [ZMod.natCast_eq_zero_iff] at hch
  exact not_dvd_choose (m + 1) p hpp hpd (by omega) hch

theorem even_dir (a : ℤ) (n : ℕ) (he : Even n) (ha : IsUnit (a : ZMod n))
    (h : (P a n).map (Int.castRingHom (ZMod n)) = X ^ n) (hn : 0 < n) : False := by
  have h2n : 2 ∣ n := even_iff_two_dvd.mp he
  let φ : ZMod n →+* ZMod 2 := ZMod.castHom h2n (ZMod 2)
  have ha2 : (a : ZMod 2) = 1 := by
    have hu := ha.map φ
    rw [map_intCast] at hu
    have hne : (a : ZMod 2) ≠ 0 := hu.ne_zero
    revert hne
    generalize (a : ZMod 2) = z
    revert z
    decide
  let g : ℤ[X] →+* ZMod 2 := (Polynomial.evalRingHom (0 : ZMod 2)).comp
    ((Polynomial.mapRingHom φ).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod n))))
  have hC : g (C a) = 1 := by simp [g, ha2]
  have hX : g X = 0 := by simp [g]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hev : ∀ j, g (P a (2 * j)) = 1 := by
    intro j
    induction j with
    | zero => simp [P]
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, P_add_two]
      simp only [map_add, map_mul, map_ofNat, hC, hX, h2, ih]
      ring
  obtain ⟨j, hj⟩ := he
  have h1 := hev j
  rw [show 2 * j = n by omega] at h1
  have h0 : g (P a n) = 0 := by
    have : g (P a n) = Polynomial.eval 0 (((P a n).map (Int.castRingHom (ZMod n))).map φ) := by
      simp [g]
    rw [this, h]
    simp [zero_pow (by omega : n ≠ 0)]
  rw [h0] at h1
  exact zero_ne_one h1

end OMA.MO287560

open OMA.MO287560 in
theorem OMA.solution : type_of% @OMA.S_mo_287560.main := by
  intro a n hn hgcd
  have ha : IsUnit (a : ZMod n) := unit_of_gcd a n hgcd
  constructor
  · intro hp
    haveI := Fact.mk hp
    exact prime_dir a n (by omega)
  · intro h
    by_contra hnp
    rcases Nat.even_or_odd n with he | ho
    · exact even_dir a n he ha h (by omega)
    · exact comp_dir a n ho hnp hn ha h
