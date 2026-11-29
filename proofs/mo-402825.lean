import OMAStatements.S_mo_402825
import Mathlib

/-!
Write `a^i - 1 = (a - 1) G(i)` with `G(i) = 1 + a + ⋯ + a^(i-1)`; it suffices to show
`n! ∣ M := a^(n-1) ∏_{i=1}^{n} G(i)`. For each prime `p`, let `v = v_p(n!)`; we show `p^v ∣ M`.
* If `p ∣ a`: `v < n`, so `p^v ∣ a^(n-1)`.
* If `p ∣ a - 1`: `G(N m) = G(N) · G_{a^N}(m)` and `p ∣ G_b(p)` when `b ≡ 1 (mod p)`, so by
  induction `p^k ∣ G(p^k m)`, hence `p^(v_p(i)) ∣ G(i)`, and `v = Σ_{i ≤ n} v_p(i)`.
* Otherwise, by Fermat `p ∣ a^i - 1` whenever `(p - 1) ∣ i`, so `p ∣ G(i)` for these `n/(p-1)`
  values of `i`, and `v ≤ n/(p-1)` (Legendre).
-/

open Finset

namespace OMA.MO402825Proof

/-- `G a i = 1 + a + ⋯ + a^(i-1)`. -/
def G (a : ℤ) (i : ℕ) : ℤ := ∑ j ∈ range i, a ^ j

theorem G_mul_sub (a : ℤ) (i : ℕ) : G a i * (a - 1) = a ^ i - 1 := geom_sum_mul a i

theorem G_mul (a : ℤ) (N m : ℕ) : G a (N * m) = G a N * G (a ^ N) m := by
  by_cases ha : a = 1
  · subst ha
    simp [G]
  · have h : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    apply mul_right_cancel₀ h
    have e1 := G_mul_sub a (N * m)
    have e2 := G_mul_sub a N
    have e3 := G_mul_sub (a ^ N) m
    rw [← pow_mul] at e3
    linear_combination e1 - e3 - G (a ^ N) m * e2

theorem dvd_G_prime (b : ℤ) (p : ℕ) (hb : (p : ℤ) ∣ b - 1) : (p : ℤ) ∣ G b p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hb ⊢
  have hb1 : ((b : ℤ) : ZMod p) = 1 := by
    push_cast at hb
    exact sub_eq_zero.mp hb
  simp [G, hb1]

theorem pk_dvd_G (a : ℤ) (p : ℕ) (ha : (p : ℤ) ∣ a - 1) :
    ∀ k m : ℕ, (p : ℤ) ^ k ∣ G a (p ^ k * m) := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [show p ^ (k + 1) * m = (p ^ k * m) * p by ring, G_mul, pow_succ]
    apply mul_dvd_mul (ih m)
    apply dvd_G_prime
    exact dvd_trans ha (by simpa using sub_dvd_pow_sub_pow a 1 (p ^ k * m))

theorem ordProj_dvd_G (a : ℤ) (p : ℕ) (ha : (p : ℤ) ∣ a - 1) (i : ℕ) :
    (p : ℤ) ^ (i.factorization p) ∣ G a i := by
  have := pk_dvd_G a p ha (i.factorization p) (i / p ^ (i.factorization p))
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

end OMA.MO402825Proof

open OMA.MO402825Proof in
theorem OMA.solution : type_of% @OMA.S_mo_402825.main := by
  intro a n hn
  have hprod : ∏ i ∈ Icc 1 n, (a ^ i - 1) = (∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n := by
    rw [← prod_congr rfl (fun i _ => G_mul_sub a i), prod_mul_distrib, prod_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega]
  rw [hprod, show a ^ (n - 1) * ((∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n) =
    (a - 1) ^ n * (a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i) by ring]
  apply mul_dvd_mul_left
  by_cases hM0 : a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i = 0
  · rw [hM0]
    exact dvd_zero _
  have hM0' := Int.natAbs_ne_zero.mpr hM0
  rw [Int.natCast_dvd, ← Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) hM0']
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hM0', ← Int.natCast_dvd, Nat.cast_pow]
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have := Fact.mk hp
  by_cases hA : (p : ℤ) ∣ a
  · have hvle : (n.factorial).factorization p ≤ n - 1 := by
      have := padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
      rw [Nat.factorization_def _ hp]
      omega
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hvle) (pow_dvd_pow_of_dvd hA _)) _
  by_cases hB : (p : ℤ) ∣ a - 1
  · have hvsum : (n.factorial).factorization p = ∑ i ∈ Icc 1 n, i.factorization p := by
      rw [← Finset.prod_Ico_id_eq_factorial,
        Nat.factorization_prod (fun i hi => by simp at hi; omega), Finsupp.finsetSum_apply,
        show Ico 1 (n + 1) = Icc 1 n by ext x; simp only [mem_Ico, mem_Icc]; omega]
    apply dvd_mul_of_dvd_right
    rw [hvsum, ← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun i _ => ordProj_dvd_G a p hB i)
  · have hv' : (n.factorial).factorization p ≤ n / (p - 1) := Nat.factorization_factorial_le_div_pred hp n
    have hdvd_i : ∀ i ∈ (Ioc 0 n).filter (fun x => (p - 1) ∣ x), (p : ℤ) ∣ G a i := by
      intro i hi
      simp only [mem_filter] at hi
      obtain ⟨j, hj⟩ := hi.2
      have hferm : (p : ℤ) ∣ a ^ i - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have ha0 : ((a : ℤ) : ZMod p) ≠ 0 := by
          rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow, sub_self]
      rw [← G_mul_sub] at hferm
      exact (hpi.dvd_or_dvd hferm).resolve_right hB
    have hIcc : Icc 1 n = Ioc 0 n := by
      ext x
      simp only [mem_Icc, mem_Ioc]
      omega
    apply dvd_mul_of_dvd_right
    calc (p : ℤ) ^ (n.factorial).factorization p ∣ (p : ℤ) ^ (n / (p - 1)) := pow_dvd_pow _ hv'
      _ = ∏ i ∈ (Ioc 0 n).filter (fun x => (p - 1) ∣ x), (p : ℤ) := by
        rw [prod_const, Nat.Ioc_filter_dvd_card_eq_div]
      _ ∣ ∏ i ∈ (Ioc 0 n).filter (fun x => (p - 1) ∣ x), G a i := prod_dvd_prod_of_dvd _ _ hdvd_i
      _ ∣ ∏ i ∈ Icc 1 n, G a i := by
        rw [hIcc]
        exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
