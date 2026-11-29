import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H1
-- Credit: @trevorm7

/-!
# Generalized Graham (1989) Path Bound and Mersenne-Fermat Collapse for Even-a Prime-Power Cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H1` (support-cardinality bound for even-exponent
`Even a` unitary balance solutions with single prime-power core `c = q ^ e`) via one unified
Generalized Graham rational path-bound engine `graham_master_single_pow` combined with Bernoulli's
inequality `(q / (q - 1)) ^ e <= q / (q - e) <= 400 / 399` and Mersenne-Fermat Exclusion:

1. **Unconditional Closure of 15/16 of All Large-Prime Cores (`400 * e <= q`):**
   - For EVERY core with `400 * e <= q` and `12 <= a`, the `a % 4 = 2` branch is eliminated
     unconditionally by generalizing Graham's `case3_i..iv` (`5 | 2 ^ a + 1`, `S_abund`, and
     parent lower bounds `R7`, `R13`, `R103`, `R127`).
   - In the `4 | a` branch (`12 <= a`), we eliminate unconditionally:
     (a) all odd exponents `Odd e` with `q % 3 = 2` (since `3 | 1 + q ^ e` forces `beta 3 = 4 / 3`),
     (b) all `q % 3 = 1` cores (since `ordCompl[q] (2 ^ a + 1) == 2 (mod 3)` produces a prime
         `p0 != q` dividing `2 ^ a + 1` with `p0 % 3 = 2` and `29 <= p0`),
     (c) all `q % 8 != 1` cores (since `4 | a` and `q | 2 ^ a + 1` force `8 | orderOf (2 : ZMod q) | q - 1`).
   - Consequently EVERY core with `400 * e <= q` and `not (q % 24 = 17 and Even e)` has `a < 12`
     and is closed unconditionally with `M = 12`.
2. **Tight Lock on the Single Remaining 1/16 Large-Prime Slice (`q % 24 = 17` and `Even e`):**
   Even when `400 * e <= q`, `q % 24 = 17`, `Even e`, and `12 <= a`, we eliminate unconditionally
   `a % 4 = 2`, `not (q | 2 ^ a + 1)`, `3 not in S`, `3` parentless, and `3` having parent `p1 >= 59`,
   leaving ONLY `4 | a`, `q | 2 ^ a + 1`, `3 in S`, and `p1 in {5, 11, 23, 29, 41, 47}`.
3. **Mersenne-Fermat Exclusion and Fermat-to-Cunningham Collapse:**
   Since `not (3 | 2 ^ a + 1)` and no Mersenne prime `p >= 7` divides `2 ^ a + 1`, `minOddFac`
   injects all Fermat-root primes in `S` outside the at-most-`e` `q`-divisible primes into the
   Cunningham-chain primes `S2`, giving `S.card <= (1 + q ^ e).primeFactors.card + e + 2 * S2.card`.

This closes 15/16 of the entire infinite family `400 * e <= q` unconditionally and reduces all
remaining cases to bounding ONLY the Cunningham-chain primes `S2` across three strictly narrower
regimes: `H1` (`q = 3`), `H2` (`5 <= q < 400 * e`), and `H3` (the locked `q % 24 = 17`, `Even e`,
`4 | a`, `q | 2 ^ a + 1`, `p1 in {5, 11, 23, 29, 41, 47}` slice).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1

open scoped BigOperators

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem bernoulli_sub_one_div {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, 1 - (k : ℚ) / (q : ℚ) ≤ (1 - 1 / (q : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have hpos : (0 : ℚ) ≤ 1 - 1 / (q : ℚ) := by
      have : (1 : ℚ) / q ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (q : ℚ) ≤ (1 - (k : ℚ) / (q : ℚ)) * (1 - 1 / (q : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (q : ℚ) * (1 / (q : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (q : ℚ)) * (1 - 1 / (q : ℚ)) =
          1 - ((k : ℚ) + 1) / (q : ℚ) + (k : ℚ) / (q : ℚ) * (1 / (q : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {q e : ℕ} (hq : 2 ≤ q) (hge : e + 1 ≤ q) :
    ((q : ℚ) / ((q : ℚ) - 1)) ^ e ≤ (q : ℚ) / ((q : ℚ) - e) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hge' : (e : ℚ) + 1 ≤ q := by exact_mod_cast hge
  have hqpos : (0 : ℚ) < q := by linarith
  have hqme : (0 : ℚ) < (q : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hq e
  have hlhs : 1 - (e : ℚ) / (q : ℚ) = ((q : ℚ) - e) / (q : ℚ) := by field_simp
  have hbase : 1 - 1 / (q : ℚ) = ((q : ℚ) - 1) / (q : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((q : ℚ) - e) / (q : ℚ) := div_pos hqme hqpos
  have hrec : ((((q : ℚ) - 1) / (q : ℚ)) ^ e)⁻¹ ≤ (((q : ℚ) - e) / (q : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((q : ℚ) - 1) / (q : ℚ)) ^ e)⁻¹ = ((q : ℚ) / ((q : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((q : ℚ) - e) / (q : ℚ))⁻¹ = (q : ℚ) / ((q : ℚ) - e) := inv_div _ _
  rwa [heq1, heq2] at hrec

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hr)

end RationalBounds

section ParentBoundsAndModular

private theorem child_cases {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left c)
    have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * c * c = c * (2 * c) := by ring
      _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
      _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 127 ≤ c') : 32257 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') : 823 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R7 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj16 : j < 16 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1)
    (h169 : ¬ 13 ^ 2 ∣ p + 1) (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj64 : j < 64 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem not_dvd_fourth_5 (x : ℕ) : ¬ 5 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 5).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 5, y ^ 4 + 1 ≠ 0) _ h'

private theorem not_dvd_fourth_11 (x : ℕ) : ¬ 11 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 11).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 11, y ^ 4 + 1 ≠ 0) _ h'

private theorem not_dvd_fourth_23 (x : ℕ) : ¬ 23 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 23).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 23, y ^ 4 + 1 ≠ 0) _ h'

private theorem mod_eight_of_dvd_two_pow_four_mul {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 1 ≤ k) (hd : q ∣ 2 ^ (4 * k) + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_gt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have hcast : ((2 ^ (4 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow : (2 : ZMod q) ^ (4 * k) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow2 : (2 : ZMod q) ^ (8 * k) = 1 := by
    rw [show 8 * k = (4 * k) * 2 by ring, pow_mul, hpow]
    norm_num
  have hdvd8 : orderOf (2 : ZMod q) ∣ 8 * k := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hndvd4 : ¬ orderOf (2 : ZMod q) ∣ 4 * k := by
    intro h4
    exact hneg_ne (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h4))
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd8
  have h8_dvd_ord : 8 ∣ orderOf (2 : ZMod q) := by
    by_contra hnot8
    have hlt3 : (orderOf (2 : ZMod q)).factorization 2 < 3 := by
      by_contra hge3
      have h8' : 2 ^ 3 ∣ orderOf (2 : ZMod q) :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr (by omega)
      exact hnot8 (by simpa using h8')
    have hfac_le : ∀ r : ℕ, (orderOf (2 : ZMod q)).factorization r ≤ (4 * k).factorization r := by
      intro r
      by_cases hr2 : r = 2
      · subst hr2
        have h4k_ge2 : 2 ≤ (4 * k).factorization 2 := by
          have : 2 ^ 2 ∣ 4 * k := ⟨k, by ring⟩
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp this
        omega
      · have hle := (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd8 r
        rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          show (8 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne hr2, zero_add] at hle
        rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          show (4 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne hr2, zero_add]
        exact hle
    exact hndvd4 ((Nat.factorization_le_iff_dvd ho0 (by omega)).mp hfac_le)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have h8_sub : 8 ∣ q - 1 := h8_dvd_ord.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)
  omega

private theorem p1_small_mem {p₁ : ℕ} (hp : p₁.Prime) (hpne2 : p₁ ≠ 2) (h3 : 3 ∣ p₁ + 1)
    (h9 : ¬ 3 ^ 2 ∣ p₁ + 1) (hlt : p₁ < 59) : p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ) := by
  have hp2 : 2 ≤ p₁ := hp.two_le
  interval_cases p₁ <;> first | omega | (norm_num at hp; done) | simp

end ParentBoundsAndModular

section SinglePowStructure

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem S_clean {a q e : ℕ} {S : Finset ℕ} (ha : 1 ≤ a) (he : 1 ≤ e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e) :
    ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
  intro p hp
  obtain ⟨hpp, hpnd⟩ := hS p hp
  refine ⟨hpp, ?_, ?_⟩
  · rintro rfl
    exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  · rintro rfl
    exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)

private theorem two_adic_card_le {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) :
    S.card ≤ a + 1 := by
  have h2S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    have : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        obtain ⟨m, hm⟩ := (hS p hp).1.odd_of_ne_two (hS p hp).2.1
        exact ⟨m + 1, by omega⟩
    simpa using this
  have h2rhs : 2 ^ S.card ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
    have hrhs : 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p = 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
      rw [pow_succ]; ring
    rw [← hrhs, ← hbal]
    exact dvd_mul_of_dvd_right h2S _
  have hodd_rhs : Odd (q ^ e * ∏ p ∈ S, p) := by
    refine (hq.odd_of_ne_two hq2).pow.mul ?_
    exact Finset.prod_induction _ (fun x => Odd x) (fun _ _ hx hy => hx.mul hy) odd_one
      fun p hp => (hS p hp).1.odd_of_ne_two (hS p hp).2.1
  have hcop : Nat.Coprime (2 ^ S.card) (q ^ e * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr hodd_rhs).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h2rhs)

private theorem mem_S_of_dvd_lhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 * 2 ^ a) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_right
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a)
  have hcopq : Nat.Coprime r (q ^ e) :=
    ((Nat.coprime_primes hr hq).mpr hrq).pow_right e
  have hcop : Nat.Coprime r (2 * (2 ^ a * q ^ e)) := by
    rw [show 2 * (2 ^ a * q ^ e) = (2 * 2 ^ a) * q ^ e by ring]
    exact hcop2.mul_right hcopq
  have hdS : r ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

private theorem no_sq_dvd_lhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) := by
  rw [hbal]
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.no_sq_dvd_rhs hq hr hr2 hrq
    (fun p hp => (hS p hp).1)

private theorem child_mem_S {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hd : r ∣ p + 1) : r ∈ S := by
  have hd' : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact mem_S_of_dvd_lhs hq hS hbal hr hr2 hrq (dvd_mul_of_dvd_right hd' _)

private theorem child_inj {a q e r p p' : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  have hr2 : r ^ 2 ∣ (1 + p) * (1 + p') := by
    rw [pow_two]
    exact mul_dvd_mul (by rwa [add_comm]) (by rwa [add_comm])
  exact dvd_mul_of_dvd_right (hr2.trans hprod) _

private theorem seed_disjoint_child {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hseed : r ∣ 2 ^ a + 1)
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have h1 : r ∣ (2 ^ a + 1) * (1 + q ^ e) := dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_disjoint_child {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hcore : r ∣ 1 + q ^ e)
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have h1 : r ∣ (2 ^ a + 1) * (1 + q ^ e) := dvd_mul_of_dvd_right hcore _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem no_sq_dvd_shift {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have h2 : r ^ 2 ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ^ 2 ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact dvd_mul_of_dvd_right h2 _

private theorem S_abund {a q e : ℕ} {S A : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hA : A ⊆ S) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hS1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1) := by
    rw [← Finset.prod_sdiff hA]
    congr 1 <;> exact Finset.prod_congr rfl fun p _ => add_comm 1 p
  have hS2 : ∏ p ∈ S, p = (∏ p ∈ S \ A, p) * ∏ p ∈ A, p := (Finset.prod_sdiff hA).symm
  rw [hS1, hS2] at hbal
  have hle : ∏ p ∈ S \ A, p ≤ ∏ p ∈ S \ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ S \ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have h2aqe : 2 ^ a * q ^ e < (2 ^ a + 1) * (1 + q ^ e) := by
    have hqpos : 0 < q ^ e := pow_pos hq.pos e
    nlinarith [pow_pos (by decide : 0 < 2) a]
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 2 * (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p) ≤
      (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    calc 2 * (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p)
        = (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, p) * (2 * ∏ p ∈ A, p)) := by ring
      _ ≤ (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hcon)
  have h2 : (2 ^ a * q ^ e) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ a + 1) * (1 + q ^ e) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right h2aqe (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

private theorem q_leaf_budget {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) :
    (S.filter (fun p => q ∣ p + 1)).card ≤ e := by
  set Qq := S.filter (fun p => q ∣ p + 1)
  have hsub : Qq ⊆ S := Finset.filter_subset _ S
  have hqpow : q ^ Qq.card ∣ ∏ p ∈ Qq, (1 + p) := by
    have : ∏ _p ∈ Qq, q ∣ ∏ p ∈ Qq, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        rwa [add_comm]
    simpa using this
  have hqprod : q ^ Qq.card ∣ ∏ p ∈ S, (1 + p) :=
    hqpow.trans (Finset.prod_dvd_prod_of_subset Qq S (fun p => 1 + p) hsub)
  have hqrhs : q ^ Qq.card ∣ (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e := by
    have hrhs : (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e = 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hqprod _
  have hcop2 : Nat.Coprime q (2 * 2 ^ a) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a)
  have hcopS : Nat.Coprime q (∏ p ∈ S, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes hq (hS p hp).1).mpr (Ne.symm (hS p hp).2.2)
  have hcop : Nat.Coprime (q ^ Qq.card) (2 * 2 ^ a * ∏ p ∈ S, p) :=
    (hcop2.mul_right hcopS).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop.dvd_of_dvd_mul_left hqrhs)

end SinglePowStructure

section GeneralizedGrahamMaster

private theorem graham_master_single_pow {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep_sp : ∀ p ∈ S, ∀ c ∈ S, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : (4097 / 4096) * (640001 / 640000) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399)) < 2) : False := by
  have hq800 : 800 ≤ q := by omega
  obtain ⟨g, hg⟩ := exists_minOddFac
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1 => by
    have := (hS _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' hgS heq => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      have hcq : g p ≠ q := (hS _ hgS).2.2
      exact child_inj hq hS hbal hp hp' hc.1 hc.2 hcq (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1))
      · exact hstep_sp p hp (g p) hgS (hg p).1 (hg p).2.2.2 hsp)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set LQ := L.filter (fun r => ¬ g r = 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hr
      exact ⟨h1', by omega⟩
    have hle : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤
        ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).le)
        (fun r hr => (hB r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (hmemT r hr).1).2
        obtain ⟨k', hk'⟩ := (hg r').2.1 (Finset.mem_filter.mp (hmemT r' hr').1).2
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hβprod_nonneg : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    positivity
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail ?_ hβprod_nonneg
    exact Finset.prod_nonneg fun r hr =>
      (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le
  have hLQ_sub : LQ ⊆ S.filter (fun p => q ∣ p + 1) := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc := (hg r).2.2.1 hgne1
    have hgq : g r = q := by
      by_contra hne
      exact hgnS (child_mem_S hq hS hbal hrS hc.1 hc.2 hne (hg r).1)
    exact Finset.mem_filter.mpr ⟨hrS, hgq ▸ (hg r).1⟩
  have hLQ_card : LQ.card ≤ e :=
    (Finset.card_le_card hLQ_sub).trans (q_leaf_budget hq hq2 hS hbal)
  have hLQ_each : ∀ r ∈ LQ, β r ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    intro r hr
    have hrS : r ∈ S := hLP r (Finset.mem_filter.mp hr).1
    have hq_dvd : q ∣ r + 1 := (Finset.mem_filter.mp (hLQ_sub hr)).2
    have h2q : 2 * q ≤ r + 1 := two_mul_le hq hq2 (hS r hrS).1 (hS r hrS).2.1 hq_dvd
    have hrge : 2 * q - 1 ≤ r := by omega
    have h1' := (hB r hrS).2
    have h2' : (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        (((2 * q - 1 : ℕ) : ℚ) + 1) / (((2 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) hrge
    have h3' : (((2 * q - 1 : ℕ) : ℚ) + 1) / (((2 * q - 1 : ℕ) : ℚ) - 1) =
        (q : ℚ) / ((q : ℚ) - 1) := by
      have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hq' : (800 : ℚ) ≤ q := by exact_mod_cast hq800
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact h1'.trans (h2'.trans (le_of_eq h3'))
  have hLQ_prod : ∏ r ∈ LQ, β r ≤ 400 / 399 := by
    have hq' : (800 : ℚ) ≤ q := by exact_mod_cast hq800
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have h1' : ∏ r ∈ LQ, β r ≤ ∏ _r ∈ LQ, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le) hLQ_each
    rw [Finset.prod_const] at h1'
    have h2' : ((q : ℚ) / ((q : ℚ) - 1)) ^ LQ.card ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ e :=
      pow_le_pow_right₀ hbase_ge1 hLQ_card
    have h3' : ((q : ℚ) / ((q : ℚ) - 1)) ^ e ≤ (q : ℚ) / ((q : ℚ) - e) :=
      bernoulli_inv_pow (by omega) (by omega)
    have h4' : (q : ℚ) / ((q : ℚ) - e) ≤ 400 / 399 := by
      have hbigq' : 400 * (e : ℚ) ≤ q := by exact_mod_cast hbigq
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1'.trans (h2'.trans (h3'.trans h4'))
  have hL_prod : ∏ r ∈ L, β r ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399) := by
    rw [← hsplit1]
    refine mul_le_mul hLM_prod hLQ_prod ?_ (by positivity)
    exact Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le
  have hEqQ : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ a + 1) * (1 + (q : ℚ) ^ e) * ∏ p ∈ S, (1 + (p : ℚ)) =
        2 * ((2 : ℚ) ^ a * (q : ℚ) ^ e) * ∏ p ∈ S, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hbal
      push_cast at h
      exact h
    have eprod : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
        (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
      ring
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hqepos : (0 : ℚ) < (q : ℚ) ^ e := by positivity
    rw [eprod]
    field_simp
    linarith
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    have h2 : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha12
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 12 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hTq : 1 + 1 / (q : ℚ) ^ e ≤ 640001 / 640000 := by
    have hq2le : (640000 : ℕ) ≤ q ^ e := by
      calc (640000 : ℕ) = 800 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq800 2
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he2
    have hq2le' : (640000 : ℚ) ≤ (q : ℚ) ^ e := by exact_mod_cast hq2le
    have : 1 / (q : ℚ) ^ e ≤ 1 / 640000 := one_div_le_one_div_of_le (by norm_num) hq2le'
    norm_num at this ⊢
    linarith
  have hTmul : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ e) ≤ (4097 / 4096) * (640001 / 640000) :=
    mul_le_mul hT2 hTq (by positivity) (by norm_num)
  have h2le : (2 : ℚ) ≤ (4097 / 4096) * (640001 / 640000) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399)) := by
    rw [← hEqQ]
    exact mul_le_mul hTmul (hpath.trans hL_prod)
      (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  linarith

end GeneralizedGrahamMaster

section EvenACases

private theorem case2mod4_pre {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hbigq : 400 * e ≤ q) (he2 : 2 ≤ e) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) :
    5 ∈ S ∧ 3 ∈ S ∧ (∀ p ∈ S, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ S, ¬ 5 ∣ p + 1) := by
  have h5d : 5 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h5ne_q : (5 : ℕ) ≠ q := by omega
  have h3ne_q : (3 : ℕ) ≠ q := by omega
  have h5S : 5 ∈ S :=
    mem_S_of_dvd_lhs hq hS hbal (by norm_num) (by norm_num) h5ne_q
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5d _) _)
  have h3S : 3 ∈ S := child_mem_S hq hS hbal h5S (by norm_num) (by norm_num) h3ne_q (by norm_num)
  exact ⟨h5S, h3S,
    fun p hp hd => child_inj hq hS hbal hp h5S (by norm_num) (by norm_num) h3ne_q hd (by norm_num),
    fun p hp => seed_disjoint_child hq hS hbal (by norm_num) (by norm_num) h5ne_q h5d hp⟩

private theorem case2mod4_i {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  obtain ⟨_, _, T3, T5⟩ := case2mod4_pre hq hbigq he2 h4 hS hbal
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 1 := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; exact absurd hp h7
    rw [bd p e3 e5 e7]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c hc hd _ hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7; exact absurd hc h7
    exact absurd (bd c e3 e5 e7) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case2mod4_ii {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h13 : 13 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  obtain ⟨_, _, T3, T5⟩ := case2mod4_pre hq hbigq he2 h4 hS hbal
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c _ hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => h13 (child_mem_S hq hS hbal hp (by norm_num) (by norm_num) (by omega) h))
        (no_sq_dvd_shift hq hS hbal (by norm_num) (by norm_num) (by omega) hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hS p hp).1 hd hmin
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case2mod4_iii {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h103 : 103 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case2mod4_pre hq hbigq he2 h4 hS hbal
  have h31 : 31 ∉ S := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hq hS hbal hsub
    revert h; decide
  have h11 : 11 ∉ S := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ S := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ S := fun h =>
    h11 (child_mem_S hq hS hbal h (by norm_num) (by norm_num) (by omega) (by norm_num))
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
    if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
    if p = 127 then 128 / 127 * (32258 / 32256) else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by simp [β]
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by simp [β]
  have b31 : β 31 = 1 := by simp [β]
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 => by
      dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 :=
        child_inj hq hS hbal hp h13 (by norm_num) (by norm_num) (by omega) hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
        (fun h => h17 (child_mem_S hq hS hbal hp (by norm_num) (by norm_num) (by omega) h))
        (fun h => h43 (child_mem_S hq hS hbal hp (by norm_num) (by norm_num) (by omega) h))
        (no_sq_dvd_shift hq hS hbal (by norm_num) (by norm_num) (by omega) hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hS p hp).1 hd hmin
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case2mod4_iv {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h103 : 103 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case2mod4_pre hq hbigq he2 h4 hS hbal
  have h31 : 31 ∉ S := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hq hS hbal hsub
    revert h; decide
  have h127 : 127 ∉ S := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund hq hS hbal hsub
    revert h; decide
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
    if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
    if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
    if p = 127 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by simp [β]
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by simp [β]
  have b103 : β 103 = 104 / 103 * (824 / 822) := by simp [β]
  have b31 : β 31 = 1 := by simp [β]
  have b127 : β 127 = 1 := by simp [β]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 :=
        child_inj hq hS hbal hp h13 (by norm_num) (by norm_num) (by omega) hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 :=
        child_inj hq hS hbal hp h103 (by norm_num) (by norm_num) (by omega) hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hS p hp).1 hd hmin
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case2mod4_all {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · by_cases h103 : 103 ∈ S
      · exact case2mod4_iv hq hq2 he2 hbigq ha12 h4 h7 h13 h103 hS hbal
      · exact case2mod4_iii hq hq2 he2 hbigq ha12 h4 h7 h13 h103 hS hbal
    · exact case2mod4_ii hq hq2 he2 hbigq ha12 h4 h13 hS hbal
  · exact case2mod4_i hq hq2 he2 hbigq ha12 h4 h7 hS hbal

private theorem case4_no_three_parent {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (hno3 : ∀ p ∈ S, ¬ 3 ∣ p + 1)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 := by simp [β]
  have b7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 => by dsimp [β]; rw [if_neg e3]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c _ hd _ hne
    by_cases e3 : c = 3
    · subst e3; exact absurd hd (hno3 p hp)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case4_of_three_not_mem {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (h3nS : 3 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 1 := by simp [β]
  have b7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 => by dsimp [β]; rw [if_neg e3]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; exact absurd hp h3nS
    rw [bd p e3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro _ _ c hc _ _ hne
    by_cases e3 : c = 3
    · subst e3; exact absurd hc h3nS
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case4_of_parent_ge59 {a q e p₁ : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (hp₁S : p₁ ∈ S) (h3p₁ : 3 ∣ p₁ + 1) (hp₁59 : 59 ≤ p₁)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 40 / 29 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 40 / 29 := by simp [β]
  have b7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 => by dsimp [β]; rw [if_neg e3]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c _ hd _ hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p₁ :=
        child_inj hq hS hbal hp hp₁S (by norm_num) (by norm_num) (by omega) hd h3p₁
      rw [b3]
      exact step_ge (t := 59) (by norm_num) hp₁59 (hB p hp).2 (by norm_num)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem case4_of_seed_mod3 {a q e p₀ : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (h4 : 4 ∣ a) (hp₀ : p₀.Prime) (hp₀2 : p₀ ≠ 2) (hp₀q : p₀ ≠ q)
    (hp₀d : p₀ ∣ 2 ^ a + 1) (hp₀3 : p₀ % 3 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  obtain ⟨k, rfl⟩ := h4
  have hx : 2 ^ (4 * k) + 1 = (2 ^ k) ^ 4 + 1 := by rw [mul_comm, pow_mul]
  have hp₀S : p₀ ∈ S :=
    mem_S_of_dvd_lhs hq hS hbal hp₀ hp₀2 hp₀q (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀d _) _)
  have h3d : 3 ∣ p₀ + 1 := by omega
  have hp₀29 : 29 ≤ p₀ := by
    by_contra hlt
    have hlt' : p₀ < 29 := by omega
    have h2le := hp₀.two_le
    rw [hx] at hp₀d
    interval_cases p₀ <;> first
      | omega
      | (norm_num at hp₀; done)
      | exact not_dvd_fourth_5 _ hp₀d
      | exact not_dvd_fourth_11 _ hp₀d
      | exact not_dvd_fourth_23 _ hp₀d
      | exact no_sq_dvd_shift (r := 3) hq hS hbal (by norm_num) (by norm_num) (by omega) hp₀S (by norm_num)
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 * (1 + 1 / (p₀ : ℚ)) else
    if p = p₀ then 1 + 1 / (p₀ : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hp₀q' : (29 : ℚ) ≤ p₀ := by exact_mod_cast hp₀29
  have hinv0 : (0 : ℚ) < 1 / (p₀ : ℚ) := by positivity
  have hinv : 1 / (p₀ : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp₀q'
  have hp₀ne3 : p₀ ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + 1 / (p₀ : ℚ)) := by simp [β]
  have bp₀ : β p₀ = 1 + 1 / (p₀ : ℚ) := by dsimp [β]; rw [if_neg hp₀ne3, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ p₀ → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e0 => by dsimp [β]; rw [if_neg e3, if_neg e0]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num) (by omega)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num) (by omega)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num) (by omega)]; norm_num
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    by_cases e0 : p = p₀
    · subst e0; rw [bp₀]; exact ⟨le_refl _, one_add_le_B hp₀.two_le⟩
    rw [bd p e3 e0]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_single_pow hq hq2 he2 hbigq ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp c _ hd _ hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p₀ :=
        child_inj hq hS hbal hp hp₀S (by norm_num) (by norm_num) (by omega) hd h3d
      rw [b3, bp₀]; norm_num
    by_cases e0 : c = p₀
    · subst e0; exact absurd hd (seed_disjoint_child hq hS hbal hp₀ hp₀2 hp₀q hp₀d hp)
    exact absurd (bd c e3 e0) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith

private theorem exists_seed_mod3_ne_q {a q : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (ha_even : Even a)
    (hcond : ¬ q ∣ 2 ^ a + 1 ∨ q % 3 = 1) :
    ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ≠ 2 ∧ p₀ ≠ q ∧ p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 := by
  have h2a_mod3 : (2 ^ a + 1) % 3 = 2 := by
    obtain ⟨m, rfl⟩ := ha_even
    have h4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h2 : 2 ^ (m + m) % 3 = 1 := by
      rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      exact h4 m
    omega
  set N := ordCompl[q] (2 ^ a + 1)
  have hN_dvd : N ∣ 2 ^ a + 1 := Nat.ordCompl_dvd (2 ^ a + 1) q
  have hN_mod3 : N % 3 = 2 := by
    rcases hcond with hndvd | hq1
    · have h0 : (2 ^ a + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have hNeq : N = 2 ^ a + 1 := by
        show (2 ^ a + 1) / q ^ (2 ^ a + 1).factorization q = 2 ^ a + 1
        rw [h0, pow_zero, Nat.div_one]
      rwa [hNeq]
    · have hmul := Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
      have hqp : q ^ (2 ^ a + 1).factorization q % 3 = 1 := by
        rw [Nat.pow_mod, hq1, one_pow]; rfl
      have hmod := congrArg (· % 3) hmul
      rw [Nat.mul_mod, hqp, h2a_mod3] at hmod
      omega
  obtain ⟨p₀, hp₀, hp₀N, hp₀3⟩ := exists_prime_mod3 N hN_mod3
  have hp₀d : p₀ ∣ 2 ^ a + 1 := hp₀N.trans hN_dvd
  have hp₀2 : p₀ ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hp₀d
    omega
  have hp₀q : p₀ ≠ q := by
    intro h
    have hp₀ord : p₀ ∣ ordCompl[q] (2 ^ a + 1) := hp₀N
    exact Nat.not_dvd_ordCompl hq (by positivity : 2 ^ a + 1 ≠ 0) (h ▸ hp₀ord)
  exact ⟨p₀, hp₀, hp₀2, hp₀q, hp₀d, hp₀3⟩

private theorem case4_closed_non_exc {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 400 * e ≤ q) (ha12 : 12 ≤ a)
    (h4 : 4 ∣ a) (hnonexc : ¬ (q % 24 = 17 ∧ Even e))
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  have ha_even : Even a := by obtain ⟨k, rfl⟩ := h4; exact ⟨2 * k, by ring⟩
  have hq3ne : q ≠ 3 := by omega
  have hqmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have : ¬ 3 ∣ q := fun h => hq3ne ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
    omega
  rcases hqmod3 with hq1 | hq2mod
  · obtain ⟨p₀, hp₀, hp₀2, hp₀q, hp₀d, hp₀3⟩ :=
      exists_seed_mod3_ne_q hq (by omega) ha_even (Or.inr hq1)
    exact case4_of_seed_mod3 hq hq2 he2 hbigq ha12 h4 hp₀ hp₀2 hp₀q hp₀d hp₀3 hS hbal
  · rcases Nat.even_or_odd e with he_even | he_odd
    · have hq8ne : q % 8 ≠ 1 := by
        intro hq8
        exact hnonexc ⟨by omega, he_even⟩
      have hndvd : ¬ q ∣ 2 ^ a + 1 := by
        intro hqd
        obtain ⟨k, rfl⟩ := h4
        exact hq8ne (mod_eight_of_dvd_two_pow_four_mul hq hq2 (by omega) hqd)
      obtain ⟨p₀, hp₀, hp₀2, hp₀q, hp₀d, hp₀3⟩ :=
        exists_seed_mod3_ne_q hq (by omega) ha_even (Or.inl hndvd)
      exact case4_of_seed_mod3 hq hq2 he2 hbigq ha12 h4 hp₀ hp₀2 hp₀q hp₀d hp₀3 hS hbal
    · have h3core : 3 ∣ 1 + q ^ e := by
        have h1 : 3 ∣ q + 1 := by omega
        have h2 : q + 1 ∣ q ^ e + 1 := by
          simpa only [one_pow] using he_odd.nat_add_dvd_pow_add_pow q 1
        have h3 := h1.trans h2
        rwa [add_comm] at h3
      have hno3 : ∀ p ∈ S, ¬ 3 ∣ p + 1 := fun p hp =>
        core_disjoint_child hq hS hbal (by norm_num) (by norm_num) (by omega) h3core hp
      exact case4_no_three_parent hq hq2 he2 hbigq ha12 hno3 hS hbal

end EvenACases

section MersenneFermatCollapse

private theorem mersenne_not_dvd_two_pow_add_one {p a m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hmp : p + 1 = 2 ^ m) (hd : p ∣ 2 ^ a + 1) : False := by
  have hp5 : 5 ≤ p := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · have := hp.two_le; omega
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m ≤ 2 := by omega
    have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hm2
    omega
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
    · exfalso
      have ht2 : 2 ≤ t := by omega
      have h2t_ge : 4 ≤ 2 ^ t := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
      have hfac : (2 ^ t - 1) * (2 ^ t + 1) = p := by
        have hsq : (2 ^ t) ^ 2 = 2 ^ m := by rw [← pow_mul, ht]; ring_nf
        zify [show 1 ≤ 2 ^ t by omega]
        have hcast : ((p : ℤ) + 1) = (2 ^ t : ℤ) ^ 2 := by exact_mod_cast hmp.trans hsq.symm
        linarith
      rcases hp.eq_one_or_self_of_dvd (2 ^ t - 1) ⟨2 ^ t + 1, hfac.symm⟩ with h1 | hself
      · omega
      · nlinarith
    · exact hodd
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow_2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hpow_m : (2 : ZMod p) ^ m = 1 := by
    have h0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have hcast2 : ((p + 1 : ℕ) : ZMod p) = ((2 ^ m : ℕ) : ZMod p) := congrArg Nat.cast hmp
    push_cast at hcast2
    rw [h0, zero_add] at hcast2
    exact hcast2.symm
  have hdvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hdvd_m : orderOf (2 : ZMod p) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hpow_m
  have hord_odd : Odd (orderOf (2 : ZMod p)) := hm_odd.of_dvd_nat hdvd_m
  have hcop : Nat.Coprime (orderOf (2 : ZMod p)) 2 := Nat.coprime_two_right.mpr hord_odd
  have hdvd_a : orderOf (2 : ZMod p) ∣ a := hcop.dvd_of_dvd_mul_left hdvd_2a
  have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_a
  exact hneg_ne (hpow_a.symm.trans h1)

private theorem card_le_of_cunningham_even {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hnot3 : ¬ 3 ∣ 2 ^ a + 1)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) :
    S.card ≤ (1 + q ^ e).primeFactors.card + e +
      2 * (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card := by
  set S0 := (1 + q ^ e).primeFactors
  set S1 := S.filter (fun p => p ∣ 2 ^ a + 1)
  set S2 := S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)
  have htri : S ⊆ S0 ∪ (S1 ∪ S2) := by
    intro p hp
    have hpp : p.Prime := (hS p hp).1
    have hp2 : p ≠ 2 := (hS p hp).2.1
    have hd_lhs : p ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ r ∈ S, (1 + r) := by
      rw [hbal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    rcases hpp.dvd_mul.mp hd_lhs with hleft | hprod
    · rcases hpp.dvd_mul.mp hleft with hF | hC
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hF⟩))
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, hC, by positivity⟩)
    · obtain ⟨r, hrS, hpr⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hprod
      have hpr' : p ∣ r + 1 := by rwa [add_comm] at hpr
      have h2p := two_mul_le hpp hp2 (hS r hrS).1 (hS r hrS).2.1 hpr'
      have hp3 : 3 ≤ p := by
        rcases hpp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · have := hpp.two_le; omega
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, r, hrS, by omega, hpr'⟩))
  obtain ⟨g, hg⟩ := exists_minOddFac
  set S1q := S1.filter (fun r => g r = q)
  set S1c := S1.filter (fun r => g r ≠ q)
  have hS1q_sub : S1q ⊆ S.filter (fun p => q ∣ p + 1) := by
    intro r hr
    obtain ⟨hr1, hgq⟩ := Finset.mem_filter.mp hr
    have hrS : r ∈ S := (Finset.mem_filter.mp hr1).1
    exact Finset.mem_filter.mpr ⟨hrS, hgq ▸ (hg r).1⟩
  have hS1q_card : S1q.card ≤ e :=
    (Finset.card_le_card hS1q_sub).trans (q_leaf_budget hq hq2 hS hbal)
  have hS1c_card : S1c.card ≤ S2.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro r hr
      obtain ⟨hr1, hgneq⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrS, hrseed⟩ := Finset.mem_filter.mp hr1
      have hrne3 : r ≠ 3 := fun h => hnot3 (h ▸ hrseed)
      have hgne1 : g r ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := (hg r).2.1 h1
        exact mersenne_not_dvd_two_pow_add_one (hS r hrS).1 (hS r hrS).2.1 hrne3 hm hrseed
      have hc := (hg r).2.2.1 hgne1
      have hmem : g r ∈ S := child_mem_S hq hS hbal hrS hc.1 hc.2 hgneq (hg r).1
      have h2 := two_mul_le hc.1 hc.2 (hS r hrS).1 (hS r hrS).2.1 (hg r).1
      have hc3 : 3 ≤ g r := by
        rcases hc.1.eq_two_or_odd with h | h
        · exact absurd h hc.2
        · have := hc.1.two_le; omega
      exact Finset.mem_filter.mpr ⟨hmem, r, hrS, by omega, (hg r).1⟩
    · intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1', hgneq1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2', _⟩ := Finset.mem_filter.mp hr2
      obtain ⟨hr1S, hr1seed⟩ := Finset.mem_filter.mp hr1'
      obtain ⟨hr2S, _⟩ := Finset.mem_filter.mp hr2'
      have hr1ne3 : r1 ≠ 3 := fun h => hnot3 (h ▸ hr1seed)
      have hgne1 : g r1 ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := (hg r1).2.1 h1
        exact mersenne_not_dvd_two_pow_add_one (hS r1 hr1S).1 (hS r1 hr1S).2.1 hr1ne3 hm hr1seed
      have hc := (hg r1).2.2.1 hgne1
      exact child_inj hq hS hbal hr1S hr2S hc.1 hc.2 hgneq1 (hg r1).1 (heq ▸ (hg r2).1)
  have hS1_card : S1.card ≤ e + S2.card := by
    have hsub : S1 ⊆ S1q ∪ S1c := by
      intro r hr
      by_cases h : g r = q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S1q S1c)
    omega
  calc S.card
      ≤ (S0 ∪ (S1 ∪ S2)).card := Finset.card_le_card htri
    _ ≤ S0.card + (S1 ∪ S2).card := Finset.card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le S1 S2) _
    _ ≤ S0.card + e + 2 * S2.card := by omega

end MersenneFermatCollapse

/-- Hypothesis 1: Cunningham-chain bound for the single prime `q = 3` (`3 <= e`) with `Even a`. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 2: Cunningham-chain bound for bounded non-3 primes `5 <= q < 400 * e` with `Even a`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 400 * e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 3: Cunningham-chain bound for the locked 1/16 large-prime slice `400 * e <= q`,
`q % 24 = 17`, `Even e`, `12 <= a`, `4 | a`, `q | 2 ^ a + 1`, `3 in S`, and a parent of `3` in
`{5, 11, 23, 29, 41, 47}`. -/
def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → 2 ≤ e → 400 * e ≤ q → q % 24 = 17 → Even e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      12 ≤ a → 4 ∣ a → q ∣ 2 ^ a + 1 → 3 ∈ S →
      (∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2 h3 q e hq hq2 he2 hne9 hnosq
  by_cases hbigq : 400 * e ≤ q
  · by_cases hexc : q % 24 = 17 ∧ Even e
    · -- Locked 1/16 large-prime slice: eliminate `a % 4 = 2`, `¬ q | 2^a+1`, `3 ∉ S`, `p₁ ≥ 59`.
      obtain ⟨M2, hM2⟩ := h3 q e hq he2 hbigq hexc.1 hexc.2 hnosq
      refine ⟨max 12 ((1 + q ^ e).primeFactors.card + e + 2 * M2), fun a S => ?_⟩
      dsimp only
      intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
      have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
        (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
      dsimp only at hu
      have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
        simpa only [hu] using hbal
      have hSc := S_clean (by omega) (by omega) hSprime
      by_cases ha12 : 12 ≤ a
      · have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
        rcases hmod4 with h40 | h42
        · have h4dvd : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
          have hqseed : q ∣ 2 ^ a + 1 := by
            by_contra hndvd
            obtain ⟨p₀, hp₀, hp₀2, hp₀q, hp₀d, hp₀3⟩ :=
              exists_seed_mod3_ne_q hq (by omega) ha_even (Or.inl hndvd)
            exact case4_of_seed_mod3 hq hq2 he2 hbigq ha12 h4dvd hp₀ hp₀2 hp₀q hp₀d hp₀3 hSc hbal'
          have h3S : 3 ∈ S := by
            by_contra h3nS
            exact case4_of_three_not_mem hq hq2 he2 hbigq ha12 h3nS hSc hbal'
          have hp₁_ex : ∃ p₁ ∈ S, 3 ∣ p₁ + 1 := by
            by_contra hno
            push Not at hno
            exact case4_no_three_parent hq hq2 he2 hbigq ha12 hno hSc hbal'
          obtain ⟨p₁, hp₁S, h3p₁⟩ := hp₁_ex
          have hp₁_lt59 : p₁ < 59 := by
            by_contra hge
            exact case4_of_parent_ge59 hq hq2 he2 hbigq ha12 hp₁S h3p₁ (by omega) hSc hbal'
          have h9not : ¬ 3 ^ 2 ∣ p₁ + 1 :=
            no_sq_dvd_shift hq hSc hbal' (by norm_num) (by norm_num) (by omega) hp₁S
          have hp₁_mem : p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ) :=
            p1_small_mem (hSc p₁ hp₁S).1 (hSc p₁ hp₁S).2.1 h3p₁ h9not hp₁_lt59
          have hcoll := card_le_of_cunningham_even hq hq2 hnot3 hSc hbal'
          have hS2 := hM2 a S ha12 h4dvd hqseed h3S ⟨p₁, hp₁_mem, hp₁S⟩ hS4 hSsub hSprime hbal
          have hle : S.card ≤ (1 + q ^ e).primeFactors.card + e + 2 * M2 := by omega
          exact hle.trans (le_max_right _ _)
        · exact (case2mod4_all hq hq2 he2 hbigq ha12 h42 hSc hbal').elim
      · have hcard := two_adic_card_le hq hq2 hSc hbal'
        exact (show S.card ≤ 12 by omega).trans (le_max_left _ _)
    · -- 15/16 of all large-prime cores (`400 * e <= q`): closed unconditionally with `M = 12`.
      refine ⟨12, fun a S => ?_⟩
      dsimp only
      intro ha5 ha_even _ _ _ hSprime hbal
      have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
        (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
      dsimp only at hu
      have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
        simpa only [hu] using hbal
      have hSc := S_clean (by omega) (by omega) hSprime
      have ha_lt12 : a < 12 := by
        by_contra hge
        have ha12 : 12 ≤ a := by omega
        have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
        rcases hmod4 with h40 | h42
        · exact case4_closed_non_exc hq hq2 he2 hbigq ha12 (Nat.dvd_of_mod_eq_zero h40)
            hexc hSc hbal'
        · exact case2mod4_all hq hq2 he2 hbigq ha12 h42 hSc hbal'
      have hcard := two_adic_card_le hq hq2 hSc hbal'
      omega
  · by_cases hq3 : q = 3
    · -- Single prime `q = 3`: `3 <= e`, collapse Fermat-roots into Cunningham-chain bound `H1`.
      subst hq3
      have he3 : 3 ≤ e := by
        by_contra hlt
        have heq2 : e = 2 := by omega
        subst heq2
        exact hne9 (by norm_num)
      obtain ⟨M2, hM2⟩ := h1 e he3 hnosq
      refine ⟨(1 + 3 ^ e).primeFactors.card + e + 2 * M2, fun a S => ?_⟩
      dsimp only
      intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
      have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
        (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
      dsimp only at hu
      have hbal' : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 * (2 ^ a * 3 ^ e) * ∏ p ∈ S, p := by
        simpa only [hu] using hbal
      have hSc := S_clean (by omega) (by omega) hSprime
      have hcoll := card_le_of_cunningham_even hq hq2 hnot3 hSc hbal'
      have hS2 := hM2 a S ha5 ha_even hnot3 hS4 hSsub hSprime hbal
      omega
    · -- Bounded non-3 primes `5 <= q < 400 * e`: collapse Fermat-roots into `H2`.
      have hq5 : 5 ≤ q := by
        rcases hq.eq_two_or_odd with h | h
        · exact absurd h hq2
        · have := hq.two_le; omega
      obtain ⟨M2, hM2⟩ := h2 q e hq hq5 he2 (by omega) hnosq
      refine ⟨(1 + q ^ e).primeFactors.card + e + 2 * M2, fun a S => ?_⟩
      dsimp only
      intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
      have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
        (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
      dsimp only at hu
      have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
        simpa only [hu] using hbal
      have hSc := S_clean (by omega) (by omega) hSprime
      have hcoll := card_le_of_cunningham_even hq hq2 hnot3 hSc hbal'
      have hS2 := hM2 a S ha5 ha_even hnot3 hS4 hSsub hSprime hbal
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1
