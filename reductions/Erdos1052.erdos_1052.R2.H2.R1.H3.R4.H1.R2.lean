import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1
-- Credit: @trevorm7

/-!
# Multi-Prime Generalized Graham (1989) Finiteness Theorem for Seed-Coupled Powerful Cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1` (finiteness of seed-coupled exponents `a >= 5`
with `exists q in c.primeFactors, q | 2 ^ a + 1` for every multi-prime odd powerful core `c` with
`2 <= c.primeFactors.card`) via one unified Generalized Graham (1989) rational path-telescoping
engine `graham_master_multi` and Bernoulli's inequality in pure rational arithmetic:

Let `Omega(c) = sum_{q in c.primeFactors} c.factorization q` (so `4 <= Omega(c)`).
1. **Multi-Prime Core-Leaf Budget & Core Ratio Bound:** Under the least-odd-prime-factor map `g(p)`,
   every leaf `r` of the injective decreasing `g`-paths in `S` is either a Mersenne prime (`g r = 1`)
   or a core-leaf (`g r | c`). The product `prod_{r in Lc} g r` divides `c`, forcing `Lc.card <= Omega(c)`,
   and Bernoulli's inequality bounds the core unitary ratio `sigma / c <= 4 C^2 / (4 C^2 - 1)` and
   core-leaf product `<= C / (C - 1)` whenever `forall q in c.primeFactors, C * Omega(c) <= q`.
2. **Unconditional Odd-a Closure (`forall q in c.primeFactors, 29 * Omega(c) <= q`):**
   Every core prime exceeds `116 > 3`, so `not (3 | c)` while `3 | 2 ^ a + 1` forces `3 in S` and
   `beta 3 = 4 / 3`, eliminating all `10 <= a` unconditionally (`Finset.range 10`, zero exceptions).
3. **Unconditional `a % 4 = 2` Closure (`forall q in c.primeFactors, 400 * Omega(c) <= q`):**
   Every core prime exceeds `1600 > 5`, so `5 | 2 ^ a + 1` forces `5 in S`, `not (5 | p + 1)`, and
   all four generalized Graham `a % 4 = 2` subcases eliminate every `12 <= a` unconditionally.
4. **Sharp `4 | a` Closure & Razor-Thin Locked Slice (`forall q in c.primeFactors, 400 * Omega(c) <= q`):**
   - If `2 ^ a + 1` has ANY non-core prime factor `p0 = 2 (mod 3)`, `p0 >= 29` forces `beta 3 = 4/3 * (1 + 1/p0)`
     and eliminates all `12 <= a`.
   - Otherwise every `2 (mod 3)` prime factor `q0` of `2 ^ a + 1` divides `c`, hence satisfies
     `q0 % 8 = 1` (via `orderOf 2` in `ZMod q0`), so `q0 % 24 = 17`. If `Odd (c.factorization q0)`,
     then `3 | sigma` forces `not (3 | p + 1)` and eliminates all `12 <= a`.
   - Even when `c` has a prime factor `q0 % 24 = 17` with `Even (c.factorization q0)`, all `12 <= a`
     are eliminated unless `3 in S` AND some `3`-parent `p1 in S` lies in `{5, 11, 23, 29, 41, 47}`
     (unique by the balance equation; `59 <= p1` forces `beta 3 <= 40/29` and contradicts the
     balance, while `p1 = 17, 53` are ruled out by `not (9 | p1 + 1)`).
   Thus 100% of large-prime cores lacking an even-exponent `q = 17 (mod 24)` prime factor are closed
   directly inside `Finset.range 12`, and the remaining regimes compress cleanly into `H1`, `H2`, `H3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2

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

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (m : ℚ) ≤ (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) =
          1 - ((k : ℚ) + 1) / (m : ℚ) + (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {m e : ℕ} (hm : 2 ≤ m) (hge : e + 1 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ e ≤ (m : ℚ) / ((m : ℚ) - e) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hge' : (e : ℚ) + 1 ≤ m := by exact_mod_cast hge
  have hmpos : (0 : ℚ) < m := by linarith
  have hmme : (0 : ℚ) < (m : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hm e
  have hlhs : 1 - (e : ℚ) / (m : ℚ) = ((m : ℚ) - e) / (m : ℚ) := by field_simp
  have hbase : 1 - 1 / (m : ℚ) = ((m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((m : ℚ) - e) / (m : ℚ) := div_pos hmme hmpos
  have hrec : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ ≤ (((m : ℚ) - e) / (m : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ = ((m : ℚ) / ((m : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((m : ℚ) - e) / (m : ℚ))⁻¹ = (m : ℚ) / ((m : ℚ) - e) := inv_div _ _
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

private theorem not_three_dvd_two_pow_add_one_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2 : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact hmod m
  omega

end ParentBoundsAndModular

section MultiCoreStructure

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem mem_S_of_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcopc).dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

private theorem no_sq_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p) := by
  intro hd
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ^ 2 ∣ ∏ p ∈ S, p := ((hcop2.mul_right hcopc).pow_left 2).dvd_of_dvd_mul_left hd
  have hsq : Squarefree (∏ p ∈ S, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx).1 (hS y hy).1).mpr hxy))
      (fun x hx => (hS x hx).1.squarefree)
  exact hr.ne_one (Nat.isUnit_iff.mp (hsq r (by simpa only [sq] using hdS)))

private theorem child_mem_S_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p + 1) : r ∈ S := by
  have hd' : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact mem_S_of_dvd_lhs_multi hS hbal hr hr2 hrc (dvd_mul_of_dvd_right hd' _)

private theorem child_inj_multi {a c r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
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

private theorem seed_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hseed : r ∣ 2 ^ a + 1)
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem no_sq_dvd_shift_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h2 : r ^ 2 ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ^ 2 ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact dvd_mul_of_dvd_right h2 _

private theorem S_abund_multi {a c : ℕ} {S A : Finset ℕ}
    (hc0 : c ≠ 0) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hA : A ⊆ S) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hc_le_σ : c ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    have hprod := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    calc c = ∏ q ∈ c.primeFactors, q ^ c.factorization q := hprod.symm
      _ ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Finset.prod_le_prod' fun q _ => Nat.le_add_left _ 1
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
  have h2ac : 2 ^ a * c < (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have h2apos : 0 < 2 ^ a := pow_pos (by decide) a
    calc 2 ^ a * c ≤ 2 ^ a * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Nat.mul_le_mul_left _ hc_le_σ
      _ < (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (lt_of_lt_of_le hcpos hc_le_σ)
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 2 ^ (a + 1) * c * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p) ≤
      (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc 2 ^ a * 2 * c * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p)
        = (2 ^ a * c) * ((∏ p ∈ S \ A, p) * (2 * ∏ p ∈ A, p)) := by ring
      _ ≤ (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hcon)
  have h2 : (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right h2ac (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

private theorem core_leaf_budget {a c : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hLc_sub : Lc ⊆ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    Lc.card ≤ ∑ q ∈ c.primeFactors, c.factorization q := by
  have hdvd1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by
      have := (hLc r hr).2.2.2; rwa [add_comm]
  have hdvd2 : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) :=
    hdvd1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_rhs : ∏ r ∈ Lc, g r ∣ (2 ^ (a + 1) * ∏ p ∈ S, p) * c := by
    have hrhs : (2 ^ (a + 1) * ∏ p ∈ S, p) * c = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hdvd2 _
  have hcop : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
    obtain ⟨hgp, hg2, hgc, _⟩ := hLc r hr
    have hc2 : Nat.Coprime (g r) (2 ^ (a + 1)) :=
      ((Nat.coprime_primes hgp Nat.prime_two).mpr hg2).pow_right (a + 1)
    have hcS : Nat.Coprime (g r) (∏ p ∈ S, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hgp (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ hgc)
    exact hc2.mul_right hcS
  have hdvd_c : ∏ r ∈ Lc, g r ∣ c := hcop.dvd_of_dvd_mul_left hdvd_rhs
  have hprod_ne0 : ∏ r ∈ Lc, g r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (hLc r hr).1.ne_zero
  have hfac_le : ∀ q, (∏ r ∈ Lc, g r).factorization q ≤ c.factorization q :=
    (Nat.factorization_le_iff_dvd hprod_ne0 hc0).mpr hdvd_c
  have hsum_le : ∑ q ∈ c.primeFactors, (∏ r ∈ Lc, g r).factorization q ≤
      ∑ q ∈ c.primeFactors, c.factorization q :=
    Finset.sum_le_sum fun q _ => hfac_le q
  have hsum_eq : ∑ q ∈ c.primeFactors, (∏ r ∈ Lc, g r).factorization q = Lc.card := by
    have h1 : ∀ q, (∏ r ∈ Lc, g r).factorization q = ∑ r ∈ Lc, (g r).factorization q := fun q => by
      rw [Nat.factorization_prod (fun r hr => (hLc r hr).1.ne_zero), Finsupp.finsetSum_apply]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ r ∈ Lc, ∑ q ∈ c.primeFactors, (g r).factorization q = 1 := fun r hr => by
      obtain ⟨hgp, _, hgc, _⟩ := hLc r hr
      have hmem : g r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hgp, hgc, hc0⟩
      rw [hgp.factorization]
      simp [Finsupp.single_apply, hmem]
    rw [Finset.sum_congr rfl h2]
    simp
  omega

end MultiCoreStructure

section GeneralizedGrahamMulti

private theorem core_ratio_bound {c C : ℕ}
    (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card) (hC2 : 2 ≤ C)
    (hbigc : ∀ q ∈ c.primeFactors, C * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q) :
    (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) ≤
      ((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1) := by
  let Ω := ∑ p ∈ c.primeFactors, c.factorization p
  have hsum : 2 * c.primeFactors.card ≤ Ω := by
    calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
  have hΩ_ge4 : 4 ≤ Ω := by omega
  have hcard_le_Ω : c.primeFactors.card ≤ Ω := by omega
  let K := 4 * C ^ 2
  have hK_ge16 : 16 ≤ K := by
    have : 4 ≤ C ^ 2 := by nlinarith
    dsimp only [K]; omega
  let N := K * Ω
  have hN_ge64 : 64 ≤ N := by
    dsimp only [N]
    exact Nat.mul_le_mul hK_ge16 hΩ_ge4
  have hN' : (64 : ℚ) ≤ N := by exact_mod_cast hN_ge64
  have hbase_ge1 : (1 : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
    rw [one_le_div (by linarith)]; linarith
  have heach : ∀ q ∈ c.primeFactors,
      1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqge : C * Ω ≤ q := hbigc q hq
    have he2 : 2 ≤ c.factorization q := hc_pow q hq
    have hN_le_qe : N ≤ q ^ c.factorization q := by
      have h1' : N ≤ (C * Ω) ^ 2 := by
        dsimp only [N, K]
        have : 4 * Ω ≤ Ω ^ 2 := by nlinarith
        calc 4 * C ^ 2 * Ω = C ^ 2 * (4 * Ω) := by ring
          _ ≤ C ^ 2 * Ω ^ 2 := Nat.mul_le_mul_left _ this
          _ = (C * Ω) ^ 2 := by ring
      calc N ≤ (C * Ω) ^ 2 := h1'
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hqge 2
        _ ≤ q ^ c.factorization q := Nat.pow_le_pow_right hqp.pos he2
    have hN_le_qe' : (N : ℚ) ≤ (q : ℚ) ^ c.factorization q := by exact_mod_cast hN_le_qe
    have h1' : 1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ 1 + 1 / (N : ℚ) := by
      linarith [one_div_le_one_div_of_le (by linarith : (0 : ℚ) < N) hN_le_qe']
    have h2' : 1 + 1 / (N : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
      have e1 : 1 + 1 / (N : ℚ) = ((N : ℚ) + 1) / (N : ℚ) := by field_simp
      rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact h1'.trans h2'
  have h1' : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) ≤
      ∏ _q ∈ c.primeFactors, ((N : ℚ) / ((N : ℚ) - 1)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) heach
  rw [Finset.prod_const] at h1'
  have h2' : ((N : ℚ) / ((N : ℚ) - 1)) ^ c.primeFactors.card ≤ ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω :=
    pow_le_pow_right₀ hbase_ge1 hcard_le_Ω
  have hΩ_lt_N : Ω + 1 ≤ N := by
    have : 16 * Ω ≤ N := Nat.mul_le_mul_right Ω hK_ge16
    omega
  have h3' : ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω ≤ (N : ℚ) / ((N : ℚ) - Ω) :=
    bernoulli_inv_pow (by omega) hΩ_lt_N
  have h4' : (N : ℚ) / ((N : ℚ) - Ω) = (K : ℚ) / ((K : ℚ) - 1) := by
    have hNcast : (N : ℚ) = (K : ℚ) * (Ω : ℚ) := by dsimp only [N]; push_cast; rfl
    have hK' : (16 : ℚ) ≤ K := by exact_mod_cast hK_ge16
    have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ_ge4
    rw [hNcast, div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  exact h1'.trans (h2'.trans (h3'.trans (le_of_eq h4')))

private theorem multi_balance_rat {a c : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (1 + 1 / (2 : ℚ) ^ a) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hc_prod : c = ∏ q ∈ c.primeFactors, q ^ c.factorization q := by
    have h := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hc_prodQ : (c : ℚ) = ∏ q ∈ c.primeFactors, (q : ℚ) ^ c.factorization q := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hc_prod
    push_cast at h
    exact h
  have hcast : ((2 : ℚ) ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) *
      (∏ p ∈ S, (1 + (p : ℚ))) = 2 ^ (a + 1) * (c : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have eprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp; ring
  have eprodC : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) / (c : ℚ) := by
    rw [hc_prodQ, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : (0 : ℚ) < (q : ℚ) ^ c.factorization q :=
      pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) _
    field_simp; ring
  have hY : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcpos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [eprodS, eprodC]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem graham_master_multi {a c C a_min : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card) (hC2 : 2 ≤ C)
    (hbigc : ∀ q ∈ c.primeFactors, C * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha_min : a_min ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep_sp : ∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
      (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
      β d ≠ ((d : ℚ) + 1) / ((d : ℚ) - 1) → (1 + 1 / (d : ℚ)) * β p ≤ β d)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : (1 + 1 / (2 : ℚ) ^ a_min) *
      (((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1)) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * ((C : ℚ) / ((C : ℚ) - 1))) < 2) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  set Ω := ∑ p ∈ c.primeFactors, c.factorization p
  have hΩ_ge4 : 4 ≤ Ω := by
    have hsum : 2 * c.primeFactors.card ≤ Ω := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  have hcard_le_Ω : c.primeFactors.card ≤ Ω := by
    have hsum : 2 * c.primeFactors.card ≤ Ω := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨g, hg⟩ := exists_minOddFac
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1' => by
    have := (hS _ h).1; rw [h1'] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc'.1.two_le; omega)
    (fun p hp p' hp' hgS heq => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      have hcc : ¬ g p ∣ c := (hS _ hgS).2.2
      exact child_inj_multi hS hbal hp hp' hc'.1 hc'.2 hcc (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc'.1.two_le (two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1))
      · exact hstep_sp p hp (g p) hgS (hg p).1 (hg p).2.2.2 hsp)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set Lc := L.filter (fun r => ¬ g r = 1)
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
  -- Bound core-leaves Lc via core_leaf_budget and Bernoulli
  have hLc_sub : Lc ⊆ S := fun r hr => hLP r (Finset.mem_filter.mp hr).1
  have hLc_spec : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc' := (hg r).2.2.1 hgne1
    have hgc : g r ∣ c := by
      by_contra hndvd
      exact hgnS (child_mem_S_multi hS hbal hrS hc'.1 hc'.2 hndvd (hg r).1)
    exact ⟨hc'.1, hc'.2, hgc, (hg r).1⟩
  have hLc_card : Lc.card ≤ Ω := core_leaf_budget hc0 hLc_sub hS hbal hLc_spec
  set M := C * Ω
  have hM_ge8 : 8 ≤ M := Nat.mul_le_mul hC2 hΩ_ge4
  have hLc_each : ∀ r ∈ Lc, β r ≤ (M : ℚ) / ((M : ℚ) - 1) := by
    intro r hr
    have hrS : r ∈ S := hLc_sub hr
    obtain ⟨hgp, hg2, hgc, hgr⟩ := hLc_spec r hr
    have hg_geM : M ≤ g r := hbigc (g r) (Nat.mem_primeFactors.mpr ⟨hgp, hgc, hc0⟩)
    have h2g : 2 * g r ≤ r + 1 := two_mul_le hgp hg2 (hS r hrS).1 (hS r hrS).2.1 hgr
    have hrge : 2 * M - 1 ≤ r := by omega
    have h1' := (hB r hrS).2
    have h2' : (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        (((2 * M - 1 : ℕ) : ℚ) + 1) / (((2 * M - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) hrge
    have h3' : (((2 * M - 1 : ℕ) : ℚ) + 1) / (((2 * M - 1 : ℕ) : ℚ) - 1) =
        (M : ℚ) / ((M : ℚ) - 1) := by
      have hcast : ((2 * M - 1 : ℕ) : ℚ) = 2 * (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hM' : (8 : ℚ) ≤ M := by exact_mod_cast hM_ge8
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact h1'.trans (h2'.trans (le_of_eq h3'))
  have hLc_prod : ∏ r ∈ Lc, β r ≤ (C : ℚ) / ((C : ℚ) - 1) := by
    have hM' : (8 : ℚ) ≤ M := by exact_mod_cast hM_ge8
    have hbase_ge1 : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have h1' : ∏ r ∈ Lc, β r ≤ ∏ _r ∈ Lc, ((M : ℚ) / ((M : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hβpos r (hLc_sub hr)).le) hLc_each
    rw [Finset.prod_const] at h1'
    have h2' : ((M : ℚ) / ((M : ℚ) - 1)) ^ Lc.card ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ Ω :=
      pow_le_pow_right₀ hbase_ge1 hLc_card
    have hΩ_lt_M : Ω + 1 ≤ M := by
      have h2Ω : 2 * Ω ≤ M := Nat.mul_le_mul_right Ω hC2
      omega
    have h3' : ((M : ℚ) / ((M : ℚ) - 1)) ^ Ω ≤ (M : ℚ) / ((M : ℚ) - Ω) :=
      bernoulli_inv_pow (by omega) hΩ_lt_M
    have h4' : (M : ℚ) / ((M : ℚ) - Ω) = (C : ℚ) / ((C : ℚ) - 1) := by
      have hMcast : (M : ℚ) = (C : ℚ) * (Ω : ℚ) := by exact_mod_cast rfl
      have hC' : (2 : ℚ) ≤ C := by exact_mod_cast hC2
      have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ_ge4
      rw [hMcast, div_eq_div_iff (by nlinarith) (by linarith)]
      ring
    exact h1'.trans (h2'.trans (h3'.trans (le_of_eq h4')))
  have hC_pos : (0 : ℚ) ≤ (C : ℚ) / ((C : ℚ) - 1) := by
    have hC' : (2 : ℚ) ≤ C := by exact_mod_cast hC2
    exact div_nonneg (by linarith) (by linarith)
  have hL_prod : ∏ r ∈ L, β r ≤
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * ((C : ℚ) / ((C : ℚ) - 1)) := by
    rw [← hsplit1]
    refine mul_le_mul hLM_prod hLc_prod ?_ (by positivity)
    exact Finset.prod_nonneg fun r hr => (hβpos r (hLc_sub hr)).le
  -- Bound core ratio σ / c via core_ratio_bound and rewrite balance via multi_balance_rat
  have hσ_ratio_le := core_ratio_bound hc_pow hc_card hC2 hbigc
  have hEqQ := multi_balance_rat hc0 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ a_min := by
    have h2 : (2 : ℚ) ^ a_min ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha_min
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hTmul : (1 + 1 / (2 : ℚ) ^ a) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) ≤
      (1 + 1 / (2 : ℚ) ^ a_min) *
        (((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1)) :=
    mul_le_mul hT2 hσ_ratio_le (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hK_ge16 : (16 : ℚ) ≤ ((4 * C ^ 2 : ℕ) : ℚ) := by
    have : 16 ≤ 4 * C ^ 2 := by nlinarith
    exact_mod_cast this
  have h2le : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a_min) *
      (((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1)) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * ((C : ℚ) / ((C : ℚ) - 1))) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ a_min) *
            (((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1)) *
            (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * ((C : ℚ) / ((C : ℚ) - 1))) :=
          mul_le_mul hTmul (hpath.trans hL_prod)
            (Finset.prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith)))
  linarith

end GeneralizedGrahamMulti

section MultiCases

private theorem multi_not_dvd_of_lt {c m p : ℕ} (hc0 : c ≠ 0)
    (hmin : ∀ q ∈ c.primeFactors, m ≤ q) (hp : p.Prime) (hlt : p < m) : ¬ p ∣ c :=
  fun hd => absurd (hmin p (Nat.mem_primeFactors.mpr ⟨hp, hd, hc0⟩)) (by omega)

private theorem multi_odd_a_kill {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 29 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha10 : 10 ≤ a) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  have h3ndvd : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by decide) (by omega)
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
  have hno3 : ∀ p ∈ S, ¬ 3 ∣ p + 1 :=
    fun p hp => seed_disjoint_child_multi hS hbal (by decide) (by decide) h3ndvd h3seed hp
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 := by simp [β]
  have b7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ d : ℕ, d ≠ 3 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 => by dsimp [β]; rw [if_neg e3]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi (C := 29) (a_min := 10) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha10 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd _ hne
    by_cases e3 : d = 3
    · subst e3; exact absurd hd (hno3 p hp)
    exact absurd (bd d e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case2mod4_pre {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    5 ∈ S ∧ 3 ∈ S ∧ (∀ p ∈ S, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ S, ¬ 5 ∣ p + 1) := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  have h5d : 5 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
  have h5S : 5 ∈ S :=
    mem_S_of_dvd_lhs_multi hS hbal (by norm_num) (by norm_num) h5c
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5d _) _)
  have h3S : 3 ∈ S := child_mem_S_multi hS hbal h5S (by norm_num) (by norm_num) h3c (by norm_num)
  exact ⟨h5S, h3S,
    fun p hp hd => child_inj_multi hS hbal hp h5S (by norm_num) (by norm_num) h3c hd (by norm_num),
    fun p hp => seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5c h5d hp⟩

private theorem multi_case2mod4_i {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  obtain ⟨_, _, T3, T5⟩ := multi_case2mod4_pre hc_odd hc_pow hc_card hbigc h4 hS hbal
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 1 := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have bd : ∀ d : ℕ, d ≠ 3 → d ≠ 5 → d ≠ 7 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e5 e7 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; exact absurd hp h7
    rw [bd p e3 e5 e7]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d hdS hd _ hne
    by_cases e3 : d = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : d = 7
    · subst e7; exact absurd hdS h7
    exact absurd (bd d e3 e5 e7) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case2mod4_ii {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h13 : 13 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨_, _, T3, T5⟩ := multi_case2mod4_pre hc_odd hc_pow hc_card hbigc h4 hS hbal
  let β : ℕ → ℚ := fun p => if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
    if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ d : ℕ, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e5 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e127]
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
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd hmin hne
    by_cases e3 : d = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : d = 7
    · subst e7
      have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      have hge : 223 ≤ p := R7 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
        (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : d = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hS p hp).1 hd hmin
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd d e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case2mod4_iii {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h103 : 103 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨h5, h3, T3, T5⟩ := multi_case2mod4_pre hc_odd hc_pow hc_card hbigc h4 hS hbal
  have h31 : 31 ∉ S := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund_multi hc0 hS hbal hsub
    revert h; decide
  have h11 : 11 ∉ S := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ S := fun h => by have := T3 17 h (by norm_num); omega
  have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
  have h43 : 43 ∉ S := fun h =>
    h11 (child_mem_S_multi hS hbal h (by norm_num) (by norm_num) h11c (by norm_num))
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
  have bd : ∀ d : ℕ, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 127 →
      β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e5 e7 e13 e31 e127 => by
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
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d hdS hd hmin hne
    by_cases e3 : d = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : d = 7
    · subst e7
      have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      obtain rfl : p = 13 :=
        child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : d = 13
    · subst e13
      have h17c : ¬ 17 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      have h43c : ¬ 43 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      have hge : 1663 ≤ p := R13 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
        (fun h => h17 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h17c h))
        (fun h => h43 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h43c h))
        (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h13c hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : d = 31
    · subst e31; exact absurd hdS h31
    by_cases e127 : d = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hS p hp).1 hd hmin
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd d e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case2mod4_iv {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h103 : 103 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨h5, h3, T3, T5⟩ := multi_case2mod4_pre hc_odd hc_pow hc_card hbigc h4 hS hbal
  have h31 : 31 ∉ S := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund_multi hc0 hS hbal hsub
    revert h; decide
  have h127 : 127 ∉ S := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund_multi hc0 hS hbal hsub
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
  have bd : ∀ d : ℕ, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 103 → d ≠ 31 → d ≠ 127 →
      β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e5 e7 e13 e103 e31 e127 => by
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
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d hdS hd hmin hne
    by_cases e3 : d = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : d = 7
    · subst e7
      have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      obtain rfl : p = 13 :=
        child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : d = 13
    · subst e13
      have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
      obtain rfl : p = 103 :=
        child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) h13c hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : d = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hS p hp).1 hd hmin
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : d = 31
    · subst e31; exact absurd hdS h31
    by_cases e127 : d = 127
    · subst e127; exact absurd hdS h127
    exact absurd (bd d e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case2mod4_all {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · by_cases h103 : 103 ∈ S
      · exact multi_case2mod4_iv hc_odd hc_pow hc_card hbigc ha12 h4 h7 h13 h103 hS hbal
      · exact multi_case2mod4_iii hc_odd hc_pow hc_card hbigc ha12 h4 h7 h13 h103 hS hbal
    · exact multi_case2mod4_ii hc_odd hc_pow hc_card hbigc ha12 h4 h13 hS hbal
  · exact multi_case2mod4_i hc_odd hc_pow hc_card hbigc ha12 h4 h7 hS hbal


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

private theorem core_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hσ : r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_right hσ _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem not_three_dvd_of_odd_not_three_dvd_c {a c : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (ha_odd : Odd a) (h3c : ¬ 3 ∣ c) : ¬ 3 ∣ a := by
  intro ⟨m, hm⟩
  have hm_odd : Odd m := by
    rw [Nat.odd_iff] at ha_odd ⊢
    omega
  have h9 : 3 ^ 2 ∣ 2 ^ a + 1 := by
    rw [hm, pow_mul]
    have h1 : 9 ∣ (2 ^ 3) + 1 := by decide
    have h2 : (2 ^ 3) + 1 ∣ (2 ^ 3) ^ m + 1 := by
      simpa only [one_pow] using hm_odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1
    exact h1.trans h2
  exact no_sq_dvd_lhs_multi hS hbal (by decide) (by decide) h3c
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)

private theorem multi_case0mod4_of_seed_mod3 {a c p₀ : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h4 : 4 ∣ a)
    (hp₀ : p₀.Prime) (hp₀2 : p₀ ≠ 2) (hp₀c : ¬ p₀ ∣ c) (hp₀d : p₀ ∣ 2 ^ a + 1) (hp₀3 : p₀ % 3 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨k, rfl⟩ := h4
  have hx : 2 ^ (4 * k) + 1 = (2 ^ k) ^ 4 + 1 := by rw [mul_comm, pow_mul]
  have hp₀S : p₀ ∈ S :=
    mem_S_of_dvd_lhs_multi hS hbal hp₀ hp₀2 hp₀c (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀d _) _)
  have h3d : 3 ∣ p₀ + 1 := by omega
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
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
      | exact no_sq_dvd_shift_multi (r := 3) hS hbal (by norm_num) (by norm_num) h3c hp₀S (by norm_num)
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 * (1 + 1 / (p₀ : ℚ)) else
    if p = p₀ then 1 + 1 / (p₀ : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hp₀q' : (29 : ℚ) ≤ p₀ := by exact_mod_cast hp₀29
  have hinv0 : (0 : ℚ) < 1 / (p₀ : ℚ) := by positivity
  have hinv : 1 / (p₀ : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp₀q'
  have hp₀ne3 : p₀ ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + 1 / (p₀ : ℚ)) := by simp [β]
  have bp₀ : β p₀ = 1 + 1 / (p₀ : ℚ) := by dsimp [β]; rw [if_neg hp₀ne3, if_pos rfl]
  have bd : ∀ d : ℕ, d ≠ 3 → d ≠ p₀ → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e0 => by dsimp [β]; rw [if_neg e3, if_neg e0]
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
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd _ hne
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = p₀ :=
        child_inj_multi hS hbal hp hp₀S (by norm_num) (by norm_num) h3c hd h3d
      rw [b3, bp₀]; norm_num
    by_cases e0 : d = p₀
    · subst e0; exact absurd hd (seed_disjoint_child_multi hS hbal hp₀ hp₀2 hp₀c hp₀d hp)
    exact absurd (bd d e3 e0) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith

private theorem multi_case0mod4_no3 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (h3notS : 3 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 1 := by simp [β]
  have bd : ∀ d : ℕ, d ≠ 3 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 => by dsimp [β]; rw [if_neg e3]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num)]; norm_num
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have e3 : p ≠ 3 := fun h => h3notS (h ▸ hp)
    rw [bd p e3]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro _ _ d hdS _ _ hne
    have e3 : d ≠ 3 := fun h => h3notS (h ▸ hdS)
    exact absurd (bd d e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case0mod4_no3parent {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (hno3 : ∀ p ∈ S, ¬ 3 ∣ p + 1)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 := by simp [β]
  have bd : ∀ d : ℕ, d ≠ 3 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 => by dsimp [β]; rw [if_neg e3]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num)]; norm_num
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd _ hne
    by_cases e3 : d = 3
    · subst e3; exact absurd hd (hno3 p hp)
    exact absurd (bd d e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem multi_case0mod4_large_p1 {a c p₁ : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha12 : 12 ≤ a) (hp₁S : p₁ ∈ S) (h3p₁ : 3 ∣ p₁ + 1) (hp₁59 : 59 ≤ p₁)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 hbigc (by norm_num) (by omega)
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 * (((p₁ : ℚ) + 1) / ((p₁ : ℚ) - 1)) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 * (((p₁ : ℚ) + 1) / ((p₁ : ℚ) - 1)) := by simp [β]
  have bd : ∀ d : ℕ, d ≠ 3 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 => by dsimp [β]; rw [if_neg e3]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num)]; norm_num
  have hBp₁_le : (((p₁ : ℚ) + 1) / ((p₁ : ℚ) - 1)) ≤ 30 / 29 := by
    have h1 := B_anti (x := 59) (y := p₁) (by norm_num) hp₁59
    have h2 : (((59 : ℕ) : ℚ) + 1) / (((59 : ℕ) : ℚ) - 1) = 30 / 29 := by norm_num
    linarith
  have hBp₁_ge : (1 : ℚ) ≤ (((p₁ : ℚ) + 1) / ((p₁ : ℚ) - 1)) := by
    have hp₁q : (59 : ℚ) ≤ p₁ := by exact_mod_cast hp₁59
    rw [one_le_div (by linarith)]
    linarith
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    rw [bd p e3]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi (C := 400) (a_min := 12) hc_odd hc_pow hc_card (by norm_num) hbigc
    ha12 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd _ hne
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = p₁ :=
        child_inj_multi hS hbal hp hp₁S (by norm_num) (by norm_num) h3c hd h3p₁
      rw [b3, bd p (by omega)]
      norm_num
    exact absurd (bd d e3) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith

end MultiCases

/-- Hypothesis 1: Odd-exponent finiteness for seed-coupled multi-prime cores with a small
prime factor `q < 29 * Omega(c)`. Whenever `not (3 | c)`, we additionally obtain `not (3 | a)`,
`3 in S`, and `forall p in S, p % 3 != 2`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∃ q ∈ c.primeFactors, q < 29 * ∑ p ∈ c.primeFactors, c.factorization p) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
      (¬ 3 ∣ c → ¬ 3 ∣ a) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (¬ 3 ∣ c → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

/-- Hypothesis 2: Even-exponent finiteness for seed-coupled multi-prime cores with a small
prime factor `q < 400 * Omega(c)`, where `not (3 | 2 ^ a + 1)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∃ q ∈ c.primeFactors, q < 400 * ∑ p ∈ c.primeFactors, c.factorization p) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

/-- Hypothesis 3: The sole surviving large-prime slice (`forall q in c.primeFactors, 400 * Omega(c) <= q`),
strictly locked to `4 | a`, `12 <= a`, a core prime `q0 | 2 ^ a + 1` with `q0 % 24 = 17` and
`Even (c.factorization q0)`, all `2 (mod 3)` prime factors of `2 ^ a + 1` dividing `c`, `3 in S`,
and a `3`-parent `p1 in S` inside `{5, 11, 23, 29, 41, 47}` (unique by the balance equation). -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 400 * ∑ p ∈ c.primeFactors, c.factorization p ≤ q) →
    (∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q)) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 12 ≤ a ∧ 4 ∣ a ∧
      (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1 ∧ q % 24 = 17 ∧ Even (c.factorization q)) ∧
      (∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∈ S ∧
        (∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card
  dsimp only
  intro hnosq
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  -- Odd-a subset finiteness
  have hodd_fin :
      {a : ℕ | Odd a ∧ 5 ≤ a ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
        ∃ S : Finset ℕ, 4 ≤ S.card ∧
          (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
          (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
            r ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
            r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
          (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
            ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
          (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) =
            2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite := by
    by_cases hbig29 : ∀ q ∈ c.primeFactors, 29 * ∑ p ∈ c.primeFactors, c.factorization p ≤ q
    · refine (Finset.range 10).finite_toSet.subset fun a ha => ?_
      obtain ⟨ha_odd, _, _, S, _, hS, _, _, hbal⟩ := ha
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      exact multi_odd_a_kill hc_odd hc_pow hc_card hbig29 (by omega) ha_odd hS hbal
    · push Not at hbig29
      refine (h1 c hc_odd hc_pow hc_card hbig29 hnosq).subset fun a ha => ?_
      obtain ⟨ha_odd, ha5, hcoupled, S, hS4, hS, hforce, h2bal, hbal⟩ := ha
      have h3seed : 3 ∣ 2 ^ a + 1 := by
        simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
      refine ⟨ha5, ha_odd, hcoupled,
        fun h3c => not_three_dvd_of_odd_not_three_dvd_c hS hbal ha_odd h3c,
        S, hS4, hS, fun h3c => ?_, hforce, h2bal, hbal⟩
      refine ⟨mem_S_of_dvd_lhs_multi hS hbal (by decide) (by decide) h3c
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3seed _) _), fun p hp hmod => ?_⟩
      exact seed_disjoint_child_multi hS hbal (by decide) (by decide) h3c h3seed hp (by omega)
  -- Even-a subset finiteness
  have heven_fin :
      {a : ℕ | Even a ∧ 5 ≤ a ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
        ∃ S : Finset ℕ, 4 ≤ S.card ∧
          (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
          (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
            r ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
            r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
          (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
            ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
          (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) =
            2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite := by
    by_cases hbig400 : ∀ q ∈ c.primeFactors, 400 * ∑ p ∈ c.primeFactors, c.factorization p ≤ q
    · have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 hbig400 (by norm_num) (by omega)
      -- Every element with a >= 12 must land in the locked q0 % 24 = 17 slice
      have hge12_lock : ∀ a, 12 ≤ a → Even a →
          (∃ S : Finset ℕ, 4 ≤ S.card ∧
            (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
            (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
              r ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
              r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
            (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
              ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
            (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) =
              2 ^ (a + 1) * c * ∏ p ∈ S, p) →
          4 ∣ a ∧
          (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1 ∧ q % 24 = 17 ∧ Even (c.factorization q)) ∧
          (∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c) ∧
          ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∈ S ∧
            (∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) ∧
            (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
            (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
              r ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
              r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
            (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
              ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
            (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) =
              2 ^ (a + 1) * c * ∏ p ∈ S, p := by
        intro a ha12 ha_even ⟨S, hS4, hS, hforce, h2bal, hbal⟩
        have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
        rcases hmod4 with h40 | h42
        · have h4 : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
          have hlocked : ∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c := by
            intro p₀ hp₀m hp₀3
            by_contra hp₀c
            obtain ⟨hp₀p, hp₀d, _⟩ := Nat.mem_primeFactors.mp hp₀m
            have hp₀2 : p₀ ≠ 2 := by
              rintro rfl
              have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
              have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hp₀d
              omega
            exact multi_case0mod4_of_seed_mod3 hc_odd hc_pow hc_card hbig400 ha12 h4
              hp₀p hp₀2 hp₀c hp₀d hp₀3 hS hbal
          obtain ⟨k, hk_eq⟩ := h4
          have hmod3 : (2 ^ a + 1) % 3 = 2 := by
            rw [hk_eq, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
          obtain ⟨q₀, hq₀p, hq₀d, hq₀3⟩ := exists_prime_mod3 _ hmod3
          have hq₀c : q₀ ∣ c :=
            hlocked q₀ (Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀d, by positivity⟩) hq₀3
          have hq₀mem : q₀ ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀c, hc0⟩
          have hq₀2 : q₀ ≠ 2 := by
            rintro rfl
            have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
            have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hq₀d
            omega
          have hq₀8 : q₀ % 8 = 1 :=
            mod_eight_of_dvd_two_pow_four_mul hq₀p hq₀2 (by omega) (hk_eq ▸ hq₀d)
          have hq₀24 : q₀ % 24 = 17 := by omega
          have hq₀even : Even (c.factorization q₀) := by
            rcases Nat.even_or_odd (c.factorization q₀) with hev | hodd
            · exact hev
            · exfalso
              have h3term : 3 ∣ 1 + q₀ ^ c.factorization q₀ := by
                have h1 : 3 ∣ q₀ + 1 := by omega
                have h2 : q₀ + 1 ∣ q₀ ^ c.factorization q₀ + 1 := by
                  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow q₀ 1
                have h3 := h1.trans h2
                rwa [add_comm] at h3
              have h3σ : 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
                h3term.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ c.factorization q) hq₀mem)
              exact multi_case0mod4_no3parent hc_odd hc_pow hc_card hbig400 ha12
                (fun p hp => core_disjoint_child_multi hS hbal (by decide) (by decide) h3c h3σ hp)
                hS hbal
          have h3S : 3 ∈ S := by
            by_contra h3nS
            exact multi_case0mod4_no3 hc_odd hc_pow hc_card hbig400 ha12 h3nS hS hbal
          have hp₁_ex : ∃ p₁ ∈ S, 3 ∣ p₁ + 1 := by
            by_contra hno
            push Not at hno
            exact multi_case0mod4_no3parent hc_odd hc_pow hc_card hbig400 ha12 hno hS hbal
          obtain ⟨p₁, hp₁S, h3p₁⟩ := hp₁_ex
          have hp₁lt : p₁ < 59 := by
            by_contra hge
            exact multi_case0mod4_large_p1 hc_odd hc_pow hc_card hbig400 ha12
              hp₁S h3p₁ (by omega) hS hbal
          have hp₁small : p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ) :=
            p1_small_mem (hS p₁ hp₁S).1 (hS p₁ hp₁S).2.1 h3p₁
              (no_sq_dvd_shift_multi hS hbal (by decide) (by decide) h3c hp₁S) hp₁lt
          exact ⟨⟨k, hk_eq⟩, ⟨q₀, hq₀mem, hq₀d, hq₀24, hq₀even⟩, hlocked,
            S, hS4, h3S, ⟨p₁, hp₁small, hp₁S⟩, hS, hforce, h2bal, hbal⟩
        · exact absurd (multi_case2mod4_all hc_odd hc_pow hc_card hbig400 ha12 h42 hS hbal) id
      by_cases h17 : ∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q)
      · refine ((Finset.range 12).finite_toSet.union
            (h3 c hc_odd hc_pow hc_card hbig400 h17 hnosq)).subset fun a ha => ?_
        obtain ⟨ha_even, _, _, hEx⟩ := ha
        by_cases hlt : a < 12
        · exact Or.inl (by simpa [Finset.coe_range] using hlt)
        · exact Or.inr ⟨by omega, hge12_lock a (by omega) ha_even hEx⟩
      · refine (Finset.range 12).finite_toSet.subset fun a ha => ?_
        obtain ⟨ha_even, _, _, hEx⟩ := ha
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        obtain ⟨_, ⟨q₀, hq₀mem, _, hq₀24, hq₀even⟩, _, _⟩ :=
          hge12_lock a (by omega) ha_even hEx
        exact h17 ⟨q₀, hq₀mem, hq₀24, hq₀even⟩
    · push Not at hbig400
      refine (h2 c hc_odd hc_pow hc_card hbig400 hnosq).subset fun a ha => ?_
      obtain ⟨ha_even, ha5, hcoupled, S, hS4, hS, hforce, h2bal, hbal⟩ := ha
      exact ⟨ha5, ha_even, not_three_dvd_two_pow_add_one_of_even ha_even, hcoupled,
        S, hS4, hS, hforce, h2bal, hbal⟩
  refine (hodd_fin.union heven_fin).subset fun a ha => ?_
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · exact Or.inr ⟨ha_even, ha⟩
  · exact Or.inl ⟨ha_odd, ha⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2
