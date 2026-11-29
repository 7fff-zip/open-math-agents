import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2
-- Credit: @trevorm7

/-!
# Generalized Graham (1989) Path Bound and Mersenne-Fermat Collapse for Odd-a Prime-Power Cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2` (support-cardinality bound for odd-exponent
`Odd a` unitary balance solutions with single prime-power core `c = q ^ e`) by proving three
unconditional structural theorems built on the single least-odd-prime-factor map `g(p)`:

1. **Generalized Graham (1989) Path-Bound Theorem (`29 * e <= q`):**
   Every leaf of the injective decreasing `g`-paths in `S` is either a Mersenne prime (`g r = 1`)
   or a `q`-leaf (`g r = q`, so `2 * q - 1 <= r`). By the `q`-adic valuation budget on the RHS,
   there are at most `e` `q`-leaves. Since `Odd a` and `q != 3` force `3 | 2 ^ a + 1`, the prime
   `3` has no parent in `S` (`beta 3 = 4 / 3`). Combining Graham's rational path/tail bounds with
   Bernoulli's inequality `(q / (q - 1)) ^ e <= q / (q - e) <= 29 / 28` contradicts the balance
   equation for every `10 <= a`, forcing `a <= 9` and closing ALL cores with `29 * e <= q`
   unconditionally with `M = 10`.
2. **Mod-3 Collision Law (`q % 3 = 2` and `Odd e`):**
   For `Odd a` and `q != 3`, `3 | 2 ^ a + 1` excludes every prime `p == 2 (mod 3)` from `S`
   and closes all odd-exponent cores with `q % 3 = 2` unconditionally with `M = 0`.
3. **Mersenne-Fermat Exclusion and Fermat-to-Cunningham Collapse:**
   No Mersenne prime `p >= 7` can divide `2 ^ a + 1` (since `p = 2 ^ m - 1` prime forces `Odd m`,
   hence `Odd (orderOf (2 : ZMod p))`, contradicting `2 ^ a == -1 (mod p)`). Consequently `g`
   injects all Fermat-root primes in `S` outside `{3}` and the at-most-`e` `q`-divisible primes
   into the Cunningham-chain primes `S2`, giving `S.card <= (1 + q ^ e).primeFactors.card + e + 1 + 2 * S2.card`.

This closes the entire infinite family `29 * e <= q` and all `(q % 3 = 2, Odd e)` cores, reducing
the remaining problem to bounding ONLY the Cunningham-chain primes `S2` in two strictly narrower
regimes: `H1` (`q = 3`) and `H2` (`5 <= q < 29 * e` with `forall p in S, p % 3 != 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1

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
  have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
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
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_⟩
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

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hr)

end RationalBounds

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
    (hq : q.Prime) (hq2 : q ≠ 2) (_ha : 1 ≤ a)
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

private theorem not_mod_three_eq_two_of_odd_a {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq3 : q ≠ 3) (ha_odd : Odd a)
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) :
    ∀ p ∈ S, p % 3 ≠ 2 := by
  intro p hp hmod
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
  have h3p : 3 ∣ p + 1 := by omega
  exact seed_disjoint_child hq hS hbal (by decide) (by decide) (Ne.symm hq3) h3seed hp h3p

private theorem odd_a_odd_e_mod_three_impossible {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq3mod : q % 3 = 2) (ha_odd : Odd a) (he_odd : Odd e)
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) : False := by
  have h3ne_q : (3 : ℕ) ≠ q := by omega
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
  have h3q : 3 ∣ 1 + q ^ e := by
    have h1 : 3 ∣ q + 1 := by omega
    have h2 : q + 1 ∣ q ^ e + 1 := by
      simpa only [one_pow] using he_odd.nat_add_dvd_pow_add_pow q 1
    have h3 : 3 ∣ q ^ e + 1 := h1.trans h2
    rwa [add_comm] at h3
  have h9 : 3 ^ 2 ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ x ∈ S, (1 + x) := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul h3seed h3q) _
  exact no_sq_dvd_lhs hq hS hbal (by decide) (by decide) h3ne_q h9

end SinglePowStructure

section GeneralizedGraham

private theorem graham_odd_a_large_q {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) (hbigq : 29 * e ≤ q)
    (ha10 : 10 ≤ a) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) : False := by
  have hq58 : 58 ≤ q := by omega
  have hq3 : q ≠ 3 := by omega
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
  have hno3par : ∀ p ∈ S, ¬ 3 ∣ p + 1 :=
    fun p hp => seed_disjoint_child hq hS hbal (by decide) (by decide) (Ne.symm hq3) h3seed hp
  obtain ⟨g, hg⟩ := exists_minOddFac
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have hβ31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have hβ127 : β 127 = 64 / 63 := by dsimp [β]; norm_num
  have hβne3 : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    dsimp [β]; rw [if_neg hp]
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [hβ3]; norm_num
    · rw [hβne3 p e3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1 => by
    have := (hS _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  -- Apply path_bound to S
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc := (hg p).2.2 (hg1 p hp hgS)
      have h2 := two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' hgS heq => by
      have hc := (hg p).2.2 (hg1 p hp hgS)
      have hcq : g p ≠ q := (hS _ hgS).2.2
      exact child_inj hq hS hbal hp hp' hc.1 hc.2 hcq (hg p).1
        (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => by
      have hc := (hg p).2.2 (hg1 p hp hgS)
      have hne3 : g p ≠ 3 := by
        intro h3
        exact hno3par p hp (h3 ▸ (hg p).1)
      rw [hβne3 (g p) hne3]
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
        (B_step hc.1.two_le (two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1)))
  -- Partition leaves L into Mersenne leaves (g r = 1) and q-leaves (g r = q)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set LQ := L.filter (fun r => ¬ g r = 1)
  -- Split Mersenne leaves LM at 8191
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
        · rw [hβ3]; norm_num
        · rw [hβ7]; norm_num
        · rw [hβ31]; norm_num
        · rw [hβ127]; norm_num)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact ⟨h1, by omega⟩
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
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail ?_ ?_
    · exact Finset.prod_nonneg fun r hr =>
        (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le
    · rw [hβ3, hβ7, hβ31, hβ127]; norm_num
  -- Bound q-leaves LQ: every r ∈ LQ satisfies g r = q, hence q ∣ r + 1 and 2 * q - 1 ≤ r
  have hLQ_sub : LQ ⊆ S.filter (fun p => q ∣ p + 1) := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc := (hg r).2.2 hgne1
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
    have h1 := (hB r hrS).2
    have h2 : (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        (((2 * q - 1 : ℕ) : ℚ) + 1) / (((2 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) hrge
    have h3 : (((2 * q - 1 : ℕ) : ℚ) + 1) / (((2 * q - 1 : ℕ) : ℚ) - 1) =
        (q : ℚ) / ((q : ℚ) - 1) := by
      have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hq' : (58 : ℚ) ≤ q := by exact_mod_cast hq58
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact h1.trans (h2.trans (le_of_eq h3))
  have hLQ_prod : ∏ r ∈ LQ, β r ≤ 29 / 28 := by
    have hq' : (58 : ℚ) ≤ q := by exact_mod_cast hq58
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have h1 : ∏ r ∈ LQ, β r ≤ ∏ _r ∈ LQ, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le) hLQ_each
    rw [Finset.prod_const] at h1
    have h2 : ((q : ℚ) / ((q : ℚ) - 1)) ^ LQ.card ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ e :=
      pow_le_pow_right₀ hbase_ge1 hLQ_card
    have h3 : ((q : ℚ) / ((q : ℚ) - 1)) ^ e ≤ (q : ℚ) / ((q : ℚ) - e) :=
      bernoulli_inv_pow (by omega) (by omega)
    have h4 : (q : ℚ) / ((q : ℚ) - e) ≤ 29 / 28 := by
      have hbigq' : 29 * (e : ℚ) ≤ q := by exact_mod_cast hbigq
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans (h2.trans (h3.trans h4))
  -- Combine leaf products
  have hL_prod : ∏ r ∈ L, β r ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (29 / 28) := by
    rw [← hsplit1]
    refine mul_le_mul hLM_prod hLQ_prod ?_ ?_
    · exact Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le
    · rw [hβ3, hβ7, hβ31, hβ127]; norm_num
  -- Rewrite the balance equation over ℚ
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
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha10
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hTq : 1 + 1 / (q : ℚ) ^ e ≤ 3365 / 3364 := by
    have hq2le : (3364 : ℕ) ≤ q ^ e := by
      calc (3364 : ℕ) = 58 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq58 2
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he2
    have hq2le' : (3364 : ℚ) ≤ (q : ℚ) ^ e := by exact_mod_cast hq2le
    have : 1 / (q : ℚ) ^ e ≤ 1 / 3364 := one_div_le_one_div_of_le (by norm_num) hq2le'
    norm_num at this ⊢
    linarith
  have hTmul : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ e) ≤ (1025 / 1024) * (3365 / 3364) :=
    mul_le_mul hT2 hTq (by positivity) (by norm_num)
  have h2le : (2 : ℚ) ≤ (1025 / 1024) * (3365 / 3364) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (29 / 28)) := by
    rw [← hEqQ]
    exact mul_le_mul hTmul (hpath.trans hL_prod)
      (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  rw [hβ3, hβ7, hβ31, hβ127] at h2le
  norm_num at h2le

end GeneralizedGraham

section MersenneFermatCollapse

private theorem mersenne_not_dvd_two_pow_add_one {p a m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (_ha1 : 1 ≤ a)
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

private theorem card_le_of_cunningham {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha1 : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p) :
    S.card ≤ (1 + q ^ e).primeFactors.card + e + 1 +
      2 * (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card := by
  set S0 := (1 + q ^ e).primeFactors
  set S1 := S.filter (fun p => p ∣ 2 ^ a + 1)
  set S2 := S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)
  -- Prime supply trichotomy: S ⊆ S0 ∪ (S1 ∪ S2)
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
  -- Collapse S1 into S2 via g injection
  obtain ⟨g, hg⟩ := exists_minOddFac
  set S1' := S1.erase 3
  set S1q := S1'.filter (fun r => g r = q)
  set S1c := S1'.filter (fun r => g r ≠ q)
  have hS1q_sub : S1q ⊆ S.filter (fun p => q ∣ p + 1) := by
    intro r hr
    obtain ⟨hr1', hgq⟩ := Finset.mem_filter.mp hr
    have hrS : r ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr1')).1
    exact Finset.mem_filter.mpr ⟨hrS, hgq ▸ (hg r).1⟩
  have hS1q_card : S1q.card ≤ e :=
    (Finset.card_le_card hS1q_sub).trans (q_leaf_budget hq hq2 hS hbal)
  have hS1c_card : S1c.card ≤ S2.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro r hr
      obtain ⟨hr1', hgneq⟩ := Finset.mem_filter.mp hr
      have hrne3 : r ≠ 3 := Finset.ne_of_mem_erase hr1'
      obtain ⟨hrS, hrseed⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr1')
      have hgne1 : g r ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := (hg r).2.1 h1
        exact mersenne_not_dvd_two_pow_add_one (hS r hrS).1 (hS r hrS).2.1 hrne3 ha1 hm hrseed
      have hc := (hg r).2.2 hgne1
      have hmem : g r ∈ S :=
        child_mem_S hq hS hbal hrS hc.1 hc.2 hgneq (hg r).1
      have h2 := two_mul_le hc.1 hc.2 (hS r hrS).1 (hS r hrS).2.1 (hg r).1
      have hc3 : 3 ≤ g r := by
        rcases hc.1.eq_two_or_odd with h | h
        · exact absurd h hc.2
        · have := hc.1.two_le; omega
      exact Finset.mem_filter.mpr ⟨hmem, r, hrS, by omega, (hg r).1⟩
    · intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1', hgneq1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2', _⟩ := Finset.mem_filter.mp hr2
      have hr1ne3 : r1 ≠ 3 := Finset.ne_of_mem_erase hr1'
      obtain ⟨hr1S, hr1seed⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr1')
      obtain ⟨hr2S, _⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr2')
      have hgne1 : g r1 ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := (hg r1).2.1 h1
        exact mersenne_not_dvd_two_pow_add_one (hS r1 hr1S).1 (hS r1 hr1S).2.1 hr1ne3 ha1 hm hr1seed
      have hc := (hg r1).2.2 hgne1
      exact child_inj hq hS hbal hr1S hr2S hc.1 hc.2 hgneq1
        (hg r1).1 (heq ▸ (hg r2).1)
  have hS1'_card : S1'.card ≤ e + S2.card := by
    have hsub : S1' ⊆ S1q ∪ S1c := by
      intro r hr
      by_cases h : g r = q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S1q S1c)
    omega
  have hS1_card : S1.card ≤ S1'.card + 1 := by
    by_cases h3 : 3 ∈ S1
    · have hpos3 : 0 < S1.card := Finset.card_pos.mpr ⟨3, h3⟩
      have heq3 : S1'.card = S1.card - 1 := Finset.card_erase_of_mem h3
      omega
    · have : S1' = S1 := Finset.erase_eq_of_notMem h3
      rw [this]; omega
  calc S.card
      ≤ (S0 ∪ (S1 ∪ S2)).card := Finset.card_le_card htri
    _ ≤ S0.card + (S1 ∪ S2).card := Finset.card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le S1 S2) _
    _ ≤ S0.card + e + 1 + 2 * S2.card := by omega

end MersenneFermatCollapse

/-- Hypothesis 1: Cunningham-chain bound for the single prime `q = 3` (`3 <= e`) with `Odd a`. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 2: Cunningham-chain bound for bounded-prime non-3 cores `5 <= q < 29 * e`
excluding `(q % 3 = 2, Odd e)`, with `Odd a`, `3 in S`, `not (3 | a)`, and `forall p in S, p % 3 != 2`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 q e hq hq2 he2 hne9 hnosq
  by_cases hbigq : 29 * e ≤ q
  · -- Infinite family `29 * e <= q`: closed unconditionally with `M = 10` via Generalized Graham.
    refine ⟨10, fun a S => ?_⟩
    dsimp only
    intro ha5 ha_odd _ _ _ hSprime hbal
    have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
      (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
    dsimp only at hu
    have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
      simpa only [hu] using hbal
    have hSc := S_clean (by omega) (by omega) hSprime
    have ha_lt10 : a < 10 := by
      by_contra hge
      exact graham_odd_a_large_q hq hq2 he2 hbigq (by omega) ha_odd hSc hbal'
    have hcard := two_adic_card_le hq hq2 (by omega) hSc hbal'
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
      refine ⟨(1 + 3 ^ e).primeFactors.card + e + 1 + 2 * M2, fun a S => ?_⟩
      dsimp only
      intro ha5 ha_odd _ hS4 hSsub hSprime hbal
      have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
        (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
      dsimp only at hu
      have hbal' : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 * (2 ^ a * 3 ^ e) * ∏ p ∈ S, p := by
        simpa only [hu] using hbal
      have hSc := S_clean (by omega) (by omega) hSprime
      have hcoll := card_le_of_cunningham hq hq2 (by omega) hSc hbal'
      have hS2 := hM2 a S ha5 ha_odd hS4 hSsub hSprime hbal
      omega
    · -- Bounded non-3 primes `5 <= q < 29 * e`.
      have hq5 : 5 ≤ q := by
        rcases hq.eq_two_or_odd with h | h
        · exact absurd h hq2
        · have := hq.two_le; omega
      by_cases hmod3 : q % 3 = 2 ∧ Odd e
      · -- Odd-exponent `q % 3 = 2` cores: closed unconditionally with `M = 0`.
        refine ⟨0, fun a S => ?_⟩
        dsimp only
        intro ha5 ha_odd _ _ _ hSprime hbal
        have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
          (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
        dsimp only at hu
        have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
            2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
          simpa only [hu] using hbal
        have hSc := S_clean (by omega) (by omega) hSprime
        exact (odd_a_odd_e_mod_three_impossible hq hmod3.1 ha_odd hmod3.2 hSc hbal').elim
      · -- Surviving bounded primes: attach `∀ p ∈ S, p % 3 ≠ 2` and collapse via `H2`.
        obtain ⟨M2, hM2⟩ := h2 q e hq hq5 he2 (by omega) hmod3 hnosq
        refine ⟨(1 + q ^ e).primeFactors.card + e + 1 + 2 * M2, fun a S => ?_⟩
        dsimp only
        intro ha5 ha_odd h3branch hS4 hSsub hSprime hbal
        have h3info : 3 ∈ S ∧ ¬ 3 ∣ a := h3branch.resolve_left hq3
        have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
          (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
        dsimp only at hu
        have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
            2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
          simpa only [hu] using hbal
        have hSc := S_clean (by omega) (by omega) hSprime
        have hnomod2 := not_mod_three_eq_two_of_odd_a hq hq3 ha_odd hSc hbal'
        have hcoll := card_le_of_cunningham hq hq2 (by omega) hSc hbal'
        have hS2 := hM2 a S ha5 ha_odd h3info.1 h3info.2 hnomod2 hS4 hSsub hSprime hbal
        omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1
