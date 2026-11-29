import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Digits.Defs

/-!
# Quadratic Reciprocity, Mersenne Sturdiness, and Cofactor Classification for R2.H2.R3.H1.R2.H2.R1.H3

For a fixed odd powerful core `c` with `σ = ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)`,
exponent `a ≥ 5`, squarefree completion `S`, and parent `p ∈ S`, let
`M = S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)` be the set of simple
Mersenne primes above 3 dividing `1 + p`. We prove unconditionally:

1. Small-parent elimination: if `p ≤ σ` or `p ≤ 3` or `M = ∅`, then `M.card ≤ σ + 2`.
   In particular, the `p ∣ σ` branch of the prime-source trichotomy is completely eliminated.
2. Mersenne anatomy, squarefree coprimality, unique supplier, and sharpened 2-adic budget:
   every `q ∈ M` satisfies `q < p`, `q % 8 = 7`, `q % 3 = 1`, `∀ r ∈ S, q ∣ 1 + r → r = p`,
   `(∏ q ∈ M, q) ∣ ordCompl[2] (1 + p)` with `Nat.Coprime (∏ q ∈ M, q) (ordCompl[2] (1 + p) / ∏ q ∈ M, q)`,
   and the global 2-adic budget strengthens to
   `M.card ^ 2 + M.card + (1 + p).factorization 2 + S.card + c.primeFactors.card ≤ a + 2`.
3. Seed-divisor parents (`p ∣ 2 ^ a + 1`): quadratic reciprocity forces `¬ 8 ∣ 1 + p`,
   `2 ^ (a.factorization 2 + 1) ∣ p - 1`, `(1 + p).factorization 2 = 2 → Odd a`, and
   `p % 8 = 5 → a % 4 = 2`. Quantitative Mersenne sturdiness (binary digit sum of multiples of
   `2 ^ k - 1`) yields `2 * M.card ≤ (Nat.digits 2 (1 + (2 ^ a + 1) / p)).sum` and
   `∀ q ∈ M, q ≤ (2 ^ a + 1) / p + 2`. When `ordCompl[2] (1 + p) = ∏ q ∈ M, q`, this further
   forces `(1 + p).factorization 2 = 1` and `Even M.card ∨ a % 4 = 2`.
4. Interior parents (`¬ p ∣ 2 ^ a + 1`, `σ < p`, `3 < p`): every such `p` is fed by a strictly
   larger `y ∈ S` (`p < y ∧ p ∣ 1 + y`) and ascends to a strictly larger seed-divisor ancestor
   `z ∈ S` (`p < z ∧ z ∣ 2 ^ a + 1 ∧ ¬ 8 ∣ 1 + z ∧ 2 ^ (a.factorization 2 + 1) ∣ z - 1`).
   Splitting by whether `ordCompl[2] (1 + p) = ∏ q ∈ M, q` yields pure Mersenne-product interior
   parents (`H2`, where `Odd ((1 + p).factorization 2)` and `p % 3 = 1`) and composite-cofactor
   merge interior parents (`H3`, carrying an explicit odd prime witness in the coprime cofactor).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R2

open scoped BigOperators

/-- Seed-divisor parents (`p ∣ 2 ^ a + 1`, `3 < p`, `σ < p`) carrying quadratic-reciprocity
congruences, quantitative Mersenne sturdiness (binary digit sum and cofactor size bounds),
pure-product rigidity, squarefree coprimality, unique supplier, and sharpened 2-adic budget. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ σ ∨ ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S, 3 < p → σ < p → p ∣ 2 ^ a + 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        M.Nonempty →
        ¬ 8 ∣ 1 + p →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        ((1 + p).factorization 2 = 2 → Odd a) →
        (p % 8 = 5 → a % 4 = 2) →
        (∏ q ∈ M, q) ∣ ordCompl[2] (1 + p) →
        Nat.Coprime (∏ q ∈ M, q) (ordCompl[2] (1 + p) / ∏ q ∈ M, q) →
        (∀ q ∈ M, ∀ r ∈ S, q ∣ 1 + r → r = p) →
        M.card ^ 2 + M.card + (1 + p).factorization 2 + S.card + c.primeFactors.card ≤ a + 2 →
        2 * M.card ≤ (Nat.digits 2 (1 + (2 ^ a + 1) / p)).sum →
        (∀ q ∈ M, q ≤ (2 ^ a + 1) / p + 2) →
        (ordCompl[2] (1 + p) = ∏ q ∈ M, q →
          (1 + p).factorization 2 = 1 ∧ (Even M.card ∨ a % 4 = 2)) →
        M.card ≤ L

/-- Interior pure Mersenne-product parents (`¬ p ∣ 2 ^ a + 1`, `ordCompl[2] (1 + p) = ∏ q ∈ M, q`),
carrying odd 2-adic valuation, `p % 3 = 1`, exact shift factorization, unique supplier, sharpened
2-adic budget, and a strictly larger seed-divisor ancestor obeying quadratic reciprocity. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ σ ∨ ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S, 3 < p → σ < p → ¬ p ∣ 2 ^ a + 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        M.Nonempty →
        (∃ y ∈ S, p < y ∧ p ∣ 1 + y) →
        (∃ z ∈ S, p < z ∧ z ∣ 2 ^ a + 1 ∧ ¬ 8 ∣ 1 + z ∧ 2 ^ (a.factorization 2 + 1) ∣ z - 1) →
        ordCompl[2] (1 + p) = ∏ q ∈ M, q →
        Odd ((1 + p).factorization 2) ∧ p % 3 = 1 →
        1 + p = 2 ^ (1 + p).factorization 2 * ∏ q ∈ M, q →
        (∀ q ∈ M, ∀ r ∈ S, q ∣ 1 + r → r = p) →
        M.card ^ 2 + M.card + (1 + p).factorization 2 + S.card + c.primeFactors.card ≤ a + 2 →
        M.card ≤ L

/-- Interior composite-cofactor merge parents (`¬ p ∣ 2 ^ a + 1`, `∏ q ∈ M, q < ordCompl[2] (1 + p)`),
carrying squarefree coprimality, an explicit non-Mersenne odd prime divisor of the cofactor,
unique supplier, sharpened 2-adic budget, and a strictly larger seed-divisor ancestor. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ σ ∨ ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S, 3 < p → σ < p → ¬ p ∣ 2 ^ a + 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        M.Nonempty →
        (∃ y ∈ S, p < y ∧ p ∣ 1 + y) →
        (∃ z ∈ S, p < z ∧ z ∣ 2 ^ a + 1 ∧ ¬ 8 ∣ 1 + z ∧ 2 ^ (a.factorization 2 + 1) ∣ z - 1) →
        (∏ q ∈ M, q) ∣ ordCompl[2] (1 + p) ∧ (∏ q ∈ M, q) < ordCompl[2] (1 + p) →
        Nat.Coprime (∏ q ∈ M, q) (ordCompl[2] (1 + p) / ∏ q ∈ M, q) →
        (∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ ordCompl[2] (1 + p) / ∏ q ∈ M, q ∧
          (r ∣ c ∨ (r ∈ S ∧ ¬ (3 < r ∧ ordCompl[2] (1 + r) = 1)))) →
        (∀ q ∈ M, ∀ r ∈ S, q ∣ 1 + r → r = p) →
        M.card ^ 2 + M.card + (1 + p).factorization 2 + S.card + c.primeFactors.card ≤ a + 2 →
        M.card ≤ L

/- ### Binary digit sum and quantitative Mersenne sturdiness -/

lemma digits2_sum_two_mul_add (q r : ℕ) (hr : r < 2) :
    (Nat.digits 2 (2 * q + r)).sum = (Nat.digits 2 q).sum + r := by
  by_cases h : r = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hxy : r ≠ 0 ∨ q ≠ 0 := by tauto
    rw [Nat.add_comm, Nat.digits_add 2 (by decide) r q hr hxy, List.sum_cons, Nat.add_comm]

private lemma digits2_sum_succ (n : ℕ) :
    (Nat.digits 2 (n + 1)).sum ≤ (Nat.digits 2 n).sum + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have heq : n = 2 * (n / 2) + 0 := by omega
        have heq1 : n + 1 = 2 * (n / 2) + 1 := by omega
        rw [heq1, digits2_sum_two_mul_add _ 1 (by decide)]
        conv_rhs => rw [heq, digits2_sum_two_mul_add _ 0 (by decide)]
      · have heq : n = 2 * (n / 2) + 1 := by omega
        have heq1 : n + 1 = 2 * (n / 2 + 1) + 0 := by omega
        rw [heq1, digits2_sum_two_mul_add _ 0 (by decide)]
        conv_rhs => rw [heq, digits2_sum_two_mul_add _ 1 (by decide)]
        have := ih (n / 2) hdiv
        omega

private lemma digits2_sum_add_le (x y : ℕ) :
    (Nat.digits 2 (x + y)).sum ≤ (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have hxdiv : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
      have hx_eq : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hy_eq : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
      have hwx : (Nat.digits 2 x).sum = (Nat.digits 2 (x / 2)).sum + x % 2 := by
        conv_lhs => rw [hx_eq]
        exact digits2_sum_two_mul_add (x / 2) (x % 2) (Nat.mod_lt x (by decide))
      have hwy : (Nat.digits 2 y).sum = (Nat.digits 2 (y / 2)).sum + y % 2 := by
        conv_lhs => rw [hy_eq]
        exact digits2_sum_two_mul_add (y / 2) (y % 2) (Nat.mod_lt y (by decide))
      have hih := ih (x / 2) hxdiv (y / 2)
      rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm <;>
        rcases Nat.mod_two_eq_zero_or_one y with hym | hym
      · have hsum : x + y = 2 * (x / 2 + y / 2) + 0 := by omega
        rw [hsum, digits2_sum_two_mul_add _ 0 (by decide), hwx, hwy, hxm, hym]
        omega
      · have hsum : x + y = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hsum, digits2_sum_two_mul_add _ 1 (by decide), hwx, hwy, hxm, hym]
        omega
      · have hsum : x + y = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hsum, digits2_sum_two_mul_add _ 1 (by decide), hwx, hwy, hxm, hym]
        omega
      · have hsum : x + y = 2 * ((x / 2 + y / 2) + 1) + 0 := by omega
        rw [hsum, digits2_sum_two_mul_add _ 0 (by decide), hwx, hwy, hxm, hym]
        have hsucc := digits2_sum_succ (x / 2 + y / 2)
        omega

private lemma digits2_sum_mul_pow_add (k q r : ℕ) (hr : r < 2 ^ k) :
    (Nat.digits 2 (q * 2 ^ k + r)).sum = (Nat.digits 2 q).sum + (Nat.digits 2 r).sum := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ k ih =>
    have hr_div : r / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hr_eq : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
    have hsplit : q * 2 ^ (k + 1) + r = 2 * (q * 2 ^ k + r / 2) + r % 2 := by
      rw [pow_succ]; linarith
    rw [hsplit, digits2_sum_two_mul_add _ _ (Nat.mod_lt r (by decide)), ih (r / 2) hr_div]
    conv_rhs => rw [hr_eq, digits2_sum_two_mul_add (r / 2) (r % 2) (Nat.mod_lt r (by decide))]
    omega

private lemma digits2_sum_pow_two (a : ℕ) : (Nat.digits 2 (2 ^ a)).sum = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, mul_comm, show 2 * 2 ^ a = 2 * 2 ^ a + 0 by omega,
      digits2_sum_two_mul_add _ 0 (by decide), ih]

private lemma digits2_sum_two_pow_sub_one (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [hsplit, digits2_sum_two_mul_add _ 1 (by decide), ih]

/-- Any positive multiple of `2 ^ k - 1` (`k ≥ 1`) has binary digit sum at least `k`. -/
theorem mersenne_dvd_le_digits2_sum {k N : ℕ} (hk : 1 ≤ k) (hN : 0 < N)
    (hdvd : 2 ^ k - 1 ∣ N) : k ≤ (Nat.digits 2 N).sum := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hlt : N < 2 ^ k
    · have hle : 2 ^ k - 1 ≤ N := Nat.le_of_dvd hN hdvd
      have hEq : N = 2 ^ k - 1 := by omega
      rw [hEq, digits2_sum_two_pow_sub_one]
    · have hge : 2 ^ k ≤ N := Nat.le_of_not_lt hlt
      set q := N / 2 ^ k
      set r := N % 2 ^ k
      have h2k_ge2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have hq_pos : 1 ≤ q := Nat.div_pos hge (Nat.two_pow_pos k)
      have hN_eq : N = q * 2 ^ k + r := by
        have := (Nat.div_add_mod N (2 ^ k)).symm
        simpa [q, r, mul_comm] using this
      have hlt' : q + r < N := by nlinarith
      have hpos' : 0 < q + r := by omega
      have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hdecomp : N = q * (2 ^ k - 1) + (q + r) := by
        zify [h1_le] at hN_eq ⊢
        linarith
      have hdvd' : 2 ^ k - 1 ∣ q + r := by
        rw [hdecomp] at hdvd
        exact (Nat.dvd_add_right (dvd_mul_left (2 ^ k - 1) q)).mp hdvd
      have hih := ih (q + r) hlt' hpos' hdvd'
      have hsub := digits2_sum_add_le q r
      have hblk := digits2_sum_mul_pow_add k q r (Nat.mod_lt N (Nat.two_pow_pos k))
      rw [← hN_eq] at hblk
      omega

/- ### Mersenne anatomy, sums of distinct odd exponents, and arithmetic congruences -/

private lemma mersenne_exponent_props {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Odd ((1 + q).factorization 2) ∧
      2 ^ (1 + q).factorization 2 = 1 + q ∧ q % 8 = 7 ∧ q % 3 = 1 := by
  set k := (1 + q).factorization 2
  have h2k : 2 ^ k = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h2k <;> omega
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk_odd : Odd k := hkp.odd_of_ne_two (by omega)
  have h8 : 8 ∣ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk3
  have hq8 : q % 8 = 7 := by
    obtain ⟨m, hm⟩ := h8
    omega
  have h2k_mod3 : 2 ^ k % 3 = 2 := by
    obtain ⟨m, hm⟩ := hk_odd
    rw [hm]
    clear hm
    induction m with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
      rw [this, Nat.mul_mod, ih]
  have hq3_mod : q % 3 = 1 := by omega
  exact ⟨hk3, hk_odd, h2k, hq8, hq3_mod⟩

private lemma max_odd_ge_three (E : Finset ℕ) (hne : E.Nonempty) (hE : ∀ k ∈ E, 3 ≤ k ∧ Odd k) :
    2 * E.card + 1 ≤ E.max' hne := by
  set m := E.max' hne
  have hmE : m ∈ E := Finset.max'_mem E hne
  let g : ℕ → ℕ := fun k => (k - 3) / 2
  have hinj : Set.InjOn g (E : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hx3, ⟨ix, hix⟩⟩ := hE x hx
    obtain ⟨hy3, ⟨iy, hiy⟩⟩ := hE y hy
    dsimp [g] at hxy
    omega
  have hmaps : E.image g ⊆ Finset.range ((m - 3) / 2 + 1) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hkm : k ≤ m := Finset.le_max' E k hk
    exact Finset.mem_range.mpr (by dsimp [g]; omega)
  have hcard_le : E.card ≤ (m - 3) / 2 + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans (by simp)
  obtain ⟨hm3, ⟨im, him⟩⟩ := hE m hmE
  omega

private lemma sum_odd_ge_three (E : Finset ℕ) (hE : ∀ k ∈ E, 3 ≤ k ∧ Odd k) :
    E.card ^ 2 + 2 * E.card ≤ ∑ k ∈ E, k := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hne : E.Nonempty
    · set m := E.max' hne
      have hmE : m ∈ E := Finset.max'_mem E hne
      set E' := E.erase m
      have hih := ih E' (Finset.erase_ssubset hmE) (fun k hk => hE k (Finset.mem_of_mem_erase hk))
      have hcard_eq : E.card = E'.card + 1 := (Finset.card_erase_add_one hmE).symm
      have hm_ge : 2 * E.card + 1 ≤ m := max_odd_ge_three E hne hE
      have hsum_eq : ∑ k ∈ E, k = m + ∑ k ∈ E', k := (Finset.add_sum_erase E id hmE).symm
      rw [hsum_eq, hcard_eq]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma prod_primes_dvd {M : Finset ℕ} {N : ℕ} (hprime : ∀ q ∈ M, q.Prime)
    (hdvd : ∀ q ∈ M, q ∣ N) : (∏ q ∈ M, q) ∣ N := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert q M hq ih =>
    rw [Finset.prod_insert hq]
    have hqp := hprime q (Finset.mem_insert_self q M)
    have hcop : Nat.Coprime q (∏ s ∈ M, s) :=
      Nat.coprime_prod_right_iff.mpr fun s hs =>
        (Nat.coprime_primes hqp (hprime s (Finset.mem_insert_of_mem hs))).mpr
          (fun heq => hq (heq ▸ hs))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q M))
      (ih (fun s hs => hprime s (Finset.mem_insert_of_mem hs))
        (fun s hs => hdvd s (Finset.mem_insert_of_mem hs)))

private lemma prod_mod_three_eq_one (M : Finset ℕ) (hM : ∀ q ∈ M, q % 3 = 1) :
    (∏ q ∈ M, q) % 3 = 1 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert q M hq ih =>
    rw [Finset.prod_insert hq, Nat.mul_mod, hM q (Finset.mem_insert_self q M),
      ih (fun s hs => hM s (Finset.mem_insert_of_mem hs))]

private lemma prod_mod_eight_of_seven (M : Finset ℕ) (hM : ∀ q ∈ M, q % 8 = 7) :
    (∏ q ∈ M, q) % 8 = if Even M.card then 1 else 7 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert q M hq ih =>
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, Nat.mul_mod,
      hM q (Finset.mem_insert_self q M), ih (fun s hs => hM s (Finset.mem_insert_of_mem hs))]
    by_cases he : Even M.card
    · have hne : ¬ Even (M.card + 1) := by obtain ⟨k, hk⟩ := he; rintro ⟨j, hj⟩; omega
      rw [if_pos he, if_neg hne]
    · have he1 : Even (M.card + 1) := by
        rw [Nat.not_even_iff_odd] at he
        obtain ⟨k, hk⟩ := he
        exact ⟨k + 1, by omega⟩
      rw [if_neg he, if_pos he1]

/- ### Quadratic reciprocity and 2-adic structure for seed divisors -/

theorem seed_two_adic_congr {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    exact h2_ne0 h2z
  set d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    ring
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro h
    exact hneg1_ne1 (h2a_mod.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_dvd_pm1 : d ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  have hd_val_ge : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra! hlt
    apply hd_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' ha]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; omega
    · have h := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_2a r
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at h
      exact h
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hd_val_ge).trans hd_dvd_pm1

theorem seed_not_eight_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 1) :
    ¬ 8 ∣ 1 + p := by
  intro h8
  have : Fact p.Prime := ⟨hp⟩
  have hp8 : p % 8 = 7 := by obtain ⟨m, hm⟩ := h8; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
  have hsq_neg1 : IsSquare (-1 : ZMod p) := h2a_mod ▸ hsq2.pow a
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_neg1
  omega

theorem seed_val2_two_imp_odd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) (hv2 : (1 + p).factorization 2 = 2) : Odd a := by
  have h4 : 4 ∣ 1 + p := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mpr (show 2 ≤ (1 + p).factorization 2 by omega)
    simpa using this
  have hcongr := seed_two_adic_congr hp hp2 ha hdvd
  have hnot4 : ¬ 4 ∣ p - 1 := by obtain ⟨m, hm⟩ := h4; have := hp.two_le; omega
  have ha0 : a.factorization 2 = 0 := by
    by_contra hne
    have h4a : 4 ∣ 2 ^ (a.factorization 2 + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact hnot4 (h4a.trans hcongr)
  rw [Nat.odd_iff]
  by_contra hev
  have h2a : 2 ∣ a := by omega
  have h1 : 1 ≤ a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha).mp h2a
  omega

theorem seed_mod_eight_five_imp_a_mod_four {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hdvd : p ∣ 2 ^ a + 1) (hp5 : p % 8 = 5) : a % 4 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le
    omega
  have hnsq2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have hsq_neg1 : IsSquare (-1 : ZMod p) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have ha_even : Even a := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨m, rfl⟩ := hodd
    obtain ⟨r, hr⟩ := hsq_neg1
    have hpow_ne : (2 : ZMod p) ^ m ≠ 0 := pow_ne_zero m h2_ne0
    apply hnsq2
    refine ⟨r * ((2 : ZMod p) ^ m)⁻¹, ?_⟩
    have hsq : (r * ((2 : ZMod p) ^ m)⁻¹) * (r * ((2 : ZMod p) ^ m)⁻¹) =
        (r * r) * (((2 : ZMod p) ^ m) ^ 2)⁻¹ := by
      ring
    rw [hsq, ← hr, ← h2a_mod, pow_add, pow_one, mul_comm 2 m, pow_mul, mul_comm ((2 ^ m) ^ 2) 2,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hpow_ne), mul_one]
  have hcongr := seed_two_adic_congr hp hp2 ha hdvd
  have hnot8 : ¬ 8 ∣ p - 1 := by have := hp.two_le; omega
  have hva_le1 : a.factorization 2 ≤ 1 := by
    by_contra! hge
    have h8a : 8 ∣ 2 ^ (a.factorization 2 + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact hnot8 (h8a.trans hcongr)
  have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
  have hnot4a : ¬ 4 ∣ a := by
    intro h4a
    have : 2 ≤ a.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp (by simpa using h4a)
    omega
  omega

theorem seed_mersenne_cofactor_bounds {p a : ℕ} {M : Finset ℕ} (ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1)
    (hM : ∀ q ∈ M, q.Prime ∧ 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p) :
    2 * M.card ≤ (Nat.digits 2 (1 + (2 ^ a + 1) / p)).sum ∧
    ∀ q ∈ M, q ≤ (2 ^ a + 1) / p + 2 := by
  set d := (2 ^ a + 1) / p
  have hdp : d * p = 2 ^ a + 1 := Nat.div_mul_cancel hdvd
  have hd_odd : Odd d := by
    have h2a1 : Odd (2 ^ a + 1) := by
      have h2a : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne')
      exact h2a.add_one
    rw [← hdp] at h2a1
    exact (Nat.odd_mul.mp h2a1).1
  have hident : d * (1 + p) = 2 ^ a + (1 + d) := by nlinarith
  have hq_exp_le : ∀ q ∈ M, (1 + q).factorization 2 ≤ 1 + (Nat.digits 2 (1 + d)).sum := by
    intro q hq
    obtain ⟨hqp, hq3, hmer, hqp_dvd⟩ := hM q hq
    obtain ⟨hk3, _, h2k, _, _⟩ := mersenne_exponent_props hqp hq3 hmer
    set k := (1 + q).factorization 2
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hq_dvd_sum : 2 ^ k - 1 ∣ 2 ^ a + (1 + d) := by
      rw [← hq_eq, ← hident]
      exact hqp_dvd.trans (dvd_mul_left (1 + p) d)
    have hsturd := mersenne_dvd_le_digits2_sum (by omega : 1 ≤ k) (Nat.add_pos_right _ (Nat.add_pos_left Nat.one_pos d)) hq_dvd_sum
    have hsub := digits2_sum_add_le (2 ^ a) (1 + d)
    rw [digits2_sum_pow_two a] at hsub
    omega
  have hcard_bound : 2 * M.card ≤ (Nat.digits 2 (1 + d)).sum := by
    by_cases hne : M.Nonempty
    · let f : ℕ → ℕ := fun q => (1 + q).factorization 2
      have hinj : Set.InjOn f (M : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ hfeq
        have h1 := (mersenne_exponent_props (hM q₁ hq₁).1 (hM q₁ hq₁).2.1 (hM q₁ hq₁).2.2.1).2.2.1
        have h2 := (mersenne_exponent_props (hM q₂ hq₂).1 (hM q₂ hq₂).2.1 (hM q₂ hq₂).2.2.1).2.2.1
        have : 1 + q₁ = 1 + q₂ := by rw [← h1, ← h2]; exact congrArg (2 ^ ·) hfeq
        omega
      set E := M.image f
      have hEne : E.Nonempty := hne.image f
      have hEprop : ∀ k ∈ E, 3 ≤ k ∧ Odd k := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        have h := mersenne_exponent_props (hM q hq).1 (hM q hq).2.1 (hM q hq).2.2.1
        exact ⟨h.1, h.2.1⟩
      have hmax_ge : 2 * E.card + 1 ≤ E.max' hEne := max_odd_ge_three E hEne hEprop
      rw [Finset.card_image_of_injOn hinj] at hmax_ge
      obtain ⟨q₀, hq₀, hfq₀⟩ := Finset.mem_image.mp (Finset.max'_mem E hEne)
      have hmax_le := hq_exp_le q₀ hq₀
      dsimp [f] at hfq₀
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hq_size : ∀ q ∈ M, q ≤ d + 2 := by
    intro q hq
    obtain ⟨hqp, hq3, hmer, hqp_dvd⟩ := hM q hq
    obtain ⟨hk3, _, h2k, hq8, _⟩ := mersenne_exponent_props hqp hq3 hmer
    set k := (1 + q).factorization 2
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hq_dvd_sum : q ∣ 2 ^ a + (1 + d) := by
      rw [← hident]
      exact hqp_dvd.trans (dvd_mul_left (1 + p) d)
    set r := a % k
    set t := a / k
    have ha_eq : a = k * t + r := (Nat.div_add_mod a k).symm
    have h2kt_mod : 2 ^ (k * t) % q = 1 := by
      rw [pow_mul]
      have h1 : 2 ^ k % q = 1 := by
        rw [h2k, show 1 + q = 1 + 1 * q by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      induction t with
      | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
      | succ t ih =>
        rw [pow_succ, Nat.mul_mod, ih, h1, mul_one, Nat.mod_eq_of_lt (by omega : 1 < q)]
    have h2a_mod : 2 ^ a % q = 2 ^ r % q := by
      rw [ha_eq, pow_add, Nat.mul_mod, h2kt_mod, one_mul, Nat.mod_mod]
    have hq_dvd_rem : q ∣ 2 ^ r + (1 + d) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← h2a_mod, ← Nat.add_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp hq_dvd_sum
    by_cases hr0 : r = 0
    · rw [hr0, pow_zero] at hq_dvd_rem
      have hle := Nat.le_of_dvd (Nat.add_pos_right 1 (Nat.add_pos_left Nat.one_pos d)) hq_dvd_rem
      omega
    · have hr_lt : r < k := Nat.mod_lt a (by omega)
      have h2r_even : 2 ∣ 2 ^ r := dvd_pow_self 2 hr0
      have h1d_even : 2 ∣ 1 + d := even_iff_two_dvd.mp (by obtain ⟨m, hm⟩ := hd_odd; exact ⟨m + 1, by omega⟩)
      have hsum_even : 2 ∣ 2 ^ r + (1 + d) := dvd_add h2r_even h1d_even
      have hcop : Nat.Coprime 2 q :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have h2q_dvd : 2 * q ∣ 2 ^ r + (1 + d) := hcop.mul_dvd_of_dvd_of_dvd hsum_even hq_dvd_rem
      have h2q_le : 2 * q ≤ 2 ^ r + (1 + d) := Nat.le_of_dvd (Nat.add_pos_right _ (Nat.add_pos_left Nat.one_pos d)) h2q_dvd
      have h2r_le : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
  exact ⟨hcard_bound, hq_size⟩

/- ### Unique supplier, squarefree coprimality, and sharpened global 2-adic budget -/

private lemma mersenne_val_le_one {c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hpS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ c)
    (hodd : (∏ r ∈ S, ordCompl[2] (1 + r)) ∣ c * ∏ r ∈ S, r)
    {q : ℕ} (hqS : q ∈ S) :
    ∑ r ∈ S, (ordCompl[2] (1 + r)).factorization q ≤ 1 := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hS0 : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hpS r hr).1.ne_zero
  have hd0 : ∀ r ∈ S, ordCompl[2] (1 + r) ≠ 0 :=
    fun r _ => Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0) |>.ne'
  have hD0 : (∏ r ∈ S, ordCompl[2] (1 + r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd0
  have hval := (Nat.factorization_le_iff_dvd hD0 (mul_ne_zero hc0 hS0)).mpr hodd q
  rw [Nat.factorization_prod hd0, Finsupp.finsetSum_apply,
    Nat.factorization_mul hc0 hS0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hpS q hqS).2, zero_add,
    Nat.factorization_prod (fun r hr => (hpS r hr).1.ne_zero), Finsupp.finsetSum_apply] at hval
  have hprod_val : ∑ r ∈ S, r.factorization q = 1 := by
    rw [Finset.sum_congr rfl (fun r hr => by rw [(hpS r hr).1.factorization, Finsupp.single_apply])]
    simp [hqS]
  omega

theorem mersenne_unique_and_coprime {c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hpS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ c)
    (hodd : (∏ r ∈ S, ordCompl[2] (1 + r)) ∣ c * ∏ r ∈ S, r)
    {p : ℕ} (hp : p ∈ S) :
    let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
    (∏ q ∈ M, q) ∣ ordCompl[2] (1 + p) ∧
    Nat.Coprime (∏ q ∈ M, q) (ordCompl[2] (1 + p) / ∏ q ∈ M, q) ∧
    (∀ q ∈ M, ∀ r ∈ S, q ∣ 1 + r → r = p) := by
  intro M
  have hq_dvd_ord : ∀ q ∈ M, q ∣ ordCompl[2] (1 + p) := by
    intro q hq
    obtain ⟨hqS, hq3, _, hqp⟩ := Finset.mem_filter.mp hq
    have hcop2 : Nat.Coprime q (2 ^ (1 + p).factorization 2) :=
      ((hpS q hqS).1.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide) h; omega)).pow_right _
    rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2] at hqp
    exact hcop2.dvd_of_dvd_mul_left hqp
  have hprod_dvd : (∏ q ∈ M, q) ∣ ordCompl[2] (1 + p) :=
    prod_primes_dvd (fun q hq => (hpS q (Finset.mem_filter.mp hq).1).1) hq_dvd_ord
  have hval_le1 : ∀ q ∈ M, (ordCompl[2] (1 + p)).factorization q ≤ 1 := by
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).1
    have hsum := mersenne_val_le_one hc hpS hodd hqS
    have hle : (ordCompl[2] (1 + p)).factorization q ≤ ∑ r ∈ S, (ordCompl[2] (1 + r)).factorization q :=
      Finset.single_le_sum (f := fun r => (ordCompl[2] (1 + r)).factorization q)
        (fun _ _ => Nat.zero_le _) hp
    omega
  have hcop : Nat.Coprime (∏ q ∈ M, q) (ordCompl[2] (1 + p) / ∏ q ∈ M, q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).1
    have hqp := (hpS q hqS).1
    apply hqp.coprime_iff_not_dvd.mpr
    intro hq_rem
    have hq_prod : q ∣ ∏ s ∈ M, s := Finset.dvd_prod_of_mem id hq
    have hq2 : q ^ 2 ∣ ordCompl[2] (1 + p) := by
      rw [sq, ← Nat.mul_div_cancel' hprod_dvd]
      exact mul_dvd_mul hq_prod hq_rem
    have hord0 : ordCompl[2] (1 + p) ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)).ne'
    have h2le : 2 ≤ (ordCompl[2] (1 + p)).factorization q :=
      (hqp.pow_dvd_iff_le_factorization hord0).mp hq2
    have := hval_le1 q hq
    omega
  have huniq : ∀ q ∈ M, ∀ r ∈ S, q ∣ 1 + r → r = p := by
    intro q hq r hr hqr
    by_contra hne
    obtain ⟨hqS, hq3, _, _⟩ := Finset.mem_filter.mp hq
    have hqp := (hpS q hqS).1
    have hcop2 : Nat.Coprime q (2 ^ (1 + r).factorization 2) :=
      (hqp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide) h; omega)).pow_right _
    rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2] at hqr
    have hq_ord_r : q ∣ ordCompl[2] (1 + r) := hcop2.dvd_of_dvd_mul_left hqr
    have h1p : 1 ≤ (ordCompl[2] (1 + p)).factorization q :=
      (hqp.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega)).ne').mp (hq_dvd_ord q hq)
    have h1r : 1 ≤ (ordCompl[2] (1 + r)).factorization q :=
      (hqp.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega)).ne').mp hq_ord_r
    have hpair : ({p, r} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_pair :
        (ordCompl[2] (1 + p)).factorization q + (ordCompl[2] (1 + r)).factorization q ≤
          ∑ s ∈ S, (ordCompl[2] (1 + s)).factorization q := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => (ordCompl[2] (1 + s)).factorization q)
        hpair (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hne)] at this
    have hsum1 := mersenne_val_le_one hc hpS hodd hqS
    omega
  exact ⟨hprod_dvd, hcop, huniq⟩

theorem sharpened_two_adic_budget {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2 ^ a * c) (hSsub : S ⊆ Finset.Icc 3 (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)))
    (hbal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r))
    (hp : p ∈ S) :
    let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
    M.card ^ 2 + M.card + (1 + p).factorization 2 + S.card + c.primeFactors.card ≤ a + 2 := by
  intro M
  set σ := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  have hu : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) =
      (2 ^ a + 1) * σ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha hc
  have hodd_S : ∀ r ∈ S, Odd r := fun r hr =>
    (hpS r hr).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hSsub hr)).1; omega)
  have hp_not_M : p ∉ M := by
    intro hpM
    have hpdvd : p ∣ 1 + p := (Finset.mem_filter.mp hpM).2.2.2
    have : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl p)).mpr hpdvd
    exact (hpS p hp).1.not_dvd_one this
  have hMS : M ⊆ S := Finset.filter_subset _ S
  have hInsS : insert p M ⊆ S := Finset.insert_subset hp hMS
  set R := S \ insert p M
  have hdisj : Disjoint (insert p M) R := disjoint_sdiff_self_right
  have hunion : insert p M ∪ R = S := Finset.union_sdiff_of_subset hInsS
  have hcard_S : S.card = M.card + 1 + R.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_M]
  have hprodS_ne0 : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hpS r hr).1.ne_zero
  have hprod1S_ne0 : (∏ r ∈ S, (1 + r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hσ_ne0 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hlhs_ne0 : ((2 ^ a + 1) * σ) * (∏ r ∈ S, (1 + r)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero _) hσ_ne0) hprod1S_ne0
  have hrhs_ne0 : (2 * (2 ^ a * c)) * (∏ r ∈ S, r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0
  rw [hu] at hbal
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2S : ¬ 2 ∣ ∏ r ∈ S, r := by
    intro hd
    obtain ⟨r, hr, h2r⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hr2 : r = 2 := ((hpS r hr).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2r
    have := (Finset.mem_Icc.mp (hSsub hr)).1
    omega
  have hrhs_val : ((2 * (2 ^ a * c)) * (∏ r ∈ S, r)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
      Nat.factorization_mul (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.factorization_eq_zero_of_not_dvd h2S]
    omega
  have hlhs_val : (((2 ^ a + 1) * σ) * (∏ r ∈ S, (1 + r))).factorization 2 =
      σ.factorization 2 + ∑ r ∈ S, (1 + r).factorization 2 := by
    have h2_not_seed : ¬ 2 ∣ 2 ^ a + 1 := by
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
      omega
    rw [Nat.factorization_mul (mul_ne_zero (Nat.succ_ne_zero _) hσ_ne0) hprod1S_ne0,
      Nat.factorization_mul (Nat.succ_ne_zero _) hσ_ne0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2_not_seed, zero_add,
      Nat.factorization_prod (S := S) (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have heq_val : σ.factorization 2 + ∑ r ∈ S, (1 + r).factorization 2 = a + 1 := by
    rw [← hlhs_val, hbal, hrhs_val]
  have hσ_ge : c.primeFactors.card ≤ σ.factorization 2 := by
    rw [show σ.factorization 2 = ∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2 by
      rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]]
    calc c.primeFactors.card = ∑ _r ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := fun h => h2c (h ▸ Nat.dvd_of_mem_primeFactors hr)
        have hrodd : Odd (r ^ c.factorization r) := (hrp.odd_of_ne_two hr_ne2).pow
        have h2dvd : 2 ∣ 1 + r ^ c.factorization r :=
          even_iff_two_dvd.mp (by obtain ⟨m, hm⟩ := hrodd; exact ⟨m + 1, by omega⟩)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
  have hsum_split : ∑ r ∈ S, (1 + r).factorization 2 =
      (1 + p).factorization 2 + (∑ q ∈ M, (1 + q).factorization 2) +
        (∑ r ∈ R, (1 + r).factorization 2) := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hp_not_M]
  have hR_ge : R.card ≤ ∑ r ∈ R, (1 + r).factorization 2 := by
    calc R.card = ∑ _r ∈ R, 1 := by simp
      _ ≤ ∑ r ∈ R, (1 + r).factorization 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
        have h2dvd : 2 ∣ 1 + r :=
          even_iff_two_dvd.mp (by obtain ⟨m, hm⟩ := hodd_S r hrS; exact ⟨m + 1, by omega⟩)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
  have hM_quad : M.card ^ 2 + 2 * M.card ≤ ∑ q ∈ M, (1 + q).factorization 2 := by
    let f : ℕ → ℕ := fun q => (1 + q).factorization 2
    have hinj : Set.InjOn f (M : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ hfeq
      obtain ⟨hq₁S, hq₁3, hmer₁, _⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₂S, hq₂3, hmer₂, _⟩ := Finset.mem_filter.mp hq₂
      have h1 := (mersenne_exponent_props (hpS q₁ hq₁S).1 hq₁3 hmer₁).2.2.1
      have h2 := (mersenne_exponent_props (hpS q₂ hq₂S).1 hq₂3 hmer₂).2.2.1
      have : 1 + q₁ = 1 + q₂ := by rw [← h1, ← h2]; exact congrArg (2 ^ ·) hfeq
      omega
    have hEprop : ∀ k ∈ M.image f, 3 ≤ k ∧ Odd k := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hqS, hq3, hmer, _⟩ := Finset.mem_filter.mp hq
      have h := mersenne_exponent_props (hpS q hqS).1 hq3 hmer
      exact ⟨h.1, h.2.1⟩
    have h := sum_odd_ge_three (M.image f) hEprop
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)] at h
    exact h
  omega

/- ### Pure Mersenne-product parity and seed-divisor ancestor chain -/

theorem pure_mersenne_odd_val_and_mod3 {p : ℕ} {M : Finset ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hM : ∀ q ∈ M, q.Prime ∧ 3 < q ∧ ordCompl[2] (1 + q) = 1)
    (hpure : ordCompl[2] (1 + p) = ∏ q ∈ M, q) :
    Odd ((1 + p).factorization 2) ∧ p % 3 = 1 ∧
      1 + p = 2 ^ (1 + p).factorization 2 * ∏ q ∈ M, q := by
  have hfac : 1 + p = 2 ^ (1 + p).factorization 2 * ∏ q ∈ M, q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hpure] at h
    exact h.symm
  have hPmod3 : (∏ q ∈ M, q) % 3 = 1 :=
    prod_mod_three_eq_one M fun q hq =>
      (mersenne_exponent_props (hM q hq).1 (hM q hq).2.1 (hM q hq).2.2).2.2.2.2
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
    have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3p
    omega
  have he_odd : Odd ((1 + p).factorization 2) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨m, hm⟩ := hev
    have h2e_mod3 : 2 ^ (1 + p).factorization 2 % 3 = 1 := by
      rw [hm, ← two_mul]
      clear hm
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have h1p_mod3 : (1 + p) % 3 = 1 := by
      rw [hfac, Nat.mul_mod, h2e_mod3, hPmod3]
    omega
  have h2e_mod3 : 2 ^ (1 + p).factorization 2 % 3 = 2 := by
    obtain ⟨m, hm⟩ := he_odd
    rw [hm]
    clear hm
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have h1p_mod3 : (1 + p) % 3 = 2 := by
    rw [hfac, Nat.mul_mod, h2e_mod3, hPmod3]
  exact ⟨he_odd, by omega, hfac⟩

theorem exists_seed_ancestor {a u σ : ℕ} {S : Finset ℕ} (hσ_pos : 0 < σ)
    (hSsub : S ⊆ Finset.Icc 3 u)
    (hsrc : ∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ σ ∨ ∃ y ∈ S, r < y ∧ r ∣ 1 + y) :
    ∀ x ∈ S, σ < x → ∃ z ∈ S, x ≤ z ∧ z ∣ 2 ^ a + 1 := by
  suffices h : ∀ k x, x ∈ S → σ < x → u - x = k → ∃ z ∈ S, x ≤ z ∧ z ∣ 2 ^ a + 1 by
    intro x hx hσx
    exact h (u - x) x hx hσx rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx hσx hkx
    rcases hsrc x hx with hseed | hdivσ | ⟨y, hy, hxy, _⟩
    · exact ⟨x, hx, le_rfl, hseed⟩
    · have := Nat.le_of_dvd hσ_pos hdivσ
      omega
    · have hyu : y ≤ u := (Finset.mem_Icc.mp (hSsub hy)).2
      have hxu : x ≤ u := (Finset.mem_Icc.mp (hSsub hx)).2
      have hlt : u - y < k := by omega
      obtain ⟨z, hz, hyz, hzseed⟩ := ih (u - y) hlt y hy (by omega) rfl
      exact ⟨z, hz, by omega, hzseed⟩

/- ### Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨L1, hB1⟩ := h1 c hc hpow
  obtain ⟨L2, hB2⟩ := h2 c hc hpow
  obtain ⟨L3, hB3⟩ := h3 c hc hpow
  set σ := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  refine ⟨max (σ + 2) (max L1 (max L2 L3)), ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSsub hpS hbal hseed hodd hsrc p hp
  set M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  by_cases hMne : M.Nonempty
  · by_cases hsmall : p ≤ σ ∨ p ≤ 3
    · have hcard : M.card ≤ σ + 2 := by
        rcases hsmall with hpleσ | hple3
        · have hsub : M ⊆ Finset.range (σ + 2) := by
            intro q hq
            have hqdvd : q ∣ 1 + p := (Finset.mem_filter.mp hq).2.2.2
            have hqle : q ≤ 1 + p := Nat.le_of_dvd (by omega) hqdvd
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
        · obtain ⟨q, hq⟩ := hMne
          have hq3 : 3 < q := (Finset.mem_filter.mp hq).2.1
          have hqdvd : q ∣ 1 + p := (Finset.mem_filter.mp hq).2.2.2
          have hqle : q ≤ 1 + p := Nat.le_of_dvd (by omega) hqdvd
          have hp_odd := (hpS p hp).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hSsub hp)).1; omega)
          have hq_odd := (hpS q (Finset.mem_filter.mp hq).1).1.odd_of_ne_two (by omega)
          obtain ⟨ip, hip⟩ := hp_odd
          obtain ⟨iq, hiq⟩ := hq_odd
          omega
      exact hcard.trans (le_max_left _ _)
    · push Not at hsmall
      obtain ⟨hσp, hp3⟩ := hsmall
      have hpS_c : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ c := fun r hr =>
        ⟨(hpS r hr).1, fun hrc => (hpS r hr).2 (dvd_mul_of_dvd_right hrc (2 ^ a))⟩
      obtain ⟨hprod_dvd, hcop, huniq⟩ := mersenne_unique_and_coprime hc hpS_c hodd hp
      have hbudget := sharpened_two_adic_budget (by omega : 0 < a) hc hpS hSsub hbal hp
      have hMprops : ∀ q ∈ M, q.Prime ∧ 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p := by
        intro q hq
        obtain ⟨hqS, hq3, hmer, hqp⟩ := Finset.mem_filter.mp hq
        exact ⟨(hpS q hqS).1, hq3, hmer, hqp⟩
      by_cases hpseed : p ∣ 2 ^ a + 1
      · have hp2 : p ≠ 2 := by omega
        have hnot8 : ¬ 8 ∣ 1 + p := seed_not_eight_dvd (hpS p hp).1 hp2 hpseed
        have hcongr : 2 ^ (a.factorization 2 + 1) ∣ p - 1 :=
          seed_two_adic_congr (hpS p hp).1 hp2 (by omega) hpseed
        have hv2_odd : (1 + p).factorization 2 = 2 → Odd a :=
          seed_val2_two_imp_odd (hpS p hp).1 hp2 (by omega) hpseed
        have hp5_a4 : p % 8 = 5 → a % 4 = 2 :=
          seed_mod_eight_five_imp_a_mod_four (hpS p hp).1 hp2 (by omega) hpseed
        obtain ⟨hsturd, hqsize⟩ := seed_mersenne_cofactor_bounds (by omega : 0 < a) hpseed hMprops
        have hpure_seed : ordCompl[2] (1 + p) = ∏ q ∈ M, q →
            (1 + p).factorization 2 = 1 ∧ (Even M.card ∨ a % 4 = 2) := by
          intro hpure
          obtain ⟨he_odd, _, hfac⟩ :=
            pure_mersenne_odd_val_and_mod3 (hpS p hp).1 hp3
              (fun q hq => ⟨(hMprops q hq).1, (hMprops q hq).2.1, (hMprops q hq).2.2.1⟩) hpure
          have he_le2 : (1 + p).factorization 2 ≤ 2 := by
            by_contra! hge
            have h8 : 8 ∣ 1 + p := by
              have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mpr hge
              simpa using this
            exact hnot8 h8
          have he1 : (1 + p).factorization 2 = 1 := by obtain ⟨m, hm⟩ := he_odd; omega
          refine ⟨he1, ?_⟩
          by_cases hMe : Even M.card
          · exact Or.inl hMe
          · refine Or.inr (hp5_a4 ?_)
            have hPmod8 : (∏ q ∈ M, q) % 8 = 7 := by
              rw [prod_mod_eight_of_seven M fun q hq =>
                (mersenne_exponent_props (hMprops q hq).1 (hMprops q hq).2.1 (hMprops q hq).2.2.1).2.2.2.1,
                if_neg hMe]
            rw [he1, pow_one] at hfac
            omega
        have hle1 := hB1 a S ha5 hS4 hSsub hpS hbal hseed hodd hsrc p hp hp3 hσp hpseed
          hMne hnot8 hcongr hv2_odd hp5_a4 hprod_dvd hcop huniq hbudget hsturd hqsize hpure_seed
        exact hle1.trans ((le_max_left L1 _).trans (le_max_right _ _))
      · have hσ_pos : 0 < σ := Finset.prod_pos fun _ _ => by omega
        have hy_ex : ∃ y ∈ S, p < y ∧ p ∣ 1 + y := by
          rcases hsrc p hp with h1p | h2p | h3p
          · exact absurd h1p hpseed
          · have := Nat.le_of_dvd hσ_pos h2p; omega
          · exact h3p
        have hz_ex : ∃ z ∈ S, p < z ∧ z ∣ 2 ^ a + 1 ∧ ¬ 8 ∣ 1 + z ∧
            2 ^ (a.factorization 2 + 1) ∣ z - 1 := by
          obtain ⟨y, hy, hpy, _⟩ := hy_ex
          obtain ⟨z, hz, hyz, hzseed⟩ := exists_seed_ancestor hσ_pos hSsub hsrc y hy (by omega)
          have hz2 : z ≠ 2 := by have := (Finset.mem_Icc.mp (hSsub hz)).1; omega
          exact ⟨z, hz, by omega, hzseed,
            seed_not_eight_dvd (hpS z hz).1 hz2 hzseed,
            seed_two_adic_congr (hpS z hz).1 hz2 (by omega) hzseed⟩
        by_cases hpure : ordCompl[2] (1 + p) = ∏ q ∈ M, q
        · obtain ⟨he_odd, hpmod3, hfac⟩ :=
            pure_mersenne_odd_val_and_mod3 (hpS p hp).1 hp3
              (fun q hq => ⟨(hMprops q hq).1, (hMprops q hq).2.1, (hMprops q hq).2.2.1⟩) hpure
          have hle2 := hB2 a S ha5 hS4 hSsub hpS hbal hseed hodd hsrc p hp hp3 hσp hpseed
            hMne hy_ex hz_ex hpure ⟨he_odd, hpmod3⟩ hfac huniq hbudget
          exact hle2.trans (((le_max_left L2 L3).trans (le_max_right L1 _)).trans (le_max_right _ _))
        · have hord_pos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
          have hprod_lt : (∏ q ∈ M, q) < ordCompl[2] (1 + p) :=
            lt_of_le_of_ne (Nat.le_of_dvd hord_pos hprod_dvd) (Ne.symm hpure)
          set rem := ordCompl[2] (1 + p) / ∏ q ∈ M, q
          have hP_pos : 0 < ∏ q ∈ M, q :=
            Finset.prod_pos fun q hq => (hMprops q hq).1.pos
          have hrem_gt1 : 1 < rem := by
            have hmul : (∏ q ∈ M, q) * rem = ordCompl[2] (1 + p) := Nat.mul_div_cancel' hprod_dvd
            nlinarith
          set r := rem.minFac
          have hrp : r.Prime := Nat.minFac_prime (by omega)
          have hr_rem : r ∣ rem := Nat.minFac_dvd rem
          have hr_ord : r ∣ ordCompl[2] (1 + p) := by
            rw [← Nat.mul_div_cancel' hprod_dvd]
            exact dvd_mul_of_dvd_right hr_rem _
          have hr_ne2 : r ≠ 2 := by
            intro h2
            rw [h2] at hr_ord
            exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) hr_ord
          have hr_src : r ∣ c ∨ (r ∈ S ∧ ¬ (3 < r ∧ ordCompl[2] (1 + r) = 1)) := by
            have hr_all : r ∣ c * ∏ s ∈ S, s :=
              hr_ord.trans ((Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hp).trans hodd)
            rcases hrp.dvd_mul.mp hr_all with hrc | hrSprod
            · exact Or.inl hrc
            · obtain ⟨s, hs, hrs⟩ := (hrp.prime.dvd_finsetProd_iff id).mp hrSprod
              have hrs_eq : s = r := ((hpS s hs).1.dvd_iff_eq hrp.ne_one).mp hrs
              subst hrs_eq
              refine Or.inr ⟨hs, ?_⟩
              intro hrmer
              have hr_1p : r ∣ 1 + p := hr_ord.trans (Nat.ordCompl_dvd (1 + p) 2)
              have hrM : r ∈ M := Finset.mem_filter.mpr ⟨hs, hrmer.1, hrmer.2, hr_1p⟩
              have hr_prod : r ∣ ∏ q ∈ M, q := Finset.dvd_prod_of_mem id hrM
              have h1 : r ∣ 1 := by
                have := Nat.dvd_gcd hr_prod hr_rem
                rwa [hcop.gcd_eq_one] at this
              exact hrp.not_dvd_one h1
          have hle3 := hB3 a S ha5 hS4 hSsub hpS hbal hseed hodd hsrc p hp hp3 hσp hpseed
            hMne hy_ex hz_ex ⟨hprod_dvd, hprod_lt⟩ hcop ⟨r, hrp, hr_ne2, hr_rem, hr_src⟩ huniq hbudget
          exact hle3.trans (((le_max_right L2 L3).trans (le_max_right L1 _)).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hMne]
    simp

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R2
