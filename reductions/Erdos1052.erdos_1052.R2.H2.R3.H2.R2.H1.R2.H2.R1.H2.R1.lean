import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R1.H2
-- Credit: @Rexarrior

/-!
# Kernel-Forest Collapse and Unified `103 (mod 120)` Trap Elimination on `R2.H2.R3.H2.R2.H1.R2.H2.R1.H2`

In the parent reduction `R2.H2.R3.H2.R2.H1.R2.H2.R1`, all eight helper lemmas (`simple`, `shifts`,
`unique`, `oddProd`, `countProd`, `composite`, `outside`, `imageBound`) treat `u` as an opaque
positive integer `0 < u`, without expanding `u = (2 ^ a + 1) * σ*(c)` or exploiting mod-5/mod-8
invariance. Expanding `u` yields:

1. **`H1` (Kernel-Forest Collapse & Unified `103 mod 120` Unary-Escape-Trap Bound)**:
   On the kernel-rooted shift-subforest `Sker` (`t ∣ ordCompl[2] (σ*(c))`),
   `2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c` holds for all `Odd c`
   (including `c = 1`), and the unified trap set
   `Qtrap = E.filter (fun q => q % 3 = 1 ∧ q % 5 = 3 ∧ ¬ (d q % 5 = 3 ∧ d q % 8 = 7))`
   satisfies `Qtrap.card ≤ (2 * c) / 5 + 2 * cardFactors c + 2 * M.card`, simultaneously bounding
   both `(1 + r = 2 * d r ∧ d r % 5 = 2)` (`r % 8 ≠ 7`) and `(1 + r = 8 * d r ∧ d r % 5 = 1)` (`r % 5 = 2 ≠ 3`).
2. **`H2` (Mersenne-Prime Count)**:
   Uniform bound `(S.filter (fun m => ordCompl[2] (1 + m) = 1)).card ≤ K`.
3. **`H3` (Seed-Rooted Mod-15 Locked Low-Step Transitions)**:
   Uniform bound on surviving `r ∉ Sker` with `7 ≤ d r` satisfying either
   `1 + r = 2 * d r ∧ d r % 15 = 1 ∧ r % 15 = 1` or
   `1 + r = 8 * d r ∧ d r % 15 = 13 ∧ r % 15 = 13 ∧ ∃ q ∈ E, d q = r ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧ q % 15 = 13`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget demand_inj nonordinary_demands)

/-- Kernel-forest 2-adic collapse and unified `103 (mod 120)` trap bound on `Qtrap ⊆ E`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let uodd := ordCompl[2] uc
    let d := fun q : ℕ => ordCompl[2] (1 + q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
    let reaches := Relation.ReflTransGen
      (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ d y)
    let Sker := S.filter (fun x => ∃ t ∈ S, t ∣ uodd ∧ reaches x t)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c ∧
    (E.filter (fun q => q % 3 = 1 ∧ q % 5 = 3 ∧ ¬ (d q % 5 = 3 ∧ d q % 8 = 7))).card ≤
      (2 * c) / 5 + 2 * ArithmeticFunction.cardFactors c +
        2 * (S.filter (fun m => d m = 1)).card

/-- Shared uniform bound on simple Mersenne primes in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun m => ordCompl[2] (1 + m) = 1)).card ≤ K

/-- Uniform bound on seed-rooted mod-15 locked transitions `r ∉ Sker` (`1 + r = 2 * d r` in `1 mod 15`,
or `1 + r = 8 * d r` in `13 mod 15` under a `3 mod 4` high jump `128 ∣ 1 + q`). -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let uodd := ordCompl[2] uc
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      let reaches := Relation.ReflTransGen
        (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ d y)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        d r ∈ S ∧ 7 ≤ d r ∧
        (¬ ∃ t ∈ S, t ∣ uodd ∧ reaches r t) ∧
        (((∃ q ∈ E, d q = r) ∧ 1 + r = 2 * d r ∧ d r % 15 = 1 ∧ r % 15 = 1) ∨
         ((∃ q ∈ E, d q = r ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧ q % 15 = 13) ∧
          1 + r = 8 * d r ∧ d r % 15 = 13 ∧ r % 15 = 13)))).card ≤ K

/-- Residue of `2^v` modulo `3`. -/
theorem two_pow_mod_three (v : ℕ) : 2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- Residue of `2^v` modulo `5` for odd `v`. -/
theorem two_pow_mod_five (v : ℕ) :
    (v % 4 = 1 → 2 ^ v % 5 = 2) ∧ (v % 4 = 3 → 2 ^ v % 5 = 3) := by
  have hall : ∀ n : ℕ, 2 ^ n % 5 = match n % 4 with
      | 0 => 1
      | 1 => 2
      | 2 => 4
      | _ => 3 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
      · have h' : (n + 1) % 4 = 1 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 2 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 3 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 0 := by omega
        simp [h, h']
  exact ⟨fun h => by rw [hall, h]; rfl, fun h => by rw [hall, h]; rfl⟩

/-- Factorization of `u = σ*(2^a * c)` into `(2^a + 1) * σ*(c)` for `0 < a` and `Odd c`. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- Every prime in `S` is odd (`p ≠ 2`) because `5 ≤ a` implies `2 ∣ 2^a * c`. -/
theorem prime_mem_ne_two {a c p : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) (hpS : p ∈ S) : p ≠ 2 := by
  intro h2
  subst h2
  apply (hp 2 hpS).2
  exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c

/-- Divisibility of odd shift-parts into `c * ∏ p ∈ S, p`. -/
theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
    (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [hbal, show (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm

/-- Exact odd-part unitary balance identity, retaining `(2^a + 1) * ordCompl[2] (σ*(c))`. -/
theorem exact_odd_balance {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (2 ^ a + 1) * ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ x ∈ S, ordCompl[2] (1 + x)) = c * (∏ p ∈ S, p) := by
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hfac := sigma_power_two_times (by omega : 0 < a) hc
  change _ * (∏ p ∈ S, (1 + p)) = _ at hbal
  rw [hfac] at hbal
  change (2 ^ a + 1) * uc * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) at hbal
  have h_ord := congrArg (fun n : ℕ => ordCompl[2] n) hbal
  have h2_ndvd_2a1 : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    omega
  have h_ord_2a1 : ordCompl[2] (2 ^ a + 1) = 2 ^ a + 1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (2 ^ a + 1) Nat.prime_two).mpr (Or.inr h2_ndvd_2a1)
  have h_ord_prod1 : ∀ T : Finset ℕ, ordCompl[2] (∏ x ∈ T, (1 + x)) = ∏ x ∈ T, ordCompl[2] (1 + x) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Nat.ordCompl_mul, ih]
  have h_lhs : ordCompl[2] ((2 ^ a + 1) * uc * ∏ p ∈ S, (1 + p)) =
      (2 ^ a + 1) * ordCompl[2] uc * ∏ x ∈ S, ordCompl[2] (1 + x) := by
    rw [Nat.ordCompl_mul, Nat.ordCompl_mul, h_ord_2a1, h_ord_prod1 S]
  have h2_ndvd_rhs_odd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    have hcop_c : Nat.Coprime 2 c :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := hc; omega)
    have hcop_S : Nat.Coprime 2 (∏ p ∈ S, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hpS => ?_
      refine Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => ?_
      exact prime_mem_ne_two ha hp hpS (((hp p hpS).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd)
    exact Nat.prime_two.coprime_iff_not_dvd.mp (hcop_c.mul_right hcop_S)
  have h_rhs : ordCompl[2] ((2 * (2 ^ a * c)) * ∏ p ∈ S, p) = c * ∏ p ∈ S, p := by
    rw [show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
      rw [pow_succ]; ac_rfl]
    rw [Nat.ordCompl_self_pow_mul (c * ∏ p ∈ S, p) (a + 1) Nat.prime_two]
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr h2_ndvd_rhs_odd)
  rw [h_lhs, h_rhs] at h_ord
  exact h_ord

/-- Valuation of a product of distinct primes in `S` at `r`. -/
theorem factorization_prod_primes {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime) (r : ℕ) :
    (∏ q ∈ S, q).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S r _

/-- Exact unit valuation budget at every simple prime `r ∈ S`. -/
theorem exact_prime_valuation_one {a c r : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) :
    (2 ^ a + 1).factorization r +
      (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))).factorization r +
      ∑ x ∈ S, (ordCompl[2] (1 + x)).factorization r = 1 := by
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let uodd := ordCompl[2] uc
  have hodd := exact_odd_balance hc ha hp hbal
  change (2 ^ a + 1) * uodd * (∏ x ∈ S, ordCompl[2] (1 + x)) = c * (∏ p ∈ S, p) at hodd
  have h2a_ne : 2 ^ a + 1 ≠ 0 := by positivity
  have huc_ne : uc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have huodd_ne : uodd ≠ 0 := (Nat.ordCompl_pos 2 huc_ne).ne'
  have hd_ne : ∀ x ∈ S, ordCompl[2] (1 + x) ≠ 0 :=
    fun x _ => (Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)).ne'
  have hprod_d_ne : (∏ x ∈ S, ordCompl[2] (1 + x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd_ne
  have hc_ne : c ≠ 0 := hc.pos.ne'
  have hprodS_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpS => (hp p hpS).1.ne_zero
  have hf := congrArg (fun n : ℕ => n.factorization r) hodd
  rw [Nat.factorization_mul (mul_ne_zero h2a_ne huodd_ne) hprod_d_ne,
    Nat.factorization_mul h2a_ne huodd_ne,
    Nat.factorization_prod hd_ne,
    Nat.factorization_mul hc_ne hprodS_ne,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.add_apply,
    factorization_prod_primes (fun p hpS => (hp p hpS).1) r, if_pos hrS] at hf
  have hrc : ¬ r ∣ c := fun hd => (hp r hrS).2 (dvd_mul_of_dvd_right hd _)
  rw [Nat.factorization_eq_zero_of_not_dvd hrc, zero_add] at hf
  exact hf

/-- Any prime divisor `r ∈ S` of `ordCompl[2] (1 + y)` for `y ∈ S` satisfies `r < y`. -/
theorem lt_of_dvd_ordCompl {a c r y : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hrS : r ∈ S) (hyS : y ∈ S)
    (hdvd : r ∣ ordCompl[2] (1 + y)) : r < y := by
  have hrP : r.Prime := (hp r hrS).1
  have hyP : y.Prime := (hp y hyS).1
  have hr_ne2 : r ≠ 2 := prime_mem_ne_two ha hp hrS
  have hy_ne2 : y ≠ 2 := prime_mem_ne_two ha hp hyS
  have hr_ge3 : 3 ≤ r := by
    have := hrP.two_le
    omega
  have hr_1y : r ∣ 1 + y := hdvd.trans (Nat.ordCompl_dvd (1 + y) 2)
  have h2_1y : 2 ∣ 1 + y := by
    rcases hyP.eq_two_or_odd with heq | hmod
    · exact absurd heq hy_ne2
    · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hcop : Nat.Coprime 2 r :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hr_ne2 (((hrP.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd))
  have h2r_le : 2 * r ≤ 1 + y := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2_1y hr_1y)
  omega

/-- Uniqueness of the shift-parent in `S` for any simple prime `r ∈ S`. -/
theorem unique_shift_parent {a c r y₁ y₂ : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (hd₁ : r ∣ ordCompl[2] (1 + y₁)) (hd₂ : r ∣ ordCompl[2] (1 + y₂)) : y₁ = y₂ := by
  by_contra hne
  have hval := exact_prime_valuation_one hc ha hp hbal hrS
  have hrP : r.Prime := (hp r hrS).1
  have hv₁ : 1 ≤ (ordCompl[2] (1 + y₁)).factorization r :=
    (hrP.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega : 1 + y₁ ≠ 0)).ne').mp hd₁
  have hv₂ : 1 ≤ (ordCompl[2] (1 + y₂)).factorization r :=
    (hrP.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega : 1 + y₂ ≠ 0)).ne').mp hd₂
  have hsub : ({y₁, y₂} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hy₁
    · exact (Finset.mem_singleton.mp hz') ▸ hy₂
  have hpair : ∑ x ∈ ({y₁, y₂} : Finset ℕ), (ordCompl[2] (1 + x)).factorization r ≤
      ∑ x ∈ S, (ordCompl[2] (1 + x)).factorization r :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hpair
  omega

/-- Quadratic reciprocity seed exclusion for any prime `x ≡ 7 [MOD 8]`. -/
theorem seed_avoid_mod_eight_seven {x a : ℕ} (hx : x.Prime) (h8 : x % 8 = 7) :
    ¬ x ∣ 2 ^ a + 1 := by
  have : Fact x.Prime := ⟨hx⟩
  have h4 : x % 4 = 3 := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := x) (by omega)).2 (Or.inr h8)
  intro hd
  have hz : (2 : ZMod x) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) x).2 hd
  have he : (2 : ZMod x) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  exact (ZMod.exists_sq_eq_neg_one_iff (p := x)).mp (he ▸ hs.pow a) h4

/-- Primes in `S` dividing a proper multiple `ordCompl[2] (1 + w) ≠ y` (`w ∈ S`) are bounded
by `2 * cardFactors c + 2 * M.card`. -/
theorem proper_targets_bound {c : ℕ} {S P : Finset ℕ}
    (hc : c ≠ 0) (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬ q ∣ c)
    (bal : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q)
    (targets : ∀ y ∈ P, y ∈ S ∧ ∃ w ∈ S, y ∣ ordCompl[2] (1 + w) ∧ ordCompl[2] (1 + w) ≠ y) :
    P.card ≤ 2 * ArithmeticFunction.cardFactors c +
      2 * (S.filter (fun m => ordCompl[2] (1 + m) = 1)).card := by
  classical
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  have hz : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  let U := S.filter (fun p => d p ∈ S)
  have hinj : Set.InjOn d (U : Set ℕ) := by
    intro p hps r hrs he
    exact demand_inj hc hp hout hz bal (Finset.mem_filter.mp hps).1
      (Finset.mem_filter.mp hrs).1 (Finset.mem_filter.mp hps).2 he
  have himg := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint P (U.image d) := by
    refine Finset.disjoint_left.mpr fun y hy hi => ?_
    obtain ⟨hyS, w, hwS, hdvd, hne⟩ := targets y hy
    obtain ⟨r, hrU, rfl⟩ := Finset.mem_image.mp hi
    have hrS := (Finset.mem_filter.mp hrU).1
    have hlim := demand_budget hc hp hz bal (hp _ hyS)
    rw [Nat.factorization_eq_zero_of_not_dvd (hout _ hyS), if_pos hyS] at hlim
    have heq := Finset.card_le_one.mp hlim w (Finset.mem_filter.mpr ⟨hwS, hdvd⟩)
      r (Finset.mem_filter.mpr ⟨hrS, dvd_rfl⟩)
    exact hne (heq ▸ rfl)
  have hsub : P ∪ U.image d ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact (targets y h).1
    · obtain ⟨r, hrU, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hrU).2
  have hcnt := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, himg] at hcnt
  have hboth := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => d p ∈ S)
  have hbud := nonordinary_demands hc hp hz bal
  dsimp only [U, d] at *
  omega

/-- Mod-3 and mod-5 classification of `(s₀, r, q)` when `s₀ = d r ∈ S`, `r = d q ∈ S`, `32 ∣ 1 + q`,
`r % 3 = s₀ % 3 = 1`, `1 + r ∈ {2 * s₀, 8 * s₀}`, and `¬ 5 ∣ 1 + s₀`. -/
theorem classify_two_or_eight_after_high {q r s0 : ℕ}
    (hqP : q.Prime) (hrP : r.Prime) (hs0P : s0.Prime)
    (h32q : 32 ∣ 1 + q) (hdq : ordCompl[2] (1 + q) = r) (hdr : ordCompl[2] (1 + r) = s0)
    (hr3 : r % 3 = 1) (hs03 : s0 % 3 = 1) (hs0_not5 : ¬ 5 ∣ 1 + s0)
    (hstep : 1 + r = 2 * s0 ∨ 1 + r = 8 * s0) :
    7 ≤ s0 ∧
      ((q % 3 = 1 ∧ q % 5 = 3 ∧ ¬ (r % 5 = 3 ∧ r % 8 = 7)) ∨
       (1 + r = 2 * s0 ∧ s0 % 15 = 1 ∧ r % 15 = 1) ∨
       (1 + r = 8 * s0 ∧ s0 % 15 = 13 ∧ r % 15 = 13 ∧
        128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧ q % 15 = 13)) := by
  have hs0_ge7 : 7 ≤ s0 := by
    have := hs0P.two_le
    by_contra! hlt
    interval_cases s0
    · omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hs0P
    · omega
    · omega
  have hr_gt5 : 5 < r := by rcases hstep with h2 | h8 <;> omega
  have hq_ge31 : 31 ≤ q := by
    have := Nat.le_of_dvd (by omega : 0 < 1 + q) h32q
    omega
  have hq3_ne0 : q % 3 ≠ 0 := fun h => by
    have := (hqP.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hq5_ne0 : q % 5 ≠ 0 := fun h => by
    have := (hqP.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hr5_ne0 : r % 5 ≠ 0 := fun h => by
    have := (hrP.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hs05_ne0 : s0 % 5 ≠ 0 := fun h => by
    have := (hs0P.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hs05_ne4 : s0 % 5 ≠ 4 := fun h => hs0_not5 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  let v := (1 + q).factorization 2
  have hv_ge5 : 5 ≤ v :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 1 + q ≠ 0)).mp h32q
  have hq_split : 2 ^ v * r = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    change 2 ^ v * ordCompl[2] (1 + q) = 1 + q at h
    rwa [hdq] at h
  have hv_odd : v % 2 = 1 := by
    have hm3 := congrArg (fun n : ℕ => n % 3) hq_split
    change (2 ^ v * r) % 3 = (1 + q) % 3 at hm3
    rw [Nat.mul_mod, two_pow_mod_three, hr3] at hm3
    by_contra hve
    rw [if_pos (by omega : v % 2 = 0)] at hm3
    omega
  have hq3 : q % 3 = 1 := by
    have hm3 := congrArg (fun n : ℕ => n % 3) hq_split
    change (2 ^ v * r) % 3 = (1 + q) % 3 at hm3
    rw [Nat.mul_mod, two_pow_mod_three, if_neg (by omega : ¬ v % 2 = 0), hr3] at hm3
    omega
  refine ⟨hs0_ge7, ?_⟩
  have hs05_cases : s0 % 5 = 1 ∨ s0 % 5 = 2 ∨ s0 % 5 = 3 := by omega
  have hv4_cases : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rcases hstep with h2 | h8
  · rcases hs05_cases with hs1 | hs2 | hs3
    · have hs0_15 : s0 % 15 = 1 := by clear h32q hq_ge31 hv_ge5 hq_split; omega
      have hr_15 : r % 15 = 1 := by clear h32q hq_ge31 hv_ge5 hq_split; omega
      exact Or.inr (Or.inl ⟨h2, hs0_15, hr_15⟩)
    · left
      have hr5_3 : r % 5 = 3 := by clear h32q hq_ge31 hv_ge5 hq_split; omega
      have hs0_odd : ¬ 2 ∣ s0 := by
        rw [← hdr]
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0)
      have hr8_ne7 : r % 8 ≠ 7 := by
        have h2s : s0 % 2 = 1 := by omega
        clear h32q hq_ge31 hv_ge5 hq_split hr3 hs03 hr5_3 hs2
        omega
      rcases hv4_cases with hv1 | hv3
      · exfalso
        have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).1 hv1, hr5_3] at hm5
        clear h32q hq_ge31 hv_ge5 hq_split h2 hr8_ne7
        omega
      · have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).2 hv3, hr5_3] at hm5
        have hq5_3 : q % 5 = 3 := by clear h32q hq_ge31 hv_ge5 hq_split h2 hr8_ne7; omega
        exact ⟨hq3, hq5_3, fun h => hr8_ne7 h.2⟩
    · exfalso
      clear h32q hq_ge31 hv_ge5 hq_split
      omega
  · rcases hs05_cases with hs1 | hs2 | hs3
    · left
      have hr5_2 : r % 5 = 2 := by clear h32q hq_ge31 hv_ge5 hq_split; omega
      rcases hv4_cases with hv1 | hv3
      · have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).1 hv1, hr5_2] at hm5
        have hq5_3 : q % 5 = 3 := by clear h32q hq_ge31 hv_ge5 hq_split h8; omega
        exact ⟨hq3, hq5_3, fun h => by have := h.1; omega⟩
      · exfalso
        have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).2 hv3, hr5_2] at hm5
        clear h32q hq_ge31 hv_ge5 hq_split h8
        omega
    · exfalso
      clear h32q hq_ge31 hv_ge5 hq_split
      omega
    · right; right
      have hr5_3 : r % 5 = 3 := by clear h32q hq_ge31 hv_ge5 hq_split; omega
      rcases hv4_cases with hv1 | hv3
      · exfalso
        have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).1 hv1, hr5_3] at hm5
        clear h32q hq_ge31 hv_ge5 hq_split h8
        omega
      · have hv_ge7 : 7 ≤ v := by clear h32q hq_ge31 hq_split h8; omega
        have h128 : 128 ∣ 1 + q := by
          have h7 : 128 ∣ 2 ^ v := by simpa using Nat.pow_dvd_pow 2 hv_ge7
          exact h7.trans ⟨r, hq_split.symm⟩
        have hm5 := congrArg (fun n : ℕ => n % 5) hq_split
        change (2 ^ v * r) % 5 = (1 + q) % 5 at hm5
        rw [Nat.mul_mod, (two_pow_mod_five v).2 hv3, hr5_3] at hm5
        have hs0_15 : s0 % 15 = 13 := by clear h32q hq_ge31 hv_ge5 hv_ge7 h128 hq_split; omega
        have hr_15 : r % 15 = 13 := by clear h32q hq_ge31 hv_ge5 hv_ge7 h128 hq_split; omega
        have hq_15 : q % 15 = 13 := by clear h32q hq_ge31 hv_ge5 hv_ge7 h128 hq_split h8; omega
        exact ⟨h8, hs0_15, hr_15, h128, hv3, hq_15⟩

/-- Converse soundness check: `H3` filters a subset of the parent's target set `W`. -/
theorem h3_of_parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1.H2 → H3 := by
  intro hpar c hc hpow
  obtain ⟨K, hK⟩ := hpar c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hp hbal => ?_⟩
  refine (Finset.card_le_card (fun r hr => ?_)).trans (hK a S ha hS4 hSsub hp hbal)
  obtain ⟨hrS, hdrS, _, _, hbranch⟩ := Finset.mem_filter.mp hr
  rcases hbranch with ⟨hqE, h2, hs15, hr15⟩ | ⟨⟨q, hqE, hdq, _⟩, h8, hs15, hr15⟩
  · exact Finset.mem_filter.mpr ⟨hrS, hqE, hdrS, by omega, by omega, Or.inl h2⟩
  · exact Finset.mem_filter.mpr ⟨hrS, ⟨q, hqE, hdq⟩, hdrS, by omega, by omega, Or.inr h8⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1.H2 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨KM, hKM⟩ := h2 c hc hpow
  obtain ⟨KL, hKL⟩ := h3 c hc hpow
  refine ⟨(2 * c) / 5 + (c.factorization 5 + 1) +
    ((2 * c) / 5 + 2 * ArithmeticFunction.cardFactors c + 2 * KM) + KL, ?_⟩
  intro a S b u d E ha hS4 hSsub hp hbal
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let uodd := ordCompl[2] uc
  let reaches := Relation.ReflTransGen
    (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ d y)
  let Sker := S.filter (fun x => ∃ t ∈ S, t ∣ uodd ∧ reaches x t)
  let W := S.filter (fun r => (∃ q ∈ E, d q = r) ∧ d r ∈ S ∧
    r % 3 = 1 ∧ d r % 3 = 1 ∧ (1 + r = 2 * d r ∨ 1 + r = 8 * d r))
  obtain ⟨hker_exp, htrap_bound⟩ := h1 c a S hc ha hp hbal
  have hM_le := hKM a S ha hS4 hSsub hp hbal
  have hL_le := hKL a S ha hS4 hSsub hp hbal
  have hc_pos : 0 < c := hc.pos
  have hu_pos : 0 < u := Finset.prod_pos fun p _ => by positivity
  have hp1 : ∀ q ∈ S, q.Prime := fun q hq => (hp q hq).1
  -- Four covering subsets of `W`:
  let WKer := W.filter (fun r => r ∈ Sker)
  let WExc5 := W.filter (fun r => 5 ∣ 1 + d r)
  let Qtrap := E.filter (fun q => q % 3 = 1 ∧ q % 5 = 3 ∧ ¬ (d q % 5 = 3 ∧ d q % 8 = 7))
  let WTrap := Qtrap.image d
  let WSurv := S.filter (fun r =>
    d r ∈ S ∧ 7 ≤ d r ∧
    (¬ ∃ t ∈ S, t ∣ uodd ∧ reaches r t) ∧
    (((∃ q ∈ E, d q = r) ∧ 1 + r = 2 * d r ∧ d r % 15 = 1 ∧ r % 15 = 1) ∨
     ((∃ q ∈ E, d q = r ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧ q % 15 = 13) ∧
      1 + r = 8 * d r ∧ d r % 15 = 13 ∧ r % 15 = 13)))
  have hcover : W ⊆ WKer ∪ WExc5 ∪ WTrap ∪ WSurv := by
    intro r hrW
    obtain ⟨hrS, ⟨q, hqE, hdq⟩, hdrS, hr3, hs03, hstep⟩ := Finset.mem_filter.mp hrW
    obtain ⟨hqS, _, h32q⟩ := Finset.mem_filter.mp hqE
    by_cases hker : r ∈ Sker
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrW, hker⟩)))
    by_cases h5 : 5 ∣ 1 + d r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrW, h5⟩)))
    obtain ⟨hs07, hcls⟩ := classify_two_or_eight_after_high
      (hp1 q hqS) (hp1 r hrS) (hp1 _ hdrS) h32q hdq rfl hr3 hs03 h5 hstep
    have hn_ker : ¬ ∃ t ∈ S, t ∣ uodd ∧ reaches r t := fun h =>
      hker (Finset.mem_filter.mpr ⟨hrS, h⟩)
    rcases hcls with ⟨hq3, hq5_3, hnot37⟩ | ⟨h2, hs15, hr15⟩ | ⟨h8, hs15, hr15, h128, hv3, hq15⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqE, hq3, hq5_3,
        by simpa only [hdq] using hnot37⟩, hdq⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, hdrS, hs07, hn_ker,
        Or.inl ⟨⟨q, hqE, hdq⟩, h2, hs15, hr15⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, hdrS, hs07, hn_ker,
        Or.inr ⟨⟨q, hqE, hdq, h128, hv3, hq15⟩, h8, hs15, hr15⟩⟩)
  -- Bound 1: `WKer.card ≤ (2 * c) / 5` (since each `r ∈ WKer` has `q ∈ E` with `d q = r`, and `q ∈ Sker`?
  -- Wait: `r < q`! If `r ∈ Sker`, does `q` have to be in `Sker`? YES, `r ∣ d q` means `r → q` is the UNIQUE parent of `r`, so `r` and `q` share the SAME root!! Let's prove `q ∈ Sker`!)
  have hparent_ker : ∀ r ∈ WKer, ∃ q ∈ E ∩ Sker, d q = r := by
    intro r hrWK
    obtain ⟨hrW, hrKer⟩ := Finset.mem_filter.mp hrWK
    obtain ⟨hrS, ⟨q, hqE, hdq⟩, _⟩ := Finset.mem_filter.mp hrW
    obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hqE
    obtain ⟨_, t, htS, htu, hrt⟩ := Finset.mem_filter.mp hrKer
    rcases hrt.cases_head with rfl | ⟨y, ⟨_, hyS, _, hrd_y⟩, hyt⟩
    · -- Impossible: `r ∣ uodd` means `r` has no parent in `S`, contradicting `d q = r` (`r ∣ d q`)!
      exfalso
      have hval := exact_prime_valuation_one hc ha hp hbal hrS
      change (2 ^ a + 1).factorization r + uodd.factorization r +
        ∑ z ∈ S, (d z).factorization r = 1 at hval
      have huc_ne : uc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
      have huodd_ne : uodd ≠ 0 := (Nat.ordCompl_pos 2 huc_ne).ne'
      have hvu : 1 ≤ uodd.factorization r :=
        ((hp1 r hrS).dvd_iff_one_le_factorization huodd_ne).mp htu
      have hvq : 1 ≤ (d q).factorization r :=
        ((hp1 r hrS).dvd_iff_one_le_factorization
          (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne').mp (hdq ▸ dvd_rfl)
      have hle : (d q).factorization r ≤ ∑ z ∈ S, (d z).factorization r :=
        Finset.single_le_sum (f := fun z => (d z).factorization r) (fun _ _ => Nat.zero_le _) hqS
      omega
    · have hy_eq_q : y = q :=
        unique_shift_parent hc ha hp hbal hrS hyS hqS hrd_y (hdq ▸ dvd_rfl)
      subst hy_eq_q
      exact ⟨y, Finset.mem_inter.mpr ⟨hqE, Finset.mem_filter.mpr ⟨hqS, t, htS, htu, hyt⟩⟩, hdq⟩
  have hWKer_sub : WKer ⊆ (E ∩ Sker).image d := by
    intro r hrWK
    obtain ⟨q, hqEK, hdq⟩ := hparent_ker r hrWK
    exact Finset.mem_image.mpr ⟨q, hqEK, hdq⟩
  have h5_EK : 5 * (E ∩ Sker).card ≤ ∑ x ∈ Sker, (1 + x).factorization 2 := by
    calc
      5 * (E ∩ Sker).card = ∑ _q ∈ E ∩ Sker, 5 := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ E ∩ Sker, (1 + q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h32 : 32 ∣ 1 + q := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2.2
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 1 + q ≠ 0)).mp h32
      _ ≤ ∑ x ∈ Sker, (1 + x).factorization 2 :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hlt_pow : uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2 <
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) :=
    Nat.lt_two_pow_self
  change 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c at hker_exp
  have hWKer_card_le_EK : WKer.card ≤ (E ∩ Sker).card :=
    (Finset.card_le_card hWKer_sub).trans Finset.card_image_le
  have hWKer_le : WKer.card ≤ (2 * c) / 5 := by omega
  -- Bound 2: `WExc5.card ≤ c.factorization 5 + 1` via `TerminalLowEdge.imageBound` + `TerminalEventCharge.shifts`
  have hWExc5_le : WExc5.card ≤ c.factorization 5 + 1 := by
    let T5 := S.filter (fun s0 => 5 ∣ 1 + s0)
    have hts : WExc5 ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hvs : T5 ⊆ S := Finset.filter_subset _ _
    have hmaps : ∀ r ∈ WExc5, d r ∈ T5 := by
      intro r hr
      obtain ⟨hrW, h5⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrW).2.2.1, h5⟩
    have himg := TerminalLowEdge.imageBound hc_pos hu_pos
      (fun q hq => (Finset.mem_Icc.mp (hSsub hq)).1) hp hbal hts hvs hmaps
    have hsh := TerminalEventCharge.shifts hc_pos hu_pos hp1 5
      (by decide : Nat.Prime 5) (by decide : 5 ≠ 2) hbal
    exact himg.trans hsh
  -- Bound 3: `WTrap.card` via `Finset.card_image_le` + `H1` + `H2`
  have hWTrap_le : WTrap.card ≤ (2 * c) / 5 + 2 * ArithmeticFunction.cardFactors c + 2 * KM := by
    have himg : WTrap.card ≤ Qtrap.card := Finset.card_image_le
    change Qtrap.card ≤ (2 * c) / 5 + 2 * ArithmeticFunction.cardFactors c +
      2 * (S.filter (fun m => d m = 1)).card at htrap_bound
    change (S.filter (fun m => d m = 1)).card ≤ KM at hM_le
    omega
  -- Bound 4: `WSurv.card ≤ KL`
  change WSurv.card ≤ KL at hL_le
  have hcov_card := Finset.card_le_card hcover
  have huA := Finset.card_union_le (WKer ∪ WExc5 ∪ WTrap) WSurv
  have huB := Finset.card_union_le (WKer ∪ WExc5) WTrap
  have huC := Finset.card_union_le WKer WExc5
  change W.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1
