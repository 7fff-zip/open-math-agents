import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2
-- Credit: @Rexarrior

/-!
# Canonical Forest Decomposition and Kernel-Descendant 2-Adic Collapse for High-Jump Chain Heads

From the full unitary balance equation
`u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` (`b = 2 ^ a * c`),
taking odd parts (`ordCompl[2]`) preserves the exact odd factor `(2 ^ a + 1) * ordCompl[2] uc`,
where `uc = ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)`:
`(2 ^ a + 1) * ordCompl[2] uc * (∏ x ∈ S, ordCompl[2] (1 + x)) = c * (∏ p ∈ S, p)`.

Evaluating `r`-adic valuations at any simple prime `r ∈ S` (`¬ r ∣ c`) gives the exact trichotomy
`(2 ^ a + 1).factorization r + (ordCompl[2] uc).factorization r + ∑ x ∈ S, (ordCompl[2] (1 + x)).factorization r = 1`.
Consequently, every `x ∈ S` ascends along unique shift-parents (`x < y`, `x ∣ ordCompl[2] (1 + y)`)
to an exclusive maximal root `t ∈ S` (`∀ z ∈ S, ¬ t ∣ 1 + z`) satisfying either `t ∣ ordCompl[2] uc`
(the kernel-rooted subforest `Sker`) or `t ∣ 2 ^ a + 1` (the seed-rooted subforest).

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H2` into:
1. `H1`: the universal 2-adic valuation collapse `2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c`
   across the entire kernel-rooted subforest `Sker` (including `c = 1`, where `Sker = ∅` gives `1 < 2`).
2. `H2`: uniform bound on the remaining high-jump chain heads `q ∈ S \ Sker`, each of which avoids
   `2 ^ a + 1` (`q % 8 = 7`), steps to a unique immediate parent `p ∈ S` (`q < p`, `q ∣ ordCompl[2] (1 + p)`,
   `¬ 32 ∣ 1 + p ∨ ordCompl[2] (1 + p) ≠ q`), and ascends in `S` to a seed root `t ∣ 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1

open scoped BigOperators Classical

/-- Universal exponential 2-adic valuation bound across the full shift-subforest `Sker`
of simple primes ascending to `ordCompl[2] (σ*(c))`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let uodd := ordCompl[2] uc
    let reaches := Relation.ReflTransGen
      (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ ordCompl[2] (1 + y))
    let Sker := S.filter (fun x => ∃ t ∈ S, t ∣ uodd ∧ reaches x t)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c

/-- Uniform bound on high-jump chain heads outside `Sker`, equipped with their unique immediate
shift-parent `p ∈ S` and maximal seed ancestor `t ∈ S` (`t ∣ 2 ^ a + 1`, `¬ t ∣ ordCompl[2] uc`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let uodd := ordCompl[2] uc
      let reaches := Relation.ReflTransGen
        (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ ordCompl[2] (1 + y))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
        (¬ ∃ t ∈ S, t ∣ uodd ∧ reaches q t) ∧
        ∃ p ∈ S, ∃ t ∈ S, q < p ∧ q ∣ ordCompl[2] (1 + p) ∧
          (∀ z ∈ S.erase p, ¬ q ∣ 1 + z) ∧
          (¬ 32 ∣ 1 + p ∨ ordCompl[2] (1 + p) ≠ q) ∧
          t ∣ 2 ^ a + 1 ∧ ¬ t ∣ uodd ∧ (∀ z ∈ S, ¬ t ∣ 1 + z) ∧ reaches p t)).card ≤ K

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
  have hd2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
  exact dvd_mul_of_dvd_left hd2 c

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
    have hd2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
    obtain ⟨k, hk⟩ := hd2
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
      have heq := ((hp p hpS).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd
      exact prime_mem_ne_two ha hp hpS heq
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

/-- Exact unit valuation budget at every simple prime `r ∈ S`:
`(2^a + 1).factorization r + uodd.factorization r + ∑ x ∈ S, (ordCompl[2] (1 + x)).factorization r = 1`. -/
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
  have h2r_dvd : 2 * r ∣ 1 + y := hcop.mul_dvd_of_dvd_of_dvd h2_1y hr_1y
  have h2r_le : 2 * r ≤ 1 + y := Nat.le_of_dvd (by omega) h2r_dvd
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

/-- Every prime in `S` ascends along `reaches` either to a kernel root dividing `uodd`
or to an exclusive seed root dividing `2^a + 1` with no parent in `S`. -/
theorem reaches_kernel_or_seed_root {a c x : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hxS : x ∈ S) :
    (∃ t ∈ S, t ∣ ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
      Relation.ReflTransGen
        (fun u v : ℕ => u ∈ S ∧ v ∈ S ∧ u < v ∧ u ∣ ordCompl[2] (1 + v)) x t) ∨
    (∃ t ∈ S, t ∣ 2 ^ a + 1 ∧
      ¬ t ∣ ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
      (∀ z ∈ S, ¬ t ∣ 1 + z) ∧
      Relation.ReflTransGen
        (fun u v : ℕ => u ∈ S ∧ v ∈ S ∧ u < v ∧ u ∣ ordCompl[2] (1 + v)) x t) := by
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let uodd := ordCompl[2] uc
  let reaches := Relation.ReflTransGen
    (fun u v : ℕ => u ∈ S ∧ v ∈ S ∧ u < v ∧ u ∣ ordCompl[2] (1 + v))
  let M := S.sup id
  suffices hall : ∀ k : ℕ, ∀ y ∈ S, M - y = k →
      (∃ t ∈ S, t ∣ uodd ∧ reaches y t) ∨
      (∃ t ∈ S, t ∣ 2 ^ a + 1 ∧ ¬ t ∣ uodd ∧ (∀ z ∈ S, ¬ t ∣ 1 + z) ∧ reaches y t) by
    exact hall (M - x) x hxS rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hyS hk
    have hyM : y ≤ M := Finset.le_sup (f := id) hyS
    have hyP : y.Prime := (hp y hyS).1
    have hy_ne2 : y ≠ 2 := prime_mem_ne_two ha hp hyS
    have hval := exact_prime_valuation_one hc ha hp hbal hyS
    change (2 ^ a + 1).factorization y + uodd.factorization y +
      ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization y = 1 at hval
    have h2a_ne : 2 ^ a + 1 ≠ 0 := by positivity
    by_cases hy_uodd : y ∣ uodd
    · exact Or.inl ⟨y, hyS, hy_uodd, Relation.ReflTransGen.refl⟩
    · by_cases hy_seed : y ∣ 2 ^ a + 1
      · right
        have hv_seed : 1 ≤ (2 ^ a + 1).factorization y :=
          (hyP.dvd_iff_one_le_factorization h2a_ne).mp hy_seed
        have hsum_zero : ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization y = 0 := by omega
        have hno_par : ∀ z ∈ S, ¬ y ∣ 1 + z := by
          intro z hzS hyz
          have hy_odd : ¬ 2 ∣ y := fun hd =>
            hy_ne2 (((hyP.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd))
          have hy_ord : y ∣ ordCompl[2] (1 + z) := Nat.dvd_ordCompl_of_dvd_not_dvd hyz hy_odd
          have hvz : 1 ≤ (ordCompl[2] (1 + z)).factorization y :=
            (hyP.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega : 1 + z ≠ 0)).ne').mp hy_ord
          have hle : (ordCompl[2] (1 + z)).factorization y ≤
              ∑ w ∈ S, (ordCompl[2] (1 + w)).factorization y :=
            Finset.single_le_sum (f := fun w => (ordCompl[2] (1 + w)).factorization y)
              (fun _ _ => Nat.zero_le _) hzS
          omega
        exact ⟨y, hyS, hy_seed, hy_uodd, hno_par, Relation.ReflTransGen.refl⟩
      · have hv_uodd0 : uodd.factorization y = 0 := Nat.factorization_eq_zero_of_not_dvd hy_uodd
        have hv_seed0 : (2 ^ a + 1).factorization y = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hy_seed
        have hsum_one : ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization y = 1 := by omega
        have hex : ∃ w ∈ S, (ordCompl[2] (1 + w)).factorization y ≠ 0 := by
          by_contra! hall0
          have h0' : ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization y = 0 :=
            Finset.sum_eq_zero hall0
          omega
        obtain ⟨w, hwS, hvw_ne⟩ := hex
        have hy_dvd_w : y ∣ ordCompl[2] (1 + w) :=
          (hyP.dvd_iff_one_le_factorization
            (Nat.ordCompl_pos 2 (by omega : 1 + w ≠ 0)).ne').mpr (by omega)
        have hy_lt_w : y < w := lt_of_dvd_ordCompl ha hp hyS hwS hy_dvd_w
        have hwM : w ≤ M := Finset.le_sup (f := id) hwS
        have hstep : y ∈ S ∧ w ∈ S ∧ y < w ∧ y ∣ ordCompl[2] (1 + w) :=
          ⟨hyS, hwS, hy_lt_w, hy_dvd_w⟩
        rcases ih (M - w) (by omega) w hwS rfl with ⟨t, htS, htu, hrt⟩ | ⟨t, htS, hts, hntu, htop, hrt⟩
        · exact Or.inl ⟨t, htS, htu, Relation.ReflTransGen.head hstep hrt⟩
        · exact Or.inr ⟨t, htS, hts, hntu, htop, Relation.ReflTransGen.head hstep hrt⟩

/-- Quadratic reciprocity seed exclusion: a prime `q` with `32 ∣ 1 + q` never divides `2^a + 1`. -/
theorem high_jump_not_dvd_seed {q a : ℕ} (hq : q.Prime) (h32 : 32 ∣ 1 + q) :
    ¬ q ∣ 2 ^ a + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h8 : q % 8 = 7 := by omega
  have h4 : q % 4 = 3 := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  intro hd
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).2 hd
  have he : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp (he ▸ hs.pow a) h4

/-- Converse soundness check: the parent bound implies `H2` since `H2` filters a subset of heads. -/
theorem h2_of_parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H2 → H2 := by
  intro hpar c hc hpow
  obtain ⟨K, hK⟩ := hpar c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hp hbal => ?_⟩
  refine (Finset.card_le_card (fun q hq => ?_)).trans (hK a S ha hS4 hSsub hp hbal)
  obtain ⟨hqS, hrS, h32, hno_high, hv5, hoddr, h32r, h31r, _, _⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hno_high, hv5, hoddr, h32r, h31r⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨(2 * c) / 5 + K, ?_⟩
  intro a S b u ha hS4 hSsub hp hbal
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let uodd := ordCompl[2] uc
  let reaches := Relation.ReflTransGen
    (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ ordCompl[2] (1 + y))
  let Sker := S.filter (fun x => ∃ t ∈ S, t ∣ uodd ∧ reaches x t)
  let headPred := fun q : ℕ =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q
  let Head := S.filter headPred
  let HeadKer := Head.filter (fun q => q ∈ Sker)
  let HeadSeed := Head.filter (fun q => q ∉ Sker)
  have hpart : Head.card = HeadKer.card + HeadSeed.card :=
    (Finset.card_filter_add_card_filter_not (s := Head) (p := fun q => q ∈ Sker)).symm
  -- 1. Bound `HeadKer.card ≤ (2 * c) / 5` from `H1` (including `c = 1`, where `2 / 5 = 0`).
  have hker_exp : 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c :=
    h1 c a S hc ha hp hbal
  have hHeadKer_sub : HeadKer ⊆ Sker := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have h5_mul : 5 * HeadKer.card ≤ ∑ x ∈ Sker, (1 + x).factorization 2 := by
    calc
      5 * HeadKer.card = ∑ _q ∈ HeadKer, 5 := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ HeadKer, (1 + q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqH : q ∈ Head := (Finset.mem_filter.mp hq).1
        exact (Finset.mem_filter.mp hqH).2.2.2.2.1
      _ ≤ ∑ x ∈ Sker, (1 + x).factorization 2 :=
        Finset.sum_le_sum_of_subset hHeadKer_sub
  have hlt_pow : uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2 <
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) :=
    Nat.lt_two_pow_self
  have hHeadKer_le : HeadKer.card ≤ (2 * c) / 5 := by omega
  -- 2. Embed `HeadSeed` into `H2`'s target filter via immediate parent + seed root ascent.
  let Target2 := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
    (¬ ∃ t ∈ S, t ∣ uodd ∧ reaches q t) ∧
    ∃ p ∈ S, ∃ t ∈ S, q < p ∧ q ∣ ordCompl[2] (1 + p) ∧
      (∀ z ∈ S.erase p, ¬ q ∣ 1 + z) ∧
      (¬ 32 ∣ 1 + p ∨ ordCompl[2] (1 + p) ≠ q) ∧
      t ∣ 2 ^ a + 1 ∧ ¬ t ∣ uodd ∧ (∀ z ∈ S, ¬ t ∣ 1 + z) ∧ reaches p t)
  have hSeed_sub : HeadSeed ⊆ Target2 := by
    intro q hq
    obtain ⟨hqH, hqNotKer⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hno_high, hv5, hoddr, h32r, h31r⟩ := Finset.mem_filter.mp hqH
    have hn_ker : ¬ ∃ t ∈ S, t ∣ uodd ∧ reaches q t := by
      intro hex
      exact hqNotKer (Finset.mem_filter.mpr ⟨hqS, hex⟩)
    have hqP : q.Prime := (hp q hqS).1
    have hq_ne2 : q ≠ 2 := prime_mem_ne_two ha hp hqS
    have hq_not_seed : ¬ q ∣ 2 ^ a + 1 := high_jump_not_dvd_seed hqP h32
    have hq_not_uodd : ¬ q ∣ uodd := fun hqu =>
      hn_ker ⟨q, hqS, hqu, Relation.ReflTransGen.refl⟩
    have hval := exact_prime_valuation_one hc ha hp hbal hqS
    change (2 ^ a + 1).factorization q + uodd.factorization q +
      ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization q = 1 at hval
    have hv_s0 : (2 ^ a + 1).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hq_not_seed
    have hv_u0 : uodd.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hq_not_uodd
    have hsum1 : ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization q = 1 := by omega
    have hex_p : ∃ p ∈ S, (ordCompl[2] (1 + p)).factorization q ≠ 0 := by
      by_contra! hall0
      have h0 : ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization q = 0 := Finset.sum_eq_zero hall0
      omega
    obtain ⟨p, hpS, hvp_ne⟩ := hex_p
    have hq_dvd_p : q ∣ ordCompl[2] (1 + p) :=
      (hqP.dvd_iff_one_le_factorization
        (Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)).ne').mpr (by omega)
    have hq_lt_p : q < p := lt_of_dvd_ordCompl ha hp hqS hpS hq_dvd_p
    have hp_uniq : ∀ z ∈ S.erase p, ¬ q ∣ 1 + z := by
      intro z hz hqz
      obtain ⟨hz_ne, hzS⟩ := Finset.mem_erase.mp hz
      have hq_odd : ¬ 2 ∣ q := fun hd =>
        hq_ne2 (((hqP.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd))
      have hqz_ord : q ∣ ordCompl[2] (1 + z) := Nat.dvd_ordCompl_of_dvd_not_dvd hqz hq_odd
      exact hz_ne (unique_shift_parent hc ha hp hbal hqS hzS hpS hqz_ord hq_dvd_p)
    have hp_exit : ¬ 32 ∣ 1 + p ∨ ordCompl[2] (1 + p) ≠ q := by
      by_cases h32p : 32 ∣ 1 + p
      · exact Or.inr (fun heq => hno_high ⟨p, hpS, h32p, heq⟩)
      · exact Or.inl h32p
    rcases reaches_kernel_or_seed_root hc ha hp hbal hpS with
        ⟨t, htS, htu, hpt⟩ | ⟨t, htS, hts, hntu, htop, hpt⟩
    · exfalso
      exact hn_ker ⟨t, htS, htu,
        Relation.ReflTransGen.head ⟨hqS, hpS, hq_lt_p, hq_dvd_p⟩ hpt⟩
    · exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hno_high, hv5, hoddr, h32r, h31r, hn_ker,
        p, hpS, t, htS, hq_lt_p, hq_dvd_p, hp_uniq, hp_exit, hts, hntu, htop, hpt⟩
  have hHeadSeed_le : HeadSeed.card ≤ K :=
    (Finset.card_le_card hSeed_sub).trans (hK a S ha hS4 hSsub hp hbal)
  change Head.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1
