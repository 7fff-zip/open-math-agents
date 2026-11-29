import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.lean (already imported).
-- A step can only be proved: there is no disproof form.

/-!
3 the only repeated odd prime of the unitary perfect number n, exponent 13, and a = padicValNat 2 n an odd multiple
of 401 (a mod 802 = 401): there is no such n, so any bound works.

Hypotheses of the step that are used: n unitary perfect, 3 the only repeated odd prime, exponent of 3 equal to 13,
and a mod 802 = 401.  The others are not needed.

Argument (the forced-root method of the reduction, with a prime beyond its range 4.3 * 10^7).  As a is an odd
multiple of 401, 2^401 + 1 divides 2^a + 1.  The prime q = 18885983617 divides 2^401 + 1 (kernel arithmetic), so q
is a simple prime of n.  Odd primes other than 3 of p + 1 for a simple prime p are simple again:
  q + 1 = 2 * 31 * 304612639,  304612639 + 1 = 2^5 * 5 * 47 * 40507,  40507 + 1 = 2^2 * 13 * 19 * 41,
so 304612639, 40507, 13 and 41 are simple primes of n.  But 7 divides both 13 + 1 and 41 + 1: the prime 7 would
have two sources in the balance equation (2^a + 1)(1 + 3^13) prod (p + 1) = 2^(a+1) 3^13 prod p, which has 7 at
most once on the right.  Contradiction.

q and 304612639 are certified prime by Lucas certificates (q - 1 = 2^7 * 3^2 * 401 * 40883, primitive root 15;
304612639 - 1 = 2 * 3 * 11 * 37 * 124739, primitive root 7).

Lemmas used from the import chain: `facts`, `prime_dvd_prime_pow`, `kernel_balance_one` (reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1, by @adammcarter) and `two_pow_add_one_dvd_of_odd_mul` (reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1).  The derivation of the balance equation in `OMA.solution` follows the
lines of `main` of the reductions of this family.  `powMod` and `powMod_eq` (modular power, eight bits of the
exponent at a time) are copied from the team's file
swarm/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.lean (engine of @aroth01).
-/

namespace S47c401

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- A prime dividing a product of prime powers divides one of the bases. -/
theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ f : List (ℕ × ℕ), q ∣ (f.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ f, q ∣ x.1
  | [], h => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd (h ▸ hq) Nat.not_prime_one
  | x :: t, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact ⟨x, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨y, hy, hd⟩ := prime_dvd_prod_pow hq t h1
      exact ⟨y, List.mem_cons_of_mem _ hy, hd⟩

/-- Lucas primality test with the powers computed by `powMod`. -/
theorem lucas_list (p g fuel : ℕ) (f : List (ℕ × ℕ)) (hp1 : 1 < p)
    (hfuel : p - 1 < 256 ^ fuel)
    (hprod : p - 1 = (f.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ f, x.1.Prime)
    (h1 : powMod p fuel g (p - 1) = 1)
    (h2 : ∀ x ∈ f, powMod p fuel g ((p - 1) / x.1) ≠ 1) : p.Prime := by
  have key : ∀ k : ℕ, k ≤ p - 1 → ((g : ZMod p) ^ k = 1 ↔ powMod p fuel g k = 1) := by
    intro k hk
    rw [powMod_eq p fuel g k (lt_of_le_of_lt hk hfuel)]
    constructor
    · intro h
      have h' : ((g ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast
        exact h
      have h'' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
      rwa [Nat.mod_eq_of_lt hp1] at h''
    · intro h
      have h' : ((g ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [Nat.mod_eq_of_lt hp1]; exact h)
      push_cast at h'
      exact h'
  refine lucas_primality p (g : ZMod p) ((key (p - 1) le_rfl).mpr h1) ?_
  intro q hq hd
  obtain ⟨x, hx, hqx⟩ := prime_dvd_prod_pow hq f (hprod ▸ hd)
  have he := (Nat.prime_dvd_prime_iff_eq hq (hpr x hx)).mp hqx
  rw [he]
  exact fun h => h2 x hx ((key _ (Nat.div_le_self _ _)).mp h)

/-- All kernel evaluations of this file: the divisibility and the two Lucas certificates. -/
theorem evals :
    (2 ^ 401 + 1) % 18885983617 = 0 ∧
    (18885983617 - 1 = (([(2, 7), (3, 2), (401, 1), (40883, 1)] : List (ℕ × ℕ)).map (fun x => x.1 ^ x.2)).prod ∧
    powMod 18885983617 5 15 (18885983617 - 1) = 1 ∧
    (∀ x ∈ ([(2, 7), (3, 2), (401, 1), (40883, 1)] : List (ℕ × ℕ)),
      powMod 18885983617 5 15 ((18885983617 - 1) / x.1) ≠ 1)) ∧
    (304612639 - 1 = (([(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] : List (ℕ × ℕ)).map (fun x => x.1 ^ x.2)).prod ∧
    powMod 304612639 4 7 (304612639 - 1) = 1 ∧
    (∀ x ∈ ([(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] : List (ℕ × ℕ)),
      powMod 304612639 4 7 ((304612639 - 1) / x.1) ≠ 1)) := by
  decide +kernel

theorem prime_q : Nat.Prime 18885983617 := by
  refine lucas_list 18885983617 15 5 [(2, 7), (3, 2), (401, 1), (40883, 1)] (by norm_num) (by norm_num)
    evals.2.1.1 ?_ evals.2.1.2.1 evals.2.1.2.2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

theorem prime_r : Nat.Prime 304612639 := by
  refine lucas_list 304612639 7 4 [(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] (by norm_num) (by norm_num)
    evals.2.2.1 ?_ evals.2.2.2.1 evals.2.2.2.2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The class a = 401 mod 802 is impossible for the exponent 13. -/
theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (h : m % (2 * 401) = 401) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 401) h
  have hq : 18885983617 ∣ 2 ^ 401 + 1 := Nat.dvd_of_mod_eq_zero evals.1
  have gq : 18885983617 ∈ P :=
    S2 18885983617 prime_q (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have gr : 304612639 ∈ P :=
    S1 304612639 prime_r (by norm_num) (hnz (by norm_num)) 18885983617 gq (by norm_num)
  have gs : 40507 ∈ P :=
    S1 40507 (by norm_num) (by norm_num) (hnz (by norm_num)) 304612639 gr (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 40507 gs (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 40507 gs (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41
    (by norm_num) (by norm_num)) (by norm_num)

end S47c401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he b2 b3 hf hc hK b5 b6 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact S47c401.kill hP E (by omega)
