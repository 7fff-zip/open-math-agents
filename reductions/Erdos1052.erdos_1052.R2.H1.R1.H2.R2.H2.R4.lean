import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2
import Mathlib

/-!
# Direct supply from at least five simple odd prime factors

The unitary balance excludes a direct repeated-prime recipient when exactly
four simple odd prime factors occur. The remaining support cases are five
and at least six.
-/

namespace Erdos1052H28

private def squareRatio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ) ^ 2

private def simpleGain (q : ℕ) : ℚ :=
  (1 + 1 / (q : ℚ)) / squareRatio q

private theorem squareRatio_ge_one (q : ℕ) : 1 ≤ squareRatio q := by
  unfold squareRatio
  exact le_add_of_nonneg_right (by positivity)

private theorem prod_add_one_mul_sub_sum_le_one {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := Finset.sum_nonneg hfs
    have hpositive : 0 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.prod_nonneg (fun j hj => by linarith [hfs j hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hstep : (1 + f i) * (1 - (f i + ∑ j ∈ s, f j)) ≤ 1 - ∑ j ∈ s, f j := by
      nlinarith [sq_nonneg (f i), mul_nonneg hfi hsum]
    calc
      _ = (∏ j ∈ s, (1 + f j)) * ((1 + f i) * (1 - (f i + ∑ j ∈ s, f j))) := by ring
      _ ≤ (∏ j ∈ s, (1 + f j)) * (1 - ∑ j ∈ s, f j) :=
        mul_le_mul_of_nonneg_left hstep hpositive
      _ ≤ 1 := ih hfs

private theorem odd_upper_single (i : ℕ) :
    (1 : ℚ) / (401 + 2 * i) ^ 2 ≤
      1 / (800 + 4 * i) - 1 / (800 + 4 * (i + 1)) := by
  have h : (0 : ℚ) ≤ i := by positivity
  have h₁ : (0 : ℚ) < 401 + 2 * (i : ℚ) := by positivity
  have h₂ : (0 : ℚ) < 800 + 4 * (i : ℚ) := by positivity
  have h₃ : (0 : ℚ) < 800 + 4 * ((i : ℚ) + 1) := by positivity
  field_simp
  nlinarith

private theorem odd_upper_partial (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 : ℚ) / (401 + 2 * i) ^ 2) ≤
      (1 : ℚ) / 800 - 1 / (800 + 4 * (j : ℚ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h := odd_upper_single j
    rw [Nat.cast_succ]
    linarith

private theorem odd_tail_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, 401 ≤ p ∧ Odd p) :
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / 800 := by
  let f (p : ℕ) := (p - 401) / 2
  let T := S.image f
  have hp (p : ℕ) (hm : p ∈ S) : p = 401 + 2 * f p := by
    obtain ⟨hl, k, hk⟩ := hS p hm
    dsimp only [f]
    omega
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    rw [hp a ha, hp b hb, hab]
  have hcomp :
      (∑ i ∈ T, (1 : ℚ) / (401 + 2 * i) ^ 2) =
        ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hm
    exact congrArg (fun q : ℚ => 1 / q ^ 2) (by exact_mod_cast (hp p hm).symm)
  obtain ⟨j, hT⟩ := Finset.exists_nat_subset_range T
  rw [← hcomp]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => by positivity)).trans ?_
  have hsum := odd_upper_partial j
  have hnonneg : (0 : ℚ) ≤ 1 / (800 + 4 * j) := by positivity
  linarith

private theorem odd_tail_product (S : Finset ℕ) (hS : ∀ p ∈ S, 401 ≤ p ∧ Odd p) :
    (∏ p ∈ S, squareRatio p) ≤ 800 / 799 := by
  have hsum := odd_tail_sum S hS
  have hcap := prod_add_one_mul_sub_sum_le_one S (fun p => (1 : ℚ) / (p : ℚ) ^ 2)
    (fun p _ => by positivity)
  have hnonneg : 0 ≤ ∏ p ∈ S, squareRatio p :=
    Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p))
  have hprod : (∏ p ∈ S, squareRatio p) * (799 / 800) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by linarith : 799 / 800 ≤
      1 - ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) hnonneg).trans hcap
  linarith

private def smallPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397}

set_option maxRecDepth 16000 in
private theorem smallPrimes_eq :
    ((Finset.Icc 3 400).filter Nat.Prime) = smallPrimes := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem small_prime_product_bound :
    (∏ p ∈ smallPrimes, squareRatio p) * (800 / 799) ≤ 1217 / 1000 := by
  norm_num [smallPrimes, squareRatio, Finset.prod_insert]

/-- Elementary finite product bound for arbitrary sets of odd primes, with
a rational interval tail that requires no zeta evaluation. -/
theorem odd_prime_square_product_le (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ S, squareRatio p) ≤ 1217 / 1000 := by
  let T := S.filter (fun p => p ≤ 400)
  let U := S.filter (fun p => ¬ p ≤ 400)
  have hT : T ⊆ smallPrimes := by
    intro p hp
    obtain ⟨hpS, hple⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpprime, hp2⟩ := hS p hpS
    rw [← smallPrimes_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpprime.two_le; omega, hple⟩, hpprime⟩
  have hU : ∀ p ∈ U, 401 ≤ p ∧ Odd p := by
    intro p hp
    obtain ⟨hpS, hpgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpprime, hp2⟩ := hS p hpS
    exact ⟨by omega, hpprime.odd_of_ne_two hp2⟩
  have hprodT := Finset.prod_le_prod_of_subset_of_one_le (f := squareRatio) hT
    (fun p _ => zero_le_one.trans (squareRatio_ge_one p)) (fun p _ _ => squareRatio_ge_one p)
  have hprodU := odd_tail_product U hU
  have hsplit : (∏ p ∈ T, squareRatio p) * (∏ p ∈ U, squareRatio p) =
      ∏ p ∈ S, squareRatio p := Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [← hsplit]
  refine (mul_le_mul hprodT hprodU
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p)))).trans
      small_prime_product_bound

theorem four_simple_majorants :
    (17 / 16 : ℚ) * (1217 / 1000) * simpleGain 5 * simpleGain 13 *
      simpleGain 17 * simpleGain 29 < 2 ∧
    (33 / 32 : ℚ) * (1217 / 1000) * simpleGain 3 * simpleGain 5 *
      simpleGain 13 * simpleGain 17 < 2 ∧
    (65 / 64 : ℚ) * (1217 / 1000) * simpleGain 3 * simpleGain 5 *
      simpleGain 11 * simpleGain 13 < 2 ∧
    (65 / 64 : ℚ) * (1217 / 1000) * simpleGain 3 * simpleGain 5 *
      simpleGain 7 * simpleGain 37 < 2 ∧
    (257 / 256 : ℚ) * (1217 / 1000) * simpleGain 3 * simpleGain 5 *
      simpleGain 7 * simpleGain 17 < 2 := by
  norm_num [simpleGain, squareRatio]


end Erdos1052H28

namespace Erdos1052H28

private def binaryGain (a : ℕ) : ℚ := 1 + 1 / (2 : ℚ) ^ a

private theorem binaryGain_antitone {a b : ℕ} (hab : a ≤ b) :
    binaryGain b ≤ binaryGain a := by
  unfold binaryGain
  exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hab))

private theorem simpleGain_nonneg (p : ℕ) : 0 ≤ simpleGain p := by
  unfold simpleGain squareRatio
  positivity

private theorem simpleGain_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    simpleGain q ≤ simpleGain p := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hA : (0 : ℚ) < (p : ℚ)^2 + 1 := by positivity
  have hB : (0 : ℚ) < (q : ℚ)^2 + 1 := by positivity
  have gain (r : ℕ) (hr : 3 ≤ r) : simpleGain r = (r : ℚ) * (r + 1) / ((r : ℚ)^2 + 1) := by
    have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    unfold simpleGain squareRatio
    field_simp
  rw [gain p hp, gain q (hp.trans hpq), div_le_div_iff₀ hB hA]
  have hfactor : (0 : ℚ) ≤ (q : ℚ) - p := by linarith
  have hpos : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 3 by linarith)
      (show (0 : ℚ) ≤ (q : ℚ) - 3 by linarith)]
  nlinarith [mul_nonneg hfactor hpos]

private theorem prime_odd_cases_17 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
  by_cases h : 17 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · interval_cases p <;> norm_num at *

private theorem prime_one_four_cases {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    p = 5 ∨ p = 13 ∨ p = 17 ∨ 29 ≤ p := by
  by_cases hlarge : 29 ≤ p
  · exact Or.inr (Or.inr (Or.inr hlarge))
  · interval_cases p <;> norm_num at *

private theorem prime_one_twelve_cases {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (h3 : p % 3 = 1) : p = 13 ∨ 37 ≤ p := by
  by_cases hlarge : 37 ≤ p
  · exact Or.inr hlarge
  · interval_cases p <;> norm_num at *

private theorem four_gain_lt {a A p₁ p₂ p₃ p₄ r₁ r₂ r₃ r₄ : ℕ}
    (ha : A ≤ a) (h₁ : 3 ≤ r₁) (h₂ : 3 ≤ r₂) (h₃ : 3 ≤ r₃) (h₄ : 3 ≤ r₄)
    (hr₁ : r₁ ≤ p₁) (hr₂ : r₂ ≤ p₂) (hr₃ : r₃ ≤ p₃) (hr₄ : r₄ ≤ p₄)
    (hcap : binaryGain A * (1217 / 1000) * simpleGain r₁ * simpleGain r₂ *
      simpleGain r₃ * simpleGain r₄ < 2) :
    binaryGain a * (1217 / 1000) * simpleGain p₁ * simpleGain p₂ *
      simpleGain p₃ * simpleGain p₄ < 2 := by
  refine lt_of_le_of_lt ?_ hcap
  have hb := binaryGain_antitone ha
  have hA : 0 ≤ binaryGain A := by unfold binaryGain; positivity
  have hB : 0 ≤ binaryGain a := by unfold binaryGain; positivity
  have h₁' := simpleGain_antitone h₁ hr₁
  have h₂' := simpleGain_antitone h₂ hr₂
  have h₃' := simpleGain_antitone h₃ hr₃
  have h₄' := simpleGain_antitone h₄ hr₄
  gcongr <;> first | assumption | exact simpleGain_nonneg _ |
    (unfold binaryGain simpleGain squareRatio; positivity)

private def extraWeight (p : ℕ) : ℕ := if p % 4 = 3 then 1 else 0

set_option maxHeartbeats 1800000 in
/-- Exhausts the four-column greedy abundance table using the two-adic and
three-adic restrictions actually available from the unitary identity. -/
theorem four_simple_columns {a p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (hodd₁ : p₁ ≠ 2) (hodd₂ : p₂ ≠ 2) (hodd₃ : p₃ ≠ 2) (hodd₄ : p₄ ≠ 2)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (hw : 4 + extraWeight p₁ + extraWeight p₂ + extraWeight p₃ + extraWeight p₄ ≤ a)
    (h3 : p₁ = 3 → p₂ = 5 → Even a ∧ p₄ % 3 = 1)
    (hbound : (2 : ℚ) ≤ binaryGain a * (1217 / 1000) * simpleGain p₁ *
      simpleGain p₂ * simpleGain p₃ * simpleGain p₄) :
    p₁ = 3 ∧ p₂ = 5 ∧ p₃ = 7 ∧ p₄ = 13 := by
  have hs₁ := prime_odd_cases_17 hp₁ hodd₁
  have hs₂ := prime_odd_cases_17 hp₂ hodd₂
  have hs₃ := prime_odd_cases_17 hp₃ hodd₃
  have hs₄ := prime_odd_cases_17 hp₄ hodd₄
  have ho₁ := hp₁.odd_of_ne_two hodd₁
  have ho₂ := hp₂.odd_of_ne_two hodd₂
  have ho₃ := hp₃.odd_of_ne_two hodd₃
  have ho₄ := hp₄.odd_of_ne_two hodd₄
  have f₁ : p₁ % 4 = 1 ∨ p₁ % 4 = 3 := by rcases ho₁ with ⟨_, h⟩; omega
  have f₂ : p₂ % 4 = 1 ∨ p₂ % 4 = 3 := by rcases ho₂ with ⟨_, h⟩; omega
  have f₃ : p₃ % 4 = 1 ∨ p₃ % 4 = 3 := by rcases ho₃ with ⟨_, h⟩; omega
  have f₄ : p₄ % 4 = 1 ∨ p₄ % 4 = 3 := by rcases ho₄ with ⟨_, h⟩; omega
  have g₄ : binaryGain 4 = 17 / 16 := by norm_num [binaryGain]
  have g₅ : binaryGain 5 = 33 / 32 := by norm_num [binaryGain]
  have g₆ : binaryGain 6 = 65 / 64 := by norm_num [binaryGain]
  have g₈ : binaryGain 8 = 257 / 256 := by norm_num [binaryGain]
  have ha4 : 4 ≤ a := by unfold extraWeight at hw; omega
  by_cases ha4eq : a = 4
  · have hf : p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₃ % 4 = 1 ∧ p₄ % 4 = 1 := by
      unfold extraWeight at hw
      split_ifs at hw <;> omega
    have e₁ := prime_one_four_cases hp₁ hf.1
    have e₂ := prime_one_four_cases hp₂ hf.2.1
    have e₃ := prime_one_four_cases hp₃ hf.2.2.1
    have e₄ := prime_one_four_cases hp₄ hf.2.2.2
    have hb : 5 ≤ p₁ ∧ 13 ≤ p₂ ∧ 17 ≤ p₃ ∧ 29 ≤ p₄ := by omega
    exact (not_lt_of_ge hbound (four_gain_lt ha4 (by decide) (by decide) (by decide) (by decide)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (by rw [g₄]; exact four_simple_majorants.1))).elim
  by_cases ha5eq : a = 5
  · have hb₁ : 3 ≤ p₁ := by omega
    have hb₂ : 5 ≤ p₂ := by omega
    have hb₃ : 13 ≤ p₃ := by
      unfold extraWeight at hw
      split_ifs at hw <;> omega
    have hb₄ : 17 ≤ p₄ := by
      unfold extraWeight at hw
      split_ifs at hw <;> omega
    exact (not_lt_of_ge hbound (four_gain_lt (show 5 ≤ a by omega) (by decide) (by decide)
      (by decide) (by decide) hb₁ hb₂ hb₃ hb₄
      (by rw [g₅]; exact four_simple_majorants.2.1))).elim
  have ha6 : 6 ≤ a := by omega
  have hfirst : p₁ = 3 ∧ p₂ = 5 ∧ p₃ = 7 := by
    by_contra! hn
    have hb : 3 ≤ p₁ ∧ 5 ≤ p₂ ∧ 11 ≤ p₃ ∧ 13 ≤ p₄ := by omega
    exact not_lt_of_ge hbound (four_gain_lt ha6 (by decide) (by decide) (by decide) (by decide)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (by rw [g₆]; exact four_simple_majorants.2.2.1))
  obtain ⟨heven, hp₄3⟩ := h3 hfirst.1 hfirst.2.1
  have ha8 : a = 6 ∨ 8 ≤ a := by rcases heven with ⟨_, h⟩; omega
  refine ⟨hfirst.1, hfirst.2.1, hfirst.2.2, ?_⟩
  rcases ha8 with ha6eq | ha8
  · have hp₄4 : p₄ % 4 = 1 := by
      rw [hfirst.1, hfirst.2.1, hfirst.2.2, ha6eq] at hw
      norm_num [extraWeight] at hw
      omega
    rcases prime_one_twelve_cases hp₄ hp₄4 hp₄3 with h | h
    · exact h
    · exact (not_lt_of_ge hbound (four_gain_lt (r₁ := 3) (r₂ := 5) (r₃ := 7) ha6 (by decide) (by decide)
        (by decide) (by decide) hfirst.1.ge hfirst.2.1.ge hfirst.2.2.ge h
        (by rw [g₆]; exact four_simple_majorants.2.2.2.1))).elim
  · by_contra! h
    have h17 : 17 ≤ p₄ := by omega
    exact not_lt_of_ge hbound (four_gain_lt (r₁ := 3) (r₂ := 5) (r₃ := 7) ha8 (by decide) (by decide)
      (by decide) (by decide) hfirst.1.ge hfirst.2.1.ge hfirst.2.2.ge h17
      (by rw [g₈]; exact four_simple_majorants.2.2.2.2))


end Erdos1052H28

namespace Erdos1052H28

open scoped BigOperators

private def oddSimple (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

private def oddRepeated (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)

private def shift (n p : ℕ) : ℕ := 1 + p ^ n.factorization p

private theorem shift_sum {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, shift n p) = 2 * n) (r : ℕ) :
    (∑ p ∈ n.primeFactors, (shift n p).factorization r) =
      (2 : ℕ).factorization r + n.factorization r := by
  have h := congrArg (fun m : ℕ => m.factorization r) hbal
  rw [Nat.factorization_prod (fun p _ => by unfold shift; positivity),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn, Finsupp.add_apply] at h
  exact h

private theorem odd_shift_weight {p e : ℕ} (hp : Odd p) :
    1 ≤ (1 + p ^ e).factorization 2 := by
  have h := (hp.pow (n := e)).add_odd odd_one
  have hd : 2 ∣ 1 + p ^ e := by simpa only [add_comm] using h.two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd

private theorem simple_shift_weight {p : ℕ} (hp : Odd p) :
    1 + extraWeight p ≤ (1 + p).factorization 2 := by
  unfold extraWeight
  split_ifs with h
  · have hd : 4 ∣ 1 + p := by omega
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p)
      (by positivity)).mp (show 2 ^ 2 ∣ 1 + p from hd)
    omega
  · simpa only [zero_add, add_zero, pow_one] using (odd_shift_weight (e := 1) hp)

private theorem two_suppliers_forbidden {n q p r : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, shift n p) = 2 * n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hpq : q ∣ shift n p) (hrq : q ∣ shift n r) : False := by
  have hs := shift_sum hn hbal q
  have hqnd : ¬q ∣ 2 := fun hd => hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  rw [Nat.factorization_eq_zero_of_not_dvd hqnd, hq1, zero_add] at hs
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => (shift n x).factorization q)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hs] at hle
  have h₁ := (hq.dvd_iff_one_le_factorization (n := shift n p)
    (by unfold shift; positivity)).mp hpq
  have h₂ := (hq.dvd_iff_one_le_factorization (n := shift n r)
    (by unfold shift; positivity)).mp hrq
  omega

private def ratio (p e : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e

private theorem odd_ratio_bound {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, shift n p) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) :
    (2 : ℚ) ≤ binaryGain (n.factorization 2) * (1217 / 1000) *
      ∏ p ∈ oddSimple n, simpleGain p := by
  let P := n.primeFactors
  let S := oddSimple n
  let T := P.erase 2
  let e := n.factorization
  have hp0 (p : ℕ) (hp : p ∈ P) : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod_nat : (∏ p ∈ P, p ^ e p) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  have hprod : (∏ p ∈ P, (p : ℚ) ^ e p) = n := by exact_mod_cast hprod_nat
  have hb : (∏ p ∈ P, (1 + (p : ℚ) ^ e p)) = 2 * n := by
    change (∏ p ∈ P, (1 + p ^ e p)) = 2 * n at hbal
    exact_mod_cast hbal
  have hrat : (∏ p ∈ P, ratio p (e p)) = 2 := by
    calc
      _ = ∏ p ∈ P, (1 + (p : ℚ) ^ e p) / (p : ℚ) ^ e p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [ratio, add_div, div_self (pow_ne_zero _ (hp0 p hp)), add_comm]
      _ = (2 * (n : ℚ)) / n := by rw [Finset.prod_div_distrib, hb, hprod]
      _ = 2 := by field_simp
  have hsplit : ratio 2 (e 2) * (∏ p ∈ T, ratio p (e p)) = 2 := by
    rw [mul_comm, Finset.prod_erase_mul _ _ h2, hrat]
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  have hs : (T.filter (fun p => e p = 1)) = S := by
    ext p
    simp only [T, S, P, e, oddSimple, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hl (p : ℕ) (hp : p ∈ T) :
      ratio p (e p) ≤ squareRatio p * (if e p = 1 then simpleGain p else 1) := by
    split_ifs with he
    · simp only [e] at he
      rw [ratio, he, pow_one, simpleGain, mul_div_cancel₀ _ (by
        unfold squareRatio; positivity)]
    · have hpos : 0 < e p := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
        (Finset.mem_erase.mp hp).2) |> Nat.pos_of_ne_zero
      have h₂ : 2 ≤ e p := by omega
      have hpq : (1 : ℚ) ≤ p := by exact_mod_cast (ht p hp).1.one_lt.le
      unfold ratio squareRatio
      rw [mul_one]
      exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hpq h₂))
  have hupper := Finset.prod_le_prod (s := T)
    (f := fun p => ratio p (e p)) (g := fun p => squareRatio p *
      (if e p = 1 then simpleGain p else 1)) (fun p _ => by unfold ratio; positivity) hl
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hs] at hupper
  have hS0 : 0 ≤ ∏ p ∈ S, simpleGain p := Finset.prod_nonneg fun p _ => simpleGain_nonneg p
  have hb0 : 0 ≤ ratio 2 (e 2) := by unfold ratio; positivity
  have hT := odd_prime_square_product_le T ht
  calc
    2 = ratio 2 (e 2) * (∏ p ∈ T, ratio p (e p)) := hsplit.symm
    _ ≤ ratio 2 (e 2) * ((∏ p ∈ T, squareRatio p) * ∏ p ∈ S, simpleGain p) :=
      mul_le_mul_of_nonneg_left hupper hb0
    _ ≤ ratio 2 (e 2) * ((1217 / 1000) * ∏ p ∈ S, simpleGain p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hS0) hb0
    _ = _ := by rw [mul_assoc]; rfl

private theorem sorted_four (S : Finset ℕ) (hS : S.card = 4) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ S = {p₁,p₂,p₃,p₄} := by
  obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.mp (by simpa using hS : S.sort.length = 4)
  have hpair : List.Pairwise (· < ·) [a,b,c,d] := h ▸ S.sortedLT_sort.pairwise
  have hab := (List.pairwise_cons.mp hpair).1 b (by simp)
  have htail := (List.pairwise_cons.mp hpair).2
  have hbc := (List.pairwise_cons.mp htail).1 c (by simp)
  have hcd := (List.pairwise_cons.mp ((List.pairwise_cons.mp htail).2)).1 d (by simp)
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  simpa [h] using (S.sort_toFinset (· ≤ ·)).symm

/-- Exactly four simple odd primes cannot supply a repeated odd prime. -/
theorem four_simple_no_repeated_donor {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, shift n p) = 2 * n)
    (hS4 : (oddSimple n).card = 4) {q : ℕ} (hq : q ∈ oddRepeated n) :
    ¬ ∃ p ∈ oddSimple n, q ∣ p + 1 := by
  obtain ⟨p₁, p₂, p₃, p₄, h12, h23, h34, ht⟩ := sorted_four _ hS4
  have h₁ : p₁ ∈ oddSimple n := by simp [ht]
  have h₂ : p₂ ∈ oddSimple n := by simp [ht]
  have h₃ : p₃ ∈ oddSimple n := by simp [ht]
  have h₄ : p₄ ∈ oddSimple n := by simp [ht]
  have hf {p : ℕ} (hp : p ∈ oddSimple n) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := Finset.mem_filter.mp hp
  have hpair {p : ℕ} (hp : p ∈ oddSimple n) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (hf hp).1, (hf hp).2.1⟩
  obtain ⟨hp₁, hodd₁⟩ := hpair h₁
  obtain ⟨hp₂, hodd₂⟩ := hpair h₂
  obtain ⟨hp₃, hodd₃⟩ := hpair h₃
  obtain ⟨hp₄, hodd₄⟩ := hpair h₄
  obtain ⟨hqP, hqodd, hqrep⟩ := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqP
  have hsimp {p : ℕ} (hp : p ∈ oddSimple n) :
      1 + extraWeight p ≤ (shift n p).factorization 2 := by
    have h := hf hp
    rw [shift, h.2.2, pow_one]
    exact simple_shift_weight ((hpair hp).1.odd_of_ne_two h.2.1)
  have hqweight : 1 ≤ (shift n q).factorization 2 := odd_shift_weight (hqp.odd_of_ne_two hqodd)
  have hT : ({p₁,p₂,p₃,p₄,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hf h₁).1
    · exact (hf h₂).1
    · exact (hf h₃).1
    · exact (hf h₄).1
    · exact hqP
  have hne {p : ℕ} (hp : p ∈ oddSimple n) : p ≠ q :=
    fun h => hqrep (h ▸ (hf hp).2.2)
  have d₁ := hne h₁
  have d₂ := hne h₂
  have d₃ := hne h₃
  have d₄ := hne h₄
  have hTsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => (shift n p).factorization 2)
    hT (fun _ _ _ => Nat.zero_le _)
  have s₁ : p₁ ∉ ({p₂,p₃,p₄,q} : Finset ℕ) := by simp; omega
  have s₂ : p₂ ∉ ({p₃,p₄,q} : Finset ℕ) := by simp; omega
  have s₃ : p₃ ∉ ({p₄,q} : Finset ℕ) := by simp; omega
  have s₄ : p₄ ∉ ({q} : Finset ℕ) := by simpa using d₄
  rw [Finset.sum_insert s₁, Finset.sum_insert s₂, Finset.sum_insert s₃, Finset.sum_insert s₄,
    Finset.sum_singleton, shift_sum hn hbal 2, Nat.prime_two.factorization_self] at hTsum
  have hw : 4 + extraWeight p₁ + extraWeight p₂ + extraWeight p₃ + extraWeight p₄ ≤
      n.factorization 2 := by
    have w₁ := hsimp h₁
    have w₂ := hsimp h₂
    have w₃ := hsimp h₃
    have w₄ := hsimp h₄
    omega
  have h2P : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hthree (h₁eq : p₁ = 3) (h₂eq : p₂ = 5) :
      Even (n.factorization 2) ∧ p₄ % 3 = 1 := by
    have h3fac : n.factorization 3 = 1 := h₁eq ▸ (hf h₁).2.2
    have h5fac : n.factorization 5 = 1 := h₂eq ▸ (hf h₂).2.2
    have h5P : 5 ∈ n.primeFactors := h₂eq ▸ (hf h₂).1
    have hd5 : 3 ∣ shift n 5 := by rw [shift, h5fac]; decide
    constructor
    · by_contra! ha
      have ha' : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp ha
      obtain ⟨k, hk⟩ := ha'
      have hm : n.factorization 2 = 2 * k + 1 := by omega
      have hmod : (2 ^ n.factorization 2) % 3 = 2 := by
        rw [hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have hd2 : 3 ∣ shift n 2 := by unfold shift; omega
      exact two_suppliers_forbidden hn hbal Nat.prime_three (by decide)
        h3fac h5P h2P (by decide) hd5 hd2
    · have h4fac := (hf h₄).2.2
      have hnot2 : p₄ % 3 ≠ 2 := by
        intro hmod
        have hd4 : 3 ∣ shift n p₄ := by
          rw [shift, h4fac, pow_one]
          omega
        exact two_suppliers_forbidden hn hbal Nat.prime_three (by decide)
          h3fac h5P (hf h₄).1 (by omega) hd5 hd4
      have hnot0 : p₄ % 3 ≠ 0 := by
        intro hmod
        exact (show p₄ ≠ 3 by omega)
          (((Nat.dvd_prime hp₄).mp (Nat.dvd_of_mod_eq_zero hmod)).resolve_left (by decide)).symm
      omega
  have hab := odd_ratio_bound hn hbal h2P
  rw [ht] at hab
  have t₁ : p₁ ∉ ({p₂,p₃,p₄} : Finset ℕ) := by simp; omega
  have t₂ : p₂ ∉ ({p₃,p₄} : Finset ℕ) := by simp; omega
  have t₃ : p₃ ∉ ({p₄} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert t₁, Finset.prod_insert t₂, Finset.prod_insert t₃, Finset.prod_singleton] at hab
  have hab' : (2 : ℚ) ≤ binaryGain (n.factorization 2) * (1217 / 1000) *
    simpleGain p₁ * simpleGain p₂ * simpleGain p₃ * simpleGain p₄ := by
    simpa only [mul_assoc] using hab
  obtain ⟨ha, hb, hc, hd⟩ := four_simple_columns hp₁ hp₂ hp₃ hp₄
    hodd₁ hodd₂ hodd₃ hodd₄ h12 h23 h34 hw hthree hab'
  rw [ha, hb, hc, hd] at ht
  rintro ⟨p, hp, hdiv⟩
  have hq3 : q ≠ 3 := (hne (show 3 ∈ oddSimple n by simp [ht])).symm
  have hq7 : q ≠ 7 := (hne (show 7 ∈ oddSimple n by simp [ht])).symm
  rw [ht] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have hnd {r : ℕ} (hpr : r.Prime) (hnr : q ≠ r) : ¬ q ∣ r :=
    fun h => hnr (((Nat.dvd_prime hpr).mp h).resolve_left hqp.ne_one)
  rcases hp with rfl | rfl | rfl | rfl
  · exact hnd Nat.prime_two hqodd (hqp.dvd_of_dvd_pow (show q ∣ 2^2 from hdiv))
  · have h := hqp.dvd_mul.mp (show q ∣ 2 * 3 from hdiv)
    exact h.elim (hnd Nat.prime_two hqodd) (hnd Nat.prime_three hq3)
  · exact hnd Nat.prime_two hqodd (hqp.dvd_of_dvd_pow (show q ∣ 2^3 from hdiv))
  · have h := hqp.dvd_mul.mp (show q ∣ 2 * 7 from hdiv)
    exact h.elim (hnd Nat.prime_two hqodd) (hnd (by decide) hq7)


end Erdos1052H28
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R4

/-- Uniform direct repeated-prime supply bound at exact simple support five. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    S.card = 5 → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

/-- Uniform direct repeated-prime supply bound at simple support at least six. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ S.card → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro n hn
  dsimp only
  intro hS q hq hsource
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change 4 ≤ S.card at hS
  by_cases hfour : S.card = 4
  · obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    have hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
      exact hsum
    exact (Erdos1052H28.four_simple_no_repeated_donor hpos.ne' hbal hfour hq hsource).elim
  · by_cases hfive : S.card = 5
    · exact (h₁ n hn hfive q hq hsource).trans (le_max_left _ _)
    · have hlarge : 6 ≤ S.card := by omega
      exact (h₂ n hn hlarge q hq hsource).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R4
