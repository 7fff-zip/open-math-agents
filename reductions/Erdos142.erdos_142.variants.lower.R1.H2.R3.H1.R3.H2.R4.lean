import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Quadratic Discharge and Finite-Field Multiplicative Unit-Step Normalization (`k ≥ 5`)

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H2` (stretched-exponential upper
bound for `k`-AP-free subsets `A ⊆ ZMod p` for all `k ≥ 5` and primes `p`) via finite-field
multiplicative automorphisms and unit-step consecutive-run obstructions — completely orthogonal to
integer lifting (`R3.H2.R1`), Gowers `U^{k-1}` local polynomial phases (`R3.H2.R2`), and ternary
window sampling (`R3.H2.R3`):

1. **Unconditional bounded-prime (`p ≤ k`) and sub-quadratic (`A.card ^ 2 ≤ 4 * p`) discharge
   (`exp_one_le_three`, `sub_quadratic_prime_bound`)**:
   Eliminates all primes `p ≤ k` and all subsets `A ⊆ ZMod p` satisfying `A.card ^ 2 ≤ 4 * p`
   unconditionally for every `0 < ε ≤ 1` and `0 < c ≤ 1 / 2`.
2. **Finite-field multiplicative unit-step normalization (`dilate_card_eq`, `dilate_apk_free`,
   `dilate_unit_fiber_card`, `dilate_joint_sum_eq`, `unit_fiber_no_k_pred_run`)**:
   Given a popular nonzero step `d₁ ≠ 0` from `H1`, scaling `B = A.image (fun x => d₁⁻¹ * x)`
   preserves cardinality and `k`-AP-freeness while mapping `d₁` to `1 : ZMod p`, forcing:
   - `B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card`,
   - no `(k - 1)`-term consecutive run `y, y + 1, ..., y + (k - 2)` inside the unit-step fiber
     `B.filter (fun z => z + 1 ∈ B)`, and
   - `(B.card * (B.card - 1)) ^ 2 ≤ p * B.card * ∑ h, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4

open Finset Real
open scoped Classical

/-- Unconditional nonzero popular-step and second-difference Cauchy-Schwarz theorem in `ZMod p`:
every subset `A ⊆ ZMod p` (`5 ≤ p`, `2 ≤ A.card`) admits `d₁ ≠ 0` achieving both
`A.card * (A.card - 1) ≤ p * |A ∩ (A - d₁)|` and
`(A.card * (A.card - 1)) ^ 2 ≤ p * A.card * ∑ h, |A ∩ (A - d₁) ∩ (A - h)|`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ A : Finset (ZMod p), 2 ≤ A.card →
    ∃ d₁ : ZMod p, d₁ ≠ 0 ∧
      A.card * (A.card - 1) ≤ p * (A.filter (fun x => x + d₁ ∈ A)).card ∧
      (A.card * (A.card - 1)) ^ 2 ≤
        p * A.card * ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)).card

/-- Super-quadratic (`4 * p < B.card ^ 2`, `k < p`) stretched-exponential bound for unit-step
normalized `k`-AP-free subsets `B ⊆ ZMod p` (`k ≥ 5`) whose consecutive-pair fiber `y + 1 ∈ B`
has density `≥ α ^ 2`, no `(k - 1)`-term consecutive run, and high second-difference collisions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ B : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B) →
      4 * p < B.card ^ 2 →
      B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card →
      (∀ y : ZMod p, ¬ ∀ i : ℕ, i < k - 1 → y + (i : ZMod p) ∈ B.filter (fun z => z + 1 ∈ B)) →
      (B.card * (B.card - 1)) ^ 2 ≤
        p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
      (B.card : ℝ) ≤ C₀ * (p : ℝ) * Real.exp (-c₀ * Real.log (p : ℝ) ^ ε)

/-- Elementary bound `Real.exp 1 ≤ 3` via `5 / 6 ≤ exp (-1 / 6)` and `(6 / 5) ^ 6 < 3`. -/
lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have hprod : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp6_pos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by nlinarith
  have hpow : Real.exp (1 / 6 : ℝ) ^ (6 : ℕ) ≤ (6 / 5 : ℝ) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hexp6_pos.le h2 6
  have hexp1_eq : Real.exp (1 / 6 : ℝ) ^ (6 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp1_eq] at hpow
  linarith [show (6 / 5 : ℝ) ^ (6 : ℕ) ≤ 3 by norm_num]

/-- Unconditional sub-quadratic bound for primes `5 ≤ p`: whenever `A.card ^ 2 ≤ 4 * p`, any
`0 < ε ≤ 1` and `c ≤ 1 / 2` satisfy `(A.card : ℝ) ≤ 2 * p * exp (-c * (log p) ^ ε)`. -/
lemma sub_quadratic_prime_bound {p : ℕ} {A : Finset (ZMod p)} {c ε : ℝ}
    (hp5 : 5 ≤ p) (hε1 : ε ≤ 1) (hc : c ≤ 1 / 2) (hsub : A.card ^ 2 ≤ 4 * p) :
    (A.card : ℝ) ≤ 2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have he_le_p : Real.exp 1 ≤ (p : ℝ) := by
    have h1 := exp_one_le_three
    have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hlog_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1) he_le_p
    rwa [Real.log_exp] at this
  have hrpow_le_log : Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hε1
    rwa [Real.rpow_one] at h
  have h2c_le : 2 * c * Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) := by
    by_cases hc0 : 0 ≤ c
    · calc
        2 * c * Real.log (p : ℝ) ^ ε ≤ 2 * c * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le_log (by linarith)
        _ ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = Real.log (p : ℝ) := one_mul _
    · have hc_neg : c < 0 := lt_of_not_ge hc0
      have hneg : 2 * c * Real.log (p : ℝ) ^ ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith) ε)
      linarith
  have hone_le_prod : (1 : ℝ) ≤ (p : ℝ) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε) := by
    calc
      (1 : ℝ) ≤ Real.exp (Real.log (p : ℝ) + (-2 * c * Real.log (p : ℝ) ^ ε)) :=
        Real.one_le_exp (by linarith)
      _ = Real.exp (Real.log (p : ℝ)) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε) :=
        Real.exp_add _ _
      _ = (p : ℝ) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε) := by rw [Real.exp_log hp_pos]
  have hsub_real : (A.card : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hsub
  have hsq_le :
      (A.card : ℝ) ^ 2 ≤ (2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) ^ 2 := by
    have hrhs_eq :
        (2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) ^ 2 =
          (4 * (p : ℝ)) * ((p : ℝ) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε)) := by
      have hexp_sq :
          Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ 2 = Real.exp (-2 * c * Real.log (p : ℝ) ^ ε) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        (2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) ^ 2
            = 4 * (p : ℝ) ^ 2 * Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ 2 := by ring
        _ = 4 * (p : ℝ) ^ 2 * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε) := by rw [hexp_sq]
        _ = (4 * (p : ℝ)) * ((p : ℝ) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε)) := by ring
    rw [hrhs_eq]
    calc
      (A.card : ℝ) ^ 2 ≤ (4 * (p : ℝ)) * 1 := by linarith
      _ ≤ (4 * (p : ℝ)) * ((p : ℝ) * Real.exp (-2 * c * Real.log (p : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hone_le_prod (by positivity)
  have hrhs_nonneg : 0 ≤ 2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by positivity
  have hlhs_nonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Multiplicative dilation by `u ≠ 0` in `ZMod p` preserves `Finset.card`. -/
lemma dilate_card_eq {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) :
    (A.image (fun x => u * x)).card = A.card :=
  Finset.card_image_of_injective A (mul_right_injective₀ hu)

/-- Multiplicative dilation by `u ≠ 0` in `ZMod p` preserves `k`-AP-freeness. -/
lemma dilate_apk_free {k p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {u : ZMod p} (hu : u ≠ 0)
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A.image (fun x => u * x) := by
  rintro ⟨a, d, hd, hmem⟩
  apply hfree
  refine ⟨u⁻¹ * a, u⁻¹ * d, mul_ne_zero (inv_ne_zero hu) hd, fun i hi => ?_⟩
  obtain ⟨x, hxA, hux⟩ := Finset.mem_image.mp (hmem i hi)
  have hcalc : u * (u⁻¹ * a + (i : ZMod p) * (u⁻¹ * d)) = a + (i : ZMod p) * d := by
    calc
      u * (u⁻¹ * a + (i : ZMod p) * (u⁻¹ * d))
          = (u * u⁻¹) * a + (i : ZMod p) * ((u * u⁻¹) * d) := by ring
      _ = 1 * a + (i : ZMod p) * (1 * d) := by rw [mul_inv_cancel₀ hu]
      _ = a + (i : ZMod p) * d := by ring
  have hxeq : u⁻¹ * a + (i : ZMod p) * (u⁻¹ * d) = x :=
    mul_right_injective₀ hu (hcalc.trans hux.symm)
  rwa [hxeq]

/-- Dilation by `d₁⁻¹` maps `A.filter (fun x => x + d₁ ∈ A)` bijectively onto the unit-step fiber
`B.filter (fun y => y + 1 ∈ B)` where `B = A.image (fun x => d₁⁻¹ * x)`. -/
lemma dilate_unit_fiber_card {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {d₁ : ZMod p}
    (hd₁ : d₁ ≠ 0) :
    let B := A.image (fun x => d₁⁻¹ * x)
    (B.filter (fun y => y + 1 ∈ B)).card = (A.filter (fun x => x + d₁ ∈ A)).card := by
  dsimp only
  let B := A.image (fun x => d₁⁻¹ * x)
  have hu : d₁⁻¹ ≠ 0 := inv_ne_zero hd₁
  have himg :
      (A.filter (fun x => x + d₁ ∈ A)).image (fun x => d₁⁻¹ * x) =
        B.filter (fun y => y + 1 ∈ B) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, B]
    constructor
    · rintro ⟨x, ⟨hxA, hxdA⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, x + d₁, hxdA, ?_⟩
      calc
        d₁⁻¹ * (x + d₁) = d₁⁻¹ * x + d₁⁻¹ * d₁ := mul_add _ _ _
        _ = d₁⁻¹ * x + 1 := by rw [inv_mul_cancel₀ hd₁]
    · rintro ⟨⟨x, hxA, rfl⟩, z, hzA, hzy⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      have hzeq : z = x + d₁ := by
        apply mul_right_injective₀ hu
        calc
          d₁⁻¹ * z = d₁⁻¹ * x + 1 := hzy
          _ = d₁⁻¹ * x + d₁⁻¹ * d₁ := by rw [inv_mul_cancel₀ hd₁]
          _ = d₁⁻¹ * (x + d₁) := (mul_add _ _ _).symm
      rwa [← hzeq]
  rw [← himg]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hu)

/-- Dilation by `d₁⁻¹` preserves total joint-fiber second-difference collision counts across `h : ZMod p`. -/
lemma dilate_joint_sum_eq {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {d₁ : ZMod p}
    (hd₁ : d₁ ≠ 0) :
    let B := A.image (fun x => d₁⁻¹ * x)
    ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card =
      ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)).card := by
  dsimp only
  let B := A.image (fun x => d₁⁻¹ * x)
  have hu : d₁⁻¹ ≠ 0 := inv_ne_zero hd₁
  have hbij :
      ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + d₁ * h ∈ A)).card =
        ∑ k : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + k ∈ A)).card :=
    Fintype.sum_equiv (Equiv.mulLeft₀ d₁ hd₁)
      (fun h => (A.filter (fun x => x + d₁ ∈ A ∧ x + d₁ * h ∈ A)).card)
      (fun k => (A.filter (fun x => x + d₁ ∈ A ∧ x + k ∈ A)).card)
      (fun _ => rfl)
  rw [← hbij]
  apply Finset.sum_congr rfl
  intro h _
  have himg :
      (A.filter (fun x => x + d₁ ∈ A ∧ x + d₁ * h ∈ A)).image (fun x => d₁⁻¹ * x) =
        B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, B]
    constructor
    · rintro ⟨x, ⟨hxA, hxdA, hxhA⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, ⟨x + d₁, hxdA, ?_⟩, ⟨x + d₁ * h, hxhA, ?_⟩⟩
      · calc
          d₁⁻¹ * (x + d₁) = d₁⁻¹ * x + d₁⁻¹ * d₁ := mul_add _ _ _
          _ = d₁⁻¹ * x + 1 := by rw [inv_mul_cancel₀ hd₁]
      · calc
          d₁⁻¹ * (x + d₁ * h) = d₁⁻¹ * x + (d₁⁻¹ * d₁) * h := by ring
          _ = d₁⁻¹ * x + 1 * h := by rw [inv_mul_cancel₀ hd₁]
          _ = d₁⁻¹ * x + h := by ring
    · rintro ⟨⟨x, hxA, rfl⟩, ⟨z₁, hz₁A, hz₁eq⟩, ⟨z₂, hz₂A, hz₂eq⟩⟩
      refine ⟨x, ⟨hxA, ?_, ?_⟩, rfl⟩
      · have hz1 : z₁ = x + d₁ := by
          apply mul_right_injective₀ hu
          calc
            d₁⁻¹ * z₁ = d₁⁻¹ * x + 1 := hz₁eq
            _ = d₁⁻¹ * x + d₁⁻¹ * d₁ := by rw [inv_mul_cancel₀ hd₁]
            _ = d₁⁻¹ * (x + d₁) := (mul_add _ _ _).symm
        rwa [← hz1]
      · have hz2 : z₂ = x + d₁ * h := by
          apply mul_right_injective₀ hu
          calc
            d₁⁻¹ * z₂ = d₁⁻¹ * x + h := hz₂eq
            _ = d₁⁻¹ * x + (d₁⁻¹ * d₁) * h := by rw [inv_mul_cancel₀ hd₁, one_mul]
            _ = d₁⁻¹ * (x + d₁ * h) := by ring
        rwa [← hz2]
  rw [← himg]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hu)

/-- In a `k`-AP-free subset `B ⊆ ZMod p` (`5 ≤ k`, `5 ≤ p`), the unit-step fiber
`B.filter (fun z => z + 1 ∈ B)` contains no `(k - 1)`-term consecutive run. -/
lemma unit_fiber_no_k_pred_run {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (hp5 : 5 ≤ p)
    {B : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B) :
    ∀ y : ZMod p, ¬ ∀ i : ℕ, i < k - 1 → y + (i : ZMod p) ∈ B.filter (fun z => z + 1 ∈ B) := by
  intro y hall
  apply hfree
  have hone_ne : (1 : ZMod p) ≠ 0 := by
    haveI : NeZero p := ⟨by omega⟩
    intro h10
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h10)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨y, 1, hone_ne, fun i hi => ?_⟩
  rw [mul_one]
  by_cases hik : i < k - 1
  · exact (Finset.mem_filter.mp (hall i hik)).1
  · have hieq : i = k - 1 := by omega
    subst hieq
    have hprev := (Finset.mem_filter.mp (hall (k - 2) (by omega))).2
    have hstep : y + ((k - 2 : ℕ) : ZMod p) + 1 = y + ((k - 1 : ℕ) : ZMod p) := by
      have hk2 : (k - 1 : ℕ) = (k - 2) + 1 := by omega
      rw [hk2]
      push_cast
      ring
    rwa [hstep] at hprev

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H2 := by
  intro hpop hsuper k hk
  obtain ⟨C₀, c₀, ε, hC₀, hc₀, hε0, hε1, hbound⟩ := hsuper k hk
  let c : ℝ := min (1 / 2 : ℝ) c₀
  have hc_pos : 0 < c := lt_min (by norm_num) hc₀
  let C_small : ℝ := Real.exp (c * Real.log (k : ℝ) ^ ε)
  let C : ℝ := max (max 2 C_small) C₀
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by norm_num) ((le_max_left (2 : ℝ) C_small).trans (le_max_left _ C₀))
  refine ⟨C, c, ε, hC_pos, hc_pos, hε0, ?_⟩
  intro p hp A hfree
  have : Fact p.Prime := ⟨hp⟩
  have hA_le_p : A.card ≤ p := by
    simpa [ZMod.card] using A.card_le_univ
  by_cases hpk : p ≤ k
  · -- Bounded primes p ≤ k discharged unconditionally
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hpk)
    have hrpow_le : Real.log (p : ℝ) ^ ε ≤ Real.log (k : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog_nonneg hlog_le hε0.le
    have hexp_prod : (1 : ℝ) ≤ C_small * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
      dsimp [C_small]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hc_pos])
    have hCs_le : C_small ≤ C := (le_max_right (2 : ℝ) C_small).trans (le_max_left _ C₀)
    have hA_le_pR : (A.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hA_le_p
    calc
      (A.card : ℝ) ≤ (p : ℝ) * 1 := by linarith
      _ ≤ (p : ℝ) * (C_small * Real.exp (-c * Real.log (p : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hexp_prod hp_pos.le
      _ = C_small * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring
      _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs_le hp_pos.le) (Real.exp_pos _).le
  · have hpk_gt : k < p := Nat.lt_of_not_le hpk
    have hp5_ge : 5 ≤ p := by omega
    by_cases hquad : A.card ^ 2 ≤ 4 * p
    · -- Sub-quadratic regime A.card ^ 2 ≤ 4 * p discharged unconditionally
      have hsub := sub_quadratic_prime_bound hp5_ge hε1 (min_le_left (1 / 2 : ℝ) c₀) hquad
      have h2_le_C : (2 : ℝ) ≤ C := (le_max_left (2 : ℝ) C_small).trans (le_max_left _ C₀)
      calc
        (A.card : ℝ) ≤ 2 * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hsub
        _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_C (Nat.cast_nonneg p)) (Real.exp_pos _).le
    · -- Super-quadratic regime: normalize popular step d₁ ≠ 0 to unit step 1 via d₁⁻¹
      have hquad_gt : 4 * p < A.card ^ 2 := Nat.lt_of_not_le hquad
      have hA_ge2 : 2 ≤ A.card := by
        by_contra! hlt
        interval_cases A.card <;> omega
      obtain ⟨d₁, hd₁_ne, hpop1, hcs1⟩ := hpop p hp5_ge A hA_ge2
      let u : ZMod p := d₁⁻¹
      have hu_ne : u ≠ 0 := inv_ne_zero hd₁_ne
      let B : Finset (ZMod p) := A.image (fun x => u * x)
      have hB_card : B.card = A.card := dilate_card_eq A hu_ne
      have hB_free := dilate_apk_free hu_ne hfree
      have hB_unit : B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card := by
        rw [hB_card, dilate_unit_fiber_card A hd₁_ne]
        exact hpop1
      have hB_run := unit_fiber_no_k_pred_run hk hp5_ge hB_free
      have hB_cs :
          (B.card * (B.card - 1)) ^ 2 ≤
            p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card := by
        rw [hB_card, dilate_joint_sum_eq A hd₁_ne]
        exact hcs1
      have hB_quad : 4 * p < B.card ^ 2 := by rwa [hB_card]
      have hsup_B := hbound p hpk_gt B hB_free hB_quad hB_unit hB_run hB_cs
      rw [hB_card] at hsup_B
      have hc_le_c₀ : c ≤ c₀ := min_le_right (1 / 2 : ℝ) c₀
      have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hrpow_nonneg : 0 ≤ Real.log (p : ℝ) ^ ε := Real.rpow_nonneg hlog_nonneg ε
      have hexp_mono : Real.exp (-c₀ * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hC₀_le_C : C₀ ≤ C := le_max_right (max 2 C_small) C₀
      calc
        (A.card : ℝ) ≤ C₀ * (p : ℝ) * Real.exp (-c₀ * Real.log (p : ℝ) ^ ε) := hsup_B
        _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
          have h1 : C₀ * (p : ℝ) ≤ C * (p : ℝ) :=
            mul_le_mul_of_nonneg_right hC₀_le_C (Nat.cast_nonneg p)
          exact mul_le_mul h1 hexp_mono (Real.exp_pos _).le (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4
