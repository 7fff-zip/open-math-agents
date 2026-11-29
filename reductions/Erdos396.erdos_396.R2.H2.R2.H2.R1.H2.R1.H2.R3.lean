import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
For a shifted term `x = M * (t + 1) - 1 - i`, a prime `p > 2 * i` dividing `x`
can give a carry at position two or higher exactly when `x / p` has a base-`p`
digit at least `p / 2` (with the threshold rounded up). In particular, `2 * x`
then bounds `p ^ 2`. The two estimates concern different restrictions. The first
counts windows without a prime above that square-root threshold. The second
retains a positive fraction of such windows using only tests at smaller primes.
-/

-- uses note #274670

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3

open Finset

/-- Positive lower bounds along arbitrarily large prefixes for windows whose
shifted terms have no prime factor above both `B` and the square-root threshold. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ D B₀ : ℕ, 0 < D ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
      T ≤ D * ((range T).filter fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → B < p → p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)).card

/-- Within a positive-density family passing the square-root test, retain a
positive fraction on which each remaining prime divisor has a high cofactor digit. -/
def H2 : Prop := by
  classical
  exact ∀ k D : ℕ, 0 < D → ∃ C B₀ : ℕ, 0 < C ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let G := (range T).filter fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → B < p → p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
      T ≤ D * G.card → ∃ V ⊆ G, G.card ≤ C * V.card ∧
        ∀ t ∈ V, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          let x := M * (t + 1) - 1 - i
          p ∣ x → p ^ 2 ≤ 2 * x → ∃ a : ℕ, p ≤ 2 * (x / p ^ (a + 1) % p)

lemma cofactor_digit_iff {p q : ℕ} :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)) ↔
      ∃ a : ℕ, p ≤ 2 * (q / p ^ a % p) := by
  constructor
  · rintro ⟨j, hj, hcarry⟩
    by_contra! hlow
    have low_prefix (a : ℕ) : 2 * (q % p ^ a) < p ^ a := by
      induction a with
      | zero => simp [Nat.mod_one]
      | succ a ih =>
        rw [Nat.mod_pow_succ, pow_succ]
        calc
          2 * (q % p ^ a + p ^ a * (q / p ^ a % p)) =
              2 * (q % p ^ a) + p ^ a * (2 * (q / p ^ a % p)) := by ring
          _ < p ^ a + p ^ a * (2 * (q / p ^ a % p)) := Nat.add_lt_add_right ih _
          _ = p ^ a * (2 * (q / p ^ a % p) + 1) := by ring
          _ ≤ p ^ a * p := Nat.mul_le_mul_left _ (hlow a)
    exact (Nat.not_lt_of_ge hcarry) (low_prefix j)
  · rintro ⟨a, hdigit⟩
    refine ⟨a + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    calc
      p ^ a * p ≤ p ^ a * (2 * (q / p ^ a % p)) := Nat.mul_le_mul_left _ hdigit
      _ = 2 * (p ^ a * (q / p ^ a % p)) := by ring
      _ ≤ 2 * (q % p ^ a + p ^ a * (q / p ^ a % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

lemma shifted_carry_iff {p x i : ℕ} (hi : 2 * i < p) :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ (j + 1) ≤ 2 * (p * (x / p % p ^ j) + i)) ↔
      ∃ a : ℕ, p ≤ 2 * (x / p ^ (a + 1) % p) := by
  have strip (j : ℕ) : (p ^ (j + 1) ≤ 2 * (p * (x / p % p ^ j) + i)) ↔
      p ^ j ≤ 2 * (x / p % p ^ j) := by
    rw [pow_succ]
    constructor
    · intro h
      by_contra! hlt
      have gap := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
      nlinarith only [h, hi, gap]
    · intro h
      have hmul := Nat.mul_le_mul_left p h
      nlinarith only [hmul]
  calc
    _ ↔ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (x / p % p ^ j) := by simp only [strip]
    _ ↔ ∃ a : ℕ, p ≤ 2 * ((x / p) / p ^ a % p) := cofactor_digit_iff
    _ ↔ _ := by simp only [Nat.div_div_eq_div_mul, pow_succ, mul_comm p]

lemma cost_lt_of_large_prefix {k B M T P : ℕ} (hP : 0 < P)
    (hB : 4 * (k + 1) * P ≤ B)
    (hT₁ : 4 * (k + 1) * P ≤ T)
    (hT₂ : (4 * (k + 1) * P) ^ 2 * M ≤ T) :
    P * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T := by
  let d := 4 * (k + 1) * P
  have hd : 0 < d := by dsimp [d]; positivity
  have hdiv : d * (T / B) ≤ T := by
    calc
      d * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right _ hB
      _ ≤ T := Nat.mul_div_le T B
  have hsqrt : d * Nat.sqrt (M * T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      (d * Nat.sqrt (M * T)) ^ 2 = d ^ 2 * (Nat.sqrt (M * T)) ^ 2 := by ring
      _ ≤ d ^ 2 * (M * T) := Nat.mul_le_mul_left _ (by simpa only [pow_two] using Nat.sqrt_le (M * T))
      _ = (d ^ 2 * M) * T := by ring
      _ ≤ T ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right T hT₂
  have hsize : d * (T / B + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have heq : d * (T / B + Nat.sqrt (M * T) + 1) =
      4 * (P * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))) := by dsimp [d]; ring
  rw [heq] at hsize
  have hT : 0 < T := hd.trans_le hT₁
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨D, B₁, hD, hfirst⟩ := h1 k
  obtain ⟨C, B₂, hC, hsecond⟩ := h2 k D hD
  let P := D * C
  have hP : 0 < P := Nat.mul_pos hD hC
  let d := 4 * (k + 1) * P
  let B := max (max B₁ B₂) (max (2 * k + 2) d)
  have hB₁ : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂ : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBk : 2 * k + 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBd : d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, by omega, by omega, ?_⟩
  intro M hM hsmooth
  obtain ⟨T₀, hsecond⟩ := hsecond B hB₂ hBk M hM hsmooth
  obtain ⟨T, hT, hG⟩ := hfirst B hB₁ hBk M hM hsmooth (max T₀ (max d (d ^ 2 * M)))
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have hTd : d ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTq : d ^ 2 * M ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  obtain ⟨V, hV, hcount, hdigit⟩ := hsecond T hT₀ hG
  have hcovered : T ≤ P * V.card := by
    exact hG.trans (by simpa only [P, Nat.mul_assoc] using Nat.mul_le_mul_left D hcount)
  have hVr : V ⊆ range T := hV.trans (filter_subset _ _)
  let E := range T \ V
  have hE : E ⊆ range T := sdiff_subset
  have hcard : E.card + V.card = T := by
    simpa only [E, card_range] using card_sdiff_add_card_eq_card hVr
  have hcost := (cost_lt_of_large_prefix hP hBd hTd hTq).trans_le hcovered
  have hcost' : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < V.card :=
    (Nat.mul_lt_mul_left hP).mp hcost
  refine ⟨T, E, hE, by omega, ?_⟩
  intro t ht htE p hp hpB i hi hdvd
  have htV : t ∈ V := by
    by_contra hnV
    exact htE (mem_sdiff.mpr ⟨mem_range.mpr ht, hnV⟩)
  have hsq := (mem_filter.mp (hV htV)).2 i hi p hp hpB hdvd
  have hi2 : 2 * i < p := by omega
  exact Or.inr ((shifted_carry_iff hi2).mpr (hdigit t htV i hi p hp hpB hdvd hsq))

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3
