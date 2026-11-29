import OMAStatements.S_mo_344361
import Mathlib

/-!
Proof by clearing denominators. Write `O s = ∏_{k<s} (1 - q^(2k+1))`,
`E s n = ∏_{k=s+1}^{n} (1 - q^(2k))` and `W z n = Σ_{s<n} z^s O s E s n`. Then
`W z (n+1) = (1 - q^(2n+2)) (W z n + z^n O n)`, and by induction on `n`
`(1 - z) W z n - (1 - q z) W (q² z) n = z^n O n (q^(2n) - 1)`.
Taking `z = q^(2n+1)` gives a recursion for `U n = W (q^(2n+1)) n` which, again by induction,
yields `U n = O n · Σ_{s=1}^{2n} q^(s(s-1)/2)`. Since the left-hand side of the identity is
`U n / O n`, the identity follows.
-/

open Finset

namespace OMA.MO344361Proof

variable {R : Type*} [CommRing R]

/-- `O q s = ∏_{k<s} (1 - q^(2k+1))`. -/
def O (q : R) (s : ℕ) : R := ∏ k ∈ range s, (1 - q ^ (2 * k + 1))

/-- `E q s n = ∏_{k=s+1}^{n} (1 - q^(2k))`. -/
def E (q : R) (s n : ℕ) : R := ∏ k ∈ Icc (s + 1) n, (1 - q ^ (2 * k))

/-- `W q z n = Σ_{s<n} z^s O s E s n`. -/
def W (q z : R) (n : ℕ) : R := ∑ s ∈ range n, z ^ s * O q s * E q s n

/-- The right-hand side `Σ_{s=1}^{2n} q^(s(s-1)/2)`. -/
def Rs (q : R) (n : ℕ) : R := ∑ s ∈ Icc 1 (2 * n), q ^ (s * (s - 1) / 2)

theorem O_succ (q : R) (n : ℕ) : O q (n + 1) = O q n * (1 - q ^ (2 * n + 1)) := by
  unfold O
  rw [prod_range_succ]

theorem E_succ (q : R) {s n : ℕ} (h : s ≤ n) :
    E q s (n + 1) = E q s n * (1 - q ^ (2 * (n + 1))) := by
  unfold E
  rw [prod_Icc_succ_top (by omega)]

theorem E_self (q : R) (n : ℕ) : E q n n = 1 := by
  unfold E
  rw [Icc_eq_empty_of_lt (by omega), prod_empty]

theorem W_succ (q z : R) (n : ℕ) :
    W q z (n + 1) = (1 - q ^ (2 * (n + 1))) * (W q z n + z ^ n * O q n) := by
  unfold W
  have h1 : ∀ s ∈ range n, z ^ s * O q s * E q s (n + 1) =
      (1 - q ^ (2 * (n + 1))) * (z ^ s * O q s * E q s n) := by
    intro s hs
    rw [E_succ q (by simp at hs; omega)]
    ring
  rw [sum_range_succ, sum_congr rfl h1, ← mul_sum, E_succ q le_rfl, E_self]
  ring

theorem FE (q z : R) (n : ℕ) :
    (1 - z) * W q z n - (1 - q * z) * W q (q ^ 2 * z) n = z ^ n * O q n * (q ^ (2 * n) - 1) := by
  induction n with
  | zero => simp [W, O]
  | succ n ih =>
    rw [W_succ, W_succ, O_succ]
    linear_combination (1 - q ^ (2 * (n + 1))) * ih

theorem Rs_succ (q : R) (n : ℕ) :
    Rs q (n + 1) = Rs q n + q ^ (n * (2 * n + 1)) + q ^ (n * (2 * n + 1)) * q ^ (2 * n + 1) := by
  unfold Rs
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_Icc_succ_top (by omega),
    sum_Icc_succ_top (by omega)]
  have e1 : (2 * n + 1) * (2 * n + 1 - 1) / 2 = n * (2 * n + 1) := by
    rw [show 2 * n + 1 - 1 = 2 * n by omega,
      show (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have e2 : (2 * n + 1 + 1) * (2 * n + 1 + 1 - 1) / 2 = n * (2 * n + 1) + (2 * n + 1) := by
    rw [show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega,
      show (2 * n + 1 + 1) * (2 * n + 1) = 2 * (n * (2 * n + 1) + (2 * n + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1, e2, pow_add]

theorem U_eq (q : R) (n : ℕ) : W q (q ^ (2 * n + 1)) n = O q n * Rs q n := by
  induction n with
  | zero => simp [W, Rs]
  | succ n ih =>
    rw [W_succ, O_succ, Rs_succ]
    have hfe := FE q (q ^ (2 * n + 1)) n
    have hz : q ^ 2 * q ^ (2 * n + 1) = q ^ (2 * (n + 1) + 1) := by ring
    have ht1 : (q ^ (2 * n + 1)) ^ n = q ^ (n * (2 * n + 1)) := by
      rw [← pow_mul]
      congr 1
      ring
    have ht2 : (q ^ (2 * (n + 1) + 1)) ^ n = q ^ (n * (2 * n + 1)) * q ^ (2 * n) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hz, ih, ht1] at hfe
    rw [ht2]
    set t := q ^ (n * (2 * n + 1)) with ht
    set w := W q (q ^ (2 * (n + 1) + 1)) n with hw
    linear_combination (-1 : R) * hfe

theorem O_split (q : R) {s n : ℕ} (hs : s ≤ n) :
    O q n = O q s * ∏ k ∈ Icc (s + 1) n, (1 - q ^ (2 * k - 1)) := by
  induction n, hs using Nat.le_induction with
  | base => rw [Icc_eq_empty_of_lt (by omega), prod_empty, mul_one]
  | succ m hsm ih =>
    rw [O_succ, prod_Icc_succ_top (by omega), ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

end OMA.MO344361Proof

open OMA.MO344361Proof in
theorem OMA.solution : type_of% @OMA.S_mo_344361.main := by
  intro q n hq
  have hO : ∀ m ≤ n, O q m ≠ 0 := by
    intro m hm
    unfold O
    rw [prod_ne_zero_iff]
    intro k hk
    have := hq (k + 1) (by simp at hk ⊢; omega)
    rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at this
  have hOn := hO n le_rfl
  have hterm : ∀ s ∈ range n, q ^ (s * (2 * n + 1)) *
      ∏ k ∈ Icc (s + 1) n, (1 - q ^ (2 * k)) / (1 - q ^ (2 * k - 1)) =
      (q ^ (2 * n + 1)) ^ s * O q s * E q s n / O q n := by
    intro s hs
    have hsn : s ≤ n := by simp at hs; omega
    have hOs := hO s hsn
    have hFs : ∏ k ∈ Icc (s + 1) n, (1 - q ^ (2 * k - 1)) ≠ 0 := by
      intro h0
      apply hOn
      rw [O_split q hsn, h0, mul_zero]
    rw [eq_div_iff hOn, O_split q hsn, prod_div_distrib, mul_comm s (2 * n + 1), pow_mul]
    unfold E
    field_simp
  rw [sum_congr rfl hterm, ← sum_div]
  change W q (q ^ (2 * n + 1)) n / O q n = Rs q n
  rw [U_eq, mul_div_cancel_left₀ _ hOn]
