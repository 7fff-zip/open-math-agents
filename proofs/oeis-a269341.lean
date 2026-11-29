import OMAStatements.S_oeis_a269341
import Mathlib

namespace OMA.A269341Proof

open OMA.S_oeis_a269341

/-! ### Part 1: Basic recurrences for `thueMorse` and `negaParity` -/

private lemma thueMorse_zero : thueMorse 0 = false := by decide

private lemma thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  unfold thueMorse
  by_cases hn : n = 0
  · subst hn; decide
  · have hdig : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      simp [Nat.mul_div_cancel_left n (by norm_num : 0 < 2)]
    rw [hdig, List.count_cons]
    simp

private lemma thueMorse_two_mul_add_one (n : ℕ) :
    thueMorse (2 * n + 1) = !(thueMorse n) := by
  unfold thueMorse
  have hdig : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2]
  rw [hdig, List.count_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  cases h : ((Nat.digits 2 n).count 1) % 2 with
  | zero =>
    have : (((Nat.digits 2 n).count 1) + 1) % 2 = 1 := by omega
    simp [this]
  | succ m =>
    have hm : m = 0 := by
      have := Nat.mod_lt ((Nat.digits 2 n).count 1) (by norm_num : 0 < 2)
      omega
    subst hm
    have : (((Nat.digits 2 n).count 1) + 1) % 2 = 0 := by omega
    simp [this]

private lemma thueMorse_four_mul_add (q : ℕ) :
    thueMorse (4 * q) = thueMorse q ∧
    thueMorse (4 * q + 1) = !(thueMorse q) ∧
    thueMorse (4 * q + 2) = !(thueMorse q) ∧
    thueMorse (4 * q + 3) = thueMorse q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 4 * q = 2 * (2 * q) by omega, thueMorse_two_mul, thueMorse_two_mul]
  · rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, thueMorse_two_mul_add_one, thueMorse_two_mul]
  · rw [show 4 * q + 2 = 2 * (2 * q + 1) by omega, thueMorse_two_mul, thueMorse_two_mul_add_one]
  · rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by omega, thueMorse_two_mul_add_one,
      thueMorse_two_mul_add_one, Bool.not_not]

private lemma thueMorse_pow_four_add (r q v : ℕ) (hv : v < 4 ^ r) :
    thueMorse (q * 4 ^ r + v) = xor (thueMorse q) (thueMorse v) := by
  induction r generalizing q v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp [thueMorse_zero]
  | succ r ih =>
    have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    have hv4 : v / 4 < 4 ^ r := by rw [h4] at hv; omega
    have hqeq : q * 4 ^ (r + 1) + v = 4 * (q * 4 ^ r + v / 4) + v % 4 := by
      have hv' : v = 4 * (v / 4) + v % 4 := by omega
      rw [h4]; linarith
    have hveq : v = 4 * (v / 4) + v % 4 := by omega
    have hmod : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rw [hqeq]
    conv_rhs => rw [hveq]
    have hih := ih q (v / 4) hv4
    rcases hmod with h | h | h | h <;> rw [h]
    · simp only [add_zero, (thueMorse_four_mul_add _).1, hih]
    · rw [(thueMorse_four_mul_add _).2.1, (thueMorse_four_mul_add _).2.1, hih]
      cases thueMorse q <;> cases thueMorse (v / 4) <;> rfl
    · rw [(thueMorse_four_mul_add _).2.2.1, (thueMorse_four_mul_add _).2.2.1, hih]
      cases thueMorse q <;> cases thueMorse (v / 4) <;> rfl
    · simp only [(thueMorse_four_mul_add _).2.2.2, hih]

private lemma negabinaryDigits_step {z : ℤ} (hz : z ≠ 0) :
    negabinaryDigits z =
      decide (z % 2 ≠ 0) :: negabinaryDigits (-((z - if decide (z % 2 ≠ 0) then 1 else 0) / 2)) := by
  conv_lhs => unfold negabinaryDigits
  rw [if_neg hz]

private lemma negaParity_four_mul_add (q : ℕ) :
    negaParity (4 * q) = negaParity q ∧
    negaParity (4 * q + 1) = !(negaParity q) ∧
    negaParity (4 * q + 2) = !(negaParity (q + 1)) ∧
    negaParity (4 * q + 3) = negaParity (q + 1) := by
  have hcount : ∀ l : List Bool, (((true :: l).count true) % 2 == 1) = !((l.count true) % 2 == 1) := by
    intro l
    rw [List.count_cons]; simp only [beq_self_eq_true, ↓reduceIte]
    cases h : (l.count true) % 2 with
    | zero =>
      have : (l.count true + 1) % 2 = 1 := by omega
      simp [this]
    | succ m =>
      have hm : m = 0 := by have := Nat.mod_lt (l.count true) (by norm_num : 0 < 2); omega
      subst hm
      have : (l.count true + 1) % 2 = 0 := by omega
      simp [this]
  have hcount_f : ∀ l : List Bool, (((false :: l).count true) % 2 == 1) = ((l.count true) % 2 == 1) := by
    intro l; rw [List.count_cons]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold negaParity
    by_cases hq : q = 0
    · subst hq; rfl
    · have h1 : ((4 * q : ℕ) : ℤ) ≠ 0 := by omega
      rw [negabinaryDigits_step h1]
      have hm1 : decide (((4 * q : ℕ) : ℤ) % 2 ≠ 0) = false := decide_eq_false (by omega)
      have hq1 : -((((4 * q : ℕ) : ℤ) - if false then 1 else 0) / 2) = -(2 * (q : ℤ)) := by simp; omega
      rw [hm1, hq1, hcount_f]
      have h2 : -(2 * (q : ℤ)) ≠ 0 := by omega
      rw [negabinaryDigits_step h2]
      have hm2 : decide ((-(2 * (q : ℤ))) % 2 ≠ 0) = false := decide_eq_false (by omega)
      have hq2 : -((-(2 * (q : ℤ)) - if false then 1 else 0) / 2) = (q : ℤ) := by simp; omega
      rw [hm2, hq2, hcount_f]
  · unfold negaParity
    have h1 : ((4 * q + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [negabinaryDigits_step h1]
    have hm1 : decide (((4 * q + 1 : ℕ) : ℤ) % 2 ≠ 0) = true := decide_eq_true (by omega)
    have hq1 : -((((4 * q + 1 : ℕ) : ℤ) - if true then 1 else 0) / 2) = -(2 * (q : ℤ)) := by simp; omega
    rw [hm1, hq1, hcount]
    by_cases hq : q = 0
    · subst hq; rfl
    · have h2 : -(2 * (q : ℤ)) ≠ 0 := by omega
      rw [negabinaryDigits_step h2]
      have hm2 : decide ((-(2 * (q : ℤ))) % 2 ≠ 0) = false := decide_eq_false (by omega)
      have hq2 : -((-(2 * (q : ℤ)) - if false then 1 else 0) / 2) = (q : ℤ) := by simp; omega
      rw [hm2, hq2, hcount_f]
  · unfold negaParity
    have h1 : ((4 * q + 2 : ℕ) : ℤ) ≠ 0 := by omega
    rw [negabinaryDigits_step h1]
    have hm1 : decide (((4 * q + 2 : ℕ) : ℤ) % 2 ≠ 0) = false := decide_eq_false (by omega)
    have hq1 : -((((4 * q + 2 : ℕ) : ℤ) - if false then 1 else 0) / 2) = -(2 * (q : ℤ) + 1) := by simp; omega
    rw [hm1, hq1, hcount_f]
    have h2 : -(2 * (q : ℤ) + 1) ≠ 0 := by omega
    rw [negabinaryDigits_step h2]
    have hm2 : decide ((-(2 * (q : ℤ) + 1)) % 2 ≠ 0) = true := decide_eq_true (by omega)
    have hq2 : -((-(2 * (q : ℤ) + 1) - if true then 1 else 0) / 2) = ((q + 1 : ℕ) : ℤ) := by simp; omega
    rw [hm2, hq2, hcount]
  · unfold negaParity
    have h1 : ((4 * q + 3 : ℕ) : ℤ) ≠ 0 := by omega
    rw [negabinaryDigits_step h1]
    have hm1 : decide (((4 * q + 3 : ℕ) : ℤ) % 2 ≠ 0) = true := decide_eq_true (by omega)
    have hq1 : -((((4 * q + 3 : ℕ) : ℤ) - if true then 1 else 0) / 2) = -(2 * (q : ℤ) + 1) := by simp; omega
    rw [hm1, hq1, hcount]
    have h2 : -(2 * (q : ℤ) + 1) ≠ 0 := by omega
    rw [negabinaryDigits_step h2]
    have hm2 : decide ((-(2 * (q : ℤ) + 1)) % 2 ≠ 0) = true := decide_eq_true (by omega)
    have hq2 : -((-(2 * (q : ℤ) + 1) - if true then 1 else 0) / 2) = ((q + 1 : ℕ) : ℤ) := by simp; omega
    rw [hm2, hq2, hcount, Bool.not_not]

/-! ### Part 2: Schroeppel's identity for `negaParity` -/

/-- `M r = (2/3)*(4^r - 1)`: `M 0 = 0`, `M (r + 1) = 4 * M r + 2`. -/
private def M : ℕ → ℕ
  | 0 => 0
  | r + 1 => 4 * M r + 2

private def L (r : ℕ) : ℕ := 2 * M r + 2

private lemma M_formula (r : ℕ) : 3 * M r = 2 * (4 ^ r - 1) := by
  induction r with
  | zero => simp [M]
  | succ r ih =>
    have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    have h2 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    simp only [M]; omega

private lemma M_lt_pow_four (r : ℕ) : M r < 4 ^ r := by
  have := M_formula r
  have : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  omega

private lemma L_succ (r : ℕ) : L (r + 1) = 4 * L r - 2 := by
  unfold L; simp only [M]; omega

private lemma negaParity_zero : negaParity 0 = false := by
  unfold negaParity negabinaryDigits; simp

private lemma negaParity_one : negaParity 1 = true := by
  have h := (negaParity_four_mul_add 0).2.1
  simpa [negaParity_zero] using h

private lemma negaParity_two : negaParity 2 = false := by
  have h := (negaParity_four_mul_add 0).2.2.1
  simpa [negaParity_one] using h

private lemma schroeppel : ∀ r : ℕ,
    (∀ k < L r, negaParity k = xor (r % 2 == 1) (thueMorse (k + M r))) ∧
    negaParity (L r) ≠ xor (r % 2 == 1) (thueMorse (L r + M r)) := by
  intro r
  induction r with
  | zero =>
    constructor
    · intro k hk
      have h : k = 0 ∨ k = 1 := by simp [L, M] at hk; omega
      rcases h with rfl | rfl
      · rw [negaParity_zero]; decide
      · rw [negaParity_one]; decide
    · change negaParity 2 ≠ _
      rw [negaParity_two]; decide
  | succ r ih =>
    obtain ⟨ih_lt, ih_eq⟩ := ih
    have hpar : ((r + 1) % 2 == 1) = !((r % 2) == 1) := by
      cases h : r % 2 with
      | zero =>
        have : (r + 1) % 2 = 1 := by omega
        simp [this]
      | succ m =>
        have hm : m = 0 := by have := Nat.mod_lt r (by norm_num : 0 < 2); omega
        subst hm
        have : (r + 1) % 2 = 0 := by omega
        simp [this]
    have hstep : ∀ q d, d < 4 →
        (negaParity (4 * q + d) = xor ((r + 1) % 2 == 1) (thueMorse (4 * q + d + M (r + 1))) ↔
          if d < 2 then negaParity q = xor (r % 2 == 1) (thueMorse (q + M r))
          else negaParity (q + 1) = xor (r % 2 == 1) (thueMorse (q + 1 + M r))) := by
      intro q d hd
      have hM : M (r + 1) = 4 * M r + 2 := rfl
      rw [hM, hpar]
      have hne := negaParity_four_mul_add q
      have htm1 := thueMorse_four_mul_add (q + M r)
      have htm2 := thueMorse_four_mul_add (q + 1 + M r)
      have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd' with rfl | rfl | rfl | rfl
      · simp only [add_zero, show (0 : ℕ) < 2 by omega, ↓reduceIte, hne.1,
          show 4 * q + (4 * M r + 2) = 4 * (q + M r) + 2 by omega, htm1.2.2.1]
        cases (r % 2 == 1) <;> cases thueMorse (q + M r) <;> cases negaParity q <;> decide
      · simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, hne.2.1,
          show 4 * q + 1 + (4 * M r + 2) = 4 * (q + M r) + 3 by omega, htm1.2.2.2]
        cases (r % 2 == 1) <;> cases thueMorse (q + M r) <;> cases negaParity q <;> decide
      · simp only [show ¬((2 : ℕ) < 2) by omega, ↓reduceIte, hne.2.2.1,
          show 4 * q + 2 + (4 * M r + 2) = 4 * (q + 1 + M r) by omega, htm2.1]
        cases (r % 2 == 1) <;> cases thueMorse (q + 1 + M r) <;> cases negaParity (q + 1) <;> decide
      · simp only [show ¬((3 : ℕ) < 2) by omega, ↓reduceIte, hne.2.2.2,
          show 4 * q + 3 + (4 * M r + 2) = 4 * (q + 1 + M r) + 1 by omega, htm2.2.1]
        cases (r % 2 == 1) <;> cases thueMorse (q + 1 + M r) <;> cases negaParity (q + 1) <;> decide
    constructor
    · intro k hk
      rw [show k = 4 * (k / 4) + k % 4 by omega]
      rw [hstep (k / 4) (k % 4) (Nat.mod_lt k (by norm_num))]
      have hL := L_succ r
      have hLpos : 2 ≤ L r := by unfold L; omega
      split_ifs with hlt
      · exact ih_lt (k / 4) (by omega)
      · exact ih_lt (k / 4 + 1) (by omega)
    · have hL := L_succ r
      have hLpos : 2 ≤ L r := by unfold L; omega
      have hLeq : L (r + 1) = 4 * (L r - 1) + 2 := by omega
      rw [hLeq]
      intro hcontra
      rw [hstep (L r - 1) 2 (by norm_num)] at hcontra
      simp only [show ¬((2 : ℕ) < 2) by omega, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ L r)]
        at hcontra
      exact ih_eq hcontra

/-! ### Part 3: Thue-Morse overlap congruence lemma -/

private lemma thueMorse_not_three_eq (a : ℕ) :
    ¬ (thueMorse a = thueMorse (a + 1) ∧ thueMorse (a + 1) = thueMorse (a + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, thueMorse_two_mul, thueMorse_two_mul_add_one] at h1
    cases h : thueMorse k <;> simp [h] at h1
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h2
    cases h : thueMorse (k + 1) <;> simp [h] at h2

private lemma tm_parity_eq {x y : ℕ} {c : Bool}
    (h : ∀ k < 4, thueMorse (x + k) = xor c (thueMorse (y + k))) :
    x % 2 = y % 2 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  by_contra hne
  have hcases : (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by omega
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · set a := x / 2; set b := y / 2
    have hxe : x = 2 * a + 1 := by omega
    have hye : y = 2 * b := by omega
    rw [hxe, hye] at h0 h1 h2 h3
    simp only [add_zero] at h0
    rw [thueMorse_two_mul_add_one, thueMorse_two_mul] at h0
    rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, thueMorse_two_mul, thueMorse_two_mul_add_one] at h1
    rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by omega, show 2 * b + 2 = 2 * (b + 1) by omega,
      thueMorse_two_mul_add_one, thueMorse_two_mul] at h2
    rw [show 2 * a + 1 + 3 = 2 * (a + 2) by omega, show 2 * b + 3 = 2 * (b + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h3
    have ha1 : thueMorse a = thueMorse (a + 1) := by
      cases hc : c <;> cases ha : thueMorse a <;> cases hb : thueMorse b <;> simp_all
    have ha2 : thueMorse (a + 1) = thueMorse (a + 2) := by
      cases hc : c <;> cases ha : thueMorse (a + 1) <;> cases hb : thueMorse (b + 1) <;> simp_all
    exact thueMorse_not_three_eq a ⟨ha1, ha2⟩
  · set a := y / 2; set b := x / 2
    have hxe : x = 2 * b := by omega
    have hye : y = 2 * a + 1 := by omega
    rw [hxe, hye] at h0 h1 h2 h3
    simp only [add_zero] at h0
    rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at h0
    rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, thueMorse_two_mul_add_one, thueMorse_two_mul] at h1
    rw [show 2 * b + 2 = 2 * (b + 1) by omega, show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h2
    rw [show 2 * b + 3 = 2 * (b + 1) + 1 by omega, show 2 * a + 1 + 3 = 2 * (a + 2) by omega,
      thueMorse_two_mul_add_one, thueMorse_two_mul] at h3
    have ha1 : thueMorse a = thueMorse (a + 1) := by
      cases hc : c <;> cases ha : thueMorse a <;> cases hb : thueMorse b <;> simp_all
    have ha2 : thueMorse (a + 1) = thueMorse (a + 2) := by
      cases hc : c <;> cases ha : thueMorse (a + 1) <;> cases hb : thueMorse (b + 1) <;> simp_all
    exact thueMorse_not_three_eq a ⟨ha1, ha2⟩

private lemma tm_step_even {x y N : ℕ} {c : Bool} (hy : y % 2 = 0) (hN : 4 ≤ N)
    (h : ∀ k < N, thueMorse (x + k) = xor c (thueMorse (y + k))) :
    x % 2 = 0 ∧ ∀ j < (N + 1) / 2, thueMorse (x / 2 + j) = xor c (thueMorse (y / 2 + j)) := by
  have hpar := tm_parity_eq (fun k hk => h k (by omega))
  have hx : x % 2 = 0 := by omega
  refine ⟨hx, fun j hj => ?_⟩
  have h2j := h (2 * j) (by omega)
  rw [show x + 2 * j = 2 * (x / 2 + j) by omega,
    show y + 2 * j = 2 * (y / 2 + j) by omega,
    thueMorse_two_mul, thueMorse_two_mul] at h2j
  exact h2j

private lemma tm_step_odd {x y N : ℕ} {c : Bool} (hy : y % 2 = 1) (hN : 4 ≤ N)
    (h : ∀ k < N, thueMorse (x + k) = xor c (thueMorse (y + k))) :
    x % 2 = 1 ∧ ∀ j < N / 2 + 1, thueMorse (x / 2 + j) = xor c (thueMorse (y / 2 + j)) := by
  have hpar := tm_parity_eq (fun k hk => h k (by omega))
  have hx : x % 2 = 1 := by omega
  refine ⟨hx, fun j hj => ?_⟩
  cases j with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [add_zero] at h0 ⊢
    rw [show x = 2 * (x / 2) + 1 by omega, show y = 2 * (y / 2) + 1 by omega,
      thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at h0
    cases hc : c <;> cases h1 : thueMorse (x / 2) <;> cases h2 : thueMorse (y / 2) <;>
      simp [hc, h1, h2] at h0 ⊢
  | succ j =>
    have h2j := h (2 * j + 1) (by omega)
    rw [show x + (2 * j + 1) = 2 * (x / 2 + (j + 1)) by omega,
      show y + (2 * j + 1) = 2 * (y / 2 + (j + 1)) by omega,
      thueMorse_two_mul, thueMorse_two_mul] at h2j
    exact h2j

/-- Reduction modulo `4^r` when `y = y0 * 4^r + M r`:
if `x` agrees with `y` (up to `xor c`) on `N` terms where `N ≥ (A * 4^r + 5) / 3` and `A ≥ 3`,
then `x % 4^r = M r` and `x / 4^r` agrees with `y0` (up to `xor c`) on `(A + 5) / 3` terms. -/
private lemma tm_mod_pow_four (r A : ℕ) (hA : 4 ≤ A) :
    ∀ x y0 : ℕ, ∀ c : Bool,
      (∀ k < (A * 4 ^ r + 5) / 3,
        thueMorse (x + k) = xor c (thueMorse (y0 * 4 ^ r + M r + k))) →
      x % 4 ^ r = M r ∧
      ∀ j < (A + 5) / 3, thueMorse (x / 4 ^ r + j) = xor c (thueMorse (y0 + j)) := by
  induction r with
  | zero =>
    intro x y0 c h
    refine ⟨Nat.mod_one x, ?_⟩
    simpa [M] using h
  | succ r ih =>
    intro x y0 c h
    set y := y0 * 4 ^ (r + 1) + M (r + 1)
    have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    have hM1 : M (r + 1) = 4 * M r + 2 := rfl
    have hy_eq : y = 4 * (y0 * 4 ^ r + M r) + 2 := by dsimp only [y]; rw [h4, hM1]; ring
    have hpow : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    have hA4 : 16 ≤ A * 4 ^ (r + 1) := by rw [h4]; nlinarith
    have hA4eq : A * 4 ^ (r + 1) = 4 * (A * 4 ^ r) := by rw [h4]; ring
    have hN0 : 4 ≤ (A * 4 ^ (r + 1) + 5) / 3 := by omega
    have hy0 : y % 2 = 0 := by rw [hy_eq]; omega
    obtain ⟨hx0, h1⟩ := tm_step_even hy0 hN0 h
    have hy1_eq : y / 2 = 2 * (y0 * 4 ^ r + M r) + 1 := by rw [hy_eq]; omega
    have hy1 : (y / 2) % 2 = 1 := by rw [hy1_eq]; omega
    have hN1 : 4 ≤ ((A * 4 ^ (r + 1) + 5) / 3 + 1) / 2 := by omega
    obtain ⟨hx1, h2⟩ := tm_step_odd hy1 hN1 h1
    have hdiv_bound : (A * 4 ^ r + 5) / 3 ≤ (((A * 4 ^ (r + 1) + 5) / 3 + 1) / 2) / 2 + 1 := by
      omega
    have hy2 : (y / 2) / 2 = y0 * 4 ^ r + M r := by rw [hy1_eq]; omega
    have h2' : ∀ k < (A * 4 ^ r + 5) / 3,
        thueMorse (x / 4 + k) = xor c (thueMorse (y0 * 4 ^ r + M r + k)) := by
      intro k hk
      have := h2 k (lt_of_lt_of_le hk hdiv_bound)
      rwa [show (x / 2) / 2 = x / 4 by omega, hy2] at this
    obtain ⟨hmod, hquot⟩ := ih (x / 4) y0 c h2'
    refine ⟨?_, ?_⟩
    · have hxr : x = 4 * (x / 4) + 2 := by omega
      have hMr := M_lt_pow_four r
      rw [hxr, h4, hM1]
      have hq : x / 4 = 4 ^ r * ((x / 4) / 4 ^ r) + M r := by
        rw [← hmod]; exact (Nat.div_add_mod (x / 4) (4 ^ r)).symm
      rw [hq]
      have : 4 * (4 ^ r * ((x / 4) / 4 ^ r) + M r) + 2 =
          (4 * 4 ^ r) * ((x / 4) / 4 ^ r) + (4 * M r + 2) := by ring
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · simpa [h4, Nat.div_div_eq_div_mul, mul_comm] using hquot

/-! ### Part 4: Match lengths with an optional complement, at the record positions -/

/-- Length of the initial agreement of `xor c (negaParity k)` with `thueMorse (n + k)`;
`c = true` gives A269340 (`c = false` would give A268865). -/
private noncomputable def G (c : Bool) (n : ℕ) : ℕ :=
  sInf {k : ℕ | xor c (negaParity k) ≠ thueMorse (n + k)}

private lemma a269340_eq : a269340 = G true := by
  funext n
  unfold a269340 G
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  cases negaParity k <;> cases thueMorse (n + k) <;> decide

private lemma xor_xor_self' (c b : Bool) : xor c (xor c b) = b := by
  cases c <;> cases b <;> rfl

private lemma parity_succ (r : ℕ) : ((r + 1) % 2 == 1) = !((r % 2) == 1) := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have h' : (r + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (r + 1) % 2 = 0 := by omega
    simp [h, h']

private lemma G_eq_of_match {c : Bool} {n K : ℕ}
    (hmatch : ∀ k < K, xor c (negaParity k) = thueMorse (n + k))
    (hfail : xor c (negaParity K) ≠ thueMorse (n + K)) :
    G c n = K := by
  unfold G
  apply le_antisymm
  · exact Nat.sInf_le hfail
  · apply le_csInf ⟨K, hfail⟩
    intro k hk
    by_contra hlt
    exact hk (hmatch k (by omega))

private lemma G_even_pos (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) : G c (M r) = L r := by
  obtain ⟨h1, h2⟩ := schroeppel r
  rw [hc] at h1 h2
  apply G_eq_of_match
  · intro k hk
    rw [h1 k hk, xor_xor_self', Nat.add_comm k]
  · intro h
    apply h2
    rw [Nat.add_comm (L r), ← h, xor_xor_self']

private lemma G_odd_pos (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    G c (3 * 4 ^ r + M r) = 3 * 4 ^ r - M r := by
  have hMr := M_lt_pow_four r
  have hM1 : M (r + 1) = 4 * M r + 2 := rfl
  have hKL : 3 * 4 ^ r - M r < L (r + 1) := by
    have hMf := M_formula r
    have h4 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    unfold L; rw [hM1]; omega
  obtain ⟨hsch, _⟩ := schroeppel (r + 1)
  rw [parity_succ, hc] at hsch
  have hM1_eq : M (r + 1) = 2 * 4 ^ r + M r := by
    have hMf := M_formula r
    have hMf1 := M_formula (r + 1)
    have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    have h4p : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    omega
  have hcmp : ∀ k ≤ 3 * 4 ^ r - M r,
      (xor c (negaParity k) = thueMorse (3 * 4 ^ r + M r + k) ↔
        !(thueMorse ((k + M r) / 4 ^ r + 2)) = thueMorse ((k + M r) / 4 ^ r + 3)) := by
    intro k hk
    rw [hsch k (lt_of_le_of_lt hk hKL)]
    have hpos : 0 < 4 ^ r := Nat.pos_of_ne_zero (by positivity)
    set u := (k + M r) / 4 ^ r
    set v := (k + M r) % 4 ^ r
    have hv : v < 4 ^ r := Nat.mod_lt _ hpos
    have hkv : k + M r = u * 4 ^ r + v := by
      dsimp only [u, v]
      rw [mul_comm]
      exact (Nat.div_add_mod (k + M r) (4 ^ r)).symm
    have e1 : k + M (r + 1) = (u + 2) * 4 ^ r + v := by rw [hM1_eq]; linarith
    have e2 : 3 * 4 ^ r + M r + k = (u + 3) * 4 ^ r + v := by linarith
    rw [e1, e2, thueMorse_pow_four_add r (u + 2) v hv, thueMorse_pow_four_add r (u + 3) v hv]
    cases c <;> cases thueMorse (u + 2) <;> cases thueMorse (u + 3) <;> cases thueMorse v <;> decide
  apply G_eq_of_match
  · intro k hk
    rw [hcmp k (le_of_lt hk)]
    have hq3 : (k + M r) / 4 ^ r < 3 := by
      have : k + M r < 3 * 4 ^ r := by omega
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr this
    generalize (k + M r) / 4 ^ r = q at hq3 ⊢
    have hu' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hu' with h | h | h <;> rw [h] <;> decide
  · rw [ne_eq, hcmp _ le_rfl]
    have hKadd : 3 * 4 ^ r - M r + M r = 3 * 4 ^ r := by omega
    have hu : (3 * 4 ^ r - M r + M r) / 4 ^ r = 3 := by
      rw [hKadd, Nat.mul_div_cancel _ (by positivity)]
    rw [hu]
    decide

/-! ### Part 5: No smaller index can beat the records -/

private lemma G_le_of_match_lt {c : Bool} {n K : ℕ} (h : G c n > K) :
    ∀ k ≤ K, xor c (negaParity k) = thueMorse (n + k) := by
  have hne : {k : ℕ | xor c (negaParity k) ≠ thueMorse (n + k)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : G c n = 0 := by unfold G; rw [hemp]; simp
    omega
  intro k hk
  by_contra hneq
  have hle : G c n ≤ k := Nat.sInf_le hneq
  omega

private lemma next_after_even (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    sInf {n : ℕ | L r < G c n} = 3 * 4 ^ r + M r := by
  have hMr : M r < 4 ^ r := M_lt_pow_four r
  have hMf : 3 * M r = 2 * (4 ^ r - 1) := M_formula r
  have h4p : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  have hmem : L r < G c (3 * 4 ^ r + M r) := by
    rw [G_odd_pos r c hc]
    unfold L; omega
  apply le_antisymm (Nat.sInf_le (s := {n : ℕ | L r < G c n}) hmem)
  apply le_csInf ⟨3 * 4 ^ r + M r, hmem⟩
  intro n hn
  have hmatch := G_le_of_match_lt hn
  obtain ⟨hsch, _⟩ := schroeppel (r + 1)
  rw [parity_succ, hc] at hsch
  have hM1_eq : M (r + 1) = 2 * 4 ^ r + M r := by
    have hMf1 := M_formula (r + 1)
    have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    omega
  have hL_eq : L r + 1 = (4 * 4 ^ r + 5) / 3 := by
    unfold L; omega
  have hL_lt : L r < L (r + 1) := by
    rw [L_succ]; unfold L; omega
  have htm : ∀ k < (4 * 4 ^ r + 5) / 3,
      thueMorse (n + k) = xor true (thueMorse (2 * 4 ^ r + M r + k)) := by
    intro k hk
    have hkL : k ≤ L r := by omega
    rw [← hmatch k hkL, hsch k (lt_of_le_of_lt hkL hL_lt), hM1_eq, Nat.add_comm k]
    cases c <;> cases thueMorse (2 * 4 ^ r + M r + k) <;> rfl
  obtain ⟨hmod, hquot⟩ := tm_mod_pow_four r 4 (by omega) n 2 true htm
  have hq0 := hquot 0 (by omega)
  have hq1 := hquot 1 (by omega)
  have hq2 := hquot 2 (by omega)
  have hdiv : n = (n / 4 ^ r) * 4 ^ r + n % 4 ^ r := by
    rw [mul_comm]; exact (Nat.div_add_mod n (4 ^ r)).symm
  generalize n / 4 ^ r = q at hq0 hq1 hq2 hdiv
  have hqge3 : 3 ≤ q := by
    by_contra hlt
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hcases with h | h | h
    · rw [h] at hq2; exact absurd hq2 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
  rw [hmod] at hdiv
  nlinarith

private lemma next_after_odd (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    sInf {n : ℕ | 3 * 4 ^ r - M r < G c n} = M (r + 2) := by
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hMf2 := M_formula (r + 2)
  have h4p : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  have h4_2 : 4 ^ (r + 2) = 16 * 4 ^ r := by ring
  have hM2_eq : M (r + 2) = 10 * 4 ^ r + M r := by omega
  have hc2 : ((r + 2) % 2 == 1) = c := by
    rw [show (r + 2) % 2 = r % 2 by omega, hc]
  have hmem : 3 * 4 ^ r - M r < G c (M (r + 2)) := by
    rw [G_even_pos (r + 2) c hc2]; unfold L; omega
  apply le_antisymm (Nat.sInf_le (s := {n : ℕ | 3 * 4 ^ r - M r < G c n}) hmem)
  apply le_csInf ⟨M (r + 2), hmem⟩
  intro n hn
  have hmatch := G_le_of_match_lt hn
  obtain ⟨hsch, _⟩ := schroeppel (r + 1)
  rw [parity_succ, hc] at hsch
  have hM1_eq : M (r + 1) = 2 * 4 ^ r + M r := by
    have hMf1 := M_formula (r + 1)
    have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    omega
  have hK_eq : (3 * 4 ^ r - M r) + 1 = (7 * 4 ^ r + 5) / 3 := by omega
  have hK_lt : 3 * 4 ^ r - M r < L (r + 1) := by
    unfold L; rw [hM1_eq]; omega
  have htm : ∀ k < (7 * 4 ^ r + 5) / 3,
      thueMorse (n + k) = xor true (thueMorse (2 * 4 ^ r + M r + k)) := by
    intro k hk
    have hkK : k ≤ 3 * 4 ^ r - M r := by omega
    rw [← hmatch k hkK, hsch k (lt_of_le_of_lt hkK hK_lt), hM1_eq, Nat.add_comm k]
    cases c <;> cases thueMorse (2 * 4 ^ r + M r + k) <;> rfl
  obtain ⟨hmod, hquot⟩ := tm_mod_pow_four r 7 (by omega) n 2 true htm
  have hq0 := hquot 0 (by omega)
  have hq1 := hquot 1 (by omega)
  have hq2 := hquot 2 (by omega)
  have hq3 := hquot 3 (by omega)
  have hdiv : n = (n / 4 ^ r) * 4 ^ r + n % 4 ^ r := by
    rw [mul_comm]; exact (Nat.div_add_mod n (4 ^ r)).symm
  generalize n / 4 ^ r = q at hq0 hq1 hq2 hq3 hdiv
  have hqge10 : 10 ≤ q := by
    by_contra hlt
    have hcases :
        q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨
        q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hq2; exact absurd hq2 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq3; exact absurd hq3 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq1; exact absurd hq1 (by decide)
    · rw [h] at hq2; exact absurd hq2 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq0; exact absurd hq0 (by decide)
    · rw [h] at hq1; exact absurd hq1 (by decide)
  rw [hmod] at hdiv
  rw [hM2_eq]
  nlinarith

/-! ### Part 6: The record positions of A269340 -/

private lemma odd_r (t : ℕ) : ((2 * t + 1) % 2 == 1) = true := by
  rw [show (2 * t + 1) % 2 = 1 by omega]; rfl

private lemma G_true_zero : G true 0 = 0 := by
  apply G_eq_of_match
  · intro k hk; omega
  · rw [negaParity_zero]; decide

private lemma G_true_one : G true 1 = 1 := by
  apply G_eq_of_match
  · intro k hk
    rw [show k = 0 by omega, negaParity_zero]; decide
  · rw [negaParity_one]; decide

private lemma recordPos_one : recordPos 1 = 1 := by
  change sInf {k : ℕ | a269340 0 < a269340 k} = 1
  rw [a269340_eq, G_true_zero]
  have hmem : 0 < G true 1 := by rw [G_true_one]; omega
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | 0 < G true k}) hmem)
  apply le_csInf ⟨1, hmem⟩
  intro n hn
  by_contra hlt
  have h0 : n = 0 := by omega
  rw [Set.mem_setOf_eq, h0, G_true_zero] at hn
  omega

private lemma recordPos_two : recordPos 2 = M 1 := by
  change sInf {k : ℕ | a269340 (recordPos 1) < a269340 k} = M 1
  rw [recordPos_one, a269340_eq, G_true_one]
  have hmem : 1 < G true (M 1) := by rw [G_even_pos 1 true rfl]; decide
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | 1 < G true k}) hmem)
  apply le_csInf ⟨M 1, hmem⟩
  intro n hn
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by
    have : M 1 = 2 := rfl
    omega
  rw [Set.mem_setOf_eq] at hn
  rcases h01 with h | h
  · rw [h, G_true_zero] at hn; omega
  · rw [h, G_true_one] at hn; omega

private lemma step_odd (t : ℕ) (h : recordPos (2 * t + 2) = M (2 * t + 1)) :
    recordPos (2 * t + 3) = 3 * 4 ^ (2 * t + 1) + M (2 * t + 1) := by
  rw [show 2 * t + 3 = (2 * t + 2) + 1 by omega]
  change sInf {k : ℕ | a269340 (recordPos (2 * t + 2)) < a269340 k} = _
  rw [h, a269340_eq, G_even_pos (2 * t + 1) true (odd_r t)]
  exact next_after_even (2 * t + 1) true (odd_r t)

private lemma recordPos_exact (t : ℕ) :
    recordPos (2 * t + 2) = M (2 * t + 1) ∧
    recordPos (2 * t + 3) = 3 * 4 ^ (2 * t + 1) + M (2 * t + 1) := by
  induction t with
  | zero =>
    have h0 : recordPos (2 * 0 + 2) = M (2 * 0 + 1) := recordPos_two
    exact ⟨h0, step_odd 0 h0⟩
  | succ t ih =>
    have hev : recordPos (2 * (t + 1) + 2) = M (2 * (t + 1) + 1) := by
      rw [show 2 * (t + 1) + 2 = (2 * t + 3) + 1 by omega]
      change sInf {k : ℕ | a269340 (recordPos (2 * t + 3)) < a269340 k} = _
      rw [ih.2, a269340_eq, G_odd_pos (2 * t + 1) true (odd_r t),
        next_after_odd (2 * t + 1) true (odd_r t), show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]
    exact ⟨hev, step_odd (t + 1) hev⟩

private lemma M_cast (r : ℕ) : (3 : ℚ) * (M r : ℚ) = 2 * ((4 : ℚ) ^ r - 1) := by
  have hMf := M_formula r
  have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow _ 4 (by norm_num)
  have hnat : 3 * M r + 2 = 2 * 4 ^ r := by omega
  have hcast : ((3 * M r + 2 : ℕ) : ℚ) = ((2 * 4 ^ r : ℕ) : ℚ) := congrArg Nat.cast hnat
  push_cast at hcast
  linarith

theorem solve :
    (∀ n : ℕ,
      (2 ≤ n → Even n → (recordPos n : ℚ) = (2 / 3 : ℚ) * ((4 : ℚ) ^ (n - 1) - 1)) ∧
      (3 ≤ n → Odd n → (recordPos n : ℚ) =
        (2 / 3 : ℚ) * ((4 : ℚ) ^ (n - 2) - 1) + 3 * (4 : ℚ) ^ (n - 2))) ∧
    (∀ n : ℕ,
      (2 ≤ n → Even n → (a269341 n : ℚ) = 2 * (recordPos n : ℚ) + 2) ∧
      (3 ≤ n → Odd n → (a269341 n : ℚ) = (7 * (recordPos n : ℚ) + 12) / 11)) := by
  have hev : ∀ n, 2 ≤ n → Even n → ∃ t, n = 2 * t + 2 := by
    rintro n hn ⟨s, rfl⟩; exact ⟨s - 1, by omega⟩
  have hod : ∀ n, 3 ≤ n → Odd n → ∃ t, n = 2 * t + 3 := by
    rintro n hn ⟨s, rfl⟩; exact ⟨s - 1, by omega⟩
  constructor
  · intro n
    constructor
    · intro hn he
      obtain ⟨t, rfl⟩ := hev n hn he
      rw [(recordPos_exact t).1, show 2 * t + 2 - 1 = 2 * t + 1 by omega]
      have hq := M_cast (2 * t + 1)
      linarith
    · intro hn ho
      obtain ⟨t, rfl⟩ := hod n hn ho
      rw [(recordPos_exact t).2, show 2 * t + 3 - 2 = 2 * t + 1 by omega]
      have hq := M_cast (2 * t + 1)
      push_cast
      linarith
  · intro n
    constructor
    · intro hn he
      obtain ⟨t, rfl⟩ := hev n hn he
      unfold a269341
      rw [(recordPos_exact t).1, a269340_eq, G_even_pos (2 * t + 1) true (odd_r t)]
      unfold L; push_cast; ring
    · intro hn ho
      obtain ⟨t, rfl⟩ := hod n hn ho
      unfold a269341
      rw [(recordPos_exact t).2, a269340_eq, G_odd_pos (2 * t + 1) true (odd_r t)]
      have hMf := M_formula (2 * t + 1)
      have hMr := M_lt_pow_four (2 * t + 1)
      have h1 : 1 ≤ 4 ^ (2 * t + 1) := Nat.one_le_pow _ 4 (by norm_num)
      have hrel : 11 * (3 * 4 ^ (2 * t + 1) - M (2 * t + 1)) =
          7 * (3 * 4 ^ (2 * t + 1) + M (2 * t + 1)) + 12 := by
        omega
      have hcast : ((11 * (3 * 4 ^ (2 * t + 1) - M (2 * t + 1)) : ℕ) : ℚ) =
          ((7 * (3 * 4 ^ (2 * t + 1) + M (2 * t + 1)) + 12 : ℕ) : ℚ) := congrArg Nat.cast hrel
      push_cast at hcast ⊢
      linarith

end OMA.A269341Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a269341.main :=
  OMA.A269341Proof.solve
