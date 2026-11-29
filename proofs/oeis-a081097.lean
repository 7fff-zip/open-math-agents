import OMAStatements.S_oeis_a081097
import Mathlib

open OMA.S_oeis_a081097
namespace A81097

def L : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (m + 2) => L (m + 1) + L m

theorem L_add_two (m : ℕ) : L (m + 2) = L (m + 1) + L m := rfl

theorem LF (m : ℕ) : (2 * L (m + 1) = L m + 5 * Nat.fib m ∧ 2 * Nat.fib (m + 1) = L m + Nat.fib m) ∧
    (2 * L (m + 2) = L (m + 1) + 5 * Nat.fib (m + 1) ∧
      2 * Nat.fib (m + 2) = L (m + 1) + Nat.fib (m + 1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
    have e1 : L (m + 3) = L (m + 2) + L (m + 1) := L_add_two (m + 1)
    have e2 := L_add_two m
    have f1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have f2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    constructor <;> omega

theorem L_pos (m : ℕ) : 0 < L m ∧ 0 < L (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih => exact ⟨ih.2, by rw [L_add_two]; omega⟩

theorem L_four (m : ℕ) : L (m + 4) = L m + 5 * Nat.fib (m + 2) ∧
    L (m + 5) = L (m + 1) + 5 * Nat.fib (m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [show m + 1 + 5 = m + 6 by ring, show m + 1 + 1 = m + 2 by ring, show m + 1 + 3 = m + 4 by ring]
    have e1 : L (m + 6) = L (m + 5) + L (m + 4) := L_add_two (m + 4)
    have e2 : L (m + 2) = L (m + 1) + L m := L_add_two m
    have f1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    omega

theorem L_mod5 (q r : ℕ) : L (4 * q + r) % 5 = L r % 5 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (L_four (4 * q + r)).1
    rw [show 4 * (q + 1) + r = 4 * q + r + 4 by ring, h]
    omega

theorem L_mod2 (q r : ℕ) : L (3 * q + r) % 2 = L r % 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : L (3 * q + r + 3) = L (3 * q + r + 2) + L (3 * q + r + 1) := L_add_two _
    have h2 : L (3 * q + r + 2) = L (3 * q + r + 1) + L (3 * q + r) := L_add_two _
    rw [show 3 * (q + 1) + r = 3 * q + r + 3 by ring, h1]
    omega

theorem L_norm (m : ℕ) : (L m : ℤ) ^ 2 - 5 * (Nat.fib m : ℤ) ^ 2 = 4 * (-1) ^ m := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    obtain ⟨⟨h1, h2⟩, -⟩ := LF m
    have h1' : (2 * L (m + 1) : ℤ) = L m + 5 * Nat.fib m := by exact_mod_cast h1
    have h2' : (2 * Nat.fib (m + 1) : ℤ) = L m + Nat.fib m := by exact_mod_cast h2
    have : 4 * ((L (m + 1) : ℤ) ^ 2 - 5 * (Nat.fib (m + 1) : ℤ) ^ 2) = 4 * (4 * (-1) ^ (m + 1)) := by
      rw [pow_succ]
      linear_combination (2 * (L (m + 1) : ℤ) + L m + 5 * Nat.fib m) * h1' -
        5 * (2 * (Nat.fib (m + 1) : ℤ) + L m + Nat.fib m) * h2' - 4 * ih
    linarith

/-- descent: every natural solution of X^2 - 5Y^2 = 4 or -4 is a Lucas/Fibonacci pair -/
theorem descent : ∀ Y X : ℕ, (X ^ 2 + 4 = 5 * Y ^ 2 ∨ X ^ 2 = 5 * Y ^ 2 + 4) →
    ∃ m, X = L m ∧ Y = Nat.fib m := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro X h
  rcases Nat.lt_or_ge Y 2 with hY | hY
  · interval_cases Y
    · rcases h with h | h
      · nlinarith
      · have : X ≤ 2 := by nlinarith
        interval_cases X <;> simp at h
        exact ⟨0, rfl, rfl⟩
    · have : X ≤ 3 := by rcases h with h | h <;> nlinarith
      interval_cases X <;> simp at h
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
  · have hle : Y ≤ X := by rcases h with h | h <;> nlinarith
    have hlt : X < 3 * Y := by rcases h with h | h <;> nlinarith
    have hle5 : X ≤ 5 * Y := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : Even d := by
      rcases Nat.even_or_odd d with hd | hd
      · exact hd
      · exfalso
        rcases Nat.even_or_odd Y with hy | hy
        · obtain ⟨u, rfl⟩ := hy
          obtain ⟨v, rfl⟩ := hd
          rcases h with h | h <;> ring_nf at h <;> omega
        · obtain ⟨u, rfl⟩ := hy
          obtain ⟨v, rfl⟩ := hd
          rcases h with h | h <;> ring_nf at h <;> omega
    obtain ⟨b, rfl⟩ := hd
    obtain ⟨X', hX'⟩ : ∃ X', X' + b = 2 * Y := ⟨2 * Y - b, by omega⟩
    have hb : b < Y := by omega
    have h' : X' ^ 2 + 4 = 5 * b ^ 2 ∨ X' ^ 2 = 5 * b ^ 2 + 4 := by
      have hX'z : (X' : ℤ) = 2 * Y - b := by omega
      rcases h with h | h
      · right
        have hz : ((Y + (b + b) : ℕ) : ℤ) ^ 2 + 4 = 5 * (Y : ℤ) ^ 2 := by exact_mod_cast h
        have : (X' : ℤ) ^ 2 = 5 * (b : ℤ) ^ 2 + 4 := by
          rw [hX'z]; push_cast at hz; linear_combination -hz
        exact_mod_cast this
      · left
        have hz : ((Y + (b + b) : ℕ) : ℤ) ^ 2 = 5 * (Y : ℤ) ^ 2 + 4 := by exact_mod_cast h
        have : (X' : ℤ) ^ 2 + 4 = 5 * (b : ℤ) ^ 2 := by
          rw [hX'z]; push_cast at hz; linear_combination -hz
        exact_mod_cast this
    obtain ⟨m, hm1, hm2⟩ := ih b hb X' h'
    obtain ⟨⟨h1, h2⟩, -⟩ := LF m
    exact ⟨m + 1, by omega, by omega⟩

end A81097
namespace A81097

theorem floor_inner (n : ℕ) : ⌊Real.sqrt 5 * n⌋ = ((Nat.sqrt (5 * n ^ 2) : ℕ) : ℤ) := by
  rw [← Real.floor_real_sqrt_eq_nat_sqrt]
  congr 1
  push_cast
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg n)]

theorem floor_outer (n k : ℕ) :
    ⌊Real.sqrt 5 * n * k⌋ = ((Nat.sqrt (5 * (n * k) ^ 2) : ℕ) : ℤ) := by
  rw [← Real.floor_real_sqrt_eq_nat_sqrt]
  congr 1
  push_cast
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  ring

theorem P_iff_nat (n : ℕ) : P n ↔ 0 < n ∧
    5 * n ^ 2 = n + Nat.sqrt (5 * (n * Nat.sqrt (5 * n ^ 2)) ^ 2) := by
  unfold P
  rw [floor_inner, Int.cast_natCast, floor_outer, Int.cast_natCast]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    have : ((5 * n ^ 2 : ℕ) : ℝ) = ((n + Nat.sqrt (5 * (n * Nat.sqrt (5 * n ^ 2)) ^ 2) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    have : ((5 * n ^ 2 : ℕ) : ℝ) = ((n + Nat.sqrt (5 * (n * Nat.sqrt (5 * n ^ 2)) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; linarith

theorem nat_iff (n : ℕ) (hn : 0 < n) :
    5 * n ^ 2 = n + Nat.sqrt (5 * (n * Nat.sqrt (5 * n ^ 2)) ^ 2) ↔
    ∃ x y : ℕ, x + 1 = 5 * n ∧ (x ^ 2 + 4 = 5 * y ^ 2 ∨ x ^ 2 + 9 = 5 * y ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x + 1 = 5 * n := ⟨5 * n - 1, by omega⟩
  have hx2 : x ^ 2 + 10 * n = 25 * n ^ 2 + 1 := by
    have : (x + 1) ^ 2 = (5 * n) ^ 2 := by rw [hx]
    nlinarith
  constructor
  · intro h
    set k := Nat.sqrt (5 * n ^ 2) with hk
    set s := Nat.sqrt (5 * (n * k) ^ 2) with hs
    have hs1 := Nat.sqrt_le' (5 * (n * k) ^ 2)
    have hs2 := Nat.lt_succ_sqrt' (5 * (n * k) ^ 2)
    rw [← hs] at hs1 hs2
    have hsx : s = n * x := by nlinarith
    rw [hsx] at hs1 hs2
    have hle : x ^ 2 ≤ 5 * k ^ 2 := by
      have : n ^ 2 * x ^ 2 ≤ n ^ 2 * (5 * k ^ 2) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
    have hD10 : D < 10 := by
      by_contra hc
      push Not at hc
      have h3 : 5 * (n * k) ^ 2 = n ^ 2 * x ^ 2 + n ^ 2 * D := by
        rw [show 5 * (n * k) ^ 2 = n ^ 2 * (5 * k ^ 2) by ring, hD]; ring
      have h4 : n ^ 2 * 10 ≤ n ^ 2 * D := Nat.mul_le_mul_left _ hc
      have h5 : (n * x).succ ^ 2 = n ^ 2 * x ^ 2 + 2 * (n * x) + 1 := by rw [Nat.succ_eq_add_one]; ring
      have h6 : 2 * (n * x) + 2 * n = 10 * n ^ 2 := by nlinarith
      omega
    refine ⟨x, k, hx, ?_⟩
    generalize hK : k ^ 2 = K at hD
    generalize hN : n ^ 2 = N at hx2
    generalize hX : x ^ 2 = X at hD hx2 ⊢
    omega
  · rintro ⟨x', y, hx', hxy⟩
    have hxx : x = x' := by omega
    subst hxx
    have hx4 : 4 ≤ x := by omega
    obtain ⟨D, hD, hD49⟩ : ∃ D, 5 * y ^ 2 = x ^ 2 + D ∧ (D = 4 ∨ D = 9) := by
      rcases hxy with h | h
      · exact ⟨4, h.symm, Or.inl rfl⟩
      · exact ⟨9, h.symm, Or.inr rfl⟩
    have hy1 : y ^ 2 ≤ 5 * n ^ 2 := by rcases hD49 with rfl | rfl <;> nlinarith
    have hxy5 : x ≤ 5 * y := by
      by_contra hc
      push Not at hc
      have : (5 * y) ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hc (by norm_num)
      rcases hD49 with rfl | rfl <;> nlinarith
    have hy2 : 5 * n ^ 2 < (y + 1) ^ 2 := by rcases hD49 with rfl | rfl <;> nlinarith
    have hky : y = Nat.sqrt (5 * n ^ 2) := Nat.eq_sqrt'.2 ⟨hy1, hy2⟩
    rw [← hky]
    have hn2 : D = 9 → 2 ≤ n := by
      rintro rfl
      by_contra hc
      have : n = 1 := by omega
      subst this
      have : x = 4 := by omega
      subst this
      have : y ≤ 3 := by nlinarith
      interval_cases y <;> omega
    have hsq : n * x = Nat.sqrt (5 * (n * y) ^ 2) := by
      refine Nat.eq_sqrt'.2 ⟨?_, ?_⟩
      · rw [mul_pow, mul_pow]; nlinarith
      · have h3 : 5 * (n * y) ^ 2 = n ^ 2 * x ^ 2 + n ^ 2 * D := by
          rw [show 5 * (n * y) ^ 2 = n ^ 2 * (5 * y ^ 2) by ring, hD]; ring
        have h6 : 2 * (n * x) + 2 * n = 10 * n ^ 2 := by nlinarith
        have h7 : (n * x + 1) ^ 2 = n ^ 2 * x ^ 2 + 2 * (n * x) + 1 := by ring
        rw [h3, h7]
        rcases hD49 with rfl | rfl
        · have h8 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
          omega
        · have := hn2 rfl
          have h8 : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n this
          omega
    rw [← hsq]
    have e : n * (x + 1) = n * (5 * n) := by rw [hx]
    have e2 : n * (x + 1) = n * x + n := by ring
    have e3 : n * (5 * n) = 5 * n ^ 2 := by ring
    omega

end A81097
namespace A81097

theorem odd_of_sol (m : ℕ) (h : L m ^ 2 + 4 = 5 * Nat.fib m ^ 2) : Odd m := by
  rcases Nat.even_or_odd m with he | ho
  · have hn := L_norm m
    rw [he.neg_one_pow] at hn
    have hz : (L m : ℤ) ^ 2 + 4 = 5 * (Nat.fib m : ℤ) ^ 2 := by exact_mod_cast h
    linarith
  · exact ho

theorem sol_of_odd (m : ℕ) (ho : Odd m) : L m ^ 2 + 4 = 5 * Nat.fib m ^ 2 := by
  have hn := L_norm m
  rw [ho.neg_one_pow] at hn
  have hz : (L m : ℤ) ^ 2 + 4 = 5 * (Nat.fib m : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

theorem Lmod5_of (m : ℕ) : L m % 5 = L (m % 4) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  exact L_mod5 _ _

theorem Lmod2_of (m : ℕ) : L m % 2 = L (m % 3) % 2 := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  exact L_mod2 _ _

theorem mod3_key : ∀ u v : ZMod 3, u ^ 2 + 9 = 5 * v ^ 2 → u = 0 ∧ v = 0 := by decide

/-- the terms: T n -/
def T (n : ℕ) : Prop := (∃ q, 5 * n = L (4 * q + 3) + 1) ∨ (∃ q, 10 * n = 3 * L (12 * q + 9) + 2)

theorem P_iff_T (n : ℕ) : P n ↔ T n := by
  rw [P_iff_nat]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨x, y, hx, hxy⟩ := (nat_iff n hn).1 h
    rcases hxy with h4 | h9
    · obtain ⟨m, rfl, rfl⟩ := descent y x (Or.inl h4)
      have ho := odd_of_sol m h4
      have h5 := Lmod5_of m
      have hm4 : m % 4 = 3 := by
        have : m % 2 = 1 := Nat.odd_iff.1 ho
        have : m % 4 = 1 ∨ m % 4 = 3 := by omega
        rcases this with h1 | h1
        · rw [h1] at h5; simp [L] at h5; omega
        · exact h1
      left
      refine ⟨m / 4, ?_⟩
      rw [show 4 * (m / 4) + 3 = m by omega]
      omega
    · have hz := congrArg (Nat.cast : ℕ → ZMod 3) h9
      push_cast at hz
      obtain ⟨hu, hv⟩ := mod3_key _ _ hz
      rw [ZMod.natCast_eq_zero_iff] at hu hv
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      have huv : (2 * u) ^ 2 + 4 = 5 * (2 * v) ^ 2 := by nlinarith
      obtain ⟨m, hmu, hmv⟩ := descent (2 * v) (2 * u) (Or.inl huv)
      rw [hmu, hmv] at huv
      have ho := odd_of_sol m huv
      have h5 := Lmod5_of m
      have h2 := Lmod2_of m
      have hm4 : m % 4 = 1 := by
        have : m % 2 = 1 := Nat.odd_iff.1 ho
        have : m % 4 = 1 ∨ m % 4 = 3 := by omega
        rcases this with h1 | h1
        · exact h1
        · rw [h1] at h5; simp [L] at h5; omega
      have hm3 : m % 3 = 0 := by
        have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases this with h1 | h1 | h1
        · exact h1
        · rw [h1] at h2; simp [L] at h2; omega
        · rw [h1] at h2; simp [L] at h2; omega
      right
      refine ⟨m / 12, ?_⟩
      rw [show 12 * (m / 12) + 9 = m by omega]
      omega
  · intro hT
    rcases hT with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hn : 0 < n := by omega
      refine ⟨hn, (nat_iff n hn).2 ⟨L (4 * q + 3), Nat.fib (4 * q + 3), by omega, Or.inl ?_⟩⟩
      exact sol_of_odd _ ⟨2 * q + 1, by ring⟩
    · have hn : 0 < n := by omega
      refine ⟨hn, (nat_iff n hn).2 ?_⟩
      have hs := sol_of_odd (12 * q + 9) ⟨6 * q + 4, by ring⟩
      have hf : 2 ∣ Nat.fib (12 * q + 9) := by
        have := Nat.fib_dvd 3 (12 * q + 9) ⟨4 * q + 3, by ring⟩
        rwa [show Nat.fib 3 = 2 by decide] at this
      obtain ⟨v, hv⟩ := hf
      obtain ⟨u, hu⟩ : ∃ u, L (12 * q + 9) = 2 * u := ⟨L (12 * q + 9) / 2, by omega⟩
      rw [hu, hv] at hs
      refine ⟨3 * u, 3 * v, by omega, Or.inr ?_⟩
      nlinarith

end A81097
namespace A81097

def bb (i : ℕ) : ℕ :=
  if i % 4 = 0 then (L (12 * (i / 4) + 3) + 1) / 5
  else if i % 4 = 1 then (L (12 * (i / 4) + 7) + 1) / 5
  else if i % 4 = 2 then (3 * L (12 * (i / 4) + 9) + 2) / 10
  else (L (12 * (i / 4) + 11) + 1) / 5

theorem L3mod (q : ℕ) : L (4 * q + 3) % 5 = 4 := by
  rw [L_mod5]; decide

theorem bb_eq (q : ℕ) : 5 * bb (4 * q) = L (12 * q + 3) + 1 ∧
    5 * bb (4 * q + 1) = L (12 * q + 7) + 1 ∧
    10 * bb (4 * q + 2) = 3 * L (12 * q + 9) + 2 ∧
    5 * bb (4 * q + 3) = L (12 * q + 11) + 1 := by
  have d0 : (4 * q) / 4 = q := by omega
  have d1 : (4 * q + 1) / 4 = q := by omega
  have d2 : (4 * q + 2) / 4 = q := by omega
  have d3 : (4 * q + 3) / 4 = q := by omega
  have m0 := L3mod (3 * q)
  have m1 := L3mod (3 * q + 1)
  have m3 := L3mod (3 * q + 2)
  rw [show 4 * (3 * q) + 3 = 12 * q + 3 by ring] at m0
  rw [show 4 * (3 * q + 1) + 3 = 12 * q + 7 by ring] at m1
  rw [show 4 * (3 * q + 2) + 3 = 12 * q + 11 by ring] at m3
  have m2 : L (12 * q + 9) % 5 = 1 := by
    rw [show 12 * q + 9 = 4 * (3 * q + 2) + 1 by ring, L_mod5]; decide
  have e2 : L (12 * q + 9) % 2 = 0 := by
    rw [show 12 * q + 9 = 3 * (4 * q + 3) + 0 by ring, L_mod2]; decide
  unfold bb
  simp only [d0, d1, d2, d3, show (4 * q) % 4 = 0 by omega, show (4 * q + 1) % 4 = 1 by omega,
    show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 3) % 4 = 3 by omega]
  simp only [if_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, if_false]
  omega

theorem L_lt (m k : ℕ) : L (m + 1) < L (m + k + 2) := by
  induction k with
  | zero =>
    rw [show m + 0 + 2 = m + 2 by ring, L_add_two]
    have := (L_pos m).1
    omega
  | succ k ih =>
    rw [show m + (k + 1) + 2 = m + k + 1 + 2 by ring, L_add_two, show m + k + 1 + 1 = m + k + 2 by ring]
    omega

theorem bb_mono : StrictMono bb := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ i = 4 * q + r := ⟨i / 4, i % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 4).symm⟩
  obtain ⟨h0, h1, h2, h3⟩ := bb_eq q
  interval_cases r
  · have := L_lt (12 * q + 2) 3
    rw [show 12 * q + 2 + 1 = 12 * q + 3 by ring, show 12 * q + 2 + 3 + 2 = 12 * q + 7 by ring] at this
    simp only [Nat.add_zero]
    omega
  · rw [show 4 * q + 1 + 1 = 4 * q + 2 by ring]
    have := L_lt (12 * q + 6) 1
    rw [show 12 * q + 6 + 1 = 12 * q + 7 by ring, show 12 * q + 6 + 1 + 2 = 12 * q + 9 by ring] at this
    omega
  · rw [show 4 * q + 2 + 1 = 4 * q + 3 by ring]
    have e1 : L (12 * q + 11) = L (12 * q + 10) + L (12 * q + 9) := L_add_two _
    have e2 : L (12 * q + 10) = L (12 * q + 9) + L (12 * q + 8) := L_add_two _
    omega
  · obtain ⟨h4, -⟩ := bb_eq (q + 1)
    rw [show 4 * (q + 1) = 4 * q + 3 + 1 by ring, show 12 * (q + 1) + 3 = 12 * q + 10 + 3 + 2 by ring] at h4
    have := L_lt (12 * q + 10) 3
    rw [show 12 * q + 10 + 1 = 12 * q + 11 by ring] at this
    omega

theorem T_iff (n : ℕ) : T n ↔ ∃ i, bb i = n := by
  constructor
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 3 ∧ q = 3 * p + r := ⟨q / 3, q % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 3).symm⟩
      obtain ⟨h0, h1, h2, h3⟩ := bb_eq p
      interval_cases r
      · rw [show 4 * (3 * p + 0) + 3 = 12 * p + 3 by ring] at hq
        exact ⟨4 * p, by omega⟩
      · rw [show 4 * (3 * p + 1) + 3 = 12 * p + 7 by ring] at hq
        exact ⟨4 * p + 1, by omega⟩
      · rw [show 4 * (3 * p + 2) + 3 = 12 * p + 11 by ring] at hq
        exact ⟨4 * p + 3, by omega⟩
    · obtain ⟨h0, h1, h2, h3⟩ := bb_eq q
      exact ⟨4 * q + 2, by omega⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ i = 4 * q + r := ⟨i / 4, i % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 4).symm⟩
    obtain ⟨h0, h1, h2, h3⟩ := bb_eq q
    interval_cases r
    · left; exact ⟨3 * q, by rw [show 4 * (3 * q) + 3 = 12 * q + 3 by ring]; simpa using h0⟩
    · left; exact ⟨3 * q + 1, by rw [show 4 * (3 * q + 1) + 3 = 12 * q + 7 by ring]; exact h1⟩
    · right; exact ⟨q, h2⟩
    · left; exact ⟨3 * q + 2, by rw [show 4 * (3 * q + 2) + 3 = 12 * q + 11 by ring]; exact h3⟩

theorem nth_eq (i : ℕ) : Nat.nth P i = bb i := by
  have hP : ∀ n, P n ↔ ∃ i, bb i = n := fun n => (P_iff_T n).trans (T_iff n)
  have hinf : (Set.ofPred P).Infinite :=
    Set.infinite_of_injective_forall_mem bb_mono.injective (fun i => (hP _).2 ⟨i, rfl⟩)
  have huniv : ∀ j, j ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card } :=
    fun j hf => absurd hf hinf
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn bb ?_ ?_ ?_ (huniv i)).symm
  · intro n hn
    obtain ⟨j, hj⟩ := (hP n).1 hn
    exact ⟨j, huniv j, hj⟩
  · intro j _
    exact (hP _).2 ⟨j, rfl⟩
  · intro x _ y _ hxy
    exact bb_mono hxy

theorem rec_id (s : ℕ → ℤ) (h : ∀ k, s (k + 2) = s (k + 1) + s k) (m : ℕ) :
    s (m + 4) = 3 * s (m + 2) - s m ∧ s (m + 8) = 7 * s (m + 4) - s m ∧
    3 * s (m + 6) = 8 * s (m + 4) - s m := by
  have e2 : s (m + 2) = s (m + 1) + s m := h m
  have e3 : s (m + 3) = s (m + 2) + s (m + 1) := h (m + 1)
  have e4 : s (m + 4) = s (m + 3) + s (m + 2) := h (m + 2)
  have e5 : s (m + 5) = s (m + 4) + s (m + 3) := h (m + 3)
  have e6 : s (m + 6) = s (m + 5) + s (m + 4) := h (m + 4)
  have e7 : s (m + 7) = s (m + 6) + s (m + 5) := h (m + 5)
  have e8 : s (m + 8) = s (m + 7) + s (m + 6) := h (m + 6)
  refine ⟨by linarith, by linarith, by linarith⟩

end A81097

open A81097 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081097.main := by
  have ha : ∀ k, a (k + 1) = (bb k : ℤ) := fun k => by
    simp only [a, Nat.add_sub_cancel, nth_eq]
  have hs : ∀ k, ((L (k + 2) : ℕ) : ℤ) = (L (k + 1) : ℤ) + (L k : ℤ) := fun k => by
    rw [L_add_two]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha 0]; decide
  · rw [ha 1]; decide
  · rw [ha 2]; decide
  · rw [ha 3]; decide
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [show 4 * (q + 1) = 4 * q + 3 + 1 by ring, show 4 * q + 3 + 1 - 1 = 4 * q + 2 + 1 by omega,
    show 4 * q + 3 + 1 - 2 = 4 * q + 1 + 1 by omega, show 4 * q + 3 + 1 + 1 = 4 * (q + 1) + 1 by ring,
    show 4 * q + 3 + 1 + 2 = 4 * (q + 1) + 1 + 1 by ring, show 4 * q + 3 + 1 + 3 = 4 * (q + 1) + 2 + 1 by ring]
  simp only [ha]
  obtain ⟨-, h1, h2, h3⟩ := bb_eq q
  obtain ⟨h4, h5, h6, -⟩ := bb_eq (q + 1)
  have r1 : (L (12 * q + 11) : ℤ) = 3 * L (12 * q + 9) - L (12 * q + 7) := (rec_id (fun k => (L k : ℤ)) hs (12 * q + 7)).1
  have r2 : (L (12 * q + 15) : ℤ) = 7 * L (12 * q + 11) - L (12 * q + 7) := (rec_id (fun k => (L k : ℤ)) hs (12 * q + 7)).2.1
  have r3 : (L (12 * q + 19) : ℤ) = 7 * L (12 * q + 15) - L (12 * q + 11) :=
    (rec_id (fun k => (L k : ℤ)) hs (12 * q + 11)).2.1
  have r4 : 3 * (L (12 * q + 21) : ℤ) = 8 * L (12 * q + 19) - L (12 * q + 15) :=
    (rec_id (fun k => (L k : ℤ)) hs (12 * q + 15)).2.2
  rw [show 12 * (q + 1) + 3 = 12 * q + 15 by ring] at h4
  rw [show 12 * (q + 1) + 7 = 12 * q + 19 by ring] at h5
  rw [show 12 * (q + 1) + 9 = 12 * q + 21 by ring] at h6
  have z1 : (5 * bb (4 * q + 1) : ℤ) = L (12 * q + 7) + 1 := by exact_mod_cast h1
  have z2 : (10 * bb (4 * q + 2) : ℤ) = 3 * L (12 * q + 9) + 2 := by exact_mod_cast h2
  have z3 : (5 * bb (4 * q + 3) : ℤ) = L (12 * q + 11) + 1 := by exact_mod_cast h3
  have z4 : (5 * bb (4 * (q + 1)) : ℤ) = L (12 * q + 15) + 1 := by exact_mod_cast h4
  have z5 : (5 * bb (4 * (q + 1) + 1) : ℤ) = L (12 * q + 19) + 1 := by exact_mod_cast h5
  have z6 : (10 * bb (4 * (q + 1) + 2) : ℤ) = 3 * L (12 * q + 21) + 2 := by exact_mod_cast h6
  refine ⟨by omega, by omega, by omega, by omega⟩
