import OMAStatements.S_oeis_a318135
import Mathlib

/-!
`g^6` contracts by `10^2` on residues: if `x ≡ y (mod 10^m)`, `m ≥ 1`, then
`g^6 x - g^6 y = (x - y) ∏_{j<6} (g^j x + g^j y)`, and the product is divisible by `4` (each factor
is even) and by `25` (the orbit mod 5 meets `0` twice in six steps, and then the factor is
`≡ 2 g^j x ≡ 0 mod 5`); both facts are checked on residues mod 4 and mod 25. With
`s(6k+1) = g^{6k}(1)`, induction on `k` gives `s(6k+1) ≡ A(2k+2) (mod 10^(2k+2))`: for `k = 0`,
`A 2 ≡ g^6(A 2) ≡ g^6(1) ≡ 1 (mod 100)`; and the step applies the contraction to the hypothesis and
to `A(2k+4) ≡ A(2k+2)`, then uses that `A(2k+4)` is fixed by `g^6` modulo `10^(2k+4)`.
-/

namespace OMA.A318135Proof

open OMA.S_oeis_a318135

theorem iter_diff (x y i : ℕ) : ((g^[i] x : ℕ) : ℤ) - ((g^[i] y : ℕ) : ℤ) =
    ((x : ℤ) - y) * ∏ j ∈ Finset.range i, (((g^[j] x : ℕ) : ℤ) + ((g^[j] y : ℕ) : ℤ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.prod_range_succ,
      ← mul_assoc, ← ih]
    generalize g^[i] x = u
    generalize g^[i] y = v
    simp only [g]
    push_cast
    ring

theorem cast_iter (n x j : ℕ) :
    ((g^[j] x : ℕ) : ZMod n) = (fun z : ZMod n => z ^ 2 + 1)^[j] (x : ZMod n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [g, Nat.cast_add, Nat.cast_pow, Nat.cast_one]

theorem fact4 : ∀ a b : ZMod 4, a.val % 2 = b.val % 2 →
    ∏ j ∈ Finset.range 6, ((fun z : ZMod 4 => z ^ 2 + 1)^[j] a +
      (fun z : ZMod 4 => z ^ 2 + 1)^[j] b) = 0 := by
  decide +kernel

theorem fact25 : ∀ a b : ZMod 25, a.val % 5 = b.val % 5 →
    ∏ j ∈ Finset.range 6, ((fun z : ZMod 25 => z ^ 2 + 1)^[j] a +
      (fun z : ZMod 25 => z ^ 2 + 1)^[j] b) = 0 := by
  decide +kernel

theorem contract (m x y : ℕ) (hm : 1 ≤ m) (h : x ≡ y [MOD 10 ^ m]) :
    g^[6] x ≡ g^[6] y [MOD 10 ^ (m + 2)] := by
  have h10 : x % 10 = y % 10 :=
    Nat.ModEq.of_dvd (dvd_pow_self 10 (by omega : m ≠ 0)) h
  rw [Nat.modEq_iff_dvd] at h ⊢
  rw [iter_diff y x 6]
  have hP4 : (4 : ℤ) ∣ ∏ j ∈ Finset.range 6, (((g^[j] y : ℕ) : ℤ) + ((g^[j] x : ℕ) : ℤ)) := by
    have h0 : ((∏ j ∈ Finset.range 6, (((g^[j] y : ℕ) : ℤ) + ((g^[j] x : ℕ) : ℤ)) : ℤ) :
        ZMod 4) = 0 := by
      simp only [Int.cast_prod, Int.cast_add, Int.cast_natCast, cast_iter]
      apply fact4
      rw [ZMod.val_natCast, ZMod.val_natCast]
      omega
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
    exact_mod_cast this
  have hP25 : (25 : ℤ) ∣ ∏ j ∈ Finset.range 6, (((g^[j] y : ℕ) : ℤ) + ((g^[j] x : ℕ) : ℤ)) := by
    have h0 : ((∏ j ∈ Finset.range 6, (((g^[j] y : ℕ) : ℤ) + ((g^[j] x : ℕ) : ℤ)) : ℤ) :
        ZMod 25) = 0 := by
      simp only [Int.cast_prod, Int.cast_add, Int.cast_natCast, cast_iter]
      apply fact25
      rw [ZMod.val_natCast, ZMod.val_natCast]
      omega
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h0
    exact_mod_cast this
  have hP : (100 : ℤ) ∣ ∏ j ∈ Finset.range 6, (((g^[j] y : ℕ) : ℤ) + ((g^[j] x : ℕ) : ℤ)) := by
    omega
  have e : ((10 ^ (m + 2) : ℕ) : ℤ) = ((10 ^ m : ℕ) : ℤ) * 100 := by
    push_cast
    ring
  rw [e]
  exact mul_dvd_mul h hP

end OMA.A318135Proof

open OMA.S_oeis_a318135 OMA.A318135Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a318135.main := by
  intro A hlt hcomp h1 hfix k
  have hs : ∀ n, s (n + 1) = g^[n] 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  have hA2 : A 2 % 10 = 1 := by
    have := hcomp 1
    rw [pow_one, h1] at this
    exact this
  have key : ∀ k, s (6 * k + 1) ≡ A (2 * k + 2) [MOD 10 ^ (2 * k + 2)] := by
    intro k
    induction k with
    | zero =>
      have hc : g^[6] (A 2) ≡ g^[6] 1 [MOD 10 ^ (1 + 2)] :=
        contract 1 (A 2) 1 le_rfl (by
          show A 2 % 10 ^ 1 = 1 % 10 ^ 1
          rw [pow_one, hA2])
      have hc2 : g^[6] (A 2) % 100 = g^[6] 1 % 100 :=
        Nat.ModEq.of_dvd (by norm_num : (100 : ℕ) ∣ 10 ^ (1 + 2)) hc
      have hg1 : g^[6] 1 % 100 = 1 := by decide
      have h100 : (10 : ℕ) ^ 2 = 100 := by norm_num
      have hf := hfix 2
      rw [h100] at hf
      have hlt2 := hlt 2
      rw [h100] at hlt2
      show s 1 % 10 ^ 2 = A 2 % 10 ^ 2
      rw [h100, Nat.mod_eq_of_lt hlt2]
      show 1 % 100 = A 2
      omega
    | succ k ih =>
      have hM : 1 ≤ 2 * k + 2 := by omega
      have e1 : s (6 * (k + 1) + 1) = g^[6] (s (6 * k + 1)) := by
        rw [hs, hs, show 6 * (k + 1) = 6 + 6 * k by ring, Function.iterate_add_apply]
      have c1 := contract (2 * k + 2) _ _ hM ih
      have hcompat : A (2 * k + 2 + 2) ≡ A (2 * k + 2) [MOD 10 ^ (2 * k + 2)] := by
        show A (2 * k + 2 + 2) % 10 ^ (2 * k + 2) = A (2 * k + 2) % 10 ^ (2 * k + 2)
        rw [← Nat.mod_mod_of_dvd (A (2 * k + 2 + 2)) (pow_dvd_pow 10 (Nat.le_succ (2 * k + 2))),
          hcomp (2 * k + 2 + 1), hcomp (2 * k + 2), Nat.mod_eq_of_lt (hlt _)]
      have c2 := contract (2 * k + 2) _ _ hM hcompat
      have c3 : g^[6] (A (2 * k + 2 + 2)) ≡ A (2 * k + 2 + 2) [MOD 10 ^ (2 * k + 2 + 2)] := by
        show g^[6] (A (2 * k + 2 + 2)) % 10 ^ (2 * k + 2 + 2) =
          A (2 * k + 2 + 2) % 10 ^ (2 * k + 2 + 2)
        rw [hfix, Nat.mod_eq_of_lt (hlt _)]
      rw [e1, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring]
      exact (c1.trans c2.symm).trans c3
  exact Eq.trans (key k) (Nat.mod_eq_of_lt (hlt _))
