import OMAStatements.S_oeis_a102483
import Mathlib

-- Reduction oeis-a102483.R1 of A102483: Numbers k such that 2^k contains no zeros in base 3.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A102483: base-3 digits of `2 ^ k` — a verified prefix, residue kills, and the open core

The conjecture says that the base-3 expansion of `2 ^ k` avoids the digit `0` only for
`k = 0, 1, 2, 3, 4, 15`. Proved here:

* the six exceptional values and the small cases `k < 16`;
* every `k` with `16 ≤ k < 10000`, by a kernel check (`checked`);
* every `k ≥ 32` for which one of the lowest 20 base-3 digits of `2 ^ k` is `0`. These lowest
  digits depend only on `k` modulo `2 * 3 ^ 19`, because `2 ^ (2 * 3 ^ l) ≡ 1` modulo
  `3 ^ (l + 1)` (lemma `per`), and for `k ≥ 32` they are genuine digits (no leading-zero issue,
  since `2 ^ k ≥ 3 ^ 20`). So whole residue classes of `k` are settled at once.

What is left (`H1`, `H2`) is the conjecture for those `k ≥ 10000` whose residue class modulo
`2 * 3 ^ 19` gives lowest 20 digits all nonzero (since `2` is a primitive root modulo `3 ^ 20`,
these are `2 ^ 20` of the `2 * 3 ^ 19` classes, about 0.045%).
-/

namespace TernaryZero

/-- A base-3 digit `0` at a position `j` below the leading digit is a member of the digit list. -/
lemma mem_of_digit (j : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ j → x / 3 ^ j % 3 = 0 →
    0 ∈ Nat.digits 3 x := by
  induction j with
  | zero =>
    intro x hp h
    have hx0 : 0 < x := by simpa using hp
    rw [Nat.digits_def' (by decide) hx0, List.mem_cons]
    left
    simpa using h.symm
  | succ j ih =>
    intro x hp h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp at hp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons]
      right
      apply ih
      · rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · rwa [Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digit at position `p` is unchanged by reduction modulo a higher power of `3`. -/
lemma digMod (x p K : ℕ) (hp : p < K) : x % 3 ^ K / 3 ^ p % 3 = x / 3 ^ p % 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = p + (d + 1) := ⟨K - p - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 3 (3 ^ d))]

/-- `2 ^ (2 * 3 ^ l) ≡ 1` modulo `3 ^ (l + 1)`. -/
lemma per (l : ℕ) : 2 ^ (2 * 3 ^ l) ≡ 1 [MOD 3 ^ (l + 1)] := by
  induction l with
  | zero => decide
  | succ l ih =>
    have h1 : 1 ≤ 2 ^ (2 * 3 ^ l) := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h1).mp ih.symm
    have ha : 2 ^ (2 * 3 ^ l) = 1 + 3 ^ (l + 1) * c := by omega
    have e : 2 ^ (2 * 3 ^ (l + 1)) =
        1 + 3 ^ (l + 1 + 1) * (c + 3 ^ l * 3 * c ^ 2 + (3 ^ l) ^ 2 * 3 * c ^ 3) := by
      rw [show 2 * 3 ^ (l + 1) = 2 * 3 ^ l * 3 by ring, pow_mul, ha]
      ring
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3 ^ (l + 1 + 1)) _)).add_left 1

/-- `2 ^ n` modulo `3 ^ (K + 1)` depends only on `n` modulo `2 * 3 ^ K`. -/
lemma perK (K n : ℕ) : 2 ^ n ≡ 2 ^ (n % (2 * 3 ^ K)) [MOD 3 ^ (K + 1)] := by
  have := ((per K).pow (n / (2 * 3 ^ K))).mul_left (2 ^ (n % (2 * 3 ^ K)))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at this
  exact this

/-- Residue kill: for `n ≥ 32`, a digit `0` among the lowest 20 base-3 digits of
`2 ^ (n % (2 * 3 ^ 19))` (taken modulo `3 ^ 20`) is a digit `0` of `2 ^ n`. -/
lemma kill (n j : ℕ) (hn : 32 ≤ n) (hj : j < 20)
    (h : 2 ^ (n % (2 * 3 ^ 19)) % 3 ^ 20 / 3 ^ j % 3 = 0) : 0 ∈ Nat.digits 3 (2 ^ n) := by
  have e : 2 ^ n % 3 ^ 20 = 2 ^ (n % (2 * 3 ^ 19)) % 3 ^ 20 := perK 19 n
  rw [← e, digMod (2 ^ n) j 20 hj] at h
  apply mem_of_digit j _ _ h
  apply Nat.div_pos _ (by positivity)
  calc 3 ^ j ≤ 3 ^ 20 := Nat.pow_le_pow_right (by norm_num) hj.le
    _ ≤ 2 ^ 32 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The verified prefix: for `16 ≤ n < 10000`, `2 ^ n` has a base-3 digit `0`. -/
lemma checked (n : ℕ) (h16 : 16 ≤ n) (hn : n < 10000) : 0 ∈ Nat.digits 3 (2 ^ n) := by
  let rz : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
    (fun _ next x => (decide (x % 3 = 0) && decide (0 < x)) || next (x / 3))
  have rzs (s x : ℕ) (hr : rz s x = true) : ∃ j, 0 < x / 3 ^ j ∧ x / 3 ^ j % 3 = 0 := by
    induction s generalizing x with
    | zero =>
      change false = true at hr
      cases hr
    | succ s ih =>
      change ((decide (x % 3 = 0) && decide (0 < x)) || rz s (x / 3)) = true at hr
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · rw [Bool.and_eq_true] at h1
        exact ⟨0, by simpa using of_decide_eq_true h1.2, by simpa using of_decide_eq_true h1.1⟩
      · obtain ⟨j, a, b⟩ := ih _ h2
        refine ⟨j + 1, ?_, ?_⟩
        · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
        · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
  let chk : ℕ → Bool := Nat.rec true (fun m prev => rz 100 (2 ^ (m + 16)) && prev)
  have chks (M : ℕ) (hc : chk M = true) (m : ℕ) (hm : m < M) :
      rz 100 (2 ^ (m + 16)) = true := by
    induction M with
    | zero => omega
    | succ M ih =>
      change (rz 100 (2 ^ (M + 16)) && chk M) = true at hc
      rw [Bool.and_eq_true] at hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact ih hc.2 h
      · subst h
        exact hc.1
  have hall : chk 9984 = true := by
    dsimp only [chk, rz]
    decide +kernel
  obtain ⟨j, hj1, hj2⟩ := rzs 100 (2 ^ (n - 16 + 16)) (chks 9984 hall (n - 16) (by omega))
  rw [show n - 16 + 16 = n by omega] at hj1 hj2
  exact mem_of_digit j _ hj1 hj2

end TernaryZero

namespace OMA.R_oeis_a102483_R1

/-- The open core on the range `10000 ≤ k ≤ 10 ^ 9`: if the lowest 20 base-3 digits of `2 ^ k`
(determined by `k` modulo `2 * 3 ^ 19`) are all nonzero, a higher digit is `0`. -/
def H1 : Prop := ∀ k : ℕ, 10000 ≤ k → k ≤ 10 ^ 9 →
  (∀ j < 20, 2 ^ (k % (2 * 3 ^ 19)) % 3 ^ 20 / 3 ^ j % 3 ≠ 0) → 0 ∈ Nat.digits 3 (2 ^ k)

/-- The open core on the tail `k > 10 ^ 9`, with the same residue condition. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  (∀ j < 20, 2 ^ (k % (2 * 3 ^ 19)) % 3 ^ 20 / 3 ^ j % 3 ≠ 0) → 0 ∈ Nat.digits 3 (2 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102483.main := by
  intro h1 h2
  show {k : ℕ | 0 ∉ Nat.digits 3 (2 ^ k)} = ({0, 1, 2, 3, 4, 15} : Set ℕ)
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hnd
    by_contra hne
    apply hnd
    by_cases hlt : n < 16
    · interval_cases n <;> first | (exfalso; omega) | decide
    · by_cases hle : n < 10000
      · exact TernaryZero.checked n (by omega) hle
      · by_cases hres : ∀ j < 20, 2 ^ (n % (2 * 3 ^ 19)) % 3 ^ 20 / 3 ^ j % 3 ≠ 0
        · by_cases hb : n ≤ 10 ^ 9
          · exact h1 n (by omega) hb hres
          · exact h2 n (by omega) hres
        · obtain ⟨j, hj, hz⟩ :
              ∃ j, j < 20 ∧ 2 ^ (n % (2 * 3 ^ 19)) % 3 ^ 20 / 3 ^ j % 3 = 0 := by
            by_contra hc
            exact hres fun j hj hz => hc ⟨j, hj, hz⟩
          exact TernaryZero.kill n j (by omega) hj hz
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end OMA.R_oeis_a102483_R1
