import OMAStatements.S_oeis_a120275
import Mathlib

-- Reduction oeis-a120275.R1 of A120275: Smallest prime factor of the odd Catalan number A038003(n).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A120275: base-3 digits of `2 ^ n - 1` — a verified prefix, residue kills, and the open core

The conjecture says that for `n ≥ 2` the base-3 expansion of `2 ^ n - 1` avoids the digit `2`
only for `n = 2, 5, 8`. Proved here:

* the three exceptional values and the small cases `n < 9`;
* every `n` with `9 ≤ n < 10000`, by a kernel check (`checked`);
* every `n` for which the lowest 12 base-3 digits of `2 ^ n - 1` contain a `2`. These lowest
  digits depend only on `n` modulo `2 * 3 ^ 11 = 354294`, because `2 ^ (2 * 3 ^ l) ≡ 1` modulo
  `3 ^ (l + 1)` (lemma `per`). So whole residue classes of `n` are settled at once.

What is left (`H1`, `H2`) is the conjecture for those `n ≥ 10000` whose residue class modulo
`354294` gives lowest 12 digits free of `2` (numerically, 4096 of the 354294 classes, about 1.2%).
-/

namespace TernaryTwo

/-- A base-3 digit `2` at position `j` is a member of the digit list. -/
lemma mem_of_digit (j : ℕ) : ∀ x : ℕ, x / 3 ^ j % 3 = 2 → 2 ∈ Nat.digits 3 x := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp at h
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons]
      left
      simpa using h.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp at h
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons]
      right
      apply ih
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']

/-- A member `2` of the digit list sits at some position `j` with `3 ^ j ≤ y`. -/
lemma exists_digit : ∀ y : ℕ, 2 ∈ Nat.digits 3 y → ∃ j, 3 ^ j ≤ y ∧ y / 3 ^ j % 3 = 2 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro h
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp at h
    · rw [Nat.digits_def' (by decide) hy, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, by rw [pow_zero]; exact hy, by simpa using h.symm⟩
      · obtain ⟨j, hj1, hj2⟩ := ih (y / 3) (Nat.div_lt_self hy (by norm_num)) h
        refine ⟨j + 1, ?_, ?_⟩
        · rw [pow_succ]
          exact (Nat.le_div_iff_mul_le (by norm_num)).mp hj1
        · rwa [pow_succ', ← Nat.div_div_eq_div_mul]

/-- The digit at position `p` is unchanged by reduction modulo a higher power of `3`. -/
lemma digMod (x p K : ℕ) (hp : p < K) : x % 3 ^ K / 3 ^ p % 3 = x / 3 ^ p % 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = p + (d + 1) := ⟨K - p - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 3 (3 ^ d))]

/-- A digit `2` among the lowest `K` base-3 digits of `x` is a digit `2` of `x`. -/
lemma mem_of_mod (x K : ℕ) (h : 2 ∈ Nat.digits 3 (x % 3 ^ K)) : 2 ∈ Nat.digits 3 x := by
  obtain ⟨j, hj1, hj2⟩ := exists_digit _ h
  have hjK : j < K := by
    by_contra hc0
    have hc : K ≤ j := Nat.le_of_not_lt hc0
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 3) hc
    have h4 := Nat.mod_lt x (by positivity : 0 < 3 ^ K)
    omega
  rw [digMod x j K hjK] at hj2
  exact mem_of_digit j x hj2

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

/-- The same for `2 ^ n - 1`. -/
lemma subK (K n : ℕ) :
    (2 ^ n - 1) % 3 ^ (K + 1) = (2 ^ (n % (2 * 3 ^ K)) - 1) % 3 ^ (K + 1) := by
  have h := perK K n
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 2 ^ (n % (2 * 3 ^ K)) := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  have e2 : 2 ^ (n % (2 * 3 ^ K)) = (2 ^ (n % (2 * 3 ^ K)) - 1) + 1 := by omega
  rw [e1, e2] at h
  exact Nat.ModEq.add_right_cancel' 1 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The verified prefix: for `9 ≤ n < 10000`, `2 ^ n - 1` has a base-3 digit `2`. -/
lemma checked (n : ℕ) (h9 : 9 ≤ n) (hn : n < 10000) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  let rz : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
    (fun _ next x => decide (x % 3 = 2) || next (x / 3))
  have rzs (s x : ℕ) (hr : rz s x = true) : ∃ j, x / 3 ^ j % 3 = 2 := by
    induction s generalizing x with
    | zero =>
      change false = true at hr
      cases hr
    | succ s ih =>
      change (decide (x % 3 = 2) || rz s (x / 3)) = true at hr
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · exact ⟨0, by simpa using of_decide_eq_true h1⟩
      · obtain ⟨j, a⟩ := ih _ h2
        exact ⟨j + 1, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
  let chk : ℕ → Bool := Nat.rec true (fun m prev => rz 100 (2 ^ (m + 9) - 1) && prev)
  have chks (M : ℕ) (hc : chk M = true) (m : ℕ) (hm : m < M) :
      rz 100 (2 ^ (m + 9) - 1) = true := by
    induction M with
    | zero => omega
    | succ M ih =>
      change (rz 100 (2 ^ (M + 9) - 1) && chk M) = true at hc
      rw [Bool.and_eq_true] at hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact ih hc.2 h
      · subst h
        exact hc.1
  have hall : chk 9991 = true := by
    dsimp only [chk, rz]
    decide +kernel
  obtain ⟨j, hj⟩ := rzs 100 (2 ^ (n - 9 + 9) - 1) (chks 9991 hall (n - 9) (by omega))
  rw [show n - 9 + 9 = n by omega] at hj
  exact mem_of_digit j _ hj

end TernaryTwo

namespace OMA.R_oeis_a120275_R1

/-- The open core on the range `10000 ≤ n ≤ 10 ^ 9`: if the lowest 12 base-3 digits of
`2 ^ n - 1` (determined by `n` modulo `2 * 3 ^ 11`) contain no `2`, a higher digit is `2`. -/
def H1 : Prop := ∀ n : ℕ, 10000 ≤ n → n ≤ 10 ^ 9 →
  2 ∉ Nat.digits 3 ((2 ^ (n % (2 * 3 ^ 11)) - 1) % 3 ^ 12) → 2 ∈ Nat.digits 3 (2 ^ n - 1)

/-- The open core on the tail `n > 10 ^ 9`, with the same residue condition. -/
def H2 : Prop := ∀ n : ℕ, 10 ^ 9 < n →
  2 ∉ Nat.digits 3 ((2 ^ (n % (2 * 3 ^ 11)) - 1) % 3 ^ 12) → 2 ∈ Nat.digits 3 (2 ^ n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120275.main := by
  intro h1 h2
  show {n : ℕ | 2 ≤ n ∧ 2 ∉ Nat.digits 3 (2 ^ n - 1)} = {2, 5, 8}
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hne
    apply hnd
    by_cases hlt : n < 9
    · interval_cases n <;> first | (exfalso; omega) | decide
    · by_cases hle : n < 10000
      · exact TernaryTwo.checked n (by omega) hle
      · by_cases hres : 2 ∈ Nat.digits 3 ((2 ^ (n % (2 * 3 ^ 11)) - 1) % 3 ^ 12)
        · have e : (2 ^ n - 1) % 3 ^ 12 = (2 ^ (n % (2 * 3 ^ 11)) - 1) % 3 ^ 12 :=
            TernaryTwo.subK 11 n
          rw [← e] at hres
          exact TernaryTwo.mem_of_mod _ 12 hres
        · by_cases hb : n ≤ 10 ^ 9
          · exact h1 n (by omega) hb hres
          · exact h2 n (by omega) hres
  · rintro (rfl | rfl | rfl) <;> exact ⟨by norm_num, by decide⟩

end OMA.R_oeis_a120275_R1
