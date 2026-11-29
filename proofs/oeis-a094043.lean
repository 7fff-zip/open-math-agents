import OMAStatements.S_oeis_a094043
import Mathlib

/-! `4` never occurs: appending it to a nonempty list gives a concatenation divisible by `2`,
the greedy first term is `1`, and an empty admissible set gives `step = 0`. -/

namespace DecimalNonmembers
open OMA.S_oeis_a094043

/-- A proper divisor shared with the base prevents a term from occurring. -/
theorem excluded (l : List ℕ) {d m : ℕ} (hd : d ∣ 10) (hd₁ : 1 < d)
    (hdm : d < m) (hm : d ∣ m) : step l ≠ m := by
  intro heq
  by_cases hs : {k | ok l k}.Nonempty
  · obtain h | hp := (heq ▸ Nat.sInf_mem hs : ok l m).2.2.2.2
    · rw [List.length_eq_zero_iff.1 h] at heq
      have : step [] ≤ 1 := Nat.sInf_le (show ok [] 1 by norm_num [ok])
      omega
    · simp only [cat, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
      rcases (Nat.dvd_prime hp).1 (dvd_add (dvd_mul_of_dvd_right
        (hd.trans (dvd_pow_self 10 (List.length_pos_iff.2 (Nat.digits_ne_nil_iff_ne_zero.2 (by omega))).ne')) _) hm) with h | h <;> omega
  · simp [step, Set.not_nonempty_iff_eq_empty.1 hs] at heq
    omega
end DecimalNonmembers

open OMA.S_oeis_a094043 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094043.main) := by
  intro h
  have hfour : (4 : ℕ) ∈ {m : ℕ | 1 ≤ m ∧ ∀ n ≥ 1, a n ≠ m} :=
    ⟨by decide, fun n _ => DecimalNonmembers.excluded (lst (n-1)) (d := 2)
      (by decide) (by decide) (by decide) (by decide)⟩
  rw [h] at hfour
  norm_num at hfour
