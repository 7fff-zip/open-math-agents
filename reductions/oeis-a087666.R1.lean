import OMAStatements.S_oeis_a087666

/-!
Reduction oeis-a087666.R1 of A087666 (iterate x -> x * floor(x) from n/3).

Every iterate has the form N/3: if b = N/3 then b * floor(b) = N * (N / 3) / 3, using natural
division. So the orbit is an integer as soon as 3 divides the current N. The residue of the next
N mod 9 depends only on N mod 27, and that of the one after mod 3 only on N mod 9. This settles
n mod 27 in 19 of the 27 classes: multiples of 3 (zero steps), n = 1, 2, 10, 11, 19, 20 (one step)
and n = 14, 22, 25, 26 (two steps). The eight classes left (4, 13, 7, 16 and 5, 23, 8, 17 mod 27)
are H1 and H2, and the averaged-step asymptotic clause of the conjecture is H3.
-/

namespace OMA.R_oeis_a087666_R1

open OMA.S_oeis_a087666

/-- The classes n = 4, 7, 13, 16 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  (n % 27 = 4 ∨ n % 27 = 7 ∨ n % 27 = 13 ∨ n % 27 = 16) → ∃ k : ℕ, (b n k).den = 1

/-- The classes n = 5, 8, 17, 23 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  (n % 27 = 5 ∨ n % 27 = 8 ∨ n % 27 = 17 ∨ n % 27 = 23) → ∃ k : ℕ, (b n k).den = 1

/-- The asymptotic clause: the step counts average to 2 with square-root error. -/
def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →
  |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)

lemma floor_third (N : ℕ) : ⌊((N : ℚ) / 3)⌋ = ((N / 3 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 := Nat.div_add_mod N 3
  have h2 := Nat.mod_lt N (show 3 > 0 by norm_num)
  have e : (N : ℚ) = 3 * ((N / 3 : ℕ) : ℚ) + ((N % 3 : ℕ) : ℚ) := by exact_mod_cast h1.symm
  have h3 : ((N % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast h2
  have h4 : (0 : ℚ) ≤ ((N % 3 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3), e]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3), e]; linarith

lemma step_third (N : ℕ) :
    ((N : ℚ) / 3) * (⌊((N : ℚ) / 3)⌋ : ℚ) = ((N * (N / 3) : ℕ) : ℚ) / 3 := by
  rw [floor_third, Int.cast_natCast, Nat.cast_mul]
  ring

lemma b_eq (n : ℕ) : ∀ k : ℕ, b n k = (((fun N : ℕ => N * (N / 3))^[k] n : ℕ) : ℚ) / 3
  | 0 => rfl
  | k + 1 => by
    rw [b, b_eq n k, step_third, Function.iterate_succ_apply']

lemma den_third (N : ℕ) (h : N % 3 = 0) : (((N : ℕ) : ℚ) / 3).den = 1 := by
  obtain ⟨k, hk⟩ : 3 ∣ N := Nat.dvd_of_mod_eq_zero h
  subst hk
  have : (((3 * k : ℕ) : ℚ) / 3) = ((k : ℕ) : ℚ) := by push_cast; ring
  rw [this]
  exact Rat.den_natCast k

lemma N_mod9 (N : ℕ) : N * (N / 3) % 9 = N % 27 * (N % 27 / 3) % 9 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 27)]
  have e1 : N % 9 = N % 27 % 9 := by omega
  have e2 : (N / 3) % 9 = (N % 27 / 3) % 9 := by omega
  rw [e1, e2]

lemma N_mod3 (N : ℕ) : N * (N / 3) % 3 = N % 9 * (N % 9 / 3) % 3 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 9)]
  have e1 : N % 3 = N % 9 % 3 := by omega
  have e2 : (N / 3) % 3 = (N % 9 / 3) % 3 := by omega
  rw [e1, e2]

lemma zero_steps (n : ℕ) (h : n % 3 = 0) : ∃ k : ℕ, (b n k).den = 1 :=
  ⟨0, by rw [b_eq]; exact den_third _ h⟩

lemma one_step (n : ℕ) (h : n * (n / 3) % 3 = 0) : ∃ k : ℕ, (b n k).den = 1 :=
  ⟨1, by rw [b_eq]; exact den_third _ h⟩

lemma two_steps (n : ℕ) (h : n * (n / 3) * (n * (n / 3) / 3) % 3 = 0) :
    ∃ k : ℕ, (b n k).den = 1 :=
  ⟨2, by rw [b_eq]; exact den_third _ h⟩

theorem part_one (h1 : H1) (h2 : H2) : ∀ n : ℕ, 6 ≤ n → ∃ k : ℕ, (b n k).den = 1 := by
  intro n hn
  have hm9 := N_mod9 n
  have hm3a := N_mod3 n
  have hm3 := N_mod3 (n * (n / 3))
  have hr : n % 27 < 27 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 27 = s at hm9 hr
  interval_cases s
  all_goals first
    | exact zero_steps n (by omega)
    | exact h1 n hn (by omega)
    | exact h2 n hn (by omega)
    | (apply one_step; omega)
    | (norm_num at hm9; rw [hm9] at hm3; norm_num at hm3; exact two_steps n hm3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a087666.main :=
  fun h1 h2 h3 => ⟨part_one h1 h2, h3⟩

end OMA.R_oeis_a087666_R1
