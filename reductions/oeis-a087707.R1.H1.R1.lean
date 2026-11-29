import OMAReductions.R_oeis_a087707_R1

/-!
# Reduction oeis-a087707.R1.H1.R1

The step covers 32 classes mod 729 (iterating x to 5/3 ceil(x) from n). With g(k) = (5k + 2) / 3,
g^j(19683 q + r) = 5^j 3^(9-j) q + g^j(r) for j at most 9, so whether 3 divides g^j(n) for j < 9
depends only on n mod 3^9. Whenever 3 divides some g^j(n) with j < 9, the (j+1)-th iterate is an
integer above n; this settles 608 of the 864 lifted classes mod 3^9. What is left are the classes
where none of g^0(n), ..., g^8(n) is divisible by 3 (256 classes mod 3^9), split by n mod 9.
-/

namespace OMA.R_oeis_a087707_R1_H1_R1

/-- The classes of the step with `n ≡ 1 (mod 9)` on which none of the first nine iterates of
`g` at `n mod 3^9` is divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373,
    379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} :
      Finset ℕ) → n % 9 = 1 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- The classes of the step with `n ≡ 4 (mod 9)` on which none of the first nine iterates of
`g` at `n mod 3^9` is divisible by 3. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373,
    379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} :
      Finset ℕ) → n % 9 = 4 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

theorem ceil_g (k : ℕ) : ⌈(5 / 3 : ℚ) * (k : ℚ)⌉ = (((5 * k + 2) / 3 : ℕ) : ℤ) := by
  have h1 : 5 * k ≤ 3 * ((5 * k + 2) / 3) := by omega
  have h2 : 3 * ((5 * k + 2) / 3) < 5 * k + 3 := by omega
  have h1' : (5 : ℚ) * k ≤ 3 * (((5 * k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : (3 : ℚ) * (((5 * k + 2) / 3 : ℕ) : ℚ) < 5 * k + 3 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith

theorem iter_f (n : ℕ) : ∀ m : ℕ,
    OMA.S_oeis_a087707.f^[m + 1] (n : ℚ) =
      5 / 3 * (((fun k : ℕ => (5 * k + 2) / 3)^[m] n : ℕ) : ℚ) := by
  intro m
  induction m with
  | zero => simp [OMA.S_oeis_a087707.f]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [OMA.S_oeis_a087707.f, ceil_g, Int.cast_natCast]

theorem iter_ge (n : ℕ) : ∀ j : ℕ, n ≤ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    omega

theorem iter_periodic (q r : ℕ) : ∀ j : ℕ, j ≤ 9 →
    (fun k : ℕ => (5 * k + 2) / 3)^[j] (19683 * q + r) =
      5 ^ j * 3 ^ (9 - j) * q + (fun k : ℕ => (5 * k + 2) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 5 ^ j * 3 ^ (9 - j) * q = 3 * (5 ^ j * 3 ^ (9 - (j + 1)) * q) := by
      have e : 9 - j = (9 - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 5 ^ (j + 1) * 3 ^ (9 - (j + 1)) * q = 5 * (5 ^ j * 3 ^ (9 - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 5 ^ j * 3 ^ (9 - (j + 1)) * q = A
    generalize (fun k : ℕ => (5 * k + 2) / 3)^[j] r = B
    omega

theorem settle (n j : ℕ) (hn : 1 ≤ n) (hj : j < 9)
    (hdiv : (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 = 0) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  have hn' : n = 19683 * (n / 19683) + n % 19683 := (Nat.div_add_mod n 19683).symm
  have hp := iter_periodic (n / 19683) (n % 19683) j (by omega)
  rw [← hn'] at hp
  have h3 : 3 ∣ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
    rw [hp]
    have : 3 ∣ 3 ^ (9 - j) := dvd_pow_self 3 (by omega)
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) (Nat.dvd_of_mod_eq_zero hdiv)
  obtain ⟨t, ht⟩ := h3
  have hge := iter_ge n j
  refine ⟨j + 1, ?_, ?_⟩
  · rw [iter_f, ht]
    have : (5 / 3 : ℚ) * ((3 * t : ℕ) : ℚ) = ((5 * t : ℕ) : ℚ) := by push_cast; ring
    rw [this, Rat.den_natCast]
  · rw [iter_f, ht]
    have h4 : n < 5 * t := by omega
    have h5 : (n : ℚ) < (5 * t : ℕ) := by exact_mod_cast h4
    push_cast at h5 ⊢
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a087707_R1.H1
  intro n hn hmem
  by_cases hall : ∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0
  · have h9 : n % 9 = 1 ∨ n % 9 = 4 := by
      have hm : n % 729 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)
      rw [← hm]
      generalize n % 729 = s at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    rcases h9 with h | h
    · exact h1 n hn hmem h hall
    · exact h2 n hn hmem h hall
  · push Not at hall
    obtain ⟨j, hj, hdiv⟩ := hall
    exact settle n j hn hj hdiv

end OMA.R_oeis_a087707_R1_H1_R1
