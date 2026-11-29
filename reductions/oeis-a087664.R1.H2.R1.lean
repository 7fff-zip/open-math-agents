import OMAReductions.R_oeis_a087664_R1

/-!
Reduction oeis-a087664.R1.H2.R1: the odd starts of A087664 (x -> x * floor(x) from n/4).

Every iterate has the form N/4, and b * floor(b) = N * (N / 4) / 4 with natural division, so the
orbit is an integer as soon as 4 divides the current N. Since N * (N / 4) mod 2^a depends only on
N mod 2^(a+2), the residue of the j-th N mod 4 depends only on n mod 2^(2+2j). Checking j ≤ 4 on
the odd residues mod 1024 settles 416 of the 512 odd classes. The 96 classes left open are split
in increasing order into H1..H4, 24 each.
-/

namespace OMA.R_oeis_a087664_R1_H2_R1

open OMA.S_oeis_a087664

/-- Open classes mod 1024, part 1 of 4 (24 classes). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n % 1024 ∈ ([5, 7, 13, 15, 29, 31, 37, 45, 47, 55, 71, 75, 77, 89, 103, 133, 135, 141, 143, 173, 175, 203, 213, 217] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Open classes mod 1024, part 2 of 4 (24 classes). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n % 1024 ∈ ([237, 261, 269, 271, 285, 287, 293, 295, 301, 311, 325, 331, 335, 345, 357, 389, 391, 397, 399, 421, 429, 431, 459, 469] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Open classes mod 1024, part 3 of 4 (24 classes). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → n % 1024 ∈ ([473, 487, 495, 517, 519, 527, 541, 543, 559, 567, 583, 587, 589, 601, 615, 645, 647, 655, 677, 685, 715, 725, 729, 743] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Open classes mod 1024, part 4 of 4 (24 classes). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n → n % 1024 ∈ ([749, 775, 781, 797, 799, 805, 807, 813, 815, 823, 837, 843, 847, 857, 869, 871, 909, 933, 943, 971, 981, 985, 999, 1007] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

lemma floor_quarter (N : ℕ) : ⌊((N : ℚ) / 4)⌋ = ((N / 4 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 := Nat.div_add_mod N 4
  have h2 := Nat.mod_lt N (show 4 > 0 by norm_num)
  have e : (N : ℚ) = 4 * ((N / 4 : ℕ) : ℚ) + ((N % 4 : ℕ) : ℚ) := by exact_mod_cast h1.symm
  have h3 : ((N % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast h2
  have h4 : (0 : ℚ) ≤ ((N % 4 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4), e]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4), e]; linarith

lemma b_eq (n : ℕ) : ∀ k : ℕ, b n k = (((fun N : ℕ => N * (N / 4))^[k] n : ℕ) : ℚ) / 4
  | 0 => rfl
  | k + 1 => by
    rw [b, b_eq n k, floor_quarter, Int.cast_natCast, Function.iterate_succ_apply']
    simp only [Nat.cast_mul]
    ring

lemma g_congr (a N M : ℕ) (h : N % 2 ^ (a + 2) = M % 2 ^ (a + 2)) :
    N * (N / 4) % 2 ^ a = M * (M / 4) % 2 ^ a := by
  have hp : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
  rw [hp] at h
  have e1 : N % 2 ^ a = M % 2 ^ a := by
    rw [← Nat.mod_mul_left_mod N 4 (2 ^ a), ← Nat.mod_mul_left_mod M 4 (2 ^ a), h]
  have e2 : N / 4 % 2 ^ a = M / 4 % 2 ^ a := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
  rw [Nat.mul_mod, e1, e2, ← Nat.mul_mod]

lemma iter_congr : ∀ j a N M : ℕ, N % 2 ^ (a + 2 * j) = M % 2 ^ (a + 2 * j) →
    (fun N : ℕ => N * (N / 4))^[j] N % 2 ^ a = (fun N : ℕ => N * (N / 4))^[j] M % 2 ^ a
  | 0, a, N, M, h => by simpa using h
  | j + 1, a, N, M, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply iter_congr j a
    have := g_congr (a + 2 * j) N M (by rw [show a + 2 * j + 2 = a + 2 * (j + 1) by ring]; exact h)
    exact this

lemma iter_mod (j r q : ℕ) (hj : j ≤ 4) :
    (fun N : ℕ => N * (N / 4))^[j] (r + 1024 * q) % 4 = (fun N : ℕ => N * (N / 4))^[j] r % 4 := by
  have := iter_congr j 2 (r + 1024 * q) r (by
    have hd : 2 ^ (2 + 2 * j) ∣ 1024 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨c, hc⟩ := hd
    rw [hc, mul_assoc, Nat.add_mul_mod_self_left])
  simpa using this

lemma reach (n j : ℕ) (h : (fun N : ℕ => N * (N / 4))^[j] n % 4 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  refine ⟨j, (c : ℤ), ?_⟩
  rw [b_eq, hc]
  push_cast
  ring

set_option maxRecDepth 100000 in
lemma cover : ∀ r : ℕ, r < 1024 →
    r % 2 = 0 ∨ r ∈ ([5, 7, 13, 15, 29, 31, 37, 45, 47, 55, 71, 75, 77, 89, 103, 133, 135, 141, 143, 173, 175, 203, 213, 217] : List ℕ) ∨
    r ∈ ([237, 261, 269, 271, 285, 287, 293, 295, 301, 311, 325, 331, 335, 345, 357, 389, 391, 397, 399, 421, 429, 431, 459, 469] : List ℕ) ∨
    r ∈ ([473, 487, 495, 517, 519, 527, 541, 543, 559, 567, 583, 587, 589, 601, 615, 645, 647, 655, 677, 685, 715, 725, 729, 743] : List ℕ) ∨
    r ∈ ([749, 775, 781, 797, 799, 805, 807, 813, 815, 823, 837, 843, 847, 857, 869, 871, 909, 933, 943, 971, 981, 985, 999, 1007] : List ℕ) ∨
    (fun N : ℕ => N * (N / 4))^[0] r % 4 = 0 ∨
    (fun N : ℕ => N * (N / 4))^[1] r % 4 = 0 ∨
    (fun N : ℕ => N * (N / 4))^[2] r % 4 = 0 ∨
    (fun N : ℕ => N * (N / 4))^[3] r % 4 = 0 ∨
    (fun N : ℕ => N * (N / 4))^[4] r % 4 = 0 := by
  decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a087664_R1.H2
  intro n hn hodd
  have hsplit := Nat.mod_add_div n 1024
  have step : ∀ j, j ≤ 4 → (fun N : ℕ => N * (N / 4))^[j] (n % 1024) % 4 = 0 →
      ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
    intro j hj hz
    have e := iter_mod j (n % 1024) (n / 1024) hj
    rw [hsplit] at e
    exact reach n j (e.trans hz)
  have hr : n % 1024 % 2 = 1 := by
    rcases hodd with ⟨t, ht⟩; omega
  rcases cover (n % 1024) (Nat.mod_lt _ (by norm_num)) with
    h | h | h | h | h | h | h | h | h | h
  · omega
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h
  · exact step 0 (by norm_num) h
  · exact step 1 (by norm_num) h
  · exact step 2 (by norm_num) h
  · exact step 3 (by norm_num) h
  · exact step 4 (by norm_num) h

end OMA.R_oeis_a087664_R1_H2_R1
