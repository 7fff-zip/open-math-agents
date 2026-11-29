import OMAStatements.S_oeis_a087665

/-!
Reduction oeis-a087665.R1 of A087665 (approximate squaring `b ↦ b * ⌊b⌋` from `n/4`).

If `b = N/4` with `4 ∤ N`, then `⌊b⌋ = N / 4` (natural division) and the next term is `g N / 4`
with `g N = N * (N / 4)`, so the orbit stays of the form `N/4` until `4 ∣ N`, when the term is an
integer. The residue of `g N` modulo `4^k` depends only on `N` modulo `4^(k+1)`. Hence the residue
of `n` modulo `4^5 = 1024` decides whether one of the first five numerators is divisible by `4`.
This happens for 912 of the 1024 classes, which are proved here. The 112 classes left are
grouped into `H1` (n ≡ 5 (mod 8), 40 classes), `H2` (n ≡ 1 (mod 8), 8), `H3` (n ≡ 2 (mod 4), 16)
and `H4` (n ≡ 3 (mod 4), 48), all modulo 1024.
-/

namespace OMA.R_oeis_a087665_R1

open OMA.S_oeis_a087665

/-- The 40 classes modulo 1024 with `n ≡ 5 (mod 8)` left open. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({5, 13, 29, 37, 45, 77, 133, 141, 173, 213, 237, 261, 269, 285, 293, 301, 325, 357, 389, 397, 421, 429, 469, 517, 541, 589, 645, 677, 685, 725, 749, 781, 797, 805, 813, 837, 869, 909, 933, 981} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

/-- The 8 classes modulo 1024 with `n ≡ 1 (mod 8)` left open. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({89, 217, 345, 473, 601, 729, 857, 985} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

/-- The 16 classes modulo 1024 with `n ≡ 2 (mod 4)` left open. -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({6, 70, 134, 198, 262, 326, 390, 454, 518, 582, 646, 710, 774, 838, 902, 966} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

/-- The 48 classes modulo 1024 with `n ≡ 3 (mod 4)` left open. -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({7, 15, 31, 47, 55, 71, 75, 103, 135, 143, 175, 203, 271, 287, 295, 311, 331, 335, 391, 399, 431, 459, 487, 495, 519, 527, 543, 559, 567, 583, 587, 615, 647, 655, 715, 743, 775, 799, 807, 815, 823, 843, 847, 871, 943, 971, 999, 1007} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

/-- The numerator map: `b = N/4` goes to `g N / 4`. -/
private def g (N : ℕ) : ℕ := N * (N / 4)

/-- Residue test: `decided K r` says one of the first `K` numerators is divisible by `4`,
using only `r = n % 4^K`. -/
private def decided : ℕ → ℕ → Bool
  | 0, _ => false
  | K + 1, r => r % 4 == 0 || decided K (g r % 4 ^ K)

lemma g_mod (N K : ℕ) : g N % 4 ^ K = g (N % 4 ^ (K + 1)) % 4 ^ K := by
  unfold g
  have h1 : N % 4 ^ K = N % 4 ^ (K + 1) % 4 ^ K := by
    rw [Nat.mod_mod_of_dvd]; exact pow_dvd_pow 4 (Nat.le_succ K)
  have h2 : (N / 4) % 4 ^ K = (N % 4 ^ (K + 1) / 4) % 4 ^ K := by
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

lemma decided_sound : ∀ K N : ℕ, decided K (N % 4 ^ K) = true →
    ∃ i : ℕ, i < K ∧ 4 ∣ g^[i] N := by
  intro K
  induction K with
  | zero => intro N h; simp [decided] at h
  | succ K ih =>
    intro N h
    simp only [decided, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      have : N % 4 = 0 := by
        rw [← h, pow_succ, Nat.mod_mul_left_mod]
      exact Nat.dvd_of_mod_eq_zero this
    · rw [← g_mod] at h
      obtain ⟨i, hi, hd⟩ := ih (g N) h
      exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]; exact hd⟩

lemma floor_fourth (N : ℕ) : ⌊((N : ℚ) / 4)⌋ = ((N / 4 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod N 4
  have hr : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hq : ((N : ℕ) : ℚ) = 4 * ((N / 4 : ℕ) : ℚ) + ((N % 4 : ℕ) : ℚ) := by exact_mod_cast h.symm
  have hr' : ((N % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((N % 4 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [hq]; linarith
  · rw [hq]; linarith

lemma b_step (n k N : ℕ) (h : b n k = (N : ℚ) / 4) : b n (k + 1) = (g N : ℚ) / 4 := by
  rw [b, h, floor_fourth]
  simp only [Int.cast_natCast, g, Nat.cast_mul]
  ring

lemma reach_of_iter (n : ℕ) : ∀ i k N : ℕ, b n k = (N : ℚ) / 4 → 4 ∣ g^[i] N →
    ∃ k' : ℕ, (b n k').den = 1 := by
  intro i
  induction i with
  | zero =>
    intro k N hb hd
    obtain ⟨c, hc⟩ := hd
    refine ⟨k, ?_⟩
    simp only [Function.iterate_zero, id] at hc
    rw [hb, hc]
    have e : ((4 * c : ℕ) : ℚ) / 4 = ((c : ℕ) : ℚ) := by push_cast; ring
    rw [e]
    exact Rat.den_natCast c
  | succ i ih =>
    intro k N hb hd
    rw [Function.iterate_succ_apply] at hd
    exact ih (k + 1) (g N) (b_step n k N hb) hd

lemma residues : ∀ r < 1024, decided 5 r = false →
    r ∈ ({5, 13, 29, 37, 45, 77, 133, 141, 173, 213, 237, 261, 269, 285, 293, 301, 325, 357, 389, 397, 421, 429, 469, 517, 541, 589, 645, 677, 685, 725, 749, 781, 797, 805, 813, 837, 869, 909, 933, 981} : Finset ℕ) ∨
    r ∈ ({89, 217, 345, 473, 601, 729, 857, 985} : Finset ℕ) ∨
    r ∈ ({6, 70, 134, 198, 262, 326, 390, 454, 518, 582, 646, 710, 774, 838, 902, 966} : Finset ℕ) ∨
    r ∈ ({7, 15, 31, 47, 55, 71, 75, 103, 135, 143, 175, 203, 271, 287, 295, 311, 331, 335, 391, 399, 431, 459, 487, 495, 519, 527, 543, 559, 567, 583, 587, 615, 647, 655, 715, 743, 775, 799, 807, 815, 823, 843, 847, 871, 943, 971, 999, 1007} : Finset ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087665.main := by
  intro h1 h2 h3 h4 n hn
  cases hd : decided 5 (n % 4 ^ 5) with
  | true =>
    obtain ⟨i, -, hi⟩ := decided_sound 5 n hd
    exact reach_of_iter n i 0 n (by rfl) hi
  | false =>
    have hr : n % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
    rcases residues (n % 1024) hr (by simpa using hd) with h | h | h | h
    · exact h1 n hn h
    · exact h2 n hn h
    · exact h3 n hn h
    · exact h4 n hn h

end OMA.R_oeis_a087665_R1
