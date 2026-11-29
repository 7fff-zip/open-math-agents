import OMAStatements.S_oeis_a087676

/-!
Reduction oeis-a087676.R1 of A087676 (the recurrence `b ↦ (n/3) * ⌊b⌋` from `n/3`).

Every term has the form `n * c / 3` with `c 0 = 1` and `c (k+1) = n * c k / 3` (natural division),
because `⌊n * c / 3⌋ = n * c / 3`. The term is an integer as soon as `3 ∣ n * c k`. The residue of
`c (k+1)` modulo `3^j` depends only on `n * c k` modulo `3^(j+1)`, so the residue of `n` modulo
`3^6 = 729` decides whether one of the first six products `n * c k` is divisible by `3`. This
happens for 665 of the 729 classes, which are proved here. The 64 classes left are grouped by `n`
modulo `9` into `H1` (`n ≡ 4`), `H2` (`n ≡ 5`), `H3` (`n ≡ 7`) and `H4` (`n ≡ 8`), each with 16
classes modulo 729.
-/

namespace OMA.R_oeis_a087676_R1

open OMA.S_oeis_a087676

/-- The 16 classes modulo 729 with `n ≡ 4 (mod 9)` left open. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({4, 13, 40, 193, 202, 247, 256, 274, 328, 337, 445, 517, 526, 571, 580, 679} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 5 (mod 9)` left open. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({5, 23, 167, 248, 275, 293, 356, 374, 428, 509, 518, 536, 599, 617, 653, 671} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 7 (mod 9)` left open. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({34, 61, 124, 196, 277, 313, 385, 439, 448, 475, 547, 556, 610, 628, 691, 718} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 8 (mod 9)` left open. -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({17, 179, 197, 251, 260, 314, 359, 413, 422, 440, 476, 494, 557, 602, 656, 719} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Residue test on `r = n % 3^K` and `c = c k % 3^K`. -/
private def decided : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | K + 1, r, c => r * c % 3 == 0 || decided K (r % 3 ^ K) (r * c % 3 ^ (K + 1) / 3 % 3 ^ K)

lemma next_mod (n c K : ℕ) :
    (n * c / 3) % 3 ^ K = (n % 3 ^ (K + 1)) * (c % 3 ^ (K + 1)) % 3 ^ (K + 1) / 3 % 3 ^ K := by
  rw [← Nat.mul_mod, pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]

lemma decided_sound (n : ℕ) : ∀ K c : ℕ, decided K (n % 3 ^ K) (c % 3 ^ K) = true →
    ∃ i : ℕ, i < K ∧ 3 ∣ n * (fun x => n * x / 3)^[i] c := by
  intro K
  induction K with
  | zero => intro c h; simp [decided] at h
  | succ K ih =>
    intro c h
    simp only [decided, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      show 3 ∣ n * c
      have e1 : n % 3 = n % 3 ^ (K + 1) % 3 := by
        rw [Nat.mod_mod_of_dvd]; exact dvd_pow_self 3 (Nat.succ_ne_zero K)
      have e2 : c % 3 = c % 3 ^ (K + 1) % 3 := by
        rw [Nat.mod_mod_of_dvd]; exact dvd_pow_self 3 (Nat.succ_ne_zero K)
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod, e1, e2, ← Nat.mul_mod]
      exact h
    · have e : n % 3 ^ (K + 1) % 3 ^ K = n % 3 ^ K := by
        rw [Nat.mod_mod_of_dvd]; exact pow_dvd_pow 3 (Nat.le_succ K)
      rw [e, ← next_mod] at h
      obtain ⟨i, hi, hd⟩ := ih (n * c / 3) h
      exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]; exact hd⟩

lemma floor_third (N : ℕ) : ⌊((N : ℚ) / 3)⌋ = ((N / 3 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod N 3
  have hr : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hq : ((N : ℕ) : ℚ) = 3 * ((N / 3 : ℕ) : ℚ) + ((N % 3 : ℕ) : ℚ) := by exact_mod_cast h.symm
  have hr' : ((N % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((N % 3 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [hq]; linarith
  · rw [hq]; linarith

lemma b_step (n k c : ℕ) (h : b n k = ((n * c : ℕ) : ℚ) / 3) :
    b n (k + 1) = ((n * (n * c / 3) : ℕ) : ℚ) / 3 := by
  rw [b, h, floor_third]
  simp only [Int.cast_natCast, Nat.cast_mul]
  ring

lemma reach_of_iter (n : ℕ) : ∀ i k c : ℕ, b n k = ((n * c : ℕ) : ℚ) / 3 →
    3 ∣ n * (fun x => n * x / 3)^[i] c → ∃ k' : ℕ, ∃ m : ℤ, b n k' = (m : ℚ) := by
  intro i
  induction i with
  | zero =>
    intro k c hb hd
    obtain ⟨t, ht⟩ := hd
    refine ⟨k, t, ?_⟩
    simp only [Function.iterate_zero, id] at ht
    rw [hb, ht]; push_cast; ring
  | succ i ih =>
    intro k c hb hd
    rw [Function.iterate_succ_apply] at hd
    exact ih (k + 1) (n * c / 3) (b_step n k c hb) hd

lemma residues : ∀ r < 729, decided 6 r 1 = false →
    r ∈ ({4, 13, 40, 193, 202, 247, 256, 274, 328, 337, 445, 517, 526, 571, 580, 679} : Finset ℕ) ∨
    r ∈ ({5, 23, 167, 248, 275, 293, 356, 374, 428, 509, 518, 536, 599, 617, 653, 671} : Finset ℕ) ∨
    r ∈ ({34, 61, 124, 196, 277, 313, 385, 439, 448, 475, 547, 556, 610, 628, 691, 718} : Finset ℕ) ∨
    r ∈ ({17, 179, 197, 251, 260, 314, 359, 413, 422, 440, 476, 494, 557, 602, 656, 719} : Finset ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087676.main := by
  intro h1 h2 h3 h4 n hn
  cases hd : decided 6 (n % 3 ^ 6) (1 % 3 ^ 6) with
  | true =>
    obtain ⟨i, -, hi⟩ := decided_sound n 6 1 hd
    exact reach_of_iter n i 0 1 (by simp [b]) hi
  | false =>
    have hr : n % 729 < 729 := Nat.mod_lt _ (by norm_num)
    rcases residues (n % 729) hr (by simpa using hd) with h | h | h | h
    · exact h1 n hn h
    · exact h2 n hn h
    · exact h3 n hn h
    · exact h4 n hn h

end OMA.R_oeis_a087676_R1
