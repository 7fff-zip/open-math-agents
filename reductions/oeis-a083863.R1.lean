import OMAStatements.S_oeis_a083863

/-!
Reduction oeis-a083863.R1 of A083863 (approximate squaring `b ↦ b * ⌊b⌋` from `n/3`).

If `b = N/3` with `3 ∤ N`, then `⌊b⌋ = N / 3` (natural division) and the next term is `g N / 3`
with `g N = N * (N / 3)`, so the orbit stays of the form `N/3` until `3 ∣ N`, when the term is an
integer. The residue of `g N` modulo `3^k` depends only on `N` modulo `3^(k+1)`. Hence the residue
of `n` modulo `3^6 = 729` decides whether one of the first six numerators is divisible by `3`.
This happens for 665 of the 729 classes, which are proved here. The 64 classes left are grouped by
`n` modulo `9` into `H1` (`n ≡ 4`), `H2` (`n ≡ 5`), `H3` (`n ≡ 7`) and `H4` (`n ≡ 8`), each with
16 classes modulo 729.
-/

namespace OMA.R_oeis_a083863_R1

open OMA.S_oeis_a083863

/-- The 16 classes modulo 729 with `n ≡ 4 (mod 9)` left open. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({4, 40, 85, 148, 229, 247, 274, 283, 328, 364, 391, 436, 517, 607, 679, 715} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 5 (mod 9)` left open. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({5, 113, 212, 239, 248, 275, 293, 356, 401, 410, 455, 482, 518, 536, 644, 653} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 7 (mod 9)` left open. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({43, 61, 70, 115, 142, 151, 205, 277, 313, 448, 520, 529, 547, 601, 628, 637} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The 16 classes modulo 729 with `n ≡ 8 (mod 9)` left open. -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({17, 35, 89, 116, 170, 260, 278, 332, 395, 413, 422, 476, 602, 638, 665, 719} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The numerator map: `b = N/3` goes to `g N / 3`. -/
private def g (N : ℕ) : ℕ := N * (N / 3)

/-- Residue test: `decided K r` says one of the first `K` numerators is divisible by `3`,
using only `r = n % 3^K`. -/
private def decided : ℕ → ℕ → Bool
  | 0, _ => false
  | K + 1, r => r % 3 == 0 || decided K (g r % 3 ^ K)

lemma g_mod (N K : ℕ) : g N % 3 ^ K = g (N % 3 ^ (K + 1)) % 3 ^ K := by
  unfold g
  have h1 : N % 3 ^ K = N % 3 ^ (K + 1) % 3 ^ K := by
    rw [Nat.mod_mod_of_dvd]; exact pow_dvd_pow 3 (Nat.le_succ K)
  have h2 : (N / 3) % 3 ^ K = (N % 3 ^ (K + 1) / 3) % 3 ^ K := by
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

lemma decided_sound : ∀ K N : ℕ, decided K (N % 3 ^ K) = true →
    ∃ i : ℕ, i < K ∧ 3 ∣ g^[i] N := by
  intro K
  induction K with
  | zero => intro N h; simp [decided] at h
  | succ K ih =>
    intro N h
    simp only [decided, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      have : N % 3 = 0 := by
        rw [← h, pow_succ, Nat.mod_mul_left_mod]
      exact Nat.dvd_of_mod_eq_zero this
    · rw [← g_mod] at h
      obtain ⟨i, hi, hd⟩ := ih (g N) h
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

lemma b_step (n k N : ℕ) (h : b n k = (N : ℚ) / 3) : b n (k + 1) = (g N : ℚ) / 3 := by
  rw [b, h, floor_third]
  simp only [Int.cast_natCast, g, Nat.cast_mul]
  ring

lemma reach_of_iter (n : ℕ) : ∀ i k N : ℕ, b n k = (N : ℚ) / 3 → 3 ∣ g^[i] N →
    ∃ k' : ℕ, ∃ m : ℤ, b n k' = (m : ℚ) := by
  intro i
  induction i with
  | zero =>
    intro k N hb hd
    obtain ⟨c, hc⟩ := hd
    refine ⟨k, c, ?_⟩
    rw [hb]
    simp only [Function.iterate_zero, id] at hc
    rw [hc]; push_cast; ring
  | succ i ih =>
    intro k N hb hd
    rw [Function.iterate_succ_apply] at hd
    exact ih (k + 1) (g N) (b_step n k N hb) hd

lemma residues : ∀ r < 729, decided 6 r = false →
    r ∈ ({4, 40, 85, 148, 229, 247, 274, 283, 328, 364, 391, 436, 517, 607, 679, 715} : Finset ℕ) ∨
    r ∈ ({5, 113, 212, 239, 248, 275, 293, 356, 401, 410, 455, 482, 518, 536, 644, 653} : Finset ℕ) ∨
    r ∈ ({43, 61, 70, 115, 142, 151, 205, 277, 313, 448, 520, 529, 547, 601, 628, 637} : Finset ℕ) ∨
    r ∈ ({17, 35, 89, 116, 170, 260, 278, 332, 395, 413, 422, 476, 602, 638, 665, 719} : Finset ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a083863.main := by
  intro h1 h2 h3 h4 n hn
  cases hd : decided 6 (n % 3 ^ 6) with
  | true =>
    obtain ⟨i, -, hi⟩ := decided_sound 6 n hd
    exact reach_of_iter n i 0 n (by rfl) hi
  | false =>
    have hr : n % 729 < 729 := Nat.mod_lt _ (by norm_num)
    rcases residues (n % 729) hr (by simpa using hd) with h | h | h | h
    · exact h1 n hn h
    · exact h2 n hn h
    · exact h3 n hn h
    · exact h4 n hn h

end OMA.R_oeis_a083863_R1
