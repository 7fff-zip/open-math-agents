import OMAReductions.R_oeis_a379603_R1
import Mathlib

namespace OMA.A379603H1Proof

open OMA.S_oeis_a379603

lemma good_ofDigits : ∀ L : List ℕ, (∀ d ∈ L, 6 ≤ d ∧ d < 10) → good (Nat.ofDigits 10 L)
  | [], _ => by
    intro i hi
    simp only [Nat.ofDigits_nil] at hi
    have : 0 < 10 ^ i := by positivity
    omega
  | d :: L, h => by
    have hd := h d (by simp)
    have hL := good_ofDigits L (fun e he => h e (by simp [he]))
    intro i hi
    rw [Nat.ofDigits_cons] at hi ⊢
    cases i with
    | zero => simp; omega
    | succ i =>
      have hv : 10 ^ i ≤ Nat.ofDigits 10 L := by
        rw [pow_succ] at hi
        omega
      have hg := hL i hv
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h10 : (d + 10 * Nat.ofDigits 10 L) / 10 = Nat.ofDigits 10 L := by omega
      rw [h10]
      exact hg

lemma rep (m d : ℕ) : 9 * Nat.ofDigits 10 (List.replicate m d) + d = d * 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    nlinarith [ih]

lemma repQ (m d : ℕ) : (Nat.ofDigits 10 (List.replicate m d) : ℚ) = d * (10 ^ m - 1) / 9 := by
  have h := rep m d
  have h' : (9 : ℚ) * (Nat.ofDigits 10 (List.replicate m d) : ℚ) + d = d * 10 ^ m := by
    exact_mod_cast h
  linarith

lemma allDigits (L : List ℕ) (h : ∀ d ∈ L, d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) :
    ∀ d ∈ L, 6 ≤ d ∧ d < 10 := by
  intro d hd
  rcases h d hd with h | h | h | h <;> omega

lemma bounds (t k P : ℕ) (h3 : 3 * k = 5 * t + 1) (ht : 100 ≤ t) (hlo : P * 10 = t * t) :
    P ≤ t * t - k ∧ t * t - k < t * t ∧ t * t ≤ 10 * (t * t - k) + 6 ∧
      10 * (t * t - k) + 6 < t * t * 10 := by
  have hT : 100 * t ≤ t * t := Nat.mul_le_mul_right t ht
  have hk : 1 ≤ k ∧ k ≤ 2 * t := by omega
  generalize t * t = T at *
  omega

theorem solution : ∀ n : ℕ, 5 ≤ n →
    eligible (2 * n) (evenValue n) ∧ eligible (2 * n + 1) (10 * evenValue n + 6) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  set t := 10 ^ (j + 2) with ht
  have h3 := OMA.R_oeis_a379603_R1.three_dvd_five_pow_add_one (j + 2)
  set k := (5 * 10 ^ (j + 2) + 1) / 3 with hk
  have hk3 : 3 * k = 5 * t + 1 := by rw [hk, ht]; exact Nat.mul_div_cancel' h3
  have ht100 : 100 ≤ t := by
    rw [ht, pow_add]
    have : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hsq : 100 ^ (j + 2) = t * t := by
    rw [ht, ← mul_pow]
    norm_num
  have hlo : 10 ^ (2 * (j + 2) - 1) * 10 = t * t := by
    rw [ht, ← pow_add, ← pow_succ, show 2 * (j + 2) - 1 + 1 = (j + 2) + (j + 2) by omega, pow_add]
  have hhi : 10 ^ (2 * (j + 2)) = t * t := by
    rw [ht, ← pow_add, two_mul]
  have hhi2 : 10 ^ (2 * (j + 2) + 1) = t * t * 10 := by
    rw [pow_succ, hhi]
  have hev : evenValue (j + 2) = t * t - k := by
    unfold evenValue
    rw [hsq]
  have hkle : k ≤ t * t := by nlinarith
  have hkpos : 1 ≤ k := by omega
  -- the two squares as digit lists
  have hE : (t * t - k) ^ 2 = Nat.ofDigits 10
      ([9] ++ List.replicate (j + 2) 8 ++ List.replicate (j + 1) 7 ++ [8] ++
        List.replicate (j + 2) 6 ++ List.replicate (j + 1) 9) := by
    have hq : (((t * t - k) ^ 2 : ℕ) : ℚ) = ((10 : ℚ) ^ (j + 2) * 10 ^ (j + 2) - ((5 * (10 : ℚ) ^ (j + 2) + 1) / 3)) ^ 2 := by
      have hk' : (k : ℚ) = (5 * (10 : ℚ) ^ (j + 2) + 1) / 3 := by
        have : (3 : ℚ) * k = 5 * (t : ℚ) + 1 := by exact_mod_cast hk3
        rw [ht] at this
        push_cast at this
        linarith
      push_cast [Nat.cast_sub hkle]
      rw [hk', ht]
      push_cast
      ring
    apply Nat.cast_injective (R := ℚ)
    rw [hq]
    simp only [Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
    push_cast
    rw [repQ, repQ, repQ, repQ]
    push_cast
    ring
  have hO : (10 * (t * t - k) + 6) ^ 2 = Nat.ofDigits 10
      ([6, 9] ++ List.replicate (j + 2) 8 ++ [6] ++ List.replicate j 7 ++ [9, 9] ++
        List.replicate (j + 2) 6 ++ List.replicate (j + 1) 9) := by
    have hq : (((10 * (t * t - k) + 6) ^ 2 : ℕ) : ℚ) =
        (10 * ((10 : ℚ) ^ (j + 2) * 10 ^ (j + 2) - ((5 * (10 : ℚ) ^ (j + 2) + 1) / 3)) + 6) ^ 2 := by
      have hk' : (k : ℚ) = (5 * (10 : ℚ) ^ (j + 2) + 1) / 3 := by
        have : (3 : ℚ) * k = 5 * (t : ℚ) + 1 := by exact_mod_cast hk3
        rw [ht] at this
        push_cast at this
        linarith
      push_cast [Nat.cast_sub hkle]
      rw [hk', ht]
      push_cast
      ring
    apply Nat.cast_injective (R := ℚ)
    rw [hq]
    simp only [Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
    push_cast
    rw [repQ, repQ, repQ, repQ]
    push_cast
    ring
  have hdig : ∀ L : List ℕ, (∀ d ∈ L, d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) → good (Nat.ofDigits 10 L) :=
    fun L h => good_ofDigits L (allDigits L h)
  rw [hev]
  have hb := bounds t k (10 ^ (2 * (j + 2) - 1)) hk3 ht100 hlo
  refine ⟨⟨hb.1, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hhi]; exact hb.2.1
  · rw [hE]
    apply hdig
    intro d hd
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hd
    omega
  · rw [show 2 * (j + 2) + 1 - 1 = 2 * (j + 2) by omega, hhi]; exact hb.2.2.1
  · rw [hhi2]; exact hb.2.2.2
  · rw [hO]
    apply hdig
    intro d hd
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hd
    omega

end OMA.A379603H1Proof

theorem OMA.solution : OMA.R_oeis_a379603_R1.H1 := OMA.A379603H1Proof.solution
