import OMAStatements.S_oeis_a185718
import Mathlib

open OMA.S_oeis_a185718

namespace A185718D

def Rep (x N : ℕ) : Prop := ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ q ≤ x) ∧ s.sum id = N

def P17 : Finset ℕ := {3, 5, 7, 11, 13, 17}

lemma ok17 : ∀ q ∈ P17, q.Prime ∧ q ≠ 2 ∧ q ≤ 17 := by
  intro q hq
  simp only [P17, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma base : ∀ N, 10 ≤ N → N ≤ 45 → Rep 17 N := by
  intro N h1 h2
  interval_cases N
  · exact ⟨{3, 7}, fun q hq => ok17 q ((by decide : ({3, 7} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{11}, fun q hq => ok17 q ((by decide : ({11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7}, fun q hq => ok17 q ((by decide : ({5, 7} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{13}, fun q hq => ok17 q ((by decide : ({13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 11}, fun q hq => ok17 q ((by decide : ({3, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7}, fun q hq => ok17 q ((by decide : ({3, 5, 7} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 11}, fun q hq => ok17 q ((by decide : ({5, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{17}, fun q hq => ok17 q ((by decide : ({17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{7, 11}, fun q hq => ok17 q ((by decide : ({7, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 11}, fun q hq => ok17 q ((by decide : ({3, 5, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{7, 13}, fun q hq => ok17 q ((by decide : ({7, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 7, 11}, fun q hq => ok17 q ((by decide : ({3, 7, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 17}, fun q hq => ok17 q ((by decide : ({5, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7, 11}, fun q hq => ok17 q ((by decide : ({5, 7, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{11, 13}, fun q hq => ok17 q ((by decide : ({11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7, 13}, fun q hq => ok17 q ((by decide : ({5, 7, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7, 11}, fun q hq => ok17 q ((by decide : ({3, 5, 7, 11} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 11, 13}, fun q hq => ok17 q ((by decide : ({3, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7, 13}, fun q hq => ok17 q ((by decide : ({3, 5, 7, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 11, 13}, fun q hq => ok17 q ((by decide : ({5, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{13, 17}, fun q hq => ok17 q ((by decide : ({13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{7, 11, 13}, fun q hq => ok17 q ((by decide : ({7, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 11, 13}, fun q hq => ok17 q ((by decide : ({3, 5, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 11, 17}, fun q hq => ok17 q ((by decide : ({5, 11, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 7, 11, 13}, fun q hq => ok17 q ((by decide : ({3, 7, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{7, 11, 17}, fun q hq => ok17 q ((by decide : ({7, 11, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7, 11, 13}, fun q hq => ok17 q ((by decide : ({5, 7, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{7, 13, 17}, fun q hq => ok17 q ((by decide : ({7, 13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 7, 11, 17}, fun q hq => ok17 q ((by decide : ({3, 7, 11, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7, 11, 13}, fun q hq => ok17 q ((by decide : ({3, 5, 7, 11, 13} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7, 11, 17}, fun q hq => ok17 q ((by decide : ({5, 7, 11, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{11, 13, 17}, fun q hq => ok17 q ((by decide : ({11, 13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{5, 7, 13, 17}, fun q hq => ok17 q ((by decide : ({5, 7, 13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7, 11, 17}, fun q hq => ok17 q ((by decide : ({3, 5, 7, 11, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 11, 13, 17}, fun q hq => ok17 q ((by decide : ({3, 11, 13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩
  · exact ⟨{3, 5, 7, 13, 17}, fun q hq => ok17 q ((by decide : ({3, 5, 7, 13, 17} : Finset ℕ) ⊆ P17) hq), by decide⟩

lemma mono {x y N : ℕ} (h : Rep x N) (hxy : x ≤ y) : Rep y N := by
  obtain ⟨s, hs, hsum⟩ := h
  exact ⟨s, fun q hq => ⟨(hs q hq).1, (hs q hq).2.1, le_trans (hs q hq).2.2 hxy⟩, hsum⟩

lemma rep (x : ℕ) : 17 ≤ x → ∀ N, 10 ≤ N → N ≤ 10 + x → Rep x N := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx N h1 h2
  by_cases hx2 : x ≤ 35
  · exact mono (base N h1 (by omega)) hx
  · obtain ⟨q, hq, hmq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
    have hq3 : q ≠ 2 := by omega
    by_cases hN : N ≤ 10 + (q - 1)
    · exact mono (ih (q - 1) (by omega) (by omega) N h1 hN) (by omega)
    · obtain ⟨s, hs, hsum⟩ := ih (q - 1) (by omega) (by omega) (N - q) (by omega) (by omega)
      have hqs : q ∉ s := fun h => by have := (hs q h).2.2; omega
      refine ⟨insert q s, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ⟨hq, hq3, by omega⟩
        · exact ⟨(hs r hr).1, (hs r hr).2.1, by have := (hs r hr).2.2; omega⟩
      · rw [Finset.sum_insert hqs, hsum]
        simp only [id]
        omega

lemma fac (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2) :
    (8 * ∏ q ∈ s, q).primeFactors = insert 2 s ∧ (8 * ∏ q ∈ s, q).factorization 2 = 3 ∧
      ∀ q ∈ s, (8 * ∏ q ∈ s, q).factorization q = 1 := by
  have hP : ∀ q ∈ s, q.Prime := fun q hq => (hs q hq).1
  have h0 : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  have hf : (8 * ∏ q ∈ s, q).factorization =
      (fun₀ | 2 => 3) + ∑ q ∈ s, (fun₀ | q => 1) := by
    rw [Nat.factorization_mul (by norm_num) h0, h8, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_prod (fun q hq => (hP q hq).ne_zero)]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => (hP q hq).factorization)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.primeFactors_mul (by norm_num) h0, Nat.primeFactors_prod hP, h8,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
    rfl
  · rw [hf, Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_eq_same]
    rw [Finset.sum_eq_zero (fun q hq => Finsupp.single_eq_of_ne (Ne.symm (hs q hq).2))]
    rfl
  · intro q hq
    rw [hf, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_eq_of_ne (hs q hq).2,
      Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      exact Finsupp.single_eq_of_ne (Ne.symm hr)
    · intro h; exact absurd hq h

lemma AB (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2) :
    A (8 * ∏ q ∈ s, q) = 6 + s.sum id ∧ B (8 * ∏ q ∈ s, q) = 8 + s.sum id := by
  obtain ⟨h1, h2, h3⟩ := fac s hs
  have h2s : (2 : ℕ) ∉ s := fun h => (hs 2 h).2 rfl
  constructor
  · unfold A
    rw [h1, Finset.sum_insert h2s, h2]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [h3 q hq]; simp)
  · unfold B
    rw [h1, Finset.sum_insert h2s, h2]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [h3 q hq]; simp)

end A185718D

theorem OMA.solution : type_of% @OMA.S_oeis_a185718.main := by
  intro htw hfin
  apply htw
  have hsub : {p : ℕ | p.Prime ∧ (p + 2).Prime} ⊆
      (A '' {n : ℕ | 1 ≤ n ∧ (A n).Prime ∧ (B n).Prime ∧ B n = A n + 2}) ∪ Set.Iic 16 := by
    intro p hp
    by_cases h16 : p ≤ 16
    · exact Or.inr h16
    · left
      obtain ⟨s, hs, hsum⟩ := A185718D.rep (p - 6 + 17) (by omega) (p - 6) (by omega) (by omega)
      have hs' : ∀ q ∈ s, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hs q hq).1, (hs q hq).2.1⟩
      obtain ⟨hA, hB⟩ := A185718D.AB s hs'
      have hA' : A (8 * ∏ q ∈ s, q) = p := by rw [hA, hsum]; omega
      have hB' : B (8 * ∏ q ∈ s, q) = p + 2 := by rw [hB, hsum]; omega
      refine ⟨8 * ∏ q ∈ s, q, ⟨?_, ?_, ?_, ?_⟩, hA'⟩
      · have : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hs' q hq).1.ne_zero)
        omega
      · rw [hA']; exact hp.1
      · rw [hB']; exact hp.2
      · rw [hA', hB']
  exact ((hfin.image A).union (Set.finite_Iic 16)).subset hsub
