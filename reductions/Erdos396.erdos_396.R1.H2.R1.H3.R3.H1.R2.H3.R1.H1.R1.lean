import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R1.H1.R1 of step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R1.H1
-- Credit: @proxical

/-!
# Prime powers in the large-prime window test

A window that passes the first-power tests can fail the full valuation test
only at a prime whose square divides a window entry.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1

open Finset
open scoped Classical

/-- The first-power tests on the primes above the window length. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, k+2 < p →
        p.Prime → p ∣ a+i+1 → p ∣ (a+i+1).centralBinom).card

/-- For any fixed cutoff, the higher-power failures at primes up to that cutoff have density zero. -/
def H2 : Prop :=
  ∀ B D : ℕ, ∃ M : ℕ, ∀ X ≥ M, D *
    ((range X).filter fun a => ∃ p ≤ B, 2 ≤ (a+1).factorization p ∧
      (a+1).centralBinom.factorization p < (a+1).factorization p).card ≤ X

theorem squareTail (B X : ℕ) (hB : 0 < B) :
    B * ((range X).filter fun a => ∃ p > B, p ^ 2 ∣ a+1).card ≤ X := by
  let S := (range X).filter fun a => ∃ p > B, p ^ 2 ∣ a+1
  have hsub : S ⊆ (Ioc B (max B X)).biUnion
      (fun p => (range X).filter fun a => p ^ 2 ∣ a+1) := by
    intro a ha
    simp only [S, mem_filter, mem_range] at ha
    obtain ⟨ha, p, hpB, hpd⟩ := ha
    have hpX : p ≤ X := calc
      p ≤ p ^ 2 := by nlinarith
      _ ≤ a+1 := Nat.le_of_dvd (by omega) hpd
      _ ≤ X := by omega
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpB, hpX.trans (le_max_right _ _)⟩,
      mem_filter.mpr ⟨mem_range.mpr ha, hpd⟩⟩
  have hcount : S.card ≤ ∑ p ∈ Ioc B (max B X), X / p ^ 2 := by
    simpa only [Nat.card_multiples] using (card_le_card hsub).trans card_biUnion_le
  have hcast : (S.card : ℝ) ≤ ∑ p ∈ Ioc B (max B X), ((X / p ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hsum : (S.card : ℝ) ≤ (X : ℝ) * (B : ℝ)⁻¹ := calc
    (S.card : ℝ) ≤ ∑ p ∈ Ioc B (max B X), ((X / p ^ 2 : ℕ) : ℝ) := hcast
    _ ≤ ∑ p ∈ Ioc B (max B X), (X : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < p := hB.trans (mem_Ioc.mp hp).1
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
    _ = (X : ℝ) * ∑ p ∈ Ioc B (max B X), ((p : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
    _ ≤ (X : ℝ) * (B : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_Ioc_inv_sq_le_sub hB.ne' (le_max_left B X)).trans
        (sub_le_self _ (by positivity))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hsum
  exact_mod_cast (show (B : ℝ) * S.card ≤ X by simpa [mul_comm] using hsum)

theorem windowCount (P : ℕ → Prop) (L N : ℕ) :
    ((range N).filter fun a => ∃ i ∈ range L, P (a+i)).card ≤
      L * ((range (N+L)).filter P).card := by
  let A := (range (N+L)).filter P
  let E := fun i => (range N).filter fun a => P (a+i)
  have hsub : ((range N).filter fun a => ∃ i ∈ range L, P (a+i)) ⊆
      (range L).biUnion E := by
    intro a ha
    obtain ⟨ha, i, hi, hP⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ha, hP⟩⟩
  have hcard (i : ℕ) (hi : i ∈ range L) : (E i).card ≤ A.card := by
    refine card_le_card_of_injOn (· + i) ?_ ?_
    · intro a ha
      change a ∈ E i at ha
      obtain ⟨ha, hP⟩ := mem_filter.mp ha
      have hsum : a+i < N+L := by
        have := mem_range.mp ha
        have := mem_range.mp hi
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hsum, hP⟩
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  calc
    _ ≤ ∑ i ∈ range L, (E i).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range L, A.card := sum_le_sum hcard
    _ = _ := by simp [A]

theorem sparseWindow (P : ℕ → Prop) (L N D : ℕ) (hL : 0 < L) (hLN : L ≤ N)
    (A W : Finset ℕ) (hA : ∀ a, a ∈ A ↔ a ∈ range (N+L) ∧ P a)
    (hW : ∀ a, a ∈ W ↔ a ∈ range N ∧ ∃ i ∈ range L, P (a+i))
    (h : (2*D*L) * A.card ≤ N+L) : D * W.card ≤ N := by
  have hAf : (range (N+L)).filter P = A := by
    ext a
    simp only [mem_filter, hA]
  have hWf : ((range N).filter fun a => ∃ i ∈ range L, P (a+i)) = W := by
    ext a
    simp only [mem_filter, hW]
  have hwindow := windowCount P L N
  rw [hAf, hWf] at hwindow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*L by positivity)
  calc
    _ ≤ (2*L) * (D * (L * A.card)) := by
      gcongr
    _ ≤ _ := by
      have hd := Nat.mul_le_mul_left L h
      have hN : L * (N+L) ≤ (2*L)*N := by
        calc
          L * (N+L) ≤ L * (N+N) := Nat.mul_le_mul_left L (Nat.add_le_add_left hLN N)
          _ = _ := by ring
      calc
        _ = L * ((2*D*L) * A.card) := by ring
        _ ≤ _ := hd.trans hN

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H1 := by
  intro firstPowers fixedPrimes k hk witness
  obtain ⟨d, hd, frequent⟩ := firstPowers k hk witness
  refine ⟨4*d, by omega, fun M => ?_⟩
  let L := k+2
  let B := 2*(4*d)*L
  have hL : 0 < L := by dsimp [L]; omega
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨T, hfixed⟩ := fixedPrimes B B
  obtain ⟨N, hN, hfirst⟩ := frequent (max M (max T L))
  have hNT : T ≤ N := (le_max_left T L).trans ((le_max_right M _).trans hN)
  have hNL : L ≤ N := (le_max_right T L).trans ((le_max_right M _).trans hN)
  refine ⟨N, (le_max_left M _).trans hN, ?_⟩
  let G := (range N).filter fun a => ∀ i ∈ range L, ∀ p : ℕ, L < p →
    (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
  let F := (range N).filter fun a => ∀ i ∈ range L, ∀ p : ℕ, L < p →
    p.Prime → p ∣ a+i+1 → p ∣ (a+i+1).centralBinom
  let Q := fun a : ℕ => ∃ p ≤ B, 2 ≤ (a+1).factorization p ∧
    (a+1).centralBinom.factorization p < (a+1).factorization p
  let R := fun a : ℕ => ∃ p > B, p ^ 2 ∣ a+1
  let E := (range N).filter fun a => ∃ i ∈ range L, Q (a+i)
  let S := (range N).filter fun a => ∃ i ∈ range L, R (a+i)
  let A := (range (N+L)).filter fun a => ∃ p ≤ B, 2 ≤ (a+1).factorization p ∧
    (a+1).centralBinom.factorization p < (a+1).factorization p
  let C := (range (N+L)).filter fun a => ∃ p > B, p ^ 2 ∣ a+1
  have hE : (4*d)*E.card ≤ N :=
    sparseWindow Q L N (4*d) hL hNL A E
      (fun a => by simp only [A, Q, mem_filter])
      (fun a => by simp only [E, mem_filter])
      (hfixed (N+L) (by omega))
  have hS : (4*d)*S.card ≤ N :=
    sparseWindow R L N (4*d) hL hNL C S
      (fun a => by simp only [C, R, mem_filter])
      (fun a => by simp only [S, mem_filter])
      (squareTail B (N+L) hB)
  have hsub : F ⊆ G ∪ (E ∪ S) := by
    intro a ha
    obtain ⟨ha, htest⟩ := mem_filter.mp ha
    by_cases hE' : a ∈ E
    · exact mem_union_right _ (mem_union_left _ hE')
    by_cases hS' : a ∈ S
    · exact mem_union_right _ (mem_union_right _ hS')
    apply mem_union_left
    refine mem_filter.mpr ⟨ha, fun i hi p hpL => ?_⟩
    by_contra! hbad
    have hp : p.Prime := by
      by_contra hnp
      rw [Nat.factorization_eq_zero_of_not_prime (a+i+1) hnp] at hbad
      exact Nat.not_lt_zero _ hbad
    have hpos : 0 < (a+i+1).factorization p := by omega
    have hdiv := htest i hi p hpL hp (Nat.dvd_of_factorization_pos hpos.ne')
    have hbin : 0 < (a+i+1).centralBinom.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd hp (Nat.centralBinom_ne_zero _) hdiv)
    have htwo : 2 ≤ (a+i+1).factorization p := by omega
    by_cases hpB : p ≤ B
    · exact hE' (mem_filter.mpr ⟨ha,i,hi,p,hpB,htwo,hbad⟩)
    · have hpow : p ^ 2 ∣ a+i+1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 htwo
      exact hS' (mem_filter.mpr ⟨ha,i,hi,p,lt_of_not_ge hpB,hpow⟩)
  have hcard : F.card ≤ G.card + (E.card + S.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le E S) G.card))
  change N ≤ d*F.card at hfirst
  have hcount : N ≤ (4*d)*G.card := by
    have h := Nat.mul_le_mul_left (4*d) hcard
    rw [Nat.mul_add, Nat.mul_add] at h
    simp only [Nat.mul_assoc] at hfirst hE hS h ⊢
    omega
  apply hcount.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  simpa only [G, L, mem_filter] using ha

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1
