import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4

/-! Split the sieve at the polynomial cutoff p^D = T, retaining the
units-digit restriction in the count of exceptional residue classes. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2

open Finset
open scoped BigOperators

/-- In each block of length p^r the progression permutes the residues.
A missed carry leaves at most k+1 units digits and at most (p+1)/2
choices for each of the next r-1 digits. -/
def H1 : Prop :=
  ∀ k M T p r : ℕ, 0 < M → p.Prime → 2 < p → p.Coprime M → 2 ≤ r →
    ∀ E : Finset ℕ, E ⊆ range T →
      (∀ t ∈ E, let n := M * (t + 1) - 1
        n % p ≤ k ∧ ∀ j ∈ Icc 2 r, 2 * (n % p ^ j) < p ^ j) →
      E.card ≤ (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1)

/-- The sum of the digit-count bounds below a small power of T has
arbitrarily small relative size. Group primes by r = floor(log_p T):
after division by T each summand is at most
2(k+1)/p times (2/3)^(r-1), and r starts at D. -/
def H2 : Prop :=
  ∀ k B L : ℕ, 2 ≤ B → 0 < L → ∃ D N : ℕ, 2 ≤ D ∧ ∀ T ≥ N,
    (∑ p ∈ (Ioc B T).filter (fun p => p.Prime ∧ p ^ D ≤ T),
      let r := Nat.log p T
      (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1)) ≤ T / L

/-- Positive density for the large prime factors of the shifted endpoints.
For fixed D only a bounded number of these primes can divide each shift,
and only the first 2D powers need to be tested. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, 0 < A ∧ ∀ M : ℕ, k + 1 < M → ∀ D N : ℕ, 2 ≤ D →
    ∃ T ≥ N, ∃ S : Finset ℕ, S ⊆ range T ∧ T ≤ A * S.card ∧
      ∀ t ∈ S, ∀ p : ℕ, p.Prime → T < p ^ D →
        let n := M * (t + 1) - 1
        n % p ≤ k → ∃ j ∈ Icc 2 (2 * D), p ^ j ≤ 2 * (n % p ^ j)

private lemma odd_window {n p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ 2 ≤ 2 * n ∧ ∃ a m : ℕ, 2 ≤ a ∧
      (2 * m + 1) * p ^ a ≤ 2 * n ∧ 2 * n < (2 * m + 2) * p ^ a := by
  have hpow := Nat.pow_le_pow_right hp.pos hj
  have hrem := Nat.mod_lt n (pow_pos hp.pos j)
  have hdiv := Nat.div_add_mod n (p ^ j)
  rw [Nat.mul_comm (p ^ j)] at hdiv
  refine ⟨hpow.trans (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))),
    j, n / p ^ j, hj, ?_, ?_⟩ <;> rw [add_mul, mul_assoc] <;> omega

private lemma threshold {k M A B T : ℕ} (hA : 0 < A)
    (hB : B = 8 * A * (k + 1)) (hT : B ≤ T) (hsize : B ^ 2 * M ≤ T) :
    A * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / (4 * A)) < T := by
  have hb : 0 < B := by rw [hB]; positivity
  have hsq : (B * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := calc
    _ = B ^ 2 * (Nat.sqrt (M * T)) ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (B ^ 2 * M) * T := (Nat.mul_assoc _ _ _).symm
    _ ≤ T ^ 2 := by simpa [sq] using Nat.mul_le_mul_right T hsize
  have hs : Nat.sqrt (M * T) ≤ T / B := (Nat.le_div_iff_mul_le hb).2 (by
    rw [Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).1 hsq)
  have hq : 1 ≤ T / B := (Nat.le_div_iff_mul_le hb).2 (by simpa using hT)
  have hc : T / B + Nat.sqrt (M * T) + 1 ≤ 3 * (T / B) := by omega
  have hpay := Nat.mul_le_mul_left (A * (k + 1)) hc
  have hblock : T / B * (8 * A * (k + 1)) ≤ T := by
    rw [← hB]
    exact Nat.div_mul_le_self T B
  have hrest := Nat.div_mul_le_self T (4 * A)
  have htpos : 0 < T := hb.trans_le hT
  nlinarith only [hpay, hblock, hrest, htpos]

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R4.H2 := by
  intro hone hsum hlarge k
  classical
  obtain ⟨A, hA, hdense⟩ := hlarge k
  let B := 8 * A * (k + 1)
  have hB : 2 * k + 2 ≤ B := by dsimp [B]; nlinarith
  refine ⟨B, hB, fun M hM hsmooth => ?_⟩
  obtain ⟨D, N, hD, hs⟩ := hsum k B (4 * A) (by omega) (by positivity)
  obtain ⟨T, hT, S, hST, hcount, hS⟩ :=
    hdense M hM D (max N (max B (B ^ 2 * M))) hD
  have hN : N ≤ T := (le_max_left _ _).trans hT
  have hmin := (le_max_right _ _).trans hT
  have hBT : B ≤ T := (le_max_left _ _).trans hmin
  have hsize : B ^ 2 * M ≤ T := (le_max_right _ _).trans hmin
  let P := (Ioc B T).filter (fun p => p.Prime ∧ p ^ D ≤ T)
  let miss (p t : ℕ) : Prop :=
    let n := M * (t + 1) - 1
    n % p ≤ k ∧ ∀ j ∈ Icc 2 (Nat.log p T), 2 * (n % p ^ j) < p ^ j
  let F (p : ℕ) := (range T).filter (miss p)
  have hF (p t : ℕ) : t ∈ F p ↔ t ∈ range T ∧ miss p t := by simp only [F, mem_filter]
  have hloss : (P.biUnion F).card ≤ T / (4 * A) := by
    apply card_biUnion_le.trans
    apply le_trans _ (hs T hN)
    apply sum_le_sum
    intro p hp
    obtain ⟨hI, hp', hpower⟩ := mem_filter.mp hp
    have hBp := (mem_Ioc.mp hI).1
    exact hone k M T p (Nat.log p T) (by omega) hp' (by omega)
      (hp'.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hBp) (hsmooth p hp' hd)))
      (hD.trans (Nat.le_log_of_pow_le hp'.one_lt hpower)) (F p)
      (fun t ht => ((hF p t).mp ht).1) (fun t ht => ((hF p t).mp ht).2)
  refine ⟨T, S \ P.biUnion F, sdiff_subset.trans hST, ?_, ?_⟩
  · have hmargin := threshold hA (show B = 8 * A * (k + 1) from rfl) hBT hsize
    have hroom := (Nat.mul_lt_mul_left hA).mp (hmargin.trans_le hcount)
    have hdel := card_sdiff_add_card S (P.biUnion F)
    have hinc := card_le_card (subset_union_left (s₁ := S) (s₂ := P.biUnion F))
    omega
  · intro t ht p hp hBp n hmod
    obtain ⟨htS, htgood⟩ := mem_sdiff.mp ht
    by_cases hsmall : p ^ D ≤ T
    · have hpT : p ≤ T := (Nat.le_self_pow (by omega : D ≠ 0) p).trans hsmall
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hpT⟩, hp, hsmall⟩
      have hex : ∃ j ∈ Icc 2 (Nat.log p T), p ^ j ≤ 2 * (n % p ^ j) := by
        by_contra! hall
        exact htgood (mem_biUnion.mpr ⟨p, hpP, (hF p t).mpr ⟨hST htS, hmod, hall⟩⟩)
      obtain ⟨j, hj, hc⟩ := hex
      exact odd_window hp (mem_Icc.mp hj).1 hc
    · obtain ⟨j, hj, hc⟩ := hS t htS p hp (by omega) hmod
      exact odd_window hp (mem_Icc.mp hj).1 hc

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2
