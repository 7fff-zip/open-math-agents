import OMAReductions.R_Erdos396_erdos_396_R6

/-! A smooth-window sieve for the large-prime condition in Erdős 396.
Credit: @bennybuoy. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1

open Finset Nat
open scoped BigOperators Classical

/-- Simultaneous smooth values of the consecutive linear forms on the progression.
For each fixed smoothness exponent the windows have positive upper density. -/
def H1 : Prop :=
  ∀ k s : ℕ, 2 ≤ s →
    let M := (k + 1).factorial * primorial (k + 2)
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ T ≥ L,
      c * T ≤ (((range T).filter fun t =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
          p ≤ nthRoot s T).card : ℝ)

/-- A first moment bound conditional on smoothness. Each exceptional incidence
is counted with its offset and prime, even when several occur in one window.
The smoothness exponent is chosen before the lower prime cutoff exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ s : ℕ, 2 ≤ s ∧ ∀ r : ℕ, 0 < r → ∃ L : ℕ, ∀ T ≥ L,
    let M := (k + 1).factorial * primorial (k + 2)
    let n := fun t : ℕ => M * (t + 1) - 1
    let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
    let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
    2 * (∑ i ∈ range (k + 1), ∑ p ∈ P,
      (S.filter fun t => p ∣ n t - i ∧
        ∀ j ∈ Icc 1 (log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j).card) ≤ S.card

lemma prime_hits_offset {p n w : ℕ} (hp : p.Prime) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n - i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with hw | hprev
    · exact ⟨w, Nat.lt_succ_self _, hw⟩
    · obtain ⟨i, hi, hit⟩ := ih hprev
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hit⟩

lemma low_residues_of_failure {p n : ℕ} (hp : p.Prime) (hf : ¬ p ∣ n.centralBinom) :
    ∀ j ∈ Icc 1 (log p (2 * n)), 2 * (n % p ^ j) < p ^ j := by
  intro j hj
  by_contra! carry
  have hz := Nat.factorization_eq_zero_of_not_dvd hf
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hz
  have member : j ∈ (Ico 1 (log p (n + n) + 1)).filter
      (fun a => p ^ a ≤ n % p ^ a + n % p ^ a) := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp hj).1, ?_⟩, ?_⟩
    · simpa [two_mul] using Nat.lt_succ_of_le (mem_Icc.mp hj).2
    · simpa [two_mul] using carry
  exact (card_pos.mpr ⟨j, member⟩).ne' hz

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6.H2 := by
  classical
  intro smooth moment k
  let M := (k + 1).factorial * primorial (k + 2)
  let n := fun t : ℕ => M * (t + 1) - 1
  obtain ⟨s, hs, hmoment⟩ := moment k
  obtain ⟨c, hc, hsmooth⟩ := smooth k s hs
  refine ⟨k + 2, by omega, by omega, c / 2, by positivity, ?_⟩
  intro d A
  let r := 2 * d + 1
  have hr : 0 < r := by dsimp [r]; omega
  obtain ⟨L, hL⟩ := hmoment r hr
  obtain ⟨T, hT, hmass⟩ := hsmooth
    (max L (max ((max (k + 2) A) ^ r) (M * A ^ 2 + A + 2)))
  let Q := nthRoot r T
  have hQ : max (k + 2) A ≤ Q := (le_nthRoot_iff hr.ne').mpr (by omega)
  let S := (range T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
  let P := (Ioc Q (nthRoot s T)).filter Nat.Prime
  let E := fun (i p : ℕ) => S.filter fun t => p ∣ n t - i ∧
    ∀ j ∈ Icc 1 (log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j
  let bad := (range (k + 1)).biUnion fun i => P.biUnion (E i)
  have hcount : bad.card ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P, (E i p).card :=
    card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
  have hbudget : 2 * (∑ i ∈ range (k + 1), ∑ p ∈ P, (E i p).card) ≤ S.card :=
    hL T (by omega)
  have hrem := card_le_card_sdiff_add_card (s := S) (t := bad)
  have half : S.card ≤ 2 * (S \ bad).card := by omega
  have halfReal : (S.card : ℝ) ≤ 2 * ((S \ bad).card : ℝ) := by exact_mod_cast half
  change c * T ≤ (S.card : ℝ) at hmass
  refine ⟨Q, T, by omega, by omega, by change M * A ^ 2 + A + 2 ≤ T; omega,
    pow_nthRoot_le (Or.inl hr.ne'), S \ bad, ?_, by linarith, ?_⟩
  · exact fun t ht => (mem_filter.mp (mem_sdiff.mp ht).1).1
  · intro t ht p hp hlarge hdiv
    change p ∣ (n t).centralBinom
    change p ∣ (n t).descFactorial (k + 1) at hdiv
    obtain ⟨i, hi, hit⟩ := prime_hits_offset hp hdiv
    have htS : t ∈ S := (mem_sdiff.mp ht).1
    have hbound := (mem_filter.mp htS).2 i (by omega) p hp hit
    by_contra hf
    apply (mem_sdiff.mp ht).2
    apply mem_biUnion.mpr ⟨i, mem_range.mpr hi, ?_⟩
    apply mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlarge, hbound⟩, hp⟩, ?_⟩
    simp only [E, mem_filter]
    exact ⟨htS, hit, low_residues_of_failure hp hf⟩

end OMA.R_Erdos396_erdos_396_R6_H2_R1
