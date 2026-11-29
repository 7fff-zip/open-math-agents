import OMAReductions.R_Erdos383_erdos_383_R1
import Mathlib

-- READY step Erdos383.erdos_383.R1.H1 | PR 76660 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2v383

open OMA.R_Erdos383_erdos_383_R1

lemma key (p k : ℕ) (hp : p.Prime)
    (h : ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p) :
    Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p := by
  have h0 : (0 : ℕ) ∈ Finset.Icc 0 k := by simp
  have hdvd : p ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) := by
    have := Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) h0
    exact (Dvd.intro_left p (by ring : p * p = p ^ 2 + 0)).trans this
  have hpos : 0 < ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) :=
    Finset.prod_pos (fun i _ => by have := hp.pos; positivity)
  have hle : ∀ q : ℕ, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) → q ≤ p := by
    intro q hq hqd
    obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 hqd
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have : q ∣ p ^ 2 := by simpa using hqi
      have := hq.dvd_of_dvd_pow this
      exact Nat.le_of_dvd hp.pos this
    · apply h i _ q hq hqi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
  have h1 : 1 < ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hdvd)
  apply Nat.maxPrimeFac_eq_of_dvd_of_le _ p hpos hp hdvd
  exact hle _ (Nat.prime_maxPrimeFac_of_one_lt _ h1) Nat.maxPrimeFac_dvd

theorem main_step : OMA.R_Erdos383_erdos_383_R1.H1 := by
  intro hyp k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Nat.infinite_setOf_prime.mono ?_
    intro p hp
    exact ⟨hp, key p 0 hp (by simp)⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hNp, hp, hq⟩ := hyp k hk (N + 1)
    exact ⟨p, ⟨hp, key p k hp hq⟩, by omega⟩

end LB2v383

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R1.H1 :=
  LB2v383.main_step
