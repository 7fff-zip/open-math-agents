import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2

-- Reduction Erdos396.erdos_396.R5.H3.R2.H2.R2 of step Erdos396.erdos_396.R5.H3.R2.H2
-- Credit: @bennybuoy

/-! Split the run count into a smoothness part and a digit part. Call a shift
n - i smooth (of order u) when every prime p above B dividing it has p ^ u at most
n - i, so every such cofactor has at least u - 1 base p digits. H1 asks for runs of
smooth shifts with positive upper density, uniformly in B. H2 asks that among those
runs, the runs where some large prime cofactor doubles without a carry form at
most half, for u large depending on k only. -/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2

open Finset

/-- Runs of k + 1 consecutive shifts in the progression, each smooth of order u
above B, have upper density at least 1 / D, with D independent of B. -/
def H1 : Prop :=
  ∀ k u : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2 ≤ B → k < B → ∀ N : ℕ, ∃ T ≥ N,
    T < D * ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i).card

/-- Among smooth runs of order u, the runs containing a large prime p whose
cofactor q has no carry when doubled (all relevant low parts below p ^ j / 2)
are at most half, for all large T. Here u depends on k only. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ u : ℕ, ∀ B : ℕ, 2 ≤ B → k < B → ∃ N : ℕ, ∀ T ≥ N,
    2 * ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) ∧
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧
        ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
          2 * (((n - i) / p) % p ^ j) < p ^ j).card ≤
      ((range T).filter fun t =>
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R2.H2 := by
  intro h1 h2 k
  obtain ⟨u, hu⟩ := h2 k
  obtain ⟨D, hD, hS⟩ := h1 k u
  obtain ⟨B, hBdef⟩ : ∃ B, B = 4 * D * (k + 1) + 2 := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by omega
  have hkB : k < B := by subst hBdef; nlinarith
  refine ⟨B, B, 4 * D, hB2, hkB, le_rfl, by omega, ?_⟩
  intro N
  obtain ⟨N0, hN0⟩ := hu B hB2 hkB
  obtain ⟨T, hT, hlt⟩ := hS B hB2 hkB (max N N0)
  refine ⟨T, le_of_max_le_left hT, ?_⟩
  have hfail := hN0 T (le_of_max_le_right hT)
  set S := ((range T).filter fun t =>
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) with hSdef
  set F := ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) ∧
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧
        ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
          2 * (((n - i) / p) % p ^ j) < p ^ j) with hFdef
  set G := ((range T).filter fun t =>
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p →
            let q := (n - i) / p
            ∃ j ∈ Icc 1 (Nat.log p (2 * q)), p ^ j ≤ 2 * (q % p ^ j)) with hGdef
  have hsub : S ⊆ F ∪ G := by
    intro t ht
    rw [hSdef, mem_filter] at ht
    rw [mem_union, hFdef, hGdef, mem_filter, mem_filter]
    by_cases hf : ∃ i ∈ range (k + 1),
        ∃ p ∈ (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i).primeFactors, B < p ∧
        ∀ j ∈ Icc 1 (Nat.log p (2 * ((B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i) / p))),
          2 * (((B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j
    · exact Or.inl ⟨ht.1, ht.2, hf⟩
    · refine Or.inr ⟨ht.1, ?_⟩
      dsimp only
      intro i hi p hp hBp
      by_contra hc
      apply hf
      refine ⟨i, hi, p, hp, hBp, fun j hj => ?_⟩
      by_contra hj'
      exact hc ⟨j, hj, by omega⟩
  have hcard : S.card ≤ F.card + G.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have ha : T / B * B ≤ T := Nat.div_mul_le_self T B
  have hb : T / (4 * D) * (4 * D) ≤ T := Nat.div_mul_le_self T (4 * D)
  have hc : (k + 1) * (T / B) * (4 * D) ≤ T := by
    have : (k + 1) * (T / B) * (4 * D) ≤ T / B * B := by
      generalize T / B = a
      rw [hBdef]
      have : (k + 1) * a * (4 * D) = a * (4 * D * (k + 1)) := by ring
      rw [this]
      exact Nat.mul_le_mul_left a (by omega)
    omega
  have key : ((k + 1) * (T / B) + T / (4 * D)) * (4 * D) < G.card * (4 * D) := by
    have h0 : T < D * S.card := hlt
    have h4 : S.card ≤ 2 * G.card := by omega
    have h5 : D * S.card ≤ D * (2 * G.card) := Nat.mul_le_mul_left D h4
    rw [Nat.add_mul]
    calc (k + 1) * (T / B) * (4 * D) + T / (4 * D) * (4 * D) ≤ 2 * T := by omega
      _ < 2 * (D * S.card) := by omega
      _ ≤ 2 * (D * (2 * G.card)) := by omega
      _ = G.card * (4 * D) := by ring
  exact lt_of_mul_lt_mul_right key (Nat.zero_le _)

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2
