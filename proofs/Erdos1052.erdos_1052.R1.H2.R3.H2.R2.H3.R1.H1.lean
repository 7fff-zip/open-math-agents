import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- This is card_odd_primeFactors_le from the merged root reduction Erdos1052.erdos_1052.R1, after rewriting the filter p != 2 as erase 2 and padicValNat 2 n as n.factorization 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1.H1 := by
  intro n hn
  have := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rwa [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at this
