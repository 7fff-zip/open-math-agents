import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2

/-!
Step SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R2.H1:
every oriented tree with a directed-path heart whose sink/source count satisfies
s⁺ + s⁻ ≤ n + a + b (see the reduction) embeds in every tournament on 2n - 2 vertices. Proved in the reduction
file itself (`embeds_path_heart`, median order + greedy interval embeddings).
Credit: @Stefano299
-/

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2.H1 :=
  OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2.path_heart_branch
