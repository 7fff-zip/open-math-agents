import OMAReductions.R_oeis_a067730_R1_H2_R1

-- Step oeis-a067730.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a067730.R1.H2.R1
-- Credit: @7fff-zip
-- H1 := ∀ m k : ℕ, Odd m → m.primeFactors.card≤k →   (sigma 1 m : ℚ)≤ (m:ℚ)*(23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))

-- The merged reduction file proves the conclusion of H1 as its public lemma `sparse`
-- (Euler-product bound via OMA.OddSigmaHelpers.sigma_upper); this step applies it.
theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R1.H1 := by
  intro m k hm card
  exact OMA.R_oeis_a067730_R1_H2_R1.sparse hm card

