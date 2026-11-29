import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

/-!
# Reduction of step H4 of `Erdos1052.erdos_1052.R1.H2.R2.H2.R1`

The target is the uniform bound `padicValNat 2 n ≤ A` in the `a % 4 = 2`, `5 ∣ n`,
non-squarefree-odd-part branch.  We split on the number of distinct prime factors:
whether `ω(n) = n.primeFactors.card` is at least 7.

H1 is the target with one substantive extra premise, `7 ≤ n.primeFactors.card`:
the large-support case, which is the open finiteness bottleneck.  Deleting that one
premise recovers the target verbatim.  H2 is the proved complementary bridge: when
`n.primeFactors.card < 7`, Subbarao--Warren finiteness for each fixed support size
(the merged lemma `finite_card_primeFactors`) makes the family a finite union of
finite sets, and a finite set of naturals has a maximum, giving an explicit uniform
bound.  `main` composes the two branches with `max` and a `by_cases` on the support size.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R4 of step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R4

/-- The open part: the uniform bound on the large-support family `7 ≤ ω(n)`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    2 ≤ padicValNat 2 n → 5 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

/-- Proved bridge: small support `ω(n) < 7` makes the family finite, hence bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    2 ≤ padicValNat 2 n → 5 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    ¬ 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

lemma small_support_bound : H2 := by
  classical
  have hk : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = k → padicValNat 2 n ≤ B := by
    intro k
    let s : Finset ℕ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
    refine ⟨s.sup (fun n => padicValNat 2 n), ?_⟩
    intro n hn hcard
    have hmem : n ∈ s := by
      simp [s, hn, hcard]
    exact Finset.le_sup hmem
  let B : ℕ → ℕ := fun k => Classical.choose (hk k)
  have hB : ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k → padicValNat 2 n ≤ B k := by
    intro k
    exact Classical.choose_spec (hk k)
  refine ⟨(Finset.range 7).sup B, ?_⟩
  intro n hn hnsq hmod h5n hq4
  dsimp only
  intro hrep ha2 h5mem hcnt hodd_dvd hcross hsmall
  have hle6 : n.primeFactors.card ≤ 6 := by omega
  have hmem : n.primeFactors.card ∈ Finset.range 7 := by
    simp only [Finset.mem_range]
    omega
  exact le_trans (hB (n.primeFactors.card) n hn rfl) (Finset.le_sup hmem)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq hmod h5n hq4
  dsimp only
  intro hrep ha2 h5mem hcnt hodd_dvd hcross
  by_cases hbig : 7 ≤ n.primeFactors.card
  · exact le_trans (hA1 n hn hnsq hmod h5n hq4 hrep ha2 h5mem hcnt hodd_dvd hcross hbig)
      (Nat.le_max_left A1 A2)
  · exact le_trans (hA2 n hn hnsq hmod h5n hq4 hrep ha2 h5mem hcnt hodd_dvd hcross hbig)
      (Nat.le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R4
