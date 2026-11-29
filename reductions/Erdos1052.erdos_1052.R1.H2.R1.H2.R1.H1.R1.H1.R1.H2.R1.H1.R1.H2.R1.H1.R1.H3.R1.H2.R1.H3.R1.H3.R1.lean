import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Basic

/-!
Jared Whalen (@CodeWhale44) directed this research. Codex found the decisive
successor factors by two-stage Pollard p−1 searches and wrote the Lean proofs.
The finite set of small primes comes from #62870, using AlfredMelson's table,
the chain arguments of sanchan and mattdorman, and DPS0340's branch.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1


def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    {2478250459649,9113387193240421672340993} ⊆ n.primeFactors →
    (∀ p ∈ n.primeFactors, p ≤ 10^16 → p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 65537, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 2478250459649, 4398113619967, 4398180729727, 10427695949023, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087, 9113387193240421672340993] : List ℕ)) →
    32 ∣ n.factorization 2478250459649 → 32 ∣ n.factorization 9113387193240421672340993 →
    2048 ∣ n.factorization 2478250459649 ∧
    1024 ∣ n.factorization 9113387193240421672340993 ∧ 10^101883 ≤ n ∧
    (4096 ∣ n.factorization 2478250459649 ∨ ((2478250459649^2048+1)/2) ∣ n) ∧
    (2048 ∣ n.factorization 9113387193240421672340993 ∨ ((9113387193240421672340993^1024+1)/2) ∣ n)

def H2 : Prop :=
∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) → well S → cap S → (∀ q∈L, q∣n) →
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) →
    80≤a → (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) →
    a%32=16 → (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) →
    v 65537%512=256 → (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) →
    32 ∣ v P → 32 ∣ v R → K⊆S → (∀ z∈E, 10^16<z) → 10≤S.card →
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) → (∃ z∈E, 6*z < 10^16*(S.card-3)) →
    4∣a → 16∣a → a%64≠32 → (∀ z∈S, z=65537 ∨ 40422≤z) →
    ¬7933∣n → ¬16381∣n → ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) → 65537∈S → 4≤S.card →
    B⊆W → W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} →
    (4398180729727 ∈ W ∧ 4398113619967 ∉ W) → 4096∣v P → 2048∣v R → a≤A

def H3 : Prop :=
∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) → well S → cap S → (∀ q∈L, q∣n) →
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) →
    80≤a → (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) →
    a%32=16 → (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) →
    v 65537%512=256 → (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) →
    32 ∣ v P → 32 ∣ v R → K⊆S → (∀ z∈E, 10^16<z) → 10≤S.card →
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) → (∃ z∈E, 6*z < 10^16*(S.card-3)) →
    4∣a → 16∣a → a%64≠32 → (∀ z∈S, z=65537 ∨ 40422≤z) →
    ¬7933∣n → ¬16381∣n → ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) → 65537∈S → 4≤S.card →
    B⊆W → W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} →
    (4398180729727 ∈ W ∧ 4398113619967 ∉ W) → (((P^2048+1)/2) ∣ n ∨ ((R^1024+1)/2) ∣ n) → a≤A

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro classified both someSource
  obtain ⟨A,ha⟩ := both
  obtain ⟨B,hb⟩ := someSource
  refine ⟨max A B,?_⟩
  intro n S
  dsimp only
  intro hn hns hS hf hprod seeds bigger h80 hthin small simple haMod noA hz noZ ep er sub far ten mass wit four sixteen residue lower no7933 no16381 noJoint zmem s4 must allowed right
  let K : Finset ℕ := {65537,2478250459649,9113387193240421672340993}
  let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have bothBases : ({2478250459649,9113387193240421672340993} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    have ks : ({2478250459649,9113387193240421672340993} : Finset ℕ) ⊆ K := by decide +kernel
    obtain ⟨pr,_,sq⟩ := (hS q).mp (sub (ks hq))
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  let smallLabels : List ℕ := [2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 65537, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 2478250459649, 4398113619967, 4398180729727, 10427695949023, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087, 9113387193240421672340993]
  have eligible : ∀ q ∈ n.primeFactors, q ≤ 10^16 → q ∈ smallLabels := by
    intro q hq lim
    by_cases two : q = 2
    · subst q; decide +kernel
    by_cases core : q ∈ K
    · exact List.mem_toFinset.mp ((by decide +kernel : K ⊆ smallLabels.toFinset) core)
    by_cases old : q ∈ L
    · exact List.mem_toFinset.mp ((by decide +kernel : L ⊆ smallLabels.toFinset) old)
    by_cases square : q^2 ∣ n
    · have mem := (hS q).mpr ⟨Nat.prime_of_mem_primeFactors hq,two,square⟩
      exact False.elim ((not_lt_of_ge lim) (far q (Finset.mem_sdiff.mpr ⟨mem,core⟩)))
    · have ok := allowed (Finset.mem_filter.mpr ⟨hq,two,square,lim,old⟩)
      exact List.mem_toFinset.mp ((by decide +kernel : (({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}:Finset ℕ) ∪ ({4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ)) ⊆ smallLabels.toFinset) ok)
  obtain ⟨_,_,_,cP,cR⟩ := classified n hn bothBases eligible ep er
  have evenCase := ha n S hn hns hS hf hprod seeds bigger h80 hthin small simple haMod noA hz noZ ep er sub far ten mass wit four sixteen residue lower no7933 no16381 noJoint zmem s4 must allowed right
  have someCase := hb n S hn hns hS hf hprod seeds bigger h80 hthin small simple haMod noA hz noZ ep er sub far ten mass wit four sixteen residue lower no7933 no16381 noJoint zmem s4 must allowed right
  rcases cP with pHigh | pSource
  · rcases cR with rHigh | rSource
    · exact (evenCase pHigh rHigh).trans (Nat.le_max_left A B)
    · exact (someCase (Or.inr rSource)).trans (Nat.le_max_right A B)
  · exact (someCase (Or.inl pSource)).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
