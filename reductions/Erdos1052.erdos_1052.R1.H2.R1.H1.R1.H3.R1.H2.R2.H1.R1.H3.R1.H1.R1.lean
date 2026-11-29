import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1

/-- A seed prime of 2^d+1 whose successor closure hits a forbidden residue
excludes every odd multiple of d. The finite test applies before the
squarefree and coprime assumptions. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 14155777 ∈ S → Odd (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ d ∈ ({7, 13, 19, 73, 97, 157, 181, 193, 211, 241, 271, 283,
        331, 337, 367, 373, 397, 421, 433, 499, 541, 571, 577, 607,
        661, 709, 727, 751, 769, 787, 823, 853, 877, 883, 937, 967,
        991, 997, 1009, 1021, 1039, 1093, 1153, 1171, 1201, 1237, 1249, 1279,
        1291, 1327, 1399} : Finset ℕ), ¬ d ∣ padicValNat 2 n)

/-- The odd phase after excluding the 51 additional divisor classes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 131072 ∣ n.factorization 5 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀u : ℕ, Odd u → n.factorization 5=2^18*u → 14155777∈S →
    512∣n.factorization 14155777 →
    n.factorization 5=(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 5) →
    n.factorization 14155777=1+u.factorization 14155777+(∑p∈(n.primeFactors \ ({2,5,14155777} : Finset ℕ)),(p+1).factorization 14155777) →
    (∀ d ∈ ({7, 13, 19, 73, 97, 157, 181, 193, 211, 241, 271, 283,
        331, 337, 367, 373, 397, 421, 433, 499, 541, 571, 577, 607,
        661, 709, 727, 751, 769, 787, 823, 853, 877, 883, 937, 967,
        991, 997, 1009, 1021, 1039, 1093, 1153, 1171, 1201, 1237, 1249, 1279,
        1291, 1327, 1399} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    let U:=2^n.factorization 2+1
    let V:=(5^n.factorization 5+1)/2
    let W:=(14155777^n.factorization 14155777+1)/2
    Squarefree U → Squarefree W → U.Coprime V → U.Coprime W → V.Coprime W → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1.H1 := by
  intro sieve bound
  obtain ⟨A, hA⟩ := bound
  refine ⟨A, ?_⟩
  intro n hn S hs hcard hfive h5val h3 ha hARes hSimple hEven hSource hNoSq hLarge
    u hu h5Exp hY hYExp hE5 hEY
  have hOdd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  exact hA n hn S hs hcard hfive h5val h3 ha hARes hSimple hEven hSource hNoSq hLarge
    u hu h5Exp hY hYExp hE5 hEY (sieve n hn S hs hcard hfive hY hOdd hSimple)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1

