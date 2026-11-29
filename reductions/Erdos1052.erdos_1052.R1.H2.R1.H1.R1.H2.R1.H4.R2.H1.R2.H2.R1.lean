import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1

/-- Explicit root and successor certificates eliminate the next 61 least-prime
factor classes. The same tests applied to the kernel eliminate 2-adic
valuations 1 through 9 of the even exponent of 257. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    (1024 ∣ n.factorization 257) ∧
    (∀ d ∈ ({5, 7, 17, 19, 31, 43, 47, 67, 89, 97, 101, 107,
        131, 163, 173, 191, 193, 211, 223, 229, 233, 317, 331, 353,
        359, 373, 383, 389, 397, 409, 443, 449, 457, 463, 479, 487,
        503, 523, 547, 571, 587, 613, 673, 701, 739, 751, 757, 769,
        821, 827, 863, 881, 907, 941, 953, 991, 1019, 1091, 1151, 1163,
        1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d)

/-- It remains to bound each least-prime-factor class that survives both sieves,
with the stronger divisibility constraint on the repeated exponent. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    8 < padicValNat 2 n →
    (∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (1024 ∣ n.factorization 257) →
    (∀ d ∈ ({5, 7, 17, 19, 31, 43, 47, 67, 89, 97, 101, 107,
        131, 163, 173, 191, 193, 211, 223, 229, 233, 317, 331, 353,
        359, 373, 383, 389, 397, 409, 443, 449, 457, 463, 479, 487,
        503, 523, 547, 571, 587, 613, 673, 701, 739, 751, 757, 769,
        821, 827, 863, 881, 907, 941, 953, 991, 1019, 1091, 1151, 1163,
        1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    padicValNat 2 n ≤ B (padicValNat 2 n / 8).minFac

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2.H2 := by
  intro sieve bound
  obtain ⟨B, hB⟩ := bound
  refine ⟨B, ?_⟩
  intro n hn hUnique hMod hEven hLarge hOld
  obtain ⟨hExponent, hNew⟩ := sieve n hn hUnique hMod hEven
  exact hB n hn hUnique hMod hEven hLarge hOld hExponent hNew

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1

