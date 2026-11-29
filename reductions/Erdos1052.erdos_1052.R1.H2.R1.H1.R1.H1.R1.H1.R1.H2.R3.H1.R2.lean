import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1
-- Credit: @survexman

/-!
Split by the 2-adic valuation of `a = padicValNat 2 n`.

The sieve hypotheses of the step (classes `d = 16, 32, 64, 128, 256`), its Fermat-class hypotheses
(`d = 512, ..., 524288`) and `¬ 1048576 ∣ a` together say that `16 ∤ a`. So `a` is odd, or `a % 4 = 2`, or
`a % 8 = 4`, or `a % 16 = 8`. In the three even classes a Fermat prime divides `2 ^ a + 1` (`5`, `17`, `257`), hence
is a simple prime of `n` dividing no `p + 1`; the leaves `H1`, `H2`, `H3` keep only what the window search of the
merged proof of step `...R3.H1.R1.H3` uses (unitary perfect, kernel `3 ^ 7`, `64 ≤ a`, the class) and ask for a
contradiction. `H4` is the odd class with every hypothesis of the step.

Sizes measured with a replica of that search (same functions, the closed prime `5` replaced):
`H1` (`17` closed, start `[17, 23, 137, 547]`) about 2.0 million nodes, `H2` (`257` closed, start
`[11, 43, 257, 23, 137, 547]` since `258 = 2 * 3 * 43` and `44 = 4 * 11`) about 3.4 million nodes, `H3` 0.65 million
(this is the merged proof itself).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2

/-- No unitary perfect `2 ^ a * 3 ^ 7 * (squarefree)` with `a ≥ 64` and `a ≡ 4 (mod 8)` (then `17 ∣ 2 ^ a + 1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 → False

/-- No unitary perfect `2 ^ a * 3 ^ 7 * (squarefree)` with `a ≥ 64` and `a ≡ 8 (mod 16)` (then `257 ∣ 2 ^ a + 1`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 16 = 8 → False

/-- No unitary perfect `2 ^ a * 3 ^ 7 * (squarefree)` with `a ≥ 64` and `a ≡ 2 (mod 4)` (then `5 ∣ 2 ^ a + 1`). -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 → False

/-- The odd class, with every hypothesis of the step. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n ≤ A

/-- The sieve, the Fermat classes and `¬ 2 ^ 20 ∣ a` leave only `16 ∤ a`. -/
theorem not_sixteen_dvd {a : ℕ}
    (sieve : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d)
    (ferm : ∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), a % (2 * d) ≠ d)
    (nohigh : ¬1048576 ∣ a) : a % 16 ≠ 0 := by
  intro t4
  have s := sieve 16 (by norm_num) (by norm_num) (by simp)
  have t5 : a % 32 = 0 := by omega
  clear s t4
  have s := sieve 32 (by norm_num) (by norm_num) (by simp)
  have t6 : a % 64 = 0 := by omega
  clear s t5
  have s := sieve 64 (by norm_num) (by norm_num) (by simp)
  have t7 : a % 128 = 0 := by omega
  clear s t6
  have s := sieve 128 (by norm_num) (by norm_num) (by simp)
  have t8 : a % 256 = 0 := by omega
  clear s t7
  have s := sieve 256 (by norm_num) (by norm_num) (by simp)
  have t9 : a % 512 = 0 := by omega
  clear s t8
  have s := ferm 512 (by simp)
  have t10 : a % 1024 = 0 := by omega
  clear s t9
  have s := ferm 1024 (by simp)
  have t11 : a % 2048 = 0 := by omega
  clear s t10
  have s := ferm 2048 (by simp)
  have t12 : a % 4096 = 0 := by omega
  clear s t11
  have s := ferm 4096 (by simp)
  have t13 : a % 8192 = 0 := by omega
  clear s t12
  have s := ferm 8192 (by simp)
  have t14 : a % 16384 = 0 := by omega
  clear s t13
  have s := ferm 16384 (by simp)
  have t15 : a % 32768 = 0 := by omega
  clear s t14
  have s := ferm 32768 (by simp)
  have t16 : a % 65536 = 0 := by omega
  clear s t15
  have s := ferm 65536 (by simp)
  have t17 : a % 131072 = 0 := by omega
  clear s t16
  have s := ferm 131072 (by simp)
  have t18 : a % 262144 = 0 := by omega
  clear s t17
  have s := ferm 262144 (by simp)
  have t19 : a % 524288 = 0 := by omega
  clear s t18
  have s := ferm 524288 (by simp)
  have t20 : a % 1048576 = 0 := by omega
  clear s t19
  exact nohigh (Nat.dvd_of_mod_eq_zero t20)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro h17 h257 h5 hodd
  obtain ⟨A, hA⟩ := hodd
  refine ⟨A, ?_⟩
  intro n perf ker seven hi sieve ferm odd no1291 nohigh
  have h16 := not_sixteen_dvd sieve ferm nohigh
  have h64 : 64 ≤ padicValNat 2 n := by omega
  by_cases r1 : padicValNat 2 n % 2 = 1
  · exact hA n perf ker seven hi sieve (odd r1) no1291 r1
  · by_cases r2 : padicValNat 2 n % 4 = 2
    · exact (h5 n perf ker seven h64 r2).elim
    · by_cases r4 : padicValNat 2 n % 8 = 4
      · exact (h17 n perf ker seven h64 r4).elim
      · exact (h257 n perf ker seven h64 (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2
