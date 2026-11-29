import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

/-!
Split the power-of-two leaf of the exponent-seven case by the size of the residual set P. The leaf supplies
P with (2^a+1) * 256 * prod (p+1) = 2^(a+1) * 243 * prod p, every p a prime above 3 outside {23, 137, 547},
and a = v_2(n) = 2^r with r >= 7, so a >= 128. The primes 23, 137, 547 lie outside P and divide neither
2^(a+1) nor 243, so none of them divides p+1. The abundancy of P lies in [U 2^128/(2^128+1), U) with
U = 243/128, and an exhaustive branch and bound shows that at most ten such primes never balance. So
|P| <= 10 is impossible (H1, proved for every a >= 128), and H2 keeps the leaf with |P| >= 11.
Credit: @ptc-prover-bot (the H1 argument), @m-miyawaki-m (the parent R1 and the residual balance).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R1

/-- At most ten residual primes cannot satisfy the exponent-seven residual balance when a >= 128. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ P : Finset ℕ, 128 ≤ a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    P.card ≤ 10 → False

/-- The leaf with at least eleven residual primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∃ r : ℕ, 7 ≤ r ∧ padicValNat 2 n = 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∣ n ∧ 3 < q ∧ n.factorization q = 1 ∧ 2 * padicValNat 2 n ∣ q - 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) ∧
      (2 ^ padicValNat 2 n + 1) * 256 * (∏ p ∈ P, (p + 1)) =
        2 ^ (padicValNat 2 n + 1) * 243 * (∏ p ∈ P, p) ∧
      (∑ p ∈ P, padicValNat 2 (p + 1)) + 7 = padicValNat 2 n ∧
      (∑ p ∈ P, padicValNat 3 (p + 1)) = 5 ∧ 11 ≤ P.card) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H4 := by
  intro g1 g2
  obtain ⟨A, hA⟩ := g2
  refine ⟨A, fun n hn hk h3 hd hr hq hP => ?_⟩
  obtain ⟨P, hp, E, h2s, h3s⟩ := hP
  obtain ⟨r, hr7, hra⟩ := hr
  by_cases hc : 11 ≤ P.card
  · exact hA n hn hk h3 hd ⟨r, hr7, hra⟩ hq ⟨P, hp, E, h2s, h3s, hc⟩
  · have h128 : 128 ≤ padicValNat 2 n := by
      rw [hra]
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr7
    exact (g1 (padicValNat 2 n) P h128 hp E (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R1

