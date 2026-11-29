import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

/-! A growing prime cutoff separates digit-sieve losses from cofactor correlations. -/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2

open Finset

/-- With T = Y^m, all digit-sieve costs up to the moving cutoff Y can be
absorbed into T/D. One can group primes by the largest a with p^a ≤ T
and use geometric decay in a for the digit boxes. -/
def H1 : Prop :=
  ∀ B M D : ℕ, 2 ≤ B → ∃ m N : ℕ, 2 ≤ m ∧ ∀ Y ≥ N,
    let T := Y ^ m
    ∃ R : ℕ → ℕ,
      D * (Nat.sqrt (M * T) + 1 + ∑ p ∈ (Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) ≤ T

/-- Above the power cutoff only cofactors of prime divisors need to be
tested. The same test on a single integer s applies at each shift:
for a large prime p dividing s, test the central binomial of s/p.
The density surplus is chosen before the power cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧ ∀ m ≥ 2, ∀ N : ℕ,
    ∃ Y ≥ max B N,
      let T := Y ^ m
      ∃ G : Finset ℕ, G ⊆ range T ∧ (k + 1) * (T / B) + T / D < G.card ∧
        ∀ t ∈ G, ∀ i ≤ k,
          let s := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i
          ∀ p ∈ s.primeFactors, Y < p → p ∣ (s / p).centralBinom

private lemma cofactor_carry {q p : ℕ} (hp : p.Prime) (hd : p ∣ q.centralBinom) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  have h := hp.factorization_pos_of_dvd (Nat.centralBinom_pos q).ne' hd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at h
  obtain ⟨j, hj⟩ := card_pos.mp h
  obtain ⟨hj, hc⟩ := mem_filter.mp hj
  exact ⟨j, (mem_Ico.mp hj).1, by omega⟩

-- Appending a low digit preserves a carry, as in the sibling reduction
-- Erdos396.erdos_396.R5.H3.R2. Its lifted position is at least two.
private lemma append_digit {p q i j : ℕ} (hp : p.Prime) (hi : i < p)
    (hc : p ^ j ≤ 2 * (q % p ^ j)) :
    p ^ (j + 1) ≤ 2 * ((p * q + i) % p ^ (j + 1)) := by
  have hr := Nat.mod_lt q (pow_pos hp.pos j)
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)
    nlinarith
  have he : p * q + i =
      (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    have := congrArg (fun x : ℕ => p * x + i) (Nat.mod_add_div q (p ^ j))
    rw [pow_succ]
    nlinarith
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, pow_succ]
  have := Nat.mul_le_mul_left p hc
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1.H3 := by
  intro hcost hruns k
  obtain ⟨B, D, hB, hk, hD, runs⟩ := hruns k
  let M := B.factorial ^ ((k + 1) ^ 2)
  obtain ⟨m, N, hm, cost⟩ := hcost B M (D * (k + 1)) hB
  obtain ⟨Y, hY, G, hGT, hcard, good⟩ := runs m hm N
  obtain ⟨R, hR⟩ := cost Y (by omega)
  refine ⟨B, hB, hk, Y ^ m, Y, R, G, hGT, ?_, ?_⟩
  · rw [Nat.mul_assoc, Nat.mul_comm D, ← Nat.le_div_iff_mul_le hD] at hR
    apply lt_of_le_of_lt _ hcard
    dsimp [M] at hR
    simp only [Nat.mul_add] at hR ⊢
    omega
  · intro t ht p hp hpy
    let n := M * (t + 1) - 1
    change ∀ i ≤ k, (2 * n < p ^ 2 → ¬ p ∣ n - i) ∧ _
    intro i hi
    have hM : k + 1 < M := (OMA.R_Erdos396_erdos_396_R5.small_primes k B hB).1
    have hn : i < n := by
      have hmul : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have hil : i + 1 < M := lt_of_le_of_lt (Nat.succ_le_succ hi) hM
      dsimp [n]
      omega
    have witness (hd : p ∣ n - i) :
        ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ 2 * (n % p ^ a) := by
      obtain ⟨j, hj, hc⟩ := cofactor_carry hp
        (good t ht i hi p (Nat.mem_primeFactors.mpr ⟨hp, hd, by change n-i ≠ 0; omega⟩) hpy)
      have hrec : p * ((n - i) / p) + i = n := by
        rw [Nat.mul_div_cancel' hd]
        omega
      exact ⟨j + 1, by omega, hrec ▸ append_digit hp (by omega : i < p) hc⟩
    constructor
    · intro hbig hd
      obtain ⟨a, ha, hc⟩ := witness hd
      have := Nat.pow_le_pow_right hp.pos ha
      have := Nat.mod_le n (p ^ a)
      omega
    · intro _ hd
      obtain ⟨a, ha, hc⟩ := witness hd
      exact ⟨a, by omega, hc⟩

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2
