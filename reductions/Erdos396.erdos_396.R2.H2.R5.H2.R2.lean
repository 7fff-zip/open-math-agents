import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5

/-! A prime-product sieve for the large-prime carry condition. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2

open Finset
open scoped Classical

/-- If doubling pq+i is carry-free, every digit of its cofactor q
lies in the lower half of the digit alphabet. -/
def H1 : Prop :=
  ∀ p q i : ℕ, p.Prime → i < p → ¬ p ∣ (p * q + i).centralBinom →
    ∀ j : ℕ, 2 * (q / p ^ j % p) < p

/-- Sieve the products of primes with lower-half-digit cofactors.
Only the last k+1 residues in each block of length M can hit a window.
Taking the image counts a block once even when several products hit it. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ s₀ : ℕ,
    ∃ s T : ℕ, s₀ ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
      let hits := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p
      (hits.image (fun x => x / M)).card +
        ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
        2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1)) < T

lemma cofactor_digits : H1 := by
  intro p q i hp hi hn j
  let n := p * q + i
  let a := p ^ (j + 1)
  have hquot : n / a = q / p ^ j := by
    dsimp [n, a]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt hi, Nat.add_zero]
  by_contra! hd
  have h := Nat.div_mul_le_self (n % (a * p)) a
  rw [Nat.mod_mul_right_div_self, hquot] at h
  have hd' := Nat.mul_le_mul_right a hd
  have hcarry : p ^ (j + 2) ≤ n % p ^ (j + 2) + n % p ^ (j + 2) := by
    change a * p ≤ n % (a * p) + n % (a * p)
    rw [Nat.mul_comm p a, Nat.mul_assoc] at hd'
    omega
  apply hn
  change p ∣ n.centralBinom
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 3 + Nat.log p (n + n))]
  apply card_pos.mpr
  exact ⟨j + 2, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩⟩

private lemma descending_product (n m : ℕ) :
    n.descFactorial m = ∏ i ∈ range m, (n - i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, prod_range_succ, ih, mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5.H2 := by
  classical
  intro digits sieve k
  obtain ⟨B, hB, hk, h⟩ := sieve k
  refine ⟨B, hB, hk, fun M hM hs s₀ => ?_⟩
  obtain ⟨s, T, hs₀, hQ, hT, hcount⟩ := h M hM hs s₀
  let hits := (range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p
  let bad := hits.image (fun x => x / M)
  change bad.card + _ < T at hcount
  refine ⟨s, T, hs₀, hQ, hT, range T \ bad, sdiff_subset, ?_, ?_⟩
  · have h := card_sdiff_add_card (range T) bad
    have h' := card_le_card (subset_union_left (s₁ := range T) (s₂ := bad))
    rw [card_range] at h'
    change _ + 2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) < _
    omega
  · intro t ht p hp hlarge
    let n := M * (t + 1) - 1
    change p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom
    intro hd
    by_contra hn
    obtain ⟨htT, htBad⟩ := mem_sdiff.mp ht
    apply htBad
    rw [descending_product] at hd
    obtain ⟨i, hi, q, hq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hik := mem_range.mp hi
    have hnform : n = M * t + M - 1 := by simp [n, Nat.mul_add]
    have hsplit : p * q = M * t + (M - (i + 1)) := by omega
    have hrem : M - (i + 1) < M := by omega
    have hmod : (p * q) % M = M - (i + 1) := by
      rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem]
    have hdiv : (p * q) / M = t := by
      rw [hsplit, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hrem, Nat.add_zero]
    have htop := Nat.mul_le_mul_left M (mem_range.mp htT : t + 1 ≤ T)
    rw [Nat.mul_succ] at htop
    have hn' : p * q + i = n := by omega
    apply mem_image.mpr
    refine ⟨p * q, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, p, q, hp, hlarge, rfl, ?_⟩, hdiv⟩
    · omega
    · exact digits p q i hp (by omega) (by rwa [hn'])

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2
