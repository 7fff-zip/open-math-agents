import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5

/-! Reduce the large-prime carry condition to counting occupied blocks of
products p*q. A vanishing density allowance absorbs both error terms. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1

open Finset
open scoped Classical

/-- Count blocks containing a bad product in their last k+1 positions. A bad
product has the form p*q with all the base-p remainders of q in the lower
half. The image counts each block once even if several products hit it.
The allowed error per block is the reciprocal of the prime cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ a : ℕ,
    ∃ s T : ℕ, a ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
      let products := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
      (products.image (fun x => x / M)).card + (k + 1) * (T / B) + T / (2 ^ s) < T

/-- At cutoff Q both errors together cost at most T/Q once s is large. -/
def H2 : Prop :=
  ∀ k M : ℕ, ∃ a : ℕ, ∀ s T : ℕ, a ≤ s → (2 ^ s) ^ (4 * s + 1) ≤ T →
    (k + 1) * (Nat.sqrt (M * T) + 1) +
      2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) ≤ T / (2 ^ s)

private lemma exponential_bound {s : ℕ} (hs : 5 ≤ s) :
    8 * 64 ^ s ≤ 3 * 81 ^ s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add]
  have hbase : 8 * 64 ^ 5 ≤ 3 * 81 ^ 5 := by decide
  simpa only [mul_assoc] using Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by decide : 64 ≤ 81) u)

theorem error_bound : H2 := by
  intro k M
  let C := 4 * (k + 1)
  refine ⟨max 5 (C ^ 2 * (M + 1)), fun s T hs hT => ?_⟩
  let Q := 2 ^ s
  have hQ : 0 < Q := pow_pos (by decide : 0 < 2) _
  have hC : C ^ 2 * (M + 1) ≤ Q := by
    have := Nat.lt_two_pow_self (n := s)
    dsimp [Q]
    omega
  have h3 : Q ^ 3 ≤ T := (Nat.pow_le_pow_right hQ (by omega : 3 ≤ 4 * s + 1)).trans hT
  have hlin : C * Q ≤ T := calc
    C * Q ≤ Q * Q := Nat.mul_le_mul_right _ (by nlinarith [hC] : C ≤ Q)
    _ ≤ Q ^ 3 := by simpa [sq] using (Nat.pow_le_pow_right hQ (by decide : 2 ≤ 3))
    _ ≤ T := h3
  have hsq : (C * Q) ^ 2 * M ≤ T := calc
    _ = (C ^ 2 * M) * Q ^ 2 := by ring
    _ ≤ Q * Q ^ 2 := Nat.mul_le_mul_right _ (by nlinarith [hC])
    _ = Q ^ 3 := by ring
    _ ≤ T := h3
  have hroot : C * Q * Nat.sqrt (M * T) ≤ T := by
    have h : (C * Q * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := calc
      _ = (C * Q) ^ 2 * (Nat.sqrt (M * T)) ^ 2 := mul_pow _ _ _
      _ ≤ (C * Q) ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = ((C * Q) ^ 2 * M) * T := by ring
      _ ≤ T ^ 2 := by simpa [sq] using Nat.mul_le_mul_right T hsq
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have hcoeff : (2 * 2 ^ (4 * s + 1) * Q) * (2 * Q) ≤ 3 ^ (4 * s + 1) := by
    dsimp [Q]
    rw [pow_succ, pow_succ, pow_mul, pow_mul]
    calc
      _ = 8 * ((2 ^ 4 * 2 * 2) ^ s) := by simp only [mul_pow]; ring
      _ ≤ 3 * 81 ^ s := exponential_bound (by omega)
      _ = _ := by ring
  let L := 2 * 2 ^ (4 * s + 1) * Q * T / 3 ^ (4 * s + 1)
  have hloss : L * (2 * Q) ≤ T := by
    apply Nat.le_of_mul_le_mul_right (c := 3 ^ (4 * s + 1)) _ (by positivity)
    calc
      _ = (L * 3 ^ (4 * s + 1)) * (2 * Q) := by ring
      _ ≤ (2 * 2 ^ (4 * s + 1) * Q * T) * (2 * Q) :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = T * ((2 * 2 ^ (4 * s + 1) * Q) * (2 * Q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcoeff
  change (k + 1) * (Nat.sqrt (M * T) + 1) + L ≤ T / Q
  apply (Nat.le_div_iff_mul_le hQ).mpr
  dsimp [C] at hlin hroot
  nlinarith only [hlin, hroot, hloss]

private lemma carry_from_quotient {p n j : ℕ} (hp : p.Prime)
    (h : p ^ j ≤ 2 * ((n / p) % p ^ j)) : p ∣ n.centralBinom := by
  have hc : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    rw [pow_succ']
    rw [← Nat.mod_mul_right_div_self n p (p ^ j)] at h
    calc
      _ ≤ p * (2 * (n % (p * p ^ j) / p)) := Nat.mul_le_mul_left p h
      _ = 2 * ((n % (p * p ^ j) / p) * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 2 + Nat.log p (n + n))]
  exact card_pos.mpr ⟨j + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩

private lemma factor_hit {n p : ℕ} (hp : p.Prime) (m : ℕ)
    (hd : p ∣ n.descFactorial m) : ∃ i < m, p ∣ n - i := by
  induction m with
  | zero => exact (hp.not_dvd_one (by simpa using hd)).elim
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨m, by omega, h⟩
    · obtain ⟨i, hi, hdiv⟩ := ih h
      exact ⟨i, by omega, hdiv⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5.H2 := by
  classical
  intro hcount herror k
  obtain ⟨B, hB, hk, hblocks⟩ := hcount k
  refine ⟨B, hB, hk, fun M hM hsm s₀ => ?_⟩
  obtain ⟨a, ha⟩ := herror k M
  obtain ⟨s, T, hs, hQ, hT, hcount⟩ := hblocks M hM hsm (max a s₀)
  let products := (range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let bad := products.image (fun x => x / M)
  change bad.card + (k + 1) * (T / B) + T / (2 ^ s) < T at hcount
  refine ⟨s, T, by omega, hQ, hT, range T \ bad, sdiff_subset, ?_, ?_⟩
  · have he := ha s T (by omega) hT
    have hcard := card_sdiff_add_card (range T) bad
    have hle := card_le_card (subset_union_left (s₁ := range T) (s₂ := bad))
    rw [card_range] at hle
    change (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
      2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) < _
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  · intro t ht p hp hlarge
    let n := M * (t + 1) - 1
    change p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom
    intro hdiv
    obtain ⟨i, hi, hpi⟩ := factor_hit hp (k + 1) hdiv
    obtain ⟨htT, hgood⟩ := mem_sdiff.mp ht
    have htlt := mem_range.mp htT
    let x := n - i
    let r := M - 1 - i
    have hr : r < M := by dsimp [r]; omega
    have hx : x = r + M * t := by dsimp [x, r, n]; rw [Nat.mul_add, Nat.mul_one]; omega
    have hxmod : x % M = r := by simp [hx, Nat.mod_eq_of_lt hr]
    have hxdiv : x / M = t := by simp [hx, Nat.add_mul_div_left, Nat.div_eq_of_lt hr, show 0 < M by omega]
    obtain ⟨q, hq⟩ := hpi
    change x = p * q at hq
    have hni : n = i + p * q := by
      have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
      dsimp [x, n] at hq ⊢
      omega
    have hnq : n / p = q := by simp [hni, Nat.add_mul_div_left, hp.pos, Nat.div_eq_of_lt (show i < p by omega)]
    by_contra hfail
    apply hgood
    apply mem_image.mpr ⟨x, ?_, hxdiv⟩
    apply mem_filter.mpr
    have hmt := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
    have hpos := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
    refine ⟨mem_range.mpr (by dsimp [x, n]; omega), ?_, p, q, hp, hlarge, hq, ?_⟩
    · rw [hxmod]
      dsimp [r]
      omega
    · intro j
      by_contra! h
      exact hfail (carry_from_quotient hp (j := j) (by simpa only [hnq] using h))

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1
