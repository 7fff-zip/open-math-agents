import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5

/-!
# Splitting the large-prime carry condition: top smoothness and conditional carries

Write `n = M * (t + 1) - 1`. For a prime `p` above `2 ^ s` dividing some `n - i` with `i ≤ k`,
there are two regimes. If `p * p > 2 * n`, then `n` has at most two base `p` digits with
lowest digit `i < p / 2` and top digit `n / p < p / 2`, so Kummer gives `p ∤ centralBinom n`;
such primes must therefore be absent. This is a simultaneous smoothness condition on the
`k + 1` consecutive values `n - i` (H1, a positive lower density, uniform in `M`).
For the remaining primes `p * p ≤ 2 * n` a carry has to occur; H2 asserts that, among
the windows passing the smoothness test, a positive proportion (uniform in `M`) also has
all those carries. The main theorem turns the two densities into the explicit counting
bound of the target: it chooses `B` against the product of the two densities, takes `s`
large so that the loss `(4/3) (32/81)^s T` is negligible, and `T` large to absorb
`sqrt (M * T)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3

open Nat Finset
open scoped Classical

/-- Simultaneous top smoothness of `k + 1` consecutive endpoint values has positive
lower density, uniformly in the modulus `M` and the cutoff `s`. -/
def H1 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ s : ℕ, ∃ T₀ : ℕ,
  ∀ T, T₀ ≤ T → T ≤ D * ((range T).filter (fun t => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)))).card

/-- Among top smooth windows, the windows where every remaining large prime carries
form a positive proportion, uniformly in `M` and `s`. -/
def H2 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ s : ℕ, ∃ T₀ : ℕ,
  ∀ T, T₀ ≤ T → ((range T).filter (fun t => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)))).card ≤
    D * ((range T).filter (fun t => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1) → p ∣ (M * (t + 1) - 1).centralBinom))).card

lemma pow_aux (s : ℕ) : 64 ^ s * (64 + 17 * s) ≤ 64 * 81 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 64 ^ s ≤ 81 ^ s := Nat.pow_le_pow_left (by norm_num) s
    rw [pow_succ, pow_succ]
    nlinarith

lemma loss_small (C s T : ℕ) (hs : 64 * C ≤ s) :
    2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) * C ≤ T := by
  have hX : 2 * 2 ^ (4 * s + 1) * 2 ^ s = 4 * 32 ^ s := by
    rw [pow_succ, pow_mul]
    have : (2 : ℕ) ^ s * 16 ^ s = 32 ^ s := by rw [← mul_pow]; norm_num
    calc 2 * ((2 ^ 4) ^ s * 2) * 2 ^ s = 4 * (2 ^ s * 16 ^ s) := by ring
      _ = 4 * 32 ^ s := by rw [this]
  have hY : (3 : ℕ) ^ (4 * s + 1) = 3 * 81 ^ s := by
    rw [pow_succ, pow_mul]; ring_nf
  have h32 : 32 ^ s ≤ 64 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have ha := pow_aux s
  have hm1 : 64 * C * 32 ^ s ≤ s * 64 ^ s := Nat.mul_le_mul hs h32
  have hm2 : 17 * (s * 64 ^ s) ≤ 64 * 81 ^ s := by
    have e : 64 ^ s * (64 + 17 * s) = 64 * 64 ^ s + 17 * (s * 64 ^ s) := by ring
    omega
  have hXC : 4 * 32 ^ s * C ≤ 3 * 81 ^ s := by
    have e1 : 64 * C * 32 ^ s = 64 * (C * 32 ^ s) := by ring
    have e2 : 4 * 32 ^ s * C = 4 * (C * 32 ^ s) := by ring
    rw [e2]
    omega
  rw [hX, hY]
  set Y := 3 * 81 ^ s with hYdef
  have hYpos : 0 < Y := by positivity
  have hd := Nat.div_mul_le_self (4 * 32 ^ s * T) Y
  apply Nat.le_of_mul_le_mul_right _ hYpos
  calc 4 * 32 ^ s * T / Y * C * Y = 4 * 32 ^ s * T / Y * Y * C := by ring
    _ ≤ 4 * 32 ^ s * T * C := Nat.mul_le_mul_right _ hd
    _ = (4 * 32 ^ s * C) * T := by ring
    _ ≤ Y * T := Nat.mul_le_mul_right _ hXC
    _ = T * Y := by ring

lemma sqrt_small (M T N : ℕ) (h : N * N * M ≤ T) : Nat.sqrt (M * T) * N ≤ T := by
  have hq := Nat.sqrt_le' (M * T)
  by_contra hc
  push Not at hc
  have h1 : T * T < (Nat.sqrt (M * T) * N) * (Nat.sqrt (M * T) * N) :=
    Nat.mul_self_lt_mul_self hc
  have h2 : (Nat.sqrt (M * T) * N) * (Nat.sqrt (M * T) * N) ≤ M * T * (N * N) := by
    rw [show (Nat.sqrt (M * T) * N) * (Nat.sqrt (M * T) * N)
      = Nat.sqrt (M * T) ^ 2 * (N * N) by ring]
    exact Nat.mul_le_mul_right _ hq
  have h3 : M * T * (N * N) ≤ T * T := by
    rw [show M * T * (N * N) = (N * N * M) * T by ring]
    exact Nat.mul_le_mul_right _ h
  omega

lemma dvd_desc {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ k : ℕ, p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i := by
  intro k
  induction k with
  | zero =>
    intro h
    exact ⟨0, le_rfl, by simpa using h⟩
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, by omega, hd⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5.H2 := by
  intro h1 h2 k
  obtain ⟨D1, hD1, hS1⟩ := h1 k
  obtain ⟨D2, hD2, hS2⟩ := h2 k
  set D := D1 * D2 with hDdef
  have hD : 0 < D := Nat.mul_pos hD1 hD2
  set B := 8 * (k + 1) * D with hBdef
  have hB8 : 8 ≤ B := by
    have : 1 ≤ (k + 1) * D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hkB : k < B := by nlinarith
  refine ⟨B, by omega, hkB, fun M hM _ s₀ => ?_⟩
  set s := s₀ + B + 64 * (8 * D) with hsdef
  obtain ⟨T1, hT1⟩ := hS1 M hM s
  obtain ⟨T2, hT2⟩ := hS2 M hM s
  set T := T1 + T2 + (2 ^ s) ^ (4 * s + 1) + B * B * M + B with hTdef
  have hBs : B ≤ 2 ^ s :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  let S := (range T).filter (fun t => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)))
  let G := (range T).filter (fun t => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1) → p ∣ (M * (t + 1) - 1).centralBinom))
  have hA : T ≤ D1 * S.card := hT1 T (by omega)
  have hBb : S.card ≤ D2 * G.card := hT2 T (by omega)
  have hTG : T ≤ D * G.card := by
    calc T ≤ D1 * S.card := hA
      _ ≤ D1 * (D2 * G.card) := Nat.mul_le_mul_left _ hBb
      _ = D * G.card := by rw [hDdef]; ring
  refine ⟨s, T, by omega, hBs, by omega, G, filter_subset _ _, ?_, ?_⟩
  · show (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
      2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) < G.card
    set L := 2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) with hL
    set q := Nat.sqrt (M * T) with hq
    have hLs : L * (8 * D) ≤ T := loss_small (8 * D) s T (by omega)
    have hqs : q * B ≤ T := sqrt_small M T B (by omega)
    have hdiv : T / B * B ≤ T := Nat.div_mul_le_self T B
    have hBT : B ≤ T := by omega
    have key : 8 * D * ((k + 1) * (T / B + q + 1) + L) =
        T / B * B + q * B + B + L * (8 * D) := by rw [hBdef]; ring
    have hlt : 8 * D * ((k + 1) * (T / B + q + 1) + L) < 8 * D * G.card := by
      rw [key]
      have : 8 * D * G.card = 8 * (D * G.card) := by ring
      rw [this]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro t ht p hp hps hd
    change p ∣ (M * (t + 1) - 1).descFactorial (k + 1) at hd
    change p ∣ (M * (t + 1) - 1).centralBinom
    obtain ⟨_, hsm, hca⟩ := by simpa [G] using ht
    obtain ⟨i, hi, hpi⟩ := dvd_desc hp _ k hd
    exact hca i hi p hp hps hpi (hsm i hi p hp hps hpi)

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3
