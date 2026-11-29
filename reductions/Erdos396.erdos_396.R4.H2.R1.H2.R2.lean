import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1

/-! A counting reduction for higher carries on factorial progressions. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R2

/-- On a progression absorbing the small primes, sufficiently many windows
have a carry in each cofactor obtained by stripping off one large prime.
This counting problem ignores multiplicities entirely. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, 2 * k ≤ B ∧
    let D := B.factorial ^ (k + 1)
    ∀ T : ℕ, ∃ X : ℕ, T ≤ X ∧
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 X ∧ 2 * (k + 1) * X < B * S.card ∧
        ∀ t ∈ S, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → B < p →
          D * t = p * q + (i + 1) →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

/-- Square-divisor sieve on a fixed progression. For each offset and
prime square the bad indices occupy at most one residue class, since
every prime under consideration exceeds B and D is a factorial power. -/
def H2 : Prop :=
  ∀ k B : ℕ, 5 ≤ k → 2 * k ≤ B →
    let D := B.factorial ^ (k + 1)
    ∃ T : ℕ, ∀ X ≥ T, ∃ E : Finset ℕ, B * E.card ≤ 2 * (k + 1) * X ∧
      ∀ t ∈ Finset.Icc 1 X, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ D * t - (i + 1) → t ∈ E

lemma lift_carry {p q i j : ℕ} (hp : p.Prime) (hi : i < p)
    (hj : 1 ≤ j) (hc : p ^ j ≤ 2 * (q % p ^ j)) :
    1 ≤ ((Finset.Icc 2 (Nat.log p (2 * (p * q + i)))).filter
      (fun a => p ^ a ≤ 2 * ((p * q + i) % p ^ a))).card := by
  have hrem := Nat.mod_lt q (pow_pos hp.pos j)
  have hlt : p * (q % p ^ j) + i < p * p ^ j := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hrem)
    rw [Nat.mul_succ] at this
    omega
  have hmod : (p * q + i) % p ^ (j + 1) = p * (q % p ^ j) + i := by
    rw [pow_succ', Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega : i < p * p ^ j),
      Nat.mod_eq_of_lt hlt]
  have hc' : p ^ (j + 1) ≤ 2 * ((p * q + i) % p ^ (j + 1)) := by
    rw [hmod, pow_succ']
    have := Nat.mul_le_mul_left p hc
    linarith
  have hb := hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  have hpos := pow_pos hp.pos (j + 1)
  exact Finset.card_pos.mpr ⟨j + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hb⟩, hc'⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨B, hB, hcount⟩ := h1 k hk
  let D := B.factorial ^ (k + 1)
  obtain ⟨T, hT⟩ := h2 k B hk hB
  obtain ⟨X, hX, S, hS, hcard, hgood⟩ := hcount T
  obtain ⟨E, hE, hbad⟩ := hT X hX
  have hnsub : ¬ S ⊆ E := fun h =>
    (not_lt_of_ge (Nat.mul_le_mul_left B (Finset.card_le_card h))) (hE.trans_lt hcard)
  obtain ⟨t, ht, hte⟩ := Finset.not_subset.mp hnsub
  have htI := hS ht
  have htpos := (Finset.mem_Icc.mp htI).1
  have hD1 : B.factorial ∣ D := dvd_pow_self _ (by omega : k + 1 ≠ 0)
  have hprod : 0 < D * t := Nat.mul_pos (pow_pos (Nat.factorial_pos B) _) htpos
  have hBdvd : B ∣ D * t :=
    ((Nat.dvd_factorial (by omega : 0 < B) le_rfl).trans hD1).trans (dvd_mul_right _ _)
  let n := D * t - 1
  have hn : n + 1 = D * t := by dsimp [n]; omega
  have hkn : k < n := by have := Nat.le_of_dvd hprod hBdvd; omega
  have hs (p : ℕ) (hp : p.Prime) (hle : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn]
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hle) _).trans (dvd_mul_right D t)
  have hm (p : ℕ) (hp : p.Prime) (hle : p ≤ B) : p ∣ n + 1 :=
    (dvd_pow_self _ (by omega : k + 1 ≠ 0)).trans (hs p hp hle)
  refine ⟨n, hkn, fun p hp h => hs p hp (by omega), fun p hp _ h => hm p hp (by omega), ?_⟩
  intro p hp hpk i hi
  by_cases hle : p ≤ B
  · rw [OMA.R_Erdos396_erdos_396_R4_H2_R1.middle_prime_factorization_zero
      hkn hp (by omega) (hm p hp hle) hi]
    exact Nat.zero_le _
  by_cases hd : p ∣ n - i
  · obtain ⟨q, hq⟩ := hd
    have heq : D * t = p * q + (i + 1) := by omega
    obtain ⟨j, hj, hc⟩ := hgood t ht i hi p q hp (by omega) heq
    have hnsq : ¬ p ^ 2 ∣ n - i := by
      intro h
      apply hte (hbad t htI i hi p hp (by omega) _)
      change p ^ 2 ∣ D * t - (i + 1)
      simpa only [show D * t - (i + 1) = n - i by omega] using h
    have hv := OMA.R_Erdos396_erdos_396_R4_H2_R1.factorization_le_one_of_not_sq_dvd
      hp (by omega : n - i ≠ 0) hnsq
    apply hv.trans
    rw [show n = p * q + i by omega]
    exact lift_carry hp (by omega) hj hc
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R2
