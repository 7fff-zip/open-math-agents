import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

/-! Reduce the density of self-dividing windows to a joint test at large
primes and a single-index estimate for failures at smaller primes. -/

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R2 of step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3
-- Credit: @sn31122

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R2

open Finset
open scoped Classical

/-- For the primes above the power cutoff, test only the bounded string of
base-p remainders of the quotient after removing the prime power. The same
density constant must work at every depth. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ r : ℕ, 2 ≤ r → ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter fun a => ∀ i ∈ range (k + 2), ∀ p : ℕ, p.Prime →
        2 * (N + k + 2) < p ^ (r + 1) →
        let t := a + i + 1
        let e := t.factorization p
        let u := t / p ^ e
        e ≤ ((Icc 1 (r - e)).filter fun j => p ^ j ≤ 2 * (u % p ^ j)).card).card

/-- The single-index error from primes below the power cutoff can be made
arbitrarily small by raising the depth. This follows from the case `ℓ = 1`
of Ford and Konyagin's small-prime estimate in Proposition 1. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ r M : ℕ, 2 ≤ r ∧ ∀ X ≥ M, D *
    ((range X).filter fun b => ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
      (b + 1).centralBinom.factorization p < (b + 1).factorization p).card ≤ X

/-- Removing a trailing string of e zero digits subtracts e from the
last possible carry position. The bound applies even when e is zero. -/
theorem factorization_shifted_carries {p e u r : ℕ} (hp : p.Prime)
    (hbound : 2 * (p ^ e * u) < p ^ (r + 1)) :
    (p ^ e * u).centralBinom.factorization p =
      ((Icc 1 (r - e)).filter fun j => p ^ j ≤ 2 * (u % p ^ j)).card := by
  let t := p ^ e * u
  have hlog : Nat.log p (t + t) < r + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (by simpa [t, two_mul] using hbound)
  rw [show p ^ e * u = t from rfl, Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hlog]
  let S := (Icc 1 (r - e)).filter fun j => p ^ j ≤ 2 * (u % p ^ j)
  have hshift (j : ℕ) :
      p ^ (e + j) ≤ t % p ^ (e + j) + t % p ^ (e + j) ↔
        p ^ j ≤ 2 * (u % p ^ j) := by
    rw [pow_add, show t = p ^ e * u from rfl, Nat.mul_mod_mul_left, ← Nat.mul_add,
      Nat.mul_le_mul_left_iff (Nat.pow_pos hp.pos), two_mul]
  have heq :
      (Ico 1 (r + 1)).filter (fun z => p ^ z ≤ t % p ^ z + t % p ^ z) =
        S.image (e + ·) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzrange, hcarry⟩ := mem_filter.mp hz
      have hrange := mem_Ico.mp hzrange
      have hez : e < z := by
        by_contra! hze
        have hd : p ^ z ∣ t := (pow_dvd_pow p hze).trans (dvd_mul_right _ _)
        rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at hcarry
        exact (Nat.not_le_of_lt (Nat.pow_pos hp.pos)) hcarry
      have hz' : e + (z - e) = z := by omega
      refine mem_image.mpr ⟨z - e, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hz'⟩
      apply (hshift (z - e)).mp
      rwa [hz']
    · intro hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      obtain ⟨hjrange, hcarry⟩ := mem_filter.mp hj
      have hrange := mem_Icc.mp hjrange
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (hshift j).mpr hcarry⟩
  rw [heq, card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H3 := by
  intro large small _ _ k hk witness
  obtain ⟨d, hd, hlarge⟩ := large k hk witness
  let L := k + 2
  obtain ⟨r, B, hr, hsmall⟩ := small (4 * d * L)
  refine ⟨2 * d, by omega, fun M => ?_⟩
  obtain ⟨N, hN, hmany⟩ := hlarge r hr (max M (max L B))
  have hNM : M ≤ N := by omega
  have hLN : L ≤ N := by omega
  have hBN : B ≤ N := by omega
  refine ⟨N, hNM, ?_⟩
  let X := N + L
  let P (b : ℕ) := ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
    (b + 1).centralBinom.factorization p < (b + 1).factorization p
  let E := (range X).filter P
  let W := (range N).filter fun a => ∃ i ∈ range L, P (a + i)
  let G := (range N).filter fun a => ∀ i ∈ range L,
    a + i + 1 ∣ (a + i + 1).centralBinom
  let A := (range N).filter fun a => ∀ i ∈ range L, ∀ p : ℕ, p.Prime →
    2 * (N + k + 2) < p ^ (r + 1) →
    let t := a + i + 1
    let e := t.factorization p
    let u := t / p ^ e
    e ≤ ((Icc 1 (r - e)).filter fun j => p ^ j ≤ 2 * (u % p ^ j)).card
  have hE : 4 * d * L * E.card ≤ X := hsmall X (by dsimp [X]; omega)
  have hW : W.card ≤ L * E.card := by
    let failures := fun i => (range N).filter fun a => P (a + i)
    have hWsub : W ⊆ (range L).biUnion failures := by
      intro a ha
      obtain ⟨haN, i, hi, hP⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨haN, hP⟩⟩
    have hfail (i : ℕ) (hi : i ∈ range L) : (failures i).card ≤ E.card := by
      refine card_le_card_of_injOn (· + i) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro a ha
      obtain ⟨haN, hP⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hP⟩
      have := mem_range.mp haN
      have := mem_range.mp hi
      dsimp [X]
      omega
    calc
      W.card ≤ ∑ i ∈ range L, (failures i).card := (card_le_card hWsub).trans card_biUnion_le
      _ ≤ ∑ _i ∈ range L, E.card := sum_le_sum hfail
      _ = L * E.card := by simp
  have hsub : A ⊆ G ∪ W := by
    intro a ha
    by_cases hw : a ∈ W
    · exact mem_union_right G hw
    apply mem_union_left
    obtain ⟨haN, haTest⟩ := mem_filter.mp ha
    simp only [G, mem_filter]
    refine ⟨haN, fun i hi => ?_⟩
    let t := a + i + 1
    have ht : t ≠ 0 := by dsimp [t]; omega
    apply (Nat.factorization_le_iff_dvd ht (Nat.centralBinom_ne_zero t)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hcut : 2 * X < p ^ (r + 1)
      · have he : p ^ t.factorization p ∣ t :=
          (hp.pow_dvd_iff_le_factorization ht).mpr le_rfl
        have hmul := Nat.mul_div_cancel' he
        have htX : t ≤ X := by
          have := mem_range.mp haN
          have := mem_range.mp hi
          dsimp [X, t]
          omega
        have hbound : 2 * (p ^ t.factorization p * (t / p ^ t.factorization p)) <
            p ^ (r + 1) := by rw [hmul]; omega
        have hc := factorization_shifted_carries hp hbound
        rw [hmul] at hc
        rw [hc]
        exact haTest i hi p hp (by simpa [X, L, Nat.add_assoc] using hcut)
      · exact le_of_not_gt fun hbad => hw (mem_filter.mpr
          ⟨haN, i, hi, p, hp, le_of_not_gt hcut, hbad⟩)
    · rw [Nat.factorization_eq_zero_of_not_prime t hp]
      exact Nat.zero_le _
  have hcount := (card_le_card hsub).trans (card_union_le G W)
  change N ≤ d * A.card at hmany
  change N ≤ 2 * d * G.card
  have hscaled := Nat.mul_le_mul_left (2 * d) hcount
  have heScaled : 4 * d * W.card ≤ X := calc
    _ ≤ (4 * d) * (L * E.card) := Nat.mul_le_mul_left _ hW
    _ = 4 * d * L * E.card := by ring
    _ ≤ X := hE
  have hscaledW : 2 * d * W.card ≤ N := by
    rw [show 4 * d * W.card = 2 * (2 * d * W.card) by ring] at heScaled
    dsimp [X] at heScaled
    omega
  rw [Nat.mul_add, show 2 * d * A.card = 2 * (d * A.card) by ring] at hscaled
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R2
