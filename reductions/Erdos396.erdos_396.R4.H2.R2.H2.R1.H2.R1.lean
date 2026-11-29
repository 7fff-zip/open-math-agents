import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-! A prime-cofactor sieve for windows at the ends of factorial blocks. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical BigOperators

/-- Adding an offset below p to a multiple of p leaves the digits above
the units digit equal to the digits of its cofactor. -/
private theorem shift_digits {n p q i : ℕ} (hp : 0 < p) (hi : i < p)
    (hn : n = i + p * q) (j : ℕ) :
    n / p ^ (j + 1) = q / p ^ j := by
  have hq : n / p = q := by
    rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hq]

/-- The first carry when doubling a cofactor occurs at an upper-half digit. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime →
    (p ∣ q.centralBinom ↔ ∃ j : ℕ, p ≤ 2 * ((q / p ^ j) % p))

/-- A covering estimate for exceptional multiples. The final k+1 residues
of each block of length M form its window. Map every exceptional multiple
in that strip to its block index before counting, so overlaps cost only once. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B Y T : ℕ, k + 2 ≤ B ∧ B ≤ Y ∧
    let M := B.factorial ^ (k + 1)
    let X := M * T - 1
    let hits := ((Ioc B X).filter Nat.Prime).biUnion fun p =>
      (((Icc 1 (X / p)).filter fun q =>
        M ≤ (p * q) % M + (k + 1) ∧ (Y < p ∨ ¬ p ∣ q.centralBinom)).image
        fun q => (p * q) / M)
    hits.card + (k + 1) * (∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1)) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H2 := by
  intro hc hs k
  obtain ⟨B, Y, T, hB, hY, hs⟩ := hs k
  let M := B.factorial ^ (k + 1)
  let X := M * T - 1
  let hits := ((Ioc B X).filter Nat.Prime).biUnion fun p =>
    (((Icc 1 (X / p)).filter fun q =>
      M ≤ (p * q) % M + (k + 1) ∧ (Y < p ∨ ¬ p ∣ q.centralBinom)).image
      fun q => (p * q) / M)
  let cost := (k + 1) * (∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1))
  change hits.card + cost < T at hs
  refine ⟨B, Y, T, hB, hY, ?_⟩
  have hM : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (Nat.succ_ne_zero k) _)
  have hMpos : 0 < M := by omega
  have hcount := card_le_card_sdiff_add_card (s := range T) (t := hits)
  rw [card_range] at hcount
  apply lt_of_lt_of_le (show cost < ((range T) \ hits).card by omega)
  apply card_le_card
  intro t ht
  obtain ⟨ht, hmiss⟩ := mem_sdiff.mp ht
  refine mem_filter.mpr ⟨ht, ?_⟩
  have htT := mem_range.mp ht
  let n := M * (t + 1) - 1
  change ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p → _
  intro i hi p hpf hpB
  obtain ⟨hp, hd, hne⟩ := Nat.mem_primeFactors.mp hpf
  obtain ⟨q, hq⟩ := hd
  have hblock : M * (t + 1) = M * t + M := Nat.mul_succ M t
  have hn : n = M * t + M - 1 := by rw [← hblock]
  have hrep : p * q = (M - (i + 1)) + M * t := by omega
  have hrem : M - (i + 1) < M := by omega
  have hmod : (p * q) % M = M - (i + 1) := by
    rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  have hdiv : p * q / M = t := by
    rw [hrep, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hle : p * q ≤ X := by
    have := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
    dsimp [X]
    omega
  have hqpos : 0 < q := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hq
    omega
  have hgood : ¬ (Y < p ∨ ¬ p ∣ q.centralBinom) := by
    intro hbad
    apply hmiss
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, ?_⟩, hp⟩, ?_⟩
    · exact (Nat.le_mul_of_pos_right p hqpos).trans hle
    · apply mem_image.mpr
      refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpos, ?_⟩, ?_, hbad⟩, hdiv⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hle)
      · rw [hmod]
        omega
  obtain ⟨j, hj⟩ := (hc p q hp).mp (by by_contra h; exact hgood (Or.inr h))
  refine ⟨le_of_not_gt (fun h => hgood (Or.inl h)), j + 1, by omega, ?_⟩
  change p ≤ 2 * ((n / p ^ (j + 1)) % p)
  rwa [shift_digits hp.pos (show i < p by omega) (show n = i + p * q by omega)]

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1
