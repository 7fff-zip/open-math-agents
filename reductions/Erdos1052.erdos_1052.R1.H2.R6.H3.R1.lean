import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-!
For each q-free part b, the relevant primes q divide 2 ^ b + 1.
Conversely, when b is positive these primes are odd, and lifting the exponent gives
q ^ 2 ∣ (2 ^ b) ^ (q ^ (e + 1)) + 1. Thus every exponent in the two hypotheses
belongs to the forced-square case of the parent reduction.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

-- Write the exponent of two as q ^ (e + 1) * b with q not dividing b.
-- Bound its q-free part uniformly over all the progressions that occur.
def H1 : Prop :=
  ∃ B : ℕ, ∀ b q e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b → b ≤ B

-- For each individual pair (b,q), bound the heights realized along its tower.
-- The bound may depend on both b and q.
def H2 : Prop :=
  ∀ b q : ℕ, ∃ E : ℕ, ∀ e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b → e ≤ E

-- Iterating Frobenius modulo q removes every copy of q from the exponent.
private lemma strip_prime_power {q e b : ℕ} (hq : q.Prime)
    (hd : q ∣ 2 ^ (q ^ e * b) + 1) : q ∣ 2 ^ b + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.mul_comm (q ^ e) b, pow_mul, ZMod.pow_card_pow] using
    (ZMod.natCast_eq_zero_iff _ q).mpr hd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H3 := by
  rintro ⟨B, hB⟩ h₂
  choose E hE using h₂
  let bound (b : ℕ) := (2 ^ b + 1).primeFactors.sup (fun q => q ^ (E b q + 1) * b)
  refine ⟨(Finset.range (B + 1)).sup bound, ?_⟩
  intro n q hn hq _ hqa hsquare
  by_cases ha : padicValNat 2 n = 0
  · simp [ha]
  obtain ⟨e, b, hb, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha q hq.ne_one
  cases e with
  | zero => exact (hb (by simpa [heq] using hqa)).elim
  | succ e =>
    have hd : q ∣ 2 ^ (q ^ (e + 1) * b) + 1 := by
      rw [← heq]
      exact (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsquare
    have hmem : q ∈ (2 ^ b + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, strip_prime_power hq hd, by positivity⟩
    have hbB := hB b q e n hmem hb hn heq
    have heE := hE b q e n hmem hb hn heq
    calc
      padicValNat 2 n = q ^ (e + 1) * b := heq
      _ ≤ q ^ (E b q + 1) * b :=
        Nat.mul_le_mul_right b (Nat.pow_le_pow_right hq.pos (Nat.succ_le_succ heE))
      _ ≤ bound b := Finset.le_sup (f := fun q => q ^ (E b q + 1) * b) hmem
      _ ≤ _ := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1
