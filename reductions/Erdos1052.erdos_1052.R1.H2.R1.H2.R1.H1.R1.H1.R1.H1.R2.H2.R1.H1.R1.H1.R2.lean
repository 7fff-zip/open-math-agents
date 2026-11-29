import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
Split the prime powers of the residual exponent with prime base 1 modulo 3
according to whether the base divides the seed 2^a + 1. A prime dividing
both the seed and the exponent must occur at least twice in the unitary
perfect number. The seed part therefore has at most 44 factors. Outside the
seed, a bound on the prime bases and a bound on their valuations suffice.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2

/-- Bound each prime power whose base also divides the seed. -/
def H1 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ¬ Squarefree (n / 2 ^ a) → (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    16 ∣ a → a % 64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001 / 5000 < (∏ q ∈ S, (1 + 5 / (q : ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2 ^ a + 1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p) ^ (2 ^ r)))
    1 < d → Odd d → d ∣ p - 1 → d ∣ a / 2 ^ r →
      let k := (a / 2 ^ r) / d
      ∀ q ∈ k.primeFactors, q % 3 = 1 → q ∈ S → q ∣ 2 ^ a + 1 → q ^ k.factorization q ≤ K

/-- Bound the bases of the prime powers outside the seed. -/
def H2 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ¬ Squarefree (n / 2 ^ a) → (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    16 ∣ a → a % 64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001 / 5000 < (∏ q ∈ S, (1 + 5 / (q : ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2 ^ a + 1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p) ^ (2 ^ r)))
    1 < d → Odd d → d ∣ p - 1 → d ∣ a / 2 ^ r →
      let k := (a / 2 ^ r) / d
      ∀ q ∈ k.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 → q ≤ K

/-- Bound the valuations of the prime powers outside the seed. -/
def H3 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ¬ Squarefree (n / 2 ^ a) → (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    16 ∣ a → a % 64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001 / 5000 < (∏ q ∈ S, (1 + 5 / (q : ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2 ^ a + 1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p) ^ (2 ^ r)))
    1 < d → Odd d → d ∣ p - 1 → d ∣ a / 2 ^ r →
      let k := (a / 2 ^ r) / d
      ∀ q ∈ k.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 → k.factorization q ≤ K

/-- A prime dividing both the exponent and the seed divides the seed at least twice. -/
theorem square_dvd_seed {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqa : q ∣ a) (hseed : q ∣ 2 ^ a + 1) : q ^ 2 ∣ 2 ^ a + 1 := by
  obtain ⟨b, rfl⟩ := hqa
  rw [mul_comm q b, pow_mul] at hseed ⊢
  let : Fact q.Prime := ⟨hq⟩
  have hbase : q ∣ 2 ^ b + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hseed
    push_cast at hz ⊢
    simpa only [ZMod.pow_card] using hz
  have hcop : ¬ q ∣ 2 ^ b := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hbase)
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hmult : emultiplicity q ((2 ^ b) ^ q + 1) =
      emultiplicity q (2 ^ b + 1) + emultiplicity q q := by
    simpa only [one_pow] using Nat.emultiplicity_pow_add_pow hq hodd hbase hcop hodd
  have hleft : 1 ≤ emultiplicity q (2 ^ b + 1) := by
    exact pow_dvd_iff_le_emultiplicity.mp (by simpa only [pow_one] using hbase)
  have hright : 1 ≤ emultiplicity q q := by
    exact pow_dvd_iff_le_emultiplicity.mp (by simp)
  apply pow_dvd_of_le_emultiplicity
  rw [hmult]
  simpa only [← ENat.natCast_one, ← ENat.natCast_add] using add_le_add hleft hright

/-- The odd seed is a divisor of the unitary perfect number itself. -/
theorem seed_dvd_number {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have hterm := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) htwo
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two,
    Nat.add_comm 1] at hterm
  have heven : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 ha.ne'
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => Nat.prime_two.not_dvd_one ((Nat.dvd_add_right heven).mp h))
  exact hcop.symm.dvd_of_dvd_mul_left hterm

/-- A finite set of bounded natural bases has a uniformly bounded prime-power product. -/
theorem prod_powers_le {A : Finset ℕ} {k B E : ℕ}
    (hb : ∀ q ∈ A, q ≤ B) (he : ∀ q ∈ A, k.factorization q ≤ E) :
    (∏ q ∈ A, q ^ k.factorization q) ≤ (max B 1 ^ E) ^ (B + 1) := by
  have hc : A.card ≤ B + 1 := by
    simpa using Finset.card_le_card
      (show A ⊆ Finset.range (B + 1) from fun q hq =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hb q hq)))
  have hp : 0 < max B 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  calc
    (∏ q ∈ A, q ^ k.factorization q) ≤ (max B 1 ^ E) ^ A.card := by
      apply Finset.prod_le_pow_card
      intro q hq
      exact (Nat.pow_le_pow_left ((hb q hq).trans (le_max_left _ _)) _).trans
        (Nat.pow_le_pow_right hp (he q hq))
    _ ≤ (max B 1 ^ E) ^ (B + 1) := Nat.pow_le_pow_right (pow_pos hp _) hc

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 z r p
  obtain ⟨C, hc⟩ := h1 z r p
  obtain ⟨B, hb⟩ := h2 z r p
  obtain ⟨E, he⟩ := h3 z r p
  refine ⟨max C 1 ^ 44 * (max B 1 ^ E) ^ (B + 1), ?_⟩
  intro n hn a S hS hsf hlo hrat h3n h5 h7 h19 h31 h223 h607
    hsmall h16 hrem hage hr hmass hcard hz hmin hzlo hzhi hp hple hfermat hseed hrle
    d hd1 hdodd hdp hdd
  dsimp only
  let k := (a / 2 ^ r) / d
  let A := k.primeFactors.filter (fun q => q % 3 = 1)
  have hfilters : ((k.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ 2 ^ a + 1))).filter
      (fun q => q % 3 = 1)) = A := by
    ext q
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, _⟩, hm⟩
      exact ⟨hq, hm⟩
    · rintro ⟨hq, hm⟩
      exact ⟨⟨hq, by simp [hm]⟩, hm⟩
  change (∏ q ∈ (k.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ 2 ^ a + 1))).filter
    (fun q => q % 3 = 1), q ^ k.factorization q) ≤ _
  rw [hfilters]
  have hra : 2 ^ r ∣ a := by
    rw [← hr]
    exact pow_padicValNat_dvd
  have hka : k ∣ a := (Nat.div_dvd_of_dvd hdd).trans (Nat.div_dvd_of_dvd hra)
  have hsn : 2 ^ a + 1 ∣ n := seed_dvd_number hn (by change 0 < a; omega)
  have repeated (q : ℕ) (hq : q ∈ A) (hsd : q ∣ 2 ^ a + 1) : q ∈ S := by
    obtain ⟨hqk, hmod⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqk
    have hq2 : q ≠ 2 := by omega
    exact (hS q).mpr ⟨hprime, hq2,
      (square_dvd_seed hprime hq2 ((Nat.dvd_of_mem_primeFactors hqk).trans hka) hsd).trans hsn⟩
  have hseedBound := hc n hn S hS hsf hlo hrat h3n h5 h7 h19 h31 h223 h607 hsmall h16 hrem hage
    hr hmass hcard hz hmin hzlo hzhi hp hple hfermat hseed hrle hd1 hdodd hdp hdd
  have hbaseBound := hb n hn S hS hsf hlo hrat h3n h5 h7 h19 h31 h223 h607 hsmall h16 hrem hage
    hr hmass hcard hz hmin hzlo hzhi hp hple hfermat hseed hrle hd1 hdodd hdp hdd
  have hvalBound := he n hn S hS hsf hlo hrat h3n h5 h7 h19 h31 h223 h607 hsmall h16 hrem hage
    hr hmass hcard hz hmin hzlo hzhi hp hple hfermat hseed hrle hd1 hdodd hdp hdd
  let D := A.filter (fun q => q ∣ 2 ^ a + 1)
  let U := A.filter (fun q => ¬ q ∣ 2 ^ a + 1)
  have hD : (∏ q ∈ D, q ^ k.factorization q) ≤ max C 1 ^ 44 := by
    have hsub : D ⊆ S := fun q hq =>
      repeated q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    calc
      (∏ q ∈ D, q ^ k.factorization q) ≤ max C 1 ^ D.card := by
        apply Finset.prod_le_pow_card
        intro q hq
        obtain ⟨hA, hsd⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqk, hmod⟩ := Finset.mem_filter.mp hA
        exact (hseedBound q hqk hmod (hsub hq) hsd).trans (le_max_left _ _)
      _ ≤ max C 1 ^ 44 := Nat.pow_le_pow_right
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
        ((Finset.card_le_card hsub).trans hcard)
  have hU : (∏ q ∈ U, q ^ k.factorization q) ≤ (max B 1 ^ E) ^ (B + 1) := by
    apply prod_powers_le
    · intro q hq
      obtain ⟨hA, hsd⟩ := Finset.mem_filter.mp hq
      exact hbaseBound q (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2 hsd
    · intro q hq
      obtain ⟨hA, hsd⟩ := Finset.mem_filter.mp hq
      exact hvalBound q (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2 hsd
  have hprod : (∏ q ∈ D, q ^ k.factorization q) * (∏ q ∈ U, q ^ k.factorization q) =
      ∏ q ∈ A, q ^ k.factorization q :=
    Finset.prod_filter_mul_prod_filter_not A (fun q => q ∣ 2 ^ a + 1) _
  rw [← hprod]
  exact Nat.mul_le_mul hD hU

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2
