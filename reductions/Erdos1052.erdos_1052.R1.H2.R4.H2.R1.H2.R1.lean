import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

/-!
Credit: @eltociear

For a fixed odd prime r dividing a unitary perfect number n, count the odd
prime powers q^e exactly dividing n with e even and r dividing 1 + q^e.
Each such source consumes at least one unit of the r-adic valuation of n.
Moreover q^(e/2) is a square root of -1 modulo r, so there are no sources
for r = 3 mod 4. For the remaining repeated primes, separate the occupied
2-adic heights of e and the multiplicity of a single height and square root.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1

/-- A uniform bound on the number of distinct 2-adic heights of the even
exponents feeding one repeated prime congruent to one modulo four. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      (((n.primeFactors.filter
        (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
        (fun q => r ∣ 1 + q ^ n.factorization q)).image
        (fun q => (n.factorization q).factorization 2)).card ≤ K

/-- A uniform bound on the multiplicity of one height and one prescribed
square root of -1. The divisibility by r follows from the root condition. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x)).card ≤ D

lemma root_iff {r q e : ℕ} (he : Even e) :
    ((q : ZMod r) ^ (e / 2)) ^ 2 = -1 ↔ r ∣ 1 + q ^ e := by
  obtain ⟨k, hk⟩ := he
  rw [← pow_mul, show e / 2 * 2 = e by omega, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The sum of the incoming valuations is exactly the valuation of n at r. -/
lemma incoming_valuation {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ≠ 2) :
    ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r = n.factorization r := by
  have h := congrArg (fun m : ℕ => m.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have hpos (q : ℕ) (_ : q ∈ n.primeFactors) : 1 + q ^ n.factorization q ≠ 0 := by positivity
  simpa only [Nat.factorization_prod hpos,
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr, zero_add] using h

lemma count_le_valuation {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors.erase 2) (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    (hd : ∀ q ∈ S, r ∣ 1 + q ^ n.factorization q) : S.card ≤ n.factorization r := by
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  calc
    S.card = ∑ _q ∈ S, 1 := by simp
    _ ≤ ∑ q ∈ S, (1 + q ^ n.factorization q).factorization r := Finset.sum_le_sum
      (fun q hq => (hp.dvd_iff_one_le_factorization (by positivity)).mp (hd q hq))
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r :=
      Finset.sum_le_sum_of_subset hS
    _ = _ := incoming_valuation hn (Finset.mem_erase.mp hr).1

theorem bounds_of_solution (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨M, hM⟩ := h
  constructor
  · exact ⟨M, fun n hn hs r hr _ _ => Finset.card_image_le.trans (hM n hn hs r hr)⟩
  · refine ⟨M, fun n hn hs r hr _ _ t x hx => (Finset.card_le_card ?_).trans (hM n hn hs r hr)⟩
    intro q hq
    obtain ⟨hq, _, hroot⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq, (root_iff (Finset.mem_filter.mp hq).2.2.2).mp
      (by rw [hroot, hx])⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨max 1 (K * (2 * D)), fun n hn hs r hr => ?_⟩
  let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let S := Q.filter (fun q => r ∣ 1 + q ^ n.factorization q)
  change S.card ≤ _
  by_cases hrep : 2 ≤ n.factorization r
  · by_cases hempty : S.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hempty
      have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
      let _ : Fact r.Prime := ⟨hp⟩
      let root := fun q : ℕ => (q : ZMod r) ^ (n.factorization q / 2)
      let height := fun q : ℕ => (n.factorization q).factorization 2
      have hroot (q) (hq : q ∈ S) : (root q) ^ 2 = -1 := by
        obtain ⟨hQ, hd⟩ := Finset.mem_filter.mp hq
        exact (root_iff (Finset.mem_filter.mp hQ).2.2.2).mpr hd
      have hodd := hp.odd_of_ne_two (Finset.mem_erase.mp hr).1
      have hmod : r % 4 = 1 := by
        have := ZMod.mod_four_ne_three_of_sq_eq_neg_one (hroot q₀ hq₀)
        obtain ⟨k, hk⟩ := hodd
        omega
      let X : Finset (ZMod r) := {root q₀, -root q₀}
      let B := fun t (x : ZMod r) => Q.filter (fun q => height q = t ∧ root q = x)
      have hx (x) (hx : x ∈ X) : x ^ 2 = -1 := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa using hroot q₀ hq₀
      have hsub : S ⊆ (S.image height).biUnion (fun t => X.biUnion (B t)) := by
        intro q hq
        have hsq : (root q)^2 = (root q₀)^2 := (hroot q hq).trans (hroot q₀ hq₀).symm
        have hmem : root q ∈ X := by simpa [X] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem height hq,
          Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, rfl, rfl⟩⟩⟩
      have hX : X.card ≤ 2 := Finset.card_le_two
      have hlocal (t : ℕ) : (X.biUnion (B t)).card ≤ 2 * D := calc
        _ ≤ ∑ x ∈ X, (B t x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X, D := Finset.sum_le_sum fun x h => hD n hn hs r hr hrep hmod t x (hx x h)
        _ = X.card * D := by simp
        _ ≤ _ := Nat.mul_le_mul_right D hX
      calc
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ S.image height, (X.biUnion (B t)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ S.image height, 2 * D := Finset.sum_le_sum fun t _ => hlocal t
        _ = (S.image height).card * (2 * D) := by simp
        _ ≤ K * (2 * D) := Nat.mul_le_mul_right _ (hK n hn hs r hr hrep hmod)
        _ ≤ _ := le_max_right _ _
    · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  · have hcnt := count_le_valuation hn hr S
          ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
          (fun q hq => (Finset.mem_filter.mp hq).2)
    exact (hcnt.trans (by omega : n.factorization r ≤ 1)).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1
