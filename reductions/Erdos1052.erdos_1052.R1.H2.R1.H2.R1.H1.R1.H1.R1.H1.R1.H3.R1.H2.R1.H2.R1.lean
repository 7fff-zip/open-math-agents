import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
# The fourth repeated prime in the complementary F8 case

The larger prime factor of F8 has successor 2AB. Asher Lanzone's bound8 follows A;
following both A and B forces their eighth and sixteenth powers when the exponent
of the larger F8 factor is odd. At rank four that factor is simple and the
remaining small repeated prime is at most 24989. The earlier rank-three
observation in note 237541 and Aleksandr Rodionov's reduction #52059 motivate the split.
The Cunningham Project's main tables for 768+ and 1280+ give two further,
independent seed primes. Their successors force more repeated primes if 3 or 5
divides the odd part of the binary exponent.

H1 is a structural statement that uses fewer assumptions than the parent.
H2 asks for a bound on simple odd primes on this restricted support. The
fixed-rank finiteness theorem of Subbarao and Warren, formalized in the first
reduction of Erdős 1052, then bounds the binary exponent.
-/

-- Credit: @gdyan2022
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

private theorem card_le_simple_add (n : ℕ) (S : Finset ℕ) :
    n.primeFactors.card ≤ ((n.primeFactors.erase 2) \ S).card + S.card + 1 := by
  let T := (n.primeFactors.erase 2) \ S
  have hsub : n.primeFactors ⊆ insert 2 (T ∪ S) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · apply Finset.mem_insert_of_mem
      by_cases hs : p ∈ S
      · exact Finset.mem_union_right _ hs
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp⟩,hs⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) 1))

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ∣ n → 5 ∣ n →
    (∀ p ∈ S, 2626 ≤ p) → (∃ z ∈ S, z ≤ 1100219) →
    (5001/5000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)) → (∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q ∣ n) →
    padicValNat 2 n%512=256 → 1238926361552897^8 ∣ n →
    (4 ≤ S.card ∨ ∃ z : ℕ, S = {z,1238926361552897,93461639715357977769163558199606896584051237541638188580280321} ∧ z ≤ 24989) ∧
    (Even (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → 93461639715357977769163558199606896584051237541638188580280321^8 ∣ n) ∧
    (Odd (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → 6813678835133^8 ∣ n ∧ 6858383112618019943789085627966716441736433191317^16 ∣ n) ∧
    (3 ∣ padicValNat 2 n/256 → 2220842644284984664160257^4 ∣ n) ∧
    (5 ∣ padicValNat 2 n/256 → 272693971663300508935482867377449426442211453531320321^8 ∣ n) ∧
    (S.card = 4 → Odd (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → n.factorization 93461639715357977769163558199606896584051237541638188580280321=1 ∧
      Nat.Coprime (padicValNat 2 n/256) 15 ∧
      ∃ z ∈ S, z ≤ 24989 ∧ S = {z,1238926361552897,6813678835133,6858383112618019943789085627966716441736433191317})

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →

    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 512 = 256 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    ((Even (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → 93461639715357977769163558199606896584051237541638188580280321^8 ∣ n) ∧
    (Odd (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → 6813678835133^8 ∣ n ∧ 6858383112618019943789085627966716441736433191317^16 ∣ n) ∧
    (3 ∣ padicValNat 2 n/256 → 2220842644284984664160257^4 ∣ n) ∧
    (5 ∣ padicValNat 2 n/256 → 272693971663300508935482867377449426442211453531320321^8 ∣ n) ∧
    (S.card = 4 → Odd (n.factorization 93461639715357977769163558199606896584051237541638188580280321) → n.factorization 93461639715357977769163558199606896584051237541638188580280321=1 ∧
      Nat.Coprime (padicValNat 2 n/256) 15 ∧
      ∃ z ∈ S, z ≤ 24989 ∧ S = {z,1238926361552897,6813678835133,6858383112618019943789085627966716441736433191317})) →
    ((n.primeFactors.erase 2) \ S).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  rintro desc ⟨K,hsimple⟩
  have fin := (Set.finite_Iic (K+45)).biUnion fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨U,hU⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨U, ?_⟩
  intro n hn hns S hS hge hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hall h223 h607 h48 hthick _ h44 hmin hsmall ha hP hex16 hex32 hneg
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by clear * - h48; rw [Nat.factorization_def _ Nat.prime_two]; omega)
  have hf : (∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q ∣ n) := by
    intro q hq hlt hbad hd
    rcases hall q hq hd hlt with h|h|h|h|h|h|h|h <;> subst q <;> simp at hbad
  obtain ⟨hrank,extra⟩ := desc n hn S hS h2 h5 hmin hsmall hthick hf ha hP
  have hsim := hsimple n hn hns S hS hge hprod h3 h5 h7 h19 hN h31 hall h223 h607 h48 hthick (hrank.resolve_right hneg) h44 hmin hsmall ha hP hex16 hex32 extra
  have hcard := card_le_simple_add n S
  have hk : n.primeFactors.card ≤ K+45 := by clear * - hsim hcard h44; omega
  exact hU ⟨n,Set.mem_iUnion.mpr ⟨n.primeFactors.card,Set.mem_iUnion.mpr ⟨hk,hn,rfl⟩⟩,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
