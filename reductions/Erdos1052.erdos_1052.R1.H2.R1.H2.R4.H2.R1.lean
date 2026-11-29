import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4

/-!
For each local simple prime p, count the other local simple primes dividing p+1.
Each such divisor occurs for at most one p, since a second occurrence would
put its square into the unitary divisor sum 2*n.

Away from the repeated odd primes, every non-Mersenne prime contributes at
least one divisor to this count. A chain start congruent to 1 modulo 12
contributes two, since its odd half-successor is composite and squarefree.
Summation bounds the chain starts by the two exceptional counts below.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Bound the local simple primes whose successor is a power of two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => (p+1).primeFactors ⊆ {2})).card ≤ A

/-- Bound the local simple primes whose successor has a repeated prime of n
    as a factor and has at most one distinct local simple prime factor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => (∃ q ∈ S, q ∣ p+1) ∧ (P.filter (fun q => q ∣ p+1)).card ≤ 1)).card ≤ A

lemma half_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (odd : p ≠ 2) (he : n.factorization p = 1) :
    (p+1)/2 ∣ n := by
  have d := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hp
  rw [prod_eq_two_mul hn, he, pow_one, Nat.add_comm 1 p] at d
  have parity := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two odd)
  have eq : p+1 = 2*((p+1)/2) := by omega
  rw [eq] at d
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d

private lemma separate_sources {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (ep : n.factorization p = 1) (er : n.factorization r = 1)
    (hq : q.Prime) (odd : q ≠ 2) (eq1 : n.factorization q = 1)
    (hd : q ∣ p+1) (hd' : q ∣ r+1) : p = r := by
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1+t^n.factorization t) sub
  rw [Finset.prod_pair ne, ep, er, pow_one, pow_one, prod_eq_two_mul hn] at d
  have sq : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd hd').trans (by simpa only [Nat.add_comm 1] using d)
  have cop := (Nat.coprime_primes hq Nat.prime_two).mpr odd
  have lower := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left sq)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+2*B, ?_⟩
  intro n hn ns S spec large prod four three ext
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let T := (P.filter (fun p => (p+1)/2 ∉ P)).filter (fun p => p%12=1)
  let M := P.filter (fun p => (p+1).primeFactors ⊆ {2})
  let K := P.filter (fun p => (∃ q ∈ S, q ∣ p+1) ∧ (P.filter (fun q => q ∣ p+1)).card ≤ 1)
  let C := fun p : ℕ => P.filter (fun q => q ∣ p+1)
  have ma : M.card ≤ A := hA n hn ns S spec large prod four three ext
  have kb : K.card ≤ B := hB n hn ns S spec large prod four three ext
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp r hr ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨qp,d⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,d'⟩ := Finset.mem_filter.mp hq'
    obtain ⟨qm,odd,eq1,_⟩ := Finset.mem_filter.mp qp
    obtain ⟨pm,_,ep,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨rm,_,er,_⟩ := Finset.mem_filter.mp hr
    exact ne (separate_sources hn pm rm ep er (Nat.prime_of_mem_primeFactors qm) odd eq1 d d')
  have total : ∑ p ∈ P, (C p).card ≤ P.card := by
    rw [← Finset.card_biUnion dis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  have point : ∀ p ∈ P, 1 + (if p ∈ T then 1 else 0) ≤
      (C p).card + (if p ∈ M then 1 else 0) + 2 * (if p ∈ K then 1 else 0) := by
    intro p hp
    by_cases branch : 1 < (C p).card
    · split_ifs <;> omega
    by_cases hk : p ∈ K
    · split_ifs <;> omega
    have avoid : ∀ q ∈ S, ¬ q ∣ p+1 := fun q hs hd => hk (Finset.mem_filter.mpr ⟨hp,⟨q,hs,hd⟩,Nat.le_of_not_gt branch⟩)
    obtain ⟨pm,odd,ep,cut⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors pm
    have parity := Nat.odd_iff.mp (prime.odd_of_ne_two odd)
    have eqhalf : p+1 = 2*((p+1)/2) := by omega
    have hd := half_dvd hn pm odd ep
    have child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ C p := by
      intro q hq qodd qd
      have qhalf : q ∣ (p+1)/2 := by
        rcases hq.dvd_mul.mp (eqhalf ▸ qd) with two | h
        · exact False.elim (qodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp two))
        · exact h
      have qn := qhalf.trans hd
      have lo := hq.factorization_pos_of_dvd hn.2.ne' qn
      have hi : ¬ 2 ≤ n.factorization q := fun h => avoid q ((spec q).mpr
        ⟨hq,qodd,(hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩) qd
      have qle := Nat.le_of_dvd (by have := prime.two_le; omega : 0 < (p+1)/2) qhalf
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩,qodd,by omega,by omega⟩,qd⟩
    by_cases ht : p ∈ T
    · obtain ⟨hp',res⟩ := Finset.mem_filter.mp ht
      have miss := (Finset.mem_filter.mp hp').2
      let u := (p+1)/2
      have pu := prime.two_le
      have uodd : u % 2 = 1 := by dsimp [u]; omega
      have up : 1 < u := by dsimp [u]; omega
      let q := u.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have qd : q ∣ u := Nat.minFac_dvd _
      have uq : u ∣ p+1 := ⟨2, by dsimp [u]; omega⟩
      have qmem := child q hq (by intro eq; rw [eq] at qd; omega) (qd.trans uq)
      have qP : q ∈ P := (Finset.mem_filter.mp qmem).1
      obtain ⟨v,hv⟩ := qd
      have vne : v ≠ 1 := by
        intro one
        have eq : u = q := by simpa [one] using hv
        apply miss
        change u ∈ P
        rw [eq]
        exact qP
      let r := v.minFac
      have hr : r.Prime := Nat.minFac_prime vne
      have rd : r ∣ v := Nat.minFac_dvd _
      have ru : r ∣ u := hv ▸ rd.mul_left q
      have rmem := child r hr (by intro eq; rw [eq] at ru; omega) (ru.trans uq)
      have ne : q ≠ r := by
        intro eq
        have sq : q^2 ∣ u := by rw [pow_two,hv]; exact Nat.mul_dvd_mul_left q (eq ▸ rd)
        have h := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp (sq.trans hd)
        have e := (Finset.mem_filter.mp qP).2.2.1
        omega
      have big := Finset.one_lt_card.mpr ⟨q,qmem,r,rmem,ne⟩
      split_ifs <;> omega
    · by_cases hm : p ∈ M
      · split_ifs <;> omega
      have no : ¬ (p+1).primeFactors ⊆ {2} := fun h => hm (Finset.mem_filter.mpr ⟨hp,h⟩)
      obtain ⟨q,hq,out⟩ := Finset.not_subset.mp no
      have cmem := child q (Nat.prime_of_mem_primeFactors hq) (by simpa using out)
        (Nat.dvd_of_mem_primeFactors hq)
      have pos := Finset.card_pos.mpr ⟨q,cmem⟩
      split_ifs <;> omega
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole] at h
  have st : T ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sm : M ⊆ P := Finset.filter_subset _ _
  have sk : K ⊆ P := Finset.filter_subset _ _
  have filt (X : Finset ℕ) (sub : X ⊆ P) : P.filter (fun p => p ∈ X) = X := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => sub hx
  rw [filt T st, filt M sm, filt K sk] at h
  simp only [Nat.cast_id] at h
  change T.card ≤ A+2*B
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1
