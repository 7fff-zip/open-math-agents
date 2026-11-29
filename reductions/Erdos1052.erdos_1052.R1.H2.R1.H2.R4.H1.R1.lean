import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4

/-!
For a simple prime p congruent to seven modulo twelve, the balance equation
provides a factor q^e + 1 divisible by p. Since minus one is a nonsquare
modulo p, the exponent e is odd. Thus the order of -q modulo p divides e.
Order one contributes a divisor of q + 1. Higher order forces q to be a
repeated prime congruent to one modulo three. The two hypotheses count
these contributions by base. A simple p can occur at only one base since
the full product equals 2 * n.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1

/-- Count small primes in the linear factors of the odd-exponent components. -/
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
    (∑ q ∈ n.primeFactors.filter (fun q => Odd (n.factorization q)),
      ((q+1).primeFactors.filter (fun p => p % 12 = 7 ∧ p ≤ padicValNat 2 n ∧ p ∉ S)).card) ≤ A

/-- Count nontrivial orders of negative repeated bases among the small primes.
Only repeated bases congruent to one modulo three and of odd exponent enter. -/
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
    (∑ z ∈ S.filter (fun z => z % 3 = 1 ∧ Odd (n.factorization z)),
      ((Nat.primesLE (padicValNat 2 n)).filter (fun p =>
        p % 12 = 7 ∧ p ∉ S ∧
        let d := orderOf (-(z : ZMod p))
        1 < d ∧ d ∣ n.factorization z ∧ 2*d ∣ p-1)).card) ≤ A

lemma source_order {p q e : ℕ} (hp : p.Prime) (hr : p % 12 = 7)
    (hs : p ∣ 1 + q^e) :
    Odd e ∧ (p ∣ q+1 ∨
      let d := orderOf (-(q : ZMod p))
      1 < d ∧ d ∣ e ∧ 2*d ∣ p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  have cast := (ZMod.natCast_eq_zero_iff (1+q^e) p).mpr hs
  push_cast at cast
  have power : (q : ZMod p)^e = -1 := by linear_combination cast
  have odd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | h
    · have sq : IsSquare (-1 : ZMod p) :=
        ⟨(q : ZMod p)^k, by rw [← power,hk,pow_add]⟩
      have := ZMod.exists_sq_eq_neg_one_iff.mp sq
      omega
    · exact h
  refine ⟨odd, ?_⟩
  by_cases lin : p ∣ q+1
  · exact Or.inl lin
  right
  let x := -(q : ZMod p)
  let d := orderOf x
  change 1 < d ∧ d ∣ e ∧ 2*d ∣ p-1
  have xe : x^e = 1 := by simp [x, odd.neg_pow, power]
  have de : d ∣ e := orderOf_dvd_of_pow_eq_one xe
  have eo := Nat.odd_iff.mp odd
  have enz : e ≠ 0 := by omega
  have dp : 0 < d := Nat.pos_of_dvd_of_pos de (Nat.pos_of_ne_zero enz)
  have gt : 1 < d := by
    by_contra! small
    have h : x = 1 := orderOf_eq_one_iff.mp (by change d = 1; omega)
    apply lin
    apply (ZMod.natCast_eq_zero_iff (q+1) p).mp
    push_cast
    dsimp [x] at h
    linear_combination -h
  have xn : x ≠ 0 := by
    intro h
    simp [h, zero_pow enz] at xe
  have dq := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)
  have od : Odd d := by
    rcases Nat.even_or_odd d with ev | od
    · have := (even_iff_two_dvd.mp ev).trans de
      omega
    · exact od
  exact ⟨gt, de, od.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega) dq⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, ?_⟩
  intro n hn hns S spec size prod four three ext
  let m := padicValNat 2 n
  let Q := n.primeFactors.filter (fun q => Odd (n.factorization q))
  let R := S.filter (fun z => z % 3 = 1 ∧ Odd (n.factorization z))
  let L := fun q : ℕ => (q+1).primeFactors.filter (fun p => p % 12 = 7 ∧ p ≤ m ∧ p ∉ S)
  let T := fun z : ℕ => (Nat.primesLE m).filter (fun p =>
    p % 12 = 7 ∧ p ∉ S ∧
    let d := orderOf (-(z : ZMod p))
    1 < d ∧ d ∣ n.factorization z ∧ 2*d ∣ p-1)
  have a : (∑ q ∈ Q, (L q).card) ≤ A := hA n hn hns S spec size prod four three ext
  have b : (∑ z ∈ R, (T z).card) ≤ B := hB n hn hns S spec size prod four three ext
  have evenS := (ext S (Finset.Subset.refl _) (fun z hz =>
    ⟨((spec z).mp hz).1, size z hz⟩) prod).2
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ m)
  change (P.filter (fun p => p % 12 = 7)).card ≤ A+B
  have cover : P.filter (fun p => p % 12 = 7) ⊆ Q.biUnion L ∪ R.biUnion T := by
    intro p h
    obtain ⟨mem, hr⟩ := Finset.mem_filter.mp h
    obtain ⟨pm, _, pe, ple⟩ := Finset.mem_filter.mp mem
    have pp := Nat.prime_of_mem_primeFactors pm
    have ps : p ∉ S := by
      intro hS
      have := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp ((spec p).mp hS).2.2
      omega
    have divides : p ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pm) _
    obtain ⟨q, qm, qs⟩ := (pp.prime.dvd_finsetProd_iff _).mp divides
    obtain ⟨odd, lin | ord⟩ := source_order pp hr qs
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      exact ⟨q, Finset.mem_filter.mpr ⟨qm, odd⟩, Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pp, lin, by omega⟩, hr, ple, ps⟩⟩
    · have qp := Nat.prime_of_mem_primeFactors qm
      have de := ord.2.1
      have gt := ord.1
      have qo := Nat.odd_iff.mp odd
      have epos : 0 < n.factorization q := by omega
      have rep : 2 ≤ n.factorization q := by
        have := Nat.le_of_dvd epos de
        omega
      have q2 : q ≠ 2 := by
        intro eq
        subst q
        rw [Nat.factorization_def n Nat.prime_two] at qo
        omega
      have qS := (spec q).mpr ⟨qp, q2, (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr rep⟩
      have q3 : q % 3 = 1 := by
        have big := (size q qS).1
        have nz : ¬ 3 ∣ q := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp).mp h
          omega
        have nt : q % 3 ≠ 2 := by
          intro h
          have := Nat.even_iff.mp (evenS q qS h)
          omega
        omega
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨q, Finset.mem_filter.mpr ⟨qS, q3, odd⟩, Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨ple, pp⟩, hr, ps, ord⟩⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_biUnion_le.trans a) (Finset.card_biUnion_le.trans b)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1
