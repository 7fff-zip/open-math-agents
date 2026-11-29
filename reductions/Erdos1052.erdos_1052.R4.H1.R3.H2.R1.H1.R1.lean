import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-!
For a prime congruent to two modulo three, removing factors of three from
an exponent preserves its valuation in the successor of the prime power.
The normalized unitary divisor product therefore splits into a product of
linear factors and a product supported on the remaining exponents.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1

-- For x = y + 1, the extra factor in x³ + 1 is y² + y + 1.
-- A root modulo p would be a cube root of unity. When p = 2 mod 3
-- the only such root is one, which would force p to divide three.
private lemma no_cubic_factor {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (y : ℕ) :
    ¬ p ∣ y ^ 2 + y + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hc : (y : ZMod p) ^ 3 = 1 := by
    linear_combination ((y : ZMod p) - 1) * h
  have hy : (y : ZMod p) ≠ 0 := by
    intro he
    simp [he] at hc
  have hcop : Nat.Coprime 3 (p - 1) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by have := hp.two_le; omega)
  have hord := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc) (ZMod.orderOf_dvd_card_sub_one hy)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hord
  rw [orderOf_eq_one_iff.mp hord] at h
  have hthree : ((3 : ℕ) : ZMod p) = 0 := by norm_num at h ⊢; exact_mod_cast h
  have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hthree)
  omega

private lemma cube_valuation {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (x : ℕ) :
    (x ^ 3 + 1).factorization p = (x + 1).factorization p := by
  cases x with
  | zero => simp
  | succ y =>
    have h : (y + 1) ^ 3 + 1 = (y + 1 + 1) * (y ^ 2 + y + 1) := by ring
    rw [h, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (no_cubic_factor hp hr y), add_zero]

private lemma strip_threes {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (q e : ℕ) :
    (q ^ e + 1).factorization p = (q ^ ordCompl[3] e + 1).factorization p := by
  have strip (x k : ℕ) : (x ^ (3 ^ k) + 1).factorization p = (x + 1).factorization p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, cube_valuation hp hr, ih]
  have he : ordCompl[3] e * 3 ^ e.factorization 3 = e := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self e 3
  simpa only [← pow_mul, he] using strip (q ^ ordCompl[3] e) (e.factorization 3)

private lemma mem_odd_support {p m : ℕ} (hr : p % 3 = 2) (ho : Odd (m.factorization p)) :
    p ∈ m.primeFactors.filter (fun r => r % 3 = 2 ∧ Odd (m.factorization r)) := by
  refine Finset.mem_filter.mpr ⟨?_, hr, ho⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact ho.pos.ne'

/-- Bound the odd-multiplicity primes congruent to two modulo three
in the product of successors of primes with a power-of-three exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let L := ∏ q ∈ n.primeFactors.filter (fun q => ordCompl[3] (n.factorization q) = 1), (q + 1)
    (L.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (L.factorization p))).card ≤ A

/-- The corresponding bound for the nonlinear factors. Their exponents
have had all factors of three removed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let M := ∏ q ∈ n.primeFactors.filter (fun q => ordCompl[3] (n.factorization q) ≠ 1),
      (q ^ ordCompl[3] (n.factorization q) + 1)
    (M.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (M.factorization p))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨1 + (A + B), fun n hn => ?_⟩
  let u := fun q => ordCompl[3] (n.factorization q)
  let L := ∏ q ∈ n.primeFactors.filter (fun q => u q = 1), (q + 1)
  let M := ∏ q ∈ n.primeFactors.filter (fun q => u q ≠ 1), (q ^ u q + 1)
  let S := fun (m : ℕ) => m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))
  have hLM : L * M = ∏ q ∈ n.primeFactors, (q ^ u q + 1) := by
    have hL : L = ∏ q ∈ n.primeFactors.filter (fun q => u q = 1), (q ^ u q + 1) := by
      exact Finset.prod_congr rfl fun q hq => by simp [(Finset.mem_filter.mp hq).2]
    rw [hL]
    exact Finset.prod_filter_mul_prod_filter_not _ _ _
  have hsub : S n ⊆ {2} ∪ (S L ∪ S M) := by
    intro p hpn
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_union]
    by_cases h2 : p = 2
    · exact Or.inl h2
    right
    obtain ⟨hpf, hr, ho⟩ := Finset.mem_filter.mp hpn
    have hp := Nat.prime_of_mem_primeFactors hpf
    have hbal := congrArg (fun m : ℕ => m.factorization p)
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
    have hd2 : ¬ p ∣ 2 := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hpos : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ≠ 0 := fun _ _ => by positivity
    simp only [Nat.factorization_prod_apply hpos,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd2, zero_add] at hbal
    have hval : L.factorization p + M.factorization p = n.factorization p := by
      have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
      have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hL0 hM0, hLM,
        Nat.factorization_prod_apply (fun _ _ => by positivity), ← hbal]
      exact Finset.sum_congr rfl fun q _ => by
        simpa only [Nat.add_comm 1] using (strip_threes hp hr q (n.factorization q)).symm
    have ho' : Odd (L.factorization p) ∨ Odd (M.factorization p) := by
      rw [← hval] at ho
      simp only [Nat.odd_iff] at ho ⊢
      omega
    exact ho'.elim (fun h => Or.inl (mem_odd_support hr h)) (fun h => Or.inr (mem_odd_support hr h))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hunion := Finset.card_union_le (S L) (S M)
  have ha : (S L).card ≤ A := hA n hn
  have hb : (S M).card ≤ B := hB n hn
  change (S n).card ≤ _
  rw [Finset.card_singleton] at hcard
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1
