import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R4.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1

open Polynomial

-- Uniform control of pairs occurring within one cyclotomic value.
def H1 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q →
    ∀ i ∈ (2*a).divisors \ a.divisors, ∀ p r : ℕ, p.Prime → r.Prime →
      p*r ∣ ((cyclotomic i ℤ).eval 2).natAbs → min p r ≤ B

-- After omitting one index, all remaining values have bounded prime divisors.
def H2 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q →
    ∃ j ∈ (2*a).divisors \ a.divisors,
      ∀ i ∈ (2*a).divisors \ a.divisors, i ≠ j → ∀ p : ℕ, p.Prime →
        p ∣ ((cyclotomic i ℤ).eval 2).natAbs → p ≤ B

lemma seed_product {a : ℕ} (ha : 0 < a) :
    (∏ i ∈ (2*a).divisors \ a.divisors, ((cyclotomic i ℤ).eval 2).natAbs) = 2^a+1 := by
  have h := congrArg (Polynomial.eval (2 : ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left a 2) (show 2*a ≠ 0 by omega))
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [two_mul, pow_add] at h
  have hpos : (1 : ℤ) < 2^a := one_lt_pow₀ (by decide) ha.ne'
  have he : (∏ i ∈ (2*a).divisors \ a.divisors, (cyclotomic i ℤ).eval 2) = 2^a+1 := by
    rw [two_mul]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hpos.ne')
    linear_combination h
  calc
    _ = Int.natAbsHom _ := (map_prod Int.natAbsHom _ _).symm
    _ = _ := by rw [he]; rfl

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4.H1 := by
  intro hw hs c hc hpow
  obtain ⟨W, within⟩ := hw c hc hpow
  obtain ⟨K, smooth⟩ := hs c hc hpow
  refine ⟨max W K, ?_⟩
  intro a S b u ha hcard hsub hprime hbal hbudget p r hp hr hpr
  obtain ⟨j, hj, hjbound⟩ := smooth a S ha hcard hsub hprime hbal hbudget
  let D := (2*a).divisors \ a.divisors
  let f := fun i => ((cyclotomic i ℤ).eval 2).natAbs
  by_cases hsmall : min p r ≤ K
  · exact hsmall.trans (le_max_right _ _)
  have cop {q : ℕ} (hq : q.Prime) (hlarge : K < q) :
      q.Coprime (∏ i ∈ D.erase j, f i) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff f).mp hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    exact hlarge.not_ge (hjbound i hmem hne q hq hqi)
  have hcop := (cop hp (by omega)).mul_left (cop hr (by omega))
  have he : f j * (∏ i ∈ D.erase j, f i) = 2^a+1 :=
    (Finset.mul_prod_erase D f hj).trans (seed_product (by omega))
  have hd := hcop.dvd_of_dvd_mul_right (he.symm ▸ hpr : p*r ∣ f j * ∏ i ∈ D.erase j, f i)
  exact (within a S ha hcard hsub hprime hbal hbudget j hj p r hp hr hd).trans
    (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1
