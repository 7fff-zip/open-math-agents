import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2
import Mathlib

/-!
# Erdős 1052: a private prime is squared or shared outside the family (`R2.H1.R1.H2.R2.H1.R2.H2`)

The step bounds the size of a family `T` of simple odd primes of a unitary perfect number `n`
in which every `p ∈ T` has a private repeated odd prime `q ∈ R`: `q ∣ r + 1` for `r ∈ T` only
when `r = p`.

Such a `q` has `v_q(n) ≥ 2`, so `q ^ 2` divides `2 n = ∏_{r ∣ n} (1 + r ^ v_r(n))`, and the factor
of `q` itself is prime to `q`. So either one shift `1 + r ^ v_r(n)` with `r ≠ q` carries `q ^ 2`,
or `q` divides two different shifts. Inside `T` the shifts are `r + 1`, and privacy allows only
`r = p`. Hence either `q ^ 2 ∣ p + 1`, or `q` divides the shift of a prime of `n` outside `T`.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n`, every `T ⊆ S`, `p ∈ T` and
  private `q ∈ R` of `p`: `q ^ 2 ∣ p + 1`, or `q ∣ 1 + r ^ v_r(n)` for a prime `r ∉ T`, `r ≠ q`,
  of `n`.
* `H2` (the open core): the step, where each private prime also satisfies this alternative.
  The members of `T` thus split into those whose private prime is squared in `p + 1` and those
  whose private prime is shared with a shift outside `T`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R3

/-- A private prime of `p ∈ T` is squared in `p + 1` or divides a shift outside `T`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∀ p ∈ T,
    ∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1),
      (∀ r ∈ T, q ∣ r + 1 ↔ r = p) →
      q ^ 2 ∣ p + 1 ∨ ∃ r ∈ n.primeFactors \ T, r ≠ q ∧ q ∣ 1 + r ^ n.factorization r

/-- The open core: the family bound, with the alternative of `H1` for every private prime. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → ∀ T ⊆ S,
      (∀ p ∈ T, ∃ q ∈ R, (∀ r ∈ T, q ∣ r + 1 ↔ r = p) ∧
        n.factorization q = (p + 1).factorization q +
          ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q ∧
        (q ^ 2 ∣ p + 1 ∨ ∃ r ∈ n.primeFactors \ T, r ≠ q ∧ q ∣ 1 + r ^ n.factorization r)) →
      T.card ≤ M

/-- A prime square dividing a product divides one factor, or the prime divides two factors. -/
theorem square_sources {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime) (s : Finset α)
    (f : α → ℕ) (h : p ^ 2 ∣ ∏ q ∈ s, f q) :
    (∃ q ∈ s, p ^ 2 ∣ f q) ∨
    (∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ p ∣ f q ∧ p ∣ f r) := by
  have hd : p ∣ p ^ 2 := ⟨p, by ring⟩
  obtain ⟨q, hq, hqp⟩ := (hp.prime.dvd_finsetProd_iff f).mp (hd.trans h)
  by_cases hr : ∃ r ∈ s.erase q, p ∣ f r
  · obtain ⟨r, hr, hrp⟩ := hr
    obtain ⟨hrq, hrs⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨q, hq, r, hrs, Ne.symm hrq, hqp, hrp⟩
  · have hc : p.Coprime (∏ r ∈ s.erase q, f r) :=
      hp.coprime_iff_not_dvd.mpr (fun d => hr ((hp.prime.dvd_finsetProd_iff f).mp d))
    have hh : p ^ 2 ∣ (∏ r ∈ s.erase q, f r) * f q := by
      rwa [Finset.prod_erase_mul _ _ hq]
    exact Or.inl ⟨q, hq, (hc.pow_left 2).dvd_of_dvd_mul_left hh⟩

/-- Supplier dichotomy: the square of a repeated prime `q` of `n` comes from one shift of another
prime or from two different shifts of other primes. -/
theorem supplier_dichotomy : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime →
    2 ≤ n.factorization q →
    (∃ r ∈ n.primeFactors.erase q, q ^ 2 ∣ 1 + r ^ n.factorization r) ∨
      (∃ r₁ ∈ n.primeFactors.erase q, ∃ r₂ ∈ n.primeFactors.erase q, r₁ ≠ r₂ ∧
        q ∣ 1 + r₁ ^ n.factorization r₁ ∧ q ∣ 1 + r₂ ^ n.factorization r₂) := by
  intro n hn q hq he
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hpos.ne').mpr he
  have hqmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q two_ne_zero).trans hsq, hpos.ne'⟩
  have hself : ¬ q ∣ 1 + q ^ n.factorization q := by
    intro hd
    have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hd' : q ∣ q ^ n.factorization q + 1 := by rwa [Nat.add_comm] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hpow).mp hd'))
  have hcop : Nat.Coprime (q ^ 2) (1 + q ^ n.factorization q) :=
    Nat.Coprime.pow_left 2 (hq.coprime_iff_not_dvd.mpr hself)
  have hall : q ^ 2 ∣ (∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)) *
      (1 + q ^ n.factorization q) := by
    rw [Finset.prod_erase_mul _ _ hqmem, hbal]
    exact dvd_mul_of_dvd_right hsq 2
  exact square_sources hq _ (fun r => 1 + r ^ n.factorization r)
    (hcop.dvd_of_dvd_mul_right hall)

/-- Proof of `H1`: privacy leaves `p` as the only supplier inside `T`. -/
theorem h1_holds : H1 := by
  intro n hn T hTS p hp q hqR hpriv
  obtain ⟨hqf, _, hq1⟩ := Finset.mem_filter.mp hqR
  obtain ⟨hqp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hqf
  have hpos := hqp.factorization_pos_of_dvd hn0 hqn
  have he : 2 ≤ n.factorization q := by omega
  have hTe : ∀ r ∈ T, n.factorization r = 1 := fun r hr => (Finset.mem_filter.mp (hTS hr)).2.2
  rcases supplier_dichotomy n hn q hqp he with ⟨r, hr, hdr⟩ | ⟨r₁, hr₁, r₂, hr₂, hne, h₁, h₂⟩
  · by_cases hrT : r ∈ T
    · left
      rw [hTe r hrT, pow_one, Nat.add_comm] at hdr
      have hrp : r = p := (hpriv r hrT).mp ((dvd_pow_self q two_ne_zero).trans hdr)
      rw [← hrp]
      exact hdr
    · right
      exact ⟨r, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hr).2, hrT⟩,
        (Finset.mem_erase.mp hr).1, (dvd_pow_self q two_ne_zero).trans hdr⟩
  · right
    by_cases h1T : r₁ ∈ T
    · have h2T : r₂ ∉ T := by
        intro h2T
        have d1 : q ∣ r₁ + 1 := by rwa [hTe r₁ h1T, pow_one, Nat.add_comm] at h₁
        have d2 : q ∣ r₂ + 1 := by rwa [hTe r₂ h2T, pow_one, Nat.add_comm] at h₂
        exact hne (((hpriv r₁ h1T).mp d1).trans ((hpriv r₂ h2T).mp d2).symm)
      exact ⟨r₂, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hr₂).2, h2T⟩,
        (Finset.mem_erase.mp hr₂).1, h₂⟩
    · exact ⟨r₁, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hr₁).2, h1T⟩,
        (Finset.mem_erase.mp hr₁).1, h₁⟩

/-- The step follows from `H2`, adding the alternative of `H1` to each private prime. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  intro hS4 T hTS hT
  apply hM n hn hS4 T hTS
  intro p hp
  obtain ⟨q, hqR, hpriv, hval⟩ := hT p hp
  exact ⟨q, hqR, hpriv, hval, h1 n hn T hTS p hp q hqR hpriv⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R3
