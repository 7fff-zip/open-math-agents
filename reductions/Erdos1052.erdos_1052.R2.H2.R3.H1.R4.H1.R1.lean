import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4
import Mathlib.NumberTheory.LucasLehmer

/-!
Write each Mersenne child as 2^m - 1. Squarefreeness on the odd side of the
balance makes the map from its unary parent to m injective. After removing
divisors of the fixed core sum, each parent divides either the factor 2^a + 1
or the shift of a larger prime in S. In the first case its shift valuation
must equal one, so the parent is exactly 2^(m+1) - 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4 hiding H1 H2 main

/-- Count prime exponents for which both the Mersenne prime and its double minus one
occur in S, with the latter dividing the factor contributed by the power of two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ((Finset.Icc 3 (a + 1)).filter (fun m =>
        m.Prime ∧ mersenne m ∈ S ∧ 2 ^ (m + 1) - 3 ∈ S ∧
        2 ^ (m + 1) - 3 ∣ 2 ^ a + 1)).card ≤ K

/-- Count prime exponents supported by a chain of three primes in S. The middle
prime has odd shift valuation and divides the half-shift of the largest prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ((Finset.Icc 3 (a + 1)).filter (fun m =>
        m.Prime ∧ mersenne m ∈ S ∧ ∃ (k p r : ℕ), Odd k ∧
          p ∈ S ∧ r ∈ S ∧ 1 + p = 2 ^ k * mersenne m ∧
          ¬ p ∣ 2 ^ a + 1 ∧ p < r ∧ 2 * p ∣ 1 + r)).card ≤ K

lemma exponent_le {a c u q m : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ho : ∀ s ∈ S, Odd s) (hq : q ∈ S) (hm : 2 ^ m = 1 + q)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s) :
    m ≤ a + 1 := by
  have hd : 2 ^ m ∣ u * ∏ s ∈ S, (1 + s) := by
    rw [hm]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => 1 + s) hq) _
  rw [hbal, show (2 * (2 ^ a * c)) * (∏ s ∈ S, s) =
      2 ^ (a + 1) * (c * ∏ s ∈ S, s) by rw [pow_succ]; ring] at hd
  have hcop : Nat.Coprime 2 (c * ∏ s ∈ S, s) :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_left.mpr hc,
      Nat.coprime_prod_right_iff.mpr fun s hs => Nat.coprime_two_left.mpr (ho s hs)⟩
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((hcop.pow_left m).dvd_of_dvd_mul_right hd)

lemma odd_shift_exponent {p q k : ℕ} (hp : p.Prime) (hq : 6 < q)
    (hmod : q % 3 = 1) (hshift : 1 + p = 2 ^ k * q) : Odd k := by
  by_contra hn
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hn
  have hpow (i : ℕ) : 4 ^ i % 3 = 1 := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih]
  have hres : (1 + p) % 3 = 1 := by
    rw [hshift, show k = 2 * t by omega, pow_mul, Nat.mul_mod, hmod]
    simpa using hpow t
  have hdiv : 3 ∣ p := by omega
  have heq := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdiv
  have hmul : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
  omega

lemma seven_excludes_seed {p a : ℕ} (hp : p.Prime) (h8 : p % 8 = 7) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
  have he : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 (he ▸ hs.pow a)
  omega

lemma unique_parent {S : Finset ℕ} {c p t q : ℕ}
    (hp : p ∈ S) (ht : t ∈ S) (hq : q.Prime) (hnc : ¬ q ∣ c)
    (hs : ∀ s ∈ S, s.Prime)
    (hbudget : (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s)
    (hqp : ordCompl[2] (1 + p) = q) (hqt : ordCompl[2] (1 + t) = q) :
    p = t := by
  by_contra hne
  have hsub : ({p, t} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact ht
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun s => ordCompl[2] (1 + s)) hsub
  rw [Finset.prod_pair hne, hqp, hqt] at hpair
  exact hnc (dvd_c_of_sq_dvd_c_mul_prod hs hq (hpair.trans hbudget))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  obtain ⟨D, hD⟩ := h2 c hc hpow
  let σ := ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
  refine ⟨σ.primeFactors.card + (B + D), ?_⟩
  intro a S b u ha hcard hsub hS hbal
  let Q := fun p : ℕ => ordCompl[2] (1 + p)
  let M := fun p => (1 + Q p).factorization 2
  let P := S.filter (fun p => Q p ∈ S ∧ 3 < Q p ∧ Q p % 8 = 7 ∧
    Q p % 3 = 1 ∧ ordCompl[2] (1 + Q p) = 1)
  let N := P.filter (fun p => ¬ p ∣ σ)
  let A := (Finset.Icc 3 (a + 1)).filter (fun m =>
    m.Prime ∧ mersenne m ∈ S ∧ 2 ^ (m + 1) - 3 ∈ S ∧ 2 ^ (m + 1) - 3 ∣ 2 ^ a + 1)
  let T := (Finset.Icc 3 (a + 1)).filter (fun m =>
    m.Prime ∧ mersenne m ∈ S ∧ ∃ (k p r : ℕ), Odd k ∧
      p ∈ S ∧ r ∈ S ∧ 1 + p = 2 ^ k * mersenne m ∧
      ¬ p ∣ 2 ^ a + 1 ∧ p < r ∧ 2 * p ∣ 1 + r)
  have hprime (s) (hs : s ∈ S) := (hS s hs).1
  have hodd (s) (hs : s ∈ S) : Odd s :=
    Nat.odd_iff.mpr ((hprime s hs).eq_two_or_odd.resolve_left
      (by have := (Finset.mem_Icc.mp (hsub hs)).1; omega))
  have hM {p} (hp : p ∈ P) : 2 ^ M p = 1 + Q p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + Q p) 2
    rw [(Finset.mem_filter.mp hp).2.2.2.2.2, mul_one] at h
    exact h
  have hQ {p} (hp : p ∈ P) : mersenne (M p) = Q p := by
    unfold mersenne
    rw [hM hp]
    omega
  have hbudget := prod_ordCompl_dvd (by omega : 0 < a) hc S hbal
  have hN : N.card ≤ (A ∪ T).card := by
    apply Finset.card_le_card_of_injOn M
    · intro p hp
      obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp (show p ∈ N from hp)
      obtain ⟨hpS, hqS, hq3, hq8, hqm, hlast⟩ := Finset.mem_filter.mp hpP
      have hrepr := hQ hpP
      have hexp := hM hpP
      have hmP : (M p).Prime := Nat.Prime.of_mersenne (hrepr ▸ hprime _ hqS)
      have hm3 : 3 ≤ M p := by
        by_contra! hlt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show M p ≤ 2 by omega)
        omega
      have hmI := Finset.mem_Icc.mpr ⟨hm3, exponent_le hc hodd hqS hexp hbal⟩
      let k := (1 + p).factorization 2
      have hshift : 1 + p = 2 ^ k * Q p := (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
      have hk := odd_shift_exponent (hprime p hpS) (show 6 < Q p by omega) hqm hshift
      by_cases hd : p ∣ 2 ^ a + 1
      · have hk1 : k = 1 := by
          by_contra hn
          obtain ⟨j, hj⟩ := hk
          have hd8 : 8 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)
          have h8 : 8 ∣ 1 + p := hshift ▸ dvd_mul_of_dvd_left hd8 _
          exact seven_excludes_seed (hprime p hpS) (by omega) hd
        have hshort : 2 ^ (M p + 1) - 3 = p := by
          rw [pow_succ, hexp]
          rw [hk1, pow_one] at hshift
          omega
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hmI, hmP, hrepr ▸ hqS, by rw [hshort]; exact hpS, by rw [hshort]; exact hd⟩)
      · have hu : u = (2 ^ a + 1) * σ := sigma_power_two_times (by omega) hc
        have hleft : p ∣ u * ∏ s ∈ S, (1 + s) := hbal ▸
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
        have hpu : ¬ p ∣ u := by
          rw [hu]
          exact fun h => ((hprime p hpS).dvd_mul.mp h).elim hd hnc
        obtain ⟨r, hrS, hpr⟩ := ((hprime p hpS).prime.dvd_finsetProd_iff _).mp
          (((hprime p hpS).dvd_mul.mp hleft).resolve_left hpu)
        have h2 : 2 ∣ 1 + r := by obtain ⟨j, hj⟩ := hodd r hrS; omega
        have hcop := Nat.coprime_two_left.mpr (hodd p hpS)
        have hpair := hcop.mul_dvd_of_dvd_of_dvd h2 hpr
        have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hpair
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hmI, hmP, hrepr ▸ hqS, k, p, r, hk, hpS, hrS, hrepr ▸ hshift, hd,
            by have := (hprime p hpS).two_le; omega, hpair⟩)
    · intro p hp t ht he
      have hpP := (Finset.mem_filter.mp (show p ∈ N from hp)).1
      have htP := (Finset.mem_filter.mp (show t ∈ N from ht)).1
      have eqQ : Q t = Q p := (hQ htP).symm.trans ((congrArg mersenne he.symm).trans (hQ hpP))
      have hqS := (Finset.mem_filter.mp hpP).2.1
      exact unique_parent (Finset.mem_filter.mp hpP).1 (Finset.mem_filter.mp htP).1
        (hprime _ hqS) (fun hd => (hS _ hqS).2 (dvd_mul_of_dvd_right hd _))
        hprime hbudget rfl eqQ
  have hcover : P ⊆ σ.primeFactors ∪ N := by
    intro p hp
    by_cases h : p ∣ σ
    · have hpos : 0 < σ := Finset.prod_pos fun _ _ => by positivity
      exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hprime _ (Finset.mem_filter.mp hp).1, h, hpos.ne'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have hA : A.card ≤ B := hB a S ha hcard hsub hS hbal
  have hT : T.card ≤ D := hD a S ha hcard hsub hS hbal
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (hN.trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add hA hT))) _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1
