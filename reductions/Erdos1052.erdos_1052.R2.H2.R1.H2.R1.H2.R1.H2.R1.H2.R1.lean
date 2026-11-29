import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The fixed-core finiteness claim follows from separate uniform bounds on
primes contributed by `1 + 2 ^ a` and by shifts of larger support primes.
The core prime 257 is excluded by its forced divisors. -/

-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Bound the primes supplied by the moving factor `1 + 2 ^ a`. -/
def H1 : Prop :=
  ∀ q e k : ℕ, q.Prime → 257 < q → 3 ≤ e → Odd e → q % 3 = 2 → q % 9 ≠ 8 →
    5 ≤ k → orderOf (2 : ZMod q) = 2 ^ (k + 1) → q ∣ 2 ^ (2 ^ k) + 1 →
    1 + q ∣ 1 + q ^ e → Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q)) →
    Nat.Coprime (ordCompl[2] (1 + q)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r % 3 ≠ 2) →
    ∃ C : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 8 ∣ a → a.factorization 2 = k → q ∣ 1 + 2 ^ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) → 3 ∈ S → (∀ p ∈ S, p % 3 ≠ 2) →
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 1 + 2 ^ a)).card ≤ C

/-- Bound the primes supplied by a larger prime's shift within the support. -/
def H2 : Prop :=
  ∀ q e k : ℕ, q.Prime → 257 < q → 3 ≤ e → Odd e → q % 3 = 2 → q % 9 ≠ 8 →
    5 ≤ k → orderOf (2 : ZMod q) = 2 ^ (k + 1) → q ∣ 2 ^ (2 ^ k) + 1 →
    1 + q ∣ 1 + q ^ e → Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q)) →
    Nat.Coprime (ordCompl[2] (1 + q)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r % 3 ≠ 2) →
    ∃ C : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 8 ∣ a → a.factorization 2 = k → q ∣ 1 + 2 ^ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) → 3 ∈ S → (∀ p ∈ S, p % 3 ≠ 2) →
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ 1 + r)).card ≤ C

section Helpers

/-- For fixed odd core, the balance requires a strictly increasing product of reciprocal
shifts as `a` increases. A bounded number of factors can realize only finitely many of
these values by Dickson's lemma, as in the multi-prime reduction R2.H2.R1.H3.R2. -/
private theorem finite_fixed_length (m : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin m → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hinf
  obtain ⟨g, hg, hmem⟩ := Nat.exists_strictMono_subsequence fun N => by
    obtain ⟨a, ha, hNa⟩ := Set.Infinite.exists_gt hinf N
    exact ⟨a, hNa, ha⟩
  choose v hv heq using hmem
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge ((heq j).trans_le (hprod.trans_eq (heq i).symm))

private theorem finite_bounded_support (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun m : Fin (B + 1) => finite_fixed_length m.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let m : Fin (B + 1) := ⟨S.card, by omega⟩
  refine Set.mem_iUnion.mpr ⟨m, S.orderEmbOfFin rfl,
    fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

private theorem strictMono_ratio {c : ℕ} (hc : 0 < c) :
    StrictMono (fun a : ℕ => (2 * (c : ℚ) / (1 + c)) * (2 : ℚ)^a / (1 + 2^a)) := by
  intro i j hij
  have hpow : (2 : ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2 * (c : ℚ) / (1 + c) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left hpow hcoef]

private theorem ratio_of_balance {c a : ℕ} {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (1 + 2^a) * (1 + c) * (∏ p ∈ S, (1 + p)) =
      2^(a+1) * c * (∏ p ∈ S, p)) :
    (2 * (c : ℚ) / (1 + c)) * (2 : ℚ)^a / (1 + 2^a) =
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
  have hcast : (1 + (2 : ℚ)^a) * (1 + c) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2^(a+1) * c * (∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_prod, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hpos p hp).ne'
  have hterm (p : ℕ) (hp : p ∈ S) : 1 + 1 / (p : ℚ) = (1 + p) / (p : ℚ) := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  have hc : (1 + (c : ℚ)) ≠ 0 := by positivity
  have hpow : (1 + (2 : ℚ)^a) ≠ 0 := by positivity
  field_simp [hc, hden, hpow]
  rw [pow_succ] at hcast
  linarith only [hcast]

/-- Every simple prime is either supplied by a numerator root or by a larger
simple prime. The parity of the larger prime makes its shift greater than the
supply prime, even when the latter is the largest odd factor of that shift. -/
private theorem support_covered {q e a : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (1 + 2^a) * (1 + q^e) * (∏ p ∈ S, (1+p)) =
      2^(a+1) * q^e * (∏ p ∈ S, p)) (p : ℕ) (hp : p ∈ S) :
    p ∣ 1 + 2^a ∨ p ∣ 1 + q^e ∨ ∃ r ∈ S, p < r ∧ p ∣ 1 + r := by
  have hd : p ∣ 2^(a+1) * q^e * (∏ r ∈ S, r) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r) hp) _
  rw [← hbal] at hd
  have hprime := (hS p hp).1
  rcases hprime.dvd_mul.mp hd with hroot | hshift
  · rcases hprime.dvd_mul.mp hroot with hA | hB
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
  · obtain ⟨r, hr, hpr⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hshift
    have hr2 : 2 ∣ 1 + r := by
      obtain ⟨t, ht⟩ := ((hS r hr).1.odd_of_ne_two (hS r hr).2.1)
      omega
    have hcop : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hprime).mpr (hS p hp).2.1.symm
    have hpair : 2 * p ∣ 1 + r := hcop.mul_dvd_of_dvd_of_dvd hr2 hpr
    have hle := Nat.le_of_dvd (by positivity : 0 < 1 + r) hpair
    exact Or.inr (Or.inr ⟨r, hr, by have := hprime.two_le; omega, hpr⟩)

/-- The factor 43 of 258 forces 11 into the support, contrary to the residue restriction. -/
private theorem no_257 {a e : ℕ} {S : Finset ℕ}
    (hseed : 1 + 257 ∣ 1 + (257 : ℕ)^e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hbal : (1 + 2^a) * (1 + 257^e) * (∏ p ∈ S, (1+p)) =
      2^(a+1) * 257^e * (∏ p ∈ S, p)) : False := by
  have to_support {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ 257)
      (hd : r ∣ (1 + 2^a) * (1 + 257^e) * (∏ p ∈ S, (1+p))) : r ∈ S := by
    rw [hbal] at hd
    have hcop : Nat.Coprime r (2^(a+1) * 257^e) :=
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right _).mul_right
        (((Nat.coprime_primes hr (by norm_num)).mpr hrq).pow_right _)
    obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp (hcop.dvd_of_dvd_mul_left hd)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hp).1).mp hrp]
  have h43 : 43 ∈ S := to_support (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((by decide : 43 ∣ 1 + 257).trans hseed) _) _)
  have h11 : 11 ∈ S := to_support (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right ((by decide : 11 ∣ 1 + 43).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) h43)) _)
  exact hmod 11 h11 (by decide)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hRoots hShifts q e k hq hq257 he heOdd hqmod hq9 hk hk4 hord hF hseed hcop hcope hsq hno
  by_cases hqeq : q = 257
  · subst q
    apply Set.finite_empty.subset
    rintro a ⟨_, _, _, _, _, _, S, _, _, hS, _, hmod, _, _, _, hbal⟩
    exact (no_257 hseed hS hmod hbal).elim
  have hqgt : 257 < q := by omega
  have hkge : 5 ≤ k := by
    by_contra hklt
    have hk3 : k = 3 := by omega
    subst k
    have heq : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (by simpa using hF)
    exact hqeq heq
  obtain ⟨R, hR⟩ := hRoots q e k hq hqgt he heOdd hqmod hq9 hkge hord hF hseed hcop hcope hsq hno
  obtain ⟨D, hD⟩ := hShifts q e k hq hqgt he heOdd hqmod hq9 hkge hord hF hseed hcop hcope hsq hno
  let T := (1 + q^e).primeFactors
  apply (finite_bounded_support (R + T.card + D) (strictMono_ratio (pow_pos hq.pos e))).subset
  rintro a ⟨ha, ha8, hak, haq, hasq, hdisj, S, hcard, hsub, hS, h3, hmod, hcap, hclA, hclB, hbal⟩
  have hroot := hR a S ha ha8 hak haq hasq hdisj hcard hsub hS h3 hmod hcap hclA hclB hbal
  have hshift := hD a S ha ha8 hak haq hasq hdisj hcard hsub hS h3 hmod hcap hclA hclB hbal
  let roots := S.filter (fun p => p ∣ 1 + 2^a)
  let shifts := S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ 1 + r)
  have hcover : S ⊆ roots ∪ T ∪ shifts := by
    intro p hp
    rcases support_covered hS hbal p hp with hA | hB | hP
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Nat.mem_primeFactors.mpr ⟨(hS p hp).1, hB, by positivity⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hP⟩)
  have htotal : S.card ≤ R + T.card + D := calc
    S.card ≤ (roots ∪ T ∪ shifts).card := Finset.card_le_card hcover
    _ ≤ (roots ∪ T).card + shifts.card := Finset.card_union_le _ _
    _ ≤ (roots.card + T.card) + shifts.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ R + T.card + D := Nat.add_le_add (Nat.add_le_add_right hroot _) hshift
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  exact ⟨S, htotal, hpos, ratio_of_balance hpos hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
