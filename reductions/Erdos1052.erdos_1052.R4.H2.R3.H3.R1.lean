import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

/-!
# Odd prime multiplicities in the unitary divisor sum

The product formula forces each repeated odd prime to divide two distinct shifted
prime powers or to divide one shifted prime power to at least the second power.
In the latter case, multiplicative order modulo the prime square gives an
exponent divisibility condition or a Wieferich congruence.

The product and order arguments are adapted from the reduction of
`Erdos1052.erdos_1052.R1.H2.R6.H2` by @bennybuoy and @cbastean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1

open Finset

/-- Bound the odd primes whose square divides a shifted component and whose
prime divides the exponent of that component. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧
      ∃ r ∈ n.primeFactors, q ∣ n.factorization r ∧
        q ^ 2 ∣ 1 + r ^ n.factorization r)).card ≤ A

/-- Bound the odd primes whose square is supplied by a shifted component with
exponent coprime to the prime and whose base satisfies the Wieferich congruence. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧
      ∃ r ∈ n.primeFactors, ¬ q ∣ n.factorization r ∧
        q ^ 2 ∣ 1 + r ^ n.factorization r ∧ r ^ (q - 1) ≡ 1 [MOD q ^ 2])).card ≤ B

/-- Bound the odd primes shared by two distinct shifted components, with no
individual component supplying the square. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧
      (∀ r ∈ n.primeFactors, ¬ q ^ 2 ∣ 1 + r ^ n.factorization r) ∧
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
        q ∣ Nat.gcd (1 + r ^ n.factorization r) (1 + s ^ n.factorization s))).card ≤ C

/-- A repeated prime in a product comes from a single square or a collision of two sources. -/
theorem square_dvd_prod_iff {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p^2 ∣ ∏ r ∈ T, f r ↔
    (∃ r ∈ T, p^2 ∣ f r) ∨
    (∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ p ∣ Nat.gcd (f r) (f s)) := by
  classical
  constructor
  · induction T using Finset.induction_on with
    | empty =>
      intro h
      simp only [prod_empty] at h
      exact False.elim (hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))
    | @insert r T hr ih =>
      rw [prod_insert hr]
      intro h
      by_cases hx : p ∣ f r
      · by_cases hy : p ∣ ∏ s ∈ T, f s
        · obtain ⟨s, hs, hys⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hy
          exact Or.inr ⟨r, mem_insert_self _ _, s, mem_insert_of_mem hs,
            (by rintro rfl; exact hr hs), Nat.dvd_gcd hx hys⟩
        · exact Or.inl ⟨r, mem_insert_self _ _,
            ((hp.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right h⟩
      · have hrest := ((hp.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left h
        rcases ih hrest with ⟨s,hs,hd⟩ | ⟨s,hs,t,ht,hst,hd⟩
        · exact Or.inl ⟨s,mem_insert_of_mem hs,hd⟩
        · exact Or.inr ⟨s,mem_insert_of_mem hs,t,mem_insert_of_mem ht,hst,hd⟩
  · rintro (⟨r,hr,hd⟩ | ⟨r,hr,s,hs,hrs,hd⟩)
    · exact hd.trans (Finset.dvd_prod_of_mem f hr)
    · rw [← Finset.mul_prod_erase T f hr, pow_two]
      exact Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨hrs.symm,hs⟩)))

/-- Unless the source exponent absorbs p, a single-source square is a base-r
Wieferich congruence. This holds at every odd prime and every positive exponent. -/
theorem exponent_or_wieferich {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0)
    (h : p^2 ∣ 1+r^e) : p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2] := by
  by_cases hpe : p ∣ e
  · exact Or.inl hpe
  right
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hzero := (ZMod.natCast_eq_zero_iff (1+r^e) (p^2)).mpr h
  push_cast at hzero
  have hneg : (r : ZMod (p^2))^e = -1 := by linear_combination hzero
  have hr := (isUnit_pow_iff he).mp (show IsUnit ((r : ZMod (p^2))^e) by rw [hneg]; exact isUnit_one.neg)
  obtain ⟨u,hu⟩ := hr
  have ho : orderOf u ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [hu, Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  have hoc : (orderOf u).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans ho) with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpe hd
  have hcard := orderOf_dvd_card (x := u)
  have ht : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [ZMod.card_units_eq_totient, ht] at hcard
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hcard)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hu]
  exact congrArg Units.val hpow

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A + B + C, ?_⟩
  intro n hn R _ _ _ _ _
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧
    ∃ r ∈ n.primeFactors, q ∣ n.factorization r ∧ q ^ 2 ∣ 1 + r ^ n.factorization r)
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧
    ∃ r ∈ n.primeFactors, ¬ q ∣ n.factorization r ∧
      q ^ 2 ∣ 1 + r ^ n.factorization r ∧ r ^ (q - 1) ≡ 1 [MOD q ^ 2])
  let U := n.primeFactors.filter (fun q => q ≠ 2 ∧
    (∀ r ∈ n.primeFactors, ¬ q ^ 2 ∣ 1 + r ^ n.factorization r) ∧
    ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
      q ∣ Nat.gcd (1 + r ^ n.factorization r) (1 + s ^ n.factorization s))
  have hsub : R ⊆ S ∪ T ∪ U := by
    intro q hq
    obtain ⟨hqmem, hq2, hqe⟩ := Finset.mem_filter.mp (show q ∈
      n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) from hq)
    have hprime := Nat.prime_of_mem_primeFactors hqmem
    have hqn := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr hqe
    have hprod : q ^ 2 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
      rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact hqn.trans (dvd_mul_left _ _)
    by_cases hsquare : ∃ r ∈ n.primeFactors, q ^ 2 ∣ 1 + r ^ n.factorization r
    · obtain ⟨r, hr, hsq⟩ := hsquare
      have he := (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr)
        hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)).ne'
      by_cases hd : q ∣ n.factorization r
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hqmem, hq2, r, hr, hd, hsq⟩))
      · have hc := (exponent_or_wieferich hprime hq2 he hsq).resolve_left hd
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqmem, hq2, r, hr, hd, hsq, hc⟩))
    · have hshared := ((square_dvd_prod_iff _ _ hprime).mp hprod).resolve_left hsquare
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqmem, hq2, fun r hr hsq => hsquare ⟨r, hr, hsq⟩, hshared⟩)
  calc
    R.card ≤ (S ∪ T ∪ U).card := Finset.card_le_card hsub
    _ ≤ (S ∪ T).card + U.card := Finset.card_union_le _ _
    _ ≤ S.card + T.card + U.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ A + B + C := Nat.add_le_add (Nat.add_le_add (hA n hn) (hB n hn)) (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1
