import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8

/-! The largest simple prime divides either the fixed core sum or the binary
component sum. In the latter case, two uniform bounds control its shift:
the valuation at two and the largest simple prime dividing it. The balance
equation supplies all remaining multiplicities from the fixed core. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2

/-- A prime divisor of a binary component sum cannot be seven modulo eight.
For such a prime, two is a quadratic residue and minus one is a nonresidue. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → p ∣ 2^a+1 → p % 8 ≠ 7

/-- Bound the simple primes dividing the shift of the largest simple prime
when that largest prime divides the binary component sum. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p ∈ S, (∀ q ∈ S, q ≤ p) → p ∣ 2^a+1 → ∀ r ∈ S, r ∣ 1+p → r ≤ K

/-- After removing the binary part, only the core and the simple primes
actually dividing the shift can supply its factors. -/
private lemma odd_shift_bound {a c p B : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hd : 1+p ∣ 2^(a+1)*(c*(∏ r ∈ S, r)))
    (hs : ∀ r ∈ S, r ∣ 1+p → r ≤ B) :
    ordCompl[2] (1+p) ≤ c * B.factorial := by
  let d := ordCompl[2] (1+p)
  have hodd : d.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p ≠ 0))).symm
  have hdiv : d ∣ c*(∏ r ∈ S, r) :=
    (hodd.pow_right (a+1)).dvd_of_dvd_mul_left ((Nat.ordCompl_dvd (1+p) 2).trans hd)
  let T := S.filter (fun r => r ∣ 1+p)
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hcop : d.Coprime (∏ r ∈ S \ T, r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hrS, hrT⟩ := Finset.mem_sdiff.mp hr
    apply ((hp r hrS).coprime_iff_not_dvd.mpr _).symm
    intro h
    exact hrT (Finset.mem_filter.mpr ⟨hrS, h.trans (Nat.ordCompl_dvd (1+p) 2)⟩)
  rw [← Finset.prod_sdiff (f := fun r : ℕ => r) hT] at hdiv
  have hsmall : d ∣ c*(∏ r ∈ T, r) := hcop.dvd_of_dvd_mul_right (by
    convert hdiv using 1
    ac_rfl)
  have hfac : (∏ r ∈ T, r) ∣ B.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial B]
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    obtain ⟨hrS, hrd⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Ico.mpr ⟨(hp r hrS).pos, Nat.lt_succ_of_le (hs r hrS hrd)⟩
  exact Nat.le_of_dvd (Nat.mul_pos hc (Nat.factorial_pos _)) (hsmall.trans (Nat.mul_dvd_mul_left _ hfac))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8.H1 := by
  intro binary successors c hodd hpower hex
  obtain ⟨B, hB⟩ := successors c hodd hpower hex
  let U := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hU : 0 < U := Finset.prod_pos (fun _ _ => by positivity)
  have hc : 0 < c := by obtain ⟨k, hk⟩ := hodd; omega
  let M := max U (4*(c*B.factorial))
  apply (Set.finite_Iic (U * (∏ r ∈ Finset.range (M+1), (1+r)))).subset
  intro a ha
  obtain ⟨ha, S, hcard, hI, hprime, E⟩ := ha
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let p := S.max' hn
  have hp : p ∈ S := Finset.max'_mem S hn
  have hmax : ∀ q ∈ S, q ≤ p := fun q hq => Finset.le_max' S q hq
  have h2 := hB a S ha hcard hI hprime E p hp hmax
  have hpr : ∀ q ∈ S, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    have := (Finset.mem_Icc.mp (hI hq)).1
    exact ⟨(hprime q hq).1, by omega⟩
  rw [Core42255027.sigma_power_two_times (by omega) hodd hc.ne'] at E
  change ((2^a+1)*U)*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q) at E
  have hd := OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator hn hpr E
  have hbound : p ≤ M := by
    rcases (hpr p hp).1.dvd_mul.mp hd with hx | hu
    · have hres := binary a p (hpr p hp).1 hx
      have hv : (1+p).factorization 2 ≤ 2 := by
        by_contra! h
        have hd8 := (Nat.prime_two.pow_dvd_iff_le_factorization
          (by omega : 1+p ≠ 0)).mpr (show 3 ≤ (1+p).factorization 2 by omega)
        change 8 ∣ 1+p at hd8
        omega
      have hshift := (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hp).mul_left ((2^a+1)*U)
      rw [E] at hshift
      have he : 1+p ∣ 2^(a+1)*(c*(∏ r ∈ S, r)) := by
        rw [pow_succ]
        convert hshift using 1 <;> ac_rfl
      have hrest := odd_shift_bound hc (fun r hr => (hpr r hr).1) he (h2 hx)
      apply le_trans _ (le_max_right _ _)
      calc
        p ≤ 1+p := by omega
        _ = 2^((1+p).factorization 2) * ordCompl[2] (1+p) :=
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (n := 2) (by decide) hv) hrest
    · exact (Nat.le_of_dvd hU hu).trans (le_max_left _ _)
  have hsub : S ⊆ Finset.range (M+1) := fun q hq =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((hmax q hq).trans hbound))
  let L := U * (∏ q ∈ S, (1+q))
  have hL : 0 < L := Nat.mul_pos hU (Finset.prod_pos fun _ _ => by positivity)
  have hdiv : 2^a ∣ (2^a+1)*L := by
    change 2^a ∣ (2^a+1)*(U*(∏ q ∈ S, (1+q)))
    rw [← Nat.mul_assoc, E]
    exact ((dvd_mul_right (2^a) c).mul_left 2).mul_right _
  have hdivL : 2^a ∣ L := by
    rw [Nat.add_mul, one_mul] at hdiv
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv
  show a ≤ U * (∏ r ∈ Finset.range (M+1), (1+r))
  exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans ((Nat.le_of_dvd hL hdivL).trans
    (Nat.mul_le_mul_left U (Finset.prod_le_prod_of_subset_of_one_le (f := fun r : ℕ => 1+r) hsub
      (fun _ _ => Nat.zero_le _) (fun q _ _ => by omega))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2
