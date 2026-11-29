import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1

/-- At most one support prime above a core-dependent cutoff divides the seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ q ∈ S, p < q → p ∣ 2^a+1 → q ∣ 2^a+1 → p ≤ K

/-- Support primes consumed by the shift of another support prime are bounded. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q → p ≤ K

/-- After removing one prime, the product of the other shifted factors
bounds the remaining power of two, independently of the removed prime. -/
private theorem two_factor_bound {A B x p : ℕ} (hA : 0 < A) (hx : 0 < x)
    (hp : 0 < p) (h : (x+1)*A*(p+1) = x*B*p) : x ≤ A*(A+2) := by
  zify at hA hx hp h ⊢
  let d : ℤ := B*p - A*(p+1)
  have hd : (x : ℤ)*d = A*(p+1) := by dsimp [d]; linarith only [h]
  have hdpos : 0 < d := pos_of_mul_pos_right (hd ▸ (by positivity)) hx.le
  have hBA : (A : ℤ) < B := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right hn hp.le
    dsimp [d] at hdpos
    linarith
  have hgap : (p : ℤ) ≤ A+d := by
    have hh : (A : ℤ)+1 ≤ B := by omega
    have := mul_le_mul_of_nonneg_right hh hp.le
    dsimp [d]
    linarith
  apply le_of_mul_le_mul_right (a := d) _ hdpos
  rw [hd]
  have hprod : (p : ℤ)+1 ≤ (A+2 : ℤ)*d := by
    have := mul_nonneg (show (0 : ℤ) ≤ A+1 by omega) (show 0 ≤ d-1 by omega)
    linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hA.le

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8.H1 := by
  intro seeds shifts c hc hpower hex
  obtain ⟨K, hK⟩ := seeds c hc hpower hex
  obtain ⟨L, hL⟩ := shifts c hc hpower hex
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  let N := max K (max L C)
  let I := Finset.Iic N
  let M := C*(∏ q ∈ I, (1+q))
  apply (Set.finite_Iic (M*(M+2))).subset
  rintro a ⟨ha,S,hs,hsub,hpr,E⟩
  have hs' : S.Nonempty := Finset.card_pos.mp (by omega)
  let P := S.max' hs'
  have hP : P ∈ S := Finset.max'_mem S hs'
  have split := Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'
  have sources (p : ℕ) (hp : p ∈ S) (hlarge : N < p) : p ∣ 2^a+1 := by
    have dvd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) (2*(2^a*c))
    rw [← E, split] at dvd
    rcases (hpr p hp).1.dvd_mul.mp dvd with h | h
    · rcases (hpr p hp).1.dvd_mul.mp h with seed | core
      · exact seed
      · have := Nat.le_of_dvd hC core
        dsimp [N] at hlarge
        omega
    · obtain ⟨q,hq,div⟩ := ((hpr p hp).1.prime.dvd_finsetProd_iff _).mp h
      have := hL a S ha hs hsub hpr E p hp q hq div
      dsimp [N] at hlarge
      omega
  let T := S.erase P
  have hT : T ⊆ I := by
    intro p hp
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    have hlt : p < P := lt_of_le_of_ne (Finset.le_max' S p hm) hne
    apply Finset.mem_Iic.mpr
    by_contra! hlarge
    have := hK a S ha hs hsub hpr E p hm P hP hlt
      (sources p hm hlarge) (sources P hP (hlarge.trans hlt))
    dsimp [N] at hlarge
    omega
  let A := C*(∏ q ∈ T, (1+q))
  have hAM : A ≤ M := Nat.mul_le_mul_left C
    (Finset.prod_le_prod_of_subset_of_one_le' hT fun q _ _ => by omega)
  have hA : 0 < A := Nat.mul_pos hC (Finset.prod_pos fun q _ => by positivity)
  have ident : (2^a+1)*A*(P+1) = 2^a*(2*c*(∏ q ∈ T,q))*P := by
    rw [split, ← Finset.mul_prod_erase S (fun q : ℕ => 1+q) hP,
      ← Finset.mul_prod_erase S (fun q : ℕ => q) hP] at E
    dsimp only [A, T, C]
    linear_combination E
  have hbound := two_factor_bound hA (by positivity) (hpr P hP).1.pos ident
  exact (Nat.lt_two_pow_self (n := a)).le.trans
    (hbound.trans (Nat.mul_le_mul hAM (by omega)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1
