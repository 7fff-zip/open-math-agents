import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8

/-! Finiteness via a quadratic cutoff on the simple prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3

/-- For a fixed core, bound the number of simple primes up to the square
of the exponent. Larger simple primes do not count toward this bound. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      (S.filter (fun p => p ≤ a^2)).card ≤ K

/-- A gap from below for products of successor ratios. The factors above
the quadratic cutoff have total gain at most (1+1/a²)^(a+1), tending to
one. Among at most K remaining denominators one can successively pass to
subsequences on which each is constant or tends to infinity. The constant
factors would already attain the limiting ratio B/A. -/
def H2 : Prop :=
  ∀ A B K : ℕ, 0 < A → 0 < B →
    {a : ℕ | ∃ S : Finset ℕ, (∀ p ∈ S, 0 < p) ∧ S.card ≤ a+1 ∧
      (S.filter (fun p => p ≤ a^2)).card ≤ K ∧
      (2^a+1)*A*(∏ p ∈ S, (1+p)) = 2^a*B*(∏ p ∈ S,p)}.Finite

lemma card_bound {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, Odd p)
    (h : u*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    S.card ≤ a+1 := by
  have hd : 2^S.card ∣ ∏ p ∈ S, (1+p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hm
    rw [add_comm, ← even_iff_two_dvd]
    exact (hp p hm).add_one
  have hg : Odd (c*(∏ p ∈ S,p)) := hc.mul (S.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one hp)
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬ 2 ∣ c*(∏ p ∈ S,p) by obtain ⟨k,hk⟩ := hg; omega)
  have hd' := hd.mul_left u
  rw [h, show (2*(2^a*c))*(∏ p ∈ S,p) = 2^(a+1)*(c*(∏ p ∈ S,p)) by
    rw [pow_succ]; ac_rfl] at hd'
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_dvd (Nat.two_pow_pos _) ((hcop.pow_left _).dvd_of_dvd_mul_right hd'))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8.H1 := by
  intro small gap c hc hpow hne
  obtain ⟨K,hK⟩ := small c hc hpow hne
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun _ _ => by omega
  apply (gap A (2*c) K hA (Nat.mul_pos (by decide) hc.pos)).subset
  rintro a ⟨ha,S,hcard,hI,hp,E⟩
  have hodd (p : ℕ) (hm : p ∈ S) : Odd p :=
    (hp p hm).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hI hm)).1; omega)
  refine ⟨S,fun p hm => (hp p hm).1.pos,card_bound hc hodd E,
    hK a S ha hcard hI hp E,?_⟩
  rw [Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at E
  calc
    _ = (2*(2^a*c))*(∏ p ∈ S,p) := E
    _ = _ := by ac_rfl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3
