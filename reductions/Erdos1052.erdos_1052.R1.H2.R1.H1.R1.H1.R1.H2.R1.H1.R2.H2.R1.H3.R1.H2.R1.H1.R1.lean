import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Nutcasey

/-!
# Branching or a path of length two from a Fermat seed

For `k > 38` choose a prime factor `q` of the k-th Fermat number. Its
successor has valuation one at two. With no ordinary prime child that
successor is too small. With one child `r`, a successor `r + 1` supported
on `2,3,5` would give `q + 1 = 2*c*r` and `r + 1 = 2^b*d` for `c,d ≤ 10935`.
The congruence `q = 1` modulo `2^15` then forces `b < 14` and gives a finite
bound on `q`. The residual hypotheses bound the levels of a branching
seed and the case with a two-edge path when there is no branching seed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1

open Finset

private theorem small_shallow_seed {q r c d b : ℕ}
    (hqpos : 0 < q) (hmod : 2^15 ∣ q-1)
    (hc : c ≤ 10935) (hd : d ≤ 10935)
    (hqr : q+1 = 2*c*r) (hr : r+1 = 2^b*d) : q < 2^41 := by
  rw [Nat.mul_assoc] at hqr
  have hqsub : q-1 = 2*(c*r-1) := by omega
  have hcr : 2^14 ∣ c*r-1 := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    change 2^15 ∣ 2*(c*r-1)
    rw [← hqsub]
    exact hmod
  have hclarge : b ≤ 13 := by
    by_contra! hbig
    have hrpow : 2^14 ∣ r+1 := by
      rw [hr]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
    have heq : c*(r+1) = (c*r-1)+(c+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdvd := dvd_mul_of_dvd_right hrpow c
    rw [heq] at hdvd
    have hcdvd := (Nat.dvd_add_iff_right hcr).mpr hdvd
    have := Nat.le_of_dvd (Nat.succ_pos c) hcdvd
    omega
  have pow_small : 2^b ≤ 2^13 := pow_le_pow_right₀ (by decide) hclarge
  have rsmall : r+1 ≤ 2^13*10935 := by
    rw [hr]
    exact Nat.mul_le_mul pow_small hd
  have qsmall : q+1 ≤ 2*(10935*(2^13*10935)) := by
    rw [hqr]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc (by omega))
  exact (Nat.lt_succ_self q).trans_le (qsmall.trans (by decide))

private theorem split_supply {x a T : ℕ} (h : x ∣ 2^a*10935*T) :
    ∃ b c y : ℕ, c ∣ 10935 ∧ y ∣ T ∧ x = 2^b*c*y := by
  rw [mul_assoc] at h
  obtain ⟨u,v,hu,hv,eq⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨c,y,hc,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  exact ⟨b,c,y,hc,hy,by simpa only [mul_assoc] using eq⟩

private theorem from_prime_product {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp hpq).symm ▸ hq

private theorem seed_prime_in_support {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {p a : ℕ} (hp : p.Prime) (hsmall : 5 < p)
    (h : p ∣ 2^a*10935*(∏ q ∈ Q, q)) : p ∈ Q := by
  apply from_prime_product primes hp
  apply (hp.dvd_mul.mp h).resolve_left
  intro hd
  rcases hp.dvd_mul.mp hd with h2 | hcore
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · rw [show (10935:ℕ) = 3^7*5 by decide] at hcore
    rcases hp.dvd_mul.mp hcore with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      omega

private theorem odd_product {Q : Finset ℕ} (hodd : ∀ q ∈ Q, Odd q) :
    Odd (∏ q ∈ Q, q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    rw [Finset.prod_insert hp]
    exact (hodd p (by simp)).mul (ih fun q hq => hodd q (Finset.mem_insert_of_mem hq))

private theorem prime_product_squarefree {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime) :
    Squarefree (∏ q ∈ Q, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne x hx hy
    have coprime := (Nat.coprime_primes (primes p hp) (primes q hq)).mpr hne
    change p.gcd q = 1 at coprime
    have dvdOne : x ∣ 1 := by simpa only [coprime] using Nat.dvd_gcd hx hy
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp dvdOne)
  · intro p hp
    exact (primes p hp).prime.squarefree

private theorem classify_product_divisor {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {y : ℕ} (hy : y ∣ ∏ q ∈ Q, q) :
    y=1 ∨ (∃ r ∈ Q, y=r) ∨ (∃ r ∈ Q, ∃ s ∈ Q, r≠s ∧ r∣y ∧ s∣y) := by
  by_cases h1 : y=1
  · exact Or.inl h1
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h1
  have hrQ := from_prime_product primes hr (hd.trans hy)
  obtain ⟨z,rfl⟩ := hd
  by_cases hz : z=1
  · exact Or.inr (Or.inl ⟨r,hrQ,by simp [hz]⟩)
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd hz
  have hsdy : s∣r*z := dvd_mul_of_dvd_right sd _
  have hsQ := from_prime_product primes hs (hsdy.trans hy)
  refine Or.inr (Or.inr ⟨r,hrQ,s,hsQ,?_,dvd_mul_right _ _,hsdy⟩)
  intro hrs
  subst s
  have rsq : r*r ∣ ∏ q ∈ Q, q := (mul_dvd_mul_left r sd).trans hy
  exact hr.ne_one (Nat.isUnit_iff.mp (prime_product_squarefree primes r rsq))


private theorem branch_or_depth {k m : ℕ} {Q : Finset ℕ}
    (hk : 38 < k) (hm : Odd m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661} : Finset ℕ))
    (balance : (2^(2^k*m)+1)*8192*(∏ q ∈ Q, (q+1)) =
      2^(2^k*m)*10935*(∏ q ∈ Q, q)) :
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ q+1 ∧ s ∣ q+1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ∣ q+1 ∧ s ∣ r+1) := by
  let a := 2^k*m
  let P := ∏ q ∈ Q, q
  let W := 2^a*10935*P
  have primes : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have noTwo : 2 ∉ Q := fun h => (hQ 2 h).2 (by simp)
  have hOddP : Odd P := odd_product fun q hq => (primes q hq).odd_of_ne_two
    (by rintro rfl; exact noTwo hq)
  have shift_dvd : ∀ q ∈ Q, q+1 ∣ W := by
    intro q hq
    dsimp [W,P,a]
    rw [← balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q+1) hq) _
  obtain ⟨q,qp,qF⟩ := Nat.exists_prime_and_dvd (by
    have := Nat.two_pow_pos (2^k)
    omega : 2^(2^k)+1 ≠ 1)
  obtain ⟨i,qi⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) qp qF
  have ipos : 0 < i := by
    by_contra! iz
    have qi1 : q=1 := by simpa [show i=0 by omega] using qi
    exact qp.ne_one qi1
  have qsub : 2^(k+2) ∣ q-1 := by
    rw [qi, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have qsize : 2^41 < q := by
    have hp : 2^41 ≤ 2^(k+2) := pow_le_pow_right₀ (by decide) (by omega)
    have hi := Nat.mul_le_mul_right (2^(k+2)) ipos
    simp only [Nat.one_mul] at hi
    omega
  have root_dvd : q ∣ 2^a+1 := by
    change q ∣ 2^(2^k*m)+1
    rw [pow_mul]
    exact qF.trans (by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (2^(2^k)) 1)
  have qQ : q ∈ Q := seed_prime_in_support primes qp (by omega) (a := a) (by
    change q ∣ W
    dsimp only [W,P,a]
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left root_dvd _) _)
  have qminus : 4 ∣ q-1 := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ k+2)).trans qsub
  have q2mod : (q+1)%4=2 := by
    have := Nat.mod_eq_zero_of_dvd qminus
    omega
  obtain ⟨b,c,y,hc,hy,qshape⟩ := split_supply (shift_dvd q qQ)
  have hcle : c ≤ 10935 := Nat.le_of_dvd (by decide) hc
  have bone : b=1 := by
    have ble : b≤1 := by
      by_contra! h
      have hd : 4 ∣ q+1 := by
        rw [qshape]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _) _
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    by_contra h
    have bz : b=0 := by omega
    have odd : Odd (q+1) := by
      rw [qshape,bz,pow_zero,one_mul]
      exact ((by decide : Odd 10935).of_dvd_nat hc).mul (hOddP.of_dvd_nat hy)
    have := Nat.odd_iff.mp odd
    omega
  rw [bone,pow_one] at qshape
  rcases classify_product_divisor primes hy with hy1 | ⟨r,hr,hyr⟩ | ⟨r,hr,s,hs,hrs,hdyr,hdys⟩
  · rw [hy1,mul_one] at qshape
    have qsmall := Nat.mul_le_mul_left 2 hcle
    omega
  · rw [hyr] at qshape
    have r_dvd : r ∣ q+1 := by rw [qshape]; exact dvd_mul_left _ _
    obtain ⟨e,d,z,hd,hz,rshape⟩ := split_supply (shift_dvd r hr)
    by_cases hz1 : z=1
    · rw [hz1,mul_one] at rshape
      have dv15 : 2^15 ∣ q-1 := (Nat.pow_dvd_pow 2 (by omega : 15 ≤ k+2)).trans qsub
      have := small_shallow_seed qp.pos dv15 hcle (Nat.le_of_dvd (by decide) hd) qshape rshape
      omega
    · obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd hz1
      have hs := from_prime_product primes sp (sd.trans hz)
      exact Or.inr ⟨q,qp,qF,r,hr,s,hs,r_dvd,by rw [rshape]; exact dvd_mul_of_dvd_right sd _⟩
  · exact Or.inl ⟨q,qp,qF,r,hr,s,hs,hrs,
      by rw [qshape]; exact dvd_mul_of_dvd_right hdyr _,
      by rw [qshape]; exact dvd_mul_of_dvd_right hdys _⟩

def H1 : Prop := ∃ K : ℕ, ∀ (k m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661} : Finset ℕ)) →
    (2^(2^k*m)+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q, q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ q+1 ∧ s ∣ q+1) → k ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ (k m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661} : Finset ℕ)) →
    (2^(2^k*m)+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q, q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ∣ q+1 ∧ s ∣ r+1) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ q+1 ∧ s ∣ q+1) → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro ⟨A, bound_branch⟩ ⟨B, bound_path⟩
  let bound := max 38 (max A B)
  refine ⟨bound, ?_⟩
  intro k m Q levels odd primes balance
  by_cases small : k ≤ 38
  · exact small.trans (le_max_left _ _)
  by_cases branch : (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ q+1 ∧ s ∣ q+1)
  · exact (bound_branch k m Q levels odd primes balance branch).trans
      ((le_max_left A B).trans (le_max_right _ _))
  · have path := (branch_or_depth (lt_of_not_ge small) odd primes balance).resolve_left branch
    exact (bound_path k m Q levels odd primes balance path branch).trans
      ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1
