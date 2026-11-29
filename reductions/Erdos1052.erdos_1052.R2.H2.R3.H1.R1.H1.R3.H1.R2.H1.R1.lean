import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasLehmer

/-!
Bound the prime halves of seeds by following the shift a second time.
The map from a seed p to its prime half q = (1+p)/2 is injective.
The fixed core absorbs at most its number of distinct primes, and
the parent's rounding budget removes all q whose shift has positive cost.
For every remaining q, either its shift has an odd prime factor in the
core or simple support, or q is Mersenne. In the latter case p and q are
both explicit in the prime exponent k, and the seed exponent is 2 mod 4.

The rounding budget comes from the imported reduction. The shift support
argument follows R2.H2.R3.H1.R1.H2.R3.H1.R2 and the quadratic character
calculation follows R2.H2.R3.H1.R1.H2.R1.H1.R2.H1.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2 (seed_budget shift_bound)

private theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x,hx,hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)


private theorem seed_power {p a : ℕ} (h : p ∣ 2 ^ a + 1) : (2 : ZMod p) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  linear_combination hz

private theorem seed_five_exponent {p a : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a + 1)
    (h5 : p % 8 = 5) : a % 4 = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have ne : (1 : ZMod p) ≠ -1 := by
    intro he
    apply nz
    linear_combination he
  have seed := seed_power h
  have nqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p % 2 = 1 by omega, h5]
  have half : (2 : ZMod p) ^ (p / 2) = -1 := by
    have eh := legendreSym.eq_pow p (2 : ℤ)
    rw [nqr] at eh
    exact_mod_cast eh.symm
  have haEven : Even a := by
    by_contra no
    have ho := Nat.not_even_iff_odd.mp no
    have he : Even (p / 2) := Nat.even_iff.mpr (by omega)
    apply ne
    calc
      1 = ((2 : ZMod p) ^ a) ^ (p / 2) := by rw [seed, he.neg_one_pow]
      _ = ((2 : ZMod p) ^ (p / 2)) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = -1 := by rw [half, ho.neg_one_pow]
  have no4 : ¬ 4 ∣ a := by
    rintro ⟨k, hk⟩
    have ho : Odd (p / 4) := Nat.odd_iff.mpr (by omega)
    have hmul : a * (p / 4) = (p - 1) * k := by
      rw [hk, ← show 4 * (p / 4) = p - 1 by omega]
      ring
    apply ne
    calc
      1 = ((2 : ZMod p) ^ (p - 1)) ^ k := by rw [ZMod.pow_card_sub_one_eq_one nz, one_pow]
      _ = ((2 : ZMod p) ^ a) ^ (p / 4) := by rw [← pow_mul, ← pow_mul, hmul]
      _ = -1 := by rw [seed, ho.neg_one_pow]
  have := Nat.even_iff.mp haEven
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1+p)/2
        (p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧
            ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime) ∧
          q ∈ S ∧ ((1+q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
          ∃ k : ℕ, k.Prime ∧ 3 ≤ k ∧ 1+q = 2^k ∧ p+3 = 2^(k+1) ∧ a % 4 = 2)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1+p)/2
        (p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧
            ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime) ∧
          q ∈ S ∧ ((1+q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
          ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ∣ 1+q ∧ (d ∣ c ∨ d ∈ S))).card ≤ K

section

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2.H1 := by
  classical
  intro first second c hc powc
  obtain ⟨m, A, hm, first⟩ := first c hc powc
  obtain ⟨l, B, hl, second⟩ := second c hc powc
  let w (n : ℕ) := (n.primeFactorsList.map (Nat.clog 2)).sum
  have shape (n : ℕ) : w n = (n.primeFactorsList.map (Nat.clog 2)).sum := rfl
  let V := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
  let s := max m l
  refine ⟨s,A+B+c.primeFactors.card+(w c-w V),lt_of_lt_of_le hm (le_max_left _ _),?_⟩
  intro a S b u ha he card upper hp bal
  have f := first a S ha he card upper hp bal
  have g := second a S ha he card upper hp bal
  have hV : V ≠ 0 := prod_ne_zero_iff.mpr (fun z _ => by positivity)
  have fact : (2^a+1)*V*(∏ z ∈ S,(1+z)) = 2^(a+1)*c*(∏ z ∈ S,z) := by
    change (∏ z ∈ (2^a*c).primeFactors, (1+z^(2^a*c).factorization z)) *
      (∏ z ∈ S,(1+z)) = 2*(2^a*c)*(∏ z ∈ S,z) at bal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0<a) hc] at bal
    simpa only [V,pow_succ,mul_comm,mul_left_comm,mul_assoc] using bal
  let cost := S.filter (fun q => Nat.clog 2 q < w (1+q))
  have cb : cost.card ≤ w c-w V := (seed_budget shape hc.pos.ne' hV (fun p h => (hp p h).1) fact).2
  let half (p : ℕ) := (1+p)/2
  let good (t p : ℕ) := p ∣ 2^a+1 ∧ p%12=1 ∧ t*2^(Nat.clog 2 p)<(t+1)*p ∧
    w (1+p)=Nat.clog 2 p ∧ (half p).Prime
  let D := S.filter (good s)
  let X := S.filter (fun p => good m p ∧ half p ∈ S ∧ w (1+half p)=Nat.clog 2 (half p) ∧
    ∃ k : ℕ, k.Prime ∧ 3 ≤ k ∧ 1+half p = 2^k ∧ p+3 = 2^(k+1) ∧ a%4=2)
  let Y := S.filter (fun p => good l p ∧ half p ∈ S ∧ w (1+half p)=Nat.clog 2 (half p) ∧
    ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ∣ 1+half p ∧ (d ∣ c ∨ d ∈ S))
  let E := D.filter (fun p => half p ∈ c.primeFactors ∪ cost)
  change X.card ≤ A at f
  change Y.card ≤ B at g
  change D.card ≤ _
  have halfeq (p : ℕ) (h : p ∈ D) : 2*half p = 1+p := by
    have h12 : p%12=1 := (mem_filter.mp h).2.2.1
    dsimp [half]
    omega
  have inj : E.card ≤ (c.primeFactors ∪ cost).card := by
    apply card_le_card_of_injOn half
    · intro p h
      exact (mem_filter.mp h).2
    · intro x hx y hy eqv
      have ex := halfeq x (mem_filter.mp hx).1
      have ey := halfeq y (mem_filter.mp hy).1
      omega
  have cover : D ⊆ (X ∪ Y) ∪ E := by
    intro p h
    obtain ⟨ps,hd,h12,hn,hw,hq⟩ := mem_filter.mp h
    have eqhalf := halfeq p h
    have hq3 : 3 < half p := by have := (hp p ps).1.two_le; omega
    have whereq := shift_prime_support (fun z hz => (hp z hz).1) bal ps hq (by omega)
      (show half p ∣ 1+p from ⟨2,by omega⟩)
    by_cases exc : half p ∈ c.primeFactors ∪ cost
    · exact mem_union_right _ (mem_filter.mpr ⟨h,exc⟩)
    have qs : half p ∈ S := whereq.resolve_left (fun dv => exc (mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hq,dv,hc.pos.ne'⟩)))
    have free : w (1+half p) = Nat.clog 2 (half p) := by
      apply le_antisymm _ (shift_bound shape _)
      by_contra! pos
      exact exc (mem_union_right _ (mem_filter.mpr ⟨qs,pos⟩))
    have shrink (t : ℕ) (ht : t ≤ s) : good t p := by
      refine ⟨hd,h12,?_,hw,hq⟩
      obtain ⟨d,de⟩ := Nat.exists_eq_add_of_le (Nat.le_pow_clog (by decide : 1<2) p)
      rw [de] at hn ⊢
      nlinarith only [hn,Nat.mul_le_mul_right d ht]
    apply mem_union_left
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (1+half p) with ⟨k,hk⟩ | ⟨d,dp,dd,do'⟩
    · have k3 : 3 ≤ k := by
        by_contra! small
        interval_cases k <;> norm_num at hk <;> omega
      have hmer : mersenne k = half p := by dsimp [mersenne]; omega
      have kp := (show (mersenne k).Prime by rwa [hmer]).of_mersenne
      have q7 := mersenne_mod_eight k3
      rw [hmer] at q7
      have p5 : p%8 = 5 := by omega
      exact mem_union_left _ (mem_filter.mpr ⟨ps,shrink m (le_max_left _ _),qs,free,
        k,kp,k3,hk,by rw [pow_succ]; omega,seed_five_exponent (hp p ps).1 hd p5⟩)
    · have d2 : d ≠ 2 := by obtain ⟨v,hv⟩ := do'; omega
      exact mem_union_right _ (mem_filter.mpr ⟨ps,shrink l (le_max_right _ _),qs,free,
        d,dp,d2,dd,shift_prime_support (fun z hz => (hp z hz).1) bal qs dp d2 dd⟩)
  have h := card_le_card cover
  have hu := card_union_le X Y
  have he' := card_union_le (X ∪ Y) E
  have hu' := card_union_le c.primeFactors cost
  omega

end

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1
