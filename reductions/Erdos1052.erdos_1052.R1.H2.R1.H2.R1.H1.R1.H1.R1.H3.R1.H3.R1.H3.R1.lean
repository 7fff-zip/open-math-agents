import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.NumberTheory.Multiplicity

/-!
For the least repeated odd prime z, the odd part of the primitive power
z^(2^b)+1 has a nonzero binary digit within a bounded distance of b.
Thus a prime q dividing it has b+1 ≤ v₂(q-1) ≤ b+16 even for unbounded b.
A repeated q gives a second, strictly larger repeated prime. A simple q
has a unique source in the unitary-divisor product and an odd descending
factor in its own numerator. The uniform bound on v₂(n) in those two
cases remains to be proved.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Extract the two-adic part of the even neighbor of an odd z.
private theorem initial_shape {z : ℕ} (hz : Odd z) (lo : 3 ≤ z) (hi : z < 250100) :
    ∃ j c : ℕ, j ≤ 15 ∧ Odd c ∧ z^2 = 1 + 2^(j+3)*c := by
  have factor {k : ℕ} (hk : 0 < k) (hsmall : k < 65536) :
      ∃ j u : ℕ, j ≤ 15 ∧ Odd u ∧ k = 2^j*u := by
    obtain ⟨j,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    refine ⟨j,u,?_,hu,he⟩
    by_contra! h
    have hpow : (2:ℕ)^16 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    have hle := Nat.le_of_dvd hk (show 2^j ∣ k from ⟨u,he⟩)
    norm_num at hpow
    omega
  obtain ⟨v,hv⟩ := hz
  by_cases h : z % 4 = 1
  · let k := z/4
    have eq : z = 4*k+1 := by dsimp [k]; omega
    obtain ⟨j,u,hj,hu,he⟩ := factor (k:=k) (by omega) (by omega)
    refine ⟨j,u*(2*k+1),hj,hu.mul ⟨k,rfl⟩,?_⟩
    calc
      z^2 = 1+8*k*(2*k+1) := by rw [eq]; ring
      _ = _ := by rw [he,pow_add]; ring
  · let k := (z+1)/4
    have eq : z+1 = 4*k := by dsimp [k]; omega
    obtain ⟨j,u,hj,hu,he⟩ := factor (k:=k) (by omega) (by omega)
    let w := k-1
    have hw : k = w+1 := by dsimp [w]; omega
    have ez : z = 4*w+3 := by omega
    refine ⟨j,u*(2*w+1),hj,hu.mul ⟨w,rfl⟩,?_⟩
    calc
      z^2 = 1+8*k*(2*w+1) := by rw [ez,hw]; ring
      _ = _ := by rw [he,pow_add]; ring

private theorem lift_shape {z j c₀ : ℕ} (hc₀ : Odd c₀)
    (hz : z^2 = 1+2^(j+3)*c₀) (t : ℕ) :
    ∃ c : ℕ, Odd c ∧ z ^ (2 ^ (t+1)) = 1 + 2 ^ (t+j+3) * c := by
  induction t with
  | zero => exact ⟨c₀,hc₀,by simpa using hz⟩
  | succ t ih =>
    obtain ⟨c,hc,eq⟩ := ih
    refine ⟨c * (1 + 2^(t+j+2)*c), hc.mul ?_, ?_⟩
    · refine ⟨2^(t+j+1)*c, ?_⟩
      rw [show t+j+2 = (t+j+1)+1 by omega, pow_succ]; ring
    · rw [show t.succ+1 = (t+1)+1 by omega, pow_succ, pow_mul, eq,
          show t.succ+j+3 = (t+j+3)+1 by omega, pow_succ,
          show t+j+3 = (t+j+2)+1 by omega, pow_succ]; ring

-- A nontrivial residue of a product must occur in some prime factor.
private theorem prime_witness {m L : ℕ} (hm : m ≠ 0) (h : ¬ 1 ≡ m [MOD L]) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬ 1 ≡ q [MOD L] := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => exact False.elim (h Nat.ModEq.rfl)
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b ha hb =>
    by_cases h₁ : 1 ≡ a [MOD L]
    · have h₂ : ¬ 1 ≡ b [MOD L] := fun e => h (by simpa using h₁.mul e)
      obtain ⟨q,hq,hd,hbad⟩ := hb (right_ne_zero_of_mul hm) h₂
      exact ⟨q,hq,hd.trans (dvd_mul_left _ _),hbad⟩
    · obtain ⟨q,hq,hd,hbad⟩ := ha (left_ne_zero_of_mul hm) h₁
      exact ⟨q,hq,hd.trans (dvd_mul_right _ _),hbad⟩

private theorem order_bound {z k q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ z^(2^k)+1) : 2^(k+1) ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hneg : (z : ZMod q)^(2^k) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hz : ((2:ℕ) : ZMod q) = 0 := by
      norm_num
      linear_combination -he
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have ho : orderOf (z : ZMod q) = 2^(k+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=k) (hneg ▸ hne) (by rw [pow_succ,pow_mul,hneg]; norm_num)
  have hnon : (z : ZMod q) ≠ 0 := by
    intro he
    rw [he,zero_pow (by positivity)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hnon

/-- For every allowed z and exact dyadic valuation t+1 of the exponent,
some prime divisor lies in a uniform window of two-adic valuations.
If the exponent a has enough factors of two, this prime cannot divide 2^a+1. -/
theorem prime_window {z t : ℕ} (hz : Odd z) (lo : 3 ≤ z) (hi : z < 250100) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ z^(2^(t+1))+1 ∧ (∀ u : ℕ, Odd u → q ∣ z^(2^(t+1)*u)+1) ∧
      2^(t+2) ∣ q-1 ∧ ¬ 2^(t+18) ∣ q-1 ∧ (∀ a : ℕ, 2^(t+17) ∣ a → ¬ q ∣ 2^a+1) := by
  obtain ⟨j,c₀,hj,hc₀,hbase⟩ := initial_shape hz lo hi
  obtain ⟨c,hc,eq⟩ := lift_shape hc₀ hbase t
  let D := 2^(t+j+2)
  let M := 1+D*c
  have hD : 0 < D := by dsimp [D]; positivity
  have split : z^(2^(t+1))+1 = 2*M := by
    rw [eq, show t+j+3 = (t+j+2)+1 by omega, pow_succ]; dsimp [M,D]; ring
  have oddM : Odd M := by
    refine ⟨2^(t+j+1)*c, ?_⟩
    dsimp [M,D]; rw [show t+j+2 = (t+j+1)+1 by omega,pow_succ]; ring
  have hres : ¬ 1 ≡ M [MOD D*2] := by
    intro h
    have hd := (Nat.modEq_iff_dvd' (show 1 ≤ M by dsimp [M]; omega)).mp h
    have hh : D*2 ∣ D*c := by simpa [M] using hd
    have he := (Nat.mul_dvd_mul_iff_left hD).mp hh
    obtain ⟨w,hw⟩ := hc
    omega
  obtain ⟨q,hq,hd,hfail⟩ := prime_witness (by dsimp [M]; omega) hres
  have h2 : q ≠ 2 := by rintro rfl; obtain ⟨w,hw⟩ := oddM; omega
  have hqz : q ∣ z^(2^(t+1))+1 := split ▸ hd.trans (dvd_mul_left _ _)
  have hext (u : ℕ) (hu : Odd u) : z^(2^(t+1))+1 ∣ z^(2^(t+1)*u)+1 := by
    simpa only [pow_mul,one_pow] using hu.nat_add_dvd_pow_add_pow (z^(2^(t+1))) 1
  have hnxt : ¬ 2^(t+j+3) ∣ q-1 := by
    intro hh
    apply hfail
    apply (Nat.modEq_iff_dvd' hq.pos).mpr
    simpa only [D, show t+j+3 = (t+j+2)+1 by omega, pow_succ] using hh
  have hcap : ¬ 2^(t+18) ∣ q-1 := fun h => hnxt ((pow_dvd_pow 2 (by omega : t+j+3 ≤ t+18)).trans h)
  refine ⟨q,hq,h2,hqz,(fun u hu => hqz.trans (hext u hu)),order_bound hq h2 hqz,hcap,?_⟩
  intro a ha hqa
  obtain ⟨v,hv⟩ := ha
  have ext : q ∣ (2^v)^(2^(t+17))+1 := by
    rw [← pow_mul, Nat.mul_comm v, ← hv]
    exact hqa
  exact hcap (order_bound hq h2 ext)

private theorem simple_odd_part {x u q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hu : Odd u)
    (hbase : q ∣ x+1) (hsingle : ¬ q^2 ∣ x^u+1) : ¬ q ∣ u := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hx : ¬ q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hbase)
  have eq := padicValNat.pow_add_pow (hq.odd_of_ne_two h2) hbase hx hu
  rw [one_pow] at eq
  intro hqu
  have hb : q^1 ∣ x+1 := by simpa using hbase
  have hd : q^1 ∣ u := by simpa using hqu
  have h₁ := (padicValNat_dvd_iff_le (by omega : x+1 ≠ 0)).mp hb
  have h₂ := (padicValNat_dvd_iff_le hu.pos.ne').mp hd
  apply hsingle
  exact (padicValNat_dvd_iff_le (by omega : x^u+1 ≠ 0)).mpr (by omega)


def H1 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → 
    ∀ t u q : ℕ, 7 ≤ t → Odd u → n.factorization z = 2^(t+1)*u →
    q.Prime → z < q → 7681 ≤ q → q ∣ z^(2^(t+1))+1 → q ∣ n →
    2^(t+2) ∣ q-1 → ¬ 2^(t+18) ∣ q-1 →
    (2^(t+17) ∣ padicValNat 2 n → ¬ q ∣ 2^padicValNat 2 n+1) →
    padicValNat q (z^(2^(t+1))+1) + padicValNat q u + padicValNat q (2^padicValNat 2 n+1)
      ≤ n.factorization q → q ∈ S → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → 
    ∀ t u q : ℕ, 7 ≤ t → Odd u → n.factorization z = 2^(t+1)*u →
    q.Prime → z < q → 7681 ≤ q → q ∣ z^(2^(t+1))+1 → q ∣ n →
    2^(t+2) ∣ q-1 → ¬ 2^(t+18) ∣ q-1 →
    n.factorization q = 1 → ¬ q ∣ u → ¬ q^2 ∣ z^n.factorization z+1 →
    (∀ p ∈ n.primeFactors, p ≠ z → ¬ q ∣ p^n.factorization p+1) →
    (q+1)/2 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r < q ∧ r ∣ (q+1)/2) →
    padicValNat 2 n ≤ A

private theorem component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p^n.factorization p+1 ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.add_comm (p^_) 1]
  exact Finset.dvd_prod_of_mem _ hp

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro first second z
  obtain ⟨A,hA⟩ := first z
  obtain ⟨B,hB⟩ := second z
  refine ⟨max A B, ?_⟩
  intro n hzp hlo hhi hn hns S hS hadm hprod h4 h3 h5 h7 h19 hext h16 hmod
    h31 hsmall h223 h991 h1783 h48 hth hc h128 hcard hz hmin h256 hlocal
  have zsq := ((hS z).mp hz).2.2
  have zdiv := (dvd_pow_self z (by decide : 2 ≠ 0)).trans zsq
  have zm := Nat.mem_primeFactors.mpr ⟨hzp,zdiv,hn.2.ne'⟩
  have epos := hzp.factorization_pos_of_dvd hn.2.ne' zdiv
  obtain ⟨w,hw⟩ := h256
  obtain ⟨k,u,hu,hk⟩ := Nat.exists_eq_two_pow_mul_odd (show w ≠ 0 by intro hw0; rw [hw,hw0,mul_zero] at epos; exact (Nat.lt_irrefl 0) epos)
  let t := k+7
  have ht : 7 ≤ t := by exact Nat.le_add_left 7 k
  have he : n.factorization z = 2^(t+1)*u := by
    rw [hw,hk,show t+1=k+8 by rfl,pow_add]; ring
  obtain ⟨q,hq,h2,hbase,hall,hlow,hcap,hsep⟩ :=
    prime_window (t:=t) (hzp.odd_of_ne_two (by clear * - hlo; omega)) ((by decide : 3 ≤ 2622).trans hlo) hhi
  have hfull := hall u hu
  rw [← he] at hfull
  obtain ⟨hzq,hqlo,_⟩ := hlocal q hq h2 hfull
  have strict : z < q := by
    apply lt_of_le_of_ne hzq
    intro h
    have qz : q ∣ z := h ▸ dvd_refl _
    have bad := (Nat.dvd_add_right (qz.trans (dvd_pow_self z epos.ne'))).mp hfull
    exact hq.not_dvd_one bad
  have cop := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  have qdiv : q ∣ n := cop.dvd_of_dvd_mul_left (hfull.trans (component hn zm))
  have qm := Nat.mem_primeFactors.mpr ⟨hq,qdiv,hn.2.ne'⟩
  by_cases hit : q ∈ S
  · let _ : Fact q.Prime := ⟨hq⟩
    have htwo := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from (by decide : 1 ≤ 48).trans h48),hn.2.ne'⟩
    have sub : ({z,2} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · exact h ▸ zm
      · exact (Finset.mem_singleton.mp h) ▸ htwo
    have hpairs := Finset.prod_dvd_prod_of_subset ({z,2} : Finset ℕ) n.primeFactors
      (fun p : ℕ => 1+p^n.factorization p) sub
    rw [Finset.prod_pair (show z ≠ 2 by clear * - hlo; omega), OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
        Nat.factorization_def n Nat.prime_two, he, pow_mul] at hpairs
    let X := z^(2^(t+1))
    have combined : (X^u+1)*(2^(padicValNat 2 n)+1) ∣ 2*n := by
      simpa only [X,Nat.add_comm 1] using hpairs
    have bound := (padicValNat_dvd_iff_le (show 2*n ≠ 0 by exact Nat.mul_ne_zero (by decide) hn.2.ne')).mp
      ((pow_padicValNat_dvd (p:=q)).trans combined)
    have hx : ¬ q ∣ X := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hbase)
    have hlte := padicValNat.pow_add_pow (hq.odd_of_ne_two h2) hbase hx hu
    rw [one_pow] at hlte
    have hnot : ¬ q ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    rw [padicValNat.mul (by positivity) (by positivity), hlte,
        padicValNat.mul (by decide) hn.2.ne', padicValNat.eq_zero_of_not_dvd hnot, zero_add,
        ← Nat.factorization_def n hq] at bound
    exact (hA n hzp hlo hhi hn hns S hS hadm hprod h4 h3 h5 h7 h19 hext h16
      hmod h31 hsmall h223 h991 h1783 h48 hth hc h128 hcard hz hmin ⟨w,hw⟩ hlocal
      t u q ht hu he hq strict hqlo hbase qdiv hlow hcap (hsep _) bound hit).trans (le_max_left ..)
  · have nsq : ¬ q^2 ∣ n := fun h => hit ((hS q).mpr ⟨hq,h2,h⟩)
    have once : n.factorization q = 1 := by
      have hpos := hq.factorization_pos_of_dvd hn.2.ne' qdiv
      have hlt : ¬ 2 ≤ n.factorization q :=
        fun h => nsq ((hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
      clear * - hpos hlt
      omega
    have single : ¬ q^2 ∣ z^n.factorization z+1 :=
      fun h => nsq ((cop.pow_left 2).dvd_of_dvd_mul_left (h.trans (component hn zm)))
    have qu : ¬ q ∣ u := simple_odd_part hq h2 hu hbase (by simpa only [he,pow_mul] using single)
    have uniqueSource (p : ℕ) (hp : p ∈ n.primeFactors) (hpz : p ≠ z) :
        ¬ q ∣ p^n.factorization p+1 := by
      intro hd
      have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact h ▸ zm
        · exact (Finset.mem_singleton.mp h) ▸ hp
      have hpairs := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
        (fun x : ℕ => 1+x^n.factorization x) sub
      rw [Finset.prod_pair hpz.symm, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hpairs
      apply nsq
      apply (cop.pow_left 2).dvd_of_dvd_mul_left
      apply Dvd.dvd.trans _ hpairs
      rw [pow_two]
      exact mul_dvd_mul (by simpa [Nat.add_comm] using hfull) (by simpa [Nat.add_comm] using hd)
    have out := component hn qm
    rw [once,pow_one] at out
    obtain ⟨s,hs⟩ := (pow_dvd_pow 2 (by exact Nat.le_add_left 2 t : 2 ≤ t+2)).trans hlow
    change q-1 = 4*s at hs
    have half : q+1 = 2*((q+1)/2) := by clear * - hs hqlo; omega
    have halfdiv : (q+1)/2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (half ▸ out)
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show (q+1)/2 ≠ 1 by clear * - hqlo; omega)
    have hr2 : r ≠ 2 := by rintro rfl; clear * - hs hrd hqlo; omega
    have hrlt : r < q := lt_of_le_of_lt (Nat.le_of_dvd (by clear * - hqlo; omega) hrd) (by clear * - hqlo; omega)
    exact (hB n hzp hlo hhi hn hns S hS hadm hprod h4 h3 h5 h7 h19 hext h16
      hmod h31 hsmall h223 h991 h1783 h48 hth hc h128 hcard hz hmin ⟨w,hw⟩ hlocal
      t u q ht hu he hq strict hqlo hbase qdiv hlow hcap once qu single uniqueSource
      halfdiv ⟨r,hr,hr2,hrlt,hrd⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
