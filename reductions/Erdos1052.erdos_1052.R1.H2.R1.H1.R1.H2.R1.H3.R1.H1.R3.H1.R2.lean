import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
import Mathlib

/-! The one-supplier case has a large prime in the binary seed. -/

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

private def balance (a e : ℕ) (S : Finset ℕ) : Prop :=
  (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ S, p)

private theorem binary_five {a e : ℕ} {S : Finset ℕ} (ha : 0<a) (hae : Even a) (he : Odd e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hbal : balance a e S) :
    a%4=2 ∧ ¬5∣a ∧ 5∣2^a+1 ∧ (2^a+1).factorization 5 = 1 := by
  change (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ S, p) at hbal
  obtain ⟨_,hseed,_,_,_,_,_,hoccupied⟩ := facts hS (hK5 e) hbal
  have h3 : 3∣1+5^e := (by decide : 3 ∣ 1+5).trans
    (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 5)
  have hsource {p : ℕ} (hp : p.Prime) (h2 : p≠2)
      (hd : p ∣ 2^a+1) (hmod : p%3=2) : p=5 := by
    by_contra! h5
    have hm := hseed p hp h2 (by simpa using h5) hd
    exact hoccupied 3 Nat.prime_three (by decide) (by decide) h3 p hm (by omega)
  have hmod : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := hae
    rw [show a=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,hp,hd,hr⟩ := exists_prime_mod3 _ hmod
  have hp2 : p≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hd)
  have hf : 5∣2^a+1 := hsource hp hp2 hd hr ▸ hd
  have ha4 : a%4=2 := by
    by_contra! hh
    obtain ⟨k,hk⟩ : 4∣a := by
      have := Nat.even_iff.mp hae
      omega
    have hm5 : (2:ℕ)^a%5=1 := by rw [hk,pow_mul,Nat.pow_mod]; norm_num
    have hm := Nat.mod_eq_zero_of_dvd hf
    omega
  have hn5 : ¬5∣a := by
    intro h
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10) (e := a) (by omega)
    have hd41 : 41∣2^a+1 := by
      simpa only [add_comm 1] using (by decide : 41∣1+2^10).trans hd
    exact (by decide : (41:ℕ)≠5) (hsource (by decide) (by decide) hd41 (by decide))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let k := a/2
  have hk : a=2*k := by dsimp [k]; omega
  have hOdd : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have hnk : ¬5∣k := fun h => hn5 (hk ▸ dvd_mul_of_dvd_right h _)
  refine ⟨ha4,hn5,hf,?_⟩
  have h := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide : Odd 5)
    (by decide) (by decide) hOdd
  rw [one_pow,padicValNat.eq_zero_of_not_dvd hnk,add_zero] at h
  rw [Nat.factorization_def _ Nat.prime_five,hk,pow_mul]
  simpa using h

private theorem five_budget {a e : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hnot : 5 ∉ S) (hs : (2^a+1).factorization 5=1) (hbal : balance a e S) :
    1 + ∑ p ∈ S, (p+1).factorization 5 = e := by
  have hP0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hQ0 : (∏ p ∈ S, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hf0 : ¬5∣∏ p ∈ S,p := by
    intro hd
    obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp hd
    exact hnot (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hS p hp)).mp hpd) ▸ hp)
  have hzero : (1+5^e).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    by_cases he : e=0
    · simp [he] at h
    · exact (by decide : ¬5∣1) ((Nat.dvd_add_left (dvd_pow_self 5 he)).mp h)
  have h2 : (2^(a+1)).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      (by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow h)
  have h := congrArg (fun n => Nat.factorization n 5) hbal
  change (((2^a+1)*(1+5^e))*(∏ p ∈ S, (p+1))).factorization 5 =
    ((2^(a+1)*5^e)*(∏ p ∈ S, p)).factorization 5 at h
  rw [Nat.factorization_mul (by positivity) hQ0,Nat.factorization_mul (by positivity) hP0,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    hs,hzero,h2,Nat.factorization_pow_self Nat.prime_five,Nat.factorization_eq_zero_of_not_dvd hf0,
    Nat.factorization_prod_apply (fun p _ => by positivity)] at h
  simpa using h

private theorem largest_seed {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hbal : balance a e S)
    {p : ℕ} (hp : p ∈ S) (hm : ∀ q ∈ S, q≤p) :
    p ∣ 2^a+1 ∨ p ∣ 1+5^e := by
  have pd := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  have pd' : p ∣ (2^a+1)*(1+5^e)*(∏ q ∈ S, (q+1)) :=
    hbal.symm ▸ pd.mul_left _
  rcases (hS p hp).1.dvd_mul.mp pd' with h | h
  · exact (hS p hp).1.dvd_mul.mp h
  · obtain ⟨q,hq,hqd⟩ := (Prime.dvd_finsetProd_iff (hS p hp).1.prime _).mp h
    have hpOdd := (hS p hp).1.odd_of_ne_two (hS p hp).2
    have hqOdd := Nat.odd_iff.mp ((hS q hq).1.odd_of_ne_two (hS q hq).2)
    have h2 : 2∣q+1 := by omega
    have hd := (Nat.coprime_two_left.mpr hpOdd).mul_dvd_of_dvd_of_dvd h2 hqd
    have hle := Nat.le_of_dvd (Nat.succ_pos q) hd
    have hmax := hm q hq
    have hp2 := (hS p hp).1.two_le
    omega

/-- In the odd exponent branch, either distinct simple primes pay five, or the
binary seed alone is at least as large as the full power of five up to six. -/
private def simple (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))

private def onlyFive (n : ℕ) : Prop :=
  ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5

private def exponentShape (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 853 ≤ p ∧ p%6=1 ∧ 0<k ∧
    (p=853 → k≤4) ∧ p^k=n.factorization 5

private def manySuppliers (S : Finset ℕ) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ 5∣p+1 ∧ 5∣q+1

private def oneSupplier (S : Finset ℕ) : Prop :=
  ∃ p ∈ S, 5∣p+1 ∧ ∀ q ∈ S, 5∣q+1 → q=p

private def largeBinaryFactor (a e : ℕ) (S : Finset ℕ) : Prop :=
  ∃ r ∈ S, r ∣ 2^a+1 ∧ 5^(e-1) ≤ r+1

/-- The five-adic ledger separates the case of several suppliers from
the case of one large supplier with a large binary seed factor. -/
def H1 : Prop :=
  ∀ a e : ℕ, ∀ S : Finset ℕ, 0<a → Even a → 3≤e → Odd e →
    (∀ p ∈ S, p.Prime ∧ p≠2) → 5∉S → balance a e S →
    a%4=2 ∧ ¬5∣a ∧
    (manySuppliers S ∨ 5^e ≤ 2^a+6 ∧ largeBinaryFactor a e S ∧ oneSupplier S)

/-- The bound when two different simple successors supply five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → onlyFive n →
    exponentShape n → padicValNat 2 n % 4 = 2 → ¬5 ∣ padicValNat 2 n →
    manySuppliers (simple n) → padicValNat 2 n ≤ A

/-- The bound when one simple successor supplies five, with the binary
seed and a prime dividing it constrained by H1. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → onlyFive n →
    exponentShape n → padicValNat 2 n % 4 = 2 → ¬5 ∣ padicValNat 2 n →
    5^(n.factorization 5) ≤ 2^(padicValNat 2 n)+6 →
    largeBinaryFactor (padicValNat 2 n) (n.factorization 5) (simple n) →
    oneSupplier (simple n) → padicValNat 2 n ≤ A

theorem concentrated_supplier : H1 := by
  intro a e S ha hae he heo hS h5 hb
  obtain ⟨ha4,hn5,hseed,hval⟩ := binary_five ha hae heo hS hb
  refine ⟨ha4,hn5,?_⟩
  by_cases multi : ∃ p ∈ S, ∃ q ∈ S, p≠q ∧ 5∣p+1 ∧ 5∣q+1
  · exact Or.inl multi
  right
  have hledger := five_budget (fun p hp => (hS p hp).1) h5 hval hb
  have hex : ∃ p ∈ S, 5∣p+1 := by
    by_contra! h
    have hz : (∑ p ∈ S, (p+1).factorization 5) = 0 :=
      Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
    omega
  obtain ⟨p,hp,hpd⟩ := hex
  have unique : ∀ q ∈ S, 5∣q+1 → q=p := fun q hq hd => by
    by_contra hn
    exact multi ⟨q,hq,p,hp,hn,hd,hpd⟩
  suffices h : 5^e ≤ 2^a+6 ∧ largeBinaryFactor a e S by
    exact ⟨h.1,h.2,p,hp,hpd,unique⟩
  rw [Finset.sum_eq_single p
    (fun q hq hqp => Nat.factorization_eq_zero_of_not_dvd (fun hd => hqp (unique q hq hd)))
    (fun hn => (hn hp).elim)] at hledger
  have hpp : 5^(e-1) ∣ p+1 := by
    have heq : e-1 = (p+1).factorization 5 := by omega
    simpa only [heq] using Nat.ordProj_dvd (p+1) 5
  have hpBig := Nat.le_of_dvd (Nat.succ_pos p) hpp
  let r := S.max' ⟨p,hp⟩
  have hr : r ∈ S := Finset.max'_mem _ _
  have hmax : ∀ q ∈ S, q≤r := fun q hq => Finset.le_max' _ _ hq
  have hpr := hmax p hp
  have hexp : 25 ≤ 5^(e-1) := by
    exact Nat.pow_le_pow_right (by decide : 0<5) (by omega : 2≤e-1)
  have hr6 : 6<r := by omega
  have hRew : (5:ℕ)^e = 5^(e-1)*5 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤e)]
  rcases largest_seed hS hb hr hmax with hbin | hcore
  · have hcop : Nat.Coprime 5 r :=
      ((hS r hr).1.coprime_iff_not_dvd.mpr (fun hd =>
        (by omega : ¬ r≤5) (Nat.le_of_dvd (by decide :0<5) hd))).symm
    have hbound := Nat.le_of_dvd (by positivity : 0<2^a+1)
      (hcop.mul_dvd_of_dvd_of_dvd hseed hbin)
    exact ⟨by omega, r, hr, hbin, by omega⟩
  · have hsix : 6∣1+5^e := (by decide : 6∣1+5).trans
      (by simpa only [one_pow] using heo.nat_add_dvd_pow_add_pow 1 5)
    have hcop : Nat.Coprime 6 r :=
      ((hS r hr).1.coprime_iff_not_dvd.mpr (fun hd =>
        (by omega : ¬ r≤6) (Nat.le_of_dvd (by decide :0<6) hd))).symm
    have hbound := Nat.le_of_dvd (by positivity : 0<1+5^e)
      (hcop.mul_dvd_of_dvd_of_dvd hsix hcore)
    omega


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3.H1 := by
  intro split several single
  obtain ⟨A,hA⟩ := several
  obtain ⟨B,hB⟩ := single
  refine ⟨max A B, ?_⟩
  intro n hn hf he hEven _
  by_cases ha : padicValNat 2 n = 0
  · rw [ha]
    exact Nat.zero_le _
  have shape : exponentShape n := he
  obtain ⟨p,k,hp,hp853,hmod,hk,_,hEq⟩ := he
  have hp_le : p ≤ p^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1≤k)
  have hlarge : 3 ≤ n.factorization 5 := by omega
  have hodd : Odd (n.factorization 5) := by
    rw [←hEq]
    exact (Nat.odd_iff.mpr (by omega : p%2=1)).pow
  obtain ⟨hS,h5,hbal⟩ := setup hn hf
  obtain ⟨ha4,hn5,hs⟩ := split (padicValNat 2 n) (n.factorization 5) (simple n)
    (Nat.pos_of_ne_zero ha) hEven hlarge hodd hS h5 hbal
  rcases hs with hMany | ⟨hLarge,hRoot,hOne⟩
  · exact (hA n hn hf shape ha4 hn5 hMany).trans (le_max_left _ _)
  · exact (hB n hn hf shape ha4 hn5 hLarge hRoot hOne).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2
