import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! In either remaining five-prime configuration, a path-weight estimate without
thirteen forces thirteen to divide the unitary perfect number. The induced
shift collision at seven forces the exponent at seventeen to be a multiple
of 256. The other repeated exponents, apart from eleven, are multiples of four.

The arbitrary-support forest and abundance lemmas below are the two
standalone lemmas from the merged three-repeat proof in PR 64676.
The prime divisors of the binary exponent and its seed were also
identified independently on the team board. -/
-- uses note #335776
-- uses note #337489

namespace FiveRepeatForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem forest {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (nf : ¬5∣n) (simple : ∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2)
    (allowed : ℕ → Prop)
    (allowed_of : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → allowed p)
    (w : ℕ→ℚ)
    (start : ∀ p : ℕ, p.Prime → 7≤p → p%6=1 → p%5≠4 → allowed p → 1+1/(p:ℚ)≤w p)
    (step : ∀ c p : ℕ, c.Prime → 7≤c → c%6=1 → c%5≠4 →
      p.Prime → 7≤p → p%6=1 → p%5≠4 → c∣p+1 → allowed c → allowed p → (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun p => p∉insert 3 S) ∧ (∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S ∧ allowed p ∧
        ∀ q, q.Prime → q∣p+1 → q=2 ∨ q∈S) ∧
      (∏ p∈(n.primeFactors.erase 2).filter (fun p => p ∉ (insert 3 S)), (1+1/(p:ℚ))) ≤
        ∏ p∈L,w p := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter fun p => p∉N
  have simp_exp : ∀ q∈n.primeFactors, q≠2 → q∉N → n.factorization q=1 := by
    intro q hq hq2 hout
    have pos := fact_pos hq
    by_contra he
    have pp := Nat.prime_of_mem_primeFactors hq
    have mem := (squares q).mpr ⟨pp,hq2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem mem)
  have hP (p) (hp : p∈P) : p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := simple p hm h2 pe
    have h3 : p≠3 := by intro h; subst p; exact ho (by simp [N])
    have hmod : p%3≠0 := by
      intro heq
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero heq)).symm
    have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p%5≠4 := by
      intro m
      apply nf
      apply Erdos1052H2R3.factor_dvd_n (d:=1) hn pp pn (by decide : Nat.Prime 5) (by decide)
      · simp [pe]
      · rw [pow_one,Nat.dvd_iff_mod_eq_zero]; omega
    exact ⟨pp,by omega,by omega,pf,fun h => ho (Finset.mem_insert_of_mem h)⟩
  have ap {p : ℕ} (hp : p∈P) : allowed p := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨ntwo,hm⟩ := Finset.mem_erase.mp he
    exact allowed_of p hm ntwo (fun h => ho (by simp [N,h])) (fun h => ho (Finset.mem_insert_of_mem h))
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v∈(n.primeFactors.erase 2).filter (fun v => v∈N), v^n.factorization v) → c∈N := by
    intro c hc hd
    obtain ⟨v,hv,hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv',hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  obtain ⟨g,hg⟩ := exists_child N
  let L := P.filter fun q => g q∉P
  have ge {p} (hp:p∈P) (hn1:g p≠1) : g p∈P := by
    obtain ⟨hgp,hg2,hgN⟩ := (hg p).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN p hp (hg p).1
  have pbound := path_bound g w _ P rfl (fun p hp => by have := (hP p hp).2.1; omega) (by
    intro p hp hp'
    have cp := (hP _ hp').1
    have pp := (hP _ hp).1
    have le := two_mul_le cp (hprime _ hp').2 pp (hprime _ hp).2 (hg p).1
    have := cp.two_le
    omega) (by
    intro p hp q hq hgP eq
    have cprime := (hP _ hgP).1
    have hn1 := cprime.ne_one
    obtain ⟨_,h2,hN⟩ := (hg p).2.2.1 hn1
    exact hf.2.2.1 _ cprime h2 hN p hp q hq (hg p).1 (eq.symm ▸ (hg q).1)) (by
    intro p hp
    obtain ⟨pp,big,modd,modf,_⟩ := hP p hp
    exact start p pp big modd modf (ap hp)) (by
    intro p hp hgp
    obtain ⟨cp,cb,cm,cf,_⟩ := hP _ hgp
    obtain ⟨pp,pb,pm,pf,_⟩ := hP _ hp
    exact step _ p cp cb cm cf pp pb pm pf (hg p).1 (ap hgp) (ap hp))
  refine ⟨L,Finset.filter_subset _ _,?_,pbound⟩
  intro p hp
  obtain ⟨hpP,hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨pp,big,modd,modf,outsideS⟩ := hP p hpP
  have hg1 : g p=1 := by by_contra he; exact hnot (ge hpP he)
  refine ⟨pp,big,modd,modf,outsideS,ap hpP,?_⟩
  intro d dp dvd
  by_cases d2 : d=2
  · exact Or.inl d2
  · have H := (hg p).2.1 hg1 d dp d2 dvd
    have hd3 : d≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd dvd; omega
    simpa [N,hd3,d2] using H

end FiveRepeatForest

/- Unitary abundance and shared root-shift budgets for any repeated-prime set. -/

namespace FiveRepeatForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem general_abundance {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (hb : 1≤b) (ha : b≤padicValNat 2 n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (E : ℕ → ℕ) (hE : ∀ q∈S,E q≤n.factorization q) :
    2 ≤ (1+(1:ℚ)/2^b)*(4/3)*(∏ q∈S,(1+1/(q:ℚ)^E q))*
      ∏ p∈(n.primeFactors.erase 2).filter (fun p => p∉insert 3 S), (1+1/(p:ℚ)) := by
  classical
  let a := padicValNat 2 n
  let T := (n.primeFactors.erase 2).erase 3
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S)
  let f := fun p : ℕ => (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p
  have st : S⊆T := by
    intro q hq
    obtain ⟨qp,ntwo,dd⟩ := (squares q).mp hq
    have n3 : q≠3 := by
      rintro rfl
      have := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp dd
      omega
    exact mem_erase.mpr ⟨n3,mem_erase.mpr ⟨ntwo,Nat.mem_primeFactors.mpr
      ⟨qp,dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,hn.2.ne'⟩⟩⟩
  have fs : T.filter (fun q => q∈S)=S := by ext q; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => st h)
  have fp : T.filter (fun q => q∉S)=P := by ext q; simp [T,P,and_left_comm,and_assoc,and_comm]
  have ff {q : ℕ} (qp : 1<q) : f q=1+1/(q:ℚ)^n.factorization q := by
    have pq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    dsimp [f]
    field_simp <;> ring
  have same {p} (hp : p∈P) : f p=1+1/(p:ℚ) := by
    obtain ⟨he,hout⟩ := mem_filter.mp hp
    obtain ⟨h2,hm⟩ := mem_erase.mp he
    have pp := Nat.prime_of_mem_primeFactors hm
    have e : n.factorization p=1 := by
      have pos := fact_pos hm
      by_contra hh
      exact hout (mem_insert_of_mem ((squares p).mpr
        ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
    rw [ff pp.one_lt,e,pow_one]
  have sb {q} (hq : q∈S) : f q≤1+1/(q:ℚ)^E q := by
    have qp := ((squares q).mp hq).1
    have g : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
    rw [ff qp.one_lt]
    gcongr
    exact hE q hq
  have split := Finset.prod_filter_mul_prod_filter_not T (fun q => q∈S) f
  rw [fs,fp,Finset.prod_congr (s₂:=P) rfl (fun p hp => same hp)] at split
  have exactProd : 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈T,f p) := by
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈(n.primeFactors.erase 2).erase 3,
      ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p))
    rw [Erdos1052H2R3.weight_R_eq hn h3]
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(3*2^(a-1)/(1+2^a))
    have aa : a=(a-1)+1 := by dsimp [a]; omega
    have pwr : (2:ℚ)^a = 2*(2:ℚ)^(a-1) := by nth_rw 1 [aa]; rw [pow_succ,mul_comm]
    rw [pwr]
    have pos : (0:ℚ)<2^(a-1) := by positivity
    field_simp <;> ring
  have bin : 1+(1:ℚ)/2^a ≤ 1+1/2^b := by have ba : b≤a := ha; gcongr <;> norm_num
  have rp : (∏ p∈S,f p)≤∏ p∈S,(1+1/(p:ℚ)^E p) :=
    prod_le_prod (fun _ _ => by dsimp [f]; positivity) (fun _ h => sb h)
  have pp : 0≤∏ p∈P,(1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have rr : 0≤∏ p∈S,f p := prod_nonneg fun _ _ => by dsimp [f]; positivity
  calc
    2 = _ := exactProd
    _ = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈S,f p)*(∏ p∈P,(1+1/(p:ℚ))) := by rw [←split]; ring
    _ ≤ _ := by gcongr

end FiveRepeatForest


namespace FiveRepeatSeed

private theorem exponent_residue {q e t k m : ℕ} (h : q ∣ 2 ^ e + 1)
    (period : (2 : ZMod q) ^ t = 1) (ht : 0 < t) (hk : k ∣ t)
    (table : ∀ i : Fin t, (2 : ZMod q) ^ i.val = -1 → i.val % k = m) : e % k = m := by
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ e + 1) q).mpr h
  push_cast at hz
  have hp : (2 : ZMod q) ^ e = (2 : ZMod q) ^ (e % t) := calc
    _ = (2 : ZMod q) ^ (e % t + t * (e / t)) := congrArg _ (Nat.mod_add_div e t).symm
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [hp] at hz
  simpa [Nat.mod_mod_of_dvd e hk] using
    table ⟨e % t, Nat.mod_lt _ ht⟩ (by linear_combination hz)

/-- In these candidate sets, a seed exponent coprime to six can hit only 11,
and reaching 11 requires a multiple of five. -/
theorem seed_candidate {q e : ℕ} (hq : q ∈ ({11,17,19,41,53,79} : Finset ℕ))
    (hodd : e % 2 = 1) (hthree : e % 3 ≠ 0) (hd : q ∣ 2 ^ e + 1) :
    q = 11 ∧ 5 ∣ e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, Nat.dvd_of_mod_eq_zero ?_⟩
    exact exponent_residue (t := 10) hd (by decide) (by decide) (by decide) (by decide +kernel)
  · have := exponent_residue (t := 8) (k := 2) (m := 0) hd (by decide) (by decide)
      (by decide) (by decide +kernel)
    omega
  · have := exponent_residue (t := 18) (k := 3) (m := 0) hd (by decide) (by decide)
      (by decide) (by decide +kernel)
    omega
  · have := exponent_residue (t := 20) (k := 2) (m := 0) hd (by decide) (by decide)
      (by decide) (by decide +kernel)
    omega
  · have := exponent_residue (t := 52) (k := 2) (m := 0) hd (by decide) (by decide)
      (by decide) (by decide +kernel)
    omega
  · have := exponent_residue (t := 39) (k := 1) (m := 2) hd (by decide) (by decide)
      (by decide) (by decide +kernel)
    omega

private theorem product_residue (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p % 3 = 1) : m % 3 = 1 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p m pp ih =>
    have hp := h p pp (dvd_mul_right _ _)
    have hk := ih (right_ne_zero_of_mul hm)
      (fun q hq hd => h q hq (hd.trans (dvd_mul_left _ _)))
    rw [Nat.mul_mod, hp, hk]

/-- For either exact five-prime candidate, every prime factor of the binary
exponent is 1 modulo 3 and none of the repeated primes divides its seed.
The finite obstruction 251 replaces the general prime-power witness theorem. -/
theorem prime_factors_and_seed {n a : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (seed : 2 ^ a + 1 ∣ 2 * n)
    (squares : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (candidates : S = {11,17,19,41,79} ∨ S = {11,17,19,53,79})
    (ha : a % 6 = 1)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (witness : ∀ d : ℕ, d.Prime → d ∣ a → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) :
    (∀ d, d.Prime → d ∣ a → d % 3 = 1) ∧ (∀ r ∈ S, ¬r ∣ 2 ^ a + 1) := by
  have sub : S ⊆ ({11,17,19,41,53,79} : Finset ℕ) := by
    rcases candidates with rfl | rfl <;> decide
  have onlyFive (d : ℕ) (dp : d.Prime) (da : d ∣ a) (dm : d % 3 = 2) : d = 5 := by
    obtain ⟨r, hr, _, hdiv⟩ := witness d dp da dm
    have hodd := Nat.odd_iff.mp (dp.odd_of_ne_two (by rintro rfl; omega))
    have h5 := (seed_candidate (sub hr) hodd (by omega) hdiv).2
    exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) dp).mp h5).symm
  have no25 : ¬25 ∣ a := by
    rintro ⟨k, hk⟩
    have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsmall : 2 ^ 25 + 1 ∣ 2 ^ a + 1 := by
      rw [hk, pow_mul]
      simpa only [one_pow] using hkodd.nat_add_dvd_pow_add_pow (2 ^ 25) 1
    have h251 := (show 251 ∣ 2 ^ 25 + 1 by decide).trans (hsmall.trans seed)
    have pp : Nat.Prime 251 := by norm_num
    have hpn := (pp.dvd_mul.mp h251).resolve_left (by decide)
    have hp := Nat.mem_primeFactors.mpr ⟨pp, hpn, hn⟩
    have hpos := pp.factorization_pos_of_dvd hn hpn
    have hne : n.factorization 251 ≠ 1 := fun h => simple 251 hp (by decide) h (by decide)
    have hs := (squares 251).mpr ⟨pp, by decide, (pp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
    exact (by decide : 251 ∉ ({11,17,19,41,53,79} : Finset ℕ)) (sub hs)
  have no5 : ¬5 ∣ a := by
    rintro ⟨k, hk⟩
    have hka : k ∣ a := ⟨5, by omega⟩
    have hm : k % 3 = 2 := by omega
    have hk5 : ¬5 ∣ k := by
      rintro ⟨c, hc⟩
      exact no25 ⟨c, by omega⟩
    have h1 := product_residue k (by omega) (fun p pp hd => by
      have hda := hd.trans hka
      by_contra h
      have h3 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.dvd_of_mod_eq_zero h0).trans hda
        omega
      exact hk5 ((onlyFive p pp hda (by omega)) ▸ hd))
    omega
  constructor
  · intro p pp hd
    by_contra h
    have h3 : p % 3 ≠ 0 := fun h0 => by
      have := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    exact no5 ((onlyFive p pp hd (by omega)) ▸ hd)
  · intro r hr hd
    exact no5 (seed_candidate (sub hr) (by omega) (by omega) hd).2

end FiveRepeatSeed

namespace FiveRepeatSources

private theorem forbidden_odd_multiple {p d e k : ℕ}
    (h5 : ¬5 ∣ 1 + p ^ e) (hd : 5 ∣ 1 + p ^ d) (he : e = d * (2 * k + 1)) : False := by
  apply h5
  apply hd.trans
  rw [he, pow_mul]
  simpa using (Odd.nat_add_dvd_pow_add_pow 1 (p ^ d) (show Odd (2 * k + 1) from ⟨k, rfl⟩))

/-- The no-five balance and the residue-three assumption determine the parity
of every repeated prime and force an extra factor two in the exponents of 17 and 53. -/
theorem core_exponents {n : ℕ} {S : Finset ℕ}
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (squares : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (candidates : S = {11,17,19,41,79} ∨ S = {11,17,19,53,79}) (noFive : ¬5 ∣ n)
    (residue : ∀ p ∈ S, p % 3 = 2 → n.factorization p % 2 = 0) :
    (∀ p ∈ S, n.factorization p % 2 = 0) ∧
    (∀ p ∈ S, p ∈ ({17,53} : Finset ℕ) → n.factorization p % 4 = 0) := by
  have hn : n ≠ 0 := by rintro rfl; exact noFive (dvd_zero _)
  have hf (p : ℕ) (hp : p ∈ S) : ¬5 ∣ 1 + p ^ n.factorization p := by
    obtain ⟨pp, _, hdiv⟩ := (squares p).mp hp
    have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
    have hp' := Nat.mem_primeFactors.mpr ⟨pp, hpn, hn⟩
    intro hd
    have h := hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp')
    rw [balance] at h
    exact noFive (((by decide : Nat.Prime 5).dvd_mul.mp h).resolve_left (by decide))
  have sub : S ⊆ ({11,17,19,41,53,79} : Finset ℕ) := by
    rcases candidates with rfl | rfl <;> decide
  have he (p : ℕ) (hp : p ∈ S) : n.factorization p % 2 = 0 := by
    by_cases h3 : p % 3 = 2
    · exact residue p hp h3
    have table : ∀ q ∈ ({11,17,19,41,53,79} : Finset ℕ), q % 3 ≠ 2 → 5 ∣ 1 + q := by
      decide
    by_contra h
    apply forbidden_odd_multiple (d := 1) (k := n.factorization p / 2) (hf p hp)
    · simpa using table p (sub hp) h3
    · omega
  refine ⟨he, ?_⟩
  intro p hp hm
  have table : ∀ q ∈ ({17,53} : Finset ℕ), 5 ∣ 1 + q ^ 2 := by decide
  have he' := he p hp
  by_contra h
  exact forbidden_odd_multiple (k := n.factorization p / 4) (hf p hp) (table p hm) (by omega)

end FiveRepeatSources

namespace FiveRepeatFourth

open Finset

-- The product argument is the two-source calculation in the merged reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1, specialized to a square factor.
private theorem square_from_two_sources {n r s d : ℕ}
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hrs : r ≠ s)
    (dr : d ∣ 1 + r ^ n.factorization r) (ds : d ∣ 1 + s ^ n.factorization s)
    (cop : Nat.Coprime (d ^ 2) 2) : d ^ 2 ∣ n := by
  apply cop.dvd_of_dvd_mul_left
  rw [← balance, ← Finset.mul_prod_erase _ _ hr,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, hs⟩), ← mul_assoc, pow_two]
  exact Dvd.dvd.mul_right (mul_dvd_mul dr ds) _

/-- For either remaining five-prime set, the repeated components at 19, 41
and 79 have exponents divisible by four. Only containment in the six
candidate primes and evenness of the three exponents are needed. -/
theorem fourth_exponents {n : ℕ} {S : Finset ℕ}
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (squares : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (allowed : S ⊆ ({11, 17, 19, 41, 53, 79} : Finset ℕ)) :
    ∀ p ∈ S, p ∈ ({19, 41, 79} : Finset ℕ) →
      n.factorization p % 2 = 0 → n.factorization p % 4 = 0 := by
  have no49 : ¬ 7 ^ 2 ∣ n := fun h =>
    (by decide : 7 ∉ ({11, 17, 19, 41, 53, 79} : Finset ℕ))
      (allowed ((squares 7).mpr ⟨by decide, by decide, h⟩))
  have hn : n ≠ 0 := by rintro rfl; exact no49 (dvd_zero _)
  have source {p d : ℕ} (hp : p ∈ n.primeFactors) (cop : Nat.Coprime d 2)
      (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
    apply cop.dvd_of_dvd_mul_left
    rw [← balance]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have simple {q : ℕ} (hq : q ∈ ({13, 181, 223, 3121} : Finset ℕ)) (hd : q ∣ n) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    have facts : q.Prime ∧ q ≠ 2 ∧ q ∉ ({11, 17, 19, 41, 53, 79} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num <;> decide
    obtain ⟨prime, odd, outside⟩ := facts
    refine ⟨Nat.mem_primeFactors.mpr ⟨prime, hd, hn⟩, ?_⟩
    have positive := prime.factorization_pos_of_dvd hn hd
    by_contra wrong
    exact outside (allowed ((squares q).mpr
      ⟨prime, odd, (prime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩))
  have two_sevens {r s : ℕ}
      (hr : r ∈ ({13, 181, 223, 3121} : Finset ℕ))
      (hs : s ∈ ({13, 181, 223, 3121} : Finset ℕ))
      (different : r ≠ s) (cop : Nat.Coprime s 2) (edge : s ∣ 1 + r)
      (seven_r : 7 ∣ 1 + r) (seven_s : 7 ∣ 1 + s) (rd : r ∣ n) : False := by
    obtain ⟨rmem, rexp⟩ := simple hr rd
    have sd : s ∣ n := source rmem cop (by simpa [rexp] using edge)
    obtain ⟨smem, sexp⟩ := simple hs sd
    exact no49 (square_from_two_sources balance rmem smem different
      (by simpa [rexp] using seven_r) (by simpa [sexp] using seven_s) (by decide))
  intro p hp special even
  by_contra not_four
  have he : n.factorization p = 2 * (2 * (n.factorization p / 4) + 1) := by omega
  obtain ⟨prime, _, square⟩ := (squares p).mp hp
  have pmem := Nat.mem_primeFactors.mpr
    ⟨prime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans square, hn⟩
  have divisor {d : ℕ} (cop : Nat.Coprime d 2) (hd : d ∣ 1 + p ^ 2) : d ∣ n := by
    apply source pmem cop
    apply hd.trans
    rw [he, pow_mul]
    simpa using Odd.nat_add_dvd_pow_add_pow 1 (p ^ 2)
      (show Odd (2 * (n.factorization p / 4) + 1) from ⟨_, rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at special
  rcases special with rfl | rfl | rfl
  · exact two_sevens (r := 181) (s := 13) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (divisor (by decide) (by decide))
  · have square29 := divisor (d := 29 ^ 2) (by decide) (by decide)
    exact (by decide : 29 ∉ ({11, 17, 19, 41, 53, 79} : Finset ℕ))
      (allowed ((squares 29).mpr ⟨by decide, by decide, square29⟩))
  · exact two_sevens (r := 3121) (s := 223) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (divisor (by decide) (by decide))

end FiveRepeatFourth


namespace FiveRepeatExponent

open Finset

/-- Small divisors of the successive power-of-two layers at 17 force
a repeated 3 or 7, or a simple prime in the wrong residue class. -/
theorem exponent17_of_thirteen {n : ℕ} {S : Finset ℕ}
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (squares : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (allowed : S ⊆ ({11,17,19,41,53,79} : Finset ℕ)) (hin : 17 ∈ S)
    (residue : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (h13 : 13 ∣ n) : 256 ∣ n.factorization 17 := by
  let C : Finset ℕ := {11,17,19,41,53,79}
  have no_square {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (out : q ∉ C) : ¬q^2 ∣ n :=
    fun d => out (allowed ((squares q).mpr ⟨qp, q2, d⟩))
  have no49 : ¬7^2 ∣ n := no_square (by decide) (by decide) (by decide)
  have hn : n ≠ 0 := by rintro rfl; exact no49 (dvd_zero _)
  have mem17 : 17 ∈ n.primeFactors := by
    obtain ⟨prime, _, sq⟩ := (squares 17).mp hin
    exact Nat.mem_primeFactors.mpr ⟨prime, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq, hn⟩
  have source {p d : ℕ} (hp : p ∈ n.primeFactors) (cop : Nat.Coprime d 2)
      (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
    apply cop.dvd_of_dvd_mul_left
    rw [← balance]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have simple {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (out : q ∉ C) (div : q ∣ n) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    refine ⟨Nat.mem_primeFactors.mpr ⟨qp, div, hn⟩, ?_⟩
    have low := qp.factorization_pos_of_dvd hn div
    have high := no_square qp q2 out
    rw [qp.pow_dvd_iff_le_factorization hn] at high
    omega
  let E := n.factorization 17
  have layer {k q : ℕ} (cop : Nat.Coprime q 2) (num : q ∣ 1 + 17^k)
      (rem : E % (2*k) = k) : q ∣ n := by
    have eq : E = k * (2 * (E / (2*k)) + 1) := by
      calc E = E % (2*k) + (2*k) * (E / (2*k)) := (Nat.mod_add_div _ _).symm
           _ = _ := by rw [rem]; ring
    apply source mem17 cop
    change q ∣ 1 + 17^E
    apply num.trans
    conv_rhs => rw [eq, pow_mul]
    simpa only [one_pow] using
      Odd.nat_add_dvd_pow_add_pow 1 (17^k) (show Odd (2 * (E/(2*k)) + 1) from ⟨_, rfl⟩)
  have sieve {k q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (out : q ∉ C)
      (r : q % 3 = 2) (cop : Nat.Coprime q 2) (num : q ∣ 1 + 17^k) : E % (2*k) ≠ k := by
    intro rem
    obtain ⟨mem, exp⟩ := simple qp q2 out (layer cop num rem)
    exact residue q mem q2 exp r
  have r1 : E % 2 ≠ 1 := fun rem =>
    no_square (q := 3) (by decide) (by decide) (by decide)
      (layer (k := 1) (by decide) (by decide) rem)
  have r2 := sieve (k := 2) (q := 29) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r4 : E % 8 ≠ 4 := by
    intro rem
    obtain ⟨ld,le⟩ := simple (q := 41761) (by norm_num) (by decide) (by decide)
      (layer (k := 4) (by decide) (by decide) rem)
    obtain ⟨sd,se⟩ := simple (q := 13) (by decide) (by decide) (by decide) h13
    apply no49
    apply (show Nat.Coprime (7^2) 2 by decide).dvd_of_dvd_mul_left
    rw [← balance, ← Finset.mul_prod_erase _ _ ld,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by decide, sd⟩), ← mul_assoc,
      le, se, pow_one, pow_one, pow_two]
    exact Dvd.dvd.mul_right (mul_dvd_mul (by decide : 7 ∣ 1+41761) (by decide : 7 ∣ 1+13)) _
  have r8 : E % 16 ≠ 8 := by
    intro rem
    obtain ⟨mem,exp⟩ := simple (q := 18913) (by norm_num) (by decide) (by decide)
      (layer (k := 8) (by decide) (by decide) rem)
    exact no49 (source mem (by decide) (by rw [exp, pow_one]; decide))
  have r16 := sieve (k := 16) (q := 257) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r32 := sieve (k := 32) (q := 1409) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r64 := sieve (k := 64) (q := 138497) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r128 := sieve (k := 128) (q := 3329) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change 256 ∣ E
  have h2 : 2 ∣ E := by omega
  have h4 : 4 ∣ E := by omega
  have h8 : 8 ∣ E := by omega
  have h16 : 16 ∣ E := by omega
  have h32 : 32 ∣ E := by omega
  have h64 : 64 ∣ E := by omega
  have h128 : 128 ∣ E := by omega
  omega

end FiveRepeatExponent



namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1
open Finset

/-- A rational upper bound for all paths when thirteen is absent. This step
only concerns finite sets of primes and a common path weight. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (S = {11,17,19,41,79} ∨ S = {11,17,19,53,79}) →
    ∃ w : ℕ → ℚ,
      (∀ q : ℕ, q.Prime → 7 ≤ q → q % 6 = 1 → q % 5 ≠ 4 → q ≠ 13 →
        1 + 1/(q : ℚ) ≤ w q) ∧
      (∀ q p : ℕ, q.Prime → 7 ≤ q → q % 6 = 1 → q % 5 ≠ 4 → q ≠ 13 →
        p.Prime → 7 ≤ p → p % 6 = 1 → p % 5 ≠ 4 → p ≠ 13 → q ∣ p+1 →
        (1 + 1/(q : ℚ)) * w p ≤ w q) ∧
      ∀ L : Finset ℕ,
        (∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ≠ 13 ∧
          ∀ q : ℕ, q.Prime → q ∣ p+1 → q = 2 ∨ q ∈ S) →
        (1 + (1:ℚ)/2^25) * (4/3) * (∏ q ∈ S, (1 + 1/(q:ℚ)^2)) *
          ∏ p ∈ L, w p < 2


/-- The uniform bound in the remaining configuration with thirteen present. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → (S={11,17,19,41,79} ∨ S={11,17,19,53,79}) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    13 ∣ n → 256 ∣ n.factorization 17 →
    (∀ p ∈ S, p ≠ 11 → 4 ∣ n.factorization p) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d%3=1) →
    (∀ r ∈ S, ¬ r ∣ 2^padicValNat 2 n+1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1.H3 := by
  rintro certificate ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro n perfect S squares shapes thin three six large parity dyadic noFive five seven eleven simple even witness suppliers
  have thirteen : 13 ∣ n := by
    by_contra missing
    obtain ⟨w, start, step, limit⟩ := certificate S shapes
    have excluded : ∀ p ∈ n.primeFactors, p ≠ 13 := by
      intro p hp eq
      exact missing (eq ▸ (Nat.mem_primeFactors.mp hp).2.1)
    obtain ⟨L, _, roots, product⟩ := FiveRepeatForest.forest perfect squares noFive simple
      (fun p => p ≠ 13) (fun p hp _ _ _ => excluded p hp) w
      (fun p pp lo m f nep => start p pp lo m f nep)
      (fun q p qp ql qm qf pp pl pm pf div nq np =>
        step q p qp ql qm qf nq pp pl pm pf np div)
    have small := limit L (fun p hp => by
      obtain ⟨prime, lo, three, five, _, different, support⟩ := roots p hp
      exact ⟨prime, lo, three, five, different, support⟩)
    have low := FiveRepeatForest.general_abundance (b:=25) perfect three (by decide) large
      squares (fun _ => 2) (fun q hq =>
        (((squares q).mp hq).1.pow_dvd_iff_le_factorization perfect.2.ne').mp ((squares q).mp hq).2.2)
    exact (not_le_of_gt small) (low.trans (mul_le_mul_of_nonneg_left product (by positivity)))
  have allowed : S ⊆ ({11,17,19,41,53,79} : Finset ℕ) := by
    rcases shapes with rfl | rfl <;> decide
  have has17 : 17 ∈ S := by rcases shapes with rfl | rfl <;> decide
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul perfect
  have power17 := FiveRepeatExponent.exponent17_of_thirteen balance squares allowed has17 simple thirteen
  obtain ⟨par, mod5⟩ := FiveRepeatSources.core_exponents balance squares shapes noFive even
  have fourth : ∀ p ∈ S, p ≠ 11 → 4 ∣ n.factorization p := by
    intro p hp ne
    apply Nat.dvd_of_mod_eq_zero
    by_cases h : p ∈ ({17,53} : Finset ℕ)
    · exact mod5 p hp h
    · apply FiveRepeatFourth.fourth_exponents balance squares allowed p hp _ (par p hp)
      have members := allowed hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at members h ⊢
      omega
  have mem2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect perfect, perfect.2.ne'⟩
  have seed : 2 ^ padicValNat 2 n + 1 ∣ 2*n := by
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src perfect mem2
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq, Nat.add_comm]
  have seedFacts := FiveRepeatSeed.prime_factors_and_seed perfect.2.ne' seed squares shapes six simple witness
  exact bound n perfect S squares shapes thin three six large parity dyadic noFive five seven eleven
    simple even witness suppliers thirteen power17 fourth seedFacts.1 seedFacts.2


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1
