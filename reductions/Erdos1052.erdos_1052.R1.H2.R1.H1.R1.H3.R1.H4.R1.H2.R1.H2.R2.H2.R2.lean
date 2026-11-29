import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2
import Mathlib

/-! The prime factorization of a component modulo three detects an additional repeated divisor whenever the valuations at two and seventeen are both odd. The four elementary membership lemmas are from the immediate parent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R2

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private theorem component_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n :=
  hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)

private theorem member_of_square {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ^ 2 ∣ n) : p ∈ S :=
  (hS p).2 ⟨hp, h2, hd⟩

private theorem member_or_simple {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) : p ∈ S ∨ n.factorization p = 1 := by
  by_cases he : n.factorization p = 1
  · exact Or.inr he
  · have hpos := hp.factorization_pos_of_dvd hn hd
    exact Or.inl (member_of_square hS hp h2
      ((hp.pow_dvd_iff_le_factorization hn).2 (by omega)))

private theorem parity_member {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 2) (hd : p ∣ n) : p ∈ S := by
  rcases member_or_simple hn hS hp h2 hd with hmem | he
  · exact hmem
  · have h := hpar p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h3
    omega

private theorem even_power_one {M p e : ℕ} (sq : p^2 ≡ 1 [MOD M]) (he : e%2=0) :
    p^e ≡ 1 [MOD M] := by
  have eq : e=2*(e/2) := by omega
  calc
    p^e = (p^2)^(e/2) := by rw [←pow_mul,←eq]
    _ ≡ 1 [MOD M] := by simpa using sq.pow (e/2)

private theorem odd_power_two {p e : ℕ} (hp : p ≡ 2 [MOD 3]) (he : Odd e) :
    p^e ≡ 2 [MOD 3] := by
  have sq : p^2 ≡ 1 [MOD 3] := (hp.pow 2).trans (by decide)
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_succ,pow_mul]
  simpa using (sq.pow k).mul hp

private theorem second_sign {x : ℕ} (hx : x≡2 [MOD 3]) (h17 : Odd (x.factorization 17))
    (h2 : Odd (x.factorization 2)) :
    ∃ z ∈ x.primeFactors, z≠2 ∧ z≠17 ∧ z%3=2 ∧ Odd (x.factorization z) := by
  classical
  have x3 : x%3=2 := hx
  have x0 : x≠0 := by omega
  have mem (p : ℕ) (pp : p.Prime) (odd : Odd (x.factorization p)) : p∈x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_iff_one_le_factorization x0).mpr odd.pos,x0⟩
  have two := mem 2 Nat.prime_two h2
  have sev := mem 17 (by decide) h17
  let T := (x.primeFactors.erase 2).erase 17
  by_contra none
  have good (z : ℕ) (hz : z∈T) : z^(x.factorization z) ≡ 1 [MOD 3] := by
    have z17 : z≠17 := ne_of_mem_erase hz
    have z2 : z≠2 := ne_of_mem_erase (mem_of_mem_erase hz)
    have prime : z∈x.primeFactors := mem_of_mem_erase (mem_of_mem_erase hz)
    have n0 : z%3≠0 := fun h => (show ¬3∣x by omega)
      ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors prime))
    by_cases one : z%3=1
    · have h : z ≡ 1 [MOD 3] := one
      simpa using h.pow (x.factorization z)
    · have two' : z%3=2 := by omega
      have h : z ≡ 2 [MOD 3] := two'
      have even : x.factorization z % 2=0 := by
        have no : ¬Odd (x.factorization z) := fun o => none ⟨z,prime,z2,z17,two',o⟩
        rw [Nat.odd_iff] at no
        omega
      exact even_power_one ((h.pow 2).trans (by decide)) even
  have rest := Nat.ModEq.prod_one good
  have balance := prod_primeFactors_pow_self x0
  have mem17 : 17∈x.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,sev⟩
  rw [←mul_prod_erase _ (fun p => p ^ x.factorization p) two,
      ←mul_prod_erase _ (fun p => p ^ x.factorization p) mem17] at balance
  have mod := (odd_power_two (p:=2) (by decide) h2).mul
    ((odd_power_two (p:=17) (by decide) h17).mul rest)
  change 2^(x.factorization 2)*(17^(x.factorization 17)*
    (∏ z ∈ (x.primeFactors.erase 2).erase 17, z^x.factorization z)) ≡ 2*(2*1) [MOD 3] at mod
  rw [balance] at mod
  change x%3=1 at mod
  omega

private theorem odd_supplier_mod17 {q e : ℕ} (qp : q.Prime) (q17 : q≠17)
    (odd : e%2=1) (dvd : 17 ∣ 1+q^e) : q%17=16 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have nz : (q : ZMod 17) ≠ 0 := fun h => q17 (((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp
    ((ZMod.natCast_eq_zero_iff q 17).mp h)).symm)
  have fermat : (q:ZMod 17)^16=1 := ZMod.pow_card_sub_one_eq_one nz
  have red : (q:ZMod 17)^e=(q:ZMod 17)^(e%16) := calc
    _ = (q:ZMod 17)^(16*(e/16)+e%16) := congrArg ((q:ZMod 17)^·) (by omega)
    _ = _ := by rw [pow_add,pow_mul,fermat,one_pow,one_mul]
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  rw [red] at zero
  have tab : ∀ a : ZMod 17, ∀ j : Fin 16, j.val%2=1 → 1+a^j.val=0 → a=16 := by decide +kernel
  have cl := tab (q:ZMod 17) ⟨e%16,Nat.mod_lt _ (by decide)⟩ (by change e%16%2=1; omega) zero
  exact (ZMod.natCast_eq_natCast_iff' q 16 17).mp cl

private theorem supplier_cases {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (h3 : ¬3∣n)
    (par : ∀ z∈n.primeFactors, z%3=2 → n.factorization z%2=0)
    (hq : q∈S) (ne : q≠17) (odd : Odd ((1+q^n.factorization q).factorization 17)) :
    (Odd ((1+q^n.factorization q).factorization 2) ∧ ∃ z∈S, z≠17 ∧ z%3=2 ∧ z∣1+q^n.factorization q ∧
      Odd ((1+q^n.factorization q).factorization z)) ∨
    (q%204=67 ∧ Odd (n.factorization q) ∧ Even ((1+q^n.factorization q).factorization 2)) := by
  classical
  let e := n.factorization q
  let x := 1+q^e
  have spec := (hs q).mp hq
  have qd := (dvd_pow_self q (by decide : 2≠0)).trans spec.2.2
  have mem : q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨spec.1,qd,hn.2.ne'⟩
  have qodd := Nat.odd_iff.mp (spec.1.odd_of_ne_two spec.2.1)
  have q3 : q%3≠0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans qd)
  have xp : 0<x := by dsimp [x]; positivity
  have qp3 : q^e ≡ 1 [MOD 3] := by
    by_cases a : q%3=1
    · have hm : q ≡ 1 [MOD 3] := a
      simpa using hm.pow e
    have a' : q%3=2 := by omega
    have hm : q ≡ 2 [MOD 3] := a'
    exact even_power_one ((hm.pow 2).trans (by decide)) (par q mem a')
  have x3 : x ≡ 2 [MOD 3] := (Nat.ModEq.refl 1).add qp3
  by_cases vodd : Odd (x.factorization 2)
  · left
    obtain ⟨z,hz,z2,z17,zm,zodd⟩ := second_sign x3 odd vodd
    have zd := Nat.dvd_of_mem_primeFactors hz
    have zp := Nat.prime_of_mem_primeFactors hz
    have zn := component_dvd hn mem ((zp.coprime_iff_not_dvd).2
      (fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h))) zd
    exact ⟨vodd,z,parity_member hn.2.ne' hs par zp z2 zm zn,z17,zm,zd,zodd⟩
  · right
    have xeven : 2∣x := by
      have h := (spec.1.odd_of_ne_two spec.2.1).pow (n:=e)
      simpa [x,add_comm] using even_iff_two_dvd.mp h.add_one
    have vpos := Nat.prime_two.factorization_pos_of_dvd xp.ne' xeven
    have vmod : x.factorization 2%2≠1 := fun h => vodd (Nat.odd_iff.mpr h)
    have four : 4∣x := (Nat.prime_two.pow_dvd_iff_le_factorization xp.ne').2 (show 2 ≤ x.factorization 2 by omega)
    have x4 : (1+q^e)%4=0 := Nat.mod_eq_zero_of_dvd four
    have q4 : q%4=3 := by
      by_contra h
      have a : q ≡ 1 [MOD 4] := (Nat.odd_mod_four_iff.mp qodd).resolve_right h
      have b : q^e ≡ 1 [MOD 4] := by simpa using a.pow e
      change q^e%4=1 at b
      omega
    have em : e%2=1 := by
      by_contra h
      have res : q ≡ 3 [MOD 4] := q4
      have b := even_power_one (p:=q) (e:=e) ((res.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])) (by omega)
      change q^e%4=1 at b
      omega
    have qone : q%3=1 := by
      by_contra h
      have parq : e%2=0 := par q mem (by omega)
      omega
    have d17 := ((by decide : Nat.Prime 17).dvd_iff_one_le_factorization xp.ne').mpr odd.pos
    have q17 := odd_supplier_mod17 spec.1 ne em d17
    have crt : ∀ t : Fin 204, t.val%3=1 → t.val%4=3 → t.val%17=16 → t.val=67 := by decide +kernel
    have qm := crt ⟨q%204,Nat.mod_lt _ (by decide)⟩
      (by change q%204%3=1; rwa [Nat.mod_mod_of_dvd q (by decide : 3∣204)])
      (by change q%204%4=3; rwa [Nat.mod_mod_of_dvd q (by decide : 4∣204)])
      (by change q%204%17=16; rwa [Nat.mod_mod_of_dvd q (by decide : 17∣204)])
    exact ⟨qm,Nat.odd_iff.mpr em,Nat.even_iff.mpr (show x.factorization 2 % 2 = 0 by omega)⟩

private theorem four_repeated {S : Finset ℕ} (h17 : 17∈S)
    (hx : 18913∈S ∨ 7∈S) (hy : 184417∈S ∨ (41∈S ∧ 173∈S))
    (extra : (∃ z∈S, z≠17 ∧ z%3=2) ∨ (∃ q∈S, q%204=67)) : 4≤S.card := by
  classical
  have four (a b c d : ℕ) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) : 4≤S.card := by
    have sub : ({a,b,c,d}:Finset ℕ) ⊆ S := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [ha,hb,hc,hd]
    have card := card_le_card sub
    simpa [ab,ac,ad,bc,bd,cd] using card
  rcases hy with hy | ⟨hy,hz⟩
  · obtain ⟨w,hw,ne17,ne18913,ne7,ne184417⟩ : ∃ w∈S, w≠17 ∧ w≠18913 ∧ w≠7 ∧ w≠184417 := by
      rcases extra with ⟨z,hz,h17z,zm⟩ | ⟨q,hq,qm⟩
      · exact ⟨z,hz,h17z,by omega,by omega,by omega⟩
      · exact ⟨q,hq,by omega,by omega,by omega,by omega⟩
    rcases hx with hx | hx
    · exact four w 17 18913 184417 hw h17 hx hy ne17 ne18913 ne184417 (by decide) (by decide) (by decide)
    · exact four w 17 7 184417 hw h17 hx hy ne17 ne7 ne184417 (by decide) (by decide) (by decide)
  · rcases hx with hx | hx
    · exact four 17 41 173 18913 h17 hy hz hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact four 17 41 173 7 h17 hy hz hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A second repeated prime of residue two modulo three divides the same component to odd order. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    (18913 ∈ S ∨ 7 ∈ S) → (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) →
    (∃ q ∈ S, q≠17 ∧ Odd ((1+q^n.factorization q).factorization 17) ∧
      Odd ((1+q^n.factorization q).factorization 2) ∧ ∃ z ∈ S, z≠17 ∧ z%3=2 ∧ z∣1+q^n.factorization q ∧
        Odd ((1+q^n.factorization q).factorization z)) → padicValNat 2 n ≤ A

/-- A repeated supplier is 67 modulo 204, with odd exponent and even binary valuation of its component. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    (18913 ∈ S ∨ 7 ∈ S) → (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) →
    (∃ q ∈ S, q%204=67 ∧ Odd (n.factorization q) ∧
      Odd ((1+q^n.factorization q).factorization 17) ∧
      Even ((1+q^n.factorization q).factorization 2)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn S hs size kernel n3 even large simple par seed count bal mod8 h17 nd ns sup e17 p1 p2 hx hy
  obtain ⟨q,hq,q17,qn,odd⟩ := sup
  rcases supplier_cases hn hs n3 par hq q17 odd with ex | ⟨qm,qe,qv⟩
  · obtain ⟨vb,z,hz,z17,zm,zd,zodd⟩ := ex
    have sz := four_repeated h17 hx hy (Or.inl ⟨z,hz,z17,zm⟩)
    exact (ha n hn S hs sz kernel n3 even large simple par seed count bal mod8 h17 nd ns
      ⟨q,hq,q17,qn,odd⟩
      e17 p1 p2 hx hy ⟨q,hq,q17,odd,vb,z,hz,z17,zm,zd,zodd⟩).trans (le_max_left _ _)
  · have sz := four_repeated h17 hx hy (Or.inr ⟨q,hq,qm⟩)
    exact (hb n hn S hs sz kernel n3 even large simple par seed count bal mod8 h17 nd ns
      ⟨q,hq,q17,qn,odd⟩
      e17 p1 p2 hx hy ⟨q,hq,qm,qe,odd,qv⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R2
