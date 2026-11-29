import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3
import Mathlib
/-! Record the parity of transfers to each odd support prime congruent to two
modulo three. Column parity is zero except at the distinguished q. The binary
row has odd parity. Every other odd-parity row is either q itself with q = 29
modulo 36, or a prime congruent to one modulo three whose exponent is odd
and whose component has positive even binary valuation. Double counting in
each connected component gives two alternatives. If q cannot reach the binary
row, their separate components must contain distinct odd-parity sources.

@jaredwilder's DONE note 242520 and sibling R1 separate the direct supplier
of q. The paths here include arbitrary chains of common source incidences.
Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R2
open Finset

namespace ParityComponent
/-- The component of the unique odd target has a source of odd total parity. -/
theorem connected_source (P T : Finset ℕ) (E : ℕ → ℕ → ZMod 2) {q : ℕ} (hq : q∈T)
    (col : ∀ r∈T, ∑ p∈P, E p r = if r=q then 1 else 0) :
    ∃ p∈P, (∑ r∈T, E p r) ≠ 0 ∧ ∃ r∈T, E p r ≠ 0 ∧
      Relation.ReflTransGen (fun x y => x∈T ∧ y∈T ∧ ∃ s∈P, E s x ≠ 0 ∧ E s y ≠ 0) q r := by
  classical
  let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ s∈P, E s x ≠ 0 ∧ E s y ≠ 0
  let C := T.filter (Relation.ReflTransGen R q)
  have qc : q∈C := mem_filter.mpr ⟨hq,Relation.ReflTransGen.refl⟩
  have total : (∑ p∈P, ∑ r∈C, E p r) = 1 := calc
    _ = ∑ r∈C, ∑ p∈P, E p r := sum_comm
    _ = ∑ r∈C, (if r=q then (1:ZMod 2) else 0) := by
      apply sum_congr rfl
      exact fun r hr => col r (mem_filter.mp hr).1
    _ = 1 := by simp [qc]
  have ex : ∃ p∈P, (∑ r∈C, E p r) ≠ 0 := by
    by_contra! h
    rw [sum_eq_zero h] at total
    exact zero_ne_one total
  obtain ⟨p,hp,pbad⟩ := ex
  have er : ∃ r∈C, E p r≠0 := by
    by_contra! h
    exact pbad (sum_eq_zero h)
  obtain ⟨r,hr,re⟩ := er
  obtain ⟨rt,reach⟩ := mem_filter.mp hr
  refine ⟨p,hp,?_,r,rt,re,reach⟩
  have sub : C⊆T := filter_subset _ _
  have same : (∑ y∈C, E p y) = ∑ y∈T, E p y := by
    apply sum_subset sub
    intro y yt yc
    by_contra ye
    exact yc (mem_filter.mpr ⟨yt,reach.tail ⟨rt,yt,p,hp,re,ye⟩⟩)
  rwa [← same]
end ParityComponent

namespace ParityComponent
theorem binary_partner (P T : Finset ℕ) (E : ℕ → ℕ → ZMod 2) {q : ℕ}
    (col : ∀ r∈T, ∑ p∈P, E p r = if r=q then 1 else 0)
    (two : 2∈P) (oddBin : ∑ r∈T, E 2 r = 1) :
    let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ s∈P, E s x≠0 ∧ E s y≠0
    let hit (x p : ℕ) := ∃ r∈T, E p r≠0 ∧ Relation.ReflTransGen R x r
    ¬hit q 2 → ∃ t∈T, E 2 t≠0 ∧ ∃ s∈P, s≠2 ∧ (∑ r∈T,E s r)≠0 ∧ hit t s ∧ ¬hit q s := by
  classical
  dsimp only
  intro separate
  let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ s∈P, E s x≠0 ∧ E s y≠0
  have flip {x y : ℕ} (path : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
    induction path with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨a,b,s,hs,ex,ey⟩ := edge
      exact ih.head ⟨b,a,s,hs,ey,ex⟩
  have ex : ∃ t∈T, E 2 t≠0 := by
    by_contra! h
    exact zero_ne_one ((sum_eq_zero h).symm.trans oddBin)
  obtain ⟨t,ht,te⟩ := ex
  let C := T.filter (Relation.ReflTransGen R t)
  have tc : t∈C := mem_filter.mpr ⟨ht,.refl⟩
  have csub : C⊆T := filter_subset _ _
  have same {s x : ℕ} (hs : s∈P) (hx : x∈C) (edge : E s x≠0) :
      (∑ r∈C,E s r)=∑ r∈T,E s r := by
    apply sum_subset csub
    intro y yt yc
    by_contra e
    obtain ⟨xt,reach⟩ := mem_filter.mp hx
    exact yc (mem_filter.mpr ⟨yt,reach.tail ⟨xt,yt,s,hs,edge,e⟩⟩)
  have qc : q∉C := by
    intro h
    exact separate ⟨t,ht,te,flip (mem_filter.mp h).2⟩
  have total : (∑ p∈P, ∑ r∈C, E p r)=0 := calc
    _ = ∑ r∈C, ∑ p∈P,E p r := sum_comm
    _ = _ := sum_eq_zero (fun r hr => (col r (csub hr)).trans
      (if_neg (show r≠q from fun eq => qc (eq ▸ hr))))
  let f (s : ℕ) := ∑ r∈C,E s r
  have f2 : f 2=1 := (same two tc te).trans oddBin
  have partner : ∃ s∈P.erase 2, f s≠0 := by
    by_contra! h
    have all := sum_erase_add P f two
    rw [sum_eq_zero h,f2,zero_add,total] at all
    exact one_ne_zero all
  obtain ⟨s,hs,degree⟩ := partner
  obtain ⟨ne,sp⟩ := mem_erase.mp hs
  have er : ∃ r∈C, E s r≠0 := by
    by_contra! h
    exact degree (sum_eq_zero h)
  obtain ⟨r,rc,re⟩ := er
  obtain ⟨rt,path⟩ := mem_filter.mp rc
  refine ⟨t,ht,te,s,sp,ne,?_,⟨r,rt,re,path⟩,?_⟩
  · rwa [← same sp rc re]
  · rintro ⟨u,ut,ue,qu⟩
    have cross : R u r := ⟨ut,rt,s,sp,ue,re⟩
    exact separate ⟨t,ht,te,(qu.tail cross).trans (flip path)⟩
end ParityComponent

namespace ParitySign
theorem sign {m : ℕ} (P : Finset ℕ) (nz : m≠0) (nod : ¬3∣m)
    (sub : m.primeFactors ⊆ insert 2 P) :
    (m : ZMod 3) = (-1)^(m.factorization 2) *
      (-1)^(∑ r∈P.filter (fun r => r≠2 ∧ r%3=2), m.factorization r) := by
  classical
  let B := insert 2 P
  let T := P.filter (fun r => r≠2 ∧ r%3=2)
  have two : 2∈B := mem_insert_self ..
  have full : m = ∏ r∈B, r^(m.factorization r) := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization nz]
    apply prod_subset sub
    intro r _ hr
    have hz : m.factorization r=0 := Finsupp.notMem_support_iff.mp hr
    rw [hz,pow_zero]
  have loc (r : ℕ) (hr : r∈B) : (r:ZMod 3)^(m.factorization r) =
      (if r=2 then (-1:ZMod 3)^(m.factorization r) else 1) *
      (if r∈T then (-1:ZMod 3)^(m.factorization r) else 1) := by
    by_cases eq : r=2
    · subst r
      simp only [T,mem_filter,ne_eq,not_true_eq_false,false_and,and_false,if_false,ite_true,mul_one]
      congr 1
    rw [if_neg eq,one_mul]
    have rp : r∈P := (mem_insert.mp hr).resolve_left eq
    by_cases h2 : r%3=2
    · rw [if_pos (mem_filter.mpr ⟨rp,eq,h2⟩)]
      congr 1
      calc
        (r : ZMod 3) = (↑(r%3) : ZMod 3) := (ZMod.natCast_mod r 3).symm
        _ = -1 := by rw [h2]; decide
    · rw [if_neg (fun h => h2 (mem_filter.mp h).2.2)]
      rcases (show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega) with h|h|h
      · have notr : ¬r∣m := fun hd => nod (dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)
        rw [Nat.factorization_eq_zero_of_not_dvd notr,pow_zero]
      · have cast : (r:ZMod 3)=1 := by rw [← ZMod.natCast_mod r 3,h]; rfl
        rw [cast,one_pow]
      · exact (h2 h).elim
  have tsub : T⊆B := fun r hr => mem_insert_of_mem (mem_filter.mp hr).1
  calc
    (m:ZMod 3) = ↑(∏ r∈B, r^(m.factorization r)) := congrArg Nat.cast full
    _ = ∏ r∈B, (r:ZMod 3)^(m.factorization r) := by push_cast; rfl
    _ = ∏ r∈B, ((if r=2 then (-1:ZMod 3)^(m.factorization r) else 1) *
      (if r∈T then (-1:ZMod 3)^(m.factorization r) else 1)) := prod_congr rfl loc
    _ = _ := by
      rw [prod_mul_distrib,prod_ite_eq',if_pos two,← prod_filter]
      have inter : B.filter (fun r => r∈T)=T := by ext x; simp [and_iff_right_of_imp (fun h => tsub h)]
      rw [inter,prod_pow_eq_pow_sum]
end ParitySign

namespace ComponentArithmetic
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem support {n p m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈n.primeFactors)
    (hd : m ∣ 1+p^(n.factorization p)) : m.primeFactors ⊆ insert 2 n.primeFactors := by
  intro r hr
  have sup : 1+p^(n.factorization p) ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ hp
  have rp := Nat.prime_of_mem_primeFactors hr
  obtain h|h := rp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hr).trans (hd.trans sup))
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
  · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨rp,h,hn.2.ne'⟩)

theorem column_sum {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r≠2) :
    ∑ p∈n.primeFactors, (1+p^n.factorization p).factorization r = n.factorization r := by
  have h := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul hn)
  change (∏ p∈n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod_apply (fun _ _ => by omega), Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr,zero_add] at h
  exact h

theorem simple_columns {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (eq : n.factorization q=1)
    (unique : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q) :
    ∀ r∈n.primeFactors.filter (fun r => r≠2 ∧ r%3=2),
      ∑ p∈n.primeFactors, (↑((1+p^n.factorization p).factorization r) : ZMod 2) =
        if r=q then 1 else 0 := by
  intro r hr
  obtain ⟨rp,ne,rr⟩ := mem_filter.mp hr
  rw [← Nat.cast_sum, column_sum hn ne]
  by_cases h : r=q
  · simp [h,eq]
  · rw [if_neg h]
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    exact Nat.dvd_of_mod_eq_zero (by have u := unique r rp rr; omega)

theorem even_component {p e : ℕ} (po : Odd p) (ev : e%2=0) :
    (1+p^e).factorization 2=1 := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero ev
  have odd := po.pow (n:=k)
  have residue : p^e%4=1 := by
    rw [hk,mul_comm 2 k,pow_mul,Nat.pow_mod]
    have lim : (p^k)%4=1 ∨ (p^k)%4=3 := by
      have := Nat.odd_iff.mp odd
      omega
    rcases lim with h|h <;> rw [h]
  have lo : 2^1∣1+p^e := Nat.dvd_of_mod_eq_zero (by norm_num; omega)
  have hi : ¬2^2∣1+p^e := by norm_num; omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p^e≠0)).mp lo
  by_contra h
  exact hi ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p^e≠0)).mpr (by omega))
end ComponentArithmetic

namespace ComponentArithmetic
theorem odd_sum {P : Finset ℕ} {F : ℕ → ℕ} (h : (∑ r∈P, (F r : ZMod 2)) ≠ 0) :
    Odd (∑ r∈P, F r) := by
  rw [← Nat.cast_sum] at h
  apply Nat.odd_iff.mpr
  by_contra ne
  exact h ((ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero (by omega)))

theorem even_two {m : ℕ} (P : Finset ℕ) (res : m%3=2)
    (sub : m.primeFactors⊆insert 2 P)
    (h : Odd (∑ r∈P.filter (fun r => r≠2 ∧ r%3=2), m.factorization r)) :
    Even (m.factorization 2) := by
  have sign := ParitySign.sign P (by omega : m≠0) (by omega : ¬3∣m) sub
  have c : (m:ZMod 3) = -1 := by rw [←ZMod.natCast_mod m 3,res]; decide
  rw [c,h.neg_one_pow,mul_neg_one] at sign
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1:ZMod 3)≠1)).mp (neg_inj.mp sign.symm)

theorem ordinary_source {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (ne : p≠2) (neq : p≠q) (v3 : n.factorization 3=1)
    (unique : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q)
    (oddDegree : Odd (∑ r∈n.primeFactors.filter (fun r => r≠2 ∧ r%3=2),
      (1+p^n.factorization p).factorization r)) :
    p%3=1 ∧ n.factorization p%2=1 ∧ Even ((1+p^n.factorization p).factorization 2) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have nod : p≠3 := by
    rintro rfl
    have zero (r : ℕ) (hr : r∈n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)) :
        (1+3^n.factorization 3).factorization r=0 := by
      obtain ⟨rp,hne,_⟩ := mem_filter.mp hr
      rw [v3]
      exact Nat.factorization_eq_zero_of_not_dvd (by
        intro hd
        have h4 : r∣2*2 := hd
        have pr := Nat.prime_of_mem_primeFactors rp
        rcases pr.dvd_mul.mp h4 with h|h <;> exact hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    rw [sum_eq_zero zero] at oddDegree
    simp at oddDegree
  have nondiv : ¬3∣p := fun h => nod ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h).symm
  have res : p%3=1 ∨ p%3=2 := by omega
  have modone : p^n.factorization p%3=1 := by
    rcases res with h|h
    · simp [Nat.pow_mod p _ 3,h]
    · have even : 2∣n.factorization p := Nat.dvd_of_mod_eq_zero (by have v := unique p hp h; omega)
      obtain ⟨k,hk⟩ := even
      rw [hk,pow_mul,Nat.pow_mod (p^2) k 3,show p^2%3=1 by rw [Nat.pow_mod p 2 3,h]]
      simp
  have two := even_two n.primeFactors (show (1+p^n.factorization p)%3=2 by omega)
    (support hn hp dvd_rfl) oddDegree
  have oddexp : n.factorization p%2=1 := by
    by_contra h
    have one := even_component (prime.odd_of_ne_two ne) (show n.factorization p%2=0 by omega)
    rw [one] at two
    simp at two
  exact ⟨res.resolve_right (fun h => neq (unique p hp h oddexp)),oddexp,two⟩
end ComponentArithmetic

namespace ComponentArithmetic
theorem distinguished_terminal {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q∈n.primeFactors) (eq : n.factorization q=1) (res3 : q%3=2) (res9 : q%9≠8)
    (four : 4∣q-1) (oddDegree : Odd (∑ r∈n.primeFactors.filter (fun r => r≠2 ∧ r%3=2),
      (1+q^n.factorization q).factorization r)) :
    q%36=29 := by
  by_contra bad
  have pos := (Nat.prime_of_mem_primeFactors hq).pos
  have residue : q%36=5 := by omega
  let k := (1+q)/6
  have factor : 1+q=6*k := by dsimp [k]; omega
  have km : k%3=1 := by dsimp [k]; omega
  have ko : ¬2∣k := by dsimp [k]; omega
  have kn : k≠0 := by omega
  have kd : k∣1+q^n.factorization q := by rw [eq,pow_one,factor]; exact dvd_mul_left .. 
  let T := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)
  have same (r : ℕ) (hr : r∈T) : (1+q^n.factorization q).factorization r=k.factorization r := by
    obtain ⟨rp,r2,r3⟩ := mem_filter.mp hr
    have pr := Nat.prime_of_mem_primeFactors rp
    have not6 : ¬r∣6 := by
      intro d
      have dd : r∣2*3 := d
      obtain h|h := pr.dvd_mul.mp dd
      · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
      · have eq3 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h
        omega
    rw [eq,pow_one,factor,Nat.factorization_mul (by decide) kn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd not6,zero_add]
  change Odd (∑ r∈T, _) at oddDegree
  rw [sum_congr rfl same] at oddDegree
  have sign := ParitySign.sign n.primeFactors kn (by omega : ¬3∣k) (support hn hq kd)
  have cast : (k:ZMod 3)=1 := by rw [←ZMod.natCast_mod k 3,km]; rfl
  rw [cast,Nat.factorization_eq_zero_of_not_dvd ko,pow_zero,one_mul,oddDegree.neg_one_pow] at sign
  exact (by decide : (1:ZMod 3)≠ -1) sign
end ComponentArithmetic

namespace ComponentArithmetic
theorem binary_degree {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v3 : n.factorization 3=1) (even : padicValNat 2 n%2=0) :
    2∈n.primeFactors ∧ (∑ r∈n.primeFactors.filter (fun r => r≠2 ∧ r%3=2),
      (↑((1+2^n.factorization 2).factorization r) : ZMod 2)) = 1 := by
  have hm3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (show n.factorization 3≠0 by omega),hn.2.ne'⟩
  have h4 : 4∣2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have := dvd_prod_of_mem (fun x => 1+x^n.factorization x) hm3
    simpa [v3] using this
  have dn : 2∣n := by omega
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,hn.2.ne'⟩
  refine ⟨h2,?_⟩
  let m := 1+2^n.factorization 2
  have ep := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' dn
  have two : ¬2∣m := by
    have h := dvd_pow_self 2 (show n.factorization 2≠0 by omega)
    dsimp [m]
    omega
  rw [← Nat.factorization_def n Nat.prime_two] at even
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero even
  have rm : m%3=2 := by
    have h : 2^(n.factorization 2)%3=1 := by
      rw [hk,pow_mul,Nat.pow_mod (2^2) k 3]
      simp
    dsimp [m]
    omega
  have sg := ParitySign.sign n.primeFactors (by omega : m≠0) (by omega : ¬3∣m) (support hn h2 (m:=m) dvd_rfl)
  have cm : (m : ZMod 3) = -1 := by rw [←ZMod.natCast_mod m 3,rm]; decide
  rw [cm,Nat.factorization_eq_zero_of_not_dvd two,pow_zero,one_mul] at sg
  have od := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ZMod 3)≠1)).mp sg.symm
  change (∑ r∈n.primeFactors.filter _, (↑(m.factorization r):ZMod 2))=1
  rw [← Nat.cast_sum]
  rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp od]
  rfl

end ComponentArithmetic

namespace ComponentArithmetic
theorem terminal_paths {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (v3 : n.factorization 3=1)
    (ev : padicValNat 2 n%2=0) (hq : q∈n.primeFactors) (res3 : q%3=2) (res9 : q%9≠8)
    (eq : n.factorization q=1) (four : 4∣q-1)
    (unique : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q) :
    let P := n.primeFactors
    let T := P.filter (fun r => r≠2 ∧ r%3=2)
    let E (p r : ℕ) := (↑((1+p^n.factorization p).factorization r) : ZMod 2)
    let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ s∈P, E s x≠0 ∧ E s y≠0
    let hit (x p : ℕ) := ∃ r∈T, E p r≠0 ∧ Relation.ReflTransGen R x r
    let terminal (p : ℕ) := (∑ r∈T,E p r)≠0 ∧
      ((p=q ∧ q%36=29) ∨ (p%3=1 ∧ n.factorization p%2=1 ∧ Even ((1+p^n.factorization p).factorization 2)))
    hit q 2 ∨ (¬hit q 2 ∧ ∃ p∈P, p≠2 ∧ terminal p ∧ hit q p ∧
       ∃ t∈T, E 2 t≠0 ∧ ∃ s∈P, s≠2 ∧ s≠p ∧ terminal s ∧ hit t s ∧ ¬hit q s) := by
  let P := n.primeFactors
  let T := P.filter (fun r => r≠2 ∧ r%3=2)
  let E (p r : ℕ) := (↑((1+p^n.factorization p).factorization r) : ZMod 2)
  let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ s∈P, E s x≠0 ∧ E s y≠0
  let hit (x p : ℕ) := ∃ r∈T, E p r≠0 ∧ Relation.ReflTransGen R x r
  have col : ∀ r∈T, ∑ p∈P,E p r=if r=q then 1 else 0 := simple_columns hn eq unique
  have qt : q∈T := mem_filter.mpr ⟨hq,by omega,res3⟩
  have classify (s : ℕ) (hs : s∈P) (ne : s≠2) (degree : (∑ r∈T,E s r)≠0) :
      (s=q ∧ q%36=29) ∨ (s%3=1 ∧ n.factorization s%2=1 ∧ Even ((1+s^n.factorization s).factorization 2)) := by
    have od := odd_sum degree
    by_cases sq : s=q
    · subst s
      exact Or.inl ⟨rfl,distinguished_terminal hn hq eq res3 res9 four od⟩
    · exact Or.inr (ordinary_source hn hs ne sq v3 unique od)
  by_cases linked : hit q 2
  · exact Or.inl linked
  right
  obtain ⟨p,hp,pd,pr⟩ := ParityComponent.connected_source P T E qt col
  have pq : hit q p := pr
  have p2 : p≠2 := fun e => linked (e ▸ pq)
  obtain ⟨two,bin⟩ := binary_degree hn v3 ev
  obtain ⟨t,ht,te,s,hs,ne,sd,sr,nq⟩ := ParityComponent.binary_partner P T E col two bin linked
  have diff : s≠p := fun e => nq (e ▸ pq)
  exact ⟨linked,p,hp,p2,⟨pd,classify p hp p2 pd⟩,pq,t,ht,te,s,hs,ne,diff,⟨sd,classify s hs ne sd⟩,sr,nq⟩
end ComponentArithmetic

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := padicValNat 2 n
  let P := n.primeFactors
  let v := n.factorization
  let W (p : ℕ) := 1+p^(v p)
  let T := P.filter (fun r => r≠2 ∧ r%3=2)
  let E (p r : ℕ) := (↑((W p).factorization r) : ZMod 2)
  let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ u∈P, E u x≠0 ∧ E u y≠0
  let hit (x p : ℕ) := ∃ r∈T, E p r≠0 ∧ Relation.ReflTransGen R x r
  ∀ S : Finset ℕ, (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) → 2≤S.card →
  ¬((∀ z∈S, 128≤z ∧ S.card+3≤z) ∧ ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
  v 3=1 → a%2=0 → ∀ q∈P, q%3=2 → q%9≠8 → v q=1 →
  (∀ r∈P, r%3=2 → v r%2=1 → r=q) →
  (∃ c, c.Prime ∧ c%3=2 ∧ c∣2^a+1 ∧ (c=q ∨ c∈S)) →
  (∀ c, c.Prime → c%3=2 → c∣2^a+1 → c=q ∨ c∈S) →
  (a%8=4 → 17∈S) → (a%32=16 → 65537∈S) →
  (P.card%2=0 ↔ W q%9=3) →
  (∃ p∈P, p≠q ∧ q∣W p ∧ v p%2=0 ∧ ∀ t : ℕ, 2^t∣v p → 2^(t+1)∣q-1) →
  (∀ z∈S, z^2∣2^a+1 ∨ ∃ p∈P, p≠2 ∧ p≠z ∧ z∣W p) →
  hit q 2 → a≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := padicValNat 2 n
  let P := n.primeFactors
  let v := n.factorization
  let W (p : ℕ) := 1+p^(v p)
  let T := P.filter (fun r => r≠2 ∧ r%3=2)
  let E (p r : ℕ) := (↑((W p).factorization r) : ZMod 2)
  let R (x y : ℕ) := x∈T ∧ y∈T ∧ ∃ u∈P, E u x≠0 ∧ E u y≠0
  let hit (x p : ℕ) := ∃ r∈T, E p r≠0 ∧ Relation.ReflTransGen R x r
  ∀ S : Finset ℕ, (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) → 2≤S.card →
  ¬((∀ z∈S, 128≤z ∧ S.card+3≤z) ∧ ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
  v 3=1 → a%2=0 → ∀ q∈P, q%3=2 → q%9≠8 → v q=1 →
  (∀ r∈P, r%3=2 → v r%2=1 → r=q) →
  (∃ c, c.Prime ∧ c%3=2 ∧ c∣2^a+1 ∧ (c=q ∨ c∈S)) →
  (∀ c, c.Prime → c%3=2 → c∣2^a+1 → c=q ∨ c∈S) →
  (a%8=4 → 17∈S) → (a%32=16 → 65537∈S) →
  (P.card%2=0 ↔ W q%9=3) →
  (∃ p∈P, p≠q ∧ q∣W p ∧ v p%2=0 ∧ ∀ t : ℕ, 2^t∣v p → 2^(t+1)∣q-1) →
  (∀ z∈S, z^2∣2^a+1 ∨ ∃ p∈P, p≠2 ∧ p≠z ∧ z∣W p) →
  (let terminal (p : ℕ) := (∑ r∈T, E p r)≠0 ∧
      ((p=q ∧ q%36=29) ∨ (p%3=1 ∧ v p%2=1 ∧ Even ((W p).factorization 2)))
   ¬hit q 2 ∧ ∃ p∈P, p≠2 ∧ terminal p ∧ hit q p ∧
      ∃ t∈T, E 2 t≠0 ∧ ∃ s∈P, s≠2 ∧ s≠p ∧ terminal s ∧ hit t s ∧ ¬hit q s) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨A,linked⟩ ⟨B,disconnected⟩
  refine ⟨max A B,?_⟩
  intro n hn S hs card gap v3 ev witness incoming
  obtain ⟨q,hq,res3,res9,exp,uniq,seed,allseed,c17,c65537,card9,supplier⟩ := witness
  have four : 4∣q-1 := by
    obtain ⟨p,_,_,_,v,ord⟩ := supplier
    exact ord 1 (Nat.dvd_of_mod_eq_zero v)
  obtain path|separate := ComponentArithmetic.terminal_paths hn v3 ev hq res3 res9 exp four uniq
  · exact (linked n hn S hs card gap v3 ev q hq res3 res9 exp uniq seed allseed c17 c65537
      card9 supplier incoming path).trans (le_max_left _ _)
  · exact (disconnected n hn S hs card gap v3 ev q hq res3 res9 exp uniq seed allseed c17 c65537
      card9 supplier incoming separate).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R2
