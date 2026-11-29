import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1

/-!
In the normalized 257-source component, every prime congruent to three
modulo four has exactly one donor: the even exponent rules out the dyadic
source, and the squarefree simple support rules out two shifted donors.
Keep the three-mod-four vertices with a same-class path to a Mersenne leaf.
The exact number of leaves is the number of entries from the other odd
residue class plus the sum of the excess child counts at forks. In
particular unary paths contribute zero, regardless of their lengths.

Credit: @eltociear
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1_H1_R2

open Finset
open scoped Classical

/-- A uniform bound on entries from class one into the productive class-three forest. -/
def H1 : Prop :=
  ∀j : ℕ, ∃ M : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    (let t := (257^j).log2
     a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
     (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
       (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
       (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
     (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) →
    let e := fun p q : ℕ => p ∈ X ∧ q ∈ X ∧ p%4=3 ∧ q%4=3 ∧ q ∣ p+1
    let C := X.filter fun p => p%4=3 ∧ ∃ l ∈ X,
      l+1=2^((l+1).factorization 2) ∧ Relation.ReflTransGen e p l
    (C.filter fun q => ∃ p ∈ X, p%4=1 ∧ q ∣ p+1).card ≤ M

/-- A uniform bound on branching in the productive forest. Only children that reach a Mersenne leaf within class three count. -/
def H2 : Prop :=
  ∀j : ℕ, ∃ M : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    (let t := (257^j).log2
     a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
     (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
       (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
       (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
     (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) →
    let e := fun p q : ℕ => p ∈ X ∧ q ∈ X ∧ p%4=3 ∧ q%4=3 ∧ q ∣ p+1
    let C := X.filter fun p => p%4=3 ∧ ∃ l ∈ X,
      l+1=2^((l+1).factorization 2) ∧ Relation.ReflTransGen e p l
    (∑ p ∈ C, ((C.filter fun q => q ∣ p+1).card - 1)) ≤ M

theorem not_source {a q : ℕ} (even : a%2=0) (prime : q.Prime) (cls : q%4=3) :
    ¬ q ∣ 2^a+1 := by
  intro h
  have hmem := Nat.mem_primeFactors.mpr ⟨prime,h,by positivity⟩
  let b := 2^a+1
  have zero : ((2:ZMod b)^a)+1=0 := by
    calc
      _ = ((2^a+1 : ℕ) : ZMod b) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self b
  have eqm : a/2 + a/2 = a := by omega
  have hs : IsSquare (-1 : ZMod b) := by
    refine ⟨2^(a/2), ?_⟩
    rw [← pow_add, eqm]
    linear_combination -zero
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hs cls

theorem donors {X : Finset ℕ} {a b j : ℕ} (even : a%2=0)
    (hx : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (balance : (2^a+1)*(∏p∈X,(p+1))=2^b*257^j*(∏p∈X,p))
    {q : ℕ} (hq : q ∈ X) (cls : q%4=3) :
    ∃! p, p ∈ X ∧ q ∣ p+1 := by
  classical
  obtain ⟨qp,q2,q257⟩ := hx q hq
  have qdiv : q ∣ ∏ p ∈ X, p := dvd_prod_of_mem id hq
  have lhs : q ∣ (2^a+1)*(∏p∈X,(p+1)) := balance.symm ▸ dvd_mul_of_dvd_right qdiv _
  have hshift := (qp.dvd_mul.mp lhs).resolve_left (not_source even qp cls)
  obtain ⟨p,hp,dp⟩ := (qp.prime.dvd_finsetProd_iff (fun v : ℕ => v+1)).mp hshift
  refine ⟨p,⟨hp,dp⟩,?_⟩
  rintro r ⟨hr,dr⟩
  by_contra ne
  have twice : q*q ∣ ∏ t ∈ X, (t+1) := by
    rw [← Finset.mul_prod_erase X (fun v => v+1) hp]
    exact Nat.mul_dvd_mul dp (dr.trans (dvd_prod_of_mem (fun v => v+1)
      (mem_erase.mpr ⟨ne,hr⟩)))
  have right : q*q ∣ 2^b*257^j*(∏t∈X,t) := balance ▸ dvd_mul_of_dvd_right twice _
  have split : 2^b*257^j*(∏t∈X,t) = q*(2^b*257^j*∏t∈X.erase q,t) := by
    rw [← Finset.mul_prod_erase X (fun t => t) hq]
    change _ * (q * _) = _
    ring
  rw [split,mul_dvd_mul_iff_left qp.ne_zero] at right
  rcases qp.dvd_mul.mp right with seeds | rest
  · rcases qp.dvd_mul.mp seeds with d | d
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow d))
    · exact q257 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 257)).mp (qp.dvd_of_dvd_pow d))
  · obtain ⟨w,hw,dw⟩ := (qp.prime.dvd_finsetProd_iff id).mp rest
    exact (mem_erase.mp hw).1 ((Nat.prime_dvd_prime_iff_eq qp (hx w (mem_erase.mp hw).2).1).mp dw).symm

theorem leaf_identity {X : Finset ℕ} {a b j : ℕ} (even : a%2=0)
    (hx : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (balance : (2^a+1)*(∏p∈X,(p+1))=2^b*257^j*(∏p∈X,p)) :
  let e := fun p q : ℕ => p ∈ X ∧ q ∈ X ∧ p%4=3 ∧ q%4=3 ∧ q ∣ p+1
  let C := X.filter fun p => p%4=3 ∧ ∃ l ∈ X,
      l+1=2^((l+1).factorization 2) ∧ Relation.ReflTransGen e p l
  (X.filter fun p => p+1=2^((p+1).factorization 2)).card = (C.filter fun q => ∃ p ∈ X, p%4=1 ∧ q ∣ p+1).card + (∑ p ∈ C, ((C.filter fun q => q ∣ p+1).card - 1)) := by
  classical
  intro e C
  let leaf := fun p : ℕ => p+1=2^((p+1).factorization 2)
  let enter := fun q : ℕ => ∃ p ∈ X, p%4=1 ∧ q ∣ p+1
  let out := fun p => (C.filter fun q => q ∣ p+1).card
  let inc := fun q => (C.filter fun p => q ∣ p+1).card
  have three (q : ℕ) (hq : q ∈ X) (h : leaf q) : q%4=3 := by
    let k := (q+1).factorization 2
    change q+1=2^k at h
    have low := (hx q hq).1.two_le
    have hk : 2 ≤ k := by
      by_contra! hk
      interval_cases k <;> norm_num at h <;> omega
    have h4 : 4 ∣ 2^k := pow_dvd_pow 2 hk
    rw [← h] at h4
    omega
  have leafset : X.filter leaf = C.filter leaf := by
    ext q
    constructor
    · intro h
      obtain ⟨hq,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,three q hq hl,q,hq,hl,.refl⟩,hl⟩
    · intro h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have outgoing (p : ℕ) (hp : p ∈ C) : out p + (if leaf p then 1 else 0) = 1+(out p-1) := by
    obtain ⟨px,pc,l,lx,hl,path⟩ := mem_filter.mp hp
    by_cases isleaf : leaf p
    · have z : out p = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨qc,div⟩ := mem_filter.mp hq
        have qx := (mem_filter.mp qc).1
        change p+1=2^((p+1).factorization 2) at isleaf
        rw [isleaf] at div
        exact (hx q qx).2.1 ((Nat.prime_dvd_prime_iff_eq (hx q qx).1 Nat.prime_two).mp
          ((hx q qx).1.dvd_of_dvd_pow div))
      simp [z,isleaf]
    · have pos : 0 < out p := by
        apply card_pos.mpr
        rcases path.cases_head with eq | ⟨q,pq,ql⟩
        · exact (isleaf (eq.symm ▸ hl)).elim
        · exact ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨pq.2.1,pq.2.2.2.1,l,lx,hl,ql⟩,pq.2.2.2.2⟩⟩
      simp only [if_neg isleaf,add_zero]
      omega
  have incoming (q : ℕ) (hq : q ∈ C) : inc q + (if enter q then 1 else 0) = 1 := by
    obtain ⟨qx,qc,l,lx,hl,path⟩ := mem_filter.mp hq
    obtain ⟨p,⟨px,dp⟩,uniq⟩ := donors even hx balance qx qc
    by_cases cls : p%4=1
    · have ent : enter q := ⟨p,px,cls,dp⟩
      have z : inc q = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨rc,dr⟩ := mem_filter.mp hr
        obtain ⟨rx,rcls,_⟩ := mem_filter.mp rc
        have eq := uniq r ⟨rx,dr⟩
        omega
      simp [z,ent]
    · have pc : p%4=3 := by
        obtain ⟨v,hv⟩ := (hx p px).1.odd_of_ne_two (hx p px).2.1
        omega
      have pm : p ∈ C := mem_filter.mpr ⟨px,pc,l,lx,hl,
        path.head (show e p q from ⟨px,qx,pc,qc,dp⟩)⟩
      have one : inc q = 1 := by
        apply card_eq_one_iff_existsUnique.mpr
        refine ⟨p,mem_filter.mpr ⟨pm,dp⟩,?_⟩
        intro r hr
        exact uniq r ⟨(mem_filter.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
      have nent : ¬ enter q := by
        rintro ⟨r,rx,rc,dr⟩
        have eq := uniq r ⟨rx,dr⟩
        omega
      simp [one,nent]
  have arrows : ∑ p ∈ C, out p = ∑ q ∈ C, inc q :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p q : ℕ => q ∣ p+1)
  have totals := sum_congr rfl outgoing
  have entries := sum_congr rfl incoming
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at totals entries
  change (X.filter leaf).card = (C.filter enter).card + ∑ p ∈ C, (out p-1)
  rw [leafset]
  have leaves : (∑ x ∈ C, if leaf x then 1 else 0 : ℕ) = (C.filter leaf).card :=
    Finset.sum_boole leaf C
  have starts : (∑ x ∈ C, if enter x then 1 else 0 : ℕ) = (C.filter enter).card :=
    Finset.sum_boole enter C
  omega

theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro j <;> obtain ⟨K, bound⟩ := parent j <;>
    refine ⟨K, ?_⟩ <;> intro a X h <;>
    have h16 : a%16=8 := h.1 <;>
    have total := bound a X h <;>
    rw [leaf_identity (show a%2=0 by omega) h.2.2.1 h.2.2.2.2] at total
  · exact (Nat.le_add_right _ _).trans total
  · exact (Nat.le_add_left _ _).trans total

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 j
  obtain ⟨K,hK⟩ := h1 j
  obtain ⟨B,hB⟩ := h2 j
  refine ⟨K+B,?_⟩
  intro a X h
  have a16 : a%16=8 := h.1
  rw [leaf_identity (show a%2=0 by omega) h.2.2.1 h.2.2.2.2]
  exact Nat.add_le_add (hK a X h) (hB a X h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1_H1_R2
