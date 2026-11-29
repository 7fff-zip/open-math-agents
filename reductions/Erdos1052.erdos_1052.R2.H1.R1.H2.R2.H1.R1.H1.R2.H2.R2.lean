import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2
-- Credit: @witeg4

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R2


/-- Every simple supplier has a finite ascending chain to a simple prime funded by a nonsimple shift. -/
theorem terminal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let G := fun x y : ℕ => x∈S ∧ y∈S ∧ 2*x≤y+1 ∧ x∣y+1
    ∀ p∈S, ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬ t∣u+1) ∧
      ∃ b∈n.primeFactors, b∉S ∧ t∣1+b^n.factorization b := by
  classical
  intro S G
  have product : (∏ b∈n.primeFactors, (1+b^n.factorization b))=2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have increase {p u : ℕ} (hp : p∈S) (hu : u∈S) (d : p∣u+1) : 2*p≤u+1 := by
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have up := Nat.prime_of_mem_primeFactors (mem_filter.mp hu).1
    have odd := up.eq_two_or_odd.resolve_left (mem_filter.mp hu).2.1
    have co : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (fun div =>
      (mem_filter.mp hp).2.1 (((Nat.dvd_prime pp).mp div).resolve_left (by decide)).symm)
    exact Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd (by omega) d)
  have climb (k : ℕ) : ∀ p∈S, n-p=k → ∃ t∈S, Relation.ReflTransGen G p t ∧
      (∀ u∈S, ¬ t∣u+1) ∧ ∃ b∈n.primeFactors, b∉S ∧ t∣1+b^n.factorization b := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp hk
      by_cases atop : ∀ u∈S, ¬ p∣u+1
      · have pf := (mem_filter.mp hp).1
        have pp := Nat.prime_of_mem_primeFactors pf
        have pd : p ∣ ∏ b∈n.primeFactors,(1+b^n.factorization b) := by
          rw [product]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pf) 2
        obtain ⟨b,hb,d⟩ := (pp.prime.dvd_finsetProd_iff (fun b : ℕ => 1+b^n.factorization b)).mp pd
        have outside : b∉S := by
          intro bs
          have e := (mem_filter.mp bs).2.2
          exact atop b bs (by simpa [e,Nat.add_comm] using d)
        exact ⟨p,hp,.refl,atop,b,hb,outside,d⟩
      · push Not at atop
        obtain ⟨u,hu,d⟩ := atop
        have grow := increase hp hu d
        have pp := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        have ub := Nat.le_of_mem_primeFactors (mem_filter.mp hu).1
        obtain ⟨t,ht,path,rt,source⟩ := ih (n-u) (by omega) u hu rfl
        exact ⟨t,ht,Relation.ReflTransGen.head (show G p u from ⟨hp,hu,grow,d⟩) path,rt,source⟩
  exact fun p hp => climb (n-p) p hp rfl



theorem partial_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {P : Finset ℕ}
    (hP : P⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    (∏ p∈P,(p+1)) ≤ 2 * ∏ p∈P,p := by
  classical
  let f := fun p : ℕ => p^n.factorization p
  let D := n.primeFactors \ P
  have sub : P⊆n.primeFactors := fun _ h => (mem_filter.mp (hP h)).1
  have dc : 0 < ∏ p∈D,f p := prod_pos (fun p hp => pow_pos
    (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hp).1) _)
  have f1 (p) (hp : p∈P) : f p=p := by simp [f,(mem_filter.mp (hP hp)).2.2]
  have base : (∏ p∈P,f p) = ∏ p∈P,p := prod_congr rfl f1
  have shift : (∏ p∈P,(1+f p))=∏ p∈P,(p+1) :=
    prod_congr rfl (fun p hp => by rw [f1 p hp,Nat.add_comm])
  have total : (∏ p∈D,(1+f p))*(∏ p∈P,(p+1)) = 2*n := by
    rw [←shift,show D=n.primeFactors\P from rfl,prod_sdiff sub]
    exact (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have valn : (∏ p∈D,f p)*(∏ p∈P,p) = n := by
    rw [←base,show D=n.primeFactors\P from rfl,prod_sdiff sub]
    exact Nat.prod_factorization_pow_eq_self hn.2.ne'
  have left : (∏ p∈D,f p) ≤ ∏ p∈D,(1+f p) :=
    prod_le_prod' (fun _ _ => by omega)
  apply Nat.le_of_mul_le_mul_left _ dc
  calc
    (∏ p∈D,f p)*(∏ p∈P,(p+1)) ≤ _ := Nat.mul_le_mul_right _ left
    _ = 2*n := total
    _ = (∏ p∈D,f p)*(2*∏ p∈P,p) := by rw [←valn]; ring

/-- Local capacity of any family of simple suppliers and disjoint odd prime targets. -/
theorem root_capacity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P U : Finset ℕ)
    (hP : P⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (dis : Disjoint P U) (oddU : ∀ u∈U, u.Prime ∧ u≠2)
    (supply : ∀ u∈U, ∃ p∈P, u∣p+1) :
    let I := P.filter (fun q => ∃ p∈P, q∣p+1)
    (∏ p∈P,2^(p+1).factorization 2)*(∏ q∈U,q) ≤ 2*(∏ p∈P\I,p) := by
  classical
  intro I
  let weight := fun p : ℕ => 2^(p+1).factorization 2
  let half := fun p : ℕ => (p+1)/weight p
  have pp {p} (h : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hP h)).1,(mem_filter.mp (hP h)).2.1⟩
  have halve (p : ℕ) : weight p*half p=p+1 :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd (p+1) 2)
  have prodHalf : (∏ p∈P,weight p) * (∏ p∈P,half p) = ∏ p∈P,(p+1) := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun p _ => halve p)
  have ip : I ⊆ P := filter_subset _ _
  have both {q} (hq : q∈I∪U) : (q.Prime ∧ q≠2) ∧ ∃ p∈P,q∣p+1 := by
    rcases mem_union.mp hq with hi|hu
    · exact ⟨pp (ip hi),(mem_filter.mp hi).2⟩
    · exact ⟨oddU q hu,supply q hu⟩
  have each {q} (hq : q∈I∪U) : q∣∏ p∈P,half p := by
    obtain ⟨⟨pr,odd⟩,p,hp,d⟩ := both hq
    have not2 : ¬q∣2 := by
      intro d2
      exact odd (((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left pr.ne_one)
    rw [←halve p] at d
    exact dvd_trans ((pr.dvd_mul.mp d).resolve_left (fun dw => not2 (pr.dvd_of_dvd_pow dw))) (dvd_prod_of_mem half hp)
  have disI : Disjoint I U := dis.mono_left ip
  have d := prod_primes_dvd (∏ p∈P,half p) (fun q hq => (both hq).1.1.prime)
    (fun q hq => each hq)
  rw [prod_union disI] at d
  have positiveHalf : 0 < ∏ p∈P,half p := prod_pos (fun p hp => by
    have eq := halve p
    by_contra! z
    have : half p=0 := by omega
    simp [this] at eq)
  have positiveI : 0 < ∏ p∈I,p := prod_pos (fun p hp => (pp (ip hp)).1.pos)
  have raw := (Nat.mul_le_mul_left ((∏ p∈P,2^(p+1).factorization 2)) (Nat.le_of_dvd positiveHalf d)).trans
    (prodHalf.le.trans (partial_abundance hn hP))
  have whole : (∏ p∈P\I,p)*(∏ p∈I,p)=∏ p∈P,p := prod_sdiff ip
  rw [←whole] at raw
  apply Nat.le_of_mul_le_mul_left _ positiveI
  dsimp only [weight] at *
  nlinarith only [raw]



/-- The single copy of each simple prime has one donor and cannot be lifted within its shift. -/
theorem unique_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors.filter (fun x => x≠2 ∧ n.factorization x=1)) :
    ∃ b∈n.primeFactors, p∣1+b^n.factorization b ∧ ¬p^2∣1+b^n.factorization b ∧
      ∀ c∈n.primeFactors, p∣1+c^n.factorization c → c=b := by
  classical
  obtain ⟨pf,p2,pe⟩ := mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors pf
  let w := fun b : ℕ => 1+b^n.factorization b
  let J := n.primeFactors.filter (fun b => p∣w b)
  have nz (b) : w b≠0 := by dsimp [w]; positivity
  have total : (∏ b∈n.primeFactors,w b)=2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have value := congrArg (fun v : ℕ => v.factorization p) total
  change (∏ b∈n.primeFactors,w b).factorization p=(2*n).factorization p at value
  rw [Nat.factorization_prod_apply (fun b _ => nz b),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,
    if_neg (Ne.symm p2),zero_add,pe] at value
  have one : (∑ b∈J,(w b).factorization p)=1 := by
    rw [←value]
    apply sum_subset (filter_subset ..)
    intro b hb absent
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => absent (mem_filter.mpr ⟨hb,d⟩))
  have low : J.card ≤ ∑ b∈J,(w b).factorization p := by
    calc J.card = ∑ _b∈J,1 := by simp
         _ ≤ _ := sum_le_sum (fun b hb => (pr.dvd_iff_one_le_factorization (nz b)).mp (mem_filter.mp hb).2)
  have non : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at one
    simp at one
  have size : J.card=1 := by have := card_pos.mpr non; omega
  obtain ⟨b,eqb⟩ := card_eq_one.mp size
  have bj : b∈J := by simp [eqb]
  obtain ⟨bf,bd⟩ := mem_filter.mp bj
  have val : (w b).factorization p=1 := by simpa only [eqb,sum_singleton] using one
  refine ⟨b,bf,bd,?_,?_⟩
  · intro sq
    have e := (pr.pow_dvd_iff_le_factorization (nz b)).mp sq
    omega
  · intro c cf cd
    exact mem_singleton.mp (eqb ▸ (show c∈J from mem_filter.mpr ⟨cf,cd⟩))


/-- Bound the targets traced through simple primes to a binary donor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let G := fun x y : ℕ => x∈S ∧ y∈S ∧ 2*x≤y+1 ∧ x∣y+1
    let D := R.filter (fun q => 7≤q ∧ 2≤n.factorization q ∧
      (S.filter (fun p => q∣p+1)).card=1 ∧ ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1)
    Erdos1052.IsUnitaryPerfect n → 4≤S.card → Q⊆D →
    (∀ t∈S, ∃ b∈n.primeFactors, t∣1+b^n.factorization b ∧ ¬t^2∣1+b^n.factorization b ∧
      ∀ c∈n.primeFactors, t∣1+c^n.factorization c → c=b) →
    (∀ q∈Q, ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1 ∧
    ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬t∣u+1) ∧ t∣1+2^n.factorization 2) →
    (∀ P : Finset ℕ, P⊆S → ∀ U : Finset ℕ, U⊆Q →
    (∀ q∈U, ∃ p∈P, q∣p+1) →
    let I := P.filter (fun q => ∃ p∈P, q∣p+1)
    (∏ p∈P,2^(p+1).factorization 2) * (∏ q∈U,q) ≤ 2*(∏ t∈P\I,t)) → Q.card≤K

/-- Bound the targets traced through simple primes to a repeated donor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let G := fun x y : ℕ => x∈S ∧ y∈S ∧ 2*x≤y+1 ∧ x∣y+1
    let D := R.filter (fun q => 7≤q ∧ 2≤n.factorization q ∧
      (S.filter (fun p => q∣p+1)).card=1 ∧ ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1)
    Erdos1052.IsUnitaryPerfect n → 4≤S.card → Q⊆D →
    (∀ t∈S, ∃ b∈n.primeFactors, t∣1+b^n.factorization b ∧ ¬t^2∣1+b^n.factorization b ∧
      ∀ c∈n.primeFactors, t∣1+c^n.factorization c → c=b) →
    (∀ q∈Q, ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1 ∧
    ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬t∣u+1) ∧ ¬t∣1+2^n.factorization 2 ∧ ∃ v∈R, t∣1+v^n.factorization v) →
    (∀ P : Finset ℕ, P⊆S → ∀ U : Finset ℕ, U⊆Q →
    (∀ q∈U, ∃ p∈P, q∣p+1) →
    let I := P.filter (fun q => ∃ p∈P, q∣p+1)
    (∏ p∈P,2^(p+1).factorization 2) * (∏ q∈U,q) ≤ 2*(∏ t∈P\I,t)) → Q.card≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨K,hK⟩ ⟨J,hJ⟩
  refine ⟨K+J,?_⟩
  intro n hn
  intro S R hs
  let G := fun x y : ℕ => x∈S ∧ y∈S ∧ 2*x≤y+1 ∧ x∣y+1
  let D := R.filter (fun q => 7≤q ∧ 2≤n.factorization q ∧
    (S.filter (fun p => q∣p+1)).card=1 ∧ ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1)
  let B := D.filter (fun q => ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1 ∧
    ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬t∣u+1) ∧ t∣1+2^n.factorization 2)
  let C := D.filter (fun q => ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1 ∧
    ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬t∣u+1) ∧ ¬t∣1+2^n.factorization 2 ∧ ∃ v∈R, t∣1+v^n.factorization v)
  have cover : D⊆B∪C := by
    intro q hq
    obtain ⟨_,_,_,_,p,hp,low,d,square⟩ := mem_filter.mp hq
    obtain ⟨t,ht,path,top,v,hv,vs,td⟩ := terminal hn p hp
    by_cases bin : t∣1+2^n.factorization 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,p,hp,low,d,square,t,ht,path,top,bin⟩)
    · have v2 : v≠2 := by rintro rfl; exact bin td
      have e : n.factorization v≠1 := fun one => vs (mem_filter.mpr ⟨hv,v2,one⟩)
      have vr : v∈R := mem_filter.mpr ⟨hv,v2,e⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hq,p,hp,low,d,square,t,ht,path,top,bin,v,vr,td⟩)
  have capacities (Q : Finset ℕ) (qd : Q⊆D) : ∀ P : Finset ℕ, P⊆S → ∀ U : Finset ℕ, U⊆Q →
    (∀ q∈U, ∃ p∈P, q∣p+1) →
    let I := P.filter (fun q => ∃ p∈P, q∣p+1)
    (∏ p∈P,2^(p+1).factorization 2) * (∏ q∈U,q) ≤ 2*(∏ t∈P\I,t) := by
    intro P ps U uq donors
    have ur (q) (hu : q∈U) : q∈R := (mem_filter.mp (qd (uq hu))).1
    have dis : Disjoint P U := disjoint_left.mpr (fun _ hp hu =>
      (mem_filter.mp (ur _ hu)).2.2 (mem_filter.mp (ps hp)).2.2)
    have oddU (q) (hu : q∈U) : q.Prime ∧ q≠2 :=
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (ur q hu)).1,(mem_filter.mp (ur q hu)).2.1⟩
    exact root_capacity hn P U ps dis oddU donors
  have bd : B⊆D := filter_subset _ _
  have cd : C⊆D := filter_subset _ _
  have bbound := hK n B hn hs bd (fun _ ht => unique_source hn ht) (fun _ h => (mem_filter.mp h).2) (capacities B bd)
  have cbound := hJ n C hn hs cd (fun _ ht => unique_source hn ht) (fun _ h => (mem_filter.mp h).2) (capacities C cd)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (add_le_add bbound cbound))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2
