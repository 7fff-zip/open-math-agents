import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
Every Mersenne leaf in this even-exponent balance is supplied by another
prime: neither even-power seed has a prime divisor that is 3 modulo 4.
The supplier is unique by squarefreeness. Separate singly supplied leaves
from unordered pairs of leaves at a common supplier. At most 764 singleton
suppliers can spend a factor of three. At all remaining singleton suppliers,
the cofactor k is 2 modulo 6, coprime to 7 and 41, and cannot simultaneously
have k=2u² and k+1=v². The last restriction is a difference-of-squares
obstruction, independent of the unfactored part of 3^764+1. The valuation
charge uses the argument from the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

open Nat Finset
open scoped BigOperators Classical

/-- The surviving uncharged suppliers with exactly one Mersenne child exceeding seven. -/
def H1 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    let leaves := P.filter (fun p => 7<p ∧ ∃ j : ℕ, p+1=2^j)
    (P.filter (fun s => ¬3 ∣ s+1 ∧ ∃ p∈leaves,
      leaves.filter (fun x => x ∣ s+1) = {p} ∧ ∃ k : ℕ,
      s+1=k*p ∧ k%6=2 ∧ ¬7 ∣ k ∧ ¬41 ∣ k ∧
      ¬ ∃ u v : ℕ, k=2*u^2 ∧ k+1=v^2)).card ≤ K

/-- The number of unordered pairs of distinct large Mersenne leaves sharing a supplier. -/
def H2 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    let leaves := P.filter (fun p => 7<p ∧ ∃ j : ℕ, p+1=2^j)
    (∑ s∈P, ((leaves.filter (fun p => p ∣ s+1)).card.choose 2)) ≤ K

theorem mersenne_data {p j : ℕ} (prime : p.Prime) (p3 : 3<p) (hp : p+1=2^j) :
    p%4=3 ∧ p%6=1 ∧ ∃ n : ℕ, 1≤n ∧ j=2*n+1 := by
  have big : 3≤j := by by_contra! h; interval_cases j <;> norm_num at hp <;> omega
  have four : (4:ℕ) ∣ 2^j := pow_dvd_pow 2 (by omega : 2≤j)
  have dvd4 : 4 ∣ p+1 := hp.symm ▸ four
  have no3 : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime prime).mp h with one|eq <;> omega
  have phase (t : ℕ) : 2^t%3=if t%2=0 then 1 else 2 := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have test := congrArg (·%3) hp
  change (p+1)%3=2^j%3 at test
  rw [phase] at test
  split_ifs at test <;> first | omega | exact ⟨by omega,by omega,j/2,by omega,by omega⟩

theorem misses_even_seed {p x e : ℕ} (prime : p.Prime) (p4 : p%4=3) (even : Even e) :
    ¬p ∣ x^e+1 := by
  intro dvd
  let : Fact p.Prime := ⟨prime⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
  push_cast at h
  have eq : (x : ZMod p)^e = -1 := by linear_combination h
  obtain ⟨j,ej⟩ := even
  have sq : IsSquare (-1 : ZMod p) := ⟨(x:ZMod p)^j,by rw [←eq,ej,pow_add]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) p4

theorem pell_obstruction {s p k j : ℕ} (sp : s.Prime) (pp : p.Prime) (p3 : 3<p)
    (leaf : p+1=2^j) (supply : s+1=k*p) : ¬ ∃ u v : ℕ, k=2*u^2 ∧ k+1=v^2 := by
  rintro ⟨u,v,ku,vv⟩
  have up : 0<u := by
    by_contra! h
    have hz : u=0 := by omega
    simp [hz] at ku
    simp [ku] at supply
  obtain ⟨_,_,t,ht,et⟩ := mersenne_data pp p3 leaf
  have powEq : p+1=2^t*2^t*2 := by
    rw [leaf,et,show 2*t+1=t+t+1 by omega,pow_succ,pow_add]
  let x := 2^t*2*u
  have square : x^2=s+v^2 := by
    dsimp [x]
    nlinarith only [supply,ku,vv, congrArg (fun z : ℕ => 2*u^2*z) powEq,
      congrArg (fun z : ℕ => z*p) ku]
  have powBig : 2 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have xBig : 4*u ≤ x := by
    have h := Nat.mul_le_mul_right u (Nat.mul_le_mul_right 2 powBig)
    exact h
  have vSmall : v≤2*u := by
    by_contra! larger
    have h := Nat.pow_le_pow_left (show 2*u+1≤v by omega) 2
    nlinarith only [h,ku,vv,up]
  have fact : (x+v)*(x-v)=s := by rw [←Nat.sq_sub_sq,square]; omega
  exact (Nat.not_prime_mul (by omega : x+v≠1) (by omega : x-v≠1)) (fact ▸ sp)

theorem choose_pair_budget (n : ℕ) : n ≤ (if n=1 then 1 else 0)+2*n.choose 2 := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have pascal := Nat.choose_succ_succ (n+1) 1
      rw [Nat.choose_one_right] at pascal
      change (n+1+1).choose 2 = (n+1)+(n+1).choose 2 at pascal
      rw [if_neg (by omega),zero_add]
      change n+1+1 ≤ 2*((n+1+1).choose 2)
      omega

theorem supplier_capacity {m : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2) (noThree : 3∉P)
    (balance : (2^m+1)*(1+3^764)*(∏ p∈P,(p+1)) = 2^(m+1)*3^764*∏ p∈P,p) :
    ((∏ p∈P,(p+1)) ∣ 2^(m+1)*3^764*∏ p∈P,p) ∧
    (∀ q∈P, ¬q^2 ∣ 2^(m+1)*3^764*∏ p∈P,p) ∧
    ∀ {s t p : ℕ}, s∈P → t∈P → p∈P → p ∣ s+1 → p ∣ t+1 → s=t := by
  classical
  have shiftProd : (∏ p ∈ P, (p+1)) ∣ 2^(m+1)*3^764*∏ p ∈ P, p := by
    rw [←balance]
    exact dvd_mul_left _ _
  have noPower (q : ℕ) (hq : q ∈ P) : ¬q ∣ 3^764 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_three).mp
      ((prime q hq).1.dvd_of_dvd_pow h)
    exact noThree (eq ▸ hq)
  have square (q : ℕ) (hq : q ∈ P) : ¬ q^2 ∣ 2^(m+1)*3^764*∏ p ∈ P, p :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.support_square_not_dvd (fun x hx => ⟨(prime x hx).1,(prime x hx).2,noPower x hx⟩) hq
  have uniqueParent {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hq : q ∈ P)
      (first : q ∣ p+1) (second : q ∣ r+1) : p = r := by
    by_contra ne
    apply square q hq
    apply dvd_trans _ shiftProd
    rw [← mul_prod_erase P (fun v => v+1) hp,pow_two]
    exact Nat.mul_dvd_mul first (second.trans (dvd_prod_of_mem (fun v => v+1)
      (mem_erase.mpr ⟨Ne.symm ne,hr⟩)))
  exact ⟨shiftProd,square,fun hs ht hp => uniqueParent hs ht hp⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨A,oneBound⟩ ⟨B,pairBound⟩
  refine ⟨765+A+2*B,?_⟩
  intro m positive even P prime noThree has41 has7 balance
  let leaves := P.filter (fun p => 7<p ∧ ∃ j : ℕ, p+1=2^j)
  let fiber (s : ℕ) := leaves.filter (fun p => p ∣ s+1)
  let charged := P.filter (fun s => 3 ∣ s+1)
  let certified := P.filter (fun s => ¬3 ∣ s+1 ∧ ∃ p∈leaves,
    fiber s={p} ∧ ∃ k : ℕ, s+1=k*p ∧ k%6=2 ∧ ¬7 ∣ k ∧ ¬41 ∣ k ∧
      ¬ ∃ u v : ℕ, k=2*u^2 ∧ k+1=v^2)
  obtain ⟨shiftProd,square,uniqueParent⟩ := supplier_capacity prime noThree balance
  have chargeBudget : charged.card ≤ 764 := by
    have times := prod_dvd_prod_of_dvd (s:=charged) (fun _ => 3) (fun p : ℕ => p+1)
      (fun p hp => (mem_filter.mp hp).2)
    have power : 3^charged.card ∣ 2^(m+1)*3^764*∏ p ∈ P, p :=
      (by simpa using times : 3^charged.card ∣ ∏ p ∈ charged, (p+1)).trans
        ((prod_dvd_prod_of_subset charged P _ (filter_subset _ _)).trans shiftProd)
    have nprod : ¬ 3 ∣ ∏ p ∈ P, p := by
      intro divides
      obtain ⟨p,hp,dp⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp divides
      exact noThree (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp dp).symm ▸ hp)
    have nbase : ¬ 3 ∣ 2^(m+1) := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => (Nat.prime_three.dvd_mul.mp h).elim nbase nprod)).pow_left charged.card
    have onlyThree : 3^charged.card ∣ (3:ℕ)^764 :=
      cop.dvd_of_dvd_mul_left ((Nat.mul_right_comm (2^(m+1)) (3^764) (∏ p ∈ P, p)) ▸ power)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp onlyThree
  have cover : P.biUnion fiber = leaves := by
    ext p
    constructor
    · intro h
      obtain ⟨s,_,leaf⟩ := mem_biUnion.mp h
      exact (mem_filter.mp leaf).1
    · intro h
      obtain ⟨hp,large,j,mersenne⟩ := mem_filter.mp h
      have four := (mersenne_data (prime p hp).1 (by omega) mersenne).1
      have first := misses_even_seed (x:=2) (prime p hp).1 four (show Even m from ⟨m/2,by omega⟩)
      have fixed := misses_even_seed (x:=3) (prime p hp).1 four (by decide : Even 764)
      have hit : p ∣ (2^m+1)*(1+3^764)*(∏ q∈P,(q+1)) := by
        rw [balance]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
      rcases (prime p hp).1.dvd_mul.mp hit with seed|found
      · rcases (prime p hp).1.dvd_mul.mp seed with binary|ternary
        · exact (first binary).elim
        · exact (fixed (by simpa only [Nat.add_comm 1] using ternary)).elim
      · obtain ⟨s,hs,div⟩ := ((prime p hp).1.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp found
        exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨h,div⟩⟩
  have counting : leaves.card = ∑ s∈P,(fiber s).card := by
    rw [←cover]
    apply card_biUnion
    intro s hs t ht diff
    apply disjoint_left.mpr
    intro p first second
    have ha := mem_filter.mp first
    have hb := mem_filter.mp second
    exact diff (uniqueParent hs ht (mem_filter.mp ha.1).1 ha.2 hb.2)
  have hasFactor : (41:ℕ) ∣ 1+3^764 := by
    rw [show (764:ℕ)=4*191 by decide,pow_mul,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    rw [show 3^4%41=40 by decide]
  have no41 (s : ℕ) (hs : s∈P) : ¬41 ∣ s+1 := by
    intro dv
    have both := Nat.mul_dvd_mul hasFactor (dv.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hs))
    apply square 41 has41
    rw [←balance,Nat.mul_assoc (2^m+1),pow_two]
    exact dvd_mul_of_dvd_right both _
  let singles := P.filter (fun s => (fiber s).card=1)
  have classify : singles ⊆ charged ∪ certified := by
    intro s hs
    obtain ⟨hsP,one⟩ := mem_filter.mp hs
    by_cases spent : 3 ∣ s+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hsP,spent⟩)
    obtain ⟨p,oneLeaf⟩ := card_eq_one.mp one
    have infiber : p∈fiber s := oneLeaf ▸ mem_singleton_self _
    obtain ⟨inLeaves,div⟩ := mem_filter.mp infiber
    obtain ⟨hp,large,j,hj⟩ := mem_filter.mp inLeaves
    obtain ⟨k,eq⟩ := div
    have form : s+1=k*p := eq.trans (Nat.mul_comm p k)
    have data := mersenne_data (prime p hp).1 (by omega) hj
    have sNo3 : ¬3∣s := fun h => noThree
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime s hsP).1).mp h).symm ▸ hsP)
    have oddS := (prime s hsP).1.eq_two_or_odd'.resolve_left (prime s hsP).2
    obtain ⟨u,oddEq⟩ := oddS
    have sOdd : Nat.ModEq 2 s 1 := by change s%2=1; omega
    have sThree : Nat.ModEq 3 s 1 := by
      change s%3=1
      clear oddEq
      omega
    have s6 : s%6=1 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp ⟨sOdd,sThree⟩
    have residues := congrArg (·%6) form
    change (s+1)%6=(k*p)%6 at residues
    rw [Nat.mul_mod,data.2.1,Nat.mul_one,Nat.mod_mod] at residues
    have k6 : k%6=2 := by omega
    have k7 : ¬7 ∣ k := by
      intro h
      have div7 : 7 ∣ s+1 := form ▸ dvd_mul_of_dvd_left h p
      have equal := uniqueParent hsP has41 has7 div7 (by decide : 7 ∣ 41+1)
      exact spent (equal ▸ (by decide : 3 ∣ 41+1))
    have k41 : ¬41 ∣ k := fun h => no41 s hsP (form ▸ dvd_mul_of_dvd_left h p)
    exact mem_union_right _ (mem_filter.mpr ⟨hsP,spent,p,inLeaves,oneLeaf,k,form,k6,k7,k41,
      pell_obstruction (prime s hsP).1 (prime p hp).1 (by omega) hj form⟩)
  have uncharged := oneBound m positive even P prime noThree has41 has7 balance
  change certified.card ≤ A at uncharged
  have cap1 := (card_le_card classify).trans ((card_union_le charged certified).trans
    (Nat.add_le_add chargeBudget uncharged))
  have cap2 := pairBound m positive even P prime noThree has41 has7 balance
  change (∑ s∈P, ((fiber s).card.choose 2)) ≤ B at cap2
  have tally := sum_le_sum (s:=P) (fun s _ => choose_pair_budget (fiber s).card)
  simp only [sum_add_distrib,←mul_sum,sum_boole] at tally
  change (∑ s∈P,(fiber s).card) ≤ singles.card + 2*(∑ s∈P, (fiber s).card.choose 2) at tally
  have all : P.filter (fun p => ∃ j : ℕ, p+1=2^j) ⊆ insert 7 leaves := by
    intro p hp
    obtain ⟨inP,j,eq⟩ := mem_filter.mp hp
    have p3 : 3<p := by
      have h := (prime p inP).1.two_le
      have h2 := (prime p inP).2
      have h3 : p≠3 := fun zero => noThree (zero ▸ inP)
      omega
    obtain ⟨_,_,t,tpos,ofExp⟩ := mersenne_data (prime p inP).1 p3 eq
    have eight : 8≤(2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤j)
    by_cases first : p=7
    · exact mem_insert.mpr (Or.inl first)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨inP,by omega,j,eq⟩)
  have total := (card_le_card all).trans (card_insert_le 7 leaves)
  omega

/-- The two estimates do not strengthen the original uniform-count assertion.
Every singleton injects into the leaves; each supplier-pair count is paid
for by the square of the total leaf count. -/
theorem estimates_of_target (target : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  classical
  obtain ⟨N,cap⟩ := target
  have bounds (m : ℕ) (P : Finset ℕ) (prime : ∀ p∈P, p.Prime ∧ p≠2) (noThree : 3∉P)
      (balance : (2^m+1)*(1+3^764)*(∏ p∈P,(p+1))=2^(m+1)*3^764*∏ p∈P,p)
      (count : (P.filter (fun p => ∃ j : ℕ, p+1=2^j)).card ≤ N) :
      let leaves := P.filter (fun p => 7<p ∧ ∃ j : ℕ, p+1=2^j)
      let F := fun s : ℕ => leaves.filter (fun p => p ∣ s+1)
      (P.filter (fun s => (F s).card=1)).card ≤ N ∧ (∑ s∈P,(F s).card.choose 2) ≤ N^2 := by
    intro leaves F
    obtain ⟨_,_,uniq⟩ := supplier_capacity prime noThree balance
    have sub : leaves ⊆ P.filter (fun p => ∃ j : ℕ, p+1=2^j) := by
      intro p hp
      have mem := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem.1,mem.2.2⟩
    have bounded := (card_le_card sub).trans count
    have total : ∑ s∈P,(F s).card ≤ N := by
      have disjoint : (P : Set ℕ).PairwiseDisjoint F := by
        intro s hs t ht differ
        exact disjoint_left.mpr fun p a b => differ (uniq hs ht
          (mem_filter.mp (mem_filter.mp a).1).1 (mem_filter.mp a).2 (mem_filter.mp b).2)
      rw [←card_biUnion disjoint]
      exact (card_le_card (biUnion_subset.mpr (fun s _ => filter_subset _ _))).trans bounded
    constructor
    · have pick : ∀ s∈P.filter (fun s => (F s).card=1), ∃ p∈leaves, p ∣ s+1 := by
        intro s hs
        obtain ⟨p,eq⟩ := card_eq_one.mp (mem_filter.mp hs).2
        have mem : p∈F s := eq ▸ mem_singleton_self _
        exact ⟨p,(mem_filter.mp mem).1,(mem_filter.mp mem).2⟩
      choose! child membership divides using pick
      apply le_trans _ bounded
      exact card_le_card_of_injOn child membership (fun s hs t ht eq => uniq
        (mem_filter.mp hs).1 (mem_filter.mp ht).1 (mem_filter.mp (membership s hs)).1
        (divides s hs) (eq.symm ▸ divides t ht))
    · calc
        _ ≤ ∑ s∈P,(F s).card*N := by
          apply sum_le_sum
          intro s hs
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
            ((single_le_sum (fun t _ => Nat.zero_le (F t).card) hs).trans total)))
        _ ≤ _ := by rw [←sum_mul,pow_two]; exact Nat.mul_le_mul_right _ total
  constructor
  · refine ⟨N,?_⟩
    intro m hm he P prime noThree has41 has7 balance leaves
    have b := (bounds m P prime noThree balance (cap m hm he P prime noThree has41 has7 balance)).1
    apply le_trans _ b
    apply card_le_card
    intro s hs
    obtain ⟨inP,_,p,_,one,_⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨inP,?_⟩
    change (leaves.filter (fun x => x ∣ s+1)).card = 1
    rw [one,card_singleton]
  · refine ⟨N^2,?_⟩
    intro m hm he P prime noThree has41 has7 balance leaves
    exact (bounds m P prime noThree balance (cap m hm he P prime noThree has41 has7 balance)).2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
