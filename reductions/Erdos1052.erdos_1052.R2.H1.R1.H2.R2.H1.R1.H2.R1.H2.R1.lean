import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1

/-! A prime q cannot have both 2q−1 and 4q−1 as simple suppliers: one is
divisible by 3. The only double occurrence below 8q therefore includes
6q−1. These distinct suppliers each spend one unit of the ternary
valuation. Above q=5, the possible partner imposes a further sieve
modulo 30. The remaining targets have exactly one or no supplier below
8q. Pure supply is tested by absence from the outside unitary factors,
using the product identity and the saturation split in @mattdorman’s
parent #57576. Note #302005 gives the order-only 4q bound and note
#308041 records the exact external-factor criterion. The ordinary
count alone does not bound the number of
distinct q uniformly. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let U := ∏r∈n.primeFactors \ S,(1+r^n.factorization r)
    4≤S.card → 3^2∣n →
    (n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣U ∧ 6*q-1∈S ∧
      (((q%30=7 ∨ q%30=19) ∧ 2*q-1∈S) ∨ ((q%30=17 ∨ q%30=23) ∧ 4*q-1∈S)))).card≤K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let U := ∏r∈n.primeFactors \ S,(1+r^n.factorization r)
    4≤S.card → 
    (n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣U ∧
      (S.filter (fun p => q∣p+1 ∧ p+1<8*q)).card=1 ∧ ∃p∈S, q∣p+1 ∧ 8*q≤p+1)).card≤K

def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let U := ∏r∈n.primeFactors \ S,(1+r^n.factorization r)
    4≤S.card → 
    (n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣U ∧
      (∀p∈S, q∣p+1 → 8*q≤p+1) ∧ 2≤(S.filter (fun p => q∣p+1)).card)).card≤K

theorem separated_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏r∈n.primeFactors \ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+r^n.factorization r)) * (∏p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(p+1)) = 2*n := by
  obtain ⟨hp,balance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hp.ne'] at balance
  have part := prod_sdiff (s₂:=n.primeFactors) (f:=fun p => 1+p^n.factorization p)
    (show (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) ⊆ n.primeFactors from filter_subset _ _)
  have simpRow : (∏p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+p^n.factorization p)) = ∏p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(p+1) :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2,pow_one,add_comm]
  simpa only [simpRow] using part.trans balance

theorem pure_iff_no_external {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pq : q.Prime) (q2 : q≠2) :
    (n.factorization q = ∑p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1),(p+1).factorization q) ↔
    ¬q∣(∏r∈n.primeFactors \ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+r^n.factorization r)) := by
  let S := (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
  let U := (∏r∈n.primeFactors \ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+r^n.factorization r))
  have unz : U≠0 := prod_ne_zero_iff.mpr (fun p hp => by dsimp; positivity)
  have pnz : (∏p∈S,(p+1))≠0 := prod_ne_zero_iff.mpr (fun p hp => by omega)
  have e := congrArg (fun x : ℕ => x.factorization q) (separated_product hn)
  change (U*(∏p∈S,(p+1))).factorization q=(2*n).factorization q at e
  have nd : ¬q∣2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
  rw [Nat.factorization_mul unz pnz,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add,Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p),
    Finsupp.finsetSum_apply] at e
  change U.factorization q+(∑p∈S,(p+1).factorization q)=n.factorization q at e
  have filterSum : (∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q) = ∑p∈S,(p+1).factorization q := by
    refine sum_subset (filter_subset _ _) (fun p hp outside => ?_)
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => outside (mem_filter.mpr ⟨hp,hd⟩))
  change (n.factorization q = ∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q) ↔ ¬q∣U
  rw [filterSum]
  constructor
  · intro equality d
    have := pq.factorization_pos_of_dvd unz d
    omega
  · intro outside
    rw [Nat.factorization_eq_zero_of_not_dvd outside,zero_add] at e
    exact e.symm

theorem ordered_rows {n q : ℕ} (pq : q.Prime) (large : 5≤q)
    (double : 2≤((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1)).card) :
    ∃a∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)), ∃b∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)), a<b ∧ 2*q∣a+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1)).card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  have pair : ∃u∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)), ∃v∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)), u<v ∧ q∣u+1 ∧ q∣v+1 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨a,ha,b,hb,lt,da,db⟩
    · exact ⟨b,hb,a,ha,gt,db,da⟩
  obtain ⟨a,ha,b,hb,lt,da,db⟩ := pair
  have even_donor (x : ℕ) (hx : x∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) (hd : q∣x+1) : 2*q∣x+1 := by
    obtain ⟨hp,x2,_⟩ := mem_filter.mp hx
    have ox := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two x2
    have cop := (Nat.coprime_primes Nat.prime_two pq).mpr (by omega)
    apply cop.mul_dvd_of_dvd_of_dvd _ hd
    exact Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp ox;omega)
  have ea := even_donor a ha da
  have eb := even_donor b hb db
  obtain ⟨u,hu⟩ := ea
  obtain ⟨v,hv⟩ := eb
  have uv : u<v := by by_contra! bad; have := Nat.mul_le_mul_left (2*q) bad;omega
  have up : 0<u := by
    by_contra! bad
    have uz : u=0 := by omega
    rw [uz,mul_zero] at hu
    omega
  have h := Nat.mul_le_mul_left (2*q) (by omega : 2≤v)
  exact ⟨a,ha,b,hb,lt,⟨u,hu⟩,⟨v,hv⟩,by nlinarith⟩

theorem target_iff {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    q∈(
    let S := (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    let R := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q≠1)
    R.filter (fun q => 5≤q ∧ 2≤n.factorization q ∧ 2≤(S.filter (fun p => q∣p+1)).card ∧
      (S.filter (fun p => q∣p+1)).card≤n.factorization q ∧
      n.factorization q = ∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q ∧
      ∃a∈S, ∃b∈S, a<b ∧ 2*q∣a+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1)) ↔ q∈n.primeFactors ∧ 5≤q ∧ ¬q∣(∏r∈n.primeFactors \ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+r^n.factorization r)) ∧
      2≤((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1)).card := by
  constructor
  · intro h
    obtain ⟨hr,five,_,two,_,sat,_⟩ := mem_filter.mp h
    obtain ⟨hq,q2,_⟩ := mem_filter.mp hr
    exact ⟨hq,five,(pure_iff_no_external hn (Nat.prime_of_mem_primeFactors hq) q2).mp sat,two⟩
  · rintro ⟨hq,five,ext,two⟩
    have pq := Nat.prime_of_mem_primeFactors hq
    have sat := (pure_iff_no_external hn pq (by omega)).mpr ext
    have count : ((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1)).card≤n.factorization q := by
      rw [sat]
      calc
        _ = ∑_p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1),1 := by simp
        _ ≤ _ := sum_le_sum fun p hp =>
          (pq.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (mem_filter.mp hp).2
    have e := two.trans count
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,by omega,by omega⟩,five,e,two,count,sat,ordered_rows pq five two⟩

theorem near_forms {n p q : ℕ} (pq : q.Prime) (five : 5≤q) (hp : p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)))
    (dv : q∣p+1) (near : p+1<8*q) :
    p=6*q-1 ∨ (q%3=1 ∧ p=2*q-1) ∨ (q%3=2 ∧ p=4*q-1) := by
  obtain ⟨hm,p2,_⟩ := mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors hm
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two p2)
  have nd : ¬3∣q := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp d;omega
  have qmod : q%3≠0 := fun e => nd (Nat.dvd_of_mod_eq_zero e)
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd := ((Nat.coprime_primes Nat.prime_two pq).mpr (by omega)).mul_dvd_of_dvd_of_dvd even dv
  obtain ⟨k,eq⟩ := hd
  have pk : 0<k := by
    by_contra! bad
    have z : k=0 := by omega
    rw [z,mul_zero] at eq
    omega
  have k4 : k<4 := by
    by_contra! big
    have := Nat.mul_le_mul_left (2*q) big
    nlinarith
  have size : 3<p := by have := Nat.mul_le_mul_left (2*q) (show 1≤k by omega);nlinarith
  have p3 : p%3≠0 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero e);omega
  interval_cases k <;> omega

theorem second_supplier {n q a b : ℕ} (pq : q.Prime) (hq : 5≤q)
    (ha : a∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) (hb : b∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) (da : q∣a+1) (db : q∣b+1)
    (hab : a<b) : 6*q≤b+1 := by
  by_contra! short
  have af := near_forms pq hq ha da (by omega)
  have bf := near_forms pq hq hb db (by omega)
  rcases af with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases bf with j|⟨j₁,j₂⟩|⟨j₁,j₂⟩ <;> omega

theorem tight_pair {n q : ℕ} (pq : q.Prime) (seven : 7≤q)
    (two : 2≤((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1 ∧ p+1<8*q)).card) :
    6*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) ∧ (((q%30=7 ∨ q%30=19) ∧ 2*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) ∨
                           ((q%30=17 ∨ q%30=23) ∧ 4*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)))) := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp (show 1<((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1 ∧ p+1<8*q)).card by omega)
  obtain ⟨ps,pd,pb⟩ := mem_filter.mp hp
  obtain ⟨rs,rd,rb⟩ := mem_filter.mp hr
  have pf := near_forms pq (by omega) ps pd pb
  have rf := near_forms pq (by omega) rs rd rb
  have short : 6*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) ∧
      ((q%3=1 ∧ 2*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) ∨ (q%3=2 ∧ 4*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)))) := by
    rcases pf with h|⟨modp,h⟩|⟨modp,h⟩ <;> rcases rf with g|⟨modr,g⟩|⟨modr,g⟩ <;>
      subst p <;> subst r <;> first | omega | tauto
  have qodd := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  have q5 : q%5≠0 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pq).mp (Nat.dvd_of_mod_eq_zero e);omega
  have free {z : ℕ} (hz : z∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) (big : 5<z) : z%5≠0 := fun e => by
    have pz := Nat.prime_of_mem_primeFactors (mem_filter.mp hz).1
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pz).mp (Nat.dvd_of_mod_eq_zero e);omega
  have six := free short.1 (by omega)
  refine ⟨short.1,?_⟩
  rcases short.2 with ⟨m,h⟩|⟨m,h⟩
  · have two := free h (by omega)
    exact Or.inl ⟨by omega,h⟩
  · have four := free h (by omega)
    refine Or.inr ⟨?_,h⟩
    have bound := Nat.mod_lt q (by decide : 0 < 30)
    interval_cases idx : q%30 <;> omega

theorem ternary_row_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ((n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => p%3=2)).card≤n.factorization 3 := by
  let S := (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
  let C := S.filter (fun p => p%3=2)
  have div : 3^C.card∣2*n := by
    rw [←separated_product hn,←prod_const]
    refine ((prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset C S (fun p => p+1) (filter_subset _ _))).trans (dvd_mul_left _ _)
    intro p hp
    have mod := (mem_filter.mp hp).2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have budget := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := hn.2;omega : 2*n≠0)).mp div
  simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] using budget

theorem six_shift_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {Q : Finset ℕ}
    (fit : ∀ q∈Q, 1≤q ∧ 6*q-1∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))) : Q.card≤n.factorization 3 := by
  apply le_trans ?_ (ternary_row_budget hn)
  apply card_le_card_of_injOn (fun q => 6*q-1)
  · intro q hq
    obtain ⟨large,hs⟩ := fit q hq
    exact mem_filter.mpr ⟨hs,by change (6*q-1)%3=2; omega⟩
  · intro x hx y hy eq
    have xl := (fit x hx).1
    have yl := (fit y hy).1
    change 6*x-1=6*y-1 at eq
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨T,hT⟩ ⟨U,hU⟩ ⟨V,hV⟩
  refine ⟨T+U+V+2,?_⟩
  intro n hn
  dsimp only
  intro four
  let targets : Finset ℕ :=
    let S := (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    let R := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q≠1)
    R.filter (fun q => 5≤q ∧ 2≤n.factorization q ∧ 2≤(S.filter (fun p => q∣p+1)).card ∧
      (S.filter (fun p => q∣p+1)).card≤n.factorization q ∧
      n.factorization q = ∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q ∧
      ∃a∈S, ∃b∈S, a<b ∧ 2*q∣a+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1)
  let S := (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
  let ext := (∏r∈n.primeFactors \ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)),(1+r^n.factorization r))
  let near := fun q : ℕ => S.filter (fun p => q∣p+1 ∧ p+1<8*q)
  let tight := n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣ext ∧ 6*q-1∈S ∧
    (((q%30=7 ∨ q%30=19) ∧ 2*q-1∈S) ∨ ((q%30=17 ∨ q%30=23) ∧ 4*q-1∈S)))
  let one := n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣ext ∧ (near q).card=1 ∧ ∃p∈S,q∣p+1 ∧ 8*q≤p+1)
  let none := n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣ext ∧
    (∀p∈S,q∣p+1 → 8*q≤p+1) ∧ 2≤(S.filter (fun p => q∣p+1)).card)
  have tc : tight.card≤T+1 := by
    by_cases square : 3^2∣n
    · have t : tight.card≤T := hT n hn four square
      omega
    · have oneE : n.factorization 3≤1 := by
        by_contra! big
        exact square ((Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr big)
      have mapped : tight.card≤n.factorization 3 := by
        apply six_shift_count hn
        intro q hq
        obtain ⟨_,large,_,h,_⟩ := mem_filter.mp hq
        exact ⟨by omega,h⟩
      have le := mapped.trans oneE
      omega
  have uc : one.card≤U := hU n hn four
  have vc : none.card≤V := hV n hn four
  have cover : targets ⊆ (({5}∪tight)∪one)∪none := by
    intro q hq
    obtain ⟨hm,five,out,donors⟩ := (target_iff hn).mp hq
    have pq := Nat.prime_of_mem_primeFactors hm
    by_cases seven : 7≤q
    · by_cases two : 2≤(near q).card
      · obtain ⟨six,partner⟩ := tight_pair pq seven two
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,seven,out,six,partner⟩)))
      · by_cases positive : (near q).Nonempty
        · have low := card_pos.mpr positive
          have far : ∃p∈S,q∣p+1 ∧ 8*q≤p+1 := by
            by_contra bad
            have into : S.filter (fun p => q∣p+1) ⊆ near q := by
              intro p hp
              obtain ⟨hs,hd⟩ := mem_filter.mp hp
              exact mem_filter.mpr ⟨hs,hd,by by_contra! nope;exact bad ⟨p,hs,hd,nope⟩⟩
            exact two (donors.trans (card_le_card into))
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,seven,out,by omega,far⟩))
        · have far : ∀p∈S,q∣p+1 → 8*q≤p+1 := by
            intro p hp hd
            by_contra! small
            exact positive ⟨p,mem_filter.mpr ⟨hp,hd,small⟩⟩
          exact mem_union_right _ (mem_filter.mpr ⟨hm,seven,out,far,donors⟩)
    · have odd := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
      have eq : q=5 := by omega
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq)))
  change (targets).card≤_
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h1 := card_union_le ({5}∪tight) one
  have h2 := card_union_le ({5}:Finset ℕ) tight
  simp only [card_singleton] at h2
  omega

theorem necessary (bound : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1.H2) : H1 ∧ H2 ∧ H3 := by
  classical
  obtain ⟨K,hK⟩ := bound
  refine ⟨⟨K,?_⟩,⟨K,?_⟩,⟨K,?_⟩⟩ <;> intro n hn <;> dsimp only <;> intro four
  · intro _
    refine (card_le_card ?_).trans (hK n hn four)
    intro q hq
    obtain ⟨hm,seven,out,six,partner⟩ := mem_filter.mp hq
    apply (target_iff hn).mpr
    refine ⟨hm,by omega,out,?_⟩
    apply Nat.succ_le_of_lt
    apply one_lt_card.mpr
    have d6 : q∣(6*q-1)+1 := by rw [show (6*q-1)+1=6*q by omega];exact dvd_mul_left _ _
    rcases partner with ⟨_,short⟩|⟨_,short⟩
    · have d2 : q∣(2*q-1)+1 := by rw [show (2*q-1)+1=2*q by omega];exact dvd_mul_left _ _
      exact ⟨2*q-1,mem_filter.mpr ⟨short,d2⟩,6*q-1,mem_filter.mpr ⟨six,d6⟩,by omega⟩
    · have d4 : q∣(4*q-1)+1 := by rw [show (4*q-1)+1=4*q by omega];exact dvd_mul_left _ _
      exact ⟨4*q-1,mem_filter.mpr ⟨short,d4⟩,6*q-1,mem_filter.mpr ⟨six,d6⟩,by omega⟩
  · refine (card_le_card ?_).trans (hK n hn four)
    intro q hq
    obtain ⟨hm,seven,out,one,y,hy,yd,ybig⟩ := mem_filter.mp hq
    apply (target_iff hn).mpr
    refine ⟨hm,by omega,out,?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (one ▸ (by decide : 0<1))
    obtain ⟨xs,xd,xsmall⟩ := mem_filter.mp hx
    exact Nat.succ_le_of_lt (one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨xs,xd⟩,y,mem_filter.mpr ⟨hy,yd⟩,by omega⟩)
  · refine (card_le_card ?_).trans (hK n hn four)
    intro q hq
    obtain ⟨hm,seven,out,_,two⟩ := mem_filter.mp hq
    exact (target_iff hn).mpr ⟨hm,by omega,out,two⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
