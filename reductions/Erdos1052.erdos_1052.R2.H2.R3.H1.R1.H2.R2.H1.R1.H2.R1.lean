import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Width of the marked shift forest via terminal unary paths. The high-edge order and unique-parent theorem come from the ancestor of PR 63234. The odd-part product budget is due to the R2.H2.R3 ancestors. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1_H2_R1
open Finset Relation
open scoped Classical

/-- Two paths to a common descendant have comparable starting vertices. -/
lemma merge_paths {E : ℕ → ℕ → Prop}
    (unique : ∀ {p q x}, E p x → E q x → p=q) {x y z : ℕ}
    (a : ReflTransGen E x z) (b : ReflTransGen E y z) :
    ReflTransGen E x y ∨ ReflTransGen E y x := by
  induction a generalizing y with
  | refl => exact Or.inr b
  | @tail m n path last ih =>
    rcases b.cases_tail with eq|⟨j,way,edge⟩
    · exact Or.inl (eq ▸ path.tail last)
    · exact ih (unique edge last ▸ way)

lemma intersect_edges {E : ℕ → ℕ → Prop}
    (unique : ∀ {p q x}, E p x → E q x → p=q) {e f : ℕ×ℕ} {z : ℕ}
    (he : E e.1 e.2) (hf : E f.1 f.2)
    (pe : ReflTransGen E e.2 z) (pf : ReflTransGen E f.2 z) :
    e=f ∨ ReflTransGen E e.2 f.1 ∨ ReflTransGen E f.2 e.1 := by
  have peel {a b : ℕ×ℕ} (ha : E a.1 a.2) (hb : E b.1 b.2)
      (w : ReflTransGen E a.2 b.2) : a=b ∨ ReflTransGen E a.2 b.1 := by
    rcases w.cases_tail with eq|⟨j,path,edge⟩
    · exact Or.inl (Prod.ext (unique ha (eq ▸ hb)) eq.symm)
    · exact Or.inr (unique edge hb ▸ path)
  rcases merge_paths (E:=E) @unique pe pf with a|b
  · rcases peel he hf a with eq|path
    exact Or.inl eq
    exact Or.inr (Or.inl path)
  · rcases peel hf he b with eq|path
    exact Or.inl eq.symm
    exact Or.inr (Or.inr path)

/-- Distinct incomparable edges use distinct representatives in any descendant cover. -/
lemma charge_antichain {E : ℕ → ℕ → Prop} (A : Finset (ℕ×ℕ)) (D : Finset ℕ)
    (unique : ∀ {p q x}, E p x → E q x → p=q)
    (edges : ∀e∈A,E e.1 e.2)
    (anti : ∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1)
    (supply : ∀e∈A,∃z∈D,ReflTransGen E e.2 z) : A.card≤D.card := by
  classical
  choose! rep mem path using supply
  apply card_le_card_of_injOn (f:=rep) (fun e he => mem e he)
  intro e he f hf same
  rcases intersect_edges (E:=E) (e:=e) (f:=f) @unique (edges e he) (edges f hf) (path e he) (same ▸ path f hf) with eq|ef|fe
  · exact eq
  · by_contra ne; exact anti e he f hf ne ef
  · by_contra ne; exact anti f hf e he (Ne.symm ne) fe

/-- A unary path to a leaf contains all descendants of its starting point. -/
lemma rigid_path {E U : ℕ → ℕ → Prop}
    (sub : ∀ {x y}, U x y → E x y) (rigid : ∀ {x y z}, U x y → E x z → y=z)
    {s m : ℕ} (trace : ReflTransGen U s m) (leaf : ∀z,¬E m z) :
    ∀ {x}, ReflTransGen E s x →
      ReflTransGen E x m ∧ ∀ {i j}, E x i → E x j → i=j := by
  induction trace using ReflTransGen.head_induction_on with
  | refl =>
    intro x path
    have eq := (reflTransGen_iff_eq leaf).mp path
    subst x
    exact ⟨.refl,fun hi => (leaf _ hi).elim⟩
  | @head s t edge tail ih =>
    intro x path
    rcases path.cases_head with eq|⟨j,ej,rest⟩
    · subst x
      exact ⟨(ReflTransGen.mono (fun _ _ h => sub h) _ _ tail).head (sub edge),
        fun hi hj => (rigid edge hi).symm.trans (rigid edge hj)⟩
    · exact ih (rigid edge ej ▸ rest)

lemma terminal_packing {E U : ℕ → ℕ → Prop} (M : Finset ℕ) (P : Finset (ℕ×ℕ))
    (sub : ∀ {x y}, U x y → E x y) (rigid : ∀ {x y z}, U x y → E x z → y=z)
    (forks : ∀e∈P, ∃i j, E e.1 i ∧ E e.1 j ∧ i≠j)
    (cert : ∀m∈M,(∀z,¬E m z) ∧ ∃ e∈P, ReflTransGen U e.2 m) :
    ∃ A⊆P, (∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1) ∧ M.card≤A.card := by
  classical
  choose! which mem trace using fun m hm => (cert m hm).2
  refine ⟨M.image which,?_,?_,?_⟩
  · exact image_subset_iff.mpr mem
  · intro e he f hf _ down
    obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hf
    obtain ⟨i,j,ei,ej,ne⟩ := forks _ (mem n hn)
    exact ne ((rigid_path (E:=E) (U:=U) @sub @rigid (trace m hm) (cert m hm).1 down).2 ei ej)
  · apply card_le_card_of_injOn (f:=which) (fun x hx => mem_image_of_mem which hx)
    intro m hm n hn eq
    have w : ReflTransGen E (which m).2 n := by
      rw [eq]
      exact ReflTransGen.mono (fun _ _ h => sub h) _ _ (trace n hn)
    have back := (rigid_path (E:=E) (U:=U) @sub @rigid (trace m hm) (cert m hm).1 w).1
    exact (reflTransGen_iff_eq (cert n hn).1).mp back

/-- At a later fork start again at a smaller child. A unary step extends the current arm. -/
lemma find_charge {E U : ℕ → ℕ → Prop} {S D : Finset ℕ} {P : Finset (ℕ×ℕ)}
    {L : ℕ → Prop} (edge : ∀ {x y}, E x y → y∈S ∧ y<x)
    (sub : ∀ {x y}, U x y → E x y)
    (progress : ∀x∈S, x∈D ∨ L x ∨ (∃y,U x y) ∨ ∃y,E x y ∧ (y∈D ∨ (x,y)∈P)) :
    ∀ x∈S, ∀e∈P, ReflTransGen U e.2 x →
      ∃z, ReflTransGen E x z ∧
        (z∈D ∨ z∈S ∧ L z ∧ ∃ f∈P, ReflTransGen U f.2 z) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx e he arm
    rcases progress x hx with bad|terminal|⟨y,u⟩|⟨y,j,v⟩
    · exact ⟨x,.refl,Or.inl bad⟩
    · exact ⟨x,.refl,Or.inr ⟨hx,terminal,e,he,arm⟩⟩
    · obtain ⟨z,path,done⟩ := ih y (edge (sub u)).2 (edge (sub u)).1 e he (arm.tail u)
      exact ⟨z,path.head (sub u),done⟩
    · rcases v with bad|root
      · exact ⟨y,.single j,Or.inl bad⟩
      · obtain ⟨z,path,done⟩ := ih y (edge j).2 (edge j).1 (x,y) root .refl
        exact ⟨z,path.head j,done⟩

/-- A terminal congruence propagates backwards along the unary part of a path. -/
lemma refine_trace {U : ℕ → ℕ → Prop} {V : ℕ → ℕ → Prop} {R : ℕ → Prop}
    (liftStep : ∀{x y}, U x y → R y → R x ∧ V x y) {x m : ℕ}
    (path : ReflTransGen U x m) (endClass : R m) : R x ∧ ReflTransGen V x m := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨endClass,.refl⟩
  | head edge _ ih =>
    obtain ⟨h,j⟩ := liftStep edge ih.1
    exact ⟨h,ih.2.head j⟩

lemma width_bounds {E U V : ℕ → ℕ → Prop} (S D : Finset ℕ) (P : Finset (ℕ×ℕ))
    (A0 L R : ℕ → Prop) (anchors : ∀r, A0 r ↔ ∃e∈P,e.2=r)
    (edges : ∀e∈P,E e.1 e.2) (forks : ∀e∈P, ∃i j,E e.1 i ∧ E e.1 j ∧ i≠j)
    (edge : ∀ {x y},E x y → y∈S ∧ y<x)
    (unique : ∀ {p q x}, E p x → E q x → p=q)
    (sub : ∀ {x y}, U x y → E x y) (back : ∀{x y},V x y → U x y)
    (rigid : ∀ {x y z}, U x y → E x z → y=z)
    (liftStep : ∀{x y},U x y → R y → R x ∧ V x y)
    (leaf : ∀m∈S,L m → R m ∧ ∀z,¬E m z)
    (progress : ∀x∈S, x∈D ∨ L x ∨ (∃y,U x y) ∨ ∃y,E x y ∧ (y∈D ∨ (x,y)∈P)) :
    let direct := @Finset.filter ℕ (fun m => L m ∧ A0 m) (fun _ => Classical.propDecidable _) S
    let indirect := @Finset.filter ℕ (fun m => L m ∧ ∃ r,A0 r ∧ TransGen V r m) (fun _ => Classical.propDecidable _) S
    (∀A⊆P, (∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1) →
      A.card ≤ D.card + direct.card + indirect.card) ∧
    (∃ A⊆P,(∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1) ∧ (direct ∪ indirect).card ≤ A.card) := by
  classical
  intro direct indirect
  constructor
  · intro A inc anti
    have bound := charge_antichain (E:=E) A (D ∪ (direct ∪ indirect)) @unique
      (fun e he => edges e (inc he)) anti (by
        intro e he
        have ep := inc he
        obtain ⟨z,path,kind⟩ := find_charge (E:=E) (U:=U) @edge @sub progress
          e.2 (edge (edges e ep)).1 e ep .refl
        refine ⟨z,?_,path⟩
        rcases kind with bad|⟨zs,good,f,fp,arm⟩
        · exact mem_union_left _ bad
        apply mem_union_right
        have fine := (refine_trace (U:=U) (V:=V) (R:=R) @liftStep arm (leaf z zs good).1).2
        rcases reflTransGen_iff_eq_or_transGen.mp fine with eq|pos
        · exact mem_union_left _ ((@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) S _).mpr ⟨zs,good,(anchors z).mpr ⟨f,fp,eq.symm⟩⟩)
        · exact mem_union_right _ ((@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) S _).mpr ⟨zs,good,f.2,(anchors _).mpr ⟨f,fp,rfl⟩,pos⟩))
    have cap := card_union_le D (direct ∪ indirect)
    have add := card_union_le direct indirect
    omega
  · apply terminal_packing (E:=E) (U:=U) (direct ∪ indirect) P @sub @rigid forks
    intro m hm
    rcases mem_union.mp hm with a|b
    · obtain ⟨ms,good,start⟩ := (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) S _).mp a
      obtain ⟨e,he,eq⟩ := (anchors m).mp start
      exact ⟨(leaf m ms good).2,e,he,by rw [eq]⟩
    · obtain ⟨ms,good,r,rs,arm⟩ := (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) S _).mp b
      obtain ⟨e,he,eq⟩ := (anchors r).mp rs
      exact ⟨(leaf m ms good).2,e,he,by
        rw [eq]
        exact ReflTransGen.mono (fun _ _ h => back h) _ _ arm.to_reflTransGen⟩

lemma demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (c0 : c≠0)
    (pr : ∀s∈S,s.Prime) (out : ∀s∈S,¬s∣c) (pos : ∀s∈S,d s≠0)
    (div : (∏s∈S,d s)∣c*∏s∈S,s) :
    (∀x∈S,∀p,p.Prime → p∣d x → p∣c ∨ p∈S) ∧
    (∀x∈S,∀p∈S,¬p*p∣d x) ∧
    (c.primeFactors.biUnion (fun p => S.filter (fun x => p∣d x))).card ≤
      ∑p∈c.primeFactors,c.factorization p := by
  classical
  have nz := prod_ne_zero_iff.mpr (fun s hs => (pr s hs).ne_zero)
  have all (x : ℕ) (hx : x∈S) := (dvd_prod_of_mem d hx).trans div
  refine ⟨?_,?_,?_⟩
  · intro x hx p pp dv
    rcases pp.dvd_mul.mp (dv.trans (all x hx)) with h|h
    · exact Or.inl h
    · obtain ⟨s,hs,sd⟩ := (pp.prime.dvd_finsetProd_iff id).mp h
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pp (pr s hs)).mp sd) ▸ hs)
  · intro x hx p hp twice
    have pp := pr p hp
    have count : (∏s∈S,s).factorization p=1 := by
      rw [Nat.factorization_prod_apply (fun s hs => (pr s hs).ne_zero)]
      calc (∑s∈S,s.factorization p) = ∑s∈S,if s=p then 1 else 0 := sum_congr rfl
             (fun s hs => by rw [(pr s hs).factorization]; simp [Finsupp.single_apply])
           _ = 1 := by simp [hp]
    have t : p^2 ∣ c*∏s∈S,s := by simpa [pow_two] using twice.trans (all x hx)
    have val := (pp.pow_dvd_iff_le_factorization (mul_ne_zero c0 nz)).mp t
    rw [Nat.factorization_mul c0 nz,Finsupp.add_apply,count,Nat.factorization_eq_zero_of_not_dvd (out p hp)] at val
    omega
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    have pc := Nat.dvd_of_mem_primeFactors hp
    have ns : p∉S := fun h => out p h pc
    simpa [ns] using OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget c0 pr pos div
      (Nat.prime_of_mem_primeFactors hp)

/-- The fixed core pays for vertices whose odd shift uses an external prime. -/
lemma arithmetic_progress {c : ℕ} {S : Finset ℕ} (d : ℕ → ℕ) (P : Finset (ℕ×ℕ))
    (edge : ℕ → ℕ → Prop)
    (child : ∀x∈S,∀y∈S,edge x y ↔ y∣d x)
    (newmark : ∀x∈S,∀y∈S,∀z∈S,c<y → y<z → y∣d x → z∣d x → (x,y)∈P)
    (supply : ∀x∈S,∀p,p.Prime → p∣d x → p∣c ∨ p∈S)
    (single : ∀x∈S,∀p∈S,¬p*p∣d x) (c0 : c≠0) :
    let D := range (max c 3+1) ∪ c.primeFactors.biUnion (fun p => S.filter (fun x => p∣d x))
    ∀x∈S,x∈D ∨ (3<x ∧ d x=1) ∨ (∃y,x∈S ∧ y∈S ∧ 3<x ∧ d x=y) ∨
      ∃y,edge x y ∧ (y∈D ∨ (x,y)∈P) := by
  classical
  intro D x hx
  by_cases bad : x∈D
  · exact Or.inl bad
  have large : max c 3<x := by
    by_contra! hs
    exact bad (mem_union_left _ (mem_range.mpr (by omega)))
  have x3 := (le_max_right c 3).trans_lt large
  by_cases leaf : d x=1
  · exact Or.inr (Or.inl ⟨x3,leaf⟩)
  have forced {r : ℕ} (rp : r.Prime) (rd : r∣d x) : r∈S := by
    rcases supply x hx r rp rd with rc|hs
    · exact (bad (mem_union_right _ (mem_biUnion.mpr ⟨r,rp.mem_primeFactors rc c0,mem_filter.mpr ⟨hx,rd⟩⟩))).elim
    · exact hs
  obtain ⟨y,yp,yd⟩ := Nat.exists_prime_and_dvd leaf
  have ys := forced yp yd
  by_cases unary : d x=y
  · exact Or.inr (Or.inr (Or.inl ⟨y,hx,ys,x3,unary⟩))
  obtain ⟨k,hk⟩ := yd
  have kn : k≠1 := fun h => unary (by simpa [h] using hk)
  obtain ⟨z,zp,zd⟩ := Nat.exists_prime_and_dvd kn
  have yroot : y∣d x := ⟨k,hk⟩
  have zroot : z∣d x := by rw [hk]; exact zd.mul_left _
  have zs := forced zp zroot
  have diff : y≠z := by
    rintro rfl
    apply single x hx y ys
    rw [hk]
    exact Nat.mul_dvd_mul_left y zd
  have fork {i j : ℕ} (hi : i∈S) (hj : j∈S) (lt : i<j) (di : i∣d x) (dj : j∣d x) :
      ∃u,edge x u ∧ (u∈D ∨ (x,u)∈P) := by
    refine ⟨i,(child x hx i hi).mpr di,?_⟩
    by_cases h : c < i
    · exact Or.inr (newmark x hx i hi j hj h lt di dj)
    · exact Or.inl (mem_union_left _ (mem_range.mpr (by omega)))
  right; right; right
  rcases lt_or_gt_of_ne diff with h|h
  · exact fork ys zs h yroot zroot
  · exact fork zs ys h zroot yroot


lemma odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

/-- Primality of 2^v*y-1 sieves the odd part y against the Mersenne multiplier. -/
lemma unary_coprime {x y v : ℕ} (xp : x.Prime) (hy : 1<y) (vpos : 0<v)
    (eq : 2^v*y=1+x) : Nat.Coprime (2^v-1) (y-1) := by
  let g := Nat.gcd (2^v-1) (y-1)
  have ha : g∣2^v-1 := Nat.gcd_dvd_left _ _
  have hb : g∣y-1 := Nat.gcd_dvd_right _ _
  have id : (2^v-1)*y+(y-1)=x := by
    rw [Nat.sub_mul,one_mul]
    have h := Nat.le_mul_of_pos_left y (pow_pos (by decide : 0<2) v)
    omega
  have div := id ▸ dvd_add (ha.mul_right y) hb
  have vv := Nat.one_lt_pow vpos.ne' (by decide : 1<2)
  have sz := Nat.le_of_dvd (by omega : 0<2^v-1) ha
  have lo := Nat.mul_le_mul_left (2^v) hy
  have lt : g<x := by omega
  exact (Nat.dvd_prime xp).mp div |>.resolve_right lt.ne

lemma terminal_index_sieve {x y v k : ℕ} (xp : x.Prime) (hy : 1<y) (vpos : 0<v)
    (eq : 2^v*y=1+x) (terminal : 1+y=2^k) : Nat.Coprime v (k-1) := by
  have cop := unary_coprime xp hy vpos eq
  have kp : 0<k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at terminal; omega
  have id : y-1=2*(2^(k-1)-1) := by
    have lift : 2^k=2^(k-1)*2 := by conv_lhs => rw [←Nat.sub_add_cancel kp,pow_succ]
    have nz : 0<2^(k-1) := by positivity
    omega
  have dv : 2^(k-1)-1∣y-1 := by rw [id]; exact dvd_mul_left _ _
  have small := Nat.Coprime.of_dvd_right dv cop
  rw [Nat.coprime_iff_gcd_eq_one,Nat.pow_sub_one_gcd_pow_sub_one] at small
  change v.gcd (k-1)=1
  by_contra ne
  rcases eq_or_ne (v.gcd (k-1)) 0 with zero|non
  · simp [zero] at small
  · have two := Nat.pow_le_pow_right (by decide : 0<2)
        (show 2≤v.gcd (k-1) by omega)
    omega

lemma backward_residue {x y v : ℕ} (xp : x.Prime) (xl : 3<x)
    (y3 : y%3=1) (eq : 2^v*y=1+x) : x%3=1 ∧ Odd v := by
  have xy := congrArg (fun n : ℕ => n%3) eq
  change (2^v*y)%3=(1+x)%3 at xy
  rw [Nat.mul_mod,y3,mul_one,Nat.mod_mod] at xy
  have nd : ¬3∣x := fun h => (by omega : x≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp h).symm
  have evenPow (j : ℕ) : (2^(2*j):ℕ)%3=1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have oddv : Odd v := by
    by_contra h
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
    rw [show v=2*j by omega,evenPow] at xy
    omega
  obtain ⟨j,hj⟩ := oddv
  rw [hj,pow_succ,Nat.mul_mod,evenPow] at xy
  exact ⟨by omega,⟨j,hj⟩⟩

/-- Bound the Mersenne leaves that are themselves smaller children of a fork. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∃ B : ℕ, ∀ a : ℕ, (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (2^a+1) * ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∀ S : Finset ℕ,
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let anchor := fun r => r∈S ∧ c<r ∧ ∃q∈S, r∣1+q ∧ ∃z∈S, r<z ∧ z∣1+q
      let terminal := fun m : ℕ => 3 < m ∧ ∃k : ℕ,k.Prime ∧ 1+m=2^k
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      (@Finset.filter ℕ (fun m => terminal m ∧ anchor m) (fun _ => Classical.propDecidable _) S).card≤B

/-- Bound the distinct Mersenne endpoints of nonempty unary paths beginning at a smaller child. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∃ B : ℕ, ∀ a : ℕ, (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (2^a+1) * ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∀ S : Finset ℕ,
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let anchor := fun r => r∈S ∧ c<r ∧ ∃q∈S, r∣1+q ∧ ∃z∈S, r<z ∧ z∣1+q
      let terminal := fun m : ℕ => 3 < m ∧ ∃k : ℕ,k.Prime ∧ 1+m=2^k
      let d := fun x : ℕ => ordCompl[2] (1+x)
      let v := fun x : ℕ => (1+x).factorization 2
      let V := fun x y => x∈S ∧ y∈S ∧ 3 < x ∧ d x=y ∧ x%3=1 ∧ Odd (v x) ∧
        Nat.Coprime (2^(v x)-1) (y-1) ∧ ∀ k : ℕ, 1+y=2^k → Nat.Coprime (v x) (k-1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      (@Finset.filter ℕ (fun m => terminal m ∧ ∃r,anchor r ∧ TransGen V r m) (fun _ => Classical.propDecidable _) S).card≤B

lemma fixed_width {c a u : ℕ} (S : Finset ℕ) (c0 : c≠0)
    (lo : ∀x∈S,2 < x) (pr : ∀x∈S,x.Prime ∧ ¬x∣2^a*c)
    (balance : u*(∏x∈S,(1+x))=2*(2^a*c)*(∏x∈S,x))
    (odiv : (∏x∈S,ordCompl[2] (1+x))∣c*∏x∈S,x) :
    let children := fun q => S.filter (fun r => r ∣ 1+q)
    let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
    let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
    let high := marked.filter (fun e => c < e.2)
    let E := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
    let anchor := fun r => r∈S ∧ c<r ∧ ∃q∈S, r∣1+q ∧ ∃z∈S, r<z ∧ z∣1+q
    let terminal := fun m : ℕ => 3 < m ∧ ∃k : ℕ,k.Prime ∧ 1+m=2^k
    let d := fun x : ℕ => ordCompl[2] (1+x)
    let v := fun x : ℕ => (1+x).factorization 2
    let V := fun x y => x∈S ∧ y∈S ∧ 3 < x ∧ d x=y ∧ x%3=1 ∧ Odd (v x) ∧
      Nat.Coprime (2^(v x)-1) (y-1) ∧ ∀ k : ℕ, 1+y=2^k → Nat.Coprime (v x) (k-1)
    let direct := @Finset.filter ℕ (fun m => terminal m ∧ anchor m) (fun _ => Classical.propDecidable _) S
    let indirect := @Finset.filter ℕ (fun m => terminal m ∧ ∃r,anchor r ∧ TransGen V r m) (fun _ => Classical.propDecidable _) S
    (∀A⊆high,(∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1) →
      A.card ≤ max c 3+1+(∑p∈c.primeFactors,c.factorization p)+direct.card+indirect.card) ∧
    (∃A⊆high,(∀e∈A,∀f∈A,e≠f → ¬ReflTransGen E e.2 f.1) ∧ (direct ∪ indirect).card≤A.card) := by
  classical
  intro children smaller marked high E anchor terminal d v V direct indirect
  let U := fun x y => x∈S ∧ y∈S ∧ 3 < x ∧ d x=y
  let D := range (max c 3+1) ∪ c.primeFactors.biUnion (fun p => S.filter (fun x => p∣d x))
  have pp (x : ℕ) (hx : x∈S) : x.Prime := (pr x hx).1
  have pos (x : ℕ) : d x≠0 := (Nat.ordCompl_pos 2 (by omega : 1+x≠0)).ne'
  have fact (x : ℕ) : 2^(v x)*d x=1+x := Nat.ordProj_mul_ordCompl_eq_self _ _
  have nd (x : ℕ) (hx : x∈S) : ¬x∣2 := fun h => (not_le_of_gt (lo x hx)) (Nat.le_of_dvd (by decide) h)
  have child (x : ℕ) (hx : x∈S) (y : ℕ) (hy : y∈S) : E x y ↔ y∣d x := by
    constructor
    · intro e
      have h := e.2.2
      rw [←fact x] at h
      exact ((pp y hy).dvd_mul.mp h).resolve_left (fun z => nd y hy ((pp y hy).dvd_of_dvd_pow z))
    · exact fun h => ⟨hx,hy,h.trans (Nat.ordCompl_dvd _ _)⟩
  have member (e : ℕ×ℕ) : e∈high ↔ e.1∈S ∧ e.2∈S ∧ e.2∣1+e.1 ∧ c<e.2 ∧
      ∃z∈S,e.2<z ∧ z∣1+e.1 := by
    constructor
    · intro he
      obtain ⟨hm,more⟩ := mem_filter.mp he
      obtain ⟨hs,small⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_mem (F:=smaller) hm
      obtain ⟨yc,z,zc,lt⟩ := mem_filter.mp small
      exact ⟨hs,(mem_filter.mp yc).1,(mem_filter.mp yc).2,more,z,(mem_filter.mp zc).1,lt,(mem_filter.mp zc).2⟩
    · rintro ⟨xs,ys,yd,more,z,zs,lt,zd⟩
      apply mem_filter.mpr
      refine ⟨mem_biUnion.mpr ⟨e.1,xs,mem_image.mpr ⟨e.2,?_,(by cases e; rfl)⟩⟩,more⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ys,yd⟩,z,mem_filter.mpr ⟨zs,zd⟩,lt⟩
  have anchors (r : ℕ) : anchor r ↔ ∃e∈high,e.2=r := by
    constructor
    · rintro ⟨rs,more,q,qs,rd,z,zs,lt,zd⟩
      exact ⟨(q,r),(member _).mpr ⟨qs,rs,rd,more,z,zs,lt,zd⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨qs,rs,div,more,s,zs,lt,sd⟩ := (member e).mp he
      exact ⟨rs,more,e.1,qs,div,s,zs,lt,sd⟩
  have ed {x y} (h : E x y) : y∈S ∧ y<x := by
    obtain ⟨xs,ys,dv⟩ := h
    have le := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.path_le lo pp
      (Relation.ReflTransGen.single (show E x y from ⟨xs,ys,dv⟩))
    have ne : y≠x := by
      rintro rfl
      exact (pp y ys).not_dvd_one ((Nat.dvd_add_left dvd_rfl).mp dv)
    exact ⟨ys,lt_of_le_of_ne le ne⟩
  have unique {p q x} (h : E p x) (j : E q x) : p=q :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.unique_parent
      (mul_ne_zero (by positivity) c0) lo pr balance h.2.1 h.1 j.1 h.2.2 j.2.2
  have sub {x y} (h : U x y) : E x y := (child x h.1 y h.2.1).mpr (h.2.2.2 ▸ dvd_rfl)
  have rigid {x y z} (h : U x y) (e : E x z) : y=z := by
    have dd := (child x e.1 z e.2.1).mp e
    rw [h.2.2.2] at dd
    exact ((Nat.prime_dvd_prime_iff_eq (pp z e.2.1) (pp y h.2.1)).mp dd).symm
  have liftStep {x y} (h : U x y) (yc : y%3=1) : x%3=1 ∧ V x y := by
    obtain ⟨xs,ys,x3,dy⟩ := h
    have eq := fact x
    rw [dy] at eq
    obtain ⟨xc,ov⟩ := backward_residue (pp x xs) x3 yc eq
    have vp : 0 < v x := by
      by_contra! hn
      have vz : v x=0 := by omega
      simp [vz] at ov
    exact ⟨xc,xs,ys,x3,dy,xc,ov,unary_coprime (pp x xs) (pp y ys).one_lt vp eq,
      fun _ term => terminal_index_sieve (pp x xs) (pp y ys).one_lt vp eq term⟩
  have leaf (m : ℕ) (hm : m∈S) (term : terminal m) : m%3=1 ∧ ∀z,¬E m z := by
    obtain ⟨ml,k,_,mk⟩ := term
    refine ⟨(backward_residue (pp m hm) ml (by decide : 1%3=1) (by simpa using mk.symm)).1,?_⟩
    intro z ez
    have dv := ez.2.2
    rw [mk] at dv
    exact nd z ez.2.1 ((pp z ez.2.1).dvd_of_dvd_pow dv)
  obtain ⟨supply,single,invoice⟩ := demands (d:=d) c0 pp
    (fun p hp h => (pr p hp).2 (dvd_mul_of_dvd_right h _)) (fun x _ => pos x) odiv
  have progress := arithmetic_progress d high E child (fun x xs y ys z zs more lt yy zz =>
    (member (x,y)).mpr ⟨xs,ys,((child x xs y ys).mpr yy).2.2,more,z,zs,lt,((child x xs z zs).mpr zz).2.2⟩)
    supply single c0
  have bound := width_bounds (E:=E) (U:=U) (V:=V) S D high anchor terminal (fun x => x%3=1)
    anchors (fun e h => by obtain ⟨a,b,c,_,_⟩ := (member e).mp h; exact ⟨a,b,c⟩)
    (fun e h => by
      obtain ⟨xs,ys,yd,_,z,zs,lt,zd⟩ := (member e).mp h
      exact ⟨e.2,z,⟨xs,ys,yd⟩,⟨xs,zs,zd⟩,lt.ne⟩)
    @ed @unique @sub (fun {_ _} h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) @rigid @liftStep leaf (by
      intro x xs
      rcases progress x xs with bad|⟨xl,one⟩|unary|fork
      · exact Or.inl bad
      · have eq := fact x
        rw [one,mul_one] at eq
        have prime : (2^(v x)-1).Prime := by rw [eq]; simpa using pp x xs
        have idx := (Nat.prime_of_pow_sub_one_prime (fun i => by rw [i] at eq; omega) prime).2
        exact Or.inr (Or.inl ⟨xl,v x,idx,eq.symm⟩)
      · exact Or.inr (Or.inr (Or.inl unary))
      · exact Or.inr (Or.inr (Or.inr fork)))
  have cap : D.card ≤ max c 3+1+(∑p∈c.primeFactors,c.factorization p) := by
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_left invoice (max c 3+1))
  exact ⟨fun A ha anti => (bound.1 A ha anti).trans (Nat.add_le_add_right (Nat.add_le_add_right cap _) _),bound.2⟩


lemma endpoints_le {X Y : Finset ℕ} {K : ℕ} (h : (X∪Y).card≤K) : X.card≤K ∧ Y.card≤K :=
  ⟨(card_le_card (subset_union_left (s₁:=X) (s₂:=Y))).trans h,
    (card_le_card (subset_union_right (s₁:=X) (s₂:=Y))).trans h⟩

/-- The endpoint bounds are also necessary: each distinct leaf occupies its own marked arm. -/
lemma necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1.H2) : H1 ∧ H2 := by
  classical
  constructor
  · intro c oc powerful freec
    obtain ⟨B,hB⟩ := parent c oc powerful freec
    refine ⟨B,?_⟩
    intro a freea S b u anchor terminal a5 sc incl pr bal
    have lo (x : ℕ) (hx : x∈S) : 2<x := by have := (mem_Icc.mp (incl hx)).1; omega
    have w := fixed_width (c:=c) (a:=a) S oc.pos.ne' lo pr bal (odd_demands_divide bal)
    obtain ⟨A,ha,anti,cap⟩ := w.2
    exact (endpoints_le (cap.trans (hB a freea S a5 sc incl pr bal A ha anti))).1
  · intro c oc powerful freec
    obtain ⟨B,hB⟩ := parent c oc powerful freec
    refine ⟨B,?_⟩
    intro a freea S b u anchor terminal d v V a5 sc incl pr bal
    have lo (x : ℕ) (hx : x∈S) : 2<x := by have := (mem_Icc.mp (incl hx)).1; omega
    have w := fixed_width (c:=c) (a:=a) S oc.pos.ne' lo pr bal (odd_demands_divide bal)
    obtain ⟨A,ha,anti,cap⟩ := w.2
    exact (endpoints_le (cap.trans (hB a freea S a5 sc incl pr bal A ha anti))).2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1.H2 := by
  classical
  intro h1 h2 c oc powerful freec
  obtain ⟨X,hX⟩ := h1 c oc powerful freec
  obtain ⟨Y,hY⟩ := h2 c oc powerful freec
  refine ⟨max c 3+1+(∑p∈c.primeFactors,c.factorization p)+X+Y,?_⟩
  intro a freea S b u children smaller marked high edge a5 sc incl pr bal A ha anti
  have lo (x : ℕ) (hx : x∈S) : 2<x := by have := (mem_Icc.mp (incl hx)).1; omega
  have w := fixed_width (c:=c) (a:=a) S oc.pos.ne' lo pr bal (odd_demands_divide bal)
  exact (w.1 A ha anti).trans (Nat.add_le_add (Nat.add_le_add_left (hX a freea S a5 sc incl pr bal) _)
    (hY a freea S a5 sc incl pr bal))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1_H2_R1
