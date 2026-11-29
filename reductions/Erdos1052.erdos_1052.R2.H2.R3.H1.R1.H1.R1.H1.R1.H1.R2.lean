import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R1.H1
-- Credit: @Pixelstorm44

/-!
Each simple prime has at most one supplier and each Fermat root has none.
The trees descending from distinct roots are therefore disjoint. Uniformly
many trees can meet a small vertex or a shift with a prime factor at most c.
In every other tree the odd shifts are squarefree and all their prime
factors are children. Such a tree either consists of one unary path or has
two distinct Mersenne leaves. The two uniform counting estimates remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2

open scoped BigOperators Classical
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1 (fermat_dvd_seed factorization_prime_prod)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1 (clean_support branching discard_small)

/-- Backtracking from a common endpoint in a graph with unique suppliers. -/
private lemma comparable {E : ℕ → ℕ → Prop}
    (inj : ∀ {x y z}, E x z → E y z → x = y) {a b z : ℕ}
    (h : ReflTransGen E a z) (k : ReflTransGen E b z) :
    ReflTransGen E a b ∨ ReflTransGen E b a := by
  induction h with
  | refl => exact Or.inr k
  | tail h e ih =>
    rcases k.cases_tail with rfl | ⟨w,hw,ew⟩
    · exact Or.inl (h.tail e)
    · cases inj e ew
      exact ih hw

private lemma endpoint_le {E : ℕ → ℕ → Prop} (dec : ∀ {x y}, E x y → y < x)
    {x y} (h : ReflTransGen E x y) : y ≤ x := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (dec e).le.trans ih

/-- Uniformly bound clear unary Fermat roots with a path of prime odd shifts to a Mersenne prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      (let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 1 ≤ a.factorization 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
          u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
      let shift (x : ℕ) := ordCompl[2] (1+x)
      let Edge (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ shift x
      let Path (S : Finset ℕ) := ReflTransGen (Edge S)
      let UnaryRoot (a c : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
          1+q = 2*h ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime
      let Clear (S : Finset ℕ) (c B q : ℕ) := ∀ x, Path S q x →
        B < x ∧ ∀ p ∈ (shift x).primeFactors, c < p
      let LinearEnd (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, shift m = 1 ∧
        ReflTransGen (fun x y => Edge S x y ∧ shift x = y) q m
      (S.filter fun q => UnaryRoot a c S q ∧ Clear S c B q ∧ LinearEnd S q).card ≤ K

/-- Uniformly bound clear unary Fermat roots with two distinct reachable Mersenne primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      (let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 1 ≤ a.factorization 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
          u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
      let shift (x : ℕ) := ordCompl[2] (1+x)
      let Edge (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ shift x
      let Path (S : Finset ℕ) := ReflTransGen (Edge S)
      let UnaryRoot (a c : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
          1+q = 2*h ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime
      let Clear (S : Finset ℕ) (c B q : ℕ) := ∀ x, Path S q x →
        B < x ∧ ∀ p ∈ (shift x).primeFactors, c < p
      let ForkEnds (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, ∃ n ∈ S, m ≠ n ∧
        shift m = 1 ∧ shift n = 1 ∧ Path S q m ∧ Path S q n
      (S.filter fun q => UnaryRoot a c S q ∧ Clear S c B q ∧ ForkEnds S q).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  let shift (x : ℕ) := ordCompl[2] (1+x)
  let Edge (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ shift x
  let Path (S : Finset ℕ) := ReflTransGen (Edge S)
  let LinearEnd (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, shift m = 1 ∧
    ReflTransGen (fun x y => Edge S x y ∧ shift x = y) q m
  let ForkEnds (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, ∃ n ∈ S, m ≠ n ∧
    shift m = 1 ∧ shift n = 1 ∧ Path S q m ∧ Path S q n
  let Clear (S : Finset ℕ) (c B q : ℕ) := ∀ x, Path S q x →
    B < x ∧ ∀ p ∈ (shift x).primeFactors, c < p
  let UnaryRoot (a c : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
    let h := (1+q)/2
    q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
      1+q = 2*h ∧ Squarefree h ∧
      (∀ p ∈ h.primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
        ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime
  let Eligible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a ∧ 1 ≤ a.factorization 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)
  have shift_ne (x : ℕ) : shift x ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
  have sibling_ends_ne {S : Finset ℕ}
      (inj : ∀ {x y z}, Edge S x z → Edge S y z → x = y)
      (dec : ∀ {x y}, Edge S x y → y < x)
      {x p r m n} (ep : Edge S x p) (er : Edge S x r) (ne : p ≠ r)
      (pm : Path S p m) (rn : Path S r n) : m ≠ n := by
    rintro rfl
    have impossible {a b} (ea : Edge S x a) (eb : Edge S x b) (ab : a ≠ b)
        (path : Path S a b) : False := by
      rcases path.cases_tail with h | ⟨w,aw,wb⟩
      · exact ab h.symm
      · cases inj wb eb
        have := endpoint_le dec aw
        have := dec ea
        omega
    rcases comparable (E := Edge S) inj pm rn with h | h
    · exact impossible ep er ne h
    · exact impossible er ep ne.symm h

  have linear_path {S : Finset ℕ} {q m}
      (path : ReflTransGen (fun x y => Edge S x y ∧ shift x = y) q m) :
      Path S q m := by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail e.1

  /- Induction through a clean tree. A composite shift has two distinct
  children; unique suppliers prevent their descents from merging again. -/
  have descend {S : Finset ℕ} {c B q : ℕ}
      (inj : ∀ {x y z}, Edge S x z → Edge S y z → x = y)
      (dec : ∀ {x y}, Edge S x y → y < x)
      (support : ∀ x ∈ S, (∀ p ∈ (shift x).primeFactors, c < p) →
        Squarefree (shift x) ∧ ∀ p ∈ (shift x).primeFactors, p ∈ S)
      (clear : Clear S c B q) (qs : q ∈ S) : LinearEnd S q ∨ ForkEnds S q := by
    have aux (x : ℕ) (xs : x ∈ S) (qx : Path S q x) : LinearEnd S x ∨ ForkEnds S x := by
      induction x using Nat.strong_induction_on with
      | h x ih =>
        obtain ⟨sf,closed⟩ := support x xs (clear x qx).2
        by_cases leaf : shift x = 1
        · exact Or.inl ⟨x,xs,leaf,.refl⟩
        have edge (p : ℕ) (hp : p ∈ (shift x).primeFactors) : Edge S x p :=
          ⟨xs,closed p hp,Nat.dvd_of_mem_primeFactors hp⟩
        have liftFork {p} (e : Edge S x p) (hf : ForkEnds S p) : ForkEnds S x := by
          obtain ⟨m,ms,n,ns,ne,hm,hn,pm,pn⟩ := hf
          exact ⟨m,ms,n,ns,ne,hm,hn,pm.head e,pn.head e⟩
        by_cases unary : (shift x).Prime
        · have e := edge _ (Nat.mem_primeFactors.mpr ⟨unary,dvd_rfl,unary.ne_zero⟩)
          rcases ih _ (dec e) e.2.1 (qx.tail e) with ⟨m,ms,hm,path⟩ | hf
          · exact Or.inl ⟨m,ms,hm,path.head ⟨e,rfl⟩⟩
          · exact Or.inr (liftFork e hf)
        · have sp := shift_ne x
          obtain ⟨p,hp,r,hr,ne⟩ := Finset.one_lt_card.mp (branching sf (by omega) unary)
          have ep := edge p hp
          have er := edge r hr
          right
          rcases ih p (dec ep) ep.2.1 (qx.tail ep) with ⟨m,ms,hm,pm⟩ | hf
          · rcases ih r (dec er) er.2.1 (qx.tail er) with ⟨n,ns,hn,rn⟩ | hf
            · have a := linear_path pm
              have b := linear_path rn
              exact ⟨m,ms,n,ns,sibling_ends_ne inj dec ep er ne a b,hm,hn,a.head ep,b.head er⟩
            · exact liftFork er hf
          · exact liftFork ep hf
    exact aux q qs .refl

  have path_mem {S : Finset ℕ} {q x} (qs : q ∈ S) (h : Path S q x) : x ∈ S := by
    rcases h.cases_tail with rfl | ⟨_,_,e⟩
    · exact qs
    · exact e.2.1

  /- Root components meeting a finite set inject into that set. -/
  have charge {S R T : Finset ℕ} (inj : ∀ {x y z}, Edge S x z → Edge S y z → x=y)
      (root : ∀ q ∈ R, ∀ x, ¬Edge S x q)
      (meet : ∀ q ∈ R, ∃ x ∈ T, Path S q x) : R.card ≤ T.card := by
    classical
    choose f hf using meet
    let g (q : R) : T := ⟨f q q.2, (hf q q.2).1⟩
    apply Finset.card_le_card_of_injective (f := g)
    intro a b eq
    have same : f a a.2 = f b b.2 := congrArg Subtype.val eq
    have paths := comparable (E := Edge S) inj ((hf a a.2).2) (same ▸ (hf b b.2).2)
    have stop {u v : R} (path : Path S u v) : u = v := by
      rcases path.cases_tail with h | ⟨x,_,e⟩
      · exact Subtype.ext h.symm
      · exact (root v v.2 x e).elim
    exact paths.elim (fun h => stop h) (fun h => (stop h).symm)
  intro linear fork c hc powerful
  obtain ⟨L,U,hu⟩ := linear c hc powerful
  obtain ⟨F,V,hv⟩ := fork c hc powerful
  let B := max L F
  let P := (range (c+1)).filter Nat.Prime
  let budget := ∑ p ∈ P, (c.factorization p+1)
  refine ⟨0, (B+1+budget)+(U+V), ?_⟩
  intro a S
  dsimp only
  intro ha ht hcard hbox hp hbal
  have elig : Eligible c a S := ⟨ha,ht,hcard,hbox,hp,hbal⟩
  have prime (q) (h : q ∈ S) := (hp q h).1
  have oddS (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have off (q) (h : q ∈ S) : ¬q ∣ c := fun d => (hp q h).2 (d.trans (dvd_mul_left _ _))
  have bal := odd_balance_eq (by omega : 0<a) hc (fun q h => ⟨prime q h,oddS q h⟩) hbal
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  change (2^a+1)*core*(∏ q ∈ S, shift q) = c*(∏ q ∈ S,q) at bal
  have dv : (∏ q ∈ S, shift q) ∣ c*(∏ q ∈ S,q) := bal ▸ dvd_mul_left _ _
  have seedv (x : ℕ) (xs : x ∈ S) : (2^a+1)*shift x ∣ c*(∏ q ∈ S,q) := by
    rw [← bal,mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((dvd_prod_of_mem shift xs).trans (dvd_mul_left _ _))
  have support (x : ℕ) (xs : x ∈ S) (clean : ∀ p ∈ (shift x).primeFactors, c < p) :
      Squarefree (shift x) ∧ ∀ p ∈ (shift x).primeFactors, p ∈ S := by
    obtain ⟨sf,ps⟩ := clean_support (M := 0) hc.pos.ne' (by positivity) (shift_ne x)
      prime (seedv x xs) (by simpa using clean)
    exact ⟨sf,fun p h => (ps p h).2.1⟩
  have inj {x y z} (e : Edge S x z) (f : Edge S y z) : x=y := by
    have one := demand_budget hc.pos.ne' prime (fun q _ => shift_ne q) dv (prime z e.2.1)
    rw [Nat.factorization_eq_zero_of_not_dvd (off _ e.2.1), if_pos e.2.1] at one
    exact card_le_one.mp one _ (mem_filter.mpr ⟨e.1,e.2.2⟩) _ (mem_filter.mpr ⟨f.1,f.2.2⟩)
  have dec {x y} (e : Edge S x y) : y < x := by
    have xo := Nat.odd_iff.mp ((prime x e.1).odd_of_ne_two (oddS x e.1))
    have xp := (prime x e.1).two_le
    have dy := Nat.le_of_dvd (Nat.pos_of_ne_zero (shift_ne x)) e.2.2
    have h := Nat.ordCompl_le ((1+x)/2) 2
    rw [Nat.ordCompl_div_of_dvd (Nat.prime_two) (by omega : 2 ∣ 1+x)] at h
    change y ≤ ordCompl[2] (1+x) at dy
    omega
  let R := S.filter (UnaryRoot a c S)
  suffices goal : R.card ≤ (B+1+budget)+(U+V) by
    convert goal using 2
  have root (q : ℕ) (qr : q ∈ R) (x : ℕ) (e : Edge S x q) : False := by
    have qs := (mem_filter.mp qr).1
    have pp := prime q qs
    have qf := (mem_filter.mp qr).2.1
    have d1 := pp.factorization_pos_of_dvd (by positivity : 2^a+1 ≠ 0)
      (qf.trans (fermat_dvd_seed (by omega)))
    have d2 := pp.factorization_pos_of_dvd (shift_ne x) e.2.2
    have prod0 := prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
    have val := (Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) (shift_ne x))
      (mul_ne_zero hc.pos.ne' prod0)).mpr (seedv x e.1) q
    simp only [Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (shift_ne x),
      Nat.factorization_mul hc.pos.ne' prod0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (off q qs), factorization_prime_prod prime,
      if_pos qs] at val
    omega
  let Small := P.biUnion (fun p => S.filter fun q => p ∣ shift q)
  let T := range (B+1) ∪ Small
  have little : Small.card ≤ budget :=
    discard_small hc.pos.ne' prime (fun q _ => shift_ne q) dv (fun p ph => (mem_filter.mp ph).2)
  let Dirty := R.filter fun q => ¬ Clear S c B q
  have dirty : Dirty.card ≤ T.card := by
    apply charge (S := S) inj (fun q h => root q (mem_filter.mp h).1)
    intro q h
    obtain ⟨qr,hc'⟩ := mem_filter.mp h
    change ¬ ∀ x, Path S q x → _ at hc'
    push Not at hc'
    obtain ⟨x,path,bad⟩ := hc'
    refine ⟨x,?_,path⟩
    by_cases small : x ≤ B
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · obtain ⟨p,ph,pc⟩ := bad (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr
        ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors ph⟩,
        mem_filter.mpr ⟨path_mem (mem_filter.mp qr).1 path,Nat.dvd_of_mem_primeFactors ph⟩⟩)
  let A := S.filter fun q => UnaryRoot a c S q ∧ Clear S c L q ∧ LinearEnd S q
  let D := S.filter fun q => UnaryRoot a c S q ∧ Clear S c F q ∧ ForkEnds S q
  have cover : R ⊆ Dirty ∪ (A ∪ D) := by
    intro q qr
    obtain ⟨qs,uq⟩ := mem_filter.mp qr
    by_cases clear : Clear S c B q
    · apply mem_union_right
      have weaken (l) (hl : l ≤ B) : Clear S c l q := fun x h =>
        ⟨hl.trans_lt (clear x h).1,(clear x h).2⟩
      rcases descend inj dec support clear qs with l | f
      · exact mem_union_left _ (mem_filter.mpr ⟨qs,uq,weaken L (le_max_left ..),l⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨qs,uq,weaken F (le_max_right ..),f⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨qr,clear⟩)
  have tbd : T.card ≤ B+1+budget := (card_union_le ..).trans (by simpa using Nat.add_le_add_left little (B+1))
  have ab : A.card ≤ U := hu a S elig
  have db : D.card ≤ V := hv a S elig
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add (dirty.trans tbd)
    ((card_union_le ..).trans (Nat.add_le_add ab db))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2
