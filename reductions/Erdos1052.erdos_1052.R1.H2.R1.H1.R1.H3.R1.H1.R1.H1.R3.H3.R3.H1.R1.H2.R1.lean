import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1
/-! Arbitrarily long embedded prefixes of a prime ray force a second ray, disjoint from
the first, whose successors share no edge with it. The second ray is
present in the same unitary perfect numbers. The remaining cases are bounded
companion multipliers, arbitrarily high powers of two, and arbitrarily
high powers of a fixed odd prime with bounded dyadic valuation on a tail.

We prove that the nested normalized intervals of a prime ray contain no
rational number. A hypothetical rational of denominator D gives positive
integer residuals bounded by D and eventually unique predecessors.
Compactness of bounded products of rational Euler factors and a uniform
bound on the forest tail then force concentration of primes outside the
first ray. Removing a prefix creates at most one additional terminal
vertex. The coherent-ray theorem of the ancestor applies to this residual
forest. A count of the remaining predecessor slots gives at most B+W odd
primes in the support of all companion multipliers together. On a common
tail, all odd divisor primes of both multiplier sequences occupy the same
B repeated-prime slots, two of which are already required for 3 and q. -/
open Finset
open scoped Classical
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3 (aperiodic)

theorem growing_powers (m h : ℕ → ℕ) (step : ∀i, h (i+1)=m i*h i)
    (r : ℕ) (often : ∀N,∃ i≥N,r∣m i) (e : ℕ) :
    ∃ K,∀i≥K,r^e∣h i := by
  have chain (a b : ℕ) (le : a≤b) : h a∣h b := by
    induction b, le using Nat.le_induction with
    | base => exact dvd_refl _
    | succ b _ ih => exact ih.trans (by rw [step]; exact dvd_mul_left ..)
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨j,hj,div⟩ := often K
    refine ⟨j+1,fun i hi => Dvd.dvd.trans ?_ (chain _ _ hi)⟩
    rw [pow_succ,step,mul_comm (m j)]
    exact Nat.mul_dvd_mul (hK _ hj) div

theorem bounded_residual_backwards (f m t : ℕ → ℕ) (M D : ℕ)
    (inc : StrictMono f) (prime : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) (bound : ∀i,m i≤M)
    (dp : D≠0) (tp : ∀i,0<t i) (cap : ∀i,t i≤D)
    (rel : ∀i,t (i+1)+D=m i*t i) :
    ∃K,∀i≥K,∀j≥K,t (i+1)=t (j+1) → (m i=m j ∧ t i=t j) := by
  classical
  let h := fun i => D*f i-t i
  have split_h (i) : h i+t i=D*f i := by
    have fp := (prime i).two_le
    have le := cap i
    dsimp [h]; rw [Nat.sub_add_cancel (by nlinarith)]
  have step (i) : h (i+1)=m i*h i := by
    have a := split_h i
    have b := split_h (i+1)
    have c := edge i
    have d := rel i
    nlinarith [congrArg (fun x : ℕ => D*x) c,congrArg (fun x : ℕ => m i*x) a]
  have mn i : m i≠0 := by have e := edge i; intro z; rw [z,zero_mul] at e; omega
  have each (r : ℕ) : ∃K, ∀i≥K, ¬r∣m i ∨
      ((t i).factorization r=D.factorization r ∧ ∀j≥K,(t j).factorization r=D.factorization r) := by
    by_cases pr : r.Prime
    · by_cases oft : ∀N,∃i≥N,r∣m i
      · obtain ⟨k,hk⟩ := growing_powers m h step r oft (D.factorization r+1)
        let K := max k (r+1)
        have eq (i) (hi : K ≤ i) : (t i).factorization r=D.factorization r := by
          have large : r < f i := by have lower : i ≤ f i := inc.id_le i; dsimp [K] at hi; omega
          have nd : ¬r∣f i := fun hh => (Nat.ne_of_lt large) ((Nat.prime_dvd_prime_iff_eq pr (prime i)).mp hh)
          let e := D.factorization r
          have vf : (D*f i).factorization r=e := by
            rw [Nat.factorization_mul dp (prime i).ne_zero,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,add_zero]
          have nz := Nat.mul_ne_zero dp (prime i).ne_zero
          have big : r^(e+1)∣h i := hk _ (le_trans (Nat.le_max_left ..) hi)
          have small : r^e∣h i := (pow_dvd_pow r (by omega : e≤e+1)).trans big
          have base : r^e∣D*f i := (pr.pow_dvd_iff_le_factorization nz).mpr vf.ge
          have no : ¬r^(e+1)∣D*f i := by rw [pr.pow_dvd_iff_le_factorization nz,vf]; omega
          rw [←split_h i] at base no
          have t1 : r^e∣t i := (Nat.dvd_add_right small).mp base
          have t2 : ¬r^(e+1)∣t i := fun hh => no (dvd_add big hh)
          rw [pr.pow_dvd_iff_le_factorization (tp i).ne'] at t1 t2
          change (t i).factorization r=e
          omega
        exact ⟨K,fun i hi => Or.inr ⟨eq i hi,eq⟩⟩
      · push Not at oft
        exact ⟨oft.choose,fun i hi => Or.inl (oft.choose_spec i hi)⟩
    · exact ⟨0,fun i _ => Or.inr ⟨by simp [Nat.factorization_eq_zero_of_not_prime _ pr],
                                    fun j _ => by simp [Nat.factorization_eq_zero_of_not_prime _ pr]⟩⟩
  choose k hk using each
  let K := (Finset.range (M+1)).sup k
  refine ⟨K,?_⟩
  intro i hi j hj same
  have mul : m i*t i=m j*t j := by rw [←rel,←rel,same]
  have eq : m i=m j := by
    apply Nat.eq_of_factorization_eq (mn i) (mn j)
    intro r
    by_cases less : r≤M
    · have kr : k r≤K := le_sup (f:=k) (mem_range.mpr (by omega : r<M+1))
      have ei := hk r i (kr.trans hi)
      have ej := hk r j (kr.trans hj)
      have val := congrArg (fun z : ℕ => z.factorization r) mul
      simp only [Nat.factorization_mul (mn _) (tp _).ne',Finsupp.add_apply] at val
      rcases ei with ni|⟨vi,vs⟩
      · rcases ej with nj|⟨vj,vs⟩
        · simp [Nat.factorization_eq_zero_of_not_dvd ni,Nat.factorization_eq_zero_of_not_dvd nj]
        · have := vs i (kr.trans hi); omega
      · have := vs j (kr.trans hj); omega
    · have out (l) : ¬r∣m l := fun dvd => (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero (mn l)) dvd; have := bound l; omega)
      simp [Nat.factorization_eq_zero_of_not_dvd (out _)]
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mn i)) (by simpa only [←eq] using mul)⟩
theorem backwards_periodic (t : ℕ → ℕ) (D K : ℕ) (cap : ∀ i,t i ≤ D)
    (back : ∀i≥K,∀j≥K,t (i+1)=t (j+1) → t i=t j) :
    ∃ L d : ℕ, 0<d ∧ ∀i≥L,t (i+d)=t i := by
  classical
  let often := fun x => ∀N,∃i≥N,t i=x
  let S := (range (D+1)).filter often
  have suff (x : ℕ) : ∃k,∀i≥k,t i=x → often x := by
    by_cases hx : often x
    · exact ⟨0,fun _ _ _ => hx⟩
    · change ¬∀N,∃i≥N,t i=x at hx
      push Not at hx
      exact ⟨hx.choose,fun i hi he => False.elim (hx.choose_spec i hi he)⟩
  choose k ok using suff
  let A := max K ((range (D+1)).sup k)
  have beyond : K ≤ A := Nat.le_max_left .. 
  have inside (i) (hi : A ≤ i) : t i∈S := by
    have mem : t i∈range (D+1) := mem_range.mpr (by have := cap i; omega)
    exact mem_filter.mpr ⟨mem,ok (t i) i ((le_sup (f:=k) mem).trans ((Nat.le_max_right ..).trans hi)) rfl⟩
  have pick (x : S) : ∃ j≥A+1, t j=x.val := (mem_filter.mp x.property).2 (A+1)
  choose j after hit using pick
  let prev (x : S) : S := ⟨t (j x-1),inside _ (by have := after x; omega)⟩
  let s (i : ℕ) : S := ⟨t (A+i),inside _ (by omega)⟩
  have pred (i) : prev (s (i+1))=s i := by
    apply Subtype.ext
    change t (j (s (i+1))-1)=t (A+i)
    have hj := after (s (i+1))
    apply back _ (by omega) _ (by omega)
    have := hit (s (i+1))
    change t (j (s (i+1)))=t (A+(i+1)) at this
    simpa only [Nat.sub_add_cancel (by omega : 1≤j (s (i+1))),Nat.add_assoc] using this
  have sur : Function.Surjective prev := by
    intro x
    let n := j x-A
    have e : A+n=j x := by dsimp [n]; have := after x; omega
    refine ⟨s (n+1),(pred n).trans (Subtype.ext ?_)⟩
    change t (A+n)=x.val
    rw [e,hit]
  have inj : Function.Injective prev := (Finite.injective_iff_surjective).mpr sur
  have fw {i j' : ℕ} (e : s i=s j') : s (i+1)=s (j'+1) := inj (by rw [pred,pred,e])
  obtain ⟨i,v,ne,ev⟩ := Finite.exists_ne_map_eq_of_infinite s
  have repeat_at (a b : ℕ) (lt : a<b) (eq : s a=s b) :
      ∃ L d : ℕ, 0<d ∧ ∀i≥L,t (i+d)=t i := by
    have iter (z : ℕ) : s (a+z)=s (b+z) := by
      induction z with
      | zero => simpa using eq
      | succ z ih => exact fw ih
    refine ⟨A+a,b-a,by omega,?_⟩
    intro l hl
    have e := congrArg Subtype.val (iter (l-(A+a)))
    change t (A+(a+(l-(A+a))))=t (A+(b+(l-(A+a)))) at e
    convert e.symm using 2 <;> omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact repeat_at i v lt ev
  · exact repeat_at v i gt ev.symm
open Filter Topology
theorem no_residual (f m : ℕ → ℕ) (M : ℕ) (inc : StrictMono f) (prime : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) (bound : ∀i,m i≤M) :
    ¬∃(D : ℕ) (t : ℕ → ℕ), D≠0 ∧ (∀i,0<t i) ∧ (∀i,t i≤D) ∧
      (∀i,t (i+1)+D=m i*t i) := by
  rintro ⟨D,t,dp,tp,cap,rel⟩
  obtain ⟨K,back⟩ := bounded_residual_backwards f m t M D inc prime edge bound dp tp cap rel
  obtain ⟨L,d,dp',per⟩ := backwards_periodic t D K cap (fun i hi j hj same => (back i hi j hj same).2)
  obtain ⟨i,hi,ne⟩ := aperiodic f m prime inc edge M bound (max K L) d dp'
  exact ne (back (i+d) (by omega) i (by omega) (by rw [show i+d+1=i+1+d by omega,per (i+1) (by omega)])).1

theorem no_natural_ratio (f m : ℕ → ℕ) (inc : StrictMono f) (prime : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i)
    (a D : ℕ) (dp : D≠0) :
    ¬∀i, a*((∏ b∈range i,m b) : ℕ)≤D*f i ∧ D*f i ≤ a*((∏ b∈range i,m b) : ℕ)+D := by
  intro band
  let t := fun i => D*f i-a*((∏ b∈range i,m b) : ℕ)
  have split (i) : t i+a*((∏ b∈range i,m b) : ℕ)=D*f i := Nat.sub_add_cancel (band i).1
  have rel (i) : t (i+1)+D=m i*t i := by
    have fstep := congrArg (fun z : ℕ => D*z) (edge i)
    have tstep := congrArg (fun z : ℕ => m i*z) (split i)
    have h := split (i+1)
    have e : ((∏ b∈range (i+1),m b) : ℕ) = ((∏ b∈range i,m b) : ℕ)*m i := prod_range_succ ..
    rw [e] at h
    nlinarith
  have pos (i) : 0<t i := by
    by_contra! hz
    have z : t i=0 := by omega
    have h := rel i
    rw [z,mul_zero] at h
    omega
  have small (i) : t i ≤ D := by have := band i; have := split i; omega
  have bounded (i) : m i ≤ 2*D := by
    have a := Nat.mul_le_mul_left (m i) (pos i)
    change m i * 1 ≤ m i*t i at a
    rw [mul_one,←rel] at a
    have h := small (i+1)
    omega
  exact no_residual f m (2*D) inc prime edge bounded ⟨D,t,dp,pos,small,rel⟩

theorem no_rational_ratio (f m : ℕ → ℕ) (inc : StrictMono f) (prime : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) (x : ℚ) :
    ¬∀i, x*(((∏ b∈range i,m b) : ℕ):ℚ) ≤ f i ∧
      (f i:ℚ) ≤ x*(((∏ b∈range i,m b) : ℕ):ℚ)+1 := by
  intro band
  have p := (band 0).2
  simp at p
  have f0 : (2:ℚ) ≤ f 0 := by exact_mod_cast (prime 0).two_le
  have nonneg : 0 ≤ x := by linarith
  lift x to ℚ≥0 using nonneg with y
  let a := y.num
  let D := y.den
  have dp : D≠0 := y.den_pos.ne'
  have eq : (a:ℚ) = (y:ℚ)*(D:ℚ) := by
    have ee : (a:ℚ≥0) / D = y := NNRat.num_div_den y
    have dz : (D:ℚ≥0)≠0 := by exact_mod_cast dp
    have e := (div_eq_iff dz).mp ee
    exact_mod_cast e
  apply no_natural_ratio f m inc prime edge a D dp
  intro i
  have lo := (mul_le_mul_of_nonneg_right (band i).1 (by positivity : 0≤(D:ℚ)))
  have hi := (mul_le_mul_of_nonneg_right (band i).2 (by positivity : 0≤(D:ℚ)))
  constructor
  · exact_mod_cast (show (a:ℚ)*(((∏ b∈range i,m b) : ℕ):ℚ)≤D*(f i:ℚ) by rw [eq]; linarith only [lo])
  · exact_mod_cast (show (D:ℚ)*(f i:ℚ)≤(a:ℚ)*(((∏ b∈range i,m b) : ℕ):ℚ)+D by rw [eq]; linarith only [hi])

/-- The bounded products of unitary Euler factors form a compact subset of the rationals. -/
theorem compact_unit_products (B : ℕ) :
    ∃ C : Set ℚ, IsCompact C ∧ ∀ (T : Finset ℕ) (x : ℕ → ℕ), T.card ≤ B →
      (∏i∈T,(1+1/(x i:ℚ))) ∈ C := by
  classical
  let unitAtom : Set ℚ := insert 1 (Set.range (fun z : ℕ => 1+1/(z:ℚ)))

  let unitProducts : ℕ → Set ℚ := Nat.rec {1} (fun _ Z => (fun p : ℚ×ℚ => p.1*p.2) '' (Z ×ˢ unitAtom))

  have compact (B : ℕ) : IsCompact (unitProducts B) := by
    have small : Tendsto (fun z : ℕ => 1/(z:ℚ)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℚ)).comp (tendsto_natCast_atTop_atTop (R:=ℚ))
    have atom : IsCompact unitAtom := by
      have converge : Tendsto (fun z : ℕ => 1+1/(z:ℚ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x:= (1:ℚ))).add small
      exact converge.isCompact_insert_range
    induction B with
    | zero => exact isCompact_singleton
    | succ b ih => exact (ih.prod atom).image (continuous_fst.mul continuous_snd)

  have mem (T : Finset ℕ) (x : ℕ → ℕ) (B : ℕ) (cap : T.card ≤ B) :
      (∏i∈T, (1+1/(x i:ℚ))) ∈ unitProducts B := by
    classical
    induction B generalizing T with
    | zero =>
      have : T=∅ := Finset.card_eq_zero.mp (by omega)
      simp [this,unitProducts]
    | succ b ih =>
      rcases T.eq_empty_or_nonempty with eq|hne
      · subst T
        have first := ih (∅ : Finset ℕ) (by simp)
        simpa using (show (1:ℚ)∈unitProducts (b+1) from ⟨(1,1),⟨by change (1:ℚ) ∈ unitProducts b; simpa only [prod_empty] using first,Set.mem_insert ..⟩,by simp⟩)
      · obtain ⟨v,hv⟩ := hne
        have rest := ih (T.erase v) (by rw [card_erase_of_mem hv]; omega)
        refine ⟨(_,1+1/(x v:ℚ)),⟨rest,Set.mem_insert_of_mem _ ⟨x v,rfl⟩⟩,?_⟩
        change (∏i∈T.erase v,(1+1/(x i:ℚ)))*(1+1/(x v:ℚ))= _
        rw [mul_comm]
        exact Finset.mul_prod_erase T (fun i => 1+1/(x i:ℚ)) hv
  exact ⟨unitProducts B,compact B,fun T x h => mem T x B h⟩

theorem next_member {P : Finset ℕ} {p q : ℕ} (hq : q∈P) (lt : p<q) :
    ∃s∈P,p<s ∧ s≤q ∧ ∀z∈P,p<z → s≤z := by
  classical
  let T := P.filter (p<·)
  have h : T.Nonempty := ⟨q,mem_filter.mpr ⟨hq,lt⟩⟩
  exact ⟨T.min' h,(mem_filter.mp (min'_mem T h)).1,(mem_filter.mp (min'_mem T h)).2,
    min'_le _ _ (mem_filter.mpr ⟨hq,lt⟩),fun z hz hlt => min'_le _ _ (mem_filter.mpr ⟨hz,hlt⟩)⟩

theorem consecutive_edges (P : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (up : ∀c∈P,∀p∈P,E c p → c<p)
    (uniq : ∀c∈P,∀p∈P,∀q∈P,E c p → E c q → p=q)
    (one : (P.filter (fun z => ∀c∈P,¬E c z)).card≤1) :
    ∀q∈P,∀p∈P,p<q → (∀z∈P,p<z → q≤z) → E p q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq p hp lt next
    have non : P.Nonempty := ⟨p,hp⟩
    let a := P.min' non
    have ha : a∈P := min'_mem _ _
    have ale (v) (hv:v∈P) : a≤v := min'_le _ _ hv
    have la : a∈P.filter (fun z => ∀c∈P,¬E c z) := mem_filter.mpr ⟨ha,fun c hc ec => (Nat.not_lt_of_ge (ale c hc)) (up c hc a ha ec)⟩
    have exists_pred : ∃c∈P,E c q := by
      by_contra! none
      have lq : q∈P.filter (fun z => ∀c∈P,¬E c z) := mem_filter.mpr ⟨hq,none⟩
      have eq := Finset.card_le_one.mp one a la q lq
      have := ale p hp
      omega
    obtain ⟨c,hc,ec⟩ := exists_pred
    have smaller := up c hc q hq ec
    rcases lt_trichotomy c p with lower|eq|higher
    · obtain ⟨s,hs,cs,sp,adj⟩ := next_member hp lower
      have es := ih s (by omega) hs c hc cs adj
      have := uniq c hc s hs q hq es ec
      omega
    · simpa only [eq] using ec
    · have := next c hc higher
      omega

theorem prime_gap {c p : ℕ} (pc : c.Prime) (c2 : c≠2) (pp : p.Prime) (p2 : p≠2)
    (edge : c∣p+1) : 2*c≤p+1 := by
  obtain ⟨k,hk⟩ := edge
  have oc := pc.odd_of_ne_two c2
  have op := pp.odd_of_ne_two p2
  have k2 : 2≤k := by
    by_contra! hh
    interval_cases k
    · simp at hk
    · simp at hk
      obtain ⟨x,hx⟩ := oc
      obtain ⟨y,hy⟩ := op
      omega
  simpa only [hk,mul_comm c k] using Nat.mul_le_mul_right c k2

theorem one_leaf_geometry {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    (P.filter (fun z => ∀c∈P,¬c∣z+1)).card≤1 →
    (∀p∈P,∀q∈P,p<q → 2*p≤q+1) ∧
    (∀p∈P,∀q∈P,p∣q+1 → ∀c∈P,p<c → q≤c) := by
  intro P leaf
  have gap {c p} (hc:c∈P) (hp:p∈P) (edge : c∣p+1) :=
    prime_gap (Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1) (mem_filter.mp hc).2.1
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2.1 edge
  have up {c p} (hc:c∈P) (hp:p∈P) (edge : c∣p+1) : c<p := by
    have := gap hc hp edge
    have := (Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1).two_le
    omega
  have unique := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent hn
  have adj := consecutive_edges P (fun c p => c∣p+1) (fun _ hc _ hp => up hc hp) unique leaf
  constructor
  · intro p hp q hq lt
    obtain ⟨s,hs,ps,sq,next⟩ := next_member hq lt
    have := gap hp hs (adj s hs p hp ps next)
    omega
  · intro p hp q hq edge c hc lt
    obtain ⟨s,hs,ps,sc,next⟩ := next_member hc lt
    have := unique p hp s hs q hq (adj s hs p hp ps next) edge
    omega
theorem prefix_telescopes (f m : ℕ → ℕ) (pr : ∀j,(f j).Prime)
    (edge : ∀j,f (j+1)+1=m j*f j) (k : ℕ) :
    (∏i∈range (k+1),(1+1/(f i:ℚ)))*(f k:ℚ) =
    ((f 0:ℚ)+1)*(∏ i∈range k,(m i:ℚ)) := by
  have nz (j) : (f j:ℚ)≠0 := by exact_mod_cast (pr j).ne_zero
  induction k with
  | zero => simp; field_simp [nz]
  | succ k ih =>
    rw [prod_range_succ (n:=k+1) (f:=fun i => 1+1/(f i:ℚ)),prod_range_succ (n:=k) (f:=fun i => (m i:ℚ))]
    have step : (f (k+1):ℚ)+1=(m k:ℚ)*f k := by exact_mod_cast edge k
    have e : (1+1/(f (k+1):ℚ))*(f (k+1):ℚ)=(m k:ℚ)*f k := by rw [←step]; field_simp [nz]
    rw [mul_assoc,e,←mul_assoc ((f 0:ℚ)+1),←ih]
    ring
/-- Every simple prime between two embedded orbit vertices is itself on the orbit
if the forest has one terminal vertex. -/
theorem prefix_cover (P : Finset ℕ) (f m : ℕ → ℕ)
    (edge : ∀i,f (i+1)+1=m i*f i)
    (direct : ∀p∈P,∀q∈P,p∣q+1 → ∀c∈P,p<c → q≤c)
    (k : ℕ) (fit : ∀i≤k,f i∈P) {z : ℕ} (hz:z∈P)
    (lo : f 0≤z) (hi : z≤f k) : ∃j≤k,f j=z := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,by omega⟩
  | succ k ih =>
    by_cases small : z≤f k
    · obtain ⟨i,hi,eq⟩ := ih (fun l hl => fit l (by omega)) small
      exact ⟨i,by omega,eq⟩
    · have d : f k∣f (k+1)+1 := by rw [edge]; exact dvd_mul_left ..
      have le := direct (f k) (fit k (by omega)) (f (k+1)) (fit _ (by omega)) d z hz (by omega)
      exact ⟨k+1,le_refl _,by omega⟩

theorem orbit_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p^n.factorization p:ℕ):ℚ)) = 2 := by
  have hs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast hs
  push_cast
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          rw [add_div, div_self (pow_pos hq _).ne', add_comm]
  _ = 2 := by
    rw [Finset.prod_div_distrib, hSigma, hN]
    have : (0 : ℚ) < n := by exact_mod_cast hn.2
    field_simp

theorem forest_product (P : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (uniq : ∀c∈P,∀p∈P,∀q∈P,E c p → E c q → p=q)
    (w s : ℕ → ℚ) (C : ℚ) (wp : ∀p∈P,0 ≤ w p) (sp : ∀p∈P,1 ≤ s p) (cp : 1 ≤ C)
    (root : ∀p∈P,w p*s p ≤ C) (edge : ∀c∈P,∀p∈P,E c p → w p*s p ≤ s c) :
    (∏p∈P,w p) ≤ C^((P.filter (fun z => ∀c∈P,¬E c z)).card) := by
  classical
  let L := P.filter (fun z => ∀c∈P,¬E c z)
  let T := P\L
  have cover : L∪T=P := Finset.union_sdiff_of_subset (filter_subset ..)
  have dj : Disjoint L T := disjoint_sdiff
  have lt {p} (hp:p∈L) : p∈P := (mem_filter.mp hp).1
  have tp {p} (hp:p∈T) : p∈P := (mem_sdiff.mp hp).1
  have eg (p) (hp:p∈T) : ∃c∈P,E c p := by
    by_contra! bad
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨tp hp,bad⟩)
  let pred (p : ℕ) := if h:p∈T then (eg p h).choose else 0
  have pgood (p) (hp:p∈T) : pred p ∈ P ∧ E (pred p) p := by
    simpa only [pred,dif_pos hp] using (eg p hp).choose_spec
  have inj : ∀i∈T,∀j∈T,pred i=pred j → i=j := by
    intro i hi j hj eq
    exact uniq _ (pgood i hi).1 i (tp hi) j (tp hj) (pgood i hi).2 (eq ▸ (pgood j hj).2)
  have spos p (hp:p∈P) : 0<s p := lt_of_lt_of_le (by norm_num) (sp p hp)
  have joint p (hp:p∈P) : 0 ≤ w p*s p := mul_nonneg (wp p hp) (spos p hp).le
  have lcap : (∏p∈L,w p*s p) ≤ C^L.card := by
    simpa using (Finset.prod_le_prod (fun p hp => joint p (lt hp)) (fun p hp => root p (lt hp)))
  have tcap : (∏p∈T,w p*s p) ≤ ∏p∈P,s p := by
    calc _ ≤ ∏p∈T,s (pred p) := Finset.prod_le_prod (fun p hp => joint p (tp hp))
            (fun p hp => edge (pred p) (pgood p hp).1 p (tp hp) (pgood p hp).2)
      _ = ∏p∈T.image pred,s p := (Finset.prod_image (by intro i hi j hj; exact inj i hi j hj)).symm
      _ ≤ ∏p∈P,s p := by
        apply Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) (fun p hp => ?_) (fun p hp _ => sp p hp)
        · obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
          exact (pgood z hz).1
        · obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
          exact (spos _ (pgood z hz).1).le
  have posProd : 0 < ∏p∈P,s p := prod_pos spos
  apply le_of_mul_le_mul_right (a:=∏p∈P,s p) _ posProd
  rw [←prod_mul_distrib]
  nth_rw 1 [←cover]
  rw [prod_union dj]
  exact mul_le_mul lcap tcap (prod_nonneg (fun p hp => joint p (tp hp))) (pow_nonneg (by linarith) _)

theorem forest_tail_bound (P : Finset ℕ) (y : ℕ) (hy : 0<y)
    (uniq : ∀c∈P,∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q)
    (gap : ∀c∈P,∀p∈P,c∣p+1 → 2*c ≤ p+1) (big : ∀p∈P,2 ≤ p) :
    (∏p∈P.filter (y<·),(1+1/(p:ℚ))) ≤ (1+2/(y:ℚ))^((P.filter (fun z => ∀c∈P,¬c∣z+1)).card) := by
  let C : ℚ := 1+2/(y:ℚ)
  let w := fun p : ℕ => if y<p then (1+1/(p:ℚ)) else 1
  let s := fun p : ℕ => if y<p then (p:ℚ)/(p-1) else C
  have yq : (0:ℚ)<y := by exact_mod_cast hy
  have cp : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have wp p (_:p∈P) : 0 ≤ w p := by dsimp only [w]; split_ifs <;> positivity
  have sp p (hp:p∈P) : 1 ≤ s p := by
    dsimp only [s]
    split_ifs with h
    · have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p from big p hp)
      apply (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr
      linarith
    · exact cp
  have root p (hp:p∈P) : w p*s p ≤ C := by
    dsimp only [w,s]
    split_ifs with h
    · have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p from big p hp)
      have yp : (y:ℚ)+1 ≤ p := by exact_mod_cast h
      dsimp only [C]
      have eq : (1+1/(p:ℚ))*(p/(p-1))=1+2/(p-1) := by field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)≠0 by linarith]; ring
      rw [eq]
      gcongr
      linarith
    · simp
  have edge c (hc:c∈P) p (hp:p∈P) (dv:c∣p+1) : w p*s p ≤ s c := by
    by_cases high : y<c
    · have sg := gap c hc p hp dv
      have cc := big c hc
      have h : y<p := by omega
      have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p from big p hp)
      have cq : (1:ℚ)<c := by exact_mod_cast (show 1<c from cc)
      have gq : 2*(c:ℚ) ≤ p+1 := by exact_mod_cast sg
      simp only [w,s,if_pos high,if_pos h]
      have eq : (1+1/(p:ℚ))*(p/(p-1))=((p:ℚ)+1)/(p-1) := by field_simp
      rw [eq,div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)]
      nlinarith
    · simpa only [s,if_neg high] using root p hp
  have result := forest_product P (fun c p => c∣p+1) uniq w s C wp sp cp root edge
  rw [Finset.prod_filter]
  exact result
open Filter Topology
theorem separate_approx (f m : ℕ → ℕ) (inc : StrictMono f) (pr : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i)
    (C : Set ℚ) (hc : IsCompact C) :
    ∃k t : ℕ, ∀x∈C,0 ≤ x → ∀h : ℚ,1 ≤ h → h ≤ 1+1/((t:ℚ)+1) →
       ∃i ≤ k, ¬(x*h*(((∏ b∈range i,m b) : ℕ):ℚ) ≤ f i ∧
       (f i:ℚ) ≤ x*h*(((∏ b∈range i,m b) : ℕ):ℚ)+1) := by
  classical
  by_contra! bad
  let T := fun a : ℕ×ℕ => {x : ℚ | x*(((∏ b∈range a.1,m b) : ℕ):ℚ) ≤ f a.1 ∧
       (f a.1:ℚ) ≤ x*(1+1/((a.2:ℚ)+1))*(((∏ b∈range a.1,m b) : ℕ):ℚ)+1}
  have closed (a) : IsClosed (T a) := (isClosed_le (continuous_id.mul continuous_const) continuous_const).inter
    (isClosed_le continuous_const (((continuous_id.mul continuous_const).mul continuous_const).add continuous_const))
  have some (U : Finset (ℕ×ℕ)) : (C ∩ ⋂ i∈U,T i).Nonempty := by
    let k := U.sup Prod.fst
    let t := U.sup Prod.snd
    obtain ⟨x,hx,xp,h,hl,hh,all⟩ := bad k t
    refine ⟨x,hx,Set.mem_iInter₂.mpr ?_⟩
    intro a ha
    have ka : a.1 ≤ k := le_sup ha
    have ta : a.2 ≤ t := le_sup ha
    have z := all a.1 ka
    have non : (0:ℚ) ≤ ((∏ b∈range a.1,m b) : ℕ) := by positivity
    have or : h ≤ 1+1/((a.2:ℚ)+1) := by
      apply hh.trans
      gcongr
    constructor
    · exact (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl xp) non).trans z.1
    · exact z.2.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left or xp) non) (le_refl 1))
  obtain ⟨x,_,hx⟩ := hc.inter_iInter_nonempty T closed some
  have all := Set.mem_iInter.mp hx
  apply no_rational_ratio f m inc pr edge x
  intro i
  refine ⟨(all (i,0)).1,?_⟩
  let z : ℚ := ((∏ b∈range i,m b) : ℕ)
  have lim : Tendsto (fun t : ℕ => x*(1+1/((t:ℚ)+1))*z+1) atTop (𝓝 (x*z+1)) := by
    have e : Tendsto (fun t : ℕ => 1/((t:ℚ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (((tendsto_const_nhds (x:=x)).mul ((tendsto_const_nhds (x:=(1:ℚ))).add e)).mul
        (tendsto_const_nhds (x:=z))).add (tendsto_const_nhds (x:=(1:ℚ)))
  exact ge_of_tendsto' lim (fun t => (all (i,t)).2)

theorem prefix_endpoint_band (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀i,f (i+1)+1=m i*f i) (j k : ℕ) (le : j ≤ k) :
    let u := (f k:ℚ)/(((∏ b∈range k,m b) : ℕ):ℚ)
    u*(((∏ b∈range j,m b) : ℕ):ℚ) ≤ f j ∧ (f j:ℚ) ≤ u*(((∏ b∈range j,m b) : ℕ):ℚ)+1 := by
  have m2 (i) : 2 ≤ m i := by
    have lt : f i < f (i+1) := inc (Nat.lt_succ_self i)
    have e := edge i
    by_contra! neg
    have h := Nat.mul_le_mul_right (f i) (show m i ≤ 1 by omega)
    rw [one_mul] at h
    omega
  have pos i : (0:ℚ) < ((∏ b∈range i,m b) : ℕ) := by
    exact_mod_cast (Finset.prod_pos (fun j (_:j∈range i) => lt_of_lt_of_le (by decide : 0<2) (m2 j)))
  have step (i) : (((∏ b∈range (i+1),m b) : ℕ):ℚ)=(((∏ b∈range i,m b) : ℕ):ℚ)*(m i:ℚ) := by simp [prod_range_succ]
  let u := (f k:ℚ)/(((∏ b∈range k,m b) : ℕ):ℚ)
  have base : u*(((∏ b∈range k,m b) : ℕ):ℚ)=(f k:ℚ) := div_mul_cancel₀ _ (pos k).ne'
  have back i (ih : u*(((∏ b∈range (i+1),m b) : ℕ):ℚ) ≤ f (i+1) ∧ (f (i+1):ℚ) ≤ u*(((∏ b∈range (i+1),m b) : ℕ):ℚ)+1) :
      u*(((∏ b∈range i,m b) : ℕ):ℚ) ≤ f i ∧ (f i:ℚ) ≤ u*(((∏ b∈range i,m b) : ℕ):ℚ)+1 := by
    have e : (f (i+1):ℚ)+1=(m i:ℚ)*f i := by exact_mod_cast edge i
    have big : (2:ℚ) ≤ m i := by exact_mod_cast m2 i
    rw [step] at ih
    constructor
    · apply le_of_mul_le_mul_right (a:=(m i:ℚ)) _ (by linarith)
      linarith only [e,ih.1]
    · apply le_of_mul_le_mul_right (a:=(m i:ℚ)) _ (by linarith)
      linarith only [e,ih.2,big]
  have aux (d : ℕ) (hd : d ≤ k) : u*(((∏ b∈range (k-d),m b) : ℕ):ℚ) ≤ f (k-d) ∧
      (f (k-d):ℚ) ≤ u*(((∏ b∈range (k-d),m b) : ℕ):ℚ)+1 := by
    induction d with
    | zero => simp only [Nat.sub_zero,base]; exact ⟨le_rfl,by linarith⟩
    | succ d ih =>
      apply back
      simpa only [show k-(d+1)+1=k-d by omega] using ih (by omega)
  simpa only [show k-(k-j)=j by omega] using aux (k-j) (by omega)
theorem uniform_tail_cut (W t : ℕ) :
    ∃ y : ℕ, 0<y ∧ (1+2/(y:ℚ))^W ≤ 1+1/((t:ℚ)+1) := by
  have z : Tendsto (fun n : ℕ => 1/((n:ℚ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have seq : Tendsto (fun n : ℕ => (1+(2:ℚ)*(1/((n:ℚ)+1)))^W) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℚ))).add ((tendsto_const_nhds (x:=(2:ℚ))).mul z)).pow W
  have gt : (1:ℚ)<1+1/((t:ℚ)+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,hj⟩ := (seq.eventually_lt_const gt).exists
  exact ⟨j+1,by omega,by simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using hj.le⟩

/-- With a bounded number of leaves and repeated prime factors, arbitrarily long
prefixes force arbitrarily many bounded simple primes outside the prefix. -/
theorem exterior_concentration (f m : ℕ → ℕ) (B W L : ℕ) (inc : StrictMono f) (pr : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) :
    ∃k y : ℕ, ∀K≥k,∀n,Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let X := (range (K+1)).image f
      S.card ≤ B → (P.filter (fun z => ∀c∈P,¬c∣z+1)).card ≤ W →
      (∀j ≤ K,f j∈P) → L < ((P\X).filter (· ≤ y)).card := by
  classical
  let scale := fun z : ℚ => z*((f 0:ℚ)+1)/2
  obtain ⟨Z,compact,products⟩ := compact_unit_products (B+1+L)
  let C := scale '' Z
  have hc : IsCompact C := compact.image ((continuous_id.mul continuous_const).div_const 2)
  obtain ⟨k,t,sep⟩ := separate_approx f m inc pr edge C hc
  obtain ⟨y,yp,cut⟩ := uniform_tail_cut W t
  refine ⟨k,y,?_⟩
  intro K hk n hn S P X cap width fit
  by_contra! few
  let T := (P\X).filter (y<·)
  let E := n.primeFactors\(X∪T)
  let w := fun p : ℕ => 1+1/((p^n.factorization p:ℕ):ℚ)
  let v := fun p : ℕ => 1+1/(p:ℚ)
  let h := ∏p∈T,v p
  let x := scale (∏p∈E,w p)
  have ss : X⊆P := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hj
    exact fit j (by omega)
  have tt : T⊆P := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1
  have psub : P⊆n.primeFactors := filter_subset .. 
  have dis : Disjoint X T := disjoint_left.mpr (fun _ hx ht => (mem_sdiff.mp (mem_filter.mp ht).1).2 hx)
  have cover : (X∪T)∪E=n.primeFactors := union_sdiff_of_subset (union_subset (ss.trans psub) (tt.trans psub))
  have ecover : E⊆(insert 2 S)∪((P\X).filter (· ≤ y)) := by
    intro p hp
    obtain ⟨pn,absent⟩ := mem_sdiff.mp hp
    by_cases p2 : p=2
    · exact mem_union_left _ (mem_insert.mpr (Or.inl p2))
    by_cases val : n.factorization p=1
    · have px : p∈P\X := mem_sdiff.mpr ⟨mem_filter.mpr ⟨pn,p2,val⟩,fun z => absent (mem_union_left _ z)⟩
      have small : p ≤ y := by
        by_contra! hgt
        exact absent (mem_union_right _ (mem_filter.mpr ⟨px,hgt⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨px,small⟩)
    · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨pn,p2,val⟩ : p∈S))
  have size : E.card ≤ B+1+L := by
    have := (card_le_card ecover).trans (card_union_le ..)
    have := card_insert_le 2 S
    omega
  have mem : x∈C := ⟨_,products E (fun p => p^n.factorization p) size,rfl⟩
  have xpos : 0 ≤ x := by dsimp [x,scale,w]; positivity
  have v1 (p) : 1 ≤ v p := le_add_of_nonneg_right (by positivity)
  have posh : 1 ≤ h := Finset.one_le_prod (fun p _ => v1 p)
  have hs : h ≤ 1+1/((t:ℚ)+1) := by
    have su : T⊆P.filter (y<·) := fun p hp => mem_filter.mpr ⟨tt hp,(mem_filter.mp hp).2⟩
    have comp := Finset.prod_le_prod_of_subset_of_one_le su (fun p _ => (by norm_num : (0:ℚ) ≤ 1).trans (v1 p))
      (fun p _ _ => v1 p)
    have ug := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent hn
    have fg := forest_tail_bound P y yp ug (fun c hc p hp => prime_gap
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1) (mem_filter.mp hc).2.1
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2.1)
      (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    exact comp.trans (fg.trans ((pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) width).trans cut))
  have simple {p} (hp:p∈P) : w p=v p := by dsimp [w,v]; rw [(mem_filter.mp hp).2.2,pow_one]
  have Xeq : (∏p∈X,w p)=∏i∈range (K+1),v (f i) := by
    rw [show (∏p∈X,w p)=∏p∈X,v p from prod_congr rfl (fun _ hp => simple (ss hp))]
    exact prod_image (fun i _ j _ eq => inc.injective eq)
  have Teq : (∏p∈T,w p)=h := prod_congr rfl (fun _ hp => simple (tt hp))
  have bal := orbit_balance hn
  change (∏p∈n.primeFactors,w p)=2 at bal
  rw [←cover,prod_union disjoint_sdiff,prod_union dis,Xeq,Teq] at bal
  change (∏i∈range (K+1),v (f i))*h*(∏p∈E,w p)=2 at bal
  have tel := prefix_telescopes f m pr edge K
  change (∏i∈range (K+1),v (f i))*(f K:ℚ)=((f 0:ℚ)+1)*(∏i∈range K,(m i:ℚ)) at tel
  have mn i : m i≠0 := by have e := edge i; intro eq; rw [eq,zero_mul] at e; omega
  have pm : (((∏ b∈range K,m b) : ℕ):ℚ)≠0 := by exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun j (_:j∈range K) => mn j)
  have right : x*h=(f K:ℚ)/(((∏ b∈range K,m b) : ℕ):ℚ) := by
    apply (eq_div_iff pm).mpr
    dsimp only [x,scale]
    rw [show (((∏ b∈range K,m b) : ℕ):ℚ)=∏i∈range K,(m i:ℚ) by simp]
    linear_combination (norm := ring_nf) -(∏p∈E,w p)*h*tel/2+(f K:ℚ)*bal/2
  obtain ⟨i,hi,fail⟩ := sep x mem xpos h posh hs
  rw [right] at fail
  exact fail (prefix_endpoint_band f m inc edge i K (hi.trans hk))
/-- Removing the vertices of a path creates at most one extra root,
because only its last vertex has an outgoing edge to the complement. -/
theorem pruned_width (P : Finset ℕ) (f : ℕ → ℕ) (k : ℕ)
    (fit : ∀j ≤ k,f j∈P) (edge : ∀j,f j∣f (j+1)+1)
    (uniq : ∀c∈P,∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q) :
    let X := (range (k+1)).image f
    let R := P\X
    (R.filter (fun z => ∀c∈R,¬c∣z+1)).card ≤ (P.filter (fun z => ∀c∈P,¬c∣z+1)).card+1 := by
  classical
  intro X R
  let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
  let A := R.filter (fun z => ∀c∈R,¬c∣z+1)
  let N := A\L
  have tail (z) (hz:z∈N) : z∈P ∧ f k∣z+1 := by
    obtain ⟨za,zl⟩ := mem_sdiff.mp hz
    obtain ⟨zr,no⟩ := mem_filter.mp za
    obtain ⟨zp,zx⟩ := mem_sdiff.mp zr
    have pred : ∃c∈P,c∣z+1 := by
      by_contra! none
      exact zl (mem_filter.mpr ⟨zp,none⟩)
    obtain ⟨c,hc,d⟩ := pred
    have cx : c∈X := by by_contra h; exact no c (mem_sdiff.mpr ⟨hc,h⟩) d
    obtain ⟨j,hj,rfl⟩ := mem_image.mp cx
    have le : j ≤ k := by have := mem_range.mp hj; omega
    by_cases eq : j=k
    · exact ⟨zp,eq ▸ d⟩
    · have s := uniq (f j) hc z zp (f (j+1)) (fit _ (by omega)) d (edge j)
      exact (zx (mem_image.mpr ⟨j+1, mem_range.mpr (by omega),s.symm⟩)).elim
  have atmost : N.card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq =>
    uniq (f k) (fit k le_rfl) p (tail p hp).1 q (tail q hq).1 (tail p hp).2 (tail q hq).2)
  have sub : A⊆L∪N := fun p hp => by
    by_cases l : p∈L
    · exact mem_union_left _ l
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,l⟩)
  have a := (card_le_card sub).trans (card_union_le ..)
  change A.card ≤ L.card+1
  omega

/-- Any counterexample family realizing the first prime ray also realizes a
second infinite ray with disjoint range at the same witnesses. -/
theorem second_disjoint_ray (f m : ℕ → ℕ) (B W : ℕ) (inc : StrictMono f) (pr : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) (n : ℕ → ℕ)
    (hn : ∀i,Erdos1052.IsUnitaryPerfect (n i))
    (core : ∀i,((n i).primeFactors.filter (fun z => z≠2 ∧ (n i).factorization z≠1)).card ≤ B) :
    let P := fun i => (n i).primeFactors.filter (fun z => z≠2 ∧ (n i).factorization z=1)
    (∀i, ((P i).filter (fun z => ∀c∈P i,¬c∣z+1)).card ≤ W) →
    (∀i,∀j ≤ i,f j∈P i) →
    ∃g : ℕ → ℕ, StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g j∣g (j+1)+1) ∧
      (∀a b,f a≠g b) ∧ ∀k A : ℕ,∃i≥A, k ≤ i ∧ ∀j ≤ k,g j∈P i := by
  classical
  intro P width fit
  let X := fun i => (range (i+1)).image f
  let R := fun i => P i\X i
  have sub i : R i⊆P i := sdiff_subset
  have un i := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent (hn i)
  have ed j : f j∣f (j+1)+1 := by rw [edge]; exact dvd_mul_left ..
  have widthR i : ((R i).filter (fun z => ∀c∈R i,¬c∣z+1)).card ≤ W+1 :=
    (pruned_width (P i) f i (fit i) ed (un i)).trans (Nat.add_le_add_right (width i) 1)
  have rise i c (hc:c∈R i) p (hp:p∈R i) (d:c∣p+1) : c<p := by
    have cm := mem_filter.mp (sub i hc)
    have pm := mem_filter.mp (sub i hp)
    have pc := Nat.prime_of_mem_primeFactors cm.1
    have gap := prime_gap pc cm.2.1 (Nat.prime_of_mem_primeFactors pm.1) pm.2.1 d
    have := pc.two_le
    omega
  have many (L : ℕ) : ∃Y A : ℕ,∀i≥A,L < ((R i).filter (· ≤ Y)).card := by
    obtain ⟨k,y,get⟩ := exterior_concentration f m B W L inc pr edge
    exact ⟨y,k,fun i hi => get i hi (n i) (hn i) (core i) (width i) (fit i)⟩
  obtain ⟨g,gi,ge,hit⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.coherent_ray
    R (W+1) many widthR rise (fun i c hc p hp q hq => un i c (sub i hc) p (sub i hp) q (sub i hq))
  refine ⟨g,gi,?_,ge,?_,?_⟩
  · intro j
    obtain ⟨i,_,h⟩ := hit j 0
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp (sub i (h j le_rfl))).1
  · intro a b eq
    obtain ⟨i,hi,mem⟩ := hit b a
    exact (mem_sdiff.mp (mem b le_rfl)).2 (mem_image.mpr ⟨a,mem_range.mpr (by omega),eq⟩)
  · intro k A
    obtain ⟨i,hi,mem⟩ := hit k (max A k)
    exact ⟨i,by omega,by omega,fun j hj => sub i (mem j hj)⟩

/-- A single terminal simple prime never suffices for arbitrarily long
prefixes, even without a bound on the multipliers or the dyadic valuation. -/
theorem one_leaf_exclusion (f m : ℕ → ℕ) (B : ℕ) (inc : StrictMono f) (pr : ∀i,(f i).Prime)
    (edge : ∀i,f (i+1)+1=m i*f i) :
    ∃k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      S.card ≤ B → (P.filter (fun z => ∀c∈P,¬c∣z+1)).card ≤ 1 → ∃j ≤ k, f j∉P := by
  obtain ⟨k,y,conc⟩ := exterior_concentration f m B 1 (f 0) inc pr edge
  let K := max k y
  refine ⟨K,?_⟩
  intro n hn S P cap leaf
  by_contra! fit
  have h := conc K (Nat.le_max_left ..) n hn cap leaf fit
  have adj := (one_leaf_geometry hn leaf).2
  let X := (range (K+1)).image f
  have sub : (P\X).filter (· ≤ y) ⊆ range (f 0) := by
    intro p hp
    obtain ⟨out,small⟩ := mem_filter.mp hp
    obtain ⟨pin,nx⟩ := mem_sdiff.mp out
    apply mem_range.mpr
    by_contra! lo
    have high : y ≤ f K := (Nat.le_max_right ..).trans (show K ≤ f K from inc.id_le K)
    obtain ⟨j,hj,eq⟩ := prefix_cover P f m edge adj K fit pin lo (small.trans high)
    exact nx (mem_image.mpr ⟨j,mem_range.mpr (by omega),eq⟩)
  have c := card_le_card sub
  simp only [card_range] at c
  exact Nat.not_lt_of_ge c h

theorem forest_reserve (P : Finset ℕ) (f : ℕ → ℕ) (K : ℕ)
    (inc : StrictMono f) (fit : ∀j ≤ K,f j∈P) (step : ∀j,f j∣f (j+1)+1)
    (uniq : ∀c∈P,∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q) :
    ∃Z : Finset ℕ, Z.card ≤ (P.filter (fun p => ∀c∈P,¬c∣p+1)).card ∧
    ∀j<K,∀r∈P,r∣f (j+1)+1 → r≠f j → r∈Z := by
  classical
  let L := P.filter (fun p => ∀c∈P,¬c∣p+1)
  let N := P\L
  have alt (p) (hp:p∈N) : ∃c∈P,c∣p+1 := by
    by_contra! no
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,no⟩)
  let isStep := fun p => ∃j<K,f (j+1)=p
  let pred (p : ℕ) := if a : isStep p then f a.choose else if b : p∈N then (alt p b).choose else 0
  have designated (j) (hj:j<K) : pred (f (j+1))=f j := by
    have ex : isStep (f (j+1)) := ⟨j,hj,rfl⟩
    dsimp only [pred]; rw [dif_pos ex]
    apply congrArg f
    have := inc.injective ex.choose_spec.2
    omega
  have good (p) (hp:p∈N) : pred p∈P ∧ pred p∣p+1 := by
    by_cases h : isStep p
    · have a := h.choose_spec
      have use := step h.choose
      rw [a.2] at use
      simpa only [pred,dif_pos h] using And.intro (fit h.choose (Nat.le_of_lt a.1)) use
    · simpa only [pred,dif_neg h,dif_pos hp] using (alt p hp).choose_spec
  have inj : ∀a∈N,∀b∈N,pred a=pred b → a=b := by
    intro a ha b hb eq
    exact uniq _ (good a ha).1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 (good a ha).2 (eq ▸ (good b hb).2)
  have subset : N.image pred ⊆ P := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (good p hp).1
  refine ⟨P\N.image pred,?_,?_⟩
  · rw [card_sdiff_of_subset subset,card_image_of_injOn (fun a ha b hb => inj a ha b hb)]
    have c : N.card=P.card-L.card := card_sdiff_of_subset (filter_subset ..)
    change P.card-N.card ≤ L.card
    omega
  · intro j hj r hr hd ne
    refine mem_sdiff.mpr ⟨hr,?_⟩
    intro mem
    obtain ⟨p,hp,eq⟩ := mem_image.mp mem
    have d := (good p hp).2
    rw [eq] at d
    have pe := uniq r hr p (mem_sdiff.mp hp).1 _ (fit (j+1) (by omega)) d hd
    rw [pe,designated j hj] at eq
    exact ne eq.symm

theorem divisors_in_support (f m : ℕ → ℕ) (inc : StrictMono f)
    (rel : ∀j,f (j+1)+1=m j*f j) (K : ℕ) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    (∀j ≤ K,f j∈P) → ∃T : Finset ℕ,
      T.card ≤ S.card+(P.filter (fun p => ∀c∈P,¬c∣p+1)).card ∧
      ∀j<K,∀r,r.Prime → r≠2 → r∣m j → r∈T := by
  intro P S fit
  have ed i : f i∣f (i+1)+1 := by rw [rel]; exact dvd_mul_left ..
  have un := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent hn
  obtain ⟨Z,cardZ,other⟩ := forest_reserve P f K inc fit ed un
  refine ⟨S∪Z,(card_union_le ..).trans (Nat.add_le_add_left cardZ _),?_⟩
  intro j hj r rp r2 div
  have fq := mem_filter.mp (fit (j+1) (by omega))
  have weight : f (j+1)+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    have d := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) fq.1
    simpa only [fq.2.2,pow_one,add_comm (f (j+1)) 1] using d
  have md : m j∣f (j+1)+1 := by rw [rel]; exact dvd_mul_right ..
  have rd := div.trans md
  have rn : r∣n := (rp.dvd_mul.mp (rd.trans weight)).resolve_left
    (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
  have pf := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  by_cases single : n.factorization r=1
  · apply mem_union_right
    apply other j hj r (mem_filter.mpr ⟨pf,r2,single⟩) rd
    intro eq
    have square : r^2∣2*n := by
      apply Dvd.dvd.trans _ weight
      rw [rel,←eq,pow_two]
      exact Nat.mul_dvd_mul div (dvd_refl r)
    have v := (rp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide : 2≠0) hn.2.ne')).mp square
    rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,single] at v
    simp [Nat.prime_two.factorization,r2] at v
  · exact mem_union_left _ (mem_filter.mpr ⟨pf,r2,single⟩)

theorem finite_support (f m : ℕ → ℕ) (inc : StrictMono f) (rel : ∀j,f (j+1)+1=m j*f j)
    (B W : ℕ) (embed : ∀K : ℕ,∃n,Erdos1052.IsUnitaryPerfect n ∧
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      S.card ≤ B ∧ (P.filter (fun p => ∀c∈P,¬c∣p+1)).card ≤ W ∧ (∀j ≤ K,f j∈P)) :
    ∃T : Finset ℕ,T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣m j → r∈T := by
  classical
  let U := {r : ℕ | r.Prime ∧ r≠2 ∧ ∃j,r∣m j}
  have every (R : Finset ℕ) (hs : (R : Set ℕ) ⊆ U) : R.card ≤ B+W := by
    have sel (r) (hr:r∈R) : ∃j,r∣m j := (hs hr).2.2
    let at' (r) := if h:r∈R then (sel r h).choose else 0
    let K := R.sup at' +1
    obtain ⟨n,hn,hb,hw,fit⟩ := embed K
    obtain ⟨T,cardT,includes⟩ := divisors_in_support f m inc rel K hn fit
    have sub : R⊆T := by
      intro r hr
      have h := hs hr
      have use : r∣m (at' r) := by simpa only [at',dif_pos hr] using (sel r hr).choose_spec
      apply includes (at' r) _ r h.1 h.2.1 use
      dsimp only [K]; exact Nat.lt_succ_of_le (le_sup hr)
    exact (card_le_card sub).trans (cardT.trans (Nat.add_le_add hb hw))
  have fin : U.Finite := by
    by_contra h
    obtain ⟨R,sub,cardR⟩ := Set.Infinite.exists_subset_card_eq h (B+W+1)
    have := every R sub
    omega
  exact ⟨fin.toFinset,every _ (by simp),fun j r rp r2 d => fin.mem_toFinset.mpr ⟨rp,r2,j,d⟩⟩
theorem concentrated_prime (s : ℕ → ℕ) (T : Finset ℕ) (nz : ∀j,s j≠0)
    (support : ∀j r,r.Prime → r≠2 → r∣s j → r∈T)
    (large : ∀D,∃j,D<s j) :
    ∃r,r.Prime ∧ (r=2 ∨ r∈T) ∧ ∀e N,∃j≥N,r^e∣s j := by
  classical
  let R := (insert 2 T).filter Nat.Prime
  have exists_large : ∃r∈R,∀D,∃j,D<(s j).factorization r := by
    by_contra! bounded
    let v := fun r => if h : r∈R then (bounded r h).choose else 0
    have cap r (hr:r∈R) j : (s j).factorization r ≤ v r := by
      simpa only [v,dif_pos hr] using (bounded r hr).choose_spec j
    let D := ∏r∈R,r^v r
    obtain ⟨j,too⟩ := large D
    have sub : (s j).primeFactors⊆R := by
      intro r hr
      have p := Nat.prime_of_mem_primeFactors hr
      refine mem_filter.mpr ⟨?_,p⟩
      by_cases r2 : r=2
      · exact mem_insert.mpr (Or.inl r2)
      · exact mem_insert_of_mem (support j r p r2 (Nat.dvd_of_mem_primeFactors hr))
    have eq : (∏r∈(s j).primeFactors,r^(s j).factorization r)=∏r∈R,r^(s j).factorization r := by
      apply prod_subset sub
      intro r hr out
      have : (s j).factorization r=0 := by
        apply Finsupp.notMem_support_iff.mp
        exact fun mem => out mem
      simp [this]
    have le : s j ≤ D := by
      calc s j = _ := Nat.prod_primeFactors_pow_factorization (nz j)
           _ = _ := eq
           _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => Nat.pow_le_pow_right
             (mem_filter.mp hr).2.pos (cap r hr j))
    omega
  obtain ⟨r,hr,un⟩ := exists_large
  obtain ⟨inR,pr⟩ := mem_filter.mp hr
  refine ⟨r,pr,mem_insert.mp inR,?_⟩
  intro e N
  let high := (range N).sup (fun i => (s i).factorization r)
  obtain ⟨j,hj⟩ := un (max e high)
  refine ⟨j,?_,(pr.pow_dvd_iff_le_factorization (nz j)).mpr (by omega)⟩
  by_contra! low
  have a : (s j).factorization r ≤ high := le_sup (f:=fun i => (s i).factorization r) (mem_range.mpr low)
  omega

theorem twice_forces {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (f m : ℕ → ℕ) (inc : StrictMono f) (edge : ∀j,f (j+1)+1=m j*f j)
    {p i j : ℕ} (pr : p.Prime) (odd : p≠2) (diff : i<j) (di:p∣m i) (dj:p∣m j) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    f (i+1)∈P → f (j+1)∈P →
    p∈n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1) := by
  intro P fi fj
  have gets (k) (dk:p∣m k) : p∣f (k+1)+1 := by rw [edge]; exact dk.trans (dvd_mul_right ..)
  have fit := mem_filter.mp fi
  have weight : f (i+1)+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    have d := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) fit.1
    simpa only [fit.2.2,pow_one,add_comm (f (i+1)) 1] using d
  have pn : p∣n := (pr.dvd_mul.mp ((gets i di).trans weight)).resolve_left
    (fun d => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have pf := Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩
  refine mem_filter.mpr ⟨pf,odd,?_⟩
  intro single
  have un := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent hn
  have eq := un p (mem_filter.mpr ⟨pf,odd,single⟩) _ fi _ fj (gets i di) (gets j dj)
  have a := inc.injective eq
  omega

theorem shared_smooth_tail (f m g s : ℕ → ℕ) (T : Finset ℕ) (B q : ℕ)
    (fi : StrictMono f) (gi : StrictMono g) (fe : ∀i,f (i+1)+1=m i*f i)
    (ge : ∀i,g (i+1)+1=s i*g i) (support : ∀i p,p.Prime → p≠2 → p∣m i ∨ p∣s i → p∈T)
    (embed : ∀K : ℕ,∃n,Erdos1052.IsUnitaryPerfect n ∧
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      S.card ≤ B ∧ 3∈S ∧ q∈S ∧ ∀j ≤ K,f j∈P ∧ g j∈P) :
    ∃R : Finset ℕ, (insert 3 (insert q R)).card ≤ B ∧
     (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣m j) ∨ (∀N,∃j≥N,p∣s j))) ∧
     ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣m j ∨ p∣s j → p∈R := by
  classical
  let often := fun (d : ℕ → ℕ) p => ∀N,∃j≥N,p∣d j
  let R := T.filter (fun p => p.Prime ∧ p≠2 ∧ (often m p ∨ often s p))
  have dup (d : ℕ → ℕ) (p) (ch : often d p) : ∃i j,i<j ∧ p∣d i ∧ p∣d j := by
    obtain ⟨i,_,a⟩ := ch 0
    obtain ⟨j,hi,b⟩ := ch (i+1)
    exact ⟨i,j,by omega,a,b⟩
  have lens (p) (hp:p∈R) : ∃k,∀n,Erdos1052.IsUnitaryPerfect n →
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      (∀j ≤ k,f j∈P ∧ g j∈P) → p∈n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1) := by
    obtain ⟨_,pr,odd,a|b⟩ := mem_filter.mp hp
    · obtain ⟨i,j,ij,di,dj⟩ := dup m p a
      exact ⟨j+1,fun n hn fit => twice_forces hn f m fi fe pr odd ij di dj (fit (i+1) (by omega)).1 (fit _ le_rfl).1⟩
    · obtain ⟨i,j,ij,di,dj⟩ := dup s p b
      exact ⟨j+1,fun n hn fit => twice_forces hn g s gi ge pr odd ij di dj (fit (i+1) (by omega)).2 (fit _ le_rfl).2⟩
  let lens' p := if hp : p∈R then (lens p hp).choose else 0
  let K := R.sup lens'
  obtain ⟨n,hn,cap,three,qq,fit⟩ := embed K
  have subset : insert 3 (insert q R) ⊆ n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1) := by
    refine insert_subset three (insert_subset qq ?_)
    intro p hp
    have le : (lens p hp).choose ≤ K := by simpa only [lens',dif_pos hp] using (le_sup (f:=lens') hp)
    exact (lens p hp).choose_spec n hn (fun j hj => fit j (hj.trans le))
  refine ⟨R,(card_le_card subset).trans cap,fun _ hp => (mem_filter.mp hp).2,?_⟩
  let Z := T\R
  have stop (p) (hp:p∈Z) : ∃N,∀j≥N,p.Prime → p≠2 → ¬p∣m j ∧ ¬p∣s j := by
    obtain ⟨inT,out⟩ := mem_sdiff.mp hp
    by_cases pr : p.Prime
    · by_cases odd : p≠2
      · have a : ¬often m p := fun h => out (mem_filter.mpr ⟨inT,pr,odd,Or.inl h⟩)
        have b : ¬often s p := fun h => out (mem_filter.mpr ⟨inT,pr,odd,Or.inr h⟩)
        change ¬∀N,∃j≥N,p∣m j at a
        change ¬∀N,∃j≥N,p∣s j at b
        push Not at a b
        exact ⟨max a.choose b.choose,fun j hj _ _ => ⟨a.choose_spec j (by omega),b.choose_spec j (by omega)⟩⟩
      · exact ⟨0,fun _ _ _ ne => (odd ne).elim⟩
    · exact ⟨0,fun _ _ hp _ => (pr hp).elim⟩
  let stop' p := if h:p∈Z then (stop p h).choose else 0
  refine ⟨Z.sup stop',?_⟩
  intro j hj p pr odd dv
  by_contra out
  have hp : p∈Z := mem_sdiff.mpr ⟨support j p pr odd dv,out⟩
  have le : (stop p hp).choose ≤ Z.sup stop' := by simpa only [stop',dif_pos hp] using (le_sup (f:=stop') hp)
  exact dv.elim ((stop p hp).choose_spec j (le.trans hj) pr odd).1 ((stop p hp).choose_spec j (le.trans hj) pr odd).2

/-- Both independent chains have bounded multipliers. -/
def H1 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ) (g s : ℕ → ℕ),
    let f := fun j => 3*u j+1
    (StrictMono u ∧ (∀j,(f j).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
       (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,f i∣f (j+1)+1 → i=j)) →
    (StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
       (∀i j,g i∣g (j+1)+1 → i=j) ∧ (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)) →
    (∃T : Finset ℕ, T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣s j → r∈T) →
    ∀R : Finset ℕ, ((insert 3 (insert q R)).card ≤ B ∧
      (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣6*v j+2) ∨ (∀N,∃j≥N,p∣s j))) ∧
      ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣6*v j+2 ∨ p∣s j → p∈R) →
    (∃D : ℕ,∀j,s j ≤ D) → ∃k A : ℕ,∀n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
      (Erdos1052.IsUnitaryPerfect n ∧ 3∈S ∧ q∈S ∧ q≠3 ∧
        (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
          n.factorization 3 % (2*d)=d) ∧ S.card ≤ B ∧ L.card ≤ W) →
      2 ≤ L.card → A<n.factorization 2 → ∃j ≤ k,f j∉P ∨ g j∉P

/-- Arbitrarily high powers of two occur in the companion multipliers. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ) (g s : ℕ → ℕ),
    let f := fun j => 3*u j+1
    (StrictMono u ∧ (∀j,(f j).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
       (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,f i∣f (j+1)+1 → i=j)) →
    (StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
       (∀i j,g i∣g (j+1)+1 → i=j) ∧ (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)) →
    (∃T : Finset ℕ, T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣s j → r∈T) →
    ∀R : Finset ℕ, ((insert 3 (insert q R)).card ≤ B ∧
      (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣6*v j+2) ∨ (∀N,∃j≥N,p∣s j))) ∧
      ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣6*v j+2 ∨ p∣s j → p∈R) →
    (∀e N : ℕ,∃j≥N,2^e∣s j) → ∃k A : ℕ,∀n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
      (Erdos1052.IsUnitaryPerfect n ∧ 3∈S ∧ q∈S ∧ q≠3 ∧
        (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
          n.factorization 3 % (2*d)=d) ∧ S.card ≤ B ∧ L.card ≤ W) →
      2 ≤ L.card → A<n.factorization 2 → ∃j ≤ k,f j∉P ∨ g j∉P

/-- Companion multipliers have bounded dyadic valuation on a tail, but arbitrarily
high powers of a fixed odd prime from the shared repeated-prime budget. -/
def H3 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ) (g s : ℕ → ℕ),
    let f := fun j => 3*u j+1
    (StrictMono u ∧ (∀j,(f j).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
       (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,f i∣f (j+1)+1 → i=j)) →
    (StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
       (∀i j,g i∣g (j+1)+1 → i=j) ∧ (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)) →
    (∃T : Finset ℕ, T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣s j → r∈T) →
    ∀R : Finset ℕ, ((insert 3 (insert q R)).card ≤ B ∧
      (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣6*v j+2) ∨ (∀N,∃j≥N,p∣s j))) ∧
      ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣6*v j+2 ∨ p∣s j → p∈R) →
    (∃e N : ℕ,∀j≥N,¬2^e∣s j) → (∃r∈R,r.Prime ∧ r≠2 ∧ ∀e N,∃j≥N,r^e∣s j) → ∃k A : ℕ,∀n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
      (Erdos1052.IsUnitaryPerfect n ∧ 3∈S ∧ q∈S ∧ q≠3 ∧
        (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
          n.factorization 3 % (2*d)=d) ∧ S.card ≤ B ∧ L.card ≤ W) →
      2 ≤ L.card → A<n.factorization 2 → ∃j ≤ k,f j∉P ∨ g j∉P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1.H2 := by
  classical
  intro bounded dyadic oddPowers q B W u v V ui pr eq cap often unique
  let repeated (n : ℕ) := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
  let simple (n : ℕ) := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
  let terminal (n : ℕ) := (simple n).filter (fun z => ∀c∈simple n,¬c∣z+1)

  let admissible (q B W n : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ 3∈repeated n ∧ q∈repeated n ∧ q≠3 ∧
    (∃ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d)=d) ∧ (repeated n).card ≤ B ∧ (terminal n).card ≤ W

  let firstOrbit (u v : ℕ → ℕ) (V : ℕ) : Prop :=
    StrictMono u ∧ (∀j,(3*u j+1).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
    (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,(3*u i+1)∣(3*u (j+1)+1)+1 → i=j)

  let companion (f g s : ℕ → ℕ) : Prop :=
    StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
    (∀i j,g i∣g (j+1)+1 → i=j) ∧
    (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)

  let excludePair (q B W : ℕ) (f g : ℕ → ℕ) : Prop :=
    ∃k A : ℕ,∀n,admissible q B W n → 2 ≤ (terminal n).card → A<n.factorization 2 →
      ∃j ≤ k,f j∉simple n ∨ g j∉simple n
  let f := fun j => 3*u j+1
  let m := fun j => 6*v j+2
  have first : firstOrbit u v V := ⟨ui,pr,eq,cap,often,unique⟩
  have fi : StrictMono f := fun i j lt => by have := ui lt; dsimp [f]; omega
  have ed (i) : f (i+1)+1=m i*f i := by dsimp [f,m]; rw [eq]; ring
  have fd (i) : f i∣f (i+1)+1 := by rw [ed]; exact dvd_mul_left ..
  have contradiction (bad : ∀i,∃n,admissible q B W n ∧ i<n.factorization 2 ∧ ∀j ≤ i,f j∈simple n) : False := by
    obtain ⟨k0,low⟩ := one_leaf_exclusion f m B fi pr ed
    choose n hn using (fun i : ℕ => bad (max i k0))
    have fit i j (hj : j ≤ i) : f j∈simple (n i) := (hn i).2.2 j (hj.trans (Nat.le_max_left ..))
    have notOne i : 2 ≤ (terminal (n i)).card := by
      by_contra! w
      obtain ⟨j,hj,abs⟩ := low (n i) (hn i).1.1 (hn i).1.2.2.2.2.2.1 (by exact Nat.le_of_lt_succ w)
      exact abs ((hn i).2.2 j (hj.trans (Nat.le_max_right ..)))
    obtain ⟨g,gi,gpr,gd,separate,hit⟩ := second_disjoint_ray f m B W fi pr ed n
      (fun i => (hn i).1.1) (fun i => (hn i).1.2.2.2.2.2.1) (fun i => (hn i).1.2.2.2.2.2.2) fit
    choose s hs using (fun j => gd j)
    have ged i : g (i+1)+1=s i*g i := by simpa only [mul_comm] using hs i
    have un (i) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent (hn i).1.1
    have comp : companion f g s := by
      refine ⟨gi,gpr,ged,?_,?_⟩
      · intro i j d
        obtain ⟨l,_,bound,all⟩ := hit (max (i+1) (j+1)) 0
        have e := un l (g i) (all _ (by omega)) (g (i+1)) (all _ (by omega)) (g (j+1)) (all _ (by omega)) (gd i) d
        have := gi.injective e
        omega
      · intro i j
        obtain ⟨l,_,bound,all⟩ := hit (max (i+1) (j+1)) 0
        refine ⟨separate i j,fun d => separate (i+1) j ?_,fun d => separate i (j+1) ?_⟩
        · exact un l (f i) (fit l i (by omega)) (f (i+1)) (fit l _ (by omega)) (g j) (all _ (by omega)) (fd i) d
        · exact un l (g j) (all _ (by omega)) (f i) (fit l i (by omega)) (g (j+1)) (all _ (by omega)) d (gd j)
    have embed (K : ℕ) : ∃t,Erdos1052.IsUnitaryPerfect t ∧
        (repeated t).card ≤ B ∧ (terminal t).card ≤ W ∧ ∀j ≤ K,g j∈simple t := by
      obtain ⟨i,_,_,all⟩ := hit K 0
      exact ⟨n i,(hn i).1.1,(hn i).1.2.2.2.2.2.1,(hn i).1.2.2.2.2.2.2,all⟩
    obtain ⟨T,ts,supp⟩ := finite_support g s gi ged B W embed
    let U := range (6*V+3) ∪ T
    have both j p (pp:p.Prime) (p2:p≠2) (d:p∣m j ∨ p∣s j) : p∈U := by
      rcases d with dm|ds
      · have mp : 0 < m j := by dsimp only [m]; omega
        have le := Nat.le_of_dvd mp dm
        have vv := cap j
        dsimp only [m] at le
        exact mem_union_left _ (mem_range.mpr (by omega))
      · exact mem_union_right _ (supp j p pp p2 ds)
    have ab (K : ℕ) : ∃t,Erdos1052.IsUnitaryPerfect t ∧
        (repeated t).card ≤ B ∧ 3∈repeated t ∧ q∈repeated t ∧
        ∀j ≤ K,f j∈simple t ∧ g j∈simple t := by
      obtain ⟨i,_,ki,all⟩ := hit K 0
      exact ⟨n i,(hn i).1.1,(hn i).1.2.2.2.2.2.1,(hn i).1.2.1,(hn i).1.2.2.1,
        fun j hj => ⟨fit i j (hj.trans ki),all j hj⟩⟩
    obtain ⟨R,slots,occurs,late⟩ := shared_smooth_tail f m g s U B q fi gi ed ged both ab
    have excluded : excludePair q B W f g := by
      by_cases small : ∃D,∀j,s j ≤ D
      · exact bounded q B W u v V g s first comp ⟨T,ts,supp⟩ R ⟨slots,occurs,late⟩ small
      · push Not at small
        have nz j : s j≠0 := by intro z; have e := ged j; rw [z,zero_mul] at e; omega
        by_cases two : ∀e N : ℕ,∃j≥N,2^e∣s j
        · exact dyadic q B W u v V g s first comp ⟨T,ts,supp⟩ R ⟨slots,occurs,late⟩ two
        · obtain ⟨r,prime,_,power⟩ := concentrated_prime s T nz supp small
          have r2 : r≠2 := fun e => two (e ▸ power)
          obtain ⟨N,lateN⟩ := late
          obtain ⟨j,hj,d⟩ := power 1 N
          have hin := lateN j hj r prime r2 (Or.inr (by simpa only [pow_one] using d))
          push Not at two
          exact oddPowers q B W u v V g s first comp ⟨T,ts,supp⟩ R
            ⟨slots,occurs,⟨N,lateN⟩⟩ two ⟨r,hin,prime,r2,power⟩
    obtain ⟨k,A,stop⟩ := excluded
    obtain ⟨l,al,kl,gl⟩ := hit k A
    have val : A < (n l).factorization 2 := lt_of_le_of_lt (al.trans (Nat.le_max_left ..)) (hn l).2.1
    obtain ⟨j,hj,miss⟩ := stop (n l) (hn l).1 (notOne l) val
    exact miss.elim (fun no => no (fit l j (hj.trans kl))) (fun no => no (gl j hj))
  dsimp only
  by_contra! neg
  apply contradiction
  intro i
  obtain ⟨n,hp,s3,sq,q3,res,core,width,above,all⟩ := neg i i
  exact ⟨n,⟨hp,s3,sq,q3,res,core,width⟩,above,all⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1
