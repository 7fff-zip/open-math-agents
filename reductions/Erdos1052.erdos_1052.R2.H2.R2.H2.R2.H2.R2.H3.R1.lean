import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2

-- Credit: @Pixelstorm44

/-!
# Three terminal branches below two consecutive forks

Three branches of a nested fork end at distinct leaves. If there are m Mersenne
leaves, their dyadic exponents cost at least m^2+1 for m positive. The product D
of all terminal odd parts divides the fixed core c, and k non-Mersenne leaves cost
at least 3^k in D. Write U for the unitary divisor sum of c. At exponent residue s
modulo the totient of c, gcd((2^s+1)*U,c) times D times the product of the
nonterminal shift gcds equals c exactly. This gives a finite sieve on the mixed
case and a separate entirely Mersenne case. The uniform bounds for the two
prime children remain open in those cases.

The seed factorization and unique-parent arguments follow the sibling reduction
Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2_H3_R1

/-- Factorization of σ*(2^a * c) for a > 0 and odd c. -/
lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- A product of distinct primes in a Finset is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime) :
    Squarefree (∏ s ∈ T, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- A prime not dividing c that divides c * ∏ s ∈ S, s lies in S. -/
lemma mem_S_of_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hpnc : ¬ p ∣ c)
    (hdvd : p ∣ c * ∏ s ∈ S, s) : p ∈ S := by
  have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpnc
  have hprod : p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨s, hsS, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hprod
  have hEq : p = s := ((hS s hsS).dvd_iff_eq hp.ne_one).mp hps |>.symm
  exact hEq ▸ hsS

/-- A prime whose square divides c * ∏ s ∈ S, s must divide c. -/
lemma dvd_c_of_sq_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hsq : p * p ∣ c * ∏ s ∈ S, s) : p ∣ c := by
  by_contra hpnc
  have hcop : Nat.Coprime (p * p) c :=
    (hp.coprime_iff_not_dvd.mpr hpnc).mul_left (hp.coprime_iff_not_dvd.mpr hpnc)
  have hprod : p * p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hsq
  exact hp.not_isUnit (squarefree_prod_primes hS p hprod)

/-- An odd prime in S dividing 1 + s₀ for s₀ ∈ S cannot divide 1 + s for any other s ∈ S.erase s₀,
nor can it divide 2^a + 1. -/
lemma unique_parent_and_nonseed {a c s₀ x : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hs₀S : s₀ ∈ S) (hxS : x ∈ S) (hxdvd : x ∣ 1 + s₀) :
    ¬ x ∣ 2 ^ a + 1 ∧ ∀ s ∈ S.erase s₀, ¬ x ∣ 1 + s := by
  have hxP : x.Prime := (hS x hxS).1
  have hxnb : ¬ x ∣ 2 ^ a * c := (hS x hxS).2
  have hx2 : x ≠ 2 := by
    intro h
    rw [h] at hxnb
    exact hxnb (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have hxnc : ¬ x ∣ c := fun h => hxnb (dvd_mul_of_dvd_right h _)
  have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hcop2 : ∀ m : ℕ, Nat.Coprime x (2 ^ m) := fun m =>
    (hxP.coprime_iff_not_dvd.mpr fun h => hx2 ((Nat.prime_two.dvd_iff_eq hxP.ne_one).mp h).symm).pow_right m
  have hx_ord0 : x ∣ ordCompl[2] (1 + s₀) := by
    have h1 : x ∣ 2 ^ (1 + s₀).factorization 2 * ordCompl[2] (1 + s₀) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxdvd
    exact (hcop2 _).dvd_of_dvd_mul_left h1
  constructor
  · intro hxs
    have hsq : x * x ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hxs (hx_ord0.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hs₀S))
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hxP (hsq.trans hseed))
  · intro s hs hxs
    have hx_ords : x ∣ ordCompl[2] (1 + s) := by
      have h1 : x ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxs
      exact (hcop2 _).dvd_of_dvd_mul_left h1
    have hpair : ordCompl[2] (1 + s₀) * ordCompl[2] (1 + s) ∣ ∏ u ∈ S, ordCompl[2] (1 + u) := by
      rw [← Finset.mul_prod_erase S _ hs₀S, ← Finset.mul_prod_erase (S.erase s₀) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsq : x * x ∣ c * ∏ u ∈ S, u :=
      ((Nat.mul_dvd_mul hx_ord0 hx_ords).trans (dvd_mul_of_dvd_right hpair _)).trans hseed
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun u hu => (hS u hu).1) hxP hsq)



private theorem down {E : ℕ → ℕ → Prop} (dec : ∀ {x y}, E x y → y < x)
    {x y} (h : Relation.ReflTransGen E x y) : y ≤ x := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact (dec e).le.trans ih

/-- A decreasing graph with unique parents has disjoint sibling subtrees. -/
theorem separate {E : ℕ → ℕ → Prop} (dec : ∀ {x y}, E x y → y < x)
    (uniq : ∀ {x y w}, E x w → E y w → x = y) {f h z v}
    (fh : E f h) (fz : E f z) (ne : h ≠ z) (hv : Relation.ReflTransGen E h v)
    (zv : Relation.ReflTransGen E z v) : False := by
  induction hv with
  | refl =>
    rcases zv.cases_tail with eq | ⟨w,zw,wh⟩
    · exact ne eq
    · have eq := uniq wh fh
      have := down dec zw
      have := dec fz
      omega
  | tail hx xv ih =>
    rcases zv.cases_tail with eq | ⟨w,zw,wv⟩
    · subst_vars
      have eq := uniq xv fz
      have := down dec hx
      have := dec fh
      omega
    · exact ih (uniq wv xv ▸ zw)

private theorem reach_leaf {E : ℕ → ℕ → Prop} (dec : ∀ {x y}, E x y → y < x)
    (x : ℕ) : ∃ l, Relation.ReflTransGen E x l ∧ ∀ y, ¬ E l y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases next : ∃ y, E x y
    · obtain ⟨y,xy⟩ := next
      obtain ⟨l,yl,last⟩ := ih y (dec xy)
      exact ⟨l,yl.head xy,last⟩
    · exact ⟨x,.refl,fun y e => next ⟨y,e⟩⟩

private theorem three_ends {E : ℕ → ℕ → Prop} (dec : ∀ {x y}, E x y → y < x)
    (uniq : ∀ {x y w}, E x w → E y w → x = y) {f h z q p r}
    (fh : E f h) (fz : E f z) (hz : h ≠ z) (hq : Relation.ReflTransGen E h q)
    (qp : E q p) (qr : E q r) (pr : p ≠ r) :
    ∃ i j k, Relation.ReflTransGen E p i ∧ Relation.ReflTransGen E r j ∧
      Relation.ReflTransGen E z k ∧ (∀ y, ¬E i y) ∧ (∀ y, ¬E j y) ∧ (∀ y, ¬E k y) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,pi,li⟩ := reach_leaf dec p
  obtain ⟨j,rj,lj⟩ := reach_leaf dec r
  obtain ⟨k,zk,lk⟩ := reach_leaf dec z
  exact ⟨i,j,k,pi,rj,zk,li,lj,lk,
    fun e => separate dec uniq qp qr pr pi (e ▸ rj),
    fun e => separate dec uniq fh fz hz ((hq.tail qp).trans pi) (e ▸ zk),
    fun e => separate dec uniq fh fz hz ((hq.tail qr).trans rj) (e ▸ zk)⟩

/-- All odd parts at terminal nodes are paid for by the fixed core, jointly. -/
theorem leaf_budget {a c : ℕ} {S L : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ x ∈ S, x.Prime) (sub : L ⊆ S)
    (last : ∀ x ∈ L, ∀ y ∈ S, ¬y ∣ 1+x)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c))*(∏ x ∈ S,x)) :
    (∏ x ∈ L, ordCompl[2] (1+x)) ∣ c := by
  let D := ∏ x ∈ L, ordCompl[2] (1+x)
  have cop : D.Coprime (∏ y ∈ S,y) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro x hx
    apply Nat.coprime_prod_right_iff.mpr
    exact fun y hy => ((pr y hy).coprime_iff_not_dvd.mpr
      (fun d => last x hx y hy (d.trans (Nat.ordCompl_dvd _ _)))).symm
  apply cop.dvd_of_dvd_mul_right
  exact ((Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (dvd_mul_left _ _)).trans
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S bal)

/-- The terminal exponents and one factor of two for each other support vertex
all fit into the same budget after accounting for the seed. -/
theorem dyadic_budget {a c u : ℕ} {S L : Finset ℕ} (hc : Odd c) (hu : u ≠ 0)
    (sub : L ⊆ S) (od : ∀ x ∈ S, Odd x)
    (bal : u*(∏ x ∈ S, (1+x)) = (2*(2^a*c))*(∏ x ∈ S,x)) :
    u.factorization 2 + (∑ x ∈ L,(1+x).factorization 2) + (S \ L).card ≤ a+1 := by
  let e (x : ℕ) := (1+x).factorization 2
  have full : u.factorization 2 + ∑ x ∈ S, e x = a+1 := by
    have h := congrArg (fun n : ℕ => n.factorization 2) bal
    have ps : ∀ x ∈ S, x≠0 := fun x hx => (od x hx).pos.ne'
    have sh : ∀ x ∈ S, 1+x≠0 := fun x _ => by omega
    have oddzero {x : ℕ} (ox : Odd x) : x.factorization 2=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun dv => ox.not_two_dvd_nat dv)
    rw [show (2*(2^a*c))*(∏ x ∈ S,x) = 2^(a+1)*(c*(∏ x ∈ S,x)) by rw [pow_succ]; ac_rfl] at h
    simp only [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr sh),
      Nat.factorization_mul (Nat.two_pow_pos _).ne' (mul_ne_zero hc.pos.ne' (Finset.prod_ne_zero_iff.mpr ps)),
      Nat.factorization_mul hc.pos.ne' (Finset.prod_ne_zero_iff.mpr ps), Finsupp.add_apply,
      Nat.factorization_prod_apply sh, Nat.factorization_prod_apply ps,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, oddzero hc] at h
    simpa [e,Finset.sum_eq_zero fun x hx => oddzero (od x hx)] using h
  have count : (S \ L).card ≤ ∑ x ∈ S \ L, e x := by
    calc
      _ = ∑ _ ∈ S \ L, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        have dv : 2 ∣ 1+x := by obtain ⟨k,hk⟩ := od x (Finset.mem_sdiff.mp hx).1; omega
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) dv
  have split := Finset.sum_sdiff sub (f := e)
  change u.factorization 2 + (∑ x ∈ L,e x) + (S \ L).card ≤ a+1
  omega

/-- Distinct prime indices cost at least 2 + 3 + 5 + ... + (2n-1). -/
theorem index_cost (I : Finset ℕ) (pr : ∀ i ∈ I, i.Prime) (ne : I.Nonempty) :
    I.card^2+1 ≤ ∑ i ∈ I,i := by
  classical
  induction I using Finset.induction_on_max with
  | empty => simp at ne
  | insert m s bigger ih =>
    have pm := pr m (Finset.mem_insert_self m s)
    have ps (i) (hi : i ∈ s) := pr i (Finset.mem_insert_of_mem hi)
    have nm : m ∉ s := fun h => (bigger m h).false
    rw [Finset.card_insert_of_notMem nm, Finset.sum_insert nm]
    by_cases ns : s.Nonempty
    · obtain ⟨w,hw⟩ := ns
      have wm := bigger w hw
      have pw := (ps w hw).two_le
      have om := pm.odd_of_ne_two (by omega)
      let rank (i : ℕ) := if i=2 then 0 else i/2
      have count : s.card ≤ m/2 := by
        rw [← Finset.card_range (m/2)]
        apply Finset.card_le_card_of_injOn rank
        · intro i hi
          have lt := bigger i hi
          have pi := ps i hi
          apply Finset.mem_range.mpr
          dsimp [rank]
          split_ifs with eq
          · omega
          · obtain ⟨k,hk⟩ := pi.odd_of_ne_two eq
            obtain ⟨j,hj⟩ := om
            omega
        · intro i hi j hj eq
          have pi := ps i hi
          have pj := ps j hj
          have bi := pi.two_le
          have bj := pj.two_le
          dsimp [rank] at eq
          split_ifs at eq with e f f
          · omega
          · omega
          · omega
          · obtain ⟨k,hk⟩ := pi.odd_of_ne_two e
            obtain ⟨l,hl⟩ := pj.odd_of_ne_two f
            omega
      have prev := ih ps ⟨w,hw⟩
      obtain ⟨j,hj⟩ := om
      have step : 2*s.card+1 ≤ m := by omega
      nlinarith
    · have emp := Finset.not_nonempty_iff_eq_empty.mp ns
      simpa [emp] using pm.two_le

theorem pure_leaf_cost {P : Finset ℕ} (pr : ∀ x ∈ P,x.Prime)
    (pure : ∀ x ∈ P, ordCompl[2] (1+x)=1) (ne : P.Nonempty) :
    P.card^2+1 ≤ ∑ x ∈ P,(1+x).factorization 2 := by
  classical
  let e (x : ℕ) := (1+x).factorization 2
  have formula (x) (hx : x ∈ P) : x = mersenne (e x) := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
    rw [pure x hx,mul_one] at h
    change x = 2^(e x)-1
    change 2^(e x)=1+x at h
    omega
  have inj : Set.InjOn e P := fun x hx y hy eq => by rw [formula x hx,eq,←formula y hy]
  have bound := index_cost (P.image e) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact Nat.Prime.of_mersenne (formula x hx ▸ pr x hx)) (ne.image e)
  rwa [Finset.card_image_of_injOn inj, Finset.sum_image (fun x hx y hy eq => inj hx hy eq)] at bound

theorem charged_count {L : Finset ℕ} :
    3^(L.filter fun x => ordCompl[2] (1+x) ≠ 1).card ≤ ∏ x ∈ L,ordCompl[2] (1+x) := by
  let w (x : ℕ) := ordCompl[2] (1+x)
  let C := L.filter fun x => w x ≠ 1
  have pos (x : ℕ) : 0<w x := Nat.ordCompl_pos 2 (by omega : 1+x ≠ 0)
  calc
    3^C.card = ∏ _ ∈ C, 3 := by simp
    _ ≤ ∏ x ∈ C,w x := Finset.prod_le_prod' fun x hx => by
      have ne : w x ≠ 1 := (Finset.mem_filter.mp hx).2
      have nz := pos x
      have odd : ¬2 ∣ w x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x ≠ 0)
      omega
    _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos (fun x _ => pos x))
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

private theorem endpoint {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (mem : ∀ {x y}, E x y → y ∈ S) {x y} (hx : x ∈ S) (xy : Relation.ReflTransGen E x y) :
    y ∈ S := by
  cases xy with
  | refl => exact hx
  | tail _ step => exact mem step

private theorem restrict_path {S : Finset ℕ} {R E : ℕ → ℕ → Prop}
    (step : ∀ {x y}, x ∈ S → R x y → E x y) (mem : ∀ {x y}, E x y → y ∈ S)
    {x y} (hx : x ∈ S) (xy : Relation.ReflTransGen R x y) : Relation.ReflTransGen E x y := by
  induction xy with
  | refl => exact .refl
  | tail _ r ih => exact ih.tail (step (endpoint mem hx ih) r)

private theorem gcd_prod_bound (c : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) :
    c.gcd (∏ x ∈ T,f x) ∣ ∏ x ∈ T,c.gcd (f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T nx ih =>
    rw [Finset.prod_insert nx,Finset.prod_insert nx]
    exact (gcd_mul_dvd_mul_gcd c _ _).trans (Nat.mul_dvd_mul_left _ ih)

/-- Every prime power of the fixed core is distributed exactly among the seed
and the shifts. The gcds work even when different shifts spend the same prime. -/
theorem core_identity {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (outs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : u*(∏ x ∈ S, (1+x)) = (2*(2^a*c))*(∏ x ∈ S,x)) :
    u.gcd c*(∏ x ∈ S,(1+x).gcd c)=c := by
  let A := u.gcd c*(∏ x ∈ S,(1+x).gcd c)
  let rest := 2^(a+1)*(∏ x ∈ S,x)
  have eq : u*(∏ x ∈ S,(1+x))=rest*c := by rw [bal]; dsimp [rest]; rw [pow_succ]; ac_rfl
  have co : c.Coprime rest := (Nat.coprime_two_right.mpr hc |>.pow_right _).mul_right
    (Nat.coprime_prod_right_iff.mpr fun x hx => ((outs x hx).1.coprime_iff_not_dvd.mpr
      (fun dv => (outs x hx).2 (dvd_mul_of_dvd_right dv _))).symm)
  apply Nat.dvd_antisymm
  · have cop : A.Coprime rest := (co.coprime_dvd_left (Nat.gcd_dvd_right u c)).mul_left
      (Nat.coprime_prod_left_iff.mpr fun x _ => co.coprime_dvd_left (Nat.gcd_dvd_right (1+x) c))
    exact cop.dvd_of_dvd_mul_left (eq ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_left u c)
      (Finset.prod_dvd_prod_of_dvd _ _ (fun x _ => Nat.gcd_dvd_left (1+x) c)))
  · have dc : c ∣ u*(∏ x ∈ S,(1+x)) := eq ▸ dvd_mul_left _ _
    have cover : c.gcd (u*(∏ x ∈ S,(1+x))) ∣ c.gcd u*(∏ x ∈ S,c.gcd (1+x)) :=
      (gcd_mul_dvd_mul_gcd c _ _).trans (Nat.mul_dvd_mul_left _ (gcd_prod_bound c S _))
    simpa only [Nat.gcd_eq_left dc,Nat.gcd_comm c] using cover

private theorem residue_seed {a c : ℕ} (hc : Odd c) (ha : 0<a) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)).gcd c =
    ((2^(a%c.totient)+1)*(∏ p ∈ c.primeFactors,(1+p^c.factorization p))).gcd c := by
  rw [sigma_power_two_times ha hc]
  apply Nat.ModEq.gcd_eq
  apply Nat.ModEq.mul_right
  apply Nat.ModEq.add_right
  have euler := (Nat.ModEq.pow_totient (Nat.coprime_two_right.mpr hc).symm).pow (a/c.totient)
  have h := euler.mul_left (2^(a%c.totient))
  simpa only [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] using h

set_option maxRecDepth 4000 in
/-- At core 225, terminal odd demand 45 forces a multiple of four,
and demand 75 is excluded in every exponent class. -/
theorem sieve_225 :
    (∏ p ∈ (225 : ℕ).primeFactors,(1+p^(225 : ℕ).factorization p))=260 ∧
    (225 : ℕ).totient=120 ∧ ∀ s : Fin 120,
      ((((2^(s : ℕ)+1)*260).gcd 225*45 ∣ 225) ↔ (s : ℕ)%4=0) ∧
      ¬((2^(s : ℕ)+1)*260).gcd 225*75 ∣ 225 := by decide +kernel

/-- Bounds for forks with exclusively Mersenne terminal vertices. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      let E := fun x y => x ∈ S ∧ edge x y
      let L := S.filter fun x => ∀ y ∈ S, ¬y ∣ 1+x
      let e := fun x : ℕ => (1+x).factorization 2
      u.gcd c*(∏ x ∈ S \ L,(1+x).gcd c)=c →
      (∀ x ∈ L, 1+x=2^(e x) ∧ (e x).Prime) →
      u.factorization 2 + (∑ x ∈ L,e x) + (S \ L).card ≤ a+1 →
      u.factorization 2 + (L.card^2+1) + (S \ L).card ≤ a+1 →
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ f h q z p r : ℕ,
        Relation.ReflTransGen sole t f → largest f h → E f z → z ≠ h →
        Relation.ReflTransGen largest h q → 6*(q-1) ≤ t-1 →
        E q p → E q r → p ≠ r →
        ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, i ≠ j → i ≠ k → j ≠ k →
        Relation.ReflTransGen E p i → Relation.ReflTransGen E r j →
        Relation.ReflTransGen E z k → min p r ≤ B

/-- For each fixed nontrivial terminal odd demand dividing the core, bound the sibling pair. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let g := fun s : ℕ => ((2^s+1)*(∏ p ∈ c.primeFactors,(1+p^c.factorization p))).gcd c
    ∀ D ∈ c.divisors, 1 < D → ∀ s < c.totient, g s*D ∣ c → ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      let E := fun x y => x ∈ S ∧ edge x y
      let L := S.filter fun x => ∀ y ∈ S, ¬y ∣ 1+x
      let e := fun x : ℕ => (1+x).factorization 2
      let w := fun x : ℕ => ordCompl[2] (1+x)
      let P := L.filter fun x => w x=1
      a%c.totient=s → g s*D*(∏ x ∈ S \ L,(1+x).gcd c)=c →
      D = (∏ x ∈ L,w x) → (∀ x ∈ L, w x ∣ D) →
      3^(L.filter fun x => w x≠1).card ≤ D →
      (∀ x ∈ P, 1+x=2^(e x) ∧ (e x).Prime) →
      u.factorization 2 + (∑ x ∈ L,e x) + (S \ L).card ≤ a+1 →
      (P.Nonempty → u.factorization 2 + (P.card^2+1) +
        (∑ x ∈ L \ P,e x) + (S \ L).card ≤ a+1) →
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ f h q z p r : ℕ,
        Relation.ReflTransGen sole t f → largest f h → E f z → z ≠ h →
        Relation.ReflTransGen largest h q → 6*(q-1) ≤ t-1 →
        E q p → E q r → p ≠ r →
        ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, i ≠ j → i ≠ k → j ≠ k →
        Relation.ReflTransGen E p i → Relation.ReflTransGen E r j →
        Relation.ReflTransGen E z k → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H3 := by
  classical
  intro one mixed c hc core
  obtain ⟨B₁,first⟩ := one c hc core
  let g (s : ℕ) := ((2^s+1)*(∏ p ∈ c.primeFactors,(1+p^c.factorization p))).gcd c
  let ds := (c.divisors ×ˢ Finset.range c.totient).filter fun v => 1<v.1 ∧ g v.2*v.1 ∣ c
  have per (d : ds) := mixed c hc core d.val.1
    (Finset.mem_product.mp (Finset.mem_filter.mp d.property).1).1
    (Finset.mem_filter.mp d.property).2.1 d.val.2
    (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp d.property).1).2)
    (Finset.mem_filter.mp d.property).2.2
  let bound (d : ds) := (per d).choose
  let B₂ := ds.attach.sup bound
  refine ⟨max c (max B₁ B₂),?_⟩
  intro a S b u ha card sub outs bal edge sole largest t ht seed f h q hq tf fh fork hqpath decay
    p r pp rp large div _
  by_cases small : min p r ≤ c
  · exact small.trans (le_max_left ..)
  have pc : ¬p ∣ c := fun d => small ((min_le_left ..).trans (Nat.le_of_dvd hc.pos d))
  have rc : ¬r ∣ c := fun d => small ((min_le_right ..).trans (Nat.le_of_dvd hc.pos d))
  have prS (x) (hx : x ∈ S) := (outs x hx).1
  have oddS (x) (hx : x ∈ S) : Odd x := (prS x hx).odd_of_ne_two
    (by have := (Finset.mem_Icc.mp (sub hx)).1; omega)
  have demand := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0<a) hc S bal
  have supply : p*r ∣ c*∏ x ∈ S,x :=
    (div.trans ((Finset.dvd_prod_of_mem (fun x : ℕ => ordCompl[2] (1+x)) hq).trans
      (dvd_mul_left _ _))).trans demand
  have ne : p ≠ r := by
    rintro rfl
    exact pc (dvd_c_of_sq_dvd_c_mul_prod prS pp supply)
  have pmem := mem_S_of_dvd_c_mul_prod prS pp pc ((dvd_mul_right p r).trans supply)
  have rmem := mem_S_of_dvd_c_mul_prod prS rp rc ((dvd_mul_left r p).trans supply)
  let E := fun x y => x ∈ S ∧ edge x y
  have endS {x y} (xy : E x y) : y ∈ S := xy.2.1
  have dec {x y} (xy : E x y) : y<x :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.odd_child_lt
      (Finset.mem_Icc.mp (sub xy.2.1)).1 (oddS y xy.2.1) (oddS x xy.1) xy.2.2
  have uniq {x y v} (xv : E x v) (yv : E y v) : x=y := by
    by_contra n
    exact (unique_parent_and_nonseed (by omega : 0<a) hc outs bal xv.1 xv.2.1 xv.2.2).2 y
      (Finset.mem_erase.mpr ⟨Ne.symm n,yv.1⟩) yv.2.2
  have fmem := endpoint (E := sole) (fun s => s.1.1) ht tf
  obtain ⟨z,fz,zh⟩ := fork
  have hqE : Relation.ReflTransGen E h q := restrict_path (R := largest)
    (fun hx xy => ⟨hx,xy.1⟩) endS fh.1.1 hqpath
  have shift := div.trans (Nat.ordCompl_dvd (1+q) 2)
  have qp : E q p := ⟨hq,pmem,(dvd_mul_right p r).trans shift⟩
  have qr : E q r := ⟨hq,rmem,(dvd_mul_left r p).trans shift⟩
  have fzE : E f z := ⟨fmem,fz⟩
  obtain ⟨i,j,k,pi,rj,zk,li,lj,lk,ij,ik,jk⟩ := three_ends dec uniq
    (show E f h from ⟨fmem,fh.1⟩) fzE zh.symm hqE qp qr ne
  let L := S.filter fun x => ∀ y ∈ S, ¬y ∣ 1+x
  let w (x : ℕ) := ordCompl[2] (1+x)
  let e (x : ℕ) := (1+x).factorization 2
  let D := ∏ x ∈ L,w x
  have ls : L ⊆ S := Finset.filter_subset _ _
  have term {x y} (hx : x ∈ S) (path : Relation.ReflTransGen E x y) (last : ∀ v, ¬E y v) : y ∈ L := by
    have ys := endpoint endS hx path
    exact Finset.mem_filter.mpr ⟨ys,fun v hv dv => last v ⟨ys,hv,dv⟩⟩
  have hi := term pmem pi li
  have hj := term rmem rj lj
  have hk := term fz.1 zk lk
  have dd : D ∣ c := leaf_budget (by omega) hc prS ls (fun _ hx => (Finset.mem_filter.mp hx).2) bal
  have costs : u.factorization 2 + (∑ x ∈ L,e x) + (S \ L).card ≤ a+1 := dyadic_budget hc
    (Finset.prod_ne_zero_iff.mpr (fun x _ => by omega : ∀ x ∈ b.primeFactors, 1+x^b.factorization x ≠ 0))
    ls oddS bal
  have mers (x) (hx : x ∈ L) (wx : w x=1) : 1+x=2^(e x) ∧ (e x).Prime := by
    have eq := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
    change 2^(e x)*w x=1+x at eq
    rw [wx,mul_one] at eq
    have m : mersenne (e x) = x := by unfold mersenne; omega
    exact ⟨eq.symm,Nat.Prime.of_mersenne (by rw [m]; exact prS x (ls hx))⟩
  obtain ⟨a₁,a₂,hd⟩ := decay
  have low : 6*(q-1) ≤ t-1 := by
    have hpow : 1 ≤ 2^(a₁+a₂) := Nat.two_pow_pos _
    exact (Nat.mul_le_mul_right (q-1) (by omega : 6 ≤ 6*2^(a₁+a₂))).trans hd
  have factors (x) (hx : x ∈ L) : w x ∣ D := Finset.dvd_prod_of_mem w hx
  have coreEq : u.gcd c*D*(∏ x ∈ S \ L,(1+x).gcd c)=c := by
    have leafEq : (∏ x ∈ L,(1+x).gcd c)=D := by
      apply Finset.prod_congr rfl
      intro x hx
      have wx := (factors x hx).trans dd
      have eq := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
      change 2^(e x)*w x=1+x at eq
      exact eq ▸ Nat.gcd_mul_of_coprime_of_dvd ((Nat.coprime_two_right.mpr hc).symm.pow_left _) wx
    have identity := core_identity hc outs bal
    have split := Finset.prod_sdiff ls (f:=fun x : ℕ => (1+x).gcd c)
    rw [←split,leafEq] at identity
    simpa only [mul_assoc,mul_left_comm,mul_comm] using identity
  have fixedSeed : u.gcd c = g (a%c.totient) := residue_seed hc (by omega)
  by_cases allOne : D=1
  · have pure (x) (hx : x ∈ L) : w x=1 := Nat.dvd_one.mp (allOne ▸ factors x hx)
    have sq := pure_leaf_cost (fun x hx => prS x (ls hx)) pure ⟨i,hi⟩
    change L.card^2+1 ≤ ∑ x ∈ L,e x at sq
    have result := first a S ha card sub outs bal (by simpa only [allOne,mul_one] using coreEq)
      (fun x hx => mers x hx (pure x hx)) costs
      (show u.factorization 2 + (L.card^2+1) + (S \ L).card ≤ a+1 from by omega)
      t ht seed f h q z p r tf fh fzE zh hqpath low qp qr ne i hi j hj k hk ij ik jk pi rj zk
    exact result.trans ((le_max_left ..).trans (le_max_right ..))
  · have pos : 0<D := Finset.prod_pos (fun x _ => Nat.ordCompl_pos 2 (by omega : 1+x≠0))
    rw [fixedSeed] at coreEq
    have fit : g (a%c.totient)*D ∣ c := ⟨_,coreEq.symm⟩
    let d : ds := ⟨(D,a%c.totient),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dd,hc.pos.ne'⟩,
        Finset.mem_range.mpr (Nat.mod_lt _ (Nat.totient_pos.mpr hc.pos))⟩,by exact ⟨by change 1<D; omega,fit⟩⟩⟩
    let P := L.filter fun x => w x=1
    have ps : P ⊆ L := Finset.filter_subset _ _
    have byP (x) (hx : x ∈ P) : w x=1 := (Finset.mem_filter.mp hx).2
    have sq (np : P.Nonempty) : u.factorization 2 + (P.card^2+1) +
        (∑ x ∈ L \ P,e x) + (S \ L).card ≤ a+1 := by
      have sc := pure_leaf_cost (fun x hx => prS x (ls (ps hx))) byP np
      change P.card^2+1 ≤ ∑ x ∈ P,e x at sc
      have split := Finset.sum_sdiff ps (f:=e)
      omega
    have result := (per d).choose_spec a S ha card sub outs bal rfl coreEq rfl factors
      charged_count (fun x hx => mers x (ps hx) (byP x hx)) costs sq
      t ht seed f h q z p r tf fh fzE zh hqpath low qp qr ne i hi j hj k hk ij ik jk pi rj zk
    have le : bound d ≤ B₂ := Finset.le_sup (f:=bound) (Finset.mem_attach _ d)
    exact result.trans (le.trans ((le_max_right ..).trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2_H3_R1
