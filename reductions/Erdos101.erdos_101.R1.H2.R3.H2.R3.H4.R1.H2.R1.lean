import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1
import Mathlib

/-!
# Four-point lines on components admitting a quartic incidence representation

A line on the standard quartic graph gives a point of one fixed quadratic
surface in three variables. An ordered point of the surface recovers the fourth
coordinate. The first estimate concerns only a Cartesian cube of real numbers.
The second concerns mixed lines and lines on components without this incidence
representation. Any injective relabelling preserving the four-point lines is
allowed, including changes of projective coordinates that keep the points finite.

The parent reduction is due to weed1231. The irreducible factor cover below is
from Chad Mazzola's earlier bounded-degree component reduction. Elekes and
Szabó proved the bounded-degree estimate in Theorem 4.3 of On Triple Lines and
Cubic Curves. The file proves complex irreducibility and strict positivity of the mixed log
derivative on the ordered real patch. See the Cartesian-product theorem of
Raz, Sharir and de Zeeuw.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1
open Finset EuclideanGeometry MvPolynomial
open scoped Classical

/-- A sparse Cartesian intersection with one ordered patch of a fixed ellipsoid. -/
def H1 : Prop :=
  ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,∀ X : Finset ℝ,X.card≤n →
    ((((X ×ˢ X) ×ˢ X).filter (fun z =>
          let a := z.1.1
          let b := z.1.2
          let c := z.2
          a<b ∧ b<c ∧ c< -(a+b+c) ∧ -(a+b+c)∈X ∧
          a^2+b^2+c^2+(a+b+c)^2=2)).card:ℝ)≤ε*(n:ℝ)^2

/-- Lines escaping every component whose four-point incidences can be
represented on the normalized quartic graph. -/
def H2 : Prop :=
  ∀ d : ℕ,∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,
    ∀ (S : Finset ℝ²) (U : Finset (MvPolynomial (Fin 2) ℝ)),S.card≤n →
      NonCollinearFor 5 (S:Set ℝ²) → U.card≤d →
      (∀ G∈U,Irreducible G ∧ G.totalDegree≤d) →
      (∀ p∈S,∃ G∈U,eval (fun i => p i) G=0) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L∈A,L∈linesWithPointsFor 4 (S:Set ℝ²)) →
        (∀ G∈U,(∃ (f : ℝ²→ℝ) (u v : ℝ), Set.InjOn f ((S.filter (fun p => eval (fun i => p i) G=0)):Set ℝ²) ∧
          ∀ L∈linesWithPointsFor 4 (S:Set ℝ²),
            (∀ p∈S,p∈L → eval (fun i => p i) G=0) →
            ∃ m b : ℝ,∀ p∈S,p∈L → (f p)^4+u*(f p)^3+v*(f p)^2=m*f p+b) →
          ∀ L∈A,∃ p∈S,p∈L ∧ eval (fun i => p i) G≠0) →
        (A.card:ℝ)≤ε*(n:ℝ)^2

/-- A nonconstant irreducible factor consumes at least one unit of total degree. -/
lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega

/-- The zero set of a nonzero polynomial of degree d is covered by at most
d irreducible factors. Their degrees and their number are controlled even
when the input has repeated factors. -/
lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    exact ⟨hirr G hm,
      totalDegree_le_of_dvd_of_isDomain ((Multiset.dvd_prod hm).trans hassoc.dvd) hF⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩


/-- Four distinct roots determine the first two power sums, independently of
the linear and constant coefficients. -/
lemma moments {a b c d u v w t : ℝ} (ab : a<b) (bc : b<c) (cd : c<d)
    (root : ∀ z ∈ ({a,b,c,d}:Finset ℝ),z^4+u*z^3+v*z^2+w*z+t=0) :
    a+b+c+d= -u ∧ a^2+b^2+c^2+d^2=u^2-2*v := by
  have ra := root a (by simp)
  let f (x : ℝ) := x^3+(u+a)*x^2+(v+a*(u+a))*x+(w+a*(v+a*(u+a)))
  have first {x : ℝ} (hx : x∈({a,b,c,d}:Finset ℝ)) (ax : a<x) : f x=0 := by
    apply (mul_eq_zero.mp (show (x-a)*f x=0 by dsimp [f]; linear_combination root x hx - ra)).resolve_left
    exact sub_ne_zero.mpr ax.ne'
  have rb := first (by simp : b∈({a,b,c,d}:Finset ℝ)) ab
  let g (x : ℝ) := x^2+(u+a+b)*x+(v+a*(u+a)+b*(u+a+b))
  have second {x : ℝ} (hx : x∈({a,b,c,d}:Finset ℝ)) (bx : b<x) : g x=0 := by
    have z := first hx (ab.trans bx)
    dsimp [f] at z rb
    apply (mul_eq_zero.mp (show (x-b)*g x=0 by dsimp [g]; linear_combination z-rb)).resolve_left
    exact sub_ne_zero.mpr bx.ne'
  have rc := second (by simp : c∈({a,b,c,d}:Finset ℝ)) bc
  have rd := second (by simp : d∈({a,b,c,d}:Finset ℝ)) (bc.trans cd)
  dsimp [g] at rc rd
  have last : (d-c)*(a+b+c+d+u)=0 := by linear_combination rd-rc
  have z := (mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr cd.ne')
  obtain rfl : u= -(a+b+c+d) := by linarith
  exact ⟨by ring,by nlinarith only [rc]⟩

lemma select_four (U : Finset ℝ) (h : 4≤U.card) :
    ∃ a∈U,∃ b∈U,∃ c∈U,∃ d∈U,a<b ∧ b<c ∧ c<d := by
  let e := U.orderEmbOfFin rfl
  let s (i : Fin 4) : Fin U.card := ⟨i.val,by have := i.isLt; omega⟩
  refine ⟨e (s 0),U.orderEmbOfFin_mem _ _,e (s 1),U.orderEmbOfFin_mem _ _,
    e (s 2),U.orderEmbOfFin_mem _ _,e (s 3),U.orderEmbOfFin_mem _ _,?_,?_,?_⟩
  all_goals apply e.strictMono; exact Fin.mk_lt_mk.mpr (by decide)

lemma point_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (rich : L∈linesWithPointsFor 4 (S:Set ℝ²))
    {p q : ℝ²} (hp : p∈L) (hq : q∈L) (ne : p≠q) : line[ℝ,p,q]=L := by
  obtain ⟨⟨x,_,y,_,_,rfl⟩,_⟩ := rich
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq ne

lemma component_lines (S C : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (f : ℝ²→ℝ)
    (inject : Set.InjOn f (C:Set ℝ²))
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S:Set ℝ²))
    (core : ∀ L∈A,∀ p∈S,p∈L → p∈C)
    (chart : ∀ L∈A,∃ m b : ℝ,∀ p∈S,p∈L → (f p)^4-(f p)^2=m*f p+b) :
    let X := C.image f
    A.card≤(((X ×ˢ X) ×ˢ X).filter (fun z =>
          let a := z.1.1
          let b := z.1.2
          let c := z.2
          a<b ∧ b<c ∧ c< -(a+b+c) ∧ -(a+b+c)∈X ∧
          a^2+b^2+c^2+(a+b+c)^2=2)).card := by
  classical
  intro X
  let I (L : AffineSubspace ℝ ℝ²) := (S.filter (fun p => p∈L)).image f
  have existsTriple (L : AffineSubspace ℝ ℝ²) (hL : L∈A) :
      ∃ a∈I L,∃ b∈I L,∃ c∈I L,∃ d∈I L,a<b ∧ b<c ∧ c<d := by
    apply select_four
    have sub : ↑(S.filter (fun p => p∈L))⊆(C:Set ℝ²) := by
      intro p hp; exact core L hL p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    have eq : ((S.filter (fun p => p∈L)):Set ℝ²) = (L:Set ℝ²)∩S := by ext; simp [and_comm]
    have count := (rich L hL).2
    rw [←eq,Set.ncard_coe_finset] at count
    dsimp only [I]; rw [card_image_of_injOn (inject.mono sub),count]
  have sel (L : AffineSubspace ℝ ℝ²) : ∃ a b c d : ℝ,L∈A →
      a∈I L ∧ b∈I L ∧ c∈I L ∧ d∈I L ∧ a<b ∧ b<c ∧ c<d := by
    by_cases h : L∈A
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,ord⟩ := existsTriple L h
      exact ⟨a,b,c,d,fun _ => ⟨ha,hb,hc,hd,ord⟩⟩
    · exact ⟨0,0,0,0,fun h' => (h h').elim⟩
  choose a b c d wit using sel
  have located {L : AffineSubspace ℝ ℝ²} {z : ℝ} (hl : L∈A) (hz : z∈I L) :
      ∃ p∈S,p∈L ∧ p∈C ∧ f p=z := by
    obtain ⟨p,mp,rfl⟩ := mem_image.mp hz
    obtain ⟨ps,pl⟩ := mem_filter.mp mp
    exact ⟨p,ps,pl,core L hl p ps pl,rfl⟩
  apply card_le_card_of_injOn (fun L => ((a L,b L),c L))
  · intro L hl
    obtain ⟨ha,hb,hc,hd,ab,bc,cd⟩ := wit L hl
    obtain ⟨m,t,eq⟩ := chart L hl
    have incidence {z : ℝ} (hz : z∈I L) : z^4-z^2=m*z+t := by
      obtain ⟨p,ps,pl,_,rfl⟩ := located hl hz
      exact eq p ps pl
    have xr {z : ℝ} (hz : z∈I L) : z∈X := by
      obtain ⟨p,_,_,pc,rfl⟩ := located hl hz; exact mem_image_of_mem f pc
    have roots : ∀ y∈({a L,b L,c L,d L}:Finset ℝ),y^4+0*y^3+(-1)*y^2+(-m)*y+(-t)=0 := by
      intro y hy; simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · linarith [incidence ha]
      · linarith [incidence hb]
      · linarith [incidence hc]
      · linarith [incidence hd]
    obtain ⟨sm,sq⟩ := moments ab bc cd roots
    have ed : -(a L+b L+c L)=d L := by linarith
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨xr ha,xr hb⟩,xr hc⟩,ab,bc,?_,?_,?_⟩
    · simpa only [ed] using cd
    · simpa only [ed] using xr hd
    · change (a L)^2+(b L)^2+(c L)^2+(a L+b L+c L)^2=2
      rw [show a L+b L+c L= -d L by linarith]
      nlinarith only [sq]
  · intro L hl K hk eq
    have ea := congrArg (fun t : (ℝ×ℝ)×ℝ => t.1.1) eq
    have eb := congrArg (fun t : (ℝ×ℝ)×ℝ => t.1.2) eq
    change a L=a K at ea; change b L=b K at eb
    obtain ⟨la,lb,_,_,ab,_,_⟩ := wit L hl
    obtain ⟨ka,kb,_⟩ := wit K hk
    obtain ⟨p,_,pl,pc,fp⟩ := located hl la
    obtain ⟨q,_,ql,qc,fq⟩ := located hl lb
    obtain ⟨v,_,vk,vc,fv⟩ := located hk ka
    obtain ⟨w,_,wk,wc,fw⟩ := located hk kb
    have ep : p=v := inject pc vc (fp.trans (ea.trans fv.symm))
    have eqp : q=w := inject qc wc (fq.trans (eb.trans fw.symm))
    have ne : p≠q := by rintro rfl; linarith
    exact (point_line (rich L hl) pl ql ne).symm.trans
      (point_line (rich K hk) (ep ▸ vk) (eqp ▸ wk) ne)

/-- Any monic quartic graph with a four-point secant admits an affine
normalization to the single graph y=x^4-x^2. Linear and constant terms may
always be absorbed into the secant. -/
lemma normalise_quartic {u v a b c d m t : ℝ} (ab : a<b) (bc : b<c) (cd : c<d)
    (secant : ∀x∈({a,b,c,d}:Finset ℝ),x^4+u*x^3+v*x^2=m*x+t) :
    ∃ h : ℝ,0<h ∧ ∀ m t : ℝ,∃ M T : ℝ,∀x : ℝ,x^4+u*x^3+v*x^2=m*x+t →
      ((x+u/4)/h)^4-((x+u/4)/h)^2=M*((x+u/4)/h)+T := by
  have z : ∀x∈({a,b,c,d}:Finset ℝ),x^4+u*x^3+v*x^2+(-m)*x+(-t)=0 := by
    intro x hx; linarith [secant x hx]
  obtain ⟨sum,sq⟩ := moments ab bc cd z
  have sum2 : (a+b+c+d)^2=u^2 := by rw [sum]; ring
  have pos : 0<3*u^2/8-v := by
    nlinarith only [sq,sum2,sq_pos_of_pos (sub_pos.mpr ab),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  let h := Real.sqrt (3*u^2/8-v)
  have hp : 0<h := Real.sqrt_pos.mpr pos
  have hh : h^2=3*u^2/8-v := Real.sq_sqrt pos.le
  let μ := -u/4
  let k := 2*μ*h^2-4*μ^3
  let j := μ^4-μ^2*h^2
  refine ⟨h,hp,fun m t => ⟨(m+k)*h/h^4,((m+k)*μ+t+j)/h^4,?_⟩⟩
  intro x hx
  calc
    _ = ((x-μ)^4-h^2*(x-μ)^2)/h^4 := by dsimp [μ]; field_simp [hp.ne']; ring
    _ = ((m+k)*x+t+j)/h^4 := by
      congr 1; dsimp [k,j,μ]; rw [hh]; linear_combination hx
    _ = _ := by dsimp [μ]; field_simp [hp.ne']; ring

lemma normalised_component (S C : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (f : ℝ²→ℝ)
    (u v : ℝ) (inject : Set.InjOn f (C:Set ℝ²)) (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S:Set ℝ²))
    (core : ∀ L∈A,∀ p∈S,p∈L → p∈C)
    (chart : ∀ L∈A,∃ m b : ℝ,∀ p∈S,p∈L → (f p)^4+u*(f p)^3+v*(f p)^2=m*f p+b) :
    ∃ X : Finset ℝ,X.card≤C.card ∧ A.card≤(((X ×ˢ X) ×ˢ X).filter (fun z =>
          let a := z.1.1
          let b := z.1.2
          let c := z.2
          a<b ∧ b<c ∧ c< -(a+b+c) ∧ -(a+b+c)∈X ∧
          a^2+b^2+c^2+(a+b+c)^2=2)).card := by
  classical
  by_cases emp : A=∅
  · exact ⟨∅,by simp,by simp [emp]⟩
  obtain ⟨L,hL⟩ := nonempty_iff_ne_empty.mpr emp
  let Z := S.filter (fun p => p∈L)
  have sub : (Z:Set ℝ²)⊆(C:Set ℝ²) := fun p hp => core L hL p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have seteq : (Z:Set ℝ²)=(L:Set ℝ²)∩S := by ext; simp [Z,and_comm]
  have count := (rich L hL).2
  rw [←seteq,Set.ncard_coe_finset] at count
  have sz : 4≤(Z.image f).card := by rw [card_image_of_injOn (inject.mono sub),count]
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd⟩ := select_four _ sz
  obtain ⟨m,t,first⟩ := chart L hL
  have root {x : ℝ} (mem : x∈Z.image f) : x^4+u*x^3+v*x^2=m*x+t := by
    obtain ⟨p,pz,rfl⟩ := mem_image.mp mem
    exact first p (mem_filter.mp pz).1 (mem_filter.mp pz).2
  obtain ⟨h,hp,shift⟩ := normalise_quartic ab bc cd (m:=m) (t:=t) (u:=u) (v:=v) (by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact root ha
    · exact root hb
    · exact root hc
    · exact root hd)
  let g (p : ℝ²) := (f p+u/4)/h
  have gi : Set.InjOn g (C:Set ℝ²) := by
    intro x hx y hy eq
    change (f x+u/4)/h=(f y+u/4)/h at eq
    exact inject hx hy (add_right_cancel ((div_left_inj' hp.ne').mp eq))
  refine ⟨C.image g,card_image_le,component_lines S C A g gi rich core ?_⟩
  intro L hL
  obtain ⟨m,t,eq⟩ := chart L hL
  obtain ⟨M,T,law⟩ := shift m t
  exact ⟨M,T,fun p ps pl => law _ (eq p ps pl)⟩

open Filter Topology

lemma affine_second_zero {σ K : Type*} [Field K] {p : MvPolynomial σ K}
    (degree : p.totalDegree≤1) (i j : σ) : pderiv i (pderiv j p)=0 := by
  classical
  ext m
  rw [coeff_pderiv,coeff_pderiv,coeff_zero]
  suffices h : coeff (m+Finsupp.single i 1+Finsupp.single j 1) p=0 by simp [h]
  by_contra hn
  have b := (le_totalDegree (mem_support_iff.mpr hn)).trans degree
  change (m+Finsupp.single i 1+Finsupp.single j 1).degree≤1 at b
  simp at b

lemma irreducible_of_hessian_minor {σ K : Type*} [Field K] {p : MvPolynomial σ K}
    (bound : p.totalDegree≤2) (i j k : σ) (rank : (let H (u v : σ) := constantCoeff (pderiv u (pderiv v p)); H i i*H j j*H k k+2*H i j*H i k*H j k-H i i*(H j k)^2-H j j*(H i k)^2-H k k*(H i j)^2)≠0) : Irreducible p := by
  classical
  have high : 1<p.totalDegree := by
    by_contra! low
    apply rank
    simp [affine_second_zero low]
  have pn : p≠0 := by rintro rfl; simp at high
  refine ⟨fun hu => (by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega),?_⟩
  intro f g eq
  have fn : f≠0 := by rintro rfl; simp_all
  have gn : g≠0 := by rintro rfl; simp_all
  have degrees := congrArg totalDegree eq
  rw [totalDegree_mul_of_isDomain fn gn] at degrees
  have unit0 {a : MvPolynomial σ K} (nz : a≠0) (z : a.totalDegree=0) : IsUnit a := by
    have ca := totalDegree_eq_zero_iff_eq_C.mp z
    have non : coeff 0 a≠0 := by intro h; rw [h,map_zero] at ca; exact nz ca
    rw [ca]; exact (isUnit_iff_ne_zero.mpr non).map (C:K→+*MvPolynomial σ K)
  by_cases f0 : f.totalDegree=0
  · exact Or.inl (unit0 fn f0)
  by_cases g0 : g.totalDegree=0
  · exact Or.inr (unit0 gn g0)
  have fd : f.totalDegree≤1 := by omega
  have gd : g.totalDegree≤1 := by omega
  exfalso
  apply rank
  have product (u v : σ) : constantCoeff (pderiv u (pderiv v (f*g)))=constantCoeff (pderiv u f)*constantCoeff (pderiv v g)+
      constantCoeff (pderiv v f)*constantCoeff (pderiv u g) := by
    simp [affine_second_zero fd,affine_second_zero gd]; ring
  rw [eq]; dsimp only
  simp only [product]
  ring

lemma irreducible_fixed_quadric : Irreducible ((X 0)^2+(X 1)^2+(X 2)^2+X 0*X 1+X 0*X 2+X 1*X 2-(1:MvPolynomial (Fin 3) ℂ)) := by
  refine irreducible_of_hessian_minor ?_ 0 1 2 ?_
  · apply (totalDegree_sub _ _).trans
    apply max_le _ (by simp)
    repeat' apply (totalDegree_add _ _).trans (max_le _ _)
    all_goals first | simp | exact (totalDegree_mul _ _).trans (by simp)
  · have e01 : (0:Fin 3)≠1 := by decide
    have e02 : (0:Fin 3)≠2 := by decide
    have e12 : (1:Fin 3)≠2 := by decide
    have two : constantCoeff (2:MvPolynomial (Fin 3) ℂ)=2 := map_ofNat _ _
    dsimp only
    norm_num [e01,e02,e12,e01.symm,e02.symm,e12.symm,two,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]

/-- On the ordered patch of the fixed quadric the logarithmic partial
derivative ratio has strictly positive mixed derivative. This excludes the
local additive alternative in the Cartesian-product incidence theorem. -/
lemma positive_mixed_derivative :
    let separation (s q x y : ℝ) := Real.sqrt (2*(q-x^2-y^2)-(s-x-y)^2)
    let upperRoot (s q x y : ℝ) := (s-x-y+separation s q x y)/2
    let logRatio (s q x y : ℝ) := Real.log (upperRoot s q x y-x)-Real.log (upperRoot s q x y-y)
    ∀ a b c d : ℝ,a<b → b<c → c<d → a+b+c+d=0 → a^2+b^2+c^2+d^2=2 →
      let A := d-a
      let B := d-b
      let C := d-c
      let v := 2*(A-B)*(A-C)*(B-C)*(A*B+A*C+B*C)/(A^2*B^2*C^3)
      0<v ∧ HasDerivAt (fun y => deriv (fun x => logRatio 0 2 x y) a) v b := by
  intro separation upperRoot logRatio
  let lowerRoot (s q x y : ℝ) := (s-x-y-separation s q x y)/2
  have roots_at {s q a b c d : ℝ} (sum : a+b+c+d=s) (sq : a^2+b^2+c^2+d^2=q) (cd : c<d) :
      separation s q a b=d-c ∧ lowerRoot s q a b=c ∧ upperRoot s q a b=d := by
    have rad : 2*(q-a^2-b^2)-(s-a-b)^2=(d-c)^2 := by
      rw [←sum,←sq]; ring
    have v : separation s q a b=d-c := by simp [separation,rad,Real.sqrt_sq (sub_nonneg.mpr cd.le)]
    exact ⟨v,by unfold lowerRoot; rw [v]; linarith,by unfold upperRoot; rw [v]; linarith⟩

  have sep_deriv_x (s q a b : ℝ) (hc : 0<separation s q a b) :
      HasDerivAt (fun z => separation s q z b)
        ((s-3*a-b)/separation s q a b) a := by
    have rad : 0<2*(q-a^2-b^2)-(s-a-b)^2 := Real.sqrt_pos.mp hc
    have id := hasDerivAt_id a
    have e := ((((hasDerivAt_const a q).sub (id.pow 2)).sub_const (b^2)).const_mul 2).sub
      ((((hasDerivAt_const a s).sub id).sub_const b).pow 2)
    apply (e.sqrt rad.ne').congr_deriv
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one]
    unfold separation; field_simp [Real.sqrt_ne_zero'.mpr rad]; ring

  have upper_deriv_x (s q a b : ℝ) (hc : 0<separation s q a b) :
      HasDerivAt (fun z => upperRoot s q z b)
        ((upperRoot s q a b-a-separation s q a b)/separation s q a b) a := by
    have e := ((((hasDerivAt_const a s).sub (hasDerivAt_id a)).sub_const b).add
      (sep_deriv_x s q a b hc)).div_const 2
    apply e.congr_deriv
    unfold upperRoot; field_simp [hc.ne']; ring

  have swap_sep (s q a b : ℝ) : separation s q a b=separation s q b a := by
    unfold separation; congr 1; ring
  have swap_upper (s q a b : ℝ) : upperRoot s q a b=upperRoot s q b a := by
    unfold upperRoot; rw [swap_sep s q a b]; ring

  have sep_deriv_y (s q a b : ℝ) (hc : 0<separation s q a b) :
      HasDerivAt (fun z => separation s q a z)
        ((2*(upperRoot s q a b-b)-separation s q a b)/separation s q a b) b := by
    have hc' : 0<separation s q b a := (swap_sep s q a b) ▸ hc
    have e := sep_deriv_x s q b a hc'
    simp_rw [swap_sep s q a] at ⊢
    convert e using 1
    unfold upperRoot; rw [swap_sep s q a b]; ring

  have upper_deriv_y (s q a b : ℝ) (hc : 0<separation s q a b) :
      HasDerivAt (fun z => upperRoot s q a z)
        ((upperRoot s q a b-b-separation s q a b)/separation s q a b) b := by
    have e := upper_deriv_x s q b a ((swap_sep s q a b) ▸ hc)
    simpa only [swap_upper s q a,swap_sep s q a] using e


  have ratio_deriv_x (s q a b : ℝ) (hc : 0<separation s q a b)
      (ha : a<upperRoot s q a b) (hb : b<upperRoot s q a b) :
      deriv (fun z => logRatio s q z b) a =
        ((upperRoot s q a b-a)-2*separation s q a b)/(separation s q a b*(upperRoot s q a b-a))-
        ((upperRoot s q a b-a)-separation s q a b)/(separation s q a b*(upperRoot s q a b-b)) := by
    have e := upper_deriv_x s q a b hc
    have v := (((e.sub (hasDerivAt_id a)).log (sub_pos.mpr ha).ne').sub
      ((e.sub_const b).log (sub_pos.mpr hb).ne')).deriv
    change deriv _ a=_ at v
    change deriv (fun z => Real.log (upperRoot s q z b-z)-Real.log (upperRoot s q z b-b)) a=_
    apply v.trans
    simp only [Pi.sub_apply,id_eq]
    field_simp [hc.ne',(sub_pos.mpr ha).ne',(sub_pos.mpr hb).ne']; ring

  have curvature_rational {x y z : ℝ→ℝ} {a A B C : ℝ}
      (xa : x a=A) (ya : y a=B) (za : z a=C) (hA : 0<A) (hB : 0<B) (hC : 0<C)
      (dx : HasDerivAt x ((B-C)/C) a) (dy : HasDerivAt y ((B-2*C)/C) a)
      (dz : HasDerivAt z ((2*B-C)/C) a) :
      HasDerivAt (fun t => (x t-2*z t)/(z t*x t)-(x t-z t)/(z t*y t))
        (2*(A-B)*(A-C)*(B-C)*(A*B+A*C+B*C)/(A^2*B^2*C^3)) a := by
    have e := (((dx.sub (dz.const_mul 2)).div (dz.mul dx) (by change z a*x a≠0; rw [za,xa]; positivity)).sub
      ((dx.sub dz).div (dz.mul dy) (by change z a*y a≠0; rw [za,ya]; positivity)))
    apply e.congr_deriv
    simp only [Pi.mul_apply,Pi.sub_apply,za,xa,ya]
    field_simp [hA.ne',hB.ne',hC.ne']; ring


  have ordered_curvature {s q a b c d : ℝ} (ab : a<b) (bc : b<c) (cd : c<d)
      (sum : a+b+c+d=s) (sq : a^2+b^2+c^2+d^2=q) :
      let A := d-a
      let B := d-b
      let C := d-c
      let v := 2*(A-B)*(A-C)*(B-C)*(A*B+A*C+B*C)/(A^2*B^2*C^3)
      0<v ∧ HasDerivAt (fun y => deriv (fun x => logRatio s q x y) a) v b := by
    dsimp only
    obtain ⟨sep,_,top⟩ := roots_at sum sq cd
    have A : 0<d-a := by linarith
    have B : 0<d-b := by linarith
    have C : 0<d-c := by linarith
    have hc : 0<separation s q a b := sep ▸ C
    have AB : 0<(d-a)-(d-b) := by linarith
    have AC : 0<(d-a)-(d-c) := by linarith
    have BC : 0<(d-b)-(d-c) := by linarith
    refine ⟨by positivity,?_⟩
    have dy := upper_deriv_y s q a b hc
    have dz := sep_deriv_y s q a b hc
    have eq := curvature_rational (x:=fun y => upperRoot s q a y-a)
      (y:=fun y => upperRoot s q a y-y) (z:=fun y => separation s q a y)
      (a:=b) (A:=d-a) (B:=d-b) (C:=d-c) (by rw [top]) (by rw [top]) sep A B C
      (by simpa only [top,sep] using dy.sub_const a)
      (by apply (dy.sub (hasDerivAt_id b)).congr_deriv; rw [top,sep]; field_simp [C.ne']; ring)
      (by simpa only [top,sep] using dz)
    apply eq.congr_of_eventuallyEq
    have c₀ := dz.continuousAt
    have c₁ := dy.continuousAt
    have e₀ := (tendsto_const_nhds (x:=(0:ℝ)) (f:=𝓝 b)).eventually_lt c₀ hc
    have e₁ := (tendsto_const_nhds (x:=a) (f:=𝓝 b)).eventually_lt c₁ (show a<upperRoot s q a b by rw [top]; linarith)
    have e₂ := (tendsto_id (x:=𝓝 b)).eventually_lt c₁ (show b<upperRoot s q a b by rw [top]; linarith)
    filter_upwards [e₀,e₁,e₂] with y h₀ h₁ h₂
    exact ratio_deriv_x s q a y h₀ h₁ h₂

  intro a b c d ab bc cd sum sq
  exact ordered_curvature ab bc cd sum sq


theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1.H2 := by
  classical
  intro sphere residual _ d ε pos
  let δ := ε/(2*((d:ℝ)+1))
  have hp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N₁,first⟩ := sphere δ hp
  obtain ⟨N₂,second⟩ := residual d (ε/2) (by positivity)
  refine ⟨max N₁ N₂,?_⟩
  intro n hn S size nc _ F non _ deg van _ A incidence _ _ _
  have rich (L) (hl : L∈A) := (incidence L hl).1
  obtain ⟨U,uc,ir,cover⟩ := component_cover non
  let C (G : MvPolynomial (Fin 2) ℝ) := S.filter (fun p => eval (fun i => p i) G=0)
  let Good (G : MvPolynomial (Fin 2) ℝ) : Prop := ∃ (f : ℝ²→ℝ) (u v : ℝ), Set.InjOn f ((S.filter (fun p => eval (fun i => p i) G=0)):Set ℝ²) ∧
          ∀ L∈linesWithPointsFor 4 (S:Set ℝ²),
            (∀ p∈S,p∈L → eval (fun i => p i) G=0) →
            ∃ m b : ℝ,∀ p∈S,p∈L → (f p)^4+u*(f p)^3+v*(f p)^2=m*f p+b
  let V := U.filter Good
  let lines (G : MvPolynomial (Fin 2) ℝ) := A.filter (fun L => ∀ p∈S,p∈L → eval (fun i => p i) G=0)
  let R := A \ V.biUnion lines
  have res := second n ((le_max_right _ _).trans hn) S U size nc (uc.trans deg)
    (fun g hg => ⟨(ir g hg).1,(ir g hg).2.trans deg⟩) (fun p hp => cover p (van p hp))
    R (fun L hl => rich L (mem_sdiff.mp hl).1) (by
      intro G hg good L hl
      by_contra! no
      have all : ∀ p∈S,p∈L → eval (fun i => p i) G=0 := by
        exact no
      exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨G,mem_filter.mpr ⟨hg,good⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hl).1,all⟩⟩))
  have per (G) (hg : G∈V) : ((lines G).card:ℝ)≤δ*(n:ℝ)^2 := by
    obtain ⟨f,u,v,inj,chart⟩ := (mem_filter.mp hg).2
    obtain ⟨X,sx,cut⟩ := normalised_component S (C G) (lines G) f u v inj
      (fun L hl => rich L (mem_filter.mp hl).1)
      (fun L hl p ps pl => mem_filter.mpr ⟨ps,(mem_filter.mp hl).2 p ps pl⟩)
      (fun L hl => chart L (rich L (mem_filter.mp hl).1) (mem_filter.mp hl).2)
    exact (Nat.cast_le.mpr cut).trans (first n ((le_max_left _ _).trans hn) X
      (sx.trans ((card_filter_le _ _).trans size)))
  have sc : ((V.biUnion lines).card:ℝ)≤(d:ℝ)*(δ*(n:ℝ)^2) := by
    calc
      _ ≤ ((∑ G∈V,(lines G).card:ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ G∈V,((lines G).card:ℝ) := by simp
      _ ≤ ∑ _G∈V,δ*(n:ℝ)^2 := sum_le_sum per
      _ = (V.card:ℝ)*(δ*(n:ℝ)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans (uc.trans deg))) (by positivity)
  have unionSub : V.biUnion lines⊆A := by
    intro L hl; obtain ⟨g,_,h⟩ := mem_biUnion.mp hl; exact (mem_filter.mp h).1
  have total := card_sdiff_add_card_eq_card unionSub
  change R.card+(V.biUnion lines).card=A.card at total
  have de : (d:ℝ)*δ≤ε/2 := by
    dsimp [δ]; field_simp; nlinarith
  have part := mul_le_mul_of_nonneg_right de (sq_nonneg (n:ℝ))
  have ct : (A.card:ℝ)=R.card+(V.biUnion lines).card := by exact_mod_cast total.symm
  nlinarith only [ct,res,sc,part]

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1
