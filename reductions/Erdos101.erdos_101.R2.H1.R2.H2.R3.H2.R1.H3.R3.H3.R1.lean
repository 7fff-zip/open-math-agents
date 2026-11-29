import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
import Mathlib

/-!
# Opposite transversals with concentrated or diffuse marked cross-ratios

Let t and s be the affine parameters of the third and fourth marks, relative
to the first two on one carrier, and let R=t(1-s)/((1-t)s). If an opposite
transversal hits the fourth mark, its Menelaus ratio is -R on the first
side, 1/R-1 on the second, and 1/(R-1) on the third. Thus any dense class
of a single R already solves the problem with at most three constants.

The two open geometric extraction statements are restricted to families in
which each individual cross-ratio class is small. They ask for a dense
subfamily eliminating one-hit triangles with an ordinary three-point
opposite transversal, and one eliminating one-hit triangles with a four-point
opposite transversal, respectively. The opposite line contains three
distinct marked colors, and the no-five hypothesis allows at most four
points. Both questions use only incidences once the diffuse family is given.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H3.R1
-- Credit: @perturbedmuffin

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H3_R1
open EuclideanGeometry Finset
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem palette {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²} (sub : ∀ i,V i⊆S)
    (dis : ∀i j,i≠j → Disjoint (V i) (V j)) {A : Finset (AffineSubspace ℝ ℝ²)}
    (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
    (good : ∀L∈A,L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀i,P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
      (∀p∈S,∀q∈S,p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) (r : ℝ) :
    let χ := (fun Q : AffineSubspace ℝ ℝ² =>
      let x := P Q 0 0
      let y := P Q 1 0
      let t := (P Q 2 0-x)/(y-x)
      let s := (P Q 3 0-x)/(y-x)
      t*(1-s)/((1-t)*s))
    let D := (fun (a b h : ℝ²) => (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0))
    let interp := (fun (b : ℝ) (a c : ℝ²) => (1-b) • a + b • c)
    ∃ K : Finset ℝˣ,K.card≤3 ∧
    ∀ L∈A.filter (fun Q=>χ Q=r),∀M∈A.filter (fun Q=>χ Q=r),∀N∈A.filter (fun Q=>χ Q=r),
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      ∀t u v:ℝ,w=interp t x y → z=interp u x p → z=interp v q y →
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      m=1 → ∃a∈K,(a:ℝ)=((1-u)*(t/(1-t))/v) := by

  let det (x y z : ℝ²) :=
    (y 0-x 0)*(z 1-x 1)-(y 1-x 1)*(z 0-x 0)
  let blend (t : ℝ) (x y : ℝ²) := (1-t) • x + t • y
  let cross (t s : ℝ) := t*(1-s)/((1-t)*s)
  let hol (t u v : ℝ) := (1-u)*(t/(1-t))/v

  have coord (t : ℝ) (x y : ℝ²) (i : Fin 2) : blend t x y i=(1-t)*x i+t*y i := rfl

  have laws {x y z p q w : ℝ²} {t u v : ℝ}
      (wt : w=blend t x y) (zu : z=blend u x p) (zv : z=blend v q y)
      (nd : det x y z≠0) (tn : t≠0) (t1 : t≠1) (un : u≠0) (u1 : u≠1) (vn : v≠0) (v1 : v≠1)
      {s : ℝ} (sn : s≠0) (s1 : s≠1) :
      (det p q (blend s x y)=0 → hol t u v = -cross t s) ∧
      (det w p (blend s q y)=0 → hol t u v = 1/cross v s-1) ∧
      (det q w (blend s x p)=0 → hol t u v = 1/(cross u s-1)) := by
    have U : 1-u≠0 := sub_ne_zero.mpr u1.symm
    have V : 1-v≠0 := sub_ne_zero.mpr v1.symm
    have T : 1-t≠0 := sub_ne_zero.mpr t1.symm
    have S : 1-s≠0 := sub_ne_zero.mpr s1.symm
    have pc (i : Fin 2) : p i=(z i-(1-u)*x i)/u := by
      apply (eq_div_iff un).mpr
      have eq := congrArg (fun a : ℝ² => a i) zu
      change z i=(1-u)*x i+u*p i at eq
      linarith only [eq,mul_comm u (p i)]
    have qc (i : Fin 2) : q i=(z i-v*y i)/(1-v) := by
      apply (eq_div_iff V).mpr
      have eq := congrArg (fun a : ℝ² => a i) zv
      change z i=(1-v)*q i+v*y i at eq
      linarith only [eq,mul_comm (1-v) (q i)]
    have wc (i : Fin 2) : w i=(1-t)*x i+t*y i := by rw [wt,coord]
    constructor
    · intro hit
      have eq : u*(1-v)*det p q (blend s x y) = det x y z*(v-s*u-s*v+s) := by
        simp only [det,coord,pc,qc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      unfold hol cross
      field_simp
      linear_combination rel
    constructor
    · intro hit
      have eq : u*(1-v)*det w p (blend s q y) = det x y z*(s*t*u-s-t*u-t*v+t+v) := by
        simp only [det,coord,pc,qc,wc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      unfold hol cross
      field_simp
      linear_combination rel
    · intro hit
      have eq : u*(1-v)*det q w (blend s x p) = det x y z*(-s*t*v+s*t+s*v-t*u) := by
        simp only [det,coord,pc,qc,wc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      have diff : u≠s := by
        rintro rfl
        have eqn : (1-t)*u*v=0 := by linear_combination rel
        exact mul_ne_zero (mul_ne_zero T un) vn eqn
      have de : u*(1-s)-(1-u)*s≠0 := by convert sub_ne_zero.mpr diff using 1 <;> ring
      unfold hol cross
      rw [div_sub_one (mul_ne_zero U sn),one_div_div]
      field_simp
      linear_combination -rel

  let param (x y h : ℝ²) := (h 0-x 0)/(y 0-x 0)
  let label (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    cross (param (P L 0) (P L 1) (P L 2)) (param (P L 0) (P L 1) (P L 3))
  let unitOf (z : ℝ) : ℝˣ := if h:z=0 then 1 else Units.mk0 z h
  have unit_val {z : ℝ} (h : z≠0) : (unitOf z : ℝ)=z := by simp [unitOf,h]

  have read_param {x y h : ℝ²} {r : ℝ} (ne : x 0≠y 0) (on : h=blend r x y) :
      param x y h = r := by
    unfold param
    rw [on,coord,div_eq_iff (sub_ne_zero.mpr ne.symm)]
    ring

  have mark {F : Fin 4 → ℝ²} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
      (isLine : L∈linesWithPointsFor 4 (S : Set ℝ²)) (on : ∀i,F i∈L)
      (sep : ∀ i j : Fin 4,i≠j → F i 0≠F j 0) :
      ∀ j : Fin 4, j≠0 → j≠1 →
        F j=blend (param (F 0) (F 1) (F j)) (F 0) (F 1) ∧
        param (F 0) (F 1) (F j)≠0 ∧ param (F 0) (F 1) (F j)≠1 := by
    obtain ⟨⟨a,_,b,_,_,shape⟩,_⟩ := isLine
    have xy := sep 0 1 (by decide)
    have ne : F 0≠F 1 := fun eq => xy (eq ▸ rfl)
    have span : line[ℝ,F 0,F 1]=L := by
      calc
        _ = line[ℝ,a,b] := affineSpan_pair_eq_of_mem_of_mem_of_ne (by simpa only [shape] using on 0)
          (by simpa only [shape] using on 1) ne
        _ = L := shape
    intro j j0 j1
    have inc : F j∈line[ℝ,F 0,F 1] := span ▸ on j
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp inc
    have blend_eq : F j=blend r (F 0) (F 1) := by simpa only [blend,AffineMap.lineMap_apply_module] using hr.symm
    have val := read_param xy blend_eq
    rw [val]
    refine ⟨blend_eq,?_,?_⟩
    · rintro rfl
      have eq0 : F j=F 0 := by simpa [blend] using blend_eq
      exact sep j 0 j0 (eq0 ▸ rfl)
    · rintro rfl
      have eq1 : F j=F 1 := by simpa [blend] using blend_eq
      exact sep j 1 j1 (eq1 ▸ rfl)

  have single_class {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²} (sub : ∀ i,V i⊆S)
      (dis : ∀i j,i≠j → Disjoint (V i) (V j)) {A : Finset (AffineSubspace ℝ ℝ²)}
      (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
      (good : ∀L∈A,L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀i,P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀p∈S,∀q∈S,p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1))
      {L M N : AffineSubspace ℝ ℝ²} (hl : L∈A) (hm : M∈A) (hn : N∈A)
      (my : P M 1=P L 1) (nx : P N 0=P L 0) (nz : P N 2=P M 2)
      {t u v : ℝ} (wt : P L 2=blend t (P L 0) (P L 1))
      (zu : P M 2=blend u (P L 0) (P N 1)) (zv : P M 2=blend v (P M 0) (P L 1))
      (genuine : det (P L 0) (P L 1) (P M 2)≠0) :
      hol t u v≠0 ∧
      (det (P N 1) (P M 0) (P L 3)=0 → hol t u v = -label P L) ∧
      (det (P L 2) (P N 1) (P M 3)=0 → hol t u v = 1/label P M-1) ∧
      (det (P M 0) (P L 2) (P N 3)=0 → hol t u v = 1/(label P N-1)) := by
    have diff (Q) (hq : Q∈A) (i j : Fin 4) (ij : i≠j) : P Q i 0≠P Q j 0 := by
      obtain ⟨_,pts,xy⟩ := good Q hq
      obtain ⟨ip,ion,_⟩ := pts i
      obtain ⟨jp,jon,_⟩ := pts j
      have ne : P Q i≠P Q j := fun eq => disjoint_left.mp (dis i j ij) (eq ▸ ip) jp
      exact (xy _ (sub i ip) _ (sub j jp) ion jon ne).1
    have atMark (Q) (hq : Q∈A) := mark (F:=P Q) (good _ hq).1 (fun i => ((good _ hq).2.1 i).2.1) (diff Q hq)
    have tv := read_param (diff L hl 0 1 (by decide)) wt
    have uv := read_param (diff N hn 0 1 (by decide)) (show P N 2=blend u (P N 0) (P N 1) by rwa [nz,nx])
    have vv := read_param (diff M hm 0 1 (by decide)) (show P M 2=blend v (P M 0) (P M 1) by rwa [my])
    have lt := (atMark L hl 2 (by decide) (by decide)).2
    have nu := (atMark N hn 2 (by decide) (by decide)).2
    have mv := (atMark M hm 2 (by decide) (by decide)).2
    rw [tv] at lt; rw [uv] at nu; rw [vv] at mv
    have applyLaws := fun {s : ℝ} (s0 : s≠0) (s1 : s≠1) =>
      laws wt zu zv genuine lt.1 lt.2 nu.1 nu.2 mv.1 mv.2 s0 s1
    obtain ⟨fl,sl0,sl1⟩ := atMark L hl 3 (by decide) (by decide)
    obtain ⟨fm,sm0,sm1⟩ := atMark M hm 3 (by decide) (by decide)
    obtain ⟨fn,sn0,sn1⟩ := atMark N hn 3 (by decide) (by decide)
    refine ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr nu.2.symm) (div_ne_zero lt.1 (sub_ne_zero.mpr lt.2.symm))) mv.1,?_,?_,?_⟩
    · intro hit
      rw [fl] at hit
      simpa only [label,tv] using (applyLaws sl0 sl1).1 hit
    · intro hit
      have fm' := fm.trans (congrArg (fun y => blend (param (P M 0) (P M 1) (P M 3)) (P M 0) y) my)
      rw [fm'] at hit
      simpa only [label,vv] using (applyLaws sm0 sm1).2.1 hit
    · intro hit
      have fn' := fn.trans (congrArg (fun x => blend (param (P N 0) (P N 1) (P N 3)) x (P N 1)) nx)
      rw [fn'] at hit
      simpa only [label,uv] using (applyLaws sn0 sn1).2.2 hit
  change
      ∃ K : Finset ℝˣ,K.card≤3 ∧
      ∀ L∈A.filter (fun Q=>label P Q=r),∀M∈A.filter (fun Q=>label P Q=r),∀N∈A.filter (fun Q=>label P Q=r),
        let x := P L 0
        let y := P L 1
        let w := P L 2
        let q := P M 0
        let z := P M 2
        let p := P N 1
        P M 1=y → P N 0=x → P N 2=z →
        ∀t u v:ℝ,w=blend t x y → z=blend u x p → z=blend v q y →
        let m : ℕ := if det x y z=0 then 0 else (if det p q (P L 3)=0 then 1 else 0)+
          (if det w p (P M 3)=0 then 1 else 0)+(if det q w (P N 3)=0 then 1 else 0)
        m=1 → ∃a∈K,(a:ℝ)=hol t u v
  let K : Finset ℝˣ := {unitOf (-r),unitOf (1/r-1),unitOf (1/(r-1))}
  refine ⟨K,?_,?_⟩
  · apply (card_insert_le ..).trans
    have := card_insert_le (unitOf (1/r-1)) ({unitOf (1/(r-1))}:Finset ℝˣ)
    simp only [card_singleton] at this
    omega
  · intro L l M m N n x y w q z p my nx nz t u v wt zu zv hits count
    obtain ⟨hl,lv⟩ := mem_filter.mp l
    obtain ⟨hm,mv⟩ := mem_filter.mp m
    obtain ⟨hn,nv⟩ := mem_filter.mp n
    have base : det x y z ≠ 0 := by intro b; simp [hits,b] at count
    obtain ⟨h0,H1,H2,H3⟩ := single_class sub dis P good hl hm hn my nx nz wt zu zv base
    have any : det p q (P L 3)=0 ∨ det w p (P M 3)=0 ∨ det q w (P N 3)=0 := by
      by_contra! no
      simp [hits,base,no.1,no.2.1,no.2.2] at count
    refine ⟨unitOf (hol t u v),?_,unit_val h0⟩
    rcases any with a|a|a
    · simp [K,H1 a,lv]
    · simp [K,H2 a,mv]
    · simp [K,H3 a,nv]

def H1 : Prop :=
  ∀ ρ : ℝ, 0<ρ → ∃ δ η : ℝ, 0<δ ∧ 0<η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n≤S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    (∀ i, ρ*(S.card : ℝ)≤(V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ*(S.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    let χ := (fun Q : AffineSubspace ℝ ℝ² =>
      let x := P Q 0 0
      let y := P Q 1 0
      let t := (P Q 2 0-x)/(y-x)
      let s := (P Q 3 0-x)/(y-x)
      t*(1-s)/((1-t)*s))
    (∀ r : ℝ, ((A.filter (fun L => χ L = r)).card : ℝ) < δ*(S.card : ℝ)^2) →
    ∃ B⊆A, η*(S.card : ℝ)^2≤B.card ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      let g (a b : ℝ²) := (S.filter (fun v => v∈line[ℝ,a,b])).card
      m=1 → (D p q (P L 3)=0 → 4≤g p q) ∧
        (D w p (P M 3)=0 → 4≤g w p) ∧ (D q w (P N 3)=0 → 4≤g q w)

def H2 : Prop :=
  ∀ ρ : ℝ, 0<ρ → ∃ δ η : ℝ, 0<δ ∧ 0<η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n≤S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    (∀ i, ρ*(S.card : ℝ)≤(V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ*(S.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    let χ := (fun Q : AffineSubspace ℝ ℝ² =>
      let x := P Q 0 0
      let y := P Q 1 0
      let t := (P Q 2 0-x)/(y-x)
      let s := (P Q 3 0-x)/(y-x)
      t*(1-s)/((1-t)*s))
    (∀ r : ℝ, ((A.filter (fun L => χ L = r)).card : ℝ) < δ*(S.card : ℝ)^2) →
    ∃ B⊆A, η*(S.card : ℝ)^2≤B.card ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      let g (a b : ℝ²) := (S.filter (fun v => v∈line[ℝ,a,b])).card
      m=1 → (D p q (P L 3)=0 → g p q≤3) ∧
        (D w p (P M 3)=0 → g w p≤3) ∧ (D q w (P N 3)=0 → g q w≤3)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H3 := by
  intro short long ρ hρ
  obtain ⟨d₁,e₁,hd₁,he₁,n₁,removeShort⟩ := short ρ hρ
  let ρ' := min ρ e₁
  have pos : 0<ρ' := lt_min hρ he₁
  obtain ⟨d₂,e₂,hd₂,he₂,n₂,removeLong⟩ := long ρ' pos
  let η := min d₁ (min d₂ e₂)
  refine ⟨3,η,lt_min hd₁ (lt_min hd₂ he₂),max n₁ n₂,?_⟩
  intro S V big cap sub dis color A P mass good
  let χ := (fun Q : AffineSubspace ℝ ℝ² =>
      let x := P Q 0 0
      let y := P Q 1 0
      let t := (P Q 2 0-x)/(y-x)
      let s := (P Q 3 0-x)/(y-x)
      t*(1-s)/((1-t)*s))
  have low (x : ℝ) (le : η ≤ x) : η*(S.card:ℝ)^2 ≤ x*(S.card:ℝ)^2 :=
    mul_le_mul_of_nonneg_right le (sq_nonneg _)
  by_cases heavy : ∃ r : ℝ,d₁*(S.card:ℝ)^2 ≤ ((A.filter (fun L => χ L=r)).card:ℝ)
  · obtain ⟨r,hr⟩ := heavy
    exact ⟨A.filter (fun L => χ L=r),Finset.filter_subset ..,(low d₁ (min_le_left ..)).trans hr,
      palette sub dis P good r⟩
  obtain ⟨B,ba,bigB,save⟩ := removeShort S V ((le_max_left ..).trans big) cap sub dis color A P mass good
    (fun r => lt_of_not_ge (fun h => heavy ⟨r,h⟩))
  have goodB (L) (h : L∈B) := good L (ba h)
  by_cases heavyB : ∃ r : ℝ,d₂*(S.card:ℝ)^2 ≤ ((B.filter (fun L => χ L=r)).card:ℝ)
  · obtain ⟨r,hr⟩ := heavyB
    exact ⟨B.filter (fun L => χ L=r),(Finset.filter_subset ..).trans ba,
      (low d₂ ((min_le_right ..).trans (min_le_left ..))).trans hr, palette sub dis P goodB r⟩
  have co (i : Fin 4) : ρ'*(S.card:ℝ)≤(V i).card :=
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (color i)
  have massB : ρ'*(S.card:ℝ)^2≤B.card :=
    (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans bigB
  obtain ⟨C,cb,bigC,other⟩ := removeLong S V ((le_max_right ..).trans big) cap sub dis co B P massB goodB
    (fun r => lt_of_not_ge (fun h => heavyB ⟨r,h⟩))
  refine ⟨C,cb.trans ba,(low e₂ ((min_le_right ..).trans (min_le_right ..))).trans bigC,∅,by simp,?_⟩
  intro L l M m N n x y w q z p my nx nz t u v _ _ _ D hit count
  exfalso
  have first := save L (cb l) M (cb m) N (cb n) my nx nz count
  have last := other L l M m N n my nx nz count
  by_cases left : D p q (P L 3)=0
  · have hi := first.1 left; have lo := last.1 left; omega
  by_cases mid : D w p (P M 3)=0
  · have hi := first.2.1 mid; have lo := last.2.1 mid; omega
  by_cases right : D q w (P N 3)=0
  · have hi := first.2.2 right; have lo := last.2.2 right; omega
  by_cases flat : D x y z=0 <;> simp [hit,flat,left,mid,right] at count

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H3_R1
