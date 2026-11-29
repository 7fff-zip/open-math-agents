import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Iterate
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Set.Card
-- Credit: @wojcik-kacper
section
namespace BF
abbrev Bit:=ZMod 2
lemma qr (a:Bit):a+a=0:=(show ∀ a:Bit,a+a=0 by decide) a
lemma zt (a:Bit):a=0∨a=1:=(show ∀ a:Bit,a=0∨a=1 by decide) a
variable {G : Type*} [Group G]
abbrev C₁ (G:Type*):=G→Bit
abbrev C₂ (G:Type*):=G→G→Bit
abbrev C₃ (G:Type*):=G→G→G→Bit
def d₂ (F:C₂ G) (x y z:G):Bit:=F y z+F (x*y) z+F x (y*z)+F x y
structure Cocycle (G:Type*) [Group G] where
  val:C₂ G
  norm_left:∀ x,val 1 x=0
  norm_right:∀ x,val x 1=0
  condition:∀ x y z,d₂ val x y z=0
namespace Cocycle
variable (c : Cocycle G)
def prod (v w:G×Bit):G×Bit:=(v.1*w.1,v.2+w.2+c.val v.1 w.1)
lemma prod_assoc (u v w:G×Bit):c.prod (c.prod u v) w=c.prod u (c.prod v w):=by
  apply Prod.ext (mul_assoc ..)
  change _+_+c.val (u.1*v.1) w.1=_+_+c.val u.1 (v.1*w.1)
  have h:=c.condition u.1 v.1 w.1
  dsimp[d₂] at h
  change u.2+v.2+c.val u.1 v.1+w.2+c.val (u.1*v.1) w.1 =
    u.2+(v.2+w.2+c.val v.1 w.1)+c.val u.1 (v.1*w.1)
  linear_combination h - (qr (c.val v.1 w.1)) - (qr (c.val u.1 (v.1*w.1)))
def base (x:G):G×Bit:=(x,0)
def zbit:G×Bit:=(1,1)
def unit:G×Bit:=(1,0)
def de₁ (t:C₁ (G×Bit)) (x y:G×Bit):Bit:=t x+t y+t (c.prod x y)
def de₂ (F:C₂ (G×Bit)) (x y z:G×Bit):Bit:=
  F y z+F (c.prod x y) z+F x (c.prod y z)+F x y
def bock (x y z:G):Bit:=
  c.val x y*c.val (x*y) z+c.val y z*c.val x (y*z)
def form (u:C₂ G) (chi:C₁ G) (eps:Bit) (x y:G×Bit):Bit:=
  u x.1 y.1+chi x.1*y.2+eps*(x.2*y.2+(x.2+y.2)*c.val x.1 y.1)
lemma wP (u:C₂ G) (chi:C₁ G) (eps:Bit) (x y z:G×Bit) :
    c.de₂ (c.form u chi eps) x y z =
      d₂ u x.1 y.1 z.1+chi x.1*c.val y.1 z.1+eps*c.bock x.1 y.1 z.1 +
      (chi x.1+chi y.1+chi (x.1*y.1))*z.2:=by
  have h:=c.condition x.1 y.1 z.1
  dsimp only[d₂] at h
  dsimp only[de₂,form,prod,d₂,bock]
  linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) (eps*(x.2+y.2+z.2))*h
def wb (F:C₂ (G×Bit)):Prop:=
  (∀x,F unit x=0)∧(∀x,F x unit=0)
def relative (F:C₂ (G×Bit)):Prop:=
  ∀ x y z,x.1=1∨y.1=1∨z.1=1→c.de₂ F x y z=0
def wx (F:C₂ (G×Bit)) (x:G×Bit):Bit:=x.2*F zbit (base x.1)
def clean (F:C₂ (G×Bit)) (x y:G×Bit):Bit:=F x y+c.de₁ (wx F) x y
private lemma qgq (v:G×Bit):c.prod unit v=v:=by
  cases v;simp[prod,unit,c.norm_left]
private lemma qfI (v:G×Bit):c.prod v unit=v:=by
  cases v;simp[prod,unit,c.norm_right]
lemma qez {F:C₂ (G×Bit)} (hn:wb F):wb (c.clean F):=by
  constructor
  · intro x
    rw[clean,de₁,c.qgq,hn.1]
    simp[wx,unit,qr]
  · intro x
    rw[clean,de₁,c.qfI,hn.2]
    simp[wx,unit,qr]
lemma wA (F:C₂ (G×Bit)) (x y z:G×Bit) :
    c.de₂ (c.clean F) x y z=c.de₂ F x y z:=by
  simp only[de₂,clean,de₁,c.prod_assoc]
  ring_nf <;> simp[show (2:Bit)=0 by decide]
lemma qbE {F:C₂ (G×Bit)} (hn:wb F) (x:G):c.clean F zbit (base x)=0:=by
  simp[clean,wx,de₁,zbit,base,prod,c.norm_left,show F (1,1) (1,0)=0 from hn.2 _,qr]
end Cocycle
end BF
end
section
namespace BF.Cocycle
open BF
variable {G : Type*} [Group G] (c : Cocycle G)
private lemma bit_base (x:G):c.prod zbit (base x)=(x,1):=by simp[zbit,base,prod,c.norm_left]
private lemma base_bit (x:G):c.prod (base x) zbit=(x,1):=by simp[zbit,base,prod,c.norm_right]
private lemma bit_bit:c.prod (zbit (G:=G)) zbit=unit:=by simp[zbit,unit,prod,c.norm_left,qr]
private lemma base_pair (x y:G) (j:Bit):c.prod (base x) (y,j)=(x*y,j+c.val x y):=by simp[base,prod]
private lemma qg7 {x y:Bit} (h:x+y=0):x=y:=by
  linear_combination h-(qr y)
lemma v1 (F:C₂ (G×Bit)) (hn:wb F) (hr:c.relative F)
    (hg:∀x,F zbit (base x)=0) :
    ∃ (u:C₂ G) (chi:C₁ G) (eps:Bit),F=c.form u chi eps∧(∀x,u 1 x=0)∧(∀x,u x 1=0)∧(∀x y,chi (x*y)=chi x+chi y):=by
  let eps:=F zbit zbit
  let chi (x:G):=F (base x) zbit
  let u (x y:G):=F (base x) (base y)
  have hze (x:G) (i:Bit):F zbit (x,i)=eps*i:=by
    rcases zt i with rfl|rfl
    · simpa only [mul_zero,base] using hg x
    · rw[mul_one]
      have h:=hr zbit zbit (base x) (Or.inl rfl)
      simp only[de₂,c.bit_bit,c.bit_base,hn.1,hg,zero_add,add_zero] at h
      exact qg7 h
  have hshift (x y:G) (j:Bit) :
      F (x,1) (y,j)=F (base x) (y,j)+eps*(j+c.val x y):=by
    have h:=hr zbit (base x) (y,j) (Or.inl rfl)
    simp only[de₂,c.bit_base,c.base_pair,hg,add_zero,hze] at h
    linear_combination h-(qr (F (base x) (y,j)))-(qr (eps*(j+c.val x y)))
  have hrow (x y:G):F (base x) (y,1)=u x y+chi x+eps*c.val x y:=by
    have h:=hr (base x) zbit (base y) (Or.inr (Or.inl rfl))
    simp only[de₂,c.base_bit,c.bit_base,hg,zero_add] at h
    have hs:=hshift x y 0
    simp only[zero_add] at hs
    change F (x,1) (base y)=u x y+eps*c.val x y at hs
    rw[hs] at h
    dsimp only[chi]
    linear_combination h-(qr (u x y))-(qr (F (base x) zbit))-(qr (eps*c.val x y))
  have he:F=c.form u chi eps:=by
    funext x y
    obtain⟨x,i⟩:=x
    obtain⟨y,j⟩:=y
    rcases zt i with rfl|rfl <;> rcases zt j with rfl|rfl
    · simp only[form,zero_mul,mul_zero,add_zero];rfl
    · simpa [form,base,add_assoc,add_comm,add_left_comm] using hrow x y
    · simpa [form,u,base] using hshift x y 0
    · rw[hshift,hrow]
      dsimp only[form]
      ring_nf <;> simp[show (2:Bit)=0 by decide]
  refine ⟨u,chi,eps,he,fun x=>hn.1 _,fun x=>hn.2 _,?_⟩
  intro x y
  have h:=hr (base x) (base y) zbit (Or.inr (Or.inr rfl))
  rw[he,c.wP] at h
  have hz (x:G):u x 1=0:=hn.2 _
  simp only[base,zbit,d₂,bock,hz,c.norm_right,mul_one,zero_mul,mul_zero,add_zero,zero_add] at h
  linear_combination h-(qr (chi x))-(qr (chi y))-(qr (u x y))
end BF.Cocycle
end
section
namespace BF.Cocycle
open BF
variable {G : Type*} [Group G] (c : Cocycle G)
def norm₂ (u:C₂ G):Prop:=(∀x,u 1 x=0)∧(∀x,u x 1=0)
def norm₃ (z:C₃ G):Prop:=(∀x y,z 1 x y=0)∧(∀x y,z x 1 y=0)∧(∀x y,z x y 1=0)
def qeZ (a:C₁ G):Prop:=∀ x y,a (x*y)=a x+a y
def inflBoundary (z:C₃ G):Prop:=
  ∃ F:C₂ (G×Bit),wb F∧∀ x y w,c.de₂ F x y w=z x.1 y.1 w.1
lemma qgV (z:C₃ G) (hn:norm₃ z) :
    c.inflBoundary z↔∃ (u:C₂ G) (chi:C₁ G) (eps:Bit),norm₂ u∧qeZ chi∧
      ∀ x y w,z x y w=d₂ u x y w+chi x*c.val y w+eps*c.bock x y w:=by
  constructor
  · rintro⟨F,hF,hz⟩
    have hrel:c.relative F:=by
      intro x y w h
      rw[hz]
      rcases h with h|h|h
      · rw[h,hn.1]
      · rw[h,hn.2.1]
      · rw[h,hn.2.2]
    have hrel':c.relative (c.clean F):=fun x y w h=>(c.wA F x y w).trans (hrel _ _ _ h)
    obtain⟨u,chi,eps,eqn,h₁,h₂,hchi⟩:=c.v1 (c.clean F) (c.qez hF) hrel' (c.qbE hF)
    refine ⟨u,chi,eps,⟨h₁,h₂⟩,hchi,fun x y w=>?_⟩
    have h:=(hz (base x) (base y) (base w)).symm
    rw[←c.wA F,eqn,c.wP] at h
    simpa [base] using h
  · rintro⟨u,chi,eps,hu,hchi,hz⟩
    have h1:chi 1=0:=by simpa using hchi 1 1
    refine ⟨c.form u chi eps,⟨?_,?_⟩,?_⟩
    · intro x;simp[form,unit,hu.1,h1,c.norm_left]
    · intro x;simp[form,unit,hu.2,c.norm_right]
    · intro x y w
      rw[c.wP,hz,hchi]
      simp[qr]
end BF.Cocycle
end
section
namespace BF
open Cocycle
variable (G : Type*) [Group G]
def q9:Submodule Bit (C₁ G) where
  carrier:={u|u 1=0}
  zero_mem':=rfl
  add_mem':=by intro x y hx hy;change x 1+y 1=0;rw[show x 1=0 from hx,show y 1=0 from hy,add_zero]
  smul_mem':=by intro k x hx;change k*x 1=0;rw[show x 1=0 from hx,mul_zero]
def qav:Submodule Bit (C₂ G) where
  carrier:={u|norm₂ u}
  zero_mem':=⟨fun _=>rfl,fun _=>rfl⟩
  add_mem':=by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact⟨fun i=>(congrArg₂ (·+·) (hx i) (hy i)).trans (zero_add _),fun i=>(congrArg₂ (·+·) (hx' i) (hy' i)).trans (zero_add _)⟩
  smul_mem':=by
    rintro k x ⟨hx,hx'⟩
    exact⟨fun i=>(congrArg (k*·) (hx i)).trans (mul_zero _),fun i=>(congrArg (k*·) (hx' i)).trans (mul_zero _)⟩
def qh:Submodule Bit (C₁ G) where
  carrier:={u|qeZ u}
  zero_mem':=fun _ _=>by change (0:Bit)=0+0;simp
  add_mem':=by
    intro a b ha hb x y
    change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
    rw[ha x y,hb x y];abel
  smul_mem':=by
    intro k a ha x y
    change k*a (x*y)=k*a x+k*a y
    rw[ha x y,mul_add]
def d₁Linear:(q9 G)→ₗ[Bit] (qav G) where
  toFun g:=⟨fun x y=>g.val y+g.val (x*y)+g.val x,by
    have hz:g.val 1=0:=g.property
    exact⟨fun y=>by simp[one_mul,hz,qr],fun x=>by simp[mul_one,hz,qr]⟩⟩
  map_add' u v:=by apply Subtype.ext;funext x y;change (u.val y+v.val y)+(u.val (x*y)+v.val (x*y))+(u.val x+v.val x)=_;dsimp;abel
  map_smul' k u:=by apply Subtype.ext;funext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def d₂Linear:(qav G)→ₗ[Bit] C₃ G where
  toFun:=fun u=>d₂ u.val
  map_add' u v:=by funext x y z;dsimp[d₂];abel
  map_smul' k u:=by funext x y z;dsimp[d₂];simp[mul_add]
abbrev boundaries₃:=LinearMap.range (d₂Linear G)
abbrev cycles₂:=LinearMap.ker (d₂Linear G)
variable {G} (c : Cocycle G)
def qaz:(qh G×Bit)→ₗ[Bit] C₃ G where
  toFun:=fun a x y w=>a.1.val x*c.val y w+a.2*c.bock x y w
  map_add' a b:=by funext x y w;dsimp;ring
  map_smul' k a:=by funext x y w;dsimp;ring
def qo:(qh G×Bit)→ₗ[Bit] ((C₃ G)⧸boundaries₃ G):=
  (boundaries₃ G).mkQ.comp (qaz c)
lemma qfS {z:C₃ G} (hn:norm₃ z) :
    c.inflBoundary z↔(boundaries₃ G).mkQ z∈LinearMap.range (qo c):=by
  rw[c.qgV z hn]
  constructor
  · rintro⟨u,a,e,hu,ha,h⟩
    refine ⟨(⟨a,ha⟩,e),?_⟩
    change Submodule.Quotient.mk (p:=boundaries₃ G) (fun x y w=>a x*c.val y w+e*c.bock x y w)=Submodule.Quotient.mk z
    apply (Submodule.Quotient.eq (boundaries₃ G)).mpr
    refine ⟨⟨u,hu⟩,?_⟩
    funext x y w
    change d₂ u x y w=(a x*c.val y w+e*c.bock x y w)-z x y w
    rw[h]
    linear_combination qr (d₂ u x y w)
  · rintro⟨⟨a,e⟩,he⟩
    change Submodule.Quotient.mk (p:=boundaries₃ G) (fun x y w=>a.val x*c.val y w+e*c.bock x y w)=Submodule.Quotient.mk z at he
    obtain⟨u,hu⟩:=(Submodule.Quotient.eq (boundaries₃ G)).mp he
    refine ⟨u.val,a.val,e,u.property,a.property,fun x y w=>?_⟩
    have hh:=congrFun (congrFun (congrFun hu x) y) w
    change d₂ u.val x y w=(a.val x*c.val y w+e*c.bock x y w)-z x y w at hh
    linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) hh
lemma qcE [Finite G] :
    Module.finrank Bit (LinearMap.range (qo c)) +
      Module.finrank Bit (LinearMap.ker (qo c)) =
      Module.finrank Bit (qh G)+1:=by
  have H:=LinearMap.finrank_range_add_finrank_ker (qo c)
  rw[Module.finrank_prod,Module.finrank_self] at H
  exact H
end BF
end
section
namespace BF.Cocycle
open BF
variable {G : Type*} [Group G] (c : Cocycle G)
def Twist (_:Cocycle G):=G×Bit
instance:Group c.Twist where
  one:=unit
  mul:=c.prod
  mul_assoc:=c.prod_assoc
  one_mul x:=by
    obtain⟨x,j⟩:=x
    change c.prod unit (x,j)=(x,j)
    simp[prod,unit,c.norm_left]
  mul_one x:=by
    obtain⟨x,j⟩:=x
    change c.prod (x,j) unit=(x,j)
    simp[prod,unit,c.norm_right]
  inv x:=(x.1⁻¹,x.2+c.val x.1⁻¹ x.1)
  inv_mul_cancel x:=by
    obtain⟨x,j⟩:=x
    change (x⁻¹*x,j+c.val x⁻¹ x+j+c.val x⁻¹ x)=unit
    rw[inv_mul_cancel]
    apply congrArg (fun b:Bit=>((1:G),b))
    change j+c.val x⁻¹ x+j+c.val x⁻¹ x=0
    ring_nf
    simp[show (2:Bit)=0 by decide]
instance [Finite G]:Finite c.Twist:=inferInstanceAs (Finite (G×Bit))
def projTwist:c.Twist→*G where
  toFun:=Prod.fst
  map_one':=rfl
  map_mul' _ _:=rfl
lemma z3:Function.Surjective c.projTwist:=fun x=>⟨base x,rfl⟩
lemma wq:c.projTwist.ker≤ Subgroup.center c.Twist:=by
  rintro⟨x,j⟩ (hx:x=1)
  subst x
  apply Subgroup.mem_center_iff.mpr
  rintro⟨y,k⟩
  change c.prod (y,k) (1,j)=c.prod (1,j) (y,k)
  simp[prod,c.norm_left,c.norm_right,add_comm]
lemma card_twist [Finite G]:Nat.card c.Twist=2*Nat.card G:=by
  change Nat.card (G×Bit)=_
  rw[Nat.card_prod,Nat.card_zmod,Nat.mul_comm]
end BF.Cocycle
end
section
namespace BF.Cocycle
open BF
variable {G : Type*} [Group G] (c : Cocycle G)
def q3 (F:C₂ (G×Bit)) (x:G):Bit:=F (base x) zbit+F zbit (base x)
def wa (F:C₂ (G×Bit)):Bit:=F zbit zbit
def readBase (F:C₂ (G×Bit)) (x y:G):Bit:=c.clean F (base x) (base y)
lemma read_spec {F:C₂ (G×Bit)} (hn:wb F) (hr:c.relative F) :
    qeZ (q3 F)∧norm₂ (c.readBase F)∧
      c.clean F=c.form (c.readBase F) (q3 F) (wa F):=by
  have hrel:c.relative (c.clean F):=fun x y z h=> (c.wA F x y z).trans (hr _ _ _ h)
  obtain⟨u,chi,ep,he,h₁,h₂,hchi⟩:=c.v1 (c.clean F)
    (c.qez hn) hrel (c.qbE hn)
  have hc1:chi 1=0:=by simpa using hchi 1 1
  have eu:c.readBase F=u:=by
    funext x y
    change c.clean F (base x) (base y)=u x y
    rw[he]
    simp[form,base]
  have em:q3 F=chi:=by
    funext x
    have h:=congrFun (congrFun he (base x)) zbit
    have h0:F ((1,1):G×Bit) (1,0)=0:=hn.2 _
    simpa [clean,wx,de₁,zbit,base,prod,form,q3,h0,c.norm_right,h₂] using h
  have es:wa F=ep:=by
    have h:=congrFun (congrFun he zbit) zbit
    have h0:F ((1,1):G×Bit) (1,0)=0:=hn.2 _
    simpa [clean,wx,de₁,zbit,base,prod,form,wa,h0,c.norm_left,h₁,hc1,qr] using h
  rw[eu,em,es]
  exact⟨hchi,⟨h₁,h₂⟩,he⟩
lemma qay (v:cycles₂ c.Twist):c.relative v.val.val:=by
  intro x y z _
  exact congrFun (congrFun (congrFun v.property x) y) z
lemma vK (v:cycles₂ c.Twist):wb v.val.val:=v.val.property
def readLinear:(cycles₂ c.Twist)→ₗ[Bit] (qh G×Bit) where
  toFun v:=(⟨q3 v.val.val,(c.read_spec (c.vK v) (c.qay v)).1⟩,wa v.val.val)
  map_add' v w:=by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      change (v.val.val (base x) zbit+w.val.val (base x) zbit)+(v.val.val zbit (base x)+w.val.val zbit (base x))=_
      dsimp[q3];abel
    · rfl
  map_smul' k v:=by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      change k*v.val.val (base x) zbit+k*v.val.val zbit (base x)=k*(v.val.val (base x) zbit+v.val.val zbit (base x))
      ring
    · rfl
lemma read_range:LinearMap.range (c.readLinear)=LinearMap.ker (qo c):=by
  ext p
  constructor
  · rintro⟨v,rfl⟩
    obtain⟨hchi,hu,he⟩:=c.read_spec (c.vK v) (c.qay v)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨⟨c.readBase v.val.val,hu⟩,?_⟩
    funext x y z
    have h:c.de₂ v.val.val (base x) (base y) (base z)=0:=
      congrFun (congrFun (congrFun v.property (base x)) (base y)) (base z)
    rw[←c.wA v.val.val,he,c.wP] at h
    simp only[base,mul_zero,add_zero] at h
    change d₂ _ x y z=q3 v.val.val x*c.val y z+wa v.val.val*c.bock x y z
    linear_combination h-(qr (q3 v.val.val x*c.val y z))-(qr (wa v.val.val*c.bock x y z))
  · intro hp
    have hz:=(Submodule.Quotient.mk_eq_zero (boundaries₃ G)).mp (show (Submodule.Quotient.mk (p:=boundaries₃ G) (qaz c p))=0 from hp)
    obtain⟨u,hu⟩:=hz
    have hc1:p.1.val 1=0:=by simpa using p.1.property 1 1
    have hn:wb (c.form u.val p.1.val p.2):=by
      exact⟨fun x=>by simp[form,unit,u.property.1,hc1,c.norm_left],
             fun x=>by simp[form,unit,u.property.2,c.norm_right]⟩
    let lifted:cycles₂ c.Twist:=⟨⟨c.form u.val p.1.val p.2,hn⟩,by
      funext x y z
      change G×Bit at x y z
      change c.de₂ (c.form u.val p.1.val p.2) x y z=0
      rw[c.wP,p.1.property]
      have h:=congrFun (congrFun (congrFun hu x.1) y.1) z.1
      change d₂ u.val x.1 y.1 z.1=p.1.val x.1*c.val y.1 z.1+p.2*c.bock x.1 y.1 z.1 at h
      rw[h]
      ring_nf <;> simp[show (2:Bit)=0 by decide]⟩
    refine ⟨lifted,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      change q3 (c.form u.val p.1.val p.2) x=p.1.val x
      simp[q3,form,base,zbit,u.property.1,u.property.2,c.norm_left,c.norm_right,hc1]
    · change wa (c.form u.val p.1.val p.2)=p.2
      simp[wa,form,zbit,u.property.1,c.norm_left,hc1,qr]
end BF.Cocycle
end
section
namespace BF.Cocycle
open BF
variable {G : Type*} [Group G] (c : Cocycle G)
def wc (g:q9 G) (x:G×Bit):=x.2*g.val x.1
def assemble (u:cycles₂ G) (g:q9 G) (x y:G×Bit):Bit:=
  u.val.val x.1 y.1+c.de₁ (wc g) x y
lemma qg8 (u:cycles₂ G) (g:q9 G):wb (c.assemble u g):=by
  have h0:g.val 1=0:=g.property
  exact⟨fun x=>by simp[assemble,de₁,unit,prod,wc,c.norm_left,u.val.property.1,h0,qr],
    fun x=>by simp[assemble,de₁,unit,prod,wc,c.norm_right,u.val.property.2,h0,qr]⟩
lemma qf4 (u:cycles₂ G) (g:q9 G) :
    ∀ x y z,c.de₂ (c.assemble u g) x y z=0:=by
  intro x y z
  have h:=congrFun (congrFun (congrFun u.property x.1) y.1) z.1
  change d₂ u.val.val x.1 y.1 z.1=0 at h
  simp only[de₂,assemble,de₁,c.prod_assoc]
  dsimp only[prod] at *
  dsimp only[d₂] at h
  linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h
def assembleLinear:(cycles₂ G×q9 G)→ₗ[Bit] cycles₂ c.Twist where
  toFun a:=⟨⟨c.assemble a.1 a.2,c.qg8 ..⟩,by
    funext x y z;exact c.qf4 a.1 a.2 x y z⟩
  map_add' a b:=by
    apply Subtype.ext;apply Subtype.ext
    funext x y
    change c.assemble (a.1+b.1) (a.2+b.2) x y=c.assemble a.1 a.2 x y+c.assemble b.1 b.2 x y
    dsimp[assemble,de₁,wc];ring
  map_smul' k a:=by
    apply Subtype.ext;apply Subtype.ext
    funext x y
    change c.assemble (k•a.1) (k•a.2) x y=k*c.assemble a.1 a.2 x y
    dsimp[assemble,de₁,wc];ring
lemma vq (u:cycles₂ G) (g:q9 G) (x:G) :
    c.assemble u g zbit (base x)=g.val x:=by
  simp[assemble,de₁,zbit,base,prod,wc,u.val.property.1,show g.val 1=0 from g.property,c.norm_left]
lemma qeV (u:cycles₂ G) (g:q9 G) (x:G) :
    c.assemble u g (base x) zbit=g.val x:=by
  simp[assemble,de₁,zbit,base,prod,wc,u.val.property.2,show g.val 1=0 from g.property,c.norm_right]
lemma qaM (u:cycles₂ G) (g:q9 G) (x y:G) :
    c.assemble u g (base x) (base y)=u.val.val x y+c.val x y*g.val (x*y):=by
  simp[assemble,de₁,base,prod,wc]
lemma qel:Function.Injective (c.assembleLinear):=by
  rintro⟨u,g⟩ ⟨v,h⟩ he
  have hx (x y:G×Bit):c.assemble u g x y=c.assemble v h x y:=
    congrArg (fun a:cycles₂ c.Twist=>a.val.val x y) he
  have hh:g=h:=by
    apply Subtype.ext
    funext x
    exact (c.vq u g x).symm.trans ((hx zbit (base x)).trans (c.vq v h x))
  subst h
  apply congrArg (fun a:cycles₂ G=>(a,g))
  apply Subtype.ext;apply Subtype.ext
  funext x y
  have e:=hx (base x) (base y)
  rwa [c.qaM,c.qaM,add_left_inj] at e
lemma qgK:LinearMap.range (c.assembleLinear)=LinearMap.ker (c.readLinear):=by
  ext v
  constructor
  · rintro⟨⟨u,g⟩,rfl⟩
    apply Prod.ext
    · apply Subtype.ext;funext x
      change c.assemble u g (base x) zbit+c.assemble u g zbit (base x)=0
      rw[c.qeV,c.vq,qr]
    · change c.assemble u g zbit zbit=0
      simp[assemble,de₁,zbit,prod,wc,c.norm_left,show g.val 1=0 from g.property,u.val.property.1]
  · intro h
    have hx:q3 v.val.val=0:=congrArg (fun a:qh G×Bit=>a.1.val) h
    have hz:wa v.val.val=0:=congrArg Prod.snd (show c.readLinear v=0 from h)
    obtain⟨_,hu,he⟩:=c.read_spec (c.vK v) (c.qay v)
    rw[hx,hz] at he
    have heb (x y:G×Bit):c.clean v.val.val x y=c.readBase v.val.val x.1 y.1:=by
      simpa [form] using congrFun (congrFun he x) y
    let g:q9 G:=⟨fun x=>v.val.val zbit (base x),v.val.property.2 _⟩
    let u:cycles₂ G:=⟨⟨c.readBase v.val.val,hu⟩,by
      funext x y z
      have h:=(c.wA v.val.val (base x) (base y) (base z)).trans (congrFun (congrFun (congrFun v.property (base x)) (base y)) (base z))
      change c.de₂ (c.clean v.val.val) (base x) (base y) (base z)=0 at h
      change d₂ (c.readBase v.val.val) x y z=0
      simpa only [de₂,heb,base,prod,d₂] using h⟩
    refine ⟨(u,g),?_⟩
    apply Subtype.ext;apply Subtype.ext;funext x y
    change c.readBase v.val.val x.1 y.1+c.de₁ (wx v.val.val) x y=v.val.val x y
    have hh:=heb x y
    dsimp only[clean] at hh
    linear_combination (qr (c.de₁ (wx v.val.val) x y))-hh
lemma qdj [Finite G] :
    Module.finrank Bit (cycles₂ c.Twist)=Module.finrank Bit (cycles₂ G) +
      Module.finrank Bit (q9 G)+Module.finrank Bit (LinearMap.ker (qo c)):=by
  have h:=LinearMap.finrank_range_add_finrank_ker (c.readLinear)
  rw[c.read_range,←c.qgK,LinearMap.finrank_range_of_inj c.qel,Module.finrank_prod] at h
  omega
end BF.Cocycle
end
section
namespace BF
open Cocycle
variable (G : Type*) [Group G]
def qm:q9 G→ₗ[Bit] cycles₂ G:=
  (d₁Linear G).codRestrict _ (fun g=>by
    funext x y z
    change (g.val z+g.val (y*z)+g.val y)+(g.val z+g.val ((x*y)*z)+g.val (x*y))+
      (g.val (y*z)+g.val (x*(y*z))+g.val x)+(g.val y+g.val (x*y)+g.val x)=0
    rw[mul_assoc]
    ring_nf <;> simp[show (2:Bit)=0 by decide])
abbrev H₂:=(cycles₂ G)⧸LinearMap.range (qm G)
noncomputable abbrev r₂:=Module.finrank Bit (H₂ G)
noncomputable abbrev r₁:=Module.finrank Bit (qh G)
def qeU:(LinearMap.ker (qm G)) ≃ₗ[Bit] (qh G) where
  toFun g:=⟨g.val.val,fun x y=>by
    have h:=congrArg (fun a:cycles₂ G=>a.val.val x y) g.property
    change g.val.val y+g.val.val (x*y)+g.val.val x=0 at h
    linear_combination h-(qr (g.val.val y))-(qr (g.val.val x))⟩
  invFun a:=⟨⟨a.val,by change a.val 1=0;simpa using a.property 1 1⟩,by
    apply Subtype.ext;apply Subtype.ext;funext x y
    change a.val y+a.val (x*y)+a.val x=0
    rw[a.property];ring_nf <;> simp[show (2:Bit)=0 by decide]⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma vX [Finite G] :
    r₂ G+Module.finrank Bit (q9 G)=Module.finrank Bit (cycles₂ G)+r₁ G:=by
  have hr:=(LinearMap.range (qm G)).finrank_quotient_add_finrank
  have hb:=LinearMap.finrank_range_add_finrank_ker (qm G)
  rw[(qeU G).finrank_eq] at hb
  change Module.finrank Bit (H₂ G)+Module.finrank Bit (LinearMap.range (qm G))=Module.finrank Bit (cycles₂ G) at hr
  change Module.finrank Bit (H₂ G)+_=_+Module.finrank Bit (qh G)
  omega
lemma ws [Finite G]:Module.finrank Bit (q9 G)+1=Nat.card G:=by
  classical
  let _:=Fintype.ofFinite G
  let f:(G→Bit)→ₗ[Bit] Bit:=LinearMap.proj (1:G)
  have hf:Function.Surjective f:=fun x=>⟨fun _=>x,rfl⟩
  have hk:f.ker=q9 G:=rfl
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw[hk,LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at h
  rw[Nat.card_eq_fintype_card]
  exact (Nat.add_comm ..).trans h
variable {G} (c : Cocycle G)
def qaA:qh G→ₗ[Bit] qh c.Twist where
  toFun a:=⟨fun x=>a.val x.1,fun x y=>a.property x.1 y.1⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma qd9:Function.Injective (qaA c):=by
  intro a b h;apply Subtype.ext;funext x
  exact congrArg (fun f:qh c.Twist=>f.val (base x)) h
def vE:Prop:=∀a:qh c.Twist,a.val zbit=0
lemma qdv (hi:vE c):Function.Surjective (qaA c):=by
  intro a
  have ha (x:G) (j:Bit):a.val ((x,j):G×Bit)=a.val (base x):=by
    rcases zt j with rfl|rfl
    · rfl
    · have h:=a.property (zbit:c.Twist) (base x)
      have hp:c.prod zbit (base x)=(x,1):=by simp[prod,zbit,base,c.norm_left]
      change a.val (c.prod zbit (base x))=_ at h
      rwa [hp,hi,zero_add] at h
  have hab (x y:G):a.val (base (x*y))=a.val (base x)+a.val (base y):=by
    have h:=a.property (base x) (base y)
    change a.val (c.prod (base x) (base y))=_ at h
    simpa only [base,prod,zero_add,ha] using h
  refine ⟨⟨fun x=>a.val (base x),hab⟩,?_⟩
  apply Subtype.ext;funext x
  exact (ha x.1 x.2).symm
lemma r₁_twist (hi:vE c):r₁ c.Twist=r₁ G:=
  (LinearEquiv.ofBijective (qaA c) ⟨qd9 c,qdv c hi⟩).finrank_eq.symm
end BF
end
section
namespace E1G
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
structure BE (B:V→+V→+W) where
  base:V
  fiber:W
namespace BE
variable {B : V →+ V →+ W}
lemma ext {x y:BE B} (hb:x.base=y.base) (hf:x.fiber=y.fiber):x=y:=by
  cases x
  cases y
  congr
instance:Mul (BE B):=
  ⟨fun x y=>⟨x.base+y.base,x.fiber+y.fiber+B x.base y.base⟩⟩
instance:One (BE B):=⟨⟨0,0⟩⟩
instance:Inv (BE B):=
  ⟨fun x=>⟨-x.base,-x.fiber+B x.base x.base⟩⟩
@[simp] theorem qjt (x y:BE B) :
    (x*y).base=x.base+y.base:=rfl
@[simp] theorem mul_fiber (x y:BE B) :
    (x*y).fiber=x.fiber+y.fiber+B x.base y.base:=rfl
@[simp] theorem qjP (x:BE B):(x⁻¹).base=-x.base:=rfl
@[simp] theorem qjK (x:BE B) :
    (x⁻¹).fiber=-x.fiber+B x.base x.base:=rfl
@[simp] theorem qjO:(1:BE B).base=0:=rfl
@[simp] theorem qjJ:(1:BE B).fiber=0:=rfl
instance:Group (BE B) where
  mul_assoc x y z:=by
    apply BE.ext <;> simp[map_add] <;> abel
  one_mul x:=by
    apply BE.ext <;> simp
  mul_one x:=by
    apply BE.ext <;> simp
  inv_mul_cancel x:=by
    apply BE.ext <;> simp
def projection (B:V→+V→+W):BE B→*Multiplicative V where
  toFun x:=Multiplicative.ofAdd x.base
  map_mul' _ _:=rfl
  map_one':=rfl
def coordinateEquiv (B:V→+V→+W):BE B ≃ V×W where
  toFun x:=(x.base,x.fiber)
  invFun x:=⟨x.1,x.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
lemma card (B:V→+V→+W) :
    Nat.card (BE B)=Nat.card V*Nat.card W:=by
  rw[Nat.card_congr (coordinateEquiv B),Nat.card_prod]
open scoped commutatorElement
lemma q6 (x y:BE B) :
    ⁅x,y⁆=⟨0,B x.base y.base - B y.base x.base⟩:=by
  rw[commutatorElement_def]
  apply BE.ext <;> simp[map_add,map_neg]
  abel
lemma qbf (w:W) :
    (⟨0,w⟩:BE B)∈Subgroup.center (BE B):=by
  rw[Subgroup.mem_center_iff]
  intro y
  apply BE.ext <;> simp
  abel
variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}
end BE
end E1G
end
section
namespace E1G.F1
lemma zz (d:ℕ) :
    Nat.card ((i:Fin d)×Fin i.val)=d*(d - 1) / 2:=by
  rw[Nat.card_sigma]
  simp only[Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) d).trans (Finset.sum_range_id d)
end E1G.F1
end
section
namespace E1G.L1
open CategoryTheory
abbrev V (d:ℕ):=Fin d→ZMod 2
abbrev Slot (d:ℕ):=(Σ i:Fin d,Fin i.val)⊕Fin d
abbrev P (d s:ℕ):=Slot d→V s
variable {d s : ℕ}
def row:Slot d→Fin d:=Sum.elim Sigma.fst id
def col:Slot d→Fin d:=
  Sum.elim (fun h=>⟨h.2.val,h.2.isLt.trans h.1.isLt⟩) id
def form (a:P d s):V d→+V d→+V s where
  toFun x:=
    { toFun:=fun y=>∑ l,(x (row l)*y (col l))•a l
      map_zero':=by simp
      map_add':=by
        intro y z
        simp only[Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib] }
  map_zero':=by ext y;simp
  map_add':=by
    intro x y
    ext z
    simp[add_mul,add_smul,Finset.sum_add_distrib]
abbrev G (a:P d s):=BE (form a)
instance (a:P d s):Finite (G a):=Finite.of_equiv _ (BE.coordinateEquiv _).symm
end E1G.L1
end
section
namespace E1G.L1
variable {d s : ℕ}
lemma qgb (a b:P d s):form (a+b)=form a+form b:=by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  change (∑ l,(x (row l)*y (col l))•(a l+b l)) =
    (∑ l,(x (row l)*y (col l))•a l)+∑ l,(x (row l)*y (col l))•b l
  simp only[smul_add,Finset.sum_add_distrib]
lemma zl (v:V s):v+v=0:=by
  ext i
  exact (show ∀ z:ZMod 2,z+z=0 by decide) (v i)
def qgQ (A B:V d→+V d→+V s) :
    BE (A+B.flip)≃*BE (A+B) where
  toFun x:=⟨x.base,x.fiber+B x.base x.base⟩
  invFun x:=⟨x.base,x.fiber - B x.base x.base⟩
  left_inv x:=by apply BE.ext;rfl;exact add_sub_cancel_right _ _
  right_inv x:=by apply BE.ext;rfl;exact sub_add_cancel _ _
  map_mul' x y:=by
    apply BE.ext
    · rfl
    · change (x.fiber+y.fiber+(A x.base y.base+B y.base x.base)) +
        B (x.base+y.base) (x.base+y.base) =
        (x.fiber+B x.base x.base)+(y.fiber+B y.base y.base) +
          (A x.base y.base+B x.base y.base)
      simp only[map_add,AddMonoidHom.add_apply]
      nth_rewrite 2 [← add_zero (B x.base y.base)]
      rw[← zl (B y.base x.base)]
      abel
noncomputable def qfa (a b:P d s) :
    BE (form a+(form b).flip)≃*G (a+b):=by
  unfold G
  rw[qgb]
  exact qgQ (form a) (form b)
end E1G.L1
end
section
namespace E1G.L1
variable {d s : ℕ}
def bit (i:Fin d):V d:=Pi.single i 1
lemma qiI (l:Slot d):col l≤ row l:=by
  rcases l with ⟨i,j⟩|i
  · exact j.isLt.le
  · exact le_rfl
lemma qjq:Function.Injective (fun l:Slot d=>(row l,col l)):=by
  rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
  · obtain rfl:i=k:=congrArg Prod.fst h
    have hval:j.val=n.val:=congrArg (fun p=>(p.2:Fin d).val) h
    obtain rfl:j=n:=Fin.ext hval
    rfl
  · have h1:i=k:=congrArg Prod.fst h
    have h2:j.val=k.val:=congrArg (fun p=>(p.2:Fin d).val) h
    have hj:=j.isLt
    subst k
    omega
  · have h1:i=k:=congrArg Prod.fst h
    have h2:i.val=n.val:=congrArg (fun p=>(p.2:Fin d).val) h
    have hn:=n.isLt
    subst i
    omega
  · obtain rfl:i=k:=congrArg Prod.fst h
    rfl
lemma zd (a:P d s) (l:Slot d) :
    form a (bit (row l)) (bit (col l))=a l:=by
  change (∑ k,(bit (row l) (row k)*bit (col l) (col k))•a k)=a l
  rw[Fintype.sum_eq_single l]
  · simp[bit]
  · intro k hk
    by_cases hr:row k=row l
    · have hc:col k≠col l:=fun hc=>hk (qjq <| Prod.ext hr hc)
      simp[bit,Pi.single_apply,hc]
    · simp[bit,Pi.single_apply,hr]
lemma vH (a:P d s) (i j:Fin d) (h:i< j) :
    form a (bit i) (bit j)=0:=by
  change (∑ l,(bit i (row l)*bit j (col l))•a l)=0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hr:row l=i
  · have hc:col l≠j:=by
      intro hc
      have hrc:=qiI l
      rw[hr,hc] at hrc
      exact h.not_ge hrc
    simp[bit,Pi.single_apply,hc]
  · simp[bit,Pi.single_apply,hr]
lemma qc6 {W:Type*} [AddCommGroup W] (b c:V d→+W)
    (h:∀ i,b (bit i)=c (bit i)):b=c:=by
  apply AddMonoidHom.ext
  intro x
  induction x using Pi.single_induction with
  | zero=>simp
  | add x y hx hy=>simp[hx,hy]
  | single i a=>
    have hbit:∀ b:ZMod 2,b=0∨b=1:=by decide
    rcases hbit a with rfl|rfl
    · simp
    · exact h i
def zy (B:V d→+V d→+V s):P d s:=fun l=>B (bit (row l)) (bit (col l))
def zv (B:V d→+V d→+V s):P d s:=fun l=>
  if row l=col l then 0 else B (bit (col l)) (bit (row l))
lemma qer (B:V d→+V d→+V s) :
    B=form (zy B)+(form (zv B)).flip:=by
  apply qc6
  intro i
  apply qc6
  intro j
  change B (bit i) (bit j)=form (zy B) (bit i) (bit j) +
    form (zv B) (bit j) (bit i)
  rcases lt_trichotomy i j with hij|rfl|hji
  · let l:Slot d:=.inl ⟨j,⟨i.val,hij⟩⟩
    rw[vH _ _ _ hij,zero_add]
    change _=form (zv B) (bit (row l)) (bit (col l))
    rw[zd]
    simp[zv,l,row,col,ne_of_gt hij]
  · let l:Slot d:=.inr i
    change _=form (zy B) (bit (row l)) (bit (col l)) +
      form (zv B) (bit (row l)) (bit (col l))
    rw[zd,zd]
    simp[l,row,col,zy,zv]
  · let l:Slot d:=.inl ⟨i,⟨j.val,hji⟩⟩
    rw[vH _ _ _ hji,add_zero]
    change _=form (zy B) (bit (row l)) (bit (col l))
    rw[zd]
    rfl
noncomputable def va (B:V d→+V d→+V s) :
    BE B≃*G (zy B+zv B):=by
  let castLaw {b c:V d→+V d→+V s} (h:b=c):BE b≃*BE c:=h▸MulEquiv.refl _
  apply (castLaw (qer B)).trans
  exact qfa _ _
end E1G.L1
end
section
namespace E1G.L1
open scoped commutatorElement
structure CentralData (E:Type*) [Group E] (d s:ℕ) where
  incl:Multiplicative (V s)→*E
  proj:E→*Multiplicative (V d)
  incl_inj:Function.Injective incl
  proj_onto:Function.Surjective proj
  exact_ker:proj.ker=incl.range
  central:∀ v:Multiplicative (V s),∀ x:E,Commute (incl v) x
namespace CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
def liftK (w:V s):E:=S.incl (Multiplicative.ofAdd w)
def base (x:E):V d:=(S.proj x).toAdd
@[simp] lemma liftK_zero:S.liftK 0=1:=S.incl.map_one
@[simp] lemma liftK_add (a b:V s):S.liftK (a+b)=S.liftK a*S.liftK b:=S.incl.map_mul ..
@[simp] lemma qjQ:S.base 1=0:=congrArg Multiplicative.toAdd S.proj.map_one
@[simp] lemma base_mul (x y:E):S.base (x*y)=S.base x+S.base y:=
  congrArg Multiplicative.toAdd (S.proj.map_mul ..)
lemma liftK_comm (v:V s) (x:E):Commute (S.liftK v) x:=S.central _ _
lemma liftK_inj:Function.Injective S.liftK:=fun _ _ h=>congrArg Multiplicative.toAdd (S.incl_inj h)
lemma liftK_mem (v:V s):S.base (S.liftK v)=0:=by
  change S.liftK v∈S.proj.ker
  rw[S.exact_ker]
  exact⟨_,rfl⟩
lemma qfz {x:E} (hx:S.base x=0):∃ w:V s,S.liftK w=x:=by
  change x∈S.proj.ker at hx
  rw[S.exact_ker] at hx
  exact hx
lemma base_onto:Function.Surjective S.base:=fun w=>S.proj_onto (Multiplicative.ofAdd w)
lemma qdM (x:E):∃ w,S.liftK w=x*x:=by
  apply S.qfz
  rw[base_mul,zl]
end CentralData
end E1G.L1
end
section
namespace E1G.L1
lemma ql {G:Type*} [Group G] [Finite G] {d:ℕ}
    (h:∀ x:G,x*x=1) (hcard:Nat.card G=2^d) :
    Nonempty (G≃*Multiplicative (V d)):=by
  classical
  have hinv (x:G):x⁻¹=x:=inv_eq_of_mul_eq_one_left (h x)
  let _:CommGroup G:={ ‹Group G› with
    mul_comm:=fun x y=>by
      calc x*y=(x*y)⁻¹:=(hinv _).symm
           _=y*x:=by rw[mul_inv_rev,hinv,hinv] }
  let _:Module (ZMod 2) (Additive G):=AddCommGroup.zmodModule (fun x=>by
    rw[two_nsmul]
    exact h x.toMul)
  let _:Fintype (Additive G):=Fintype.ofFinite _
  have hc:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Additive G)
  rw[← Nat.card_eq_fintype_card,ZMod.card] at hc
  change Nat.card G=2^Module.finrank (ZMod 2) (Additive G) at hc
  rw[hcard] at hc
  have hd:Module.finrank (ZMod 2) (Additive G)=d:=
    Nat.pow_right_injective (by decide:2≤2) hc.symm
  let e:=(Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd).equivFun
  exact⟨e.toAddEquiv.toMultiplicativeRight⟩
noncomputable def qgF {G:Type*} [Group G] (H:Subgroup G) [H.Normal] {d s:ℕ}
    (hc:H≤ Subgroup.center G) (h:H≃*Multiplicative (V s))
    (q:G⧸H≃*Multiplicative (V d)):CentralData G d s where
  incl:=H.subtype.comp h.symm.toMonoidHom
  proj:=q.toMonoidHom.comp (QuotientGroup.mk' H)
  incl_inj:=Subtype.val_injective.comp h.symm.injective
  proj_onto:=q.surjective.comp (QuotientGroup.mk'_surjective H)
  exact_ker:=by
    ext x
    constructor
    · intro hx
      change q ((QuotientGroup.mk' H) x)=1 at hx
      have hh:x∈H:=(QuotientGroup.eq_one_iff x).mp (q.injective (hx.trans q.map_one.symm))
      exact⟨h ⟨x,hh⟩,by simp⟩
    · rintro⟨w,rfl⟩
      change q ((QuotientGroup.mk' H) ((h.symm w:H):G))=1
      simp
  central v x:=by
    have hcomm:=Subgroup.mem_center_iff.mp (hc (h.symm v).property) x
    exact hcomm.symm
end E1G.L1
end
section
namespace E1G.L1.CentralData
open CategoryTheory
variable {E : Type*} [Group E] {d s : ℕ}
variable (S : CentralData E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x, S.base (σ x) = x)
variable (hmul : ∀ x y, σ x * σ y = S.liftK (B x y) * σ (x+y))
include hmul in
lemma qet:σ 0=1:=by
  have he:=hmul 0 0
  simp only[map_zero,S.liftK_zero,one_mul,zero_add] at he
  exact mul_right_cancel (b:=σ 0) (he.trans (one_mul _).symm)
include hπ in
lemma qgm (z:E):∃ w,S.liftK w*σ (S.base z)=z:=by
  have hb:S.base (z*(σ (S.base z))⁻¹)=0:=by
    change (S.proj (z*(σ (S.base z))⁻¹)).toAdd=0
    rw[map_mul,map_inv]
    change S.base z+-S.base (σ (S.base z))=0
    rw[hπ,add_neg_cancel]
  obtain⟨w,hw⟩:=S.qfz hb
  exact⟨w,by rw[hw,mul_assoc,inv_mul_cancel,mul_one]⟩
def qis:BE B→*E where
  toFun z:=S.liftK z.fiber*σ z.base
  map_one':=by simp[qet S σ B hmul]
  map_mul' x y:=by
    change S.liftK (x.fiber+y.fiber+B x.base y.base)*σ (x.base+y.base)=_
    rw[S.liftK_add,S.liftK_add,mul_assoc,mul_assoc,← hmul]
    rw[mul_assoc,(S.liftK_comm y.fiber (σ x.base)).symm.left_comm]
noncomputable def sE:BE B≃*E:=by
  apply MulEquiv.ofBijective (qis S σ B hmul)
  constructor
  · rintro⟨u,w⟩ ⟨v,t⟩ h
    change S.liftK w*σ u=S.liftK t*σ v at h
    have hb:=congrArg S.base h
    simp only[S.base_mul,S.liftK_mem,zero_add,hπ] at hb
    subst v
    obtain rfl:=S.liftK_inj (mul_right_cancel h)
    rfl
  · intro z
    obtain⟨w,hw⟩:=S.qgm σ hπ z
    exact⟨⟨S.base z,w⟩,hw⟩
end E1G.L1.CentralData
end
section
namespace E1G.L1.CentralData
open scoped commutatorElement
lemma qcn {E:Type*} [Group E] {d s:ℕ} (S:CentralData E d s) (g:E) :
    ∃ h:E→*Multiplicative (V s),(∀ x,g*x=S.liftK (h x).toAdd*x*g)∧
      (∀ w,h (S.liftK w)=1):=by
  classical
  have hc (x:E):⁅g,x⁆∈S.incl.range:=by
    rw[← S.exact_ker]
    change S.proj ⁅g,x⁆=1
    simpa only [map_commutatorElement] using
      (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (S.proj g) (S.proj x)))
  choose c he using hc
  have central (x y:E):Commute ⁅g,x⁆ y:=he x▸S.central (c x) y
  let h:E→*Multiplicative (V s):={
    toFun:=c
    map_one':=S.incl_inj (by rw[he,commutatorElement_one_right,S.incl.map_one])
    map_mul':=fun x y=>S.incl_inj (by
      rw[he,S.incl.map_mul,he,he,commutatorElement_mul_right_eq_mul_conj]
      rw[mul_assoc ⁅g,x⁆ x,(central y x).symm.eq,← mul_assoc,mul_inv_cancel_right]) }
  refine ⟨h,?_,?_⟩
  · intro x
    change g*x=S.incl (c x)*x*g
    rw[he,commutatorElement_def]
    group
  · intro w
    apply S.incl_inj
    change S.incl (c (S.liftK w))=S.incl 1
    rw[he,S.incl.map_one]
    exact (S.liftK_comm w g).symm.commutator_eq
end E1G.L1.CentralData
end
section
namespace E1G.L1.CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
structure Collected where
  sec:V d→E
  bil:V d→+V d→+V s
  sec_zero:sec 0=1
  sec_mul:∀ x y,sec x*sec y=S.liftK (bil x y)*sec (x+y)
private lemma qf9 (b:ZMod 2):b=0∨b=1:=
  (show ∀ b:ZMod 2,b=0∨b=1 by decide) b
def v9 (g:E) (b:ZMod 2):E:=if b=1 then g else 1
lemma qii (g:E) (z:V s) (hz:S.liftK z=g*g) (a b:ZMod 2) :
    v9 g a*v9 g b=S.liftK ((a*b)•z)*v9 g (a+b):=by
  rcases qf9 a with rfl|rfl <;> rcases qf9 b with rfl|rfl <;>
    simp[v9,show (1+1:ZMod 2)=0 by decide,hz]
lemma bit_cross (g y:E) (v:V s) (h:g*y=S.liftK v*y*g) (u:ZMod 2) :
    v9 g u*y=S.liftK (u•v)*y*v9 g u:=by
  rcases qf9 u with rfl|rfl <;> simp[v9,h]
lemma qfH (x b y b' X B:E) (a c z:V s)
    (hbase:x*y=S.liftK a*X)
    (hcross:b*y=S.liftK c*y*b)
    (hbit:b*b'=S.liftK z*B) :
    (x*b)*(y*b')=S.liftK (a+c+z)*(X*B):=by
  calc
    _=x*(b*y)*b':=by group
    _=(x*S.liftK c)*(y*(b*b')):=by rw[hcross];group
    _=S.liftK c*((x*y)*(b*b')):=by rw[←(S.liftK_comm c x).eq];group
    _=S.liftK c*((S.liftK a*X)*(S.liftK z*B)):=by rw[hbase,hbit]
    _=S.liftK c*(S.liftK a*(X*S.liftK z)*B):=by group
    _=S.liftK (c+a+z)*(X*B):=by rw[←(S.liftK_comm z X).eq];simp[mul_assoc]
    _=_:=by rw[add_comm c a]
def qg0 (i:Fin d) (L:V d→+V s) (z:V s):V d→+V d→+V s where
  toFun x:=
    { toFun:=fun y=>x i•L y+(x i*y i)•z
      map_zero':=by simp
      map_add':=by intro a b;simp[map_add,smul_add,mul_add,add_smul];abel }
  map_zero':=by apply AddMonoidHom.ext;intro x;simp
  map_add':=by
    intro x y
    apply AddMonoidHom.ext
    intro v
    simp[add_mul,add_smul]
    abel
noncomputable def codeLinear (C:Collected S) (h:E→*Multiplicative (V s))
    (hc:∀ w,h (S.liftK w)=1):V d→+V s where
  toFun x:=(h (C.sec x)).toAdd
  map_zero':=by rw[C.sec_zero,map_one];rfl
  map_add' x y:=by
    have hm:=congrArg h (C.sec_mul x y)
    rw[map_mul,map_mul,hc,one_mul] at hm
    exact congrArg Multiplicative.toAdd hm.symm
noncomputable def adjoin (C:Collected S) (g:E) (i:Fin d):Collected S:=by
  let z:=Classical.choose (S.qdM g)
  have hz:S.liftK z=g*g:=Classical.choose_spec (S.qdM g)
  let h:=Classical.choose (S.qcn g)
  have hh:=Classical.choose_spec (S.qcn g)
  let L:=S.codeLinear C h hh.2
  exact
    { sec:=fun x=>C.sec x*v9 g (x i)
      bil:=C.bil+qg0 i L z
      sec_zero:=by simp[C.sec_zero,v9]
      sec_mul:=by
        intro x y
        exact S.qfH _ _ _ _ _ _ (C.bil x y) (x i•L y) ((x i*y i)•z)
          (C.sec_mul x y) (S.bit_cross g (C.sec y) (L y) (hh.1 _) (x i))
          (S.qii g z hz (x i) (y i)) |>.trans (by
            congr 2
            exact add_assoc _ _ _) }
end E1G.L1.CentralData
end
section
namespace E1G.L1.CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
def emptyCollected:Collected S where
  sec _:=1
  bil:=0
  sec_zero:=rfl
  sec_mul x y:=by change 1*1=S.liftK 0*1;simp
lemma qij (g:E) (i:Fin d) (hg:S.base g=bit i) (b:ZMod 2) :
    S.base (v9 g b)=Pi.single i b:=by
  rcases (show ∀ z:ZMod 2,z=0∨z=1 by decide) b with rfl|rfl <;>
    simp[v9,bit,hg]
lemma qhx (I:Finset (Fin d)) :
    ∃ C:Collected S,∀ x,S.base (C.sec x)=∑ i∈I,Pi.single i (x i):=by
  classical
  induction I using Finset.induction_on with
  | empty=>exact⟨S.emptyCollected,fun x=>by simp[emptyCollected]⟩
  | insert i I hi ih=>
    obtain⟨C,hC⟩:=ih
    obtain⟨g,hg⟩:=S.base_onto (bit i)
    refine ⟨S.adjoin C g i,?_⟩
    intro x
    change S.base (C.sec x*v9 g (x i))=_
    rw[S.base_mul,hC,S.qij g i hg,Finset.sum_insert hi,add_comm]
lemma vi :
    ∃ (σ:V d→E) (B:V d→+V d→+V s),
      (∀ x,S.base (σ x)=x)∧(∀ x y,σ x*σ y=S.liftK (B x y)*σ (x+y)):=by
  obtain⟨C,hC⟩:=S.qhx Finset.univ
  refine ⟨C.sec,C.bil,?_,C.sec_mul⟩
  intro x
  exact (hC x).trans (Finset.univ_sum_single x)
end E1G.L1.CentralData
end
section
namespace E1G.L1
open CategoryTheory
def sC (E:Type*) [Group E]:Subgroup E:=
  Subgroup.closure (Set.range fun x:E=>x*x)
end E1G.L1
end
section
namespace E1G.L1
private lemma qh6:frattini (Multiplicative (ZMod 2))=⊥:=by
  let _:Fact (Nat.card (Multiplicative (ZMod 2))).Prime:=⟨by
    change (Nat.card (ZMod 2)).Prime
    rw[Nat.card_zmod]
    decide⟩
  apply le_antisymm _ bot_le
  apply frattini_le_coatom
  refine ⟨bot_ne_top,?_⟩
  intro H h
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance squareCore_normal {E:Type*} [Group E]:(sC E).Normal:=by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  apply Subgroup.subset_closure
  exact⟨h*g*h⁻¹,by group⟩
lemma zD {E:Type*} [Group E] [Finite E]:frattini E≤ sC E:=by
  let K:=sC E
  let π:=QuotientGroup.mk' K
  have hq (x:E⧸K):x*x=1:=by
    obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective K x
    rw[← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
  have htwo:IsPGroup 2 (E⧸K):=fun x=>⟨1,by rw[pow_one,pow_two];exact hq x⟩
  obtain⟨n,hn⟩:=htwo.exists_card_eq
  obtain⟨e⟩:=ql hq hn
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  apply e.injective
  rw[map_one]
  have heval (i:Fin n) :
      ((e (π x)).toAdd i)=0:=by
    let f:Multiplicative (V n)→*Multiplicative (ZMod 2):=
      { toFun:=fun v=>Multiplicative.ofAdd (v.toAdd i)
        map_mul':=fun _ _=>rfl
        map_one':=rfl }
    have onto_f:Function.Surjective f:=fun v=>⟨Multiplicative.ofAdd (fun _=>v.toAdd),rfl⟩
    let ψ:=f.comp (e.toMonoidHom.comp π)
    have hφ:Function.Surjective ψ:=onto_f.comp (e.surjective.comp (QuotientGroup.mk'_surjective K))
    have hmem:=(frattini_le_comap_frattini_of_surjective hφ) hx
    change ψ x∈frattini (Multiplicative (ZMod 2)) at hmem
    rw[qh6] at hmem
    exact congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
  exact congrArg Multiplicative.ofAdd (funext heval)
end E1G.L1
end
section
namespace E1G.L1
lemma qcg {G:Type*} [Group G] [Finite G] {p m:ℕ} [Fact p.Prime]
    (hc:Nat.card G=p^m) (H:Subgroup G) (hH:IsCoatom H):H.index=p:=by
  let hp:=(Fact.out:p.Prime)
  have hg:IsPGroup p G:=IsPGroup.of_card hc
  obtain⟨h,hh⟩:=(hg.to_subgroup H).exists_card_eq
  have hlt:h< m:=by
    have ht:Nat.card H< Nat.card G:=lt_of_le_of_ne (H.card_le_card_group) (fun he=>hH.1 (H.eq_top_of_card_eq he))
    rw[hh,hc] at ht
    exact lt_of_not_ge (fun hi=>ht.not_ge (Nat.pow_le_pow_right hp.pos hi))
  obtain⟨J,hJ,hle⟩:=Sylow.exists_subgroup_card_pow_succ (G:=G)
    (hc▸pow_dvd_pow p (show h+1≤ m by omega)) hh
  have hne:H≠J:=by
    intro he
    rw[← he,hh] at hJ
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self h)).ne hJ
  have htop:=hH.2 J (lt_of_le_of_ne hle hne)
  have heq:=H.index_mul_card
  rw[htop,Subgroup.card_top] at hJ
  rw[hJ,hh,pow_succ,Nat.mul_comm (p^h) p] at heq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) heq
lemma qR {G:Type*} [Group G] [Finite G] {m:ℕ}
    (hc:Nat.card G=2^m) :
    Subgroup.closure (Set.range (fun z:G=>z*z))≤ frattini G:=by
  simp only[frattini,Order.radical,le_iInf_iff]
  intro H hH
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (qcg hc H hH) z
end E1G.L1
end
section
namespace E1G.L1
open CategoryTheory
lemma qG {G:Type*} [Group G] [Finite G] {m:ℕ}
    (h:Nat.card G=2^m):frattini G=sC G:=
  le_antisymm zD (qR h)
end E1G.L1
end
section
namespace BF
open Cocycle
variable {G : Type*} [Group G] (c : Cocycle G)
def z4:(qh G)→ₗ[Bit] (C₃ G⧸boundaries₃ G):=
  (qo c).comp (LinearMap.inl Bit _ _)
abbrev qdU:=LinearMap.ker (z4 c)
def w2:LinearMap.ker (qo c)→ₗ[Bit] Bit:=
  (LinearMap.snd Bit _ _).comp (LinearMap.ker (qo c)).subtype
noncomputable def vR:=Module.finrank Bit (LinearMap.range (w2 c))
lemma qgD:vR c≤1:=
  (Submodule.finrank_le (LinearMap.range (w2 c))).trans_eq (Module.finrank_self ..)
def qjA:qdU c ≃ₗ[Bit] (LinearMap.ker (w2 c)) where
  toFun a:=⟨⟨(a.val,0),a.property⟩,rfl⟩
  invFun p:=⟨p.val.val.1,by
    have hz:p.val.val.2=0:=p.property
    change qo c (p.val.val.1,0)=0
    rw[←hz];exact p.val.property⟩
  left_inv _:=rfl
  right_inv p:=by
    apply Subtype.ext;apply Subtype.ext
    exact Prod.ext rfl (show p.val.val.2=0 from p.property).symm
  map_add' _ _:=by rfl
  map_smul' _ _:=by rfl
lemma qdy [Finite G] :
    Module.finrank Bit (LinearMap.ker (qo c)) =
      Module.finrank Bit (qdU c)+vR c:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (w2 c)
  rw[←(qjA c).finrank_eq] at h
  exact h.symm.trans (Nat.add_comm ..)
lemma qiP [Finite G] (hi:vE c) :
    r₂ c.Twist+1=r₂ G+Module.finrank Bit (LinearMap.ker (qo c)):=by
  have h₁:=vX c.Twist
  have h₂:=vX G
  have h₃:=c.qdj
  have h₄:=ws c.Twist
  have h₅:=ws G
  rw[c.card_twist] at h₄
  rw[r₁_twist c hi] at h₁
  omega
lemma qaF [Finite G] (hi:vE c) :
    r₂ c.Twist+1=r₂ G+Module.finrank Bit (qdU c)+vR c∧
      Module.finrank Bit (LinearMap.range (qo c))+r₂ c.Twist=r₁ G+r₂ G:=by
  have h:=qiP c hi
  have h':=qcE c
  refine ⟨by rw[h,qdy,Nat.add_assoc],?_⟩
  change _=Module.finrank Bit (qh G)+r₂ G
  omega
lemma qcD [Finite G] (h:(zbit:c.Twist)∈frattini c.Twist):vE c:=by
  intro a
  let f:c.Twist→*Multiplicative Bit:={
    toFun:=fun x=>Multiplicative.ofAdd (a.val x)
    map_one':=by change a.val 1=0;simpa using a.property 1 1
    map_mul':=fun x y=>a.property x y }
  have hle:E1G.L1.sC c.Twist≤ f.ker:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    change a.val (x*x)=0
    rw[a.property,qr]
  exact hle (E1G.L1.zD h)
end BF
end
section
namespace BF
open Cocycle
variable {G H J : Type*} [Group G] [Group H] [Group J]
def pull₃Raw (f:H→*G):C₃ G→ₗ[Bit] C₃ H where
  toFun θ x y z:=θ (f x) (f y) (f z)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def pull₂Normal (f:H→*G):qav G→ₗ[Bit] qav H where
  toFun u:=⟨fun x y=>u.val (f x) (f y),⟨fun x=>by change u.val (f 1) (f x)=0;rw[map_one];exact u.property.1 _,fun y=>by change u.val (f y) (f 1)=0;rw[map_one];exact u.property.2 _⟩⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def inflate₃ (f:H→*G):(C₃ G⧸boundaries₃ G)→ₗ[Bit] (C₃ H⧸boundaries₃ H):=
  (boundaries₃ G).mapQ (boundaries₃ H) (pull₃Raw f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨pull₂Normal f u,?_⟩
    funext x y z
    change u.val (f y) (f z)+u.val (f (x*y)) (f z)+u.val (f x) (f (y*z))+u.val (f x) (f y)=_
    simp only[map_mul];rfl)
lemma inflate₃_comp (f:H→*G) (g:J→*H):inflate₃ (f.comp g)=(inflate₃ g).comp (inflate₃ f):=by
  apply LinearMap.ext
  intro θ
  induction θ using Submodule.Quotient.induction_on with
  | _ θ=>rfl
lemma vc (c:Cocycle G) :
    LinearMap.range (qo c)=LinearMap.ker (inflate₃ c.projTwist):=by
  ext v
  induction v using Submodule.Quotient.induction_on with
  | _ θ=>
    have iff₁:Submodule.Quotient.mk (p:=boundaries₃ G) θ∈LinearMap.ker (inflate₃ c.projTwist)↔c.inflBoundary θ:=by
      change Submodule.Quotient.mk (p:=boundaries₃ c.Twist) (pull₃Raw c.projTwist θ)=0↔_
      rw[Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro⟨F,h⟩
        exact⟨F.val,F.property,fun x y z=>congrFun (congrFun (congrFun h x) y) z⟩
      · rintro⟨F,hF,h⟩
        exact⟨⟨F,hF⟩,funext (fun x=>funext (fun y=>funext (fun z=>h x y z)))⟩
    rw[iff₁]
    apply Iff.symm
    by_cases hn:norm₃ θ
    · exact qfS c hn
    · apply iff_of_false
      · rintro⟨F,hF,he⟩
        have hF₁ (g:G×Bit):F (1,0) g=0:=hF.1 _
        have hF₂ (g:G×Bit):F g (1,0)=0:=hF.2 _
        apply hn
        refine ⟨fun x y=>?_,fun x y=>?_,fun x y=>?_⟩
        · have h:=(he unit (base x) (base y)).symm
          change θ 1 x y=c.de₂ F unit (base x) (base y) at h
          simpa [de₂,prod,unit,base,c.norm_left,hF₁,qr] using h
        · have h:=(he (base x) unit (base y)).symm
          change θ x 1 y=c.de₂ F (base x) unit (base y) at h
          simpa [de₂,prod,unit,base,c.norm_left,c.norm_right,hF₁,hF₂,qr] using h
        · have h:=(he (base x) (base y) unit).symm
          change θ x y 1=c.de₂ F (base x) (base y) unit at h
          simpa [de₂,prod,unit,base,c.norm_right,hF₂,qr] using h
      · rintro⟨p,hp⟩
        change Submodule.Quotient.mk (p:=boundaries₃ G) (qaz c p)=Submodule.Quotient.mk θ at hp
        obtain⟨u,hu⟩:=(Submodule.Quotient.eq (boundaries₃ G)).mp hp
        have htheta (x y z:G):θ x y z=d₂ u.val x y z+p.1.val x*c.val y z+p.2*c.bock x y z:=by
          have h:=congrFun (congrFun (congrFun hu x) y) z
          change d₂ u.val x y z=p.1.val x*c.val y z+p.2*c.bock x y z-θ x y z at h
          linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h
        have h1:p.1.val 1=0:=by simpa using p.1.property 1 1
        apply hn
        refine ⟨fun x y=>?_,fun x y=>?_,fun x y=>?_⟩ <;>
          rw[htheta] <;> simp[d₂,bock,c.norm_right,c.norm_left,h1,u.property.1,u.property.2,qr]
lemma qdA [Finite G] (c:Cocycle G) (hi:vE c) :
    Module.finrank Bit (LinearMap.ker (inflate₃ c.projTwist))+r₂ c.Twist=r₁ G+r₂ G:=by
  rw[←vc c]
  exact (qaF c hi).2
end BF
end
section
namespace BF
open Cocycle
variable {A : Type*} [CommGroup A]
def antisym₃ (θ:C₃ A) (x y z:A):Bit:=
  θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma antisym₃_boundary (u:C₂ A) (x y z:A):antisym₃ (d₂ u) x y z=0:=by
  simp only[antisym₃,d₂,mul_comm y x,mul_comm z x,mul_comm z y]
  ring_nf <;> simp[show (2:Bit)=0 by decide]
def qbY {I:Type*} (e:I→A):(C₃ A⧸boundaries₃ A)→ₗ[Bit] (I→I→I→Bit):=
  (boundaries₃ A).liftQ ({
    toFun:=fun θ i j k=>antisym₃ θ (e i) (e j) (e k)
    map_add':=by intro θ σ;funext i j k;dsimp[antisym₃];abel
    map_smul':=by intro r θ;funext i j k;dsimp[antisym₃];ring
    }:C₃ A→ₗ[Bit] (I→I→I→Bit)) (by
    rintro _ ⟨u,rfl⟩
    funext i j k
    exact antisym₃_boundary u.val _ _ _)
def qdT {X:Type*} (chi:C₁ X) (u:C₂ X) (x y z:X):Bit:=chi x*u y z
def qa0 {I:Type*} (chi:I→Bit) (B:I→I→Bit) (i j k:I):Bit:=
  chi i*B j k+chi j*B i k+chi k*B i j
def antisym₂ {X:Type*} (u:C₂ X) (x y:X):=u x y+u y x
lemma qfi {I:Type*} (e:I→A) (chi:C₁ A) (u:C₂ A) :
    qbY e ((boundaries₃ A).mkQ (qdT chi u)) =
      qa0 (fun i=>chi (e i)) (fun i j=> antisym₂ u (e i) (e j)):=by
  funext i j k
  change antisym₃ (qdT chi u) (e i) (e j) (e k)=_
  dsimp[antisym₃,antisym₂,qdT,qa0]
  ring
variable {Y : Type*} [Group Y]
end BF
end
section
namespace BF
variable {E G : Type*} [Group E] [Group G]
lemma qa9 (F:E→*G) (onto:Function.Surjective F)
    (central:F.ker≤ Subgroup.center E) (hcard:Nat.card F.ker=2) :
    ∃ c:Cocycle G,∃ e:E≃*c.Twist,∀ x,c.projTwist (e x)=F x:=by
  classical
  let i:Multiplicative Bit≃*F.ker:=mulEquivOfPrimeCardEq
    (by change Nat.card (ZMod 2)=2;simp) hcard
  let k (b:Bit):E:=i (.ofAdd b)
  have k0:k 0=1:=congrArg Subtype.val i.map_one
  have kadd (b d:Bit):k (b+d)=k b*k d:=congrArg Subtype.val (i.map_mul (.ofAdd b) (.ofAdd d))
  have ki:Function.Injective k:=fun _ _ e=>congrArg Multiplicative.toAdd (i.injective (Subtype.ext e))
  have kc (x:E) (b:Bit):x*k b=k b*x:=Subgroup.mem_center_iff.mp (central (i (.ofAdd b)).property) x
  let s (x:G):E:=if x=1 then 1 else (onto x).choose
  have h1:s 1=1:=if_pos rfl
  have hs (x:G):F (s x)=x:=by
    by_cases hx:x=1
    · subst x;rw[h1,F.map_one]
    · simpa [s,hx] using (onto x).choose_spec
  let X (x:G) (b:Bit):=k b*s x
  have xp (x:G) (b:Bit):F (X x b)=x:=by
    change F (k b*s x)=x
    rw[F.map_mul,(show F (k b)=1 from (i (.ofAdd b)).property),hs,one_mul]
  have xi (x:G):Function.Injective (X x):=fun _ _ e=>ki (mul_right_cancel e)
  have xs (u:E):∃ b,X (F u) b=u:=by
    let n:F.ker:=⟨u*(s (F u))⁻¹,by change F (_*_)=1;rw[F.map_mul,F.map_inv,hs,mul_inv_cancel]⟩
    refine ⟨(i.symm n).toAdd,?_⟩
    change (i (i.symm n):E)*s (F u)=u
    rw[i.apply_symm_apply]
    exact inv_mul_cancel_right u _
  have prod (x y:G):∃ b,X (x*y) b=s x*s y:=by
    obtain⟨b,hb⟩:=xs (s x*s y)
    rw[F.map_mul,hs,hs] at hb
    exact⟨b,hb⟩
  let f (x y:G):=(prod x y).choose
  have spec (x y:G):X (x*y) (f x y)=s x*s y:=(prod x y).choose_spec
  have xl (x y:G) (b d:Bit):X x b*X y d=X (x*y) (b+d+f x y):=by
    change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
    rw[kadd,kadd,mul_assoc (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,spec]
    rw[mul_assoc (k b) (s x),←mul_assoc (s x),kc,mul_assoc,mul_assoc]
  have xzero (x:G):X x 0=s x:=by change k 0*s x=_;rw[k0,one_mul]
  let c:Cocycle G:={
    val:=f
    norm_left:=fun x=>xi x (by simpa only [one_mul,h1,xzero] using (spec 1 x))
    norm_right:=fun x=>xi x (by simpa only [mul_one,h1,xzero] using (spec x 1))
    condition:=fun x y z=>by
      have eq:=mul_assoc (X x 0) (X y 0) (X z 0)
      simp only[xl,zero_add,add_zero,mul_assoc] at eq
      have hf:=xi _ eq
      dsimp only[d₂]
      linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) hf
  }
  let phi:c.Twist→*E:={
    toFun:=fun z=>X z.1 z.2
    map_one':=(xzero 1).trans h1
    map_mul':=fun x y=>(xl _ _ _ _).symm
  }
  have hphi:Function.Bijective phi:=by
    constructor
    · rintro⟨x,b⟩ ⟨y,d⟩ h
      change X x b=X y d at h
      have he:=(xp x b).symm.trans ((congrArg F h).trans (xp y d))
      subst y
      exact Prod.ext rfl (xi x h)
    · intro u
      obtain⟨b,hb⟩:=xs u
      exact⟨((F u,b):G×Bit),hb⟩
  let e:=MulEquiv.ofBijective phi hphi
  refine ⟨c,e.symm,fun x=>?_⟩
  obtain⟨u,rfl⟩:=e.surjective x
  rw[e.symm_apply_apply]
  exact (xp u.1 u.2).symm
end BF
end
section
namespace BF
open Cocycle
variable {E G H : Type*} [Group E] [Group G] [Group H]
def qw (f:E→*G):qh G→ₗ[Bit] qh E where
  toFun a:=⟨fun x=>a.val (f x),fun x y=>by
    change a.val (f (x*y))=a.val (f x)+a.val (f y)
    rw[map_mul,a.property]⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def vF (f:E→*G):cycles₂ G→ₗ[Bit] cycles₂ E where
  toFun u:=⟨pull₂Normal f u.val,by
    funext x y z
    have h:=congrFun (congrFun (congrFun u.property (f x)) (f y)) (f z)
    change d₂ u.val.val (f x) (f y) (f z)=0 at h
    change u.val.val (f y) (f z)+u.val.val (f (x*y)) (f z)+u.val.val (f x) (f (y*z))+u.val.val (f x) (f y)=0
    simpa only [map_mul,d₂] using h⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def qc4 (i:E≃*G):qh G ≃ₗ[Bit] qh E:=
  LinearEquiv.ofLinear (qw i.toMonoidHom) (qw i.symm.toMonoidHom)
    (by ext a x;change a.val (i.symm (i x))=a.val x;rw[i.symm_apply_apply])
    (by ext a x;change a.val (i (i.symm x))=a.val x;rw[i.apply_symm_apply])
def qiE (i:E≃*G):cycles₂ G ≃ₗ[Bit] cycles₂ E:=
  LinearEquiv.ofLinear (vF i.toMonoidHom) (vF i.symm.toMonoidHom)
    (by apply LinearMap.ext;intro a;apply Subtype.ext;apply Subtype.ext;funext x y
        change a.val.val (i.symm (i x)) (i.symm (i y))=a.val.val x y
        rw[i.symm_apply_apply,i.symm_apply_apply])
    (by apply LinearMap.ext;intro a;apply Subtype.ext;apply Subtype.ext;funext x y
        change a.val.val (i (i.symm x)) (i (i.symm y))=a.val.val x y
        rw[i.apply_symm_apply,i.apply_symm_apply])
lemma r₁_equiv (i:E≃*G):r₁ E=r₁ G:=(qc4 i).finrank_eq.symm
lemma r₂_equiv [Finite E] [Finite G] (i:E≃*G):r₂ E=r₂ G:=by
  have h₁:=vX E
  have h₂:=vX G
  have h₃:=ws E
  have h₄:=ws G
  rw[Nat.card_congr i.toEquiv] at h₃
  rw[r₁_equiv i,←(qiE i).finrank_eq] at h₁
  omega
lemma inflate₃_iso_inj (i:E≃*G):Function.Injective (inflate₃ i.toMonoidHom):=by
  have inv:Function.LeftInverse (inflate₃ i.symm.toMonoidHom) (inflate₃ i.toMonoidHom):=by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x=>
      apply congrArg (Submodule.Quotient.mk (p:=boundaries₃ G))
      funext a b c
      change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
      rw[i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
  exact inv.injective
lemma qe3 [Finite E] [Finite G] (f:E→*G) (hf:Function.Surjective f)
    (central:f.ker≤ Subgroup.center E) (hc:Nat.card f.ker=2) (hΦ:f.ker≤ frattini E) :
    Module.finrank Bit (LinearMap.ker (inflate₃ f))+r₂ E=r₁ G+r₂ G∧r₁ E=r₁ G:=by
  obtain⟨c,⟨i,hi⟩⟩:=qa9 f hf central hc
  have heq:c.projTwist.comp i.toMonoidHom=f:=MonoidHom.ext hi
  have hbit:(zbit:c.Twist)∈frattini c.Twist:=by
    obtain⟨u,hu⟩:=i.surjective (zbit:c.Twist)
    have hker:u∈f.ker:=by
      rw[MonoidHom.mem_ker,←hi u,hu];rfl
    have hmem:i u∈frattini c.Twist:=frattini_le_comap_frattini_of_surjective (φ:=i.toMonoidHom) i.surjective (hΦ hker)
    rwa [hu] at hmem
  have hz:=qcD c hbit
  refine ⟨?_,(r₁_equiv i).trans (r₁_twist c hz)⟩
  rw[r₂_equiv i,←heq,inflate₃_comp,LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr (inflate₃_iso_inj i),Submodule.comap_bot]
  exact qdA c hz
end BF
end
section
namespace BF
open Cocycle
variable {E G : Type*} [Group E] [Group G]
def inflate₂ (f:E→*G):H₂ G→ₗ[Bit] H₂ E:=
  (LinearMap.range (qm G)).mapQ (LinearMap.range (qm E)) (vF f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨⟨fun x=>u.val (f x),by change u.val (f 1)=0;rw[map_one];exact u.property⟩,?_⟩
    apply Subtype.ext;apply Subtype.ext
    funext x y
    change u.val (f y)+u.val (f (x*y))+u.val (f x)=u.val (f y)+u.val (f x*f y)+u.val (f x)
    rw[map_mul])
def qjx (a:qh G):cycles₂ G→ₗ[Bit] C₃ G where
  toFun u:=qdT a.val u.val.val
  map_add' u v:=by funext x y z;change a.val x*(u.val.val y z+v.val.val y z)=_;rw[mul_add];rfl
  map_smul' k u:=by funext x y z;change a.val x*(k*u.val.val y z)=k*(a.val x*u.val.val y z);ring
def qN (a:qh G):H₂ G→ₗ[Bit] (C₃ G⧸boundaries₃ G):=
  (LinearMap.range (qm G)).mapQ (boundaries₃ G) (qjx a) (by
    rintro _ ⟨t,rfl⟩
    have ha:a.val 1=0:=by simpa using a.property 1 1
    have ht:t.val 1=0:=t.property
    let u (x y:G):Bit:=a.val x*t.val y
    refine ⟨⟨u,⟨fun x=>by simp[u,ha],fun x=>by simp[u,ht]⟩⟩,?_⟩
    funext x y z
    change d₂ u x y z=a.val x*(t.val z+t.val (y*z)+t.val y)
    dsimp[d₂,u]
    rw[a.property]
    ring_nf <;> simp[show (2:Bit)=0 by decide])
lemma qa2 (f:E→*G) (a:qh G) (v:H₂ G) :
    inflate₃ f (qN a v)=qN (qw f a) (inflate₂ f v):=by
  induction v using Submodule.Quotient.induction_on with
  | _ u=>rfl
lemma z7 (c:Cocycle G) (a:qh G) :
    qN a (Submodule.Quotient.mk (⟨⟨c.val,⟨c.norm_left,c.norm_right⟩⟩,
      funext fun x=>funext fun y=>funext fun z=>c.condition x y z⟩:cycles₂ G))=z4 c a:=by
  apply congrArg (Submodule.Quotient.mk (p:=boundaries₃ G))
  funext x y z
  change a.val x*c.val y z=a.val x*c.val y z+0*_
  simp
end BF
end
section
namespace BF
open Cocycle
variable {G : Type*} [Group G] (c : Cocycle G)
def qT:H₂ G:=Submodule.Quotient.mk (⟨⟨c.val,⟨c.norm_left,c.norm_right⟩⟩,
      funext fun x=>funext fun y=>funext fun z=>c.condition x y z⟩:cycles₂ G)
lemma qcC (h:qT c≠0):vE c:=by
  intro a
  by_contra hn
  have ha:a.val zbit=1:=(zt _).resolve_left hn
  have hh (x:G) (i:Bit):a.val ((x,i):G×Bit)=a.val (base x)+i:=by
    rcases zt i with rfl|rfl
    · simp[base]
    · have hp:c.prod (base x) zbit=(x,1):=by simp[prod,zbit,base,c.norm_right]
      have hh:=a.property (base x) zbit
      change a.val (c.prod (base x) zbit)=_ at hh
      rwa [hp,ha] at hh
  apply h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let t:q9 G:=⟨fun x=>a.val (base x),by
    change a.val (1:c.Twist)=0
    simpa using a.property 1 1⟩
  refine ⟨t,?_⟩
  apply Subtype.ext;apply Subtype.ext;funext x y
  have he:=a.property (base x) (base y)
  change a.val (c.prod (base x) (base y))=a.val (base x)+a.val (base y) at he
  change a.val ((x*y,0+0+c.val x y):G×Bit)=a.val (base x)+a.val (base y) at he
  rw[zero_add,zero_add,hh] at he
  change a.val (base y)+a.val (base (x*y))+a.val (base x)=c.val x y
  linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) he
def wG:C₃ G⧸boundaries₃ G:=(boundaries₃ G).mkQ c.bock
lemma qaH (a:qh G) (e:Bit) :
    qo c (a,e)=z4 c a+e•wG c:=by
  change (boundaries₃ G).mkQ _=(boundaries₃ G).mkQ _+e•(boundaries₃ G).mkQ _
  rw[←map_smul,←map_add]
  congr 1
  funext x y z
  change a.val x*c.val y z+e*c.bock x y z=(a.val x*c.val y z+0*c.bock x y z)+e*c.bock x y z
  simp
lemma qfj :
    vR c=1↔wG c∈LinearMap.range (z4 c):=by
  have htop:LinearMap.range (w2 c)=⊤↔(1:Bit)∈LinearMap.range (w2 c):=by
    constructor
    · intro h;rw[h];trivial
    · intro h;apply top_unique;intro x _
      rcases zt x with rfl|rfl
      · exact Submodule.zero_mem _
      · exact h
  have heps:vR c=1↔LinearMap.range (w2 c)=⊤:=by
    constructor
    · intro h;exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_self ..).symm)
    · intro h;rw[vR,h,finrank_top,Module.finrank_self]
  rw[heps,htop]
  constructor
  · rintro⟨p,hp⟩
    have he:p.val.2=1:=hp
    refine ⟨p.val.1,?_⟩
    have hz:qo c (p.val.1,p.val.2)=0:=p.property
    rw[qaH,he,one_smul] at hz
    have hs:wG c+wG c=0:=by rw[←two_smul Bit,show (2:Bit)=0 by decide,zero_smul]
    exact add_right_cancel (hz.trans hs.symm)
  · rintro⟨a,ha⟩
    refine ⟨⟨(a,1),?_⟩,rfl⟩
    change qo c (a,1)=0
    rw[qaH,one_smul,ha,←two_smul Bit,show (2:Bit)=0 by decide,zero_smul]
end BF
end
section
namespace BF
open Cocycle
variable {G : Type*} [Group G]
def Cocycle.asCycle (c:Cocycle G):cycles₂ G:=
  ⟨⟨c.val,c.norm_left,c.norm_right⟩,by funext x y z;exact c.condition x y z⟩
def z9 (z:cycles₂ G):Cocycle G:=
  ⟨z.val.val,z.val.property.1,z.val.property.2,
    fun x y w=>congrFun (congrFun (congrFun z.property x) y) w⟩
def qiD (c h:Cocycle G) (t:G→Bit)
    (eq:∀ x y,t y+t (x*y)+t x=c.val x y - h.val x y):c.Twist≃*h.Twist where
  toFun x:=(x.1,x.2+t x.1)
  invFun x:=(x.1,x.2+t x.1)
  left_inv x:=Prod.ext rfl (by change x.2+t x.1+t x.1=x.2;rw[add_assoc,qr,add_zero])
  right_inv x:=Prod.ext rfl (by change x.2+t x.1+t x.1=x.2;rw[add_assoc,qr,add_zero])
  map_mul' x y:=by
    change ((x.1*y.1,x.2+y.2+c.val x.1 y.1+t (x.1*y.1)):G×Bit) =
      (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.val x.1 y.1)
    congr 1
    linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) -(eq x.1 y.1)
noncomputable def qF (x:H₂ G):Cocycle G:=
  z9 ((Submodule.Quotient.mk_surjective (LinearMap.range (qm G))) x).choose
lemma qaJ (c:Cocycle G) :
    ∃ x:H₂ G,∃ e:c.Twist≃*(qF x).Twist,
      ∀ g:c.Twist,(qF x).projTwist (e g)=c.projTwist g:=by
  let x:H₂ G:=Submodule.Quotient.mk c.asCycle
  let a:=((Submodule.Quotient.mk_surjective (LinearMap.range (qm G))) x).choose
  have h:(Submodule.Quotient.mk c.asCycle:H₂ G)=Submodule.Quotient.mk a:=
    ((Submodule.Quotient.mk_surjective (LinearMap.range (qm G))) x).choose_spec.symm
  obtain⟨t,ht⟩:=(Submodule.Quotient.eq _).mp h
  have eq (y z:G):t.val z+t.val (y*z)+t.val y=c.val y z - (qF x).val y z:=
    congrArg (fun j:cycles₂ G=>j.val.val y z) ht
  exact⟨x,qiD c (qF x) t.val eq,fun _=>rfl⟩
end BF
end
section
namespace BF
open Cocycle
variable {G E : Type*} [Group G] [Group E]
private lemma qhD :
    ∀ a b c d A B C D:Bit,a+b+c+d=0→A+B+C+D=0→
    a*A+b*B+c*C+d*D =
      (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c+(D*B+A*C)):=by decide
private def z1 (u v w:Bit):=w+u*v+u*w+v*w
private lemma qgw :
    ∀ x y z xy yz xyz:Bit,
      z1 y z yz+z1 xy z xyz+z1 x yz xyz+z1 x y xy =
      (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x):=by decide
private lemma qfr (u:Bit):z1 0 u u=0∧z1 u 0 u=0:=
  (show ∀u:Bit,z1 0 u u=0∧z1 u 0 u=0 by decide) u
private def qiN (G:Type*) [Group G]:cycles₂ G→ₗ[Bit] (C₃ G⧸boundaries₃ G) where
  toFun u:=wG (z9 u)
  map_add' u v:=by
    change Submodule.Quotient.mk _=Submodule.Quotient.mk _+Submodule.Quotient.mk _
    rw[←Submodule.Quotient.mk_add]
    apply (Submodule.Quotient.eq _).mpr
    let F (x y:G):=u.val.val x y*v.val.val x y
    refine ⟨⟨F,⟨fun y=>by simp[F,u.val.property.1],fun x=>by simp[F,u.val.property.2]⟩⟩,?_⟩
    funext x y z
    have hu:=(z9 u).condition x y z
    have hv:=(z9 v).condition x y z
    exact qhD _ _ _ _ _ _ _ _ hu hv
  map_smul' k u:=by
    change wG (z9 (k•u))=k•wG (z9 u)
    rcases zt k with rfl|rfl
    · rw[zero_smul,zero_smul]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact⟨0,by funext x y z;change (0:Bit)=0*0+0*0;simp⟩
    · rw[one_smul,one_smul]
def qjk (G:Type*) [Group G]:H₂ G→ₗ[Bit] (C₃ G⧸boundaries₃ G):=
  (LinearMap.range (qm G)).liftQ (qiN G) (by
    rintro _ ⟨t,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let F (x y:G):=z1 (t.val x) (t.val y) (t.val (x*y))
    have h0:t.val 1=0:=t.property
    refine ⟨⟨F,⟨fun y=>by simpa only [F,h0,one_mul] using (qfr (t.val y)).1,
      fun x=>by simpa only [F,h0,mul_one] using (qfr (t.val x)).2⟩⟩,?_⟩
    funext x y z
    change z1 _ _ _+z1 _ _ (t.val ((x*y)*z)) +
      z1 _ _ _ +z1 _ _ _ =
      (t.val y+t.val (x*y)+t.val x)*(t.val z+t.val ((x*y)*z)+t.val (x*y))+
      (t.val z+t.val (y*z)+t.val y)*(t.val (y*z)+t.val (x*(y*z))+t.val x)
    rw[mul_assoc]
    exact qgw ..)
lemma qbF (c:Cocycle G):qjk G (qT c)=wG c:=rfl
end BF
end
section
namespace BF.Elementary
open E1G.L1
open BF
abbrev Vectors (d:ℕ):=Multiplicative (Fin d→Bit)
abbrev qeX (d:ℕ):=Slot d→Bit
def vk {d:ℕ} (u:qeX d):P d 1:=fun l _=>u l
def qjz {d:ℕ} (B:V d→+V d→+V 1):cycles₂ (Vectors d):=
  ⟨⟨fun x y=>B x.toAdd y.toAdd 0,
    fun y=>by change B 0 y.toAdd 0=0;simp,
    fun x=>by change B x.toAdd 0 0=0;simp⟩,by
    funext x y z
    change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
      B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
    simp only[map_add,AddMonoidHom.add_apply,Pi.add_apply]
    ring_nf <;> simp[show (2:Bit)=0 by decide]⟩
def wz (d:ℕ):qeX d→ₗ[Bit] cycles₂ (Vectors d) where
  toFun u:=qjz (form (vk u))
  map_add' u v:=by
    apply Subtype.ext;apply Subtype.ext;funext x y
    change form (vk u+vk v) x.toAdd y.toAdd 0=_
    rw[qgb];rfl
  map_smul' a u:=by
    rcases zt a with rfl|rfl
    · simp only[zero_smul,map_zero]
      apply Subtype.ext;apply Subtype.ext;funext x y
      change form (0: P d 1) x.toAdd y.toAdd 0=0
      simp[form]
    · simp
def qbq (d:ℕ):qeX d→ₗ[Bit] H₂ (Vectors d):=
  (LinearMap.range (qm (Vectors d))).mkQ.comp (wz d)
lemma qhz (d:ℕ):Function.Injective (qbq d):=by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro u hu
  obtain⟨g,hg⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show qbq d u=0 from hu)
  let C (x y:V d):Bit:=form (vk u) x y 0
  have eq (x y:V d):g.val (.ofAdd y)+g.val (.ofAdd (x+y))+g.val (.ofAdd x)=C x y:=
    congrArg (fun z:cycles₂ (Vectors d)=>z.val.val (.ofAdd x) (.ofAdd y)) hg
  have sym (x y:V d):C x y=C y x:=by
    rw[←eq,←eq y x,add_comm y x]
    abel
  have diag (x:V d):C x x=0:=by
    rw[←eq,zl]
    rw[show g.val (.ofAdd 0)=0 from g.property,add_zero,qr]
  change u=0
  funext l
  rcases l with p|i
  · let k:=(Sum.inl p:Slot d)
    have hlt:col k< row k:=p.2.isLt
    calc
      u (.inl p)=C (bit (row k)) (bit (col k)):=(congrFun (zd (vk u) k) 0).symm
      _=C (bit (col k)) (bit (row k)):=sym _ _
      _=0:=congrFun (vH (vk u) _ _ hlt) 0
  · exact (congrFun (zd (vk u) (.inr i)) 0).symm.trans (diag (bit i))
end BF.Elementary
end
section
namespace BF.Elementary
open E1G.L1
open BF Cocycle
private def qhd {d:ℕ} (c:Cocycle (Vectors d)):Multiplicative (V 1)→*c.Twist where
  toFun w:=(1,w.toAdd 0)
  map_one':=rfl
  map_mul' u v:=by
    change ((1:Vectors d),u.toAdd 0+v.toAdd 0)=c.prod (1,u.toAdd 0) (1,v.toAdd 0)
    simp[prod,c.norm_left]
private def data {d:ℕ} (c:Cocycle (Vectors d)):CentralData c.Twist d 1 where
  incl:=qhd c
  proj:=c.projTwist
  incl_inj:=by
    intro w z h
    have eq:w.toAdd 0=z.toAdd 0:=congrArg Prod.snd h
    apply Multiplicative.toAdd.injective;funext j
    exact (Subsingleton.elim j (0:Fin 1))▸eq
  proj_onto:=c.z3
  exact_ker:=by
    ext z
    constructor
    · intro h
      refine ⟨.ofAdd (fun _=>z.2),?_⟩
      exact Prod.ext (show 1=z.1 from h.symm) rfl
    · rintro⟨w,rfl⟩;rfl
  central w x:=(Subgroup.mem_center_iff.mp (c.wq (show qhd c w∈c.projTwist.ker from rfl)) x).symm
private lemma qfV {d:ℕ} (c:Cocycle (Vectors d)) :
    ∃ (B:V d→+V d→+V 1) (u:C₁ (Vectors d)),u 1=0∧
      ∀ x y:Vectors d,u x+u y+c.val x y=B x.toAdd y.toAdd 0+u (x*y):=by
  obtain⟨σ,B,hπ,hm⟩:=(data c).vi
  refine ⟨B,fun x=>(σ x.toAdd).2,congrArg Prod.snd (CentralData.qet (data c) σ B hm),?_⟩
  intro x y
  have h:=congrArg Prod.snd (hm x.toAdd y.toAdd)
  have hx (a:Vectors d):(σ a.toAdd).1=a:=congrArg Multiplicative.ofAdd (hπ a.toAdd)
  change (σ x.toAdd).2+(σ y.toAdd).2+c.val (σ x.toAdd).1 (σ y.toAdd).1 =
    B x.toAdd y.toAdd 0+(σ (x.toAdd+y.toAdd)).2+c.val 1 (σ (x.toAdd+y.toAdd)).1 at h
  rw[hx,hx,c.norm_left,add_zero] at h
  exact h
lemma qdQ (d:ℕ):Function.Surjective (qbq d):=by
  intro z
  obtain⟨b,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (qm (Vectors d))) z
  let c:=z9 b
  obtain⟨B,u,hu,he⟩:=qfV c
  let U:=form (zv B)
  let T:=zy B+zv B
  let t:qeX d:=fun l=>T l 0
  have het:vk t=T:=by
    funext l i
    exact congrArg (T l) (Subsingleton.elim (0:Fin 1) i)
  refine ⟨t,(Submodule.Quotient.eq _).mpr ?_⟩
  let f:q9 (Vectors d):=⟨fun x=>u x+U x.toAdd x.toAdd 0,by
    change u 1+U 0 0 0=0;rw[hu,U.map_zero];rfl⟩
  refine ⟨f,Subtype.ext (Subtype.ext (funext (fun x=>funext (fun y=>?_))))⟩
  have split:=congrArg (fun Z:V d→+V d→+V 1=>Z x.toAdd y.toAdd 0) (qer B)
  change B x.toAdd y.toAdd 0=form (zy B) x.toAdd y.toAdd 0+U y.toAdd x.toAdd 0 at split
  have h:=he x y
  change (u y+U y.toAdd y.toAdd 0)+(u (x*y)+U (x.toAdd+y.toAdd) (x.toAdd+y.toAdd) 0)+
    (u x+U x.toAdd x.toAdd 0)=form (vk t) x.toAdd y.toAdd 0 - c.val x y
  rw[het,show form T=form (zy B)+U from qgb ..]
  simp only[map_add,AddMonoidHom.add_apply,Pi.add_apply]
  linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h+split
noncomputable def coordinateEquiv (d:ℕ):qeX d ≃ₗ[Bit] H₂ (Vectors d):=
  LinearEquiv.ofBijective (qbq d) ⟨qhz d,qdQ d⟩
end BF.Elementary
end
section
namespace BF.Elementary
open E1G.L1
lemma elementary_r₂ (d:ℕ):r₂ (Vectors d)=d*(d-1)/2+d:=by
  classical
  change Module.finrank Bit (H₂ (Vectors d))=_
  rw[←(coordinateEquiv d).finrank_eq]
  change Module.finrank Bit (Slot d→Bit)=_
  rw[Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card]
  simp only[Slot,Nat.card_sum,E1G.F1.zz,Nat.card_fin]
end BF.Elementary
end
section
namespace BF.Elementary
open E1G.L1
def characterDual (d:ℕ):qh (Vectors d) ≃ₗ[Bit] Module.Dual Bit (V d) where
  toFun a:=
    let h:V d→+Bit:={
      toFun:=fun x=>a.val (.ofAdd x)
      map_zero':=by have h:=a.property 1 1;change a.val 1=0;simpa using h
      map_add' x y:=a.property (.ofAdd x) (.ofAdd y)
    }
    h.toZModLinearMap 2
  invFun f:=⟨fun x=>f x.toAdd,fun x y=>f.map_add x.toAdd y.toAdd⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma qem {d r:ℕ} (a:Fin r→qh (Vectors d)) (h:LinearIndependent Bit a) :
    ∃ (χ:Module.Basis (Fin d) Bit (qh (Vectors d))) (e:Fin d→Vectors d)
      (idx:Fin r ↪ Fin d),(∀ i,χ (idx i)=a i)∧
        ∀ i j,(χ i).val (e j)=if i=j then 1 else 0:=by
  classical
  let J:=h.linearIndepOn_id.extend (Set.subset_univ (Set.range a))
  let B:Module.Basis J Bit (qh (Vectors d)):=Module.Basis.extend h.linearIndepOn_id
  let _:Fintype J:=Fintype.ofFinite _
  let H:=characterDual d
  have hd:Fintype.card J=d:=by
    rw[← Module.finrank_eq_card_basis B,H.finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
  let j:=Fintype.equivFinOfCardEq hd
  let χ:=B.reindex j
  let D:=χ.map H
  let e (i:Fin d):Vectors d:=.ofAdd ((Module.evalEquiv Bit (V d)).symm (D.dualBasis i))
  let old (i:Fin r):J:=⟨a i,h.linearIndepOn_id.subset_extend _ ⟨i,rfl⟩⟩
  let embed:Fin r ↪ Fin d:=⟨j ∘ old,j.injective.comp (fun _ _ h'=>h.injective (congrArg Subtype.val h'))⟩
  refine ⟨χ,e,embed,fun i=>?_,fun i k=>?_⟩
  · change B.reindex j (j (old i))=a i
    rw[Module.Basis.reindex_apply,j.symm_apply_apply]
    exact Module.Basis.extend_apply_self h.linearIndepOn_id _
  · change D i ((Module.evalEquiv Bit (V d)).symm (D.dualBasis k))=_
    rw[Module.apply_evalEquiv_symm_apply,D.dualBasis_apply_self]
end BF.Elementary
end
section
namespace BF.Elementary
open E1G.L1
lemma vu {d r:ℕ} (a:Fin r→qh (Vectors d))
    (h:LinearIndependent Bit a) :
    ∃ (φ:Vectors d≃*Vectors d) (idx:Fin r ↪ Fin d),
      ∀ i (x:Vectors d),(a i).val (φ x)=x.toAdd (idx i):=by
  classical
  obtain⟨χ,_,idx,ha,_⟩:=qem a h
  let D:=χ.map (characterDual d)
  let L:=(Module.evalEquiv Bit (V d)).trans D.dualBasis.equivFun
  let φ:=L.symm.toAddEquiv.toMultiplicative
  refine ⟨φ,idx,fun i x=>?_⟩
  rw[←ha i]
  change D (idx i) (L.symm x.toAdd)=_
  have he:=congrFun (L.apply_symm_apply x.toAdd) (idx i)
  simpa only [L,LinearEquiv.trans_apply,Module.Basis.dualBasis_equivFun,
    Module.evalEquiv_apply,Module.Dual.eval_apply] using he
end BF.Elementary
end
section
namespace O1
open scoped BigOperators Matrix
abbrev K:=ZMod 2
abbrev V (d:ℕ):=Fin d→K
abbrev Q (d s:ℕ):=QuadraticMap K (V d) (V s)
abbrev L (d:ℕ):=V d ≃ₗ[K] V d
def qD {d:ℕ} (i:Fin d):V d:=Pi.single i 1
private lemma qjB {d:ℕ} (w:V d):w+w=0:=by
  funext i
  have h:∀ z:K,z+z=0:=by decide
  exact h (w i)
private lemma vN {d s:ℕ} {f g:V d→V s} (hz:f 0=g 0)
    (hadd:∀ x y,f x=g x→f y=g y→f (x+y)=g (x+y))
    (hb:∀ i,f (qD i)=g (qD i)) (x:V d):f x=g x:=by
  induction x using Pi.single_induction with
  | zero=>exact hz
  | add a b ha hb'=>exact hadd a b ha hb'
  | single i x=>
    have h:∀ b:K,b=0∨b=1:=by decide
    rcases h x with rfl|rfl
    · simpa only [Pi.single_zero] using hz
    · exact hb i
abbrev qjN (d:ℕ):=Fin d⊕((i:Fin d)×Fin i.val)
def qhy {d s:ℕ} (q:Q d s):qjN d→V s:=
  Sum.elim (fun i=>q (qD i))
    (fun z=>QuadraticMap.polar q (qD z.1) (qD ⟨z.2.val,z.2.isLt.trans z.1.isLt⟩))
lemma wf {d s:ℕ}:Function.Injective (@qhy d s):=by
  intro q r he
  have hd (i:Fin d):q (qD i)=r (qD i):=congrFun he (.inl i)
  have lower (i j:Fin d) (h:j< i):QuadraticMap.polar q (qD i) (qD j) =
      QuadraticMap.polar r (qD i) (qD j):=congrFun he (.inr ⟨i,⟨j.val,h⟩⟩)
  have entries (i j:Fin d):QuadraticMap.polar q (qD i) (qD j) =
      QuadraticMap.polar r (qD i) (qD j):=by
    rcases lt_trichotomy i j with h|rfl|h
    · rw[QuadraticMap.polar_comm q,QuadraticMap.polar_comm r]
      exact lower j i h
    · simp only[QuadraticMap.polar_self,two_nsmul,qjB]
    · exact lower i j h
  have eq2 (x y:V d):QuadraticMap.polar q x y=QuadraticMap.polar r x y:=by
    apply vN _ _ _ x
    · simp
    · intro u v hu hv
      simp only[QuadraticMap.polar_add_left,hu,hv]
    · intro i
      apply vN _ _ (entries i) y
      · simp
      · intro u v hu hv
        simp only[QuadraticMap.polar_add_right,hu,hv]
  apply QuadraticMap.ext
  intro x
  apply vN _ _ hd x
  · simp
  · intro u v hu hv
    rw[QuadraticMap.map_add q,QuadraticMap.map_add r,hu,hv,eq2]
end O1
end
section
namespace O1
end O1
end
section
namespace O1
lemma wJ (d t r:ℕ) :
    Nat.card {A:Matrix (Fin d) (Fin t) K // A.rank≤ r}≤2^(r*(d+t)):=by
  classical
  let _ (p q:ℕ):Finite (V p→ₗ[K] V q):=
    Finite.of_equiv (Matrix (Fin q) (Fin p) K) LinearMap.toMatrix'.symm.toEquiv
  have card (p q:ℕ):Nat.card (V p→ₗ[K] V q)=2^(p*q):=by
    rw[Nat.card_congr (LinearMap.toMatrix':(V p→ₗ[K] V q) ≃ₗ[K] Matrix (Fin q) (Fin p) K).toEquiv]
    change Nat.card (Fin q→Fin p→ZMod 2)=_
    simp only[Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul]
  let S:={A:Matrix (Fin d) (Fin t) K // A.rank≤ r}
  let f (A:S):=A.val.mulVecLin
  have fac (A:S):∃ z:(V t→ₗ[K] V r)×(V r→ₗ[K] V d),z.2.comp z.1=f A:=by
    have hdim:Module.finrank K (LinearMap.range (f A))≤ Module.finrank K (V r):=by
      rw[Module.finrank_fin_fun];exact A.property
    obtain⟨i,hi⟩:=finrank_le_iff_exists_linearMap.mp hdim
    obtain⟨p,hp⟩:=i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    refine ⟨⟨i.comp (f A).rangeRestrict,(f A).range.subtype.comp p⟩,?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun hp ((f A).rangeRestrict x))
  let code (A:S):=(fac A).choose
  have hi:Function.Injective code:=by
    intro A B h
    have he:f A=f B:=(fac A).choose_spec.symm.trans
      ((congrArg (fun z:(V t→ₗ[K] V r)×(V r→ₗ[K] V d)=>z.2.comp z.1) h).trans (fac B).choose_spec)
    apply Subtype.ext
    exact Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply'] using he)
  calc
    _≤ Nat.card ((V t→ₗ[K] V r)×(V r→ₗ[K] V d)):=Nat.card_le_card_of_injective code hi
    _=_:=by rw[Nat.card_prod,card,card,←pow_add];congr 1;ring
end O1
end
section
namespace O1
lemma w6 {ι M:Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f:ι→M) (k:ℕ) (hk:k≤ Module.finrank K (Submodule.span K (Set.range f))) :
    ∃ e:Fin k ↪ ι,LinearIndependent K (f ∘ e):=by
  classical
  obtain⟨T,hsub,hcard,_,hind⟩:=Submodule.exists_finset_span_eq_linearIndepOn K (Set.range f)
  let j:Fin k ↪ T:=(Fin.castLEEmb (hk.trans_eq hcard.symm)).trans T.equivFin.symm.toEmbedding
  have hv (i:Fin k):∃ z:ι,f z=(j i).val:=hsub (j i).property
  choose z hz using hv
  have hfamily:(f ∘ z)=fun i=>(j i).val:=funext hz
  have hli:LinearIndependent K (f ∘ z):=by
    rw[hfamily]
    exact hind.comp j j.injective
  exact⟨⟨z,fun i l h=>hli.injective (congrArg f h)⟩,hli⟩
lemma qeP {d t k:ℕ} (A:Matrix (Fin d) (Fin t) K) (hk:k≤ A.rank) :
    ∃ rows:Fin k ↪ Fin d,∃ cols:Fin k ↪ Fin t,IsUnit (A.submatrix rows cols):=by
  classical
  obtain⟨rows,hr⟩:=w6 A.row k (A.rank_eq_finrank_span_row▸hk)
  let B:=A.submatrix rows id
  have hrows:LinearIndependent K B.row:=hr
  have hcol:k≤ Module.finrank K (Submodule.span K (Set.range B.col)):=by
    rw[← B.rank_eq_finrank_span_cols,hrows.rank_matrix,Fintype.card_fin]
  obtain⟨cols,hc⟩:=w6 B.col k hcol
  exact⟨rows,cols,Matrix.linearIndependent_cols_iff_isUnit.mp hc⟩
end O1
end
section
namespace O1
lemma qbJ {J:Type} [Fintype J] (W:Submodule K (J→K)) :
    ∃p:Fin (Module.finrank K W) ↪ J,Function.Injective (fun w:W=>fun i=>w.val (p i)):=by
  classical
  let B:=Module.finBasis K W
  let r:=Module.finrank K W
  let A:Matrix (Fin r) J K:=fun i j=>(B i).val j
  have hi:LinearIndependent K A.row:=B.linearIndependent.map' W.subtype W.ker_subtype
  have hspan:r≤ Module.finrank K (Submodule.span K (Set.range A.col)):=by
    rw[← A.rank_eq_finrank_span_cols,hi.rank_matrix,Fintype.card_fin]
  obtain⟨p,hp⟩:=w6 A.col r hspan
  let M:=A.submatrix id p
  have unit:IsUnit M:=Matrix.linearIndependent_cols_iff_isUnit.mp hp
  have coords (w:W):Matrix.vecMul (fun i=>B.repr w i) M=fun i=>w.val (p i):=by
    funext j
    have h:=congrArg (fun z:W=>z.val (p j)) (B.sum_repr w)
    change (∑ i,(B.repr w) i*(B i).val (p j))=w.val (p j)
    simpa only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  refine ⟨p,?_⟩
  intro w z eq
  have h:=Matrix.vecMul_injective_iff_isUnit.mpr unit ((coords w).trans (eq.trans (coords z).symm))
  exact B.repr.injective (Finsupp.ext (fun i=>congrFun h i))
lemma vB {I J:Type} [Fintype I] [Fintype J] (W:Submodule K (J→K))
    (U:I→Submodule K (J→K)) (incl:∀i,U i≤ W) (touch:J→Finset I) (h:ℕ)
    (deg:∀j,(touch j).card≤ h)
    (support:∀i (w:U i) j,i∉touch j→w.val j=0) :
    (∑i,Module.finrank K (U i))≤ h*Module.finrank K W:=by
  classical
  obtain⟨p,hp⟩:=qbJ W
  let r:=Module.finrank K W
  have bound (i:I):Module.finrank K (U i)≤(Finset.univ.filter (fun j:Fin r=>i∈touch (p j))).card:=by
    let S:={j:Fin r // i∈touch (p j)}
    let f:U i→ₗ[K] (S→K):=
      { toFun:=fun v j=>v.val (p j.val),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
    have inj:Function.Injective f:=by
      intro x y eq
      let im (v:U i):W:=⟨v.val,incl i v.property⟩
      have hx:im x=im y:=hp (funext (fun j=>by
        by_cases hj:i∈touch (p j)
        · exact congrFun eq ⟨j,hj⟩
        · exact (support i x (p j) hj).trans (support i y (p j) hj).symm))
      exact Subtype.ext (congrArg (fun o:W=>o.val) hx)
    have hs:=LinearMap.finrank_le_finrank_of_injective inj
    simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      S,Fintype.card_subtype,Finset.card_filter] using hs
  calc
    _≤∑i,(Finset.univ.filter (fun j:Fin r=>i∈touch (p j))).card:=Finset.sum_le_sum (fun i _=>bound i)
    _=∑j:Fin r,(touch (p j)).card:=by
      simp only[Finset.card_filter]
      rw[Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp[Finset.sum_ite]
    _≤∑_j:Fin r,h:=Finset.sum_le_sum (fun j _=>deg _)
    _=_:=by simp[r,Nat.mul_comm]
end O1
end
section
namespace O1
abbrev Face (J:Type) (p:ℕ):={s:Finset J // s.card=p}
def qB {J:Type} [DecidableEq J] (i:J):(Face J 2→K)→ₗ[K] (Face J 3→K) where
  toFun v s:=if hi:i∈s.val then v ⟨s.val.erase i,by rw[Finset.card_erase_of_mem hi,s.property]⟩ else 0
  map_add' x y:=by funext s;by_cases h:i∈s.val <;> simp[h]
  map_smul' c x:=by funext s;by_cases h:i∈s.val <;> simp[h]
lemma wI {J:Type} [DecidableEq J] (i:J) (w:Face J 2→K) (s:Face J 3) (h:i∉s.val) :
    qB i w s=0:=by simp[qB,h]
lemma qY {J:Type} [DecidableEq J] (i:J) (w:Face J 2→K) (s:Face J 2) (h:i∉s.val) :
    qB i w ⟨insert i s.val,by rw[Finset.card_insert_of_notMem h,s.property]⟩=w s:=by
  simp[qB,h]
lemma qcf {I J:Type} [Fintype I] [Fintype J] [DecidableEq J] (idx:I↪J)
    (F:Submodule K (Face J 2→K)) (W:Submodule K (Face J 3→K))
    (span:∀i,(F.map (qB (idx i)))≤ W) :
    Fintype.card I*Module.finrank K F≤2*Module.finrank K F+3*Module.finrank K W:=by
  classical
  let T (i:I):=(qB (idx i)).comp F.subtype
  let R (i:I):=LinearMap.range (T i)
  let N (i:I):=(LinearMap.ker (T i)).map F.subtype
  let touch {p:ℕ} (s:Face J p):=Finset.univ.filter (fun i:I=>idx i∈s.val)
  have touch_le {p:ℕ} (s:Face J p):(touch s).card≤ p:=by
    let f (i:↥(touch s)):↥s.val:=⟨idx i.val,(Finset.mem_filter.mp i.property).2⟩
    have inj:Function.Injective f:=fun x y h=>Subtype.ext (idx.injective (congrArg Subtype.val h))
    simpa only [Fintype.card_coe,s.property] using Fintype.card_le_of_injective f inj
  have rn (i):R i≤ W:=by
    rintro _ ⟨f,rfl⟩
    exact span i ⟨f.val,f.property,rfl⟩
  have out:=vB W R rn (touch (p:=3)) 3 touch_le (by
    intro i v s hi
    obtain⟨f,hf⟩:=v.property
    rw[←hf]
    exact wI _ _ _ (by simpa [touch] using hi))
  have nin (i):N i≤ F:=by rintro _ ⟨x,_,rfl⟩;exact x.property
  have nulls:=vB F N nin (touch (p:=2)) 2 touch_le (by
    intro i v s hi
    obtain⟨x,hx,eq⟩:=v.property
    have hmiss:idx i∉s.val:=by simpa [touch] using hi
    let t:Face J 3:=⟨insert (idx i) s.val,by rw[Finset.card_insert_of_notMem hmiss,s.property]⟩
    rw[← eq]
    have hh:(T i x) t=0:=congrFun (show T i x=0 from hx) t
    exact (qY _ _ _ hmiss).symm.trans hh)
  have rank (i:I):Module.finrank K (R i)+Module.finrank K (N i)=Module.finrank K F:=by
    have f:=Submodule.equivMapOfInjective F.subtype F.subtype_injective (LinearMap.ker (T i))
    change Module.finrank K (LinearMap.range (T i))+Module.finrank K ((LinearMap.ker (T i)).map F.subtype)=_
    rw[←f.finrank_eq]
    exact LinearMap.finrank_range_add_finrank_ker _
  have sum:(∑i,Module.finrank K (R i))+(∑i,Module.finrank K (N i))= Fintype.card I*Module.finrank K F:=by
    rw[←Finset.sum_add_distrib];simp[rank]
  omega
end O1
end
section
namespace BF.Elementary
open O1 Cocycle E1G.L1
abbrev qdF (d:ℕ):=Face (Fin d) 2→Bit
abbrev qiW (d:ℕ):=Face (Fin d) 3→Bit
def pair {d:ℕ} (i j:Fin d) (h:i≠j):Face (Fin d) 2:=⟨{i,j},Finset.card_pair h⟩
def ww (d:ℕ):qdF d→ₗ[Bit] qeX d where
  toFun w l:=match l with
    | .inl ⟨i,j⟩=>w (pair i ⟨j.val,lt_trans j.isLt i.isLt⟩ (Fin.ne_of_gt j.isLt))
    | .inr _=>0
  map_add' x y:=by funext l;cases l <;> rfl
  map_smul' c x:=by funext l;cases l <;> rfl
def wD (d:ℕ):qdF d→ₗ[Bit] H₂ (Vectors d):=(qbq d).comp (ww d)
def qE {d:ℕ} (i:Fin d):Vectors d:=Multiplicative.ofAdd (bit i)
private lemma qdN {d:ℕ} (w:qdF d) {i j:Fin d} (h:j< i) :
    (wz d (ww d w)).val.val (qE i) (qE j)=w (pair i j h.ne'):=by
  let l:Slot d:=.inl ⟨i,⟨j.val,h⟩⟩
  exact congrFun (zd (vk (ww d w)) l) 0
private lemma qc2 {d:ℕ} (w:qdF d) {i j:Fin d} (h:i< j) :
    (wz d (ww d w)).val.val (qE i) (qE j)=0:=
  congrFun (vH (vk (ww d w)) _ _ h) 0
lemma qb1 {d:ℕ} (w:qdF d) (i j:Fin d) (h:i≠j) :
    antisym₂ ((wz d (ww d w)).val.val) (qE i) (qE j)=w (pair i j h):=by
  rcases lt_or_gt_of_ne h with hij|hji
  · rw[antisym₂,qc2 _ hij,qdN _ hij,zero_add]
    congr 1
    exact Subtype.ext (Finset.pair_comm _ _)
  · rw[antisym₂,qc2 _ hji,qdN _ hji,add_zero]
structure TripleRep {d:ℕ} (s:Face (Fin d) 3) where
  i:Fin d
  j:Fin d
  k:Fin d
  hij:i≠j
  hik:i≠k
  hjk:j≠k
  support:s.val={i,j,k}
noncomputable def qau {d:ℕ} (s:Face (Fin d) 3):TripleRep s:=
  Classical.choice (by obtain⟨i,j,k,h₁,h₂,h₃,h₄⟩:=Finset.card_eq_three.mp s.property
                       exact⟨⟨i,j,k,h₁,h₂,h₃,h₄⟩⟩)
noncomputable def qfA (d:ℕ):(Fin d→Fin d→Fin d→Bit)→ₗ[Bit] qiW d where
  toFun θ s:=θ (qau s).i (qau s).j (qau s).k
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
noncomputable def qdV (d:ℕ):(C₃ (Vectors d)⧸boundaries₃ (Vectors d))→ₗ[Bit] qiW d:=
  (qfA d).comp (qbY qE)
set_option maxHeartbeats 3000000 in
lemma qfD {d:ℕ} (a:qh (Vectors d)) (i:Fin d)
    (ha:∀j,a.val (qE j)=if j=i then 1 else 0) (w:qdF d) :
    qdV d (qN a (wD d w))=qB i w:=by
  change qfA d (qbY qE ((boundaries₃ (Vectors d)).mkQ (qdT a.val ((wz d (ww d w)).val.val))))=_
  rw[qfi]
  funext s
  let t:=qau s
  change qa0 (fun j=>(a.val (qE j))) (fun j k=>antisym₂ ((wz d (ww d w)).val.val) (qE j) (qE k)) t.i t.j t.k=qB i w s
  rw[qa0,qb1 _ _ _ t.hjk,qb1 _ _ _ t.hik,qb1 _ _ _ t.hij,ha,ha,ha]
  rcases eq_or_ne t.i i with h|h
  · subst i
    simp only[if_true,if_neg t.hij.symm,if_neg t.hik.symm,one_mul,zero_mul,add_zero]
    have e:s.val=insert t.i (pair t.j t.k t.hjk).val:=t.support
    have hs:s=⟨insert t.i (pair t.j t.k t.hjk).val,by rw[← e];exact s.property⟩:=Subtype.ext e
    exact ((qY t.i w (pair t.j t.k t.hjk) (by simp[pair,t.hij,t.hik])).symm).trans (congrArg ((qB t.i) w) hs.symm)
  rcases eq_or_ne t.j i with h'|h'
  · subst i
    simp only[if_true,if_neg h,if_neg t.hjk.symm,one_mul,zero_mul,zero_add,add_zero]
    have e:s.val=insert t.j (pair t.i t.k t.hik).val:=t.support.trans (Finset.insert_comm ..)
    have hs:s=⟨insert t.j (pair t.i t.k t.hik).val,by rw[← e];exact s.property⟩:=Subtype.ext e
    exact ((qY t.j w (pair t.i t.k t.hik) (by simp[pair,t.hij.symm,t.hjk])).symm).trans (congrArg ((qB t.j) w) hs.symm)
  rcases eq_or_ne t.k i with h''|h''
  · subst i
    simp only[if_true,if_neg h,if_neg h',one_mul,zero_mul,zero_add]
    have e:s.val=insert t.k (pair t.i t.j t.hij).val:=by rw[t.support];ext;simp[pair];tauto
    have hs:s=⟨insert t.k (pair t.i t.j t.hij).val,by rw[← e];exact s.property⟩:=Subtype.ext e
    exact ((qY t.k w (pair t.i t.j t.hij) (by simp[pair,t.hik.symm,t.hjk.symm])).symm).trans (congrArg ((qB t.k) w) hs.symm)
  simp only[if_neg h,if_neg h',if_neg h'',zero_mul,zero_add]
  exact (wI _ _ _ (by rw[t.support];simp[Ne.symm h,Ne.symm h',Ne.symm h''])).symm
end BF.Elementary
end
section
namespace BF.Elementary
open O1 Cocycle
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
noncomputable def qgc (a:Fin r→qh Y) :
    H₂ Y→ₗ[Bit] (Fin r→C₃ Y⧸boundaries₃ Y):=
  LinearMap.pi (fun i=>qN (a i))
lemma qea (f:Y→*Vectors d) (idx:Fin r↪Fin d)
    (a:Fin r→qh (Vectors d)) (ha:∀i j,(a i).val (qE j)=if j=idx i then 1 else 0) :
    let H:=(qgc (fun i=>qw f (a i))).comp ((inflate₂ f).comp (wD d))
    (r-2)*Module.finrank Bit (LinearMap.ker H)≤3*Module.finrank Bit (LinearMap.ker (inflate₃ f)):=by
  classical
  dsimp only
  let H:=(qgc (fun i=>qw f (a i))).comp ((inflate₂ f).comp (wD d))
  let F:=LinearMap.ker H
  let W:=(LinearMap.ker (inflate₃ f)).map (qdV d)
  have inside (i:Fin r):F.map (qB (idx i))≤ W:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨qN (a i) (wD d w),?_,qfD _ _ (ha i) _⟩
    change inflate₃ f (qN (a i) (wD d w))=0
    rw[qa2]
    exact congrFun (show H w=0 from hw) i
  have h:=qcf idx F W inside
  rw[Fintype.card_fin] at h
  change r*Module.finrank Bit F≤2*Module.finrank Bit F+3*Module.finrank Bit W at h
  have z:=Submodule.finrank_map_le (qdV d) (LinearMap.ker (inflate₃ f))
  change Module.finrank Bit W≤_ at z
  change (r-2)*Module.finrank Bit F≤_
  by_cases hr:2≤ r
  · have eq:=Nat.sub_mul r 2 (Module.finrank Bit F)
    omega
  · simp[Nat.sub_eq_zero_of_le (by omega:r≤2)]
lemma qbi {S:Type} [AddCommGroup S] [Module Bit S] [Finite S]
    (f:Y→*Vectors d) (idx:Fin r↪Fin d) (a:Fin r→qh (Vectors d))
    (ha:∀i j,(a i).val (qE j)=if j=idx i then 1 else 0)
    (sample:S→ₗ[Bit] H₂ Y) (pairs:qdF d→ₗ[Bit] S)
    (agree:sample.comp pairs=(inflate₂ f).comp (wD d))
    (baseClass:H₂ Y) (hr:2< r) (K₀:ℕ)
    (hK:Module.finrank Bit (LinearMap.ker (inflate₃ f))≤ K₀) :
    Nat.card {x:S // ∀i,qN (qw f (a i)) (baseClass+sample x)=0}*2^(d.choose 2)
     ≤ Nat.card S*2^(3*K₀/(r-2)):=by
  classical
  let C:=qgc (fun i=>qw f (a i))
  let T:=C.comp sample
  let U:=T.comp pairs
  let P:={x:S // ∀i,qN (qw f (a i)) (baseClass+sample x)=0}
  have loss:=qea f idx a ha
  change (r-2)*Module.finrank Bit (LinearMap.ker (C.comp ((inflate₂ f).comp (wD d))))≤_ at loss
  rw[←agree] at loss
  change (r-2)*Module.finrank Bit (LinearMap.ker U)≤_ at loss
  have hk:Module.finrank Bit (LinearMap.ker U)≤3*K₀/(r-2):=by
    apply (Nat.le_div_iff_mul_le (by omega:0< r-2)).2
    rw[Nat.mul_comm]
    exact loss.trans (Nat.mul_le_mul_left _ hK)
  have hu:=LinearMap.finrank_range_add_finrank_ker U
  have ht:=LinearMap.finrank_range_add_finrank_ker T
  have hrt:Module.finrank Bit (LinearMap.range U)≤ Module.finrank Bit (LinearMap.range T):=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have dimP:Module.finrank Bit (qdF d)=d.choose 2:=by
    change Module.finrank Bit (Face (Fin d) 2→Bit)=_
    rw[Module.finrank_fintype_fun_eq_card,Fintype.card_finset_len,Fintype.card_fin]
  rw[dimP] at hu
  have expbd:Module.finrank Bit (LinearMap.ker T)+d.choose 2≤ Module.finrank Bit S+3*K₀/(r-2):=by omega
  have injbd:Nat.card P≤ Nat.card (LinearMap.ker T):=by
    by_cases non:Nonempty P
    · let y:=Classical.choice non
      have cy (x:P):C (baseClass+sample x.val)=0:=funext x.property
      let code (x:P):LinearMap.ker T:=⟨x.val-y.val,by
        rw[LinearMap.mem_ker,map_sub,sub_eq_zero]
        exact add_left_cancel (a:=C baseClass) ((map_add C _ _).symm.trans
          ((cy x).trans ((cy y).symm.trans (map_add C _ _))))⟩
      exact Nat.card_le_card_of_injective code (fun x z h=>Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
    · haveI:IsEmpty P:=not_nonempty_iff.mp non
      simp
  change Nat.card P*_≤_
  apply (Nat.mul_le_mul_right _ injbd).trans
  rw[Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker T),Module.natCard_eq_pow_finrank (K:=Bit) (V:=S),Nat.card_zmod,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) expbd
end BF.Elementary
end
section
namespace BF.Elementary
open Cocycle
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
lemma qfh (f:Y→*Vectors d) (a:Fin r→qh (Vectors d))
    (ha:LinearIndependent Bit a) (baseClass:H₂ Y) (hr:2< r) (K₀:ℕ)
    (hK:Module.finrank Bit (LinearMap.ker (inflate₃ f))≤ K₀) :
    Nat.card {x:LinearMap.range (inflate₂ f) //
      ∀i,qN (qw f (a i)) (baseClass+x.val)=0}*2^(d.choose 2)
      ≤ Nat.card (LinearMap.range (inflate₂ f))*2^(3*K₀/(r-2)):=by
  classical
  obtain⟨φ,idx,hφ⟩:=vu a ha
  let g:=φ.symm.toMonoidHom.comp f
  let b (i:Fin r):=qw φ.toMonoidHom (a i)
  have hb (i:Fin r) (j:Fin d):(b i).val (qE j)=if j=idx i then 1 else 0:=by
    change (a i).val (φ (qE j))=_
    rw[hφ]
    simp only[qE,E1G.L1.bit,Pi.single_apply]
    split <;> rename_i h <;> simp_all
  have chars (i:Fin r):qw g (b i)=qw f (a i):=by
    apply Subtype.ext;funext x
    change (a i).val (φ (φ.symm (f x)))=_
    rw[φ.apply_symm_apply]
    rfl
  let I:=LinearMap.range (inflate₂ f)
  let pre:=(inflate₂ φ.symm.toMonoidHom).comp (wD d)
  let pairs:qdF d→ₗ[Bit] I:=(inflate₂ f).rangeRestrict.comp pre
  have agree:I.subtype.comp pairs=(inflate₂ g).comp (wD d):=by
    have eq:inflate₂ g=(inflate₂ f).comp (inflate₂ φ.symm.toMonoidHom):=by
      apply LinearMap.ext;intro z
      induction z using Submodule.Quotient.induction_on with
      | _ v=>rfl
    rw[eq];rfl
  have hk:Module.finrank Bit (LinearMap.ker (inflate₃ g))≤ K₀:=by
    rw[show inflate₃ g=(inflate₃ f).comp (inflate₃ φ.symm.toMonoidHom) from inflate₃_comp ..]
    let A:=inflate₃ f
    let B:=inflate₃ φ.symm.toMonoidHom
    let X:=LinearMap.ker (A.comp B)
    let t:X→ₗ[Bit] LinearMap.ker A:=(B.comp X.subtype).codRestrict _ (fun x=>x.property)
    have inj:Function.Injective t:=fun x y eq=>Subtype.ext (inflate₃_iso_inj φ.symm (congrArg Subtype.val eq))
    exact (LinearMap.finrank_le_finrank_of_injective inj).trans hK
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have res:=qbi g idx b hb I.subtype pairs agree baseClass hr K₀ hk
  simpa only [chars,Submodule.subtype_apply] using res
end BF.Elementary
end
section
namespace BF.Elementary
open Cocycle E1G.L1
def qbc {G:Type*} (θ:C₃ G) (x y:G):Bit:=θ x x y+θ x y x+θ y x x
lemma qb5 {G:Type*} [CommGroup G] (g:qav G) (x y:G) (hx:x*x=1) :
    qbc (d₂ g.val) x y=0:=by
  dsimp[qbc,d₂]
  rw[hx,g.property.1,g.property.2,mul_comm y x]
  ring_nf <;> simp[show (2:Bit)=0 by decide]
lemma qeQ {G:Type*} [Group G] (g:qav G) (x:G) (hx:x*x=1) :
    d₂ g.val x x x=0:=by simp[d₂,hx,g.property.1,g.property.2,qr]
private lemma qjm {d:ℕ} (i:Fin d):qE i*qE i=1:=
  congrArg Multiplicative.ofAdd (zl (bit i))
lemma qbl {d:ℕ} (a:qh (Vectors d)) (k:Fin d)
    (ha:∀i,(a.val (qE i))=if i=k then 1 else 0):Function.Injective (qN a):=by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro v hv
  obtain⟨w,rfl⟩:=qdQ d v
  let z:=wz d w
  let u (i j:Fin d):=z.val.val (qE i) (qE j)
  let θ:=qdT a.val z.val.val
  obtain⟨g,hg⟩:=(Submodule.Quotient.mk_eq_zero (boundaries₃ (Vectors d))).mp
    (show (boundaries₃ (Vectors d)).mkQ θ=0 from hv)
  have eq:d₂ g.val=θ:=hg
  have mix (i j:Fin d):a.val (qE i)*u i j+a.val (qE i)*u j i+a.val (qE j)*u i i=0:=by
    change qbc θ (qE i) (qE j)=0
    rw[←eq]
    exact qb5 _ _ _ (qjm i)
  have tri (i j l:Fin d):a.val (qE i)*(u j l+u l j)+a.val (qE j)*(u i l+u l i)+
      a.val (qE l)*(u i j+u j i)=0:=by
    have h:=antisym₃_boundary g.val (qE i) (qE j) (qE l)
    rw[eq] at h
    dsimp[antisym₃,θ,qdT] at h
    simpa only [u,mul_add,add_assoc] using h
  have ak:a.val (qE k)=1:=by simp[ha]
  have diag (i:Fin d):u i i=0:=by
    by_cases h:i=k
    · subst i
      have h:=qeQ g (qE k) (qjm k)
      rw[eq] at h
      change a.val (qE k)*u k k=0 at h
      simpa only [ak,one_mul] using h
    · simpa [ha,h] using mix i k
  have pairZero (i j:Fin d) (ne:i≠j):u i j+u j i=0:=by
    by_cases hi:i=k
    · subst i
      simpa [ak,diag] using mix k j
    by_cases hj:j=k
    · subst j
      simpa [ak,diag,add_comm] using mix k i
    simpa [ha,hi,hj] using tri k i j
  have uZero:w=0:=by
    funext slot
    rcases slot with p|i
    · let l:Slot d:=.inl p
      have hlt:col l< row l:=p.2.isLt
      have h:=pairZero (row l) (col l) hlt.ne'
      have h₁:u (row l) (col l)=w l:=congrFun (zd (vk w) l) 0
      have h₂:u (col l) (row l)=0:=congrFun (vH (vk w) _ _ hlt) 0
      simpa [h₁,h₂,l] using h
    · exact (congrFun (zd (vk w) (.inr i)) 0).symm.trans (diag i)
  change qbq d w=0
  rw[uZero,map_zero]
end BF.Elementary
end
section
namespace BF.Elementary
open Cocycle
lemma wl {S:Type*} [AddCommGroup S] [Module Bit S] [Finite S]
    (L:Submodule Bit S) (P:S→Prop) (m n:ℕ)
    (each:∀s:S,Nat.card {x:L // P (s+x.val)}*m≤ Nat.card L*n) :
    Nat.card {x:S // x∉L∧P x}*m≤ Nat.card {x:S // x∉L}*n:=by
  classical
  let X:={s:S // s∉L}
  let G:={s:S // s∉L∧P s}
  let W:=(s:X)×{x:L // P (s.val+x.val)}
  letI:=Fintype.ofFinite X
  letI:=Fintype.ofFinite L
  let e:W ≃ G×L:={
    toFun z:=(⟨z.1.val+z.2.val.val,fun h=>z.1.property ((L.add_mem_iff_left z.2.val.property).mp h),z.2.property⟩,z.2.val)
    invFun z:=⟨⟨z.1.val-z.2.val,fun h=>z.1.property.1 (by simpa only [sub_add_cancel] using L.add_mem h z.2.property)⟩,
      ⟨z.2,by simpa only [sub_add_cancel] using z.1.property.2⟩⟩
    left_inv:=by
      rintro⟨⟨x,h⟩,⟨l,hl⟩⟩
      apply Sigma.ext (Subtype.ext (add_sub_cancel_right x l.val))
      apply (Subtype.heq_iff_coe_eq (by intro u;change P (x+l.val-l.val+u.val)↔_;rw[add_sub_cancel_right])).2
      rfl
    right_inv:=by rintro⟨⟨x,h⟩,⟨l,hl⟩⟩;simp only[sub_add_cancel] }
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun x (_:x∈Finset.univ)=>each (x:X).val)
  rw[←Finset.sum_mul] at h
  have hc:(∑x:X,Nat.card {l:L // P (x.val+l.val)})=Nat.card G*Nat.card L:=by
    rw[←Nat.card_prod,←Nat.card_congr e]
    change _=Nat.card ((x:X)×{l:L // P (x.val+l.val)})
    rw[Nat.card_sigma]
  rw[hc,Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at h
  have bound:(Nat.card G*m)*Nat.card L≤(Nat.card X*n)*Nat.card L:=by
    convert h using 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_right bound Nat.card_pos
end BF.Elementary
end
section
namespace BF.Elementary
open Cocycle
lemma qgZ {d:ℕ} (a:qh (Vectors d)) (ha:a≠0):Function.Injective (qN a):=by
  obtain⟨φ,i,hi⟩:=vu (fun _:Fin 1=>a) (linearIndependent_unique_iff.mpr ha)
  let b:=qw φ.toMonoidHom a
  have hcoord (j:Fin d):b.val (qE j)=if j=i 0 then 1 else 0:=by
    change a.val (φ (qE j))=_
    rw[hi (0:Fin 1)]
    simp[qE,E1G.L1.bit,Pi.single_apply,eq_comm]
  have inj:=qbl b (i 0) hcoord
  intro x y h
  have eq:=congrArg (inflate₃ φ.toMonoidHom) h
  rw[qa2,qa2] at eq
  have hz:=congrArg (inflate₂ φ.symm.toMonoidHom) (inj eq)
  have cancel (z:H₂ (Vectors d)):inflate₂ φ.symm.toMonoidHom (inflate₂ φ.toMonoidHom z)=z:=by
    induction z using Submodule.Quotient.induction_on with
    | _ u=>
      apply congrArg (Submodule.Quotient.mk (p:=LinearMap.range (qm (Vectors d))))
      apply Subtype.ext;apply Subtype.ext;funext x y
      change u.val.val (φ (φ.symm x)) (φ (φ.symm y))=_
      rw[φ.apply_symm_apply,φ.apply_symm_apply]
  exact (cancel x).symm.trans (hz.trans (cancel y))
lemma qeW {S T:Type*} [AddCommGroup S] [Module Bit S] [Finite S]
    [AddCommGroup T] [Module Bit T] (f:S→ₗ[Bit] T) (c:T) :
    Nat.card {x:S // c+f x=0}≤ Nat.card (LinearMap.ker f):=by
  classical
  let P:={x:S // c+f x=0}
  by_cases h:Nonempty P
  · let b:=Classical.choice h
    let m (x:P):LinearMap.ker f:=⟨x.val-b.val,by
      rw[LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact add_left_cancel (x.property.trans b.property.symm)⟩
    exact Nat.card_le_card_of_injective m (fun x y h=>Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
  · haveI:IsEmpty P:=not_nonempty_iff.mp h
    change Nat.card P≤_
    simp
lemma qd3 {Y:Type} [Group Y] [Finite Y] {d:ℕ} (f:Y→*Vectors d)
    (a:qh (Vectors d)) (ha:a≠0) (baseClass:H₂ Y) (K₀:ℕ)
    (hK:Module.finrank Bit (LinearMap.ker (inflate₃ f))≤ K₀) :
    Nat.card {x:LinearMap.range (inflate₂ f) // qN (qw f a) (baseClass+x.val)=0} *
      2^(r₂ (Vectors d))≤ Nat.card (LinearMap.range (inflate₂ f))*2^K₀:=by
  classical
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  letI:Finite (H₂ (Vectors d)):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  let S:=LinearMap.range (inflate₂ f)
  let T:=(qN (qw f a)).comp S.subtype
  let W:=T.comp (inflate₂ f).rangeRestrict
  let ev:LinearMap.ker W→ₗ[Bit] LinearMap.ker (inflate₃ f):=
    ((qN a).comp (LinearMap.ker W).subtype).codRestrict _ (fun x=>by
      change inflate₃ f (qN a x.val)=0
      rw[qa2]
      exact x.property)
  have h:Module.finrank Bit (LinearMap.ker W)≤ K₀:=
    (LinearMap.finrank_le_finrank_of_injective (f:=ev) (fun x y eq=>Subtype.ext (qgZ a ha (congrArg (fun t:LinearMap.ker (inflate₃ f)=>t.val) eq)))).trans hK
  have h₁:=LinearMap.finrank_range_add_finrank_ker W
  have h₂:=LinearMap.finrank_range_add_finrank_ker T
  have h₃:Module.finrank Bit (LinearMap.range W)≤ Module.finrank Bit (LinearMap.range T):=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have e:Module.finrank Bit (LinearMap.ker T)+r₂ (Vectors d)≤ Module.finrank Bit S+K₀:=by
    unfold r₂;omega
  simp only[map_add]
  apply (Nat.mul_le_mul_right _ (qeW T (qN (qw f a) baseClass))).trans
  change Nat.card (LinearMap.ker T)*_≤ Nat.card S*_
  rw[Module.natCard_eq_pow_finrank (K:=Bit) (V:=S),Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker T),Nat.card_zmod,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) e
end BF.Elementary
end
section
namespace E1.T1
open CategoryTheory
def oC (n:ℕ):Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})):=
  Quotient.mk _ '' {G:FiniteGrp.{0}|Nat.card G=n}
def vJ (n:ℕ):=
  { t:Fin n→Fin n→Fin n // ∃ s:Group (Fin n),s.mul=t }
instance {n:ℕ}:Finite (vJ n):=by
  unfold vJ
  infer_instance
noncomputable abbrev qjh {n:ℕ} (t:vJ n):FiniteGrp.{0}:=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance
def qhh (G:FiniteGrp) (a b:G):G:=a*b
lemma qi6 {n:ℕ} (t:vJ n) (a b:Fin n) :
    qhh (qjh t) a b=t.val a b:=
  congrFun (congrFun t.property.choose_spec a) b
noncomputable def qiC {n:ℕ} (t:vJ n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}):=
  Quotient.mk _ (qjh t)
lemma qfd {G H:FiniteGrp} (e:G ≃ H)
    (h:∀ a b,e (qhh G a b)=qhh H (e a) (e b)):Nonempty (G ≅ H):=by
  let f:G≃*H:={ e with map_mul':=h }
  exact⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) f.toGrpIso⟩
lemma qe6 (n:ℕ):Set.range (@qiC n)=oC n:=by
  ext c
  constructor
  · rintro⟨t,rfl⟩
    exact⟨qjh t,Nat.card_fin n,rfl⟩
  · rintro⟨G,hG,rfl⟩
    let e:Fin n ≃ G:=((Nat.equivFinOfCardPos (α:=G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law:Group (Fin n):=e.group
    let t:vJ n:=⟨law.mul,law,rfl⟩
    refine ⟨t,Quotient.sound ?_⟩
    apply qfd e
    intro a b
    exact (congrArg (fun z=>e z) (qi6 t a b)).trans (e.apply_symm_apply (e a*e b))
lemma zW (n:ℕ):(oC n).Finite:=by
  rw[← qe6]
  exact Set.finite_range _
end E1.T1
end
section
namespace E1.C1
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
abbrev Grp (R:J→FreeGroup I):=PresentedGroup (Set.range R)
def zR (R:J→FreeGroup I) (c:J→Fin p):Unit⊕(I⊕J)→FreeGroup (Option I)
  | .inl _=>FreeGroup.of none^p
  | .inr (.inl i)=>⁅FreeGroup.of (none:Option I),FreeGroup.of (some i)⁆
  | .inr (.inr j)=>FreeGroup.map some (R j)*(FreeGroup.of none^(c j).val)⁻¹
abbrev Lift (R:J→FreeGroup I) (c:J→Fin p):=Grp (zR R c)
def z (R:J→FreeGroup I) (c:J→Fin p):Lift R c:=PresentedGroup.of none
def old (R:J→FreeGroup I) (c:J→Fin p) (i:I):Lift R c:=PresentedGroup.of (some i)
lemma qbo {A B:Type} (S:B→FreeGroup A) (j:B) :
    PresentedGroup.mk (Set.range S) (S j)=1:=
  PresentedGroup.one_of_mem ⟨j,rfl⟩
lemma qjg (R:J→FreeGroup I) (c:J→Fin p):z R c^p=1:=by
  simpa only [zR,map_pow,z,PresentedGroup.of] using qbo (zR R c) (.inl ())
lemma qgl (R:J→FreeGroup I) (c:J→Fin p) (i:I) :
    Commute (z R c) (old R c i):=by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [zR,map_commutatorElement,z,old,PresentedGroup.of] using
    qbo (zR R c) (.inr (.inl i))
lemma qg9 (R:J→FreeGroup I) (c:J→Fin p) :
    z R c∈Subgroup.center (Lift R c):=by
  rw[Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (Set.range (zR R c)))]
  simp only[Subgroup.mem_iInf,Subgroup.mem_centralizer_singleton_iff]
  rintro _ ⟨_|i,rfl⟩
  · rfl
  · exact (qgl R c i).eq
instance z_normal (R:J→FreeGroup I) (c:J→Fin p) :
    (Subgroup.zpowers (z R c)).Normal where
  conj_mem n hn g:=by
    have hcenter:n∈Subgroup.center (Lift R c):=(Subgroup.zpowers_le.mpr (qg9 R c)) hn
    have hc:=Subgroup.mem_center_iff.mp hcenter g
    rwa [hc,mul_inv_cancel_right]
def inc (R:J→FreeGroup I) (c:J→Fin p):FreeGroup I→*Lift R c:=
  (PresentedGroup.mk (Set.range (zR R c))).comp (FreeGroup.map some)
lemma qjC (R:J→FreeGroup I) (c:J→Fin p) (j:J) :
    inc R c (R j)=z R c^(c j).val:=by
  apply eq_of_mul_inv_eq_one
  simpa only [zR,map_mul,map_inv,map_pow,inc,MonoidHom.comp_apply,z,PresentedGroup.of]
    using qbo (zR R c) (.inr (.inr j))
def zM (R:J→FreeGroup I) (c:J→Fin p) :
    Grp R→*(Lift R c⧸Subgroup.zpowers (z R c)):=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (inc R c)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change (QuotientGroup.mk' _) (inc R c (R j))=1
    rw[qjC,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
lemma qfG (R:J→FreeGroup I) (c:J→Fin p) (i:I) :
    zM R c (PresentedGroup.of i)=(QuotientGroup.mk' _) (old R c i):=by rfl
lemma we (R:J→FreeGroup I) (c:J→Fin p) :
    Function.Surjective (zM R c):=by
  intro y
  obtain⟨x,rfl⟩:=QuotientGroup.mk'_surjective (Subgroup.zpowers (z R c)) y
  change (QuotientGroup.mk' _) x∈(zM R c).range
  have h:(zM R c).range.comap (QuotientGroup.mk' (Subgroup.zpowers (z R c)))=⊤:=by
    apply top_unique
    rw[← PresentedGroup.closure_range_of (Set.range (zR R c))]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_|i,rfl⟩
    · change (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c)∈(zM R c).range
      have hz:(QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c)=1:=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      rw[hz]
      exact Subgroup.one_mem _
    · exact⟨PresentedGroup.of i,qfG R c i⟩
  exact (show x∈(zM R c).range.comap (QuotientGroup.mk' _) by rw[h];trivial)
lemma qhf (R:J→FreeGroup I) (c:J→Fin p) [Finite (Grp R)] (hp:0< p) :
    Nat.card (Lift R c)≤ Nat.card (Grp R)*p:=by
  let N:=Subgroup.zpowers (z R c)
  have hc:Nat.card N≤ p:=by
    rw[show Nat.card N=orderOf (z R c) from Nat.card_zpowers _]
    exact Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr (qjg R c))
  rw[Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=N)),Nat.card_prod]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective (zM R c) (we R c)) hc
lemma qcS (R:J→FreeGroup I) (c:J→Fin p) [Finite (Grp R)] (hp:0< p) :
    Finite (Lift R c):=by
  let N:=Subgroup.zpowers (z R c)
  have hd:=orderOf_dvd_iff_pow_eq_one.mpr (qjg R c)
  let:Finite N:=Nat.finite_of_card_ne_zero (by rw[show Nat.card N=orderOf (z R c) from Nat.card_zpowers _];exact fun e=>by simp[e] at hd;omega)
  let:Finite (Lift R c⧸N):=Finite.of_surjective (zM R c) (we R c)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s:=N)).symm
end E1.C1
end
section
namespace E1.C1
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
lemma qfQ {U Q:Type} [Group U] [Group Q] [Finite U]
    (R:J→FreeGroup I) (q:U→*Q) (hq:Function.Surjective q)
    (u:U) (hu:orderOf u=p) (hcenter:u∈Subgroup.center U)
    (hker:q.ker=Subgroup.zpowers u) (e:Grp R→*Q) (he:Function.Surjective e) :
    ∃ c:J→Fin p,∃ f:Lift R c→*U,Function.Surjective f:=by
  classical
  choose x hx using (fun i:I=>hq (e (PresentedGroup.of i)))
  let X:=FreeGroup.lift x
  have hqX:q.comp X=e.comp (PresentedGroup.mk (Set.range R)):=
    FreeGroup.ext_hom _ _ (fun i=>by simpa [X,PresentedGroup.of] using hx i)
  have hrel (j:J):X (R j)∈Subgroup.zpowers u:=by
    rw[← hker,MonoidHom.mem_ker]
    change (q.comp X) (R j)=1
    rw[hqX,MonoidHom.comp_apply,qbo,map_one]
  have existsTwist (j:J):∃ t:Fin p,X (R j)=u^t.val:=by
    have h:=(isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hrel j)
    obtain⟨k,hk,heq⟩:=Finset.mem_image.mp h
    exact⟨⟨k,hu▸Finset.mem_range.mp hk⟩,heq.symm⟩
  choose c hc using existsTwist
  let y:Option I→U:=fun o=>o.elim u x
  let Y:=FreeGroup.lift y
  have hu1:Y (FreeGroup.of none)=u:=by simp[Y,y]
  have hxi (i:I):Y (FreeGroup.of (some i))=x i:=by simp[Y,y]
  have hXY:Y.comp (FreeGroup.map some)=X:=FreeGroup.ext_hom _ _ (fun i=>by simp[Y,X,y])
  have rels:∀ w∈Set.range (zR R c),Y w=1:=by
    rintro w ⟨(_|(i|j)),rfl⟩
    · simpa only [zR,map_pow,hu1,← hu] using pow_orderOf_eq_one u
    · rw[zR,map_commutatorElement,hu1,hxi,commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hcenter _).symm
    · simp only[zR,map_mul,map_inv,map_pow,hu1]
      change (Y.comp (FreeGroup.map some)) (R j)*(u^(c j).val)⁻¹=1
      rw[hXY,hc,mul_inv_cancel]
  let f:Lift R c→*U:=PresentedGroup.toGroup rels
  have fgen (i:Option I):f (PresentedGroup.of i)=y i:=PresentedGroup.toGroup.of rels
  have hcomp:(q.comp f).comp (inc R c)=e.comp (PresentedGroup.mk (Set.range R)):=by
    apply FreeGroup.ext_hom
    intro i
    change q (f (PresentedGroup.of (some i)))=e (PresentedGroup.of i)
    rw[fgen]
    exact hx i
  refine ⟨c,f,?_⟩
  have uin:u∈f.range:=⟨PresentedGroup.of none,fgen none⟩
  have kernel:q.ker≤ f.range:=hker▸(Subgroup.zpowers_le.mpr uin)
  intro a
  obtain⟨b,hb⟩:=he (q a)
  obtain⟨w,rfl⟩:=PresentedGroup.mk_surjective (Set.range R) b
  let v:=inc R c w
  have qv:q (f v)=q a:=(DFunLike.congr_fun hcomp w).trans hb
  have ha:a*(f v)⁻¹∈q.ker:=by rw[MonoidHom.mem_ker,map_mul,map_inv,qv,mul_inv_cancel]
  obtain⟨r,hr⟩:=kernel ha
  exact⟨r*v,by rw[map_mul,hr,inv_mul_cancel_right]⟩
lemma qdh {p k:ℕ} [Fact p.Prime] {G:Type} [Group G] [Finite G]
    (h:Nat.card G=p^(k+1)) :
    ∃ u:G,u∈Subgroup.center G∧orderOf u=p:=by
  obtain⟨j,hj,hz⟩:=IsPGroup.card_center_eq_prime_pow h (by omega)
  obtain⟨t,ht⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center G) p
    (hz▸(dvd_pow_self _ (Nat.ne_of_gt hj)))
  exact⟨t.val,t.property,(Subgroup.orderOf_coe t).trans ht⟩
lemma qI {G:Type} [Group G] (u:G) (hz:u∈Subgroup.center G) :
    (Subgroup.zpowers u).Normal where
  conj_mem n hn g:=by
    have hc:=Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
    rwa [hc,mul_inv_cancel_right]
lemma zj {G:Type} [Group G] {u:G}
    [_n:(Subgroup.zpowers u).Normal] {p k:ℕ} (hp:0< p)
    (ho:orderOf u=p) (h:Nat.card G=p^(k+1)) :
    Nat.card (G⧸Subgroup.zpowers u)=p^k:=by
  apply Nat.mul_left_cancel hp
  calc
    p*Nat.card (G⧸Subgroup.zpowers u)=Nat.card (Subgroup.zpowers u)*(Subgroup.zpowers u).index:=by
      rw[Nat.card_zpowers,ho,Subgroup.index_eq_card]
    _=Nat.card G:=Subgroup.card_mul_index _
    _=p*p^k:=by rw[h,pow_succ,mul_comm]
end E1.C1
end
section
namespace E1.C1
def Gen:ℕ→Type
  | 0=>Empty
  | k+1=>Option (Gen k)
def Rel:ℕ→Type
  | 0=>Empty
  | k+1=>Unit⊕(Gen k⊕Rel k)
def qen (p:ℕ):ℕ→Type
  | 0=>Unit
  | k+1=>qen p k×(Rel k→Fin p)
def wC {p:ℕ}:{k:ℕ}→qen p k→Rel k→FreeGroup (Gen k)
  | 0,_,r=>nomatch r
  | k+1,c,r=>zR (wC (k:=k) c.1) c.2 r
instance genFinite (k:ℕ):Finite (Gen k):=by
  induction k with
  | zero=>exact inferInstanceAs (Finite Empty)
  | succ k ih=>exact inferInstanceAs (Finite (Option (Gen k)))
instance relFinite (k:ℕ):Finite (Rel k):=by
  induction k with
  | zero=>exact inferInstanceAs (Finite Empty)
  | succ k ih=>exact inferInstanceAs (Finite (Unit⊕(Gen k⊕Rel k)))
lemma qge (k:ℕ):Nat.card (Gen k)=k:=by
  induction k with
  | zero=>simp[Gen]
  | succ k ih=>
    change Nat.card (Option (Gen k))=k+1
    letI:=Fintype.ofFinite (Gen k)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using congrArg (·+1) ih
lemma qcX (k:ℕ):2*Nat.card (Rel k)=k*(k+1):=by
  induction k with
  | zero=>simp[Rel]
  | succ k ih=>
    change 2*Nat.card (Unit⊕(Gen k⊕Rel k))=(k+1)*(k+1+1)
    simp only[Nat.card_sum,Nat.card_unique,qge]
    nlinarith only [ih]
end E1.C1
end
section
namespace E1.C1
open CategoryTheory
abbrev qcM {p k:ℕ} (c:qen p k):=Grp (wC c)
lemma qeq {p:ℕ} (c:qen p 0):Subsingleton (qcM c):=by
  let:IsEmpty (Gen 0):=inferInstanceAs (IsEmpty Empty)
  have h:=PresentedGroup.closure_range_of (Set.range (wC c))
  rw[Set.range_eq_empty (PresentedGroup.of:Gen 0→qcM c),Subgroup.closure_empty] at h
  exact (subsingleton_iff_forall_eq (1:qcM c)).2 (fun g=>
    ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)
lemma qex {p:ℕ} (hp:0< p) (k:ℕ) (c:qen p k):Finite (qcM c):=by
  induction k with
  | zero=>let:=qeq c;infer_instance
  | succ k ih=>
    let:Finite (qcM c.1):=ih c.1
    exact qcS (wC c.1) c.2 hp
lemma qiM {p:ℕ} (hp:0< p) (k:ℕ) (c:qen p k):Nat.card (qcM c)≤ p^k:=by
  induction k with
  | zero=>
    let:=qeq c
    rw[Nat.card_unique,pow_zero]
  | succ k ih=>
    let:Finite (qcM c.1):=qex hp _ _
    exact (qhf (wC c.1) c.2 hp).trans (by
      rw[pow_succ];exact Nat.mul_le_mul_right _ (ih c.1))
lemma qhj {p:ℕ} (hp:p.Prime) (k:ℕ) (G:Type) [Group G] [Finite G]
    (hG:Nat.card G=p^k) :
    ∃ c:qen p k,∃ f:qcM c→*G,Function.Surjective f:=by
  let:Fact p.Prime:=⟨hp⟩
  induction k generalizing G with
  | zero=>
    have hone:Nat.card G=1:=hG.trans (pow_zero _)
    let:Subsingleton G:=(Nat.card_eq_one_iff_unique.mp hone).1
    exact⟨(),1,fun g=>⟨1,Subsingleton.elim _ _⟩⟩
  | succ k ih=>
    obtain⟨u,hz,ho⟩:=qdh hG
    let N:=Subgroup.zpowers u
    let:N.Normal:=qI u hz
    have hQ:=zj hp.pos ho hG
    obtain⟨c,f,hf⟩:=ih (G⧸N) hQ
    obtain⟨j,v,hv⟩:=qfQ (wC c) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      u ho hz (QuotientGroup.ker_mk' N) f hf
    exact⟨(c,j),v,hv⟩
end E1.C1
end
section
namespace E1.C1
open CategoryTheory
variable {p m : ℕ} {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
lemma zb (hp:p.Prime) (hG:IsPGroup p G)
    (N:Subgroup G) [N.Normal] (hd:p∣Nat.card N) :
    ∃ u:G,u∈N∧u∈Subgroup.center G∧orderOf u=p:=by
  let _:Fact p.Prime:=⟨hp⟩
  have hp':=hG.of_equiv ConjAct.toConjAct
  have hone:(1:N)∈MulAction.fixedPoints (ConjAct G) N:=fun _=>smul_one _
  obtain⟨b,hb,hb1⟩:=hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd hone
  let C:=N⊓Subgroup.center G
  have hc:(b:G)∈Subgroup.center G:=by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have h:=congrArg ((↑):N→G) (hb (ConjAct.toConjAct g))
    change g*(b:G)*g⁻¹=b at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hn:Nontrivial C:=(Subgroup.nontrivial_iff_exists_ne_one C).mpr
    ⟨b,⟨b.property,hc⟩,fun e=>hb1 (Subtype.ext e.symm)⟩
  obtain⟨k,hk,hC⟩:=(hG.to_subgroup C).nontrivial_iff_card.mp hn
  obtain⟨u,hu⟩:=exists_prime_orderOf_dvd_card' (G:=C) p (hC▸dvd_pow_self _ (Nat.ne_of_gt hk))
  exact⟨u,u.property.1,u.property.2,(Subgroup.orderOf_coe u).trans hu⟩
omit [Finite G] [Finite Q] in
lemma qU (hp:p.Prime) {e:ℕ} (hG:Nat.card G=p^(m+e))
    (hQ:Nat.card Q=p^m) (f:G→*Q) (hf:Function.Surjective f) :
    Nat.card f.ker=p^e:=by
  apply Nat.mul_left_cancel (n:=p^m) (pow_pos hp.pos _)
  calc
    p^m*Nat.card f.ker=f.ker.index*Nat.card f.ker:=by
      rw[Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf]
      simp[hQ]
    _=Nat.card G:=f.ker.index_mul_card
    _=p^m*p^e:=hG.trans (pow_add _ _ _)
end E1.C1
end
section
namespace BF
open E1.C1
lemma qgv {U V W:Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module Bit U] [Module Bit V] [Module Bit W] [Finite U] [Finite V]
    (f:U→ₗ[Bit] V) (g:V→ₗ[Bit] W) :
    Module.finrank Bit (LinearMap.ker (g.comp f))≤
      Module.finrank Bit (LinearMap.ker g)+Module.finrank Bit (LinearMap.ker f):=by
  let h:(LinearMap.ker (g.comp f))→ₗ[Bit] (LinearMap.ker g):=
    (f.comp (LinearMap.ker (g.comp f)).subtype).codRestrict _ (fun u=>u.property)
  let k:(LinearMap.ker h)→ₗ[Bit] (LinearMap.ker f):={
    toFun:=fun x=>⟨x.val.val,congrArg Subtype.val x.property⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have h₁:=LinearMap.finrank_range_add_finrank_ker h
  have h₂:=Submodule.finrank_le (LinearMap.range h)
  have h₃:=LinearMap.finrank_le_finrank_of_injective (f:=k)
    (show Function.Injective k from fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun z:LinearMap.ker f=>z.val) h)))
  omega
lemma wj {Q Y:Type} [Group Q] [Finite Q] [Group Y] [Finite Y] {m:ℕ}
    (hQ:Nat.card Q=2^m) (j:ℕ) (hY:Nat.card Y=2^(m+j))
    (f:Y→*Q) (hf:Function.Surjective f) (hΦ:f.ker≤ frattini Y) :
    Module.finrank Bit (LinearMap.ker (inflate₃ f))+r₂ Y≤ j*r₁ Q+r₂ Q∧r₁ Y=r₁ Q:=by
  induction j generalizing Y with
  | zero=>
    let i:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hY.trans hQ.symm⟩)
    have hker:LinearMap.ker (inflate₃ i.toMonoidHom)=⊥:=LinearMap.ker_eq_bot.mpr (inflate₃_iso_inj i)
    change Module.finrank Bit (LinearMap.ker (inflate₃ i.toMonoidHom))+_≤_∧_
    have hr:Module.finrank Bit (LinearMap.ker (inflate₃ i.toMonoidHom))=0:=by rw[hker];exact finrank_bot ..
    exact⟨by rw[hr,zero_add,zero_mul,zero_add];exact (r₂_equiv i).le,r₁_equiv i⟩
  | succ j ih=>
    have hsize:=qU Nat.prime_two hY hQ f hf
    obtain⟨u,hu,hz,ho⟩:=zb Nat.prime_two (IsPGroup.of_card hY) f.ker
      (hsize▸dvd_pow_self 2 (Nat.succ_ne_zero j))
    let N:=Subgroup.zpowers u
    let _:N.Normal:=qI u hz
    let q:=QuotientGroup.mk' N
    have hq:=QuotientGroup.mk'_surjective N
    have hN:N≤ f.ker:=Subgroup.zpowers_le.mpr hu
    let F:=QuotientGroup.lift N f hN
    have hF:Function.Surjective F:=fun x=>by obtain⟨a,rfl⟩:=hf x;exact⟨q a,rfl⟩
    have frF:F.ker≤ frattini (Y⧸N):=by
      intro w hw
      obtain⟨a,rfl⟩:=hq w
      exact frattini_le_comap_frattini_of_surjective hq (hΦ (show a∈f.ker from hw))
    have hmiddle:=zj (by decide:0<2) ho (k:=m+j) hY
    obtain⟨upper,rank⟩:=ih hmiddle F hF frF
    have hk:q.ker=N:=QuotientGroup.ker_mk' _
    have hc:Nat.card q.ker=2:=by rw[hk];exact (Nat.card_zpowers u).trans ho
    have hcent:q.ker≤ Subgroup.center Y:=hk.le.trans (Subgroup.zpowers_le.mpr hz)
    obtain⟨one,rank'⟩:=qe3 q hq hcent hc (hk.le.trans (hN.trans hΦ))
    have hcomp:F.comp q=f:=rfl
    let _:Finite (C₃ Q⧸boundaries₃ Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (boundaries₃ Q))
    let _:Finite (C₃ (Y⧸N)⧸boundaries₃ (Y⧸N)):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (boundaries₃ (Y⧸N)))
    have lower:=qgv (inflate₃ F) (inflate₃ q)
    rw[←inflate₃_comp,hcomp] at lower
    change Module.finrank Bit (LinearMap.ker (inflate₃ F))+r₂ (Y⧸N)≤ j*r₁ Q+r₂ Q at upper
    change r₁ (Y⧸N)=r₁ Q at rank
    rw[rank] at one
    rw[Nat.succ_mul]
    exact⟨by omega,rank'.trans rank⟩
end BF
end
section
namespace BF.Elementary
open Cocycle
lemma zP (d:ℕ):Nat.card (Vectors d)=2^d:=by
  change Nat.card (Fin d→Bit)=_
  rw[Nat.card_fun,Nat.card_zmod,Nat.card_fin]
lemma zf (d:ℕ):r₁ (Vectors d)=d:=by
  change Module.finrank Bit (qh (Vectors d))=_
  rw[(characterDual d).finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
private lemma qaO {U:Type} [AddCommGroup U] [Module Bit U] (A:Submodule Bit U) {ι:Type} (B:Module.Basis ι Bit A):LinearIndependent Bit (fun i=>(B i).val):=
  B.linearIndependent.map' A.subtype A.ker_subtype
set_option maxHeartbeats 500000 in
lemma qed {Y:Type} [Group Y] [Finite Y] {d n r:ℕ}
    (hY:Nat.card Y=2^(d+n)) (f:Y→*Vectors d) (hf:Function.Surjective f)
    (hΦ:f.ker≤ frattini Y) (A:Submodule Bit (qh Y)) (hA:Module.finrank Bit A=r)
    (baseClass:H₂ Y) (hr:2< r) :
    Nat.card {x:LinearMap.range (inflate₂ f) // ∀a:A,qN a.val (baseClass+x.val)=0}*2^(d.choose 2)
    ≤ Nat.card (LinearMap.range (inflate₂ f))*2^(3*(d*n+(d*(d-1)/2+d)-r₂ Y)/(r-2)):=by
  classical
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  obtain⟨bound,rank⟩:=wj (zP d) n hY f hf hΦ
  rw[zf,elementary_r₂,Nat.mul_comm n d] at bound
  have kerBd:Module.finrank Bit (LinearMap.ker (inflate₃ f))≤ d*n+(d*(d-1)/2+d)-r₂ Y:=by omega
  let F:=qw f
  have inj:Function.Injective F:=by
    intro a b eq
    apply Subtype.ext;funext x
    obtain⟨y,rfl⟩:=hf x
    exact congrArg (fun χ:qh Y=>χ.val y) eq
  have sur:Function.Surjective F:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank.symm).1 inj
  let B:=(Module.finBasis Bit A).reindex (finCongr hA)
  choose a ha using fun i=>sur (B i).val
  have independent:LinearIndependent Bit a:=by
    apply LinearIndependent.of_comp F
    have eq:F ∘ a=fun i=>(B i).val:=funext ha
    rw[eq]
    exact qaO A B
  have res:=qfh f a independent baseClass hr _ kerBd
  let X:={x:LinearMap.range (inflate₂ f) // ∀z:A,qN z.val (baseClass+x.val)=0}
  let T:={x:LinearMap.range (inflate₂ f) // ∀i,qN (qw f (a i)) (baseClass+x.val)=0}
  let incl (x:X):T:=⟨x.val,fun i=>by change qN (F (a i)) _=0;rw[ha];exact x.property (B i)⟩
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective incl (fun x z h=>Subtype.ext (congrArg (fun v:T=>v.val) h)))).trans res
end BF.Elementary
end
section
namespace BF
private def qX (b r:ℕ):ℕ:=∏i∈Finset.range r,(b-2^i)
private lemma qiv (b r:ℕ):qX b r≤ b^r:=by
  have h:=Finset.prod_le_prod' (s:=Finset.range r) (f:=fun i=>b-2^i) (g:=fun _=>b)
    (fun i _=>Nat.sub_le _ _)
  simpa [qX] using h
private lemma qhq (b r:ℕ) (h:2^r≤ b) :
    b^r*b≤ qX b r*b+(2^r-1)*b^r:=by
  induction r with
  | zero=>simp[qX]
  | succ r ih=>
    have hr:2^r≤ b:=(Nat.pow_le_pow_right (by decide) (Nat.le_succ r)).trans h
    have hb:=Nat.sub_add_cancel hr
    have hp:=qiv b r
    have hi:=Nat.mul_le_mul_right b (ih hr)
    have hu:=Nat.mul_le_mul_right (2^r*b) hp
    have he₁:=Nat.sub_add_cancel (show 1≤2^r from Nat.two_pow_pos _)
    have he₂:=Nat.sub_add_cancel (show 1≤2^(r+1) from Nat.two_pow_pos _)
    have hfac:qX b (r+1)=qX b r*(b-2^r):=Finset.prod_range_succ ..
    simp only[hfac,pow_succ]
    rw[pow_succ] at he₂
    nlinarith only [hi,hu,congrArg (fun t=>t*(qX b r*b)) hb,
      congrArg (fun t=>t*(b^r*b)) he₁,congrArg (fun t=>t*(b^r*b)) he₂]
lemma qgX (k r:ℕ) (hr:r≤ k) :
    2^(k*r)≤4*(∏i:Fin r,(2^k-2^i.val)):=by
  rw[Fin.prod_univ_eq_prod_range (fun i:ℕ=>2^k-2^i) r]
  change 2^(k*r)≤4*qX (2^k) r
  rw[pow_mul]
  cases r with
  | zero=>simp[qX]
  | succ n=>
    let b:=2^k
    have hd:2^n*2≤ b:=by simpa only [pow_succ] using (Nat.pow_le_pow_right (n:=2) (by decide) hr)
    have hl:=qhq b n (by omega)
    have hx:=Nat.sub_add_cancel (show 1≤2^n from Nat.two_pow_pos _)
    have hh:b^n*b≤2*(qX b n)*b:=by
      nlinarith only [hl,Nat.mul_le_mul_right (b^n) hd,congrArg (fun t=>t*b^n) hx]
    have hb:0< b:=by dsimp[b];positivity
    have half:b^n≤2*qX b n:=(Nat.le_of_mul_le_mul_right hh hb)
    have step:b≤2*(b-2^n):=by omega
    have hprod:=Nat.mul_le_mul half step
    have hfac:qX b (n+1)=qX b n*(b-2^n):=Finset.prod_range_succ ..
    change b^(n+1)≤_
    rw[pow_succ,hfac]
    nlinarith only [hprod]
end BF
end
section
namespace BF
open Finset
abbrev zJ (k r:ℕ):=∏i:Fin r,(2^k-2^i.val)
lemma qcm {X T:Type*} [Finite X] [AddCommGroup T] [Module Bit T] [Finite T]
    (S:X→Submodule Bit T) {r a M B:ℕ} (hr:r≤ a) (had:a≤ Module.finrank Bit T)
    (test:∀v:Fin r→T,LinearIndependent Bit v→
      Nat.card {x:X // ∀i,v i∈S x}*M≤ B) :
    Nat.card {x:X // a≤ Module.finrank Bit (S x)}*zJ a r*M≤
      zJ (Module.finrank Bit T) r*B:=by
  classical
  let Good:={x:X // a≤ Module.finrank Bit (S x)}
  let Frames:={v:Fin r→T // LinearIndependent Bit v}
  let _:=Fintype.ofFinite Good
  let _:=Fintype.ofFinite Frames
  let R (x:Good) (v:Frames):=∀i,v.val i∈S x.val
  let left (x:Good):=(univ:Finset Frames).bipartiteAbove R x
  let right (v:Frames):=(univ:Finset Good).bipartiteBelow R v
  have lower (x:Good):zJ a r≤(left x).card:=by
    let U:=S x.val
    let f (v:{u:Fin r→U // LinearIndependent Bit u}):left x:=
      ⟨⟨fun i=>(v.val i).val,v.property.map' _ U.ker_subtype⟩,mem_filter.mpr ⟨mem_univ _,fun i=>(v.val i).property⟩⟩
    have hi:Function.Injective f:=by
      intro u v h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrArg (fun z:left x=>z.val.val i) h)
    have le:=Nat.card_le_card_of_injective f hi
    rw[card_linearIndependent (hr.trans x.property),ZMod.card,Nat.card_eq_finsetCard] at le
    exact (prod_le_prod' (fun (i:Fin r) _=> Nat.sub_le_sub_right (Nat.pow_le_pow_right (n:=2) (by decide) x.property) (2^i.val))).trans le
  have upper (v:Frames):(right v).card*M≤ B:=by
    let f (x:right v):{z:X // ∀i,v.val i∈S z}:=
      ⟨x.val.val,(mem_filter.mp x.property).2⟩
    have hi:Function.Injective f:=fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun t:{z:X // ∀i,v.val i∈S z}=>t.val) h))
    have le:=Nat.card_le_card_of_injective f hi
    rw[Nat.card_eq_finsetCard] at le
    exact (Nat.mul_le_mul_right _ le).trans (test v.val v.property)
  have left_sum:=(Finset.univ:Finset Good).card_nsmul_le_sum _ _ (fun x _=> lower x)
  have right_sum:=(Finset.univ:Finset Frames).sum_le_card_nsmul _ _ (fun v _=>upper v)
  have lenses:(∑x:Good,(left x).card)=(∑v:Frames,(right v).card):=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  simp only[nsmul_eq_mul,card_univ] at left_sum right_sum
  rw[←sum_mul,←lenses] at right_sum
  have goal:=(Nat.mul_le_mul_right M left_sum).trans right_sum
  rw[←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at goal
  simpa only [Nat.cast_id,Frames,Good,card_linearIndependent (hr.trans had),ZMod.card,zJ] using goal
end BF
end
section
namespace BF
open Cocycle
variable {G : Type*} [Group G]
def qeo (v:H₂ G):qh G→ₗ[Bit] (C₃ G⧸boundaries₃ G) where
  toFun a:=qN a v
  map_add' a b:=by
    induction v using Submodule.Quotient.induction_on with
    | _ u=>
      change (boundaries₃ G).mkQ _=(boundaries₃ G).mkQ _+(boundaries₃ G).mkQ _
      rw[←map_add];congr 1;funext x y z
      change (a.val x+b.val x)*u.val.val y z=a.val x*u.val.val y z+b.val x*u.val.val y z
      rw[add_mul]
  map_smul' k a:=by
    induction v using Submodule.Quotient.induction_on with
    | _ u=>
      change (boundaries₃ G).mkQ _=k•(boundaries₃ G).mkQ _
      rw[←map_smul];congr 1;funext x y z
      change (k*a.val x)*u.val.val y z=k*(a.val x*u.val.val y z)
      rw[mul_assoc]
noncomputable def wo (v:H₂ G):=Module.finrank Bit (LinearMap.ker (qeo v))
lemma w9 (c:Cocycle G):wo (qT c)=Module.finrank Bit (qdU c):=by
  have eq:qeo (qT c)=z4 c:=LinearMap.ext (z7 c)
  rw[wo,eq]
end BF
end
section
namespace BF.Elementary
open Cocycle
lemma qeT {Y:Type} [Group Y] [Finite Y] {d n:ℕ}
    (hY:Nat.card Y=2^(d+n)) (f:Y→*Vectors d) (hf:Function.Surjective f)
    (hΦ:f.ker≤ frattini Y) (hd:1≤ d) (baseClass:H₂ Y) :
    Nat.card {x:LinearMap.range (inflate₂ f) // 0< wo (baseClass+x.val)}*2^(d*(d-1)/2+d)≤
      (2^d-1)*(Nat.card (LinearMap.range (inflate₂ f))*2^(d*n+(d*(d-1)/2+d)-r₂ Y)):=by
  classical
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  obtain⟨bound,rank⟩:=wj (zP d) n hY f hf hΦ
  rw[zf,elementary_r₂,Nat.mul_comm n d] at bound
  have dY:Module.finrank Bit (qh Y)=d:=rank.trans (zf d)
  let K₀:=d*n+(d*(d-1)/2+d)-r₂ Y
  have kBd:Module.finrank Bit (LinearMap.ker (inflate₃ f))≤ K₀:=by dsimp[K₀];omega
  have inj:Function.Injective (qw f):=by
    intro a b eq;apply Subtype.ext;funext x;obtain⟨y,rfl⟩:=hf x
    exact congrArg (fun h:qh Y=>h.val y) eq
  have sur:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank.symm).1 inj
  let L:=LinearMap.range (inflate₂ f)
  let S (x:L):=LinearMap.ker (qeo (baseClass+x.val))
  have h:=qcm S (r:=1) (a:=1) le_rfl (dY▸hd)
    (M:=2^(r₂ (Vectors d))) (B:=Nat.card L*2^K₀) (by
      intro v hv
      obtain⟨a,ha⟩:=sur (v 0)
      have an:a≠0:=fun eq=>hv.ne_zero 0 (ha.symm.trans (eq▸map_zero _))
      let I:={x:L // ∀i,v i∈S x}
      let T:={x:L // qN (qw f a) (baseClass+x.val)=0}
      let m (x:I):T:=⟨x.val,by rw[ha];exact x.property 0⟩
      have lower:=Nat.card_le_card_of_injective m (fun x y eq=>Subtype.ext (congrArg (fun z:T=>z.val) eq))
      exact (Nat.mul_le_mul_right _ lower).trans (qd3 f a an baseClass _ kBd))
  simpa only [S,wo,Nat.succ_le_iff,zJ,Fin.prod_univ_one,Fin.val_zero,pow_zero,
    dY,elementary_r₂,one_pow,show 2^1-1=1 by decide,mul_one] using h
end BF.Elementary
end
section
namespace BF.Elementary
open Cocycle
def qiU {Y:Type*} [Group Y] (v:H₂ Y):=∃a:qh Y,(qjk Y-qN a) v=0
def exceptional {Y:Type*} [Group Y] (v:H₂ Y):=0< wo v∨qiU v
lemma qih {Y:Type*} [Group Y] (c:Cocycle Y) :
    qiU (qT c)↔vR c=1:=by
  rw[qfj]
  constructor
  · rintro⟨a,ha⟩
    refine ⟨a,?_⟩
    exact (sub_eq_zero.mp (show wG c-z4 c a=0 from by
      rw[←qbF,←z7];exact ha)).symm
  · rintro⟨a,ha⟩
    refine ⟨a,?_⟩
    change qjk Y (qT c)-qN a (qT c)=0
    rw[sub_eq_zero,qbF]
    exact ha.symm.trans (z7 c a).symm
lemma qfW {Y:Type*} [Group Y] (c:Cocycle Y) :
    exceptional (qT c)↔0< Module.finrank Bit (qdU c)∨vR c=1:=by
  rw[exceptional,w9,qih]
end BF.Elementary
end
section
namespace E1.C1
variable {I J : Type} {p : ℕ}
def zx (w:FreeGroup I):FreeGroup (Option I)→*FreeGroup I:=
  FreeGroup.lift (fun o=>o.elim w FreeGroup.of)
def wY (R:J→FreeGroup I) (c:J→Fin p) (w:FreeGroup I) :
    Unit⊕(I⊕J)→FreeGroup I:=fun r=>zx w (zR R c r)
def qgd (R:J→FreeGroup I) (c:J→Fin p) (w:FreeGroup I) :
    Lift R c→*Grp (wY R c w):=
  PresentedGroup.map (zx w) (by rintro _ ⟨r,rfl⟩;exact⟨r,rfl⟩)
lemma qid (R:J→FreeGroup I) (c:J→Fin p) (w:FreeGroup I) (a:FreeGroup (Option I)) :
    qgd R c w (PresentedGroup.mk _ a)=PresentedGroup.mk _ (zx w a):=rfl
lemma qg2 (R:J→FreeGroup I) (c:J→Fin p) (w:FreeGroup I) :
    Function.Surjective (qgd R c w):=by
  have hinv:(zx w).comp (FreeGroup.map some)=MonoidHom.id _:=
    FreeGroup.ext_hom _ _ (fun i=>by simp[zx])
  intro x
  obtain⟨a,rfl⟩:=PresentedGroup.mk_surjective _ x
  refine ⟨PresentedGroup.mk _ (FreeGroup.map some a),?_⟩
  rw[qid]
  exact congrArg (PresentedGroup.mk _) (DFunLike.congr_fun hinv a)
end E1.C1
end
section
namespace E1.C1.S1
abbrev Twist (r:ℕ):={c:Fin r→Fin 2 // c≠0}
lemma qgi {r:ℕ} (c:Twist r):∃ j,(c.val j).val=1:=by
  by_contra! h
  apply c.property
  funext j
  apply Fin.ext
  change (c.val j).val=0
  have:=h j
  have:=(c.val j).isLt
  omega
noncomputable def vz {r:ℕ} (c:Twist r):Fin r:=(qgi c).choose
lemma qhO {r:ℕ} (c:Twist r):(c.val (vz c)).val=1:=(qgi c).choose_spec
abbrev Kept (d:ℕ) {r:ℕ} (c:Twist r):=Unit⊕(Fin d⊕{j:Fin r // j≠vz c})
lemma qhe (d:ℕ) {r:ℕ} (c:Twist r):Fintype.card (Kept d c)=r+d:=by
  classical
  have h:=(vz c).isLt
  change Fintype.card (Unit⊕(Fin d⊕{j:Fin r // ¬j=vz c}))=_
  rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype_compl]
  simp only[Fintype.card_unit,Fintype.card_fin,Fintype.card_subtype_eq]
  omega
def qhP {d r:ℕ} (c:Twist r):Kept d c→Unit⊕(Fin d⊕Fin r)
  | .inl u=>.inl u
  | .inr (.inl i)=>.inr (.inl i)
  | .inr (.inr j)=>.inr (.inr j.val)
noncomputable def zZ {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    Fin (r+d)→FreeGroup (Fin d):=fun j=>
  wY R c.val (R (vz c)) (qhP c ((Fintype.equivFinOfCardEq (qhe d c)).symm j))
lemma qgr {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    wY R c.val (R (vz c)) (.inr (.inr (vz c)))=1:=by
  have h:(zx (R (vz c))).comp (FreeGroup.map some)=MonoidHom.id _:=
    FreeGroup.ext_hom _ _ (fun i=>by simp[zx])
  have inc (w:FreeGroup (Fin d)):zx (R (vz c)) (FreeGroup.map some w)=w:=
    DFunLike.congr_fun h w
  simp only[wY,zR,qhO,pow_one,map_mul,map_inv,inc]
  simp[zx]
lemma qg3 {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    Subgroup.normalClosure (Set.range (wY R c.val (R (vz c)))) =
      Subgroup.normalClosure (Set.range (zZ R c)):=by
  let e:=Fintype.equivFinOfCardEq (qhe d c)
  have mem (j:Kept d c):wY R c.val (R (vz c)) (qhP c j)∈
      Subgroup.normalClosure (Set.range (zZ R c)):=by
    apply Subgroup.subset_normalClosure
    exact⟨e j,by simp[zZ,e]⟩
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    rcases j with u|(i|j)
    · exact mem (.inl u)
    · exact mem (.inr (.inl i))
    · by_cases he:j=vz c
      · subst j;rw[qgr];exact Subgroup.one_mem _
      · exact mem (.inr (.inr ⟨j,he⟩))
  · apply Subgroup.normalClosure_mono
    rintro _ ⟨j,rfl⟩
    exact⟨_,rfl⟩
noncomputable def qhM {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    Grp (wY R c.val (R (vz c)))≃*Grp (zZ R c):=
  QuotientGroup.quotientMulEquivOfEq (qg3 R c)
noncomputable def qdP {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    Lift R c.val→*Grp (zZ R c):=(qhM R c).toMonoidHom.comp (qgd R c.val (R (vz c)))
lemma w8 {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) :
    Function.Surjective (qdP R c):=(qhM R c).surjective.comp (qg2 R c.val (R (vz c)))
lemma qhu {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) [Finite (Grp R)] :
    Finite (Grp (zZ R c)):=by
  let _:=qcS R c.val (by decide)
  exact Finite.of_surjective _ (w8 R c)
lemma qiK {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) (c:Twist r) [Finite (Grp R)] :
    Nat.card (Grp (zZ R c))≤ Nat.card (Grp R)*2:=by
  let _:=qcS R c.val (by decide)
  exact (Nat.card_le_card_of_surjective _ (w8 R c)).trans (qhf R c.val (by decide))
end E1.C1.S1
end
section
namespace E1.C1.S1
open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {d r : ℕ}
omit [Finite H] in
lemma qgh {F:Type} [Group F] (q:G→*H) (hΦ:q.ker≤ frattini G)
    (x:F→*G) (h:Function.Surjective (q.comp x)):Function.Surjective x:=by
  apply MonoidHom.range_eq_top.mp
  apply frattini_nongenerating
  apply top_unique
  intro g _
  obtain⟨w,hw⟩:=h (q g)
  have hd:g*(x w)⁻¹∈q.ker:=by
    change q (g*(x w)⁻¹)=1
    rw[map_mul,map_inv,←show q (x w)=q g from hw,mul_inv_cancel]
  have h':=(x.range⊔frattini G).mul_mem (show g*(x w)⁻¹∈x.range⊔frattini G from (show frattini G≤ x.range⊔frattini G from le_sup_right) (hΦ hd))
    (show x w∈x.range⊔frattini G from (show x.range≤ x.range⊔frattini G from le_sup_left) ⟨w,rfl⟩)
  simpa using h'
omit [Finite H] in
lemma vD (R:Fin r→FreeGroup (Fin d)) (g:Grp R→*H)
    (hg:Function.Surjective g) (no_epi:∀v:Grp R→*G,¬Function.Surjective v)
    (q:G→*H) (hq:Function.Surjective q) (hΦ:q.ker≤ frattini G)
    (u:G) (ho:orderOf u=2) (hz:u∈Subgroup.center G) (hker:q.ker=Subgroup.zpowers u) :
    ∃ c:Twist r,∃ v:Grp (zZ R c)→*G,Function.Surjective v:=by
  classical
  choose x hx using (fun i:Fin d=>hq (g (PresentedGroup.of i)))
  let X:=FreeGroup.lift x
  have hcomp:q.comp X=g.comp (PresentedGroup.mk (Set.range R)):=
    FreeGroup.ext_hom _ _ (fun i=>by simpa [X,PresentedGroup.of] using hx i)
  have hX:Function.Surjective X:=qgh q hΦ X (hcomp▸hg.comp (PresentedGroup.mk_surjective _))
  have hmem (j:Fin r):X (R j)∈Subgroup.zpowers u:=by
    rw[←hker,MonoidHom.mem_ker]
    change (q.comp X) (R j)=1
    rw[hcomp,MonoidHom.comp_apply,qbo,map_one]
  have twist (j:Fin r):∃ a:Fin 2,X (R j)=u^a.val:=by
    obtain⟨v,hv,he⟩:=Finset.mem_image.mp ((isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hmem j))
    exact⟨⟨v,ho▸Finset.mem_range.mp hv⟩,he.symm⟩
  choose c hc using twist
  have hne:c≠0:=by
    intro h
    have hrels:∀ w∈Set.range R,X w=1:=by
      rintro w ⟨j,rfl⟩
      rw[hc,h];exact pow_zero _
    let v:Grp R→*G:=QuotientGroup.lift _ X (Subgroup.normalClosure_le_normal hrels)
    have hv:Function.Surjective v:=by
      intro a
      obtain⟨w,rfl⟩:=hX a
      exact⟨PresentedGroup.mk _ w,rfl⟩
    exact no_epi v hv
  let t:Twist r:=⟨c,hne⟩
  have hw:X (R (vz t))=u:=by rw[hc,show (c (vz t)).val=1 from qhO t,pow_one]
  let Y:=X.comp (zx (R (vz t)))
  have hy:Y.comp (FreeGroup.map some)=X:=FreeGroup.ext_hom _ _ (fun i=>by simp[Y,X,zx])
  have hy0:Y (FreeGroup.of none)=u:=by simpa [Y,zx] using hw
  have hrels (j:Unit⊕(Fin d⊕Fin r)):Y (zR R c j)=1:=by
    rcases j with _|(i|j)
    · simpa only [zR,map_pow,hy0,←ho] using pow_orderOf_eq_one u
    · rw[zR,map_commutatorElement,hy0,commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hz _).symm
    · have hY:Y (FreeGroup.map some (R j))=X (R j):=DFunLike.congr_fun hy (R j)
      rw[zR,map_mul,map_inv,map_pow,hy0,hY,hc,mul_inv_cancel]
  have hrels':∀ w∈Set.range (zZ R t),X w=1:=by
    rintro _ ⟨j,rfl⟩
    exact hrels _
  let v:Grp (zZ R t)→*G:=QuotientGroup.lift _ X (Subgroup.normalClosure_le_normal hrels')
  refine ⟨t,v,?_⟩
  intro a
  obtain⟨w,rfl⟩:=hX a
  exact⟨PresentedGroup.mk _ w,rfl⟩
lemma qif (R:Fin r→FreeGroup (Fin d)) [Finite (Grp R)] (g:Grp R→*H)
    (hg:Function.Surjective g) (hcard:Nat.card (Grp R)< Nat.card G)
    (q:G→*H) (hq:Function.Surjective q) (hΦ:q.ker≤ frattini G)
    (u:G) (ho:orderOf u=2) (hz:u∈Subgroup.center G) (hker:q.ker=Subgroup.zpowers u) :
    ∃ c:Twist r,∃ v:Grp (zZ R c)→*G,Function.Surjective v:=
  vD R g hg (fun v hv=>hcard.not_ge (Nat.card_le_card_of_surjective v hv))
    q hq hΦ u ho hz hker
end E1.C1.S1
end
section
namespace E1.C1.S1
open CategoryTheory
def qbR (d r:ℕ):ℕ→ℕ
  | 0=>r
  | j+1=>qbR d r j+d
def zn (d r:ℕ):ℕ→Type
  | 0=>Unit
  | j+1=>zn d r j×Twist (qbR d r j)
lemma qiS (d r j:ℕ):qbR d r j=r+j*d:=by
  induction j with
  | zero=>simp[qbR]
  | succ j ih=>simp[qbR,ih,Nat.succ_mul,Nat.add_assoc]
noncomputable def run {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) :
    {j:ℕ}→zn d r j→Fin (qbR d r j)→FreeGroup (Fin d)
  | 0,_=>R
  | _+1,c=>zZ (run R c.1) c.2
lemma qdW {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) [Finite (Grp R)]
    (j:ℕ) (c:zn d r j):Finite (Grp (run R c)):=by
  induction j with
  | zero=>exact inferInstanceAs (Finite (Grp R))
  | succ j ih=>
    let _:=ih c.1
    exact qhu (run R c.1) c.2
lemma qhN {d r:ℕ} (R:Fin r→FreeGroup (Fin d)) [Finite (Grp R)]
    (j:ℕ) (c:zn d r j):Nat.card (Grp (run R c))≤ Nat.card (Grp R)*2^j:=by
  induction j with
  | zero=>rw[pow_zero,Nat.mul_one];exact Nat.le_refl _
  | succ j ih=>
    let _:=qdW R j c.1
    exact (qiK (run R c.1) c.2).trans ((Nat.mul_le_mul_right 2 (ih c.1)).trans (by rw[pow_succ,Nat.mul_assoc]))
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
omit [Finite Q] in
lemma qgx (R:Fin r→FreeGroup (Fin d)) [Finite (Grp R)] (hR:Nat.card (Grp R)=2^m)
    (q0:Grp R→*Q) (hq0:Function.Surjective q0) (hQ:Nat.card Q=2^m)
    (j:ℕ) (hG:Nat.card G=2^(m+j)) (f:G→*Q) (hf:Function.Surjective f)
    (hΦ:f.ker≤ frattini G) :
    ∃ c:zn d r j,∃ v:Grp (run R c)→*G,Function.Surjective v:=by
  induction j generalizing G with
  | zero=>
    let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans hQ.symm⟩)
    exact⟨(),e.symm.toMonoidHom.comp q0,e.symm.surjective.comp hq0⟩
  | succ j ih=>
    have hsize:=qU Nat.prime_two hG hQ f hf
    obtain⟨u,hu,hz,ho⟩:=zb Nat.prime_two (IsPGroup.of_card hG) f.ker
      (hsize▸dvd_pow_self 2 (Nat.succ_ne_zero j))
    let N:=Subgroup.zpowers u
    let _:N.Normal:=qI u hz
    let π:=QuotientGroup.mk' N
    have hπ:=QuotientGroup.mk'_surjective N
    have hN:N≤ f.ker:=Subgroup.zpowers_le.mpr hu
    let F:=QuotientGroup.lift N f hN
    have ontoF:Function.Surjective F:=fun x=>by
      obtain⟨a,rfl⟩:=hf x
      exact⟨π a,rfl⟩
    have frF:F.ker≤ frattini (G⧸N):=by
      intro w hw
      obtain⟨a,rfl⟩:=hπ w
      exact (frattini_le_comap_frattini_of_surjective hπ) (hΦ (show a∈f.ker from hw))
    have cardQ:=zj (by decide:0<2) ho (k:=m+j) hG
    obtain⟨c,g,hg⟩:=ih cardQ F ontoF frF
    let _:=qdW R j c
    have hc:Nat.card (Grp (run R c))< Nat.card G:=by
      have h:=qhN R j c
      rw[hR,←pow_add] at h
      rw[hG]
      exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hk:π.ker≤ frattini G:=(QuotientGroup.ker_mk' N).le.trans (hN.trans hΦ)
    obtain⟨t,w,hw⟩:=qif (run R c) g hg hc π hπ hk u ho hz (QuotientGroup.ker_mk' N)
    exact⟨(c,t),w,hw⟩
end E1.C1.S1
end
section
namespace E1.J1
abbrev Bit:=ZMod 2
abbrev V (s:ℕ):=Fin s→Bit
abbrev W (q s:ℕ):=V q×V s
abbrev Pair (n:ℕ):=(i:Fin n)×Fin i.val
abbrev Old (q n:ℕ):=Pair q⊕(Fin q×Fin n)
abbrev vA (q n s:ℕ):=(Old q n→W q s)×(Pair n→W q s)
abbrev Code (q n s:ℕ):=(Old q n→W q s)×(Pair n→V s)
variable {q n s : ℕ}
def qf8 (a:vA q n s):Code q n s:=(a.1,fun ij=>(a.2 ij).2)
def qji (a:vA q n s) (c:Fin q) (i:Fin n):W q s:=a.1 (.inr (c,i))
def low (ij:Pair n):Fin n:=⟨ij.2.val,lt_trans ij.2.isLt ij.1.isLt⟩
def compatible (core:W q s→+V q) (outside:Fin n→W q s→+Bit)
    (a:vA q n s):Prop:=
  ∀ ij:Pair n,∀ c:Fin q,core (a.2 ij) c =
    outside ij.1 (qji a c (low ij)) - outside (low ij) (qji a c ij.1)
lemma qfK (core:W q s→+V q)
    (h:Function.Injective (fun v:V q=>core (v,0)))
    {u v:W q s} (hs:u.2=v.2) (hc:core u=core v):u=v:=by
  apply Prod.ext _ hs
  apply h
  have hu:u=(u.1,0)+(0,u.2):=by simp
  have hv:v=(v.1,0)+(0,v.2):=by simp
  calc
    core (u.1,0)=core u - core (0,u.2):=by conv=>rhs;rw[hu,map_add];simp
    _=core v - core (0,v.2):=by rw[hc,hs]
    _=core (v.1,0):=by conv=>lhs;rw[hv,map_add];simp
lemma qf5 (core:W q s→+V q) (outside:Fin n→W q s→+Bit)
    (h:Function.Injective (fun v:V q=>core (v,0)))
    {a b:vA q n s} (ha:compatible core outside a) (hb:compatible core outside b)
    (e:qf8 a=qf8 b):a=b:=by
  have hOld:a.1=b.1:=congrArg (fun w:Code q n s=>w.1) e
  have hRest:∀ ij,(a.2 ij).2=(b.2 ij).2:=congrFun (congrArg (fun w:Code q n s=>w.2) e)
  apply Prod.ext hOld
  funext ij
  apply qfK core h (hRest ij)
  funext c
  rw[ha ij c,hb ij c]
  simp only[qji,hOld]
lemma qiL (q n s:ℕ) :
    Nat.card (Code q n s)*2^(q*(n*(n-1)/2))=Nat.card (vA q n s):=by
  change Nat.card ((Old q n→W q s)×(Pair n→V s))*_ =
    Nat.card ((Old q n→W q s)×(Pair n→W q s))
  rw[Nat.card_prod,Nat.card_prod,Nat.mul_assoc]
  apply congrArg (Nat.card (Old q n→W q s)*·)
  simp only[W,V,Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_zmod,
    ← pow_add,← pow_mul,E1G.F1.zz n]
  congr 1
  ring
lemma qee (core:W q s→+V q) (outside:Fin n→W q s→+Bit)
    (h:Function.Injective (fun v:V q=>core (v,0))) :
    Nat.card {a:vA q n s // compatible core outside a}*2^(q*(n*(n-1)/2))
      ≤ Nat.card (vA q n s):=by
  have he:Function.Injective (fun a:{a:vA q n s // compatible core outside a}=>qf8 a.val):=
    fun a b hab=>Subtype.ext (qf5 core outside h a.property b.property hab)
  simpa only [qiL] using Nat.mul_le_mul_right (2^(q*(n*(n-1)/2))) (Nat.card_le_card_of_injective _ he)
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {G : Type*} [Group G]
def vY (G:Type*) [Group G]:Prop:=
  ∀ a b c:G,⁅⁅a,b⁆,c⁆∈Subgroup.center G
private lemma qa3 (a:G) {v:G} (hv:v∈Subgroup.center G):a*v*a⁻¹=v:=by
  rw[Subgroup.mem_center_iff.mp hv a,mul_inv_cancel_right]
private lemma qcJ {v:G} (hv:v∈Subgroup.center G) (b c:G) :
    ⁅v*b,c⁆=⁅b,c⁆:=by
  have h₁:=(Subgroup.mem_center_iff.mp hv ⁅b,c⁆).symm
  have h₂:Commute v c:=(Subgroup.mem_center_iff.mp hv c).symm
  rw[commutatorElement_mul_left_eq_conj_mul,h₁,mul_inv_cancel_right,h₂.commutator_eq,mul_one]
private lemma qaa (H:vY G) (a b c:G) :
    ⁅⁅a⁻¹,b⁆,c⁆=⁅⁅b,a⁆,c⁆:=by
  have h:⁅a⁻¹,⁅b,a⁆⁆∈Subgroup.center G:=by
    rw[← commutatorElement_inv]
    exact (Subgroup.center G).inv_mem (H b a a⁻¹)
  have he:a⁻¹*⁅b,a⁆*a=⁅a⁻¹,⁅b,a⁆⁆*⁅b,a⁆:=by
    rw[commutatorElement_def (a⁻¹) ⁅b,a⁆]
    group
  rw[commutatorElement_inv_left,he,qcJ h]
lemma qhm (H:vY G) (x y z:G) :
    ⁅⁅x,y⁆,z⁆*⁅⁅z,x⁆,y⁆*⁅⁅y,z⁆,x⁆=1:=by
  have h:=conj_commutatorElement_left_commutatorElement_mul y x z
  rw[qaa H y x z,qaa H z y x,qaa H x z y] at h
  have hg:y*⁅⁅x,y⁆,z⁆*y⁻¹*(z*⁅⁅y,z⁆,x⁆*z⁻¹)*(x*⁅⁅z,x⁆,y⁆*x⁻¹)=1:=by
    simpa only [mul_assoc] using h
  rw[qa3 y (H x y z),qa3 z (H y z x),qa3 x (H z x y)] at hg
  have hc:=Subgroup.mem_center_iff.mp (H y z x) ⁅⁅z,x⁆,y⁆
  simpa only [mul_assoc,hc] using hg
private lemma qh7 (H:vY G) (a b c:G) :
    ⁅⁅b,a⁆,c⁆=⁅⁅a,b⁆,c⁆⁻¹:=by
  rw[← commutatorElement_inv a b,commutatorElement_inv_left]
  rw[← commutatorElement_inv ⁅a,b⁆ c]
  have h:=(Subgroup.center G).inv_mem (H a b c)
  simpa using qa3 (⁅a,b⁆⁻¹) h
lemma qa4 (H:vY G) (x y z:G) :
    ⁅⁅y,z⁆,x⁆=⁅⁅x,z⁆,y⁆*⁅⁅x,y⁆,z⁆⁻¹:=by
  have hc:=qhm H x y z
  rw[qh7 H x z y] at hc
  exact (eq_inv_of_mul_eq_one_right hc).trans (by simp)
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {G : Type*} [Group G]
lemma zr {K:Type*} [Group K] (f:G→*K) (hf:Function.Surjective f) (n:ℕ) :
    ((⊤:Subgroup G).lowerCentralSeries n).map f=(⊤:Subgroup K).lowerCentralSeries n:=by
  rw[Subgroup.map_lowerCentralSeries,← MonoidHom.range_eq_map,MonoidHom.range_eq_top_of_surjective f hf]
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {G : Type*} [Group G]
abbrev qj (G:Type*) [Group G]:=(⊤:Subgroup G).lowerCentralSeries 1
def qc (x y:G):qj G:=
  ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
end E1.J1
end
section
namespace FrattiniSurvival
open scoped commutatorElement
private lemma qeE {E:Type*} [Group E] (x y:E)
    (hx:x*x∈Subgroup.center E) (hc:⁅x,y⁆∈Subgroup.center E) :
    ⁅x,y⁆*⁅x,y⁆=1:=by
  have h:⁅x*x,y⁆=1:=commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hx y).symm
  rw[commutatorElement_mul_left_eq_conj_mul,Subgroup.mem_center_iff.mp hc x,
    mul_inv_cancel_right] at h
  exact h
lemma qei {E:Type*} [Group E]
    (hcomm:commutator E≤ Subgroup.center E) (hsq:∀ x:E,x*x∈Subgroup.center E) :
    ∀ w∈commutator E,w*w=1:=by
  let z:Subgroup E:={
    carrier:={w|w∈Subgroup.center E∧w*w=1}
    one_mem':=⟨Subgroup.one_mem _,one_mul _⟩
    mul_mem':=by
      rintro u v ⟨hu,hus⟩ ⟨hv,hvs⟩
      refine ⟨Subgroup.mul_mem _ hu hv,?_⟩
      change (u*v)*(u*v)=1
      calc (u*v)*(u*v)=(u*u)*(v*v):=by
             calc (u*v)*(u*v)=u*(v*u)*v:=by group
                  _=u*(u*v)*v:=by rw[Subgroup.mem_center_iff.mp hu v]
                  _=_:=by group
           _=1:=by rw[hus,hvs,one_mul]
    inv_mem':=by
      rintro w ⟨hw,hs⟩
      exact⟨Subgroup.inv_mem _ hw,by change w⁻¹*w⁻¹=1;rw[←mul_inv_rev,hs,inv_one]⟩ }
  have hz:commutator E≤ z:=by
    rw[commutator_eq_closure]
    apply (Subgroup.closure_le _).mpr
    intro _ hg
    obtain⟨u,v,rfl⟩:=mem_commutatorSet_iff.mp hg
    have hc:⁅u,v⁆∈Subgroup.center E:=hcomm
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
    exact⟨hc,qeE u v (hsq u) hc⟩
  intro w hw
  exact (hz hw).2
end FrattiniSurvival
end
section
namespace E1.J1
open scoped commutatorElement
abbrev C₂:=Multiplicative Bit
private noncomputable def qhi {X Y Z:Type*} [Group X] [Group Y] [Group Z]
    (f:X→*Y) (hf:Function.Surjective f) (g:X→*Z) (hk:f.ker≤ g.ker):Y→*Z:=
  f.liftOfSurjective hf ⟨g,hk⟩
private lemma qdO {X Y Z:Type*} [Group X] [Group Y] [Group Z]
    (f:X→*Y) (hf:Function.Surjective f) (g:X→*Z) (hk:f.ker≤ g.ker) (x:X) :
    qhi f hf g hk (f x)= g x:=by
  have h:=(f.liftOfSurjective hf).left_inv (⟨g,hk⟩:{g:X→*Z // f.ker≤ g.ker})
  exact congrArg (fun u:{g:X→*Z // f.ker≤ g.ker}=>u.val x) h
lemma qbZ {U V Q R B:Type*} [Group U] [Group V] [Group Q] [Group R] [CommGroup B]
    (f:U→*Q) (hf:Function.Surjective f) (g:V→*R) (hg:Function.Surjective g)
    (a:U→*(V→*B)) (hk₁:f.ker≤ a.ker) (hk₂:∀u,g.ker≤(a u).ker) :
    ∃ t:Q→*(R→*B),∀u v,t (f u) (g v)=a u v:=by
  let row (u:U):=qhi g hg (a u) (hk₂ u)
  have he (u:U) (v:V):row u (g v)=a u v:=qdO ..
  let t:U→*(R→*B):={
    toFun:=row
    map_one':=by
      apply MonoidHom.ext
      intro r
      obtain⟨v,rfl⟩:=hg r
      rw[he,a.map_one];rfl
    map_mul' u w:=by
      apply MonoidHom.ext
      intro r
      obtain⟨v,rfl⟩:=hg r
      change row (u*w) (g v)=row u (g v)*row w (g v)
      rw[he,he,he,a.map_mul];rfl }
  have hk:f.ker≤ t.ker:=by
    intro u hu
    apply MonoidHom.ext
    intro r
    obtain⟨v,rfl⟩:=hg r
    change row u (g v)=1
    rw[he,show a u=1 from hk₁ hu];rfl
  refine ⟨qhi f hf t hk,fun u v=>?_⟩
  rw[qdO];exact he u v
variable {E Q : Type*} [Group E] [Group Q]
end E1.J1
end
section
namespace T2
lemma wr {G:Type*} [Group G] (K:Subgroup G) [hn:K.Normal]
    (hc:Nat.card K=2):K≤ Subgroup.center G:=by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  by_cases h:x=1
  · simp[h]
  let a:K:=⟨x,hx⟩
  let b:K:=⟨y*x*y⁻¹,hn.conj_mem _ hx y⟩
  have ha:a≠1:=fun e=>h (congrArg Subtype.val e)
  have hb:b≠1:=by
    intro h'
    have he:y*x*y⁻¹=1:=congrArg Subtype.val h'
    have he':(y*x*y⁻¹)*y=y:=by rw[he,one_mul]
    exact h (by simpa using he')
  have hab:=(Nat.card_eq_two_iff' (1:K)).mp hc
  have eq:b=a:=hab.unique hb ha
  have hh:y*x*y⁻¹=x:=congrArg Subtype.val eq
  simpa using congrArg (·*y) hh
end T2
end
section
namespace K1
open scoped commutatorElement
def word {G:Type*} [Group G] {t:ℕ} (y:Fin t→G) (w:List (Fin t)):=(w.map y).prod
end K1
end
section
namespace K1
open scoped commutatorElement
abbrev BitGroup (d:ℕ):=Multiplicative (Fin d→ZMod 2)
def bit {d:ℕ} (i:Fin d):BitGroup d:=Multiplicative.ofAdd (Pi.single i 1)
lemma word_map {G H:Type*} [Group G] [Group H] {t:ℕ}
    (f:G→*H) (y:Fin t→G) (l:List (Fin t)) :
    f (word y l)=word (fun i=>f (y i)) l:=by
  induction l with
  | nil=>exact f.map_one
  | cons i l h=>exact (f.map_mul ..).trans (congrArg _ h)
lemma word_mem {G:Type*} [Group G] {t:ℕ}
    (S:Subgroup G) (y:Fin t→G) (hy:∀ i,y i∈S) (l:List (Fin t)):word y l∈S:=by
  induction l with
  | nil=>exact S.one_mem
  | cons i l h=>exact S.mul_mem (hy i) h
lemma bits_word (d:ℕ) (w:BitGroup d):∃ l,word bit l=w:=by
  change ∃ l,word bit l=Multiplicative.ofAdd w.toAdd
  induction w.toAdd using Pi.single_induction with
  | zero=>exact⟨[],rfl⟩
  | add x y hx hy=>
    obtain⟨l,hl⟩:=hx
    obtain⟨r,hr⟩:=hy
    use l++r
    simpa only [word,List.map_append,List.prod_append,ofAdd_add] using congrArg₂ (·*·) hl hr
  | single i c=>
    rcases (show ∀ c:ZMod 2,c=0∨c=1 by decide) c with rfl|rfl
    · exact⟨[],by simp[word]⟩
    · exact⟨[i],by simp[word,bit]⟩
end K1
end
section
namespace E1.P1
open CategoryTheory
lemma zh {A B:Type*} [Finite A] [Finite B] (f:A→B)
    (M:ℕ) (h:∀ b:B,Nat.card {a:A // f a=b}≤ M) :
    Nat.card A≤ Nat.card B*M:=by
  classical
  let:Fintype B:=Fintype.ofFinite B
  calc
    Nat.card A=∑ b:B,Nat.card {a:A // f a=b}:=by
      rw[← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _≤∑ _b:B,M:=Finset.sum_le_sum (fun b _=>h b)
    _=Nat.card B*M:=by simp[Nat.card_eq_fintype_card]
end E1.P1
end
section
namespace K1
open CategoryTheory E1G.L1
lemma qn {G H:Type*} [Group G] [Group H] (f:G→*H) (hf:Function.Surjective f) :
    (sC G).map f=sC H:=by
  rw[sC,sC,MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro⟨_,⟨g,rfl⟩,rfl⟩
    exact⟨f g,(f.map_mul ..).symm⟩
  · rintro⟨g,rfl⟩
    obtain⟨x,rfl⟩:=hf g
    exact⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
end K1
end
section
namespace E1.J1
open scoped commutatorElement
open E1G.L1 C1
def qa (G:Type*) [Group G]:Subgroup G:=
  Subgroup.closure (Set.range (fun x:sC G=>x.val*x.val)∪
    Set.range (fun z:sC G×G=>⁅z.1.val,z.2⁆))
lemma qQ {G H:Type*} [Group G] [Group H] (q:G→*H) (hq:Function.Surjective q) :
    (qa G).map q≤ qa H:=by
  rw[qa,MonoidHom.map_closure,Subgroup.closure_le]
  have h (u:sC G):q u.val∈sC H:=
    (K1.qn q hq).le (show q u.val∈(sC G).map q from ⟨_,u.property,rfl⟩)
  rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
  · rw[map_mul]
    exact Subgroup.subset_closure (.inl ⟨⟨q u.val,h u⟩,rfl⟩)
  · rw[map_commutatorElement]
    exact Subgroup.subset_closure (.inr ⟨(⟨q u.val,h u⟩,q x),rfl⟩)
instance {G:Type*} [Group G]:(qa G).Characteristic:=
  Subgroup.characteristic_iff_map_le.mpr fun e=>qQ e.toMonoidHom e.surjective
lemma qaL {G:Type*} [Group G] [Finite G] {m:ℕ} (hG:Nat.card G=2^m)
    (hc:frattini G≤ Subgroup.center G) (hs:∀u:frattini G,u*u=1):qa G=⊥:=by
  apply eq_bot_iff.mpr
  rw[qa,Subgroup.closure_le]
  have hΦ:=qG hG
  rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
  · let w:frattini G:=⟨v.val,hΦ.ge v.property⟩
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hs w))
  · exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hc (hΦ.ge v.property)) x).symm)
variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {m : ℕ}
omit [Finite Q] in
lemma wi (hQ:Nat.card Q=2^m) (j:ℕ) (hG:Nat.card G=2^(m+(j+1)))
    (f:G→*Q) (hf:Function.Surjective f) :
    ∃ (Y:FiniteGrp.{0}) (q:G→*Y) (k:Y→*Q),Function.Surjective q∧
      Function.Surjective k∧k.comp q=f∧Nat.card Y=2^(m+1):=by
  induction j generalizing G with
  | zero=>exact⟨FiniteGrp.of G,MonoidHom.id G,f,Function.surjective_id,hf,rfl,hG⟩
  | succ j ih=>
    have hcard:=qU Nat.prime_two hG hQ f hf
    obtain⟨u,hu,hz,ho⟩:=zb Nat.prime_two (IsPGroup.of_card hG) f.ker
      (hcard▸dvd_pow_self 2 (Nat.succ_ne_zero _))
    let N:=Subgroup.zpowers u
    let _:N.Normal:=qI u hz
    let π:=QuotientGroup.mk' N
    let F:=QuotientGroup.lift N f (Subgroup.zpowers_le.mpr hu)
    have ontoF:Function.Surjective F:=fun y=>by
      obtain⟨x,rfl⟩:=hf y
      exact⟨π x,rfl⟩
    obtain⟨Y,q,k,hq,hk,he,hY⟩:=ih (zj (by decide:0<2) ho (k:=m+(j+1)) hG) F ontoF
    exact⟨Y,q.comp π,k,hq.comp (QuotientGroup.mk'_surjective N),hk,
      by rw[←MonoidHom.comp_assoc,he];rfl,hY⟩
omit [Finite G] [Finite Q] in
lemma qeu {Y:Type*} [Group Y] (q:G→*Y) (hq:Function.Surjective q)
    (k:Y→*Q) (f:G→*Q) (he:k.comp q=f):k.ker≤ f.ker.map q:=by
  intro y hy
  obtain⟨x,rfl⟩:=hq y
  exact⟨x,he▸hy,rfl⟩
end E1.J1
end
section
namespace E1.C1.S1
open E1.J1 (C₂ wi)
variable {F Q : Type} [Group F] [Group Q]
def qx (π:F→*Q) (g:F) (r:π.ker):π.ker:=
  ⟨g*r.val*g⁻¹,(inferInstance:π.ker.Normal).conj_mem _ r.property _⟩
def qg (π:F→*Q):Subgroup (π.ker→*C₂) where
  carrier:={chi|∀g r,chi (qx π g r)=chi r}
  one_mem':=fun _ _=>rfl
  mul_mem':=by intro a b ha hb g r;change a _*b _=a r*b r;rw[ha g r,hb g r]
  inv_mem':=by intro a ha g r;change (a _)⁻¹=(a r)⁻¹;rw[ha g r]
instance {π:F→*Q} [Group.FG F] [Finite Q]:Finite (qg π):=by
  have hf:Group.FG π.ker:=inferInstance
  obtain⟨ι,_,f,hf⟩:=Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hf
  let C (a:qg π) (i:ι):C₂:=a.val (f (FreeGroup.of i))
  apply Finite.of_injective C
  intro a b he
  apply Subtype.ext
  have h:a.val.comp f=b.val.comp f:=FreeGroup.ext_hom _ _ (fun i=>congrFun he i)
  apply MonoidHom.ext
  intro r
  obtain⟨v,rfl⟩:=hf r
  exact DFunLike.congr_fun h v
instance (π:F→*Q):Module (ZMod 2) (Additive (qg π)):=
  AddCommGroup.zmodModule (fun x=>by
    rw[two_nsmul]
    apply Subtype.ext
    apply MonoidHom.ext
    intro r
    change x.toMul.val r*x.toMul.val r=1
    exact (show ∀v:C₂,v*v=1 by decide) _)
def qai (π:F→*Q) (r:π.ker):Additive (qg π)→ₗ[ZMod 2] ZMod 2:=
  (show Additive (qg π)→+ZMod 2 from
    { toFun:=fun a=>(a.toMul.val r).toAdd
      map_zero':=rfl
      map_add':=fun _ _=>rfl }).toZModLinearMap 2
lemma qa7 (π:F→*Q) (a:Additive (qg π)) (h:∀r,qai π r a=0):a=0:=by
  change a.toMul=1
  apply Subtype.ext
  apply MonoidHom.ext
  intro r
  exact (show (a.toMul.val r).toAdd=0 from h r)
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 (C₂)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
noncomputable def vP (π:FreeGroup (Fin d)→*Q):=
  Module.finrank (ZMod 2) (Additive (qg π))
end E1.C1.S1
end
section
namespace E1.C1.S1
variable {d : ℕ} {Q : Type} [Group Q] [Finite Q]
abbrev qcN (π:FreeGroup (Fin d)→*Q):=Module.Dual (ZMod 2) (Additive (qg π))
def wT (π:FreeGroup (Fin d)→*Q):π.ker→*Multiplicative (qcN π) where
  toFun r:=.ofAdd (qai π r)
  map_one':=by
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    exact congrArg Multiplicative.toAdd (a.toMul.val.map_one)
  map_mul' r s:=by
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    exact congrArg Multiplicative.toAdd (a.toMul.val.map_mul r s)
lemma qjb (π:FreeGroup (Fin d)→*Q):Function.Surjective (wT π):=by
  let W:Submodule (ZMod 2) (qcN π):={
    carrier:=Set.range (qai π)
    zero_mem':=⟨1,congrArg Multiplicative.toAdd (wT π).map_one⟩
    add_mem':=by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩;exact⟨r*s,congrArg Multiplicative.toAdd ((wT π).map_mul r s)⟩
    smul_mem':=by
      rintro k _ ⟨r,rfl⟩
      rcases (show ∀k:ZMod 2,k=0∨k=1 by decide) k with rfl|rfl
      · rw[zero_smul];exact⟨1,congrArg Multiplicative.toAdd (wT π).map_one⟩
      · rw[one_smul];exact⟨r,rfl⟩ }
  have hz:W.dualCoannihilator=⊥:=by
    apply le_bot_iff.mp
    intro a ha
    apply qa7 π
    intro r
    exact (Submodule.mem_dualCoannihilator a).mp ha _ (show qai π r∈W from ⟨r,rfl⟩)
  have htop:W=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    have h:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw[hz] at h
    simpa using h
  intro b
  have hb:b.toAdd∈W:=htop.ge Submodule.mem_top
  obtain⟨r,hr⟩:=hb
  exact⟨r,congrArg Multiplicative.ofAdd hr⟩
def qJ (π:FreeGroup (Fin d)→*Q):=(wT π).ker.map π.ker.subtype
instance (π:FreeGroup (Fin d)→*Q):(qJ π).Normal where
  conj_mem:=by
    rintro _ ⟨w,hw,rfl⟩ g
    refine ⟨qx π g w,?_,rfl⟩
    change Multiplicative.ofAdd (qai π (qx π g w))=1
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    have h:=congrArg (fun v:Multiplicative (qcN π)=>v.toAdd a)
      (show wT π w=1 from hw)
    exact (congrArg Multiplicative.toAdd (a.toMul.property g w)).trans h
abbrev zK (π:FreeGroup (Fin d)→*Q):=FreeGroup (Fin d)⧸qJ π
def zB (π:FreeGroup (Fin d)→*Q):zK π→*Q:=
  QuotientGroup.lift _ π (fun _ ⟨w,_,eq⟩=>eq▸w.property)
omit [Finite Q] in
lemma qgj (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π) :
    Function.Surjective (zB π):=fun z=>by
  obtain⟨x,rfl⟩:=hπ z
  exact⟨QuotientGroup.mk' _ x,rfl⟩
lemma w3 (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π) :
    Nat.card (zK π)=2^(vP π)*Nat.card Q:=by
  change Nat.card (FreeGroup (Fin d)⧸qJ π)=_
  rw[←Subgroup.index_eq_card,qJ,Subgroup.index_map_subtype,Subgroup.index_ker,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (qjb π),MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,Subgroup.card_top]
  congr 1
  change Nat.card (qcN π)=_
  let _:Finite (qcN π):=Finite.of_injective (fun f:qcN π=>(f:_→ZMod 2)) DFunLike.coe_injective
  let _:=Fintype.ofFinite (qcN π)
  have h:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=qcN π)
  rw[←Nat.card_eq_fintype_card,ZMod.card] at h
  simpa only [qcN,Subspace.dual_finrank_eq,vP] using h
omit [Finite Q] in
lemma vW (π:FreeGroup (Fin d)→*Q):(zB π).ker≤ Subgroup.center (zK π):=by
  intro z hz
  obtain⟨u,rfl⟩:=QuotientGroup.mk'_surjective (qJ π) z
  let w:π.ker:=⟨u,hz⟩
  apply Subgroup.mem_center_iff.mpr
  intro a
  obtain⟨v,rfl⟩:=QuotientGroup.mk'_surjective (qJ π) a
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw[←map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  let g:=qx π v w*w⁻¹
  refine ⟨g,?_,rfl⟩
  change wT π g=1
  have h:wT π (qx π v w)=wT π w:=by
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro b
    exact congrArg Multiplicative.toAdd (b.toMul.property v w)
  rw[show g=qx π v w*w⁻¹ from rfl,map_mul,map_inv,h,mul_inv_cancel]
omit [Finite Q] in
lemma qb0 (π:FreeGroup (Fin d)→*Q) (v:(zB π).ker):v*v=1:=by
  apply Subtype.ext
  obtain⟨u,hu⟩:=QuotientGroup.mk'_surjective (qJ π) v.val
  have hz:π u=1:=by change zB π (QuotientGroup.mk' (qJ π) u)=1;rw[hu];exact v.property
  change v.val*v.val=1
  rw[←hu,←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  let w:π.ker:=⟨u,hz⟩
  refine ⟨w*w,?_,rfl⟩
  change wT π (w*w)=1
  rw[map_mul]
  apply Multiplicative.ofAdd.injective
  apply LinearMap.ext
  intro a
  exact (show ∀x:ZMod 2,x+x=0 by decide) (qai π w a)
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 E1G.L1
open scoped commutatorElement
variable {d : ℕ} {Q : Type} [Group Q]
noncomputable def zE (π:FreeGroup (Fin d)→*Q):=Nat.log 2 (Nat.card (qa (zK π)))
lemma qL (U:Type*) [Group U]:qj U≤ sC U:=by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have sq (z:U):z*z∈sC U:=Subgroup.subset_closure ⟨z,rfl⟩
  have he:⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹):=by rw[commutatorElement_def];group
  rw[he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (sq x) (sq (x⁻¹*y))) (sq y⁻¹)
lemma zH (U:Type*) [Group U] :
    let Y:=U⧸qa U
    sC Y≤ Subgroup.center Y∧∀v:sC Y,v*v=1:=by
  dsimp only
  let π:=QuotientGroup.mk' (qa U)
  have hπ:=QuotientGroup.mk'_surjective (qa U)
  have lift (v:sC (U⧸qa U)):∃u:sC U,π u.val=v.val:=by
    have h:v.val∈(sC U).map π:=(K1.qn π hπ).ge v.property
    obtain⟨y,hy,he⟩:=h
    exact⟨⟨y,hy⟩,he⟩
  constructor
  · intro v hv
    obtain⟨u,hu⟩:=lift ⟨v,hv⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain⟨w,rfl⟩:=hπ y
    change π w*v=v*π w
    rw[←show π u.val=v from hu]
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw[←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inr ⟨(u,w),rfl⟩))
  · intro v
    obtain⟨u,hu⟩:=lift v
    apply Subtype.ext
    change v.val*v.val=1
    rw[←hu,←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inl ⟨u,rfl⟩))
lemma qbW [Finite Q] {m:ℕ} (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m):Nat.card (qa (zK π))=2^(zE π):=by
  have hc:=w3 π hπ
  rw[hQ,←pow_add] at hc
  let _:Finite (zK π):=Nat.finite_of_card_ne_zero (hc▸Nat.ne_of_gt (Nat.two_pow_pos _))
  obtain⟨j,hj⟩:=((IsPGroup.of_card hc).to_subgroup (qa (zK π))).exists_card_eq
  rw[zE,hj,Nat.log_pow (by decide:1<2)]
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 E1G.L1
open scoped commutatorElement
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma q7 {G H:Type*} [Group G] [Group H] (f:G→*H) (hf:Function.Surjective f) :
    (qa G).map f=qa H:=by
  apply le_antisymm (qQ f hf)
  have lift (w:sC H):∃u:sC G,f u.val=w.val:=by
    obtain⟨x,hx,e⟩:=(K1.qn f hf).ge w.property
    exact⟨⟨x,hx⟩,e⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · obtain⟨w,hw⟩:=lift u
    exact⟨w.val*w.val,Subgroup.subset_closure (.inl ⟨w,rfl⟩),by rw[map_mul,hw]⟩
  · obtain⟨v,rfl⟩:=hf x
    obtain⟨w,hw⟩:=lift u
    exact⟨⁅w.val,v⁆,Subgroup.subset_closure (.inr ⟨(w,v),rfl⟩),by rw[map_commutatorElement,hw]⟩
lemma wg (Y:Type*) [Group Y]:qa Y≤ sC Y:=by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · exact (sC Y).mul_mem u.property u.property
  · exact qL Y (qc u.val x).property
omit [Finite Q] in
lemma qdk (π:FreeGroup (Fin d)→*Q)
    {Y:Type} [Group Y] (k:Y→*Q) (hker:Nat.card k.ker=2)
    (hc:k.ker≤ Subgroup.center Y) (F:FreeGroup (Fin d)→*Y) (he:k.comp F=π) :
    ∃ h:zK π→*Y,h.comp (QuotientGroup.mk' (qJ π))=F:=by
  have mem (r:π.ker):F r.val∈k.ker:=he▸r.property
  let f:=(F.comp π.ker.subtype).codRestrict k.ker mem
  let b:k.ker≃*C₂:=mulEquivOfPrimeCardEq hker (Nat.card_zmod 2)
  let a:=b.toMonoidHom.comp f
  have inv (g:FreeGroup (Fin d)) (r:π.ker):a (qx π g r)=a r:=by
    apply congrArg b
    apply Subtype.ext
    change F (g*r.val*g⁻¹)=F r.val
    rw[map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (hc (mem r)) (F g),mul_inv_cancel_right]
  let c:qg π:=⟨a,inv⟩
  have hN:qJ π≤ F.ker:=by
    rintro _ ⟨r,hr,rfl⟩
    have h:=congrArg (fun v:Multiplicative (qcN π)=>v.toAdd (Additive.ofMul c)) (show wT π r=1 from hr)
    have heq:b (f r)=b 1:=(show a r=1 from h).trans b.map_one.symm
    exact congrArg Subtype.val (b.injective heq)
  exact⟨QuotientGroup.lift _ F hN,rfl⟩
lemma qan (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (hν:zE π=0)
    {G:Type} [Group G] [Finite G] (j:ℕ) (hG:Nat.card G=2^(m+(j+1)))
    (f:G→*Q) (hf:Function.Surjective f) (hk:f.ker≤ qa G):False:=by
  have hb:qa (zK π)=⊥:=(qa (zK π)).eq_bot_of_card_eq
    (by rw[qbW π hπ hQ,hν,pow_zero])
  obtain⟨Y,q,k,sq,sk,eq,hY⟩:=wi hQ j hG f hf
  have hker:Nat.card k.ker=2:=by simpa using qU Nat.prime_two hY hQ k sk
  have hle:=(qeu q sq k f eq).trans ((Subgroup.map_mono (f:=q) hk).trans (qQ q sq))
  have hΦ:=hle.trans ((wg Y).trans (qR hY))
  choose x hx using fun i:Fin d=>sk (π (FreeGroup.of i))
  let F:=FreeGroup.lift x
  have heq:k.comp F=π:=FreeGroup.ext_hom _ _ (fun i=>by simpa [F] using hx i)
  have hF:=qgh k hΦ F (heq▸hπ)
  obtain⟨h,hh⟩:=qdk π k hker (T2.wr _ hker) F heq
  have sh:Function.Surjective h:=by
    intro a
    obtain⟨g,rfl⟩:=hF a
    exact⟨QuotientGroup.mk' _ g,DFunLike.congr_fun hh g⟩
  have he:=q7 h sh
  rw[hb,Subgroup.map_bot] at he
  have bot:=le_antisymm (hle.trans he.ge) bot_le
  simp[bot] at hker
end E1.C1.S1
end
section
namespace BF
open CategoryTheory
lemma qbw {E G:Type*} [Group E] [Group G] (F:E→*G) (onto:Function.Surjective F)
    (hc:F.ker≤ Subgroup.center E) (ho:Nat.card F.ker=2) :
    ∃ x:H₂ G,∃ e:E≃*(qF x).Twist,∀ g,(qF x).projTwist (e g)=F g:=by
  obtain⟨c,i,hi⟩:=qa9 F onto hc ho
  obtain⟨x,j,hj⟩:=qaJ c
  exact⟨x,i.trans j,fun g=>(hj (i g)).trans (hi g)⟩
end BF
end
section
namespace E1.D1
def qbP {X:Type*} (ch:ℕ→X→Finset X):ℕ→ℕ→X→ℕ
  | 0,_,_=>1
  | k+1,i,x=>∑ y∈ch i x,qbP ch k (i+1) y
def zS (U k:ℕ):=100*∑ j∈Finset.range (min k U),j
lemma qhT (U k:ℕ):zS U (k+1)=zS U k+(if k< U then 100*k else 0):=by
  by_cases hk:k< U
  · simp[zS,hk,min_eq_left (Nat.succ_le_of_lt hk),min_eq_left hk.le,Finset.sum_range_succ,Nat.mul_add]
  · have h:=Nat.le_of_not_gt hk
    simp[zS,hk,min_eq_right h,min_eq_right (h.trans (Nat.le_succ k))]
lemma qiX (U k:ℕ):zS U k≤50*U*(U+1):=by
  have hsum:(∑ j∈Finset.range (min k U),j)≤∑ j∈Finset.range U,j:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right ..)) (by simp)
  have hs:=Finset.sum_range_id_mul_two U
  unfold zS
  have hle:=Nat.mul_le_mul_left U (show U-1≤ U+1 by omega)
  nlinarith only [hs,hsum,hle]
private lemma qjd {i k t α B A h:ℕ} (ht:i+(k+1)=t) (hc:h≤ B+A*i) :
    h+min k α*h+(k-α)*(B+A*(t-α))≤ min (k+1) α*h+((k+1)-α)*(B+A*(t-α)):=by
  by_cases hl:k<α
  · rw[min_eq_left hl.le,min_eq_left (Nat.succ_le_of_lt hl),Nat.sub_eq_zero_of_le hl.le,
      Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hl)]
    simp[Nat.succ_mul,Nat.add_comm]
  · have hα:=Nat.le_of_not_gt hl
    rw[min_eq_right hα,min_eq_right (hα.trans (Nat.le_succ k))]
    have hle:h≤ B+A*(t-α):=hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega:i≤ t-α)) _)
    rw[show k+1-α=(k-α)+1 by omega,Nat.add_mul,one_mul]
    omega
lemma qg4 {X:Type*} (ch:ℕ→X→Finset X) (qV:ℕ→X→ℕ)
    (gain:ℕ→X→X→ℕ) (budget:ℕ→X→ℕ) (t b α B A d U:ℕ)
    (hc:∀ i< t,∀x,qV i x≤ B+A*i)
    (hb:∀ i< t,∀x,budget i x≤2^(b+qV i x))
    (hg:∀ i< t,∀x,∀ y∈ch i x,qV (i+1) y≤ qV i x+gain i x y)
    (hm:∀ i u,i+(u+1)=t→∀x,(∑ y∈ch i x,2^(min u α*gain i x y))≤
      budget i x*((d+3)*2^(if u< U then 100*u else 0))) (root:X) :
    qbP ch t 0 root≤(d+3)^t*2^(t*(b+qV 0 root)+(t-α)*(B+A*(t-α))+50*U*(U+1)):=by
  let C:=B+A*(t-α)
  have aux (k i:ℕ) (hi:i+k=t) (x:X) :
      qbP ch k i x≤(d+3)^k*2^(k*b+min k α*qV i x+(k-α)*C+zS U k):=by
    induction k generalizing i x with
    | zero=>simp[qbP,zS]
    | succ k ih=>
      let z:=min k α
      let h:=qV i x
      let L:=k*b+z*h+(k-α)*C+zS U k
      let w:=if k< U then 100*k else 0
      have hit:i< t:=by omega
      have f (y) (hy:y∈ch i x):qbP ch k (i+1) y≤
          ((d+3)^k*2^L)*2^(z*gain i x y):=by
        apply (ih (i+1) (by omega) y).trans
        rw[Nat.mul_assoc,←pow_add]
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        have hg':=Nat.mul_le_mul_left z (hg i hit x y hy)
        change k*b+z*qV (i+1) y+(k-α)*C+zS U k≤_
        dsimp[L,h]
        rw[Nat.mul_add] at hg'
        omega
      have hh:=(hm i k hi x).trans (Nat.mul_le_mul_right _ (hb i hit x))
      have step:=qjd (α:=α) hi (hc i hit x)
      calc
        _≤∑ y∈ch i x,((d+3)^k*2^L)*2^(z*gain i x y):=Finset.sum_le_sum f
        _=((d+3)^k*2^L)*(∑ y∈ch i x,2^(z*gain i x y)):=(Finset.mul_sum ..).symm
        _≤((d+3)^k*2^L)*(2^(b+h)*((d+3)*2^w)):=Nat.mul_le_mul_left _ hh
        _=(d+3)^(k+1)*2^(L+(b+h)+w):=by rw[pow_succ (d+3),pow_add,pow_add];ring
        _≤_:=by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right (by decide)
          dsimp only[L,h,z,w,C]
          rw[qhT,Nat.succ_mul k b]
          omega
  apply (aux t 0 (by simp) root).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have hl:=Nat.mul_le_mul_right (qV 0 root) (min_le_left t α)
  have hs:=qiX U t
  dsimp[C]
  rw[Nat.mul_add t b (qV 0 root)]
  omega
end E1.D1
end
section
namespace E1.D1.Actual
open CategoryTheory BF BF.Cocycle BF.Elementary
open E1.J1 E1.C1 E1.C1.S1
structure Vertex (Q:Type) [Group Q] (m:ℕ) where
  group:FiniteGrp.{0}
  overData:group→*Q
  onto:Function.Surjective overData
  deep:overData.ker≤ qa group
  depth:ℕ
  size:Nat.card group=2^(m+depth)
  gain:ℕ
  exceptional:Bool
variable {Q : Type} [Group Q] {m : ℕ}
def qaj [Finite Q] (hQ:Nat.card Q=2^m):Vertex Q m:=
  ⟨FiniteGrp.of Q,MonoidHom.id Q,Function.surjective_id,by
    intro g hg;exact (show g=1 from hg)▸(qa Q).one_mem,0,hQ,0,false⟩
private lemma qjc {A B:Type} [Group A] [Group B] (g:A→*B) (hg:Function.Surjective g)
    (hk:g.ker≤ qa A) (k:B→*Q) (hk':k.ker≤ qa B) :
    (k.comp g).ker≤ qa A:=by
  have eq:=Subgroup.comap_map_eq_self hk
  rw[q7 g hg] at eq
  exact (Subgroup.comap_mono (f:=g) hk').trans eq.le
abbrev vS (x:Vertex Q m):=
  {z:H₂ x.group // (qF z).projTwist.ker≤ qa (qF z).Twist}
noncomputable def next (x:Vertex Q m) (a:vS x):Vertex Q m:=by
  classical
  let c:=qF a.val
  refine ⟨FiniteGrp.of c.Twist,x.overData.comp c.projTwist,x.onto.comp c.z3,
    qjc c.projTwist c.z3 a.property x.overData x.deep,x.depth+1,?_,
    wo a.val,decide (Elementary.exceptional a.val)⟩
  rw[show Nat.card (FiniteGrp.of c.Twist)=Nat.card c.Twist from rfl,c.card_twist,x.size,
    ←Nat.add_assoc,pow_succ,Nat.mul_comm]
noncomputable def q2 (i:ℕ) (x:Vertex Q m):Finset (Vertex Q m):=by
  classical
  letI:Finite (H₂ x.group):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  letI:=Fintype.ofFinite (vS x)
  exact if i=x.depth then Finset.univ.image (next x) else ∅
lemma vo {i:ℕ} {x y:Vertex Q m}:y∈q2 i x↔i=x.depth∧∃a,y=next x a:=by
  classical
  letI:Finite (H₂ x.group):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  letI:=Fintype.ofFinite (vS x)
  by_cases h:i=x.depth
  · simp[q2,h,eq_comm]
  · simp[q2,h]
noncomputable def qbt {X T:Type*} [DecidableEq T] (labels:X→T) (ch:ℕ→X→Finset X) :
    ℕ→ℕ→X→Finset T
  | 0,_,x=>{labels x}
  | k+1,i,x=>(ch i x).biUnion (fun y=>qbt labels ch k (i+1) y)
lemma qgI {X T:Type*} [DecidableEq T] (labels:X→T) (ch:ℕ→X→Finset X)
    (t i:ℕ) (x:X):(qbt labels ch t i x).card≤ qbP ch t i x:=by
  induction t generalizing i x with
  | zero=>simp[qbt,qbP]
  | succ t ih=>
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y _=>ih (i+1) y))
abbrev qbr:=Quotient (isIsomorphicSetoid FiniteGrp.{0})
def qjj (x:Vertex Q m):qbr:=Quotient.mk _ x.group
lemma qhj [DecidableEq qbr] {G:Type} [Group G] [Finite G] (t:ℕ) (x:Vertex Q m)
    (hG:Nat.card G=2^(m+x.depth+t)) (f:G→*x.group) (hf:Function.Surjective f)
    (hk:f.ker≤ qa G) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of G)∈qbt qjj q2 t x.depth x:=by
  induction t generalizing G x with
  | zero=>
    let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans x.size.symm⟩)
    apply Finset.mem_singleton.mpr
    exact Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩
  | succ j ih=>
    obtain⟨Y,q,k,hq,hk',he,hY⟩:=wi x.size j hG f hf
    have hc:Nat.card k.ker=2:=by simpa using qU Nat.prime_two hY x.size k hk'
    have hdeep:k.ker≤ qa Y:=
      (qeu q hq k f he).trans ((Subgroup.map_mono (f:=q) hk).trans (qQ q hq))
    obtain⟨z,e,hev⟩:=qbw k hk' (T2.wr _ hc) hc
    let c:=qF z
    have deep:c.projTwist.ker≤ qa c.Twist:=by
      intro a ha
      obtain⟨b,rfl⟩:=e.surjective a
      have hb:k b=1:=(hev b).symm.trans ha
      exact qQ e.toMonoidHom e.surjective ⟨b,hdeep hb,rfl⟩
    let a:vS x:=⟨z,deep⟩
    let y:=next x a
    let g:=e.toMonoidHom.comp q
    have hg:g.ker≤ qa G:=by
      intro b hb;apply hk
      change f b=1
      rw[←he,MonoidHom.comp_apply]
      have hz:q b=1:=e.injective ((show e (q b)=1 from hb).trans e.map_one.symm)
      rw[hz,map_one]
    have hgcard:Nat.card G=2^(m+y.depth+j):=by
      change Nat.card G=2^(m+(x.depth+1)+j)
      convert hG using 2 <;> omega
    have hnext:=ih y hgcard g (e.surjective.comp hq) hg
    exact Finset.mem_biUnion.mpr ⟨y,vo.mpr ⟨rfl,⟨a,rfl⟩⟩,hnext⟩
def za (Q:Type) [Group Q] (m t:ℕ):Set qbr:=
  {v|∃G:FiniteGrp.{0},Nat.card G=2^(m+t)∧
    (∃ f:G→*Q,Function.Surjective f∧f.ker≤ qa G)∧Quotient.mk _ G=v}
lemma qfZ [Finite Q] (hQ:Nat.card Q=2^m) (t:ℕ) :
    (za Q m t).ncard≤ qbP q2 t 0 (qaj hQ):=by
  classical
  let v:=qaj hQ
  have sub:za Q m t⊆↑(qbt qjj q2 t 0 v):=by
    rintro _ ⟨G,hG,⟨f,hf,hk⟩,rfl⟩
    exact qhj t v hG f hf hk
  exact ((Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
    (qgI qjj q2 t 0 v)
end E1.D1.Actual
end
section
namespace E1.C1.S1
open E1G.L1
lemma qdd {d m:ℕ} {Q:Type*} [Group Q] [Finite Q]
    (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hm:Nat.card Q=2^m) (hd:Nat.card (Q⧸frattini Q)=2^d)
    (χ:FreeGroup (Fin d)→*Multiplicative (ZMod 2)) :
    ∃ h:Q→*Multiplicative (ZMod 2),h.comp π=χ:=by
  classical
  let p:=QuotientGroup.mk' (frattini Q)
  have hs (x:Q⧸frattini Q):x*x=1:=by
    obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective (frattini Q) x
    rw[←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (qR hm (Subgroup.subset_closure ⟨y,rfl⟩))
  obtain⟨E⟩:=ql hs hd
  let P:=E.toMonoidHom.comp p
  let u:=P.comp π
  have hu:Function.Surjective u:=E.surjective.comp ((QuotientGroup.mk'_surjective _).comp hπ)
  let dot (v:V d):Multiplicative (V d)→*Multiplicative (ZMod 2):={
    toFun w:=.ofAdd (∑j,v j*w.toAdd j)
    map_one':=by change (∑j,v j*0)=0;simp
    map_mul' x y:=by
      change (∑j,v j*(x.toAdd j+y.toAdd j))=_
      simp[mul_add,Finset.sum_add_distrib];rfl }
  have at_single (v:V d) (i:Fin d) :
      (dot v (.ofAdd (Pi.single i 1))).toAdd=v i:=by
    change (∑j,v j*((Pi.single i 1:V d) j))=v i
    simp[Pi.single_apply,mul_ite]
  let ev (v:V d) (j:Fin d):=(dot v (u (FreeGroup.of j))).toAdd
  have inj:Function.Injective ev:=by
    intro v w hv
    have he:(dot v).comp u=(dot w).comp u:=FreeGroup.ext_hom _ _ (fun j=>congrFun hv j)
    funext j
    obtain⟨x,hx⟩:=hu (.ofAdd (Pi.single j 1))
    rw[←at_single v j,←at_single w j,←hx]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)
  obtain⟨w,hw⟩:=Finite.surjective_of_injective inj (fun j=>(χ (FreeGroup.of j)).toAdd)
  exact⟨(dot w).comp P,FreeGroup.ext_hom _ _ (fun i=>congrFun hw i)⟩
lemma vr {d m:ℕ} {Q:Type*} [Group Q] [Finite Q]
    (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hm:Nat.card Q=2^m) (hd:Nat.card (Q⧸frattini Q)=2^d)
    (χ:FreeGroup (Fin d)→*Multiplicative (ZMod 2)):π.ker≤χ.ker:=by
  obtain⟨h,rfl⟩:=qdd π hπ hm hd χ
  intro x hx
  change h (π x)=1
  rw[show π x=1 from hx,map_one]
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 (C₂ qa)
open E1G.L1
open BF
open scoped commutatorElement
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V) (hk : p.ker = sC Y)
include hk in
lemma vy (a:qg p) :
    qa Y≤ a.val.ker.map p.ker.subtype:=by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · let w:p.ker:=⟨u.val,by rw[hk];exact u.property⟩
    refine ⟨w*w,?_,rfl⟩
    change a.val (w*w)=1
    rw[map_mul]
    exact (show ∀ t:E1.J1.C₂,t*t=1 by decide) _
  · let w:p.ker:=⟨u.val,by rw[hk];exact u.property⟩
    refine ⟨w*qx p x w⁻¹,?_,?_⟩
    · change a.val (_*_)=1
      rw[map_mul,a.property,map_inv,mul_inv_cancel]
    · change u.val*(x*u.val⁻¹*x⁻¹)=⁅u.val,x⁆
      rw[commutatorElement_def];group
noncomputable def qcw :
    (sC (Y⧸qa Y)→*E1.J1.C₂) ≃ qg p:=by
  let q:=QuotientGroup.mk' (qa Y)
  let W:=sC (Y⧸qa Y)
  have hq:=QuotientGroup.mk'_surjective (qa Y)
  have hW:(sC Y).map q=W:=K1.qn q hq
  let f:=(q.comp p.ker.subtype).codRestrict W (fun w=>hW▸(show q w.val∈(sC Y).map q from ⟨w.val,hk▸w.property,rfl⟩))
  have hf:Function.Surjective f:=by
    intro z
    obtain⟨w,hw,h⟩:=hW.ge z.property
    exact⟨⟨w,hk▸hw⟩,Subtype.ext h⟩
  let g (c:W→*E1.J1.C₂):qg p:=⟨c.comp f,fun x w=>by
    apply congrArg c
    apply Subtype.ext
    change q (x*w.val*x⁻¹)=q w.val
    have he:q x*q w.val=q w.val*q x:=Subgroup.mem_center_iff.mp ((zH Y).1 (f w).property) (q x)
    rw[map_mul,map_mul,map_inv,he,mul_inv_cancel_right]⟩
  apply Equiv.ofBijective g
  constructor
  · intro u v he
    apply MonoidHom.ext
    intro x
    obtain⟨y,rfl⟩:=hf x
    exact congrArg (fun a:qg p=>a.val y) he
  · intro a
    have hN:f.ker≤ a.val.ker:=by
      intro w hw
      have h:q w.val=1:=congrArg Subtype.val (show f w=1 from hw)
      obtain⟨v,hv,e⟩:=vy p hk a ((QuotientGroup.eq_one_iff _).mp h)
      exact (show v=w from Subtype.ext e)▸hv
    exact⟨f.liftOfSurjective hf ⟨a.val,hN⟩,Subtype.ext (f.liftOfRightInverse_comp _ _ _)⟩
lemma qaU {A:Type} [Group A] [Finite A] {s:ℕ}
    (ha:∀x:A,x*x=1) (hs:Nat.card A=2^s) :
    Nat.card (A→*E1.J1.C₂)=2^s:=by
  classical
  obtain⟨e⟩:=ql ha hs
  let h:(Elementary.Vectors s→*E1.J1.C₂) ≃ qh (Elementary.Vectors s):={
    toFun f:=⟨fun x=>(f x).toAdd,fun x y=>f.map_mul x y⟩
    invFun a:={
      toFun:=fun x=>.ofAdd (a.val x)
      map_one':=by change a.val 1=0;simpa using a.property 1 1
      map_mul':=a.property }
    left_inv _:=rfl
    right_inv _:=rfl }
  rw[Nat.card_congr ((e.monoidHomCongrLeftEquiv.trans h).trans (Elementary.characterDual s).toEquiv)]
  let _:Finite (Module.Dual Bit (E1G.L1.V s)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _:=Fintype.ofFinite (Module.Dual Bit (E1G.L1.V s))
  rw[Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=Bit),Subspace.dual_finrank_eq,Module.finrank_fin_fun,ZMod.card]
include hk in
lemma qcG {s:ℕ} [Finite Y] [Finite V]
    (hs:Nat.card (sC (Y⧸qa Y))=2^s) :
    Module.finrank Bit (Additive (qg p))=s:=by
  classical
  let _:=Fintype.ofFinite (Additive (qg p))
  have h:Nat.card (Additive (qg p))=2^s:=
    (Nat.card_congr (qcw p hk).symm).trans
      (qaU (zH Y).2 hs)
  rw[Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=Bit),ZMod.card] at h
  exact Nat.pow_right_injective (by decide:2≤2) h
end E1.C1.S1
end
section
namespace E1.C1.S1
open BF
open E1.J1 (C₂)
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V)
structure NormSection where
  s:V→Y
  one:s 1=1
  right:∀x,p (s x)=x
noncomputable def qfw (hp:Function.Surjective p):NormSection p:=by
  classical
  let s (x:V):Y:=if x=1 then 1 else (hp x).choose
  refine ⟨s,if_pos rfl,fun x=>?_⟩
  dsimp only[s]
  split
  · rename_i hx;rw[hx,map_one]
  · exact (hp x).choose_spec
variable {p} (S : NormSection p)
def vZ (y:Y):p.ker:=
  ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw[map_mul,map_inv,S.right,mul_inv_cancel]⟩
def qbQ (x y:V):p.ker:=
  ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw[map_mul,map_mul,map_inv,S.right,S.right,S.right,mul_inv_cancel]⟩
variable (a : Additive (qg p))
def qs (y:Y):Bit:=(a.toMul.val (vZ S y)).toAdd
def wy (x y:V):Bit:=(a.toMul.val (qbQ S x y)).toAdd
lemma w5:qs S a 1=0:=by
  have h:vZ S 1=1:=Subtype.ext (by simp[vZ,S.one])
  simp[qs,h]
lemma vC (w:p.ker):qs S a w.val=(a.toMul.val w).toAdd:=by
  have h:vZ S w.val=w:=Subtype.ext (by simp[vZ,show p w.val=1 from w.property,S.one])
  simp[qs,h]
lemma vV (x y:Y) :
    qs S a (x*y)=qs S a x+qs S a y+wy S a (p x) (p y):=by
  have eq:vZ S (x*y)=vZ S x*qx p (S.s (p x)) (vZ S y) *
      qbQ S (p x) (p y):=by
    apply Subtype.ext
    change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
      (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
    rw[map_mul];group
  rw[qs,eq,a.toMul.val.map_mul,a.toMul.val.map_mul,a.toMul.property]
  rfl
def zm:cycles₂ V:=
  ⟨⟨wy S a,fun x=>by
      have e:qbQ S 1 x=1:=Subtype.ext (by simp[qbQ,S.one])
      simp[wy,e],
    fun x=>by
      have e:qbQ S x 1=1:=Subtype.ext (by simp[qbQ,S.one])
      simp[wy,e]⟩,by
    funext x y z
    change d₂ (wy S a) x y z=0
    have h:=congrArg (qs S a) (mul_assoc (S.s x) (S.s y) (S.s z))
    simp only[vV,map_mul,S.right] at h
    dsimp only[d₂]
    linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h⟩
noncomputable def vT:Additive (qg p)→+H₂ V where
  toFun a:=Submodule.Quotient.mk (zm S a)
  map_zero':=congrArg (Submodule.Quotient.mk (p:=LinearMap.range (qm V))) (show zm S 0=0 by rfl)
  map_add' a b:=congrArg (Submodule.Quotient.mk (p:=LinearMap.range (qm V))) (show zm S (a+b)=zm S a+zm S b by rfl)
lemma qbH (a:Additive (qg p)):vT S a∈LinearMap.ker (inflate₂ p):=by
  change (Submodule.Quotient.mk (vF p (zm S a)):H₂ Y)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨qs S a,w5 S a⟩,?_⟩
  apply Subtype.ext;apply Subtype.ext;funext x y
  change qs S a y+qs S a (x*y)+qs S a x=wy S a (p x) (p y)
  rw[vV]
  ring_nf <;> simp[show (2:Bit)=0 by decide]
lemma qbG
    (hmin:∀ χ:Y→*E1.J1.C₂,p.ker≤χ.ker):Function.Injective (vT S):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain⟨t,ht⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show (Submodule.Quotient.mk (zm S a):H₂ V)=0 from ha)
  have ht' (x y:V):t.val y+t.val (x*y)+t.val x=wy S a x y:=
    congrArg (fun z:cycles₂ V=>z.val.val x y) ht
  let χ:Y→*E1.J1.C₂:={
    toFun y:=.ofAdd (qs S a y+t.val (p y))
    map_one':=by change qs S a 1+t.val (p 1)=0;rw[map_one,w5,zero_add];exact t.property
    map_mul' x y:=by
      change qs S a (x*y)+t.val (p (x*y))=(qs S a x+t.val (p x))+(qs S a y+t.val (p y))
      rw[vV,map_mul,←ht']
      ring_nf <;> simp[show (2:Bit)=0 by decide] }
  apply Subtype.ext;apply MonoidHom.ext;intro w
  have hk:=hmin χ w.property
  change qs S a w.val+t.val (p w.val)=0 at hk
  rw[vC,show p w.val=1 from w.property,show t.val 1=0 from t.property,add_zero] at hk
  exact hk
lemma qdp (x:H₂ V) (hx:x∈LinearMap.ker (inflate₂ p)) :
    ∃ a:Additive (qg p),vT S a=x:=by
  obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (qm V)) x
  obtain⟨t,ht⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show (Submodule.Quotient.mk (vF p z):H₂ Y)=0 from hx)
  let c:=z9 z
  have dt (u v:Y):t.val v+t.val (u*v)+t.val u=c.val (p u) (p v):=
    congrArg (fun z:cycles₂ Y=>z.val.val u v) ht
  have left (v:Y) (w:p.ker):t.val (w.val*v)=t.val w.val+t.val v:=by
    have h:=dt w.val v
    rw[show p w.val=1 from w.property,c.norm_left] at h
    linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h
  have right (v:Y) (w:p.ker):t.val (v*w.val)=t.val v+t.val w.val:=by
    have h:=dt v w.val
    rw[show p w.val=1 from w.property,c.norm_right] at h
    linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h
  let χ:p.ker→*E1.J1.C₂:={
    toFun w:=.ofAdd (t.val w.val)
    map_one':=t.property
    map_mul' w v:=left v.val w }
  have ih (g:Y) (w:p.ker):χ (qx p g w)=χ w:=by
    have h:=left g (qx p g w)
    change t.val (g*w.val*g⁻¹*g)=t.val (g*w.val*g⁻¹)+t.val g at h
    rw[inv_mul_cancel_right,right g w] at h
    change t.val (g*w.val*g⁻¹)=t.val w.val
    linear_combination -h
  let a:=Additive.ofMul (⟨χ,ih⟩:qg p)
  refine ⟨a,(Submodule.Quotient.eq _).mpr ?_⟩
  refine ⟨⟨fun v=>t.val (S.s v),by change t.val (S.s 1)=0;rw[S.one];exact t.property⟩,?_⟩
  apply Subtype.ext;apply Subtype.ext;funext u v
  have h:=dt (S.s u) (S.s v)
  rw[S.right,S.right] at h
  have l:=left (S.s (u*v)) (qbQ S u v)
  change t.val (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.val (qbQ S u v).val+t.val (S.s (u*v)) at l
  rw[inv_mul_cancel_right] at l
  change t.val (S.s v)+t.val (S.s (u*v))+t.val (S.s u)=t.val (qbQ S u v).val-c.val u v
  linear_combination (norm:=(ring_nf <;> simp[show (2:Bit)=0 by decide])) h-l
noncomputable def qde (hp:Function.Surjective p)
    (hmin:∀ χ:Y→*E1.J1.C₂,p.ker≤χ.ker) :
    Additive (qg p) ≃ₗ[Bit] LinearMap.ker (inflate₂ p):=by
  let S:=qfw p hp
  let f:=((vT S).toZModLinearMap 2).codRestrict _ (qbH S)
  exact LinearEquiv.ofBijective f ⟨fun _ _ e=>qbG S hmin (congrArg Subtype.val e),
    fun y=>by obtain⟨a,ha⟩:=qdp S y.val y.property;exact⟨a,Subtype.ext ha⟩⟩
end E1.C1.S1
end
section
namespace O1
abbrev slotsN (d:ℕ):=d+d*(d-1)/2
lemma vg (d:ℕ):2*slotsN d=d^2+d:=by
  cases d with
  | zero=>decide
  | succ n=>
    have he:2*((n+1)*n/2)=(n+1)*n:=by
      rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
      · have h':(n+1)*n=2*((n+1)*k):=by rw[h];ring
        rw[h',Nat.mul_div_cancel_left _ (by decide)]
      · have h':(n+1)*n=2*((k+1)*n):=by rw[h];ring
        rw[h',Nat.mul_div_cancel_left _ (by decide)]
    dsimp only[slotsN]
    simp only[Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
    nlinarith only [he]
end O1
end
section
namespace E1.C1.S1
open BF E1G.L1
open E1.J1 (qa)
lemma qaQ {Y:Type} [Group Y] (χ:Y→*E1.J1.C₂) :
    sC Y≤χ.ker:=by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨u,rfl⟩
  change χ (u*u)=1
  rw[map_mul]
  exact (show ∀v:E1.J1.C₂,v*v=1 by decide) _
lemma qat {Y V:Type} [Group Y] [Group V] [Finite Y] [Finite V]
    (p:Y→*V) (hp:Function.Surjective p) (hk:p.ker=sC Y) {s:ℕ}
    (hs:Nat.card (sC (Y⧸qa Y))=2^s) :
    Module.finrank Bit (LinearMap.range (inflate₂ p))+s=r₂ V:=by
  let e:=qde hp (fun χ=>hk▸qaQ χ)
  have h:=e.finrank_eq
  rw[qcG p hk hs] at h
  have hr:=LinearMap.finrank_range_add_finrank_ker (inflate₂ p)
  rw[←h] at hr
  exact hr
lemma zX {Y:Type} [Group Y] [Finite Y] {d s:ℕ}
    (p:Y→*Elementary.Vectors d) (hp:Function.Surjective p) (hk:p.ker=sC Y)
    (hs:Nat.card (sC (Y⧸qa Y))=2^s) :
    Module.finrank Bit (LinearMap.range (inflate₂ p))+s=d*(d+1)/2:=by
  rw[qat p hp hk hs,Elementary.elementary_r₂]
  have h:=O1.vg d
  dsimp only[O1.slotsN] at h
  have eq:d*(d+1)=d^2+d:=by ring
  rw[eq,←h]
  omega
end E1.C1.S1
end
section
namespace BF.Elementary
open Cocycle
variable {Y : Type} [Group Y] [Finite Y]
lemma qfT {d n r a:ℕ} (hY:Nat.card Y=2^(d+n))
    (f:Y→*Vectors d) (hf:Function.Surjective f) (hΦ:f.ker≤ frattini Y)
    (z:H₂ Y) (hr:2< r) (hra:r≤ a) (had:a≤ d) :
    Nat.card {x:LinearMap.range (inflate₂ f) // a≤ wo (z+x.val)} *
      zJ a r*2^(d.choose 2)≤ zJ d r *
      (Nat.card (LinearMap.range (inflate₂ f))*2^(3*(d*n+(d*(d-1)/2+d)-r₂ Y)/(r-2))):=by
  classical
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have dim:Module.finrank Bit (qh Y)=d:=
    (wj (zP d) n hY f hf hΦ).2.trans (zf d)
  let L:=LinearMap.range (inflate₂ f)
  let S (x:L):=LinearMap.ker (qeo (z+x.val))
  have fixed (v:Fin r→qh Y) (h:LinearIndependent Bit v) :
      Nat.card {x:L // ∀i,v i∈S x}*2^(d.choose 2)≤
        Nat.card L*2^(3*(d*n+(d*(d-1)/2+d)-r₂ Y)/(r-2)):=by
    let A:=Submodule.span Bit (Set.range v)
    have hA:Module.finrank Bit A=r:=by unfold A;rw[finrank_span_eq_card h,Fintype.card_fin]
    let embed (x:{x:L // ∀i,v i∈S x}) :
        {x:L // ∀b:A,qN b.val (z+x.val)=0}:=
      ⟨x.val,fun b=>by
        have sub:A≤ S x.val:=Submodule.span_le.mpr (fun y ⟨i,hi⟩=>hi▸x.property i)
        exact sub b.property⟩
    have hi:Function.Injective embed:=fun _ _ he=>Subtype.ext (congrArg (fun w:{x:L // ∀b:A,qN b.val (z+x.val)=0}=>w.val) he)
    exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective embed hi)).trans
      (qed hY f hf hΦ A hA z hr)
  have bound:=qcm S hra (had.trans_eq dim.symm) fixed
  rw[dim] at bound
  exact bound
lemma qja (d r:ℕ):zJ d r≤2^(d*r):=by
  have h:=Finset.prod_le_prod' (s:=(Finset.univ:Finset (Fin r)))
    (f:=fun i=>2^d-2^i.val) (g:=fun _=>2^d) (fun i _=>Nat.sub_le _ _)
  simpa [zJ,pow_mul] using h
lemma qgn {c z a d r M k:ℕ} (hr:r≤ a) (hd:a≤ d)
    (h:c*zJ a r*M≤ zJ d r*(z*2^k)) :
    c*M≤ z*2^(2+r*(d-a)+k):=by
  have hlow:=Nat.mul_le_mul_right (c*M) (qgX a r hr)
  have hupper:=Nat.mul_le_mul_left 4 (h.trans (Nat.mul_le_mul_right _ (qja d r)))
  have eq:d*r=a*r+r*(d-a):=by
    have h:=Nat.sub_add_cancel hd
    nlinarith only [congrArg (fun t=>t*r) h]
  rw[eq,pow_add] at hupper
  apply Nat.le_of_mul_le_mul_right (c:=2^(a*r)) _ (Nat.two_pow_pos _)
  rw[pow_add,pow_add]
  change c*M*2^(a*r)≤ z*(4*2^(r*(d-a))*2^k)*2^(a*r)
  change 2^(a*r)*(c*M)≤4*zJ a r*(c*M) at hlow
  nlinarith only [hlow,hupper]
lemma qeD {d n r a:ℕ} (hY:Nat.card Y=2^(d+n))
    (f:Y→*Vectors d) (hf:Function.Surjective f) (hΦ:f.ker≤ frattini Y)
    (z:H₂ Y) (hr:2< r) (hra:r≤ a) (had:a≤ d) :
    Nat.card {x:LinearMap.range (inflate₂ f) // a≤ wo (z+x.val)}*2^(d.choose 2)≤
      Nat.card (LinearMap.range (inflate₂ f))*2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-r₂ Y)/(r-2)):=
  qgn hra had (qfT hY f hf hΦ z hr hra had)
lemma qc8 {d n r a:ℕ} (hY:Nat.card Y=2^(d+n))
    (f:Y→*Vectors d) (hf:Function.Surjective f) (hΦ:f.ker≤ frattini Y)
    (hr:2< r) (hra:r≤ a) (had:a≤ d) :
    Nat.card {x:H₂ Y // x∉LinearMap.range (inflate₂ f)∧a≤ wo x}*2^(d.choose 2)≤
      Nat.card {x:H₂ Y // x∉LinearMap.range (inflate₂ f)} *
        2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-r₂ Y)/(r-2)):=by
  letI:Finite (H₂ Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  exact wl _ (a≤ wo ·) _ _ (fun z=>
    qeD hY f hf hΦ z hr hra had)
end BF.Elementary
end
section
namespace E1.D1.Actual
open CategoryTheory BF BF.Cocycle BF.Elementary
open E1.J1 (qa qQ)
open E1.C1 E1.C1.S1
open E1G.L1
variable {Q : Type} [Group Q] {m d s : ℕ}
lemma qgO (x:Vertex Q m) (hQ:qa Q=⊥) :
    Nonempty ((x.group⧸qa x.group)≃*Q):=by
  have hb:qa x.group≤ x.overData.ker:=by
    intro u hu
    have h:x.overData u∈qa Q:=qQ x.overData x.onto ⟨u,hu,rfl⟩
    rw[hQ] at h;exact h
  exact⟨(QuotientGroup.quotientMulEquivOfEq (le_antisymm hb x.deep)).trans
    (QuotientGroup.quotientKerEquivOfSurjective x.overData x.onto)⟩
lemma qgf (x:Vertex Q m) (hQ:qa Q=⊥) (hs:Nat.card (sC Q)=2^s) :
    Nat.card (sC (x.group⧸qa x.group))=2^s:=by
  obtain⟨e⟩:=qgO x hQ
  have b:=Nat.card_congr (e.subgroupMap (sC _)).toEquiv
  change Nat.card (sC _)=Nat.card ((sC _).map e.toMonoidHom) at b
  rw[K1.qn e.toMonoidHom e.surjective] at b
  exact b.trans hs
def q8 (p:Q→*Vectors d) (x:Vertex Q m):=p.comp x.overData
lemma wN (p:Q→*Vectors d) (hp:p.ker=sC Q) (x:Vertex Q m) :
    (q8 p x).ker=sC x.group:=by
  have eq:=Subgroup.comap_map_eq_self (x.deep.trans (wg x.group))
  rwa [K1.qn x.overData x.onto,←hp] at eq
lemma vv (p:Q→*Vectors d) (hf:Function.Surjective p) (hp:p.ker=sC Q)
    (hQ:qa Q=⊥) (hs:Nat.card (sC Q)=2^s) (x:Vertex Q m) :
    Module.finrank Bit (LinearMap.range (inflate₂ (q8 p x)))+s=d*(d+1)/2:=
  zX (q8 p x) (hf.comp x.onto) (wN p hp x) (qgf x hQ hs)
instance finite_h₂ (G:Type*) [Group G] [Finite G]:Finite (H₂ G):=
  Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
lemma qdK (i:ℕ) (x:Vertex Q m) (P:H₂ x.group→Prop) (test:Vertex Q m→Prop)
    [DecidablePred test] (h:∀z:vS x,test (next x z)→P z.val) :
    ((q2 i x).filter test).card≤ Nat.card {z:H₂ x.group // P z}:=by
  classical
  let S:=(q2 i x).filter test
  have witness (y:S):∃ a:vS x,y.val=next x a:=
    (vo.mp (Finset.mem_filter.mp y.property).1).2
  let a (y:S):=(witness y).choose
  have ha (y:S):y.val=next x (a y):=(witness y).choose_spec
  let emb (y:S):{z:H₂ x.group // P z}:=
    ⟨(a y).val,h _ ((ha y)▸(Finset.mem_filter.mp y.property).2)⟩
  have inj:Function.Injective emb:=by
    intro y w eq
    have eq':a y=a w:=Subtype.ext (congrArg (fun z:{z:H₂ x.group // P z}=>z.val) eq)
    exact Subtype.ext ((ha y).trans ((congrArg (next x) eq').trans (ha w).symm))
  simpa only [Nat.card_eq_finsetCard,S] using Nat.card_le_card_of_injective emb inj
lemma qiJ (i:ℕ) (x:Vertex Q m):(q2 i x).card≤2^(r₂ x.group):=by
  classical
  have h:=qdK i x (fun _=>True) (fun _=>True) (fun _ _=>trivial)
  simpa [
    Module.natCard_eq_pow_finrank (K:=Bit) (V:=H₂ x.group),Nat.card_zmod,r₂] using h
lemma zQ {G:Type*} [Group G] (z:H₂ G):qT (qF z)=z:=
  (Submodule.Quotient.mk_surjective (LinearMap.range (qm G)) z).choose_spec
lemma qjE (i:ℕ) {x y:Vertex Q (d+s)} (hy:y∈q2 i x)
    (p:Q→*Vectors d) (hf:Function.Surjective p) (hp:p.ker=sC Q) :
    y.gain≤ d:=by
  obtain⟨_,z,rfl⟩:=vo.mp hy
  have hs:Nat.card x.group=2^(d+(s+x.depth)):=by rw[x.size,Nat.add_assoc]
  have rank:=(wj (zP d) (s+x.depth) hs (q8 p x) (hf.comp x.onto)
    ((wN p hp x).le.trans (qR hs))).2.trans (zf d)
  change Module.finrank Bit (LinearMap.ker (qeo z.val))≤ d
  exact (Submodule.finrank_le _).trans_eq rank
noncomputable def qV (b i:ℕ) (x:Vertex Q m):=if i=x.depth then r₂ x.group-b else 0
lemma qik {b i:ℕ} {x y:Vertex Q m} (hy:y∈q2 i x) (hb:b< r₂ x.group)
    (hν:∀a:vS x,a.val≠0) :
    qV b (i+1) y≤ qV b i x+y.gain∧
      (y.exceptional=false→qV b (i+1) y+1≤ qV b i x):=by
  classical
  obtain⟨rfl,z,rfl⟩:=vo.mp hy
  let c:=qF z.val
  have hc:=qaF c (qcC _ ((zQ z.val)▸hν z))
  have recu:=hc.1
  rw[←w9,zQ] at recu
  have eb:=qgD c
  have hd:(next x z).depth=x.depth+1:=rfl
  simp only[qV,hd,if_true]
  constructor
  · change r₂ c.Twist-b≤ r₂ x.group-b+wo z.val
    omega
  · intro hn
    have hnot:¬Elementary.exceptional z.val:=of_decide_eq_false hn
    rw[←zQ z.val,qfW] at hnot
    change ¬(0< Module.finrank Bit (qdU c)∨vR c=1) at hnot
    have hε:vR c=0:=by omega
    have hâ:Module.finrank Bit (qdU c)=0:=by omega
    have en:=w9 c
    rw[zQ] at en
    change r₂ c.Twist-b+1≤ r₂ x.group-b
    omega
end E1.D1.Actual
end
section
namespace E1.C1.S1
open BF BF.Cocycle
open E1G.L1
open E1.J1 (qa)
variable {Y V : Type} [Group Y] [Group V] (p : Y→*V) (c : Cocycle Y)
lemma qaG:qT c∈LinearMap.range (inflate₂ p)↔
    ∃ b:Cocycle V,∃ f:c.Twist→*b.Twist,b.projTwist.comp f=p.comp c.projTwist∧
      f zbit=zbit:=by
  constructor
  · rintro⟨x,hx⟩
    obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (qm V)) x
    let b:=z9 z
    obtain⟨t,ht⟩:=(Submodule.Quotient.eq _).mp (show (Submodule.Quotient.mk (vF p z):H₂ Y)=Submodule.Quotient.mk c.asCycle from hx)
    have dt (x y:Y):t.val y+t.val (x*y)+t.val x=b.val (p x) (p y)-c.val x y:=
      congrArg (fun a:cycles₂ Y=>a.val.val x y) ht
    let f:c.Twist→*b.Twist:={
      toFun v:=(p v.1,v.2+t.val v.1)
      map_one':=Prod.ext p.map_one (by change 0+t.val 1=0;rw[zero_add];exact t.property)
      map_mul' x y:=Prod.ext (p.map_mul x.1 y.1) (by
        change x.2+y.2+c.val x.1 y.1+t.val (x.1*y.1)=(x.2+t.val x.1)+(y.2+t.val y.1)+b.val (p x.1) (p y.1)
        linear_combination (norm:=(ring_nf;simp[show (2:Bit)=0 by decide])) dt x.1 y.1) }
    exact⟨b,f,rfl,Prod.ext p.map_one (by change 1+t.val 1=1;rw[show t.val 1=0 from t.property,add_zero])⟩
  · rintro⟨b,f,hf,hb⟩
    have base_eq (v:c.Twist):(f v).1=p v.1:=DFunLike.congr_fun hf v
    let mark (x:Y):c.Twist:=(x,0)
    let kernelBit:c.Twist:=zbit
    let t (x:Y):=(f (mark x)).2
    have t0:t 1=0:=congrArg (fun z:b.Twist=>z.2) f.map_one
    have qjl (v:Y) (i:Bit):(f ((v,i):c.Twist)).2=t v+i:=by
      rcases zt i with rfl|rfl
      · exact (add_zero _).symm
      · have hz:((v,1):c.Twist)=mark v*kernelBit:=by
          change (v,1)=c.prod (v,0) (1,1)
          simp[prod,c.norm_right]
        rw[hz,f.map_mul,show f kernelBit=zbit from hb]
        change (f (mark v)).2+1+b.val (f (mark v)).1 1=t v+1
        rw[b.norm_right,add_zero]
    refine ⟨qT b,(Submodule.Quotient.eq _).mpr ?_⟩
    refine ⟨⟨t,t0⟩,?_⟩
    apply Subtype.ext;apply Subtype.ext;funext u v
    have h:=congrArg (fun z:b.Twist=>z.2) (f.map_mul (mark u) (mark v))
    change (f ((u*v,0+0+c.val u v):c.Twist)).2=(f (mark u)).2+(f (mark v)).2+b.val (f (mark u)).1 (f (mark v)).1 at h
    rw[zero_add,zero_add,qjl,base_eq (mark u),base_eq (mark v)] at h
    change t (u*v)+c.val u v=t u+t v+b.val (p u) (p v) at h
    change t v+t (u*v)+t u=b.val (p u) (p v)-c.val u v
    linear_combination (norm:=(ring_nf;simp[show (2:Bit)=0 by decide])) h
lemma vt {X:Type} [Group X] (b:Cocycle X) (k:b.projTwist.ker) :
    k.val*k.val=1:=by
  rcases k with ⟨⟨x,i⟩,h⟩
  change x=1 at h
  subst x
  change b.prod (1,i) (1,i)=(1,0)
  simp[prod,b.norm_left,qr]
lemma qdE {X:Type} [Group X] (b:Cocycle X) :
    (zbit:b.Twist)∈b.projTwist.ker:=rfl
open scoped commutatorElement in
lemma qdm {X E:Type} [Group X] [Group E]
    (b:Cocycle X) (f:E→*b.Twist) (hs:∀x:X,x*x=1) :
    qa E≤ f.ker:=by
  have sq:sC E≤(b.projTwist.comp f).ker:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,rfl⟩
    change (b.projTwist.comp f) (y*y)=1
    rw[map_mul];exact hs _
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
  · change f (w.val*w.val)=1
    rw[f.map_mul]
    exact vt b ⟨f w.val,sq w.property⟩
  · change f ⁅w.val,x⁆=1
    rw[map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (b.wq (sq w.property)) (f x)).symm
lemma qbk (hp:Function.Surjective p)
    (a:qg (p.comp c.projTwist))
    (ha:(a.val ⟨zbit,show p 1=1 from map_one p⟩).toAdd=1) :
    qT c∈LinearMap.range (inflate₂ p):=by
  let g:=p.comp c.projTwist
  let S:=qfw g (hp.comp c.z3)
  let A:=Additive.ofMul a
  let b:=z9 (zm S A)
  let f:c.Twist→*b.Twist:={
    toFun x:=(g x,qs S A x)
    map_one':=Prod.ext g.map_one (w5 S A)
    map_mul' x y:=Prod.ext (g.map_mul x y) (vV S A x y) }
  apply (qaG p c).mpr
  refine ⟨b,f,rfl,Prod.ext (map_one p) ?_⟩
  exact (vC S A ⟨zbit,show p 1=1 from map_one p⟩).trans ha
end E1.C1.S1
end
section
namespace E1.C1.S1
open BF E1G.L1
open E1.J1 (qa)
lemma qdi {A:Type} [Group A] [Finite A]
    (hs:∀x:A,x*x=1) (w:A) (hw:w≠1) :
    ∃ χ:A→*E1.J1.C₂,(χ w).toAdd=1:=by
  have hp:IsPGroup 2 A:=fun u=>⟨1,by simpa only [pow_one,pow_two] using hs u⟩
  obtain⟨s,hsize⟩:=hp.exists_card_eq
  obtain⟨i⟩:=ql hs hsize
  have he:∃ j,(i w).toAdd j≠0:=by
    by_contra! h
    apply hw
    exact i.injective ((show i w=1 from funext h).trans i.map_one.symm)
  obtain⟨j,hj⟩:=he
  let χ:A→*E1.J1.C₂:=
    (show Multiplicative (E1G.L1.V s)→*E1.J1.C₂ from
      { toFun:=fun x=>.ofAdd (x.toAdd j)
        map_one':=rfl
        map_mul' _ _:=rfl }).comp i.toMonoidHom
  exact⟨χ,(zt _).resolve_left hj⟩
variable {E Y V : Type} [Group E] [Group Y] [Group V]
lemma qcA (f:E→*Y) (hf:Function.Surjective f)
    (hc:f.ker≤ Subgroup.center E) (hb:∀x:f.ker,x.val*x.val=1)
    (w:E) (hw:f w∈sC Y) :
    let q:=QuotientGroup.mk' (qa E)
    q w∈Subgroup.center (E⧸qa E)∧q w*q w=1:=by
  let q:=QuotientGroup.mk' (qa E)
  have hq:=QuotientGroup.mk'_surjective (qa E)
  obtain⟨v,hv,e⟩:=(K1.qn f hf).ge hw
  let k:f.ker:=⟨v⁻¹*w,by change f (_*_)=1;rw[map_mul,map_inv,e,inv_mul_cancel]⟩
  have eq:w=v*k.val:=by simp[k]
  have hvc:q v∈Subgroup.center (E⧸qa E):=(zH E).1
    ((K1.qn q hq).le ⟨v,hv,rfl⟩)
  have hvb:q v*q v=1:=congrArg Subtype.val ((zH E).2
    ⟨q v,(K1.qn q hq).le ⟨v,hv,rfl⟩⟩)
  have hkc:q k.val∈Subgroup.center (E⧸qa E):=by
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain⟨x,rfl⟩:=hq z
    rw[←map_mul,←map_mul,Subgroup.mem_center_iff.mp (hc k.property) x]
  have hkb:q k.val*q k.val=1:=(q.map_mul ..).symm.trans (by rw[hb k,map_one])
  change q w∈_∧q w*q w=1
  rw[eq,q.map_mul]
  refine ⟨(Subgroup.center _).mul_mem hvc hkc,?_⟩
  have hcomm:Commute (q v) (q k.val):=(Subgroup.mem_center_iff.mp hvc _).symm
  calc
    q v*q k.val*(q v*q k.val)=(q v*q k.val)^2:=(pow_two _).symm
    _=q v^2*q k.val^2:=hcomm.mul_pow 2
    _=1:=by rw[pow_two,pow_two,hvb,hkb,one_mul]
lemma qdt [Finite E] (p:Y→*V) (hk:p.ker=sC Y)
    (f:E→*Y) (hf:Function.Surjective f) (hc:f.ker≤ Subgroup.center E)
    (hb:∀x:f.ker,x.val*x.val=1) (z:f.ker) (hz:z.val∉qa E) :
    ∃ a:qg (p.comp f),(a.val ⟨z.val,by change p (f z.val)=1;rw[show f z.val=1 from z.property,map_one]⟩).toAdd=1:=by
  let q:=QuotientGroup.mk' (qa E)
  let g:=p.comp f
  let W:=g.ker.map q
  let h:=(q.comp g.ker.subtype).codRestrict W (fun x=>⟨x.val,x.property,rfl⟩)
  have spec (w:g.ker):=qcA f hf hc hb w.val (hk▸(show f w.val∈p.ker from w.property))
  have sq (v:W):v*v=1:=by
    obtain⟨w,hw,e⟩:=v.property
    apply Subtype.ext
    change v.val*v.val=1
    rw[←e]
    exact (spec ⟨w,hw⟩).2
  let marker:g.ker:=⟨z.val,by change p (f z.val)=1;rw[show f z.val=1 from z.property,map_one]⟩
  have hn:h marker≠1:=by
    intro he;apply hz
    exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val he)
  obtain⟨χ,hχ⟩:=qdi sq (h marker) hn
  let a:=χ.comp h
  refine ⟨⟨a,?_⟩,hχ⟩
  intro x w
  apply congrArg χ
  apply Subtype.ext
  change q (x*w.val*x⁻¹)=q w.val
  rw[map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (spec w).1 (q x),mul_inv_cancel_right]
end E1.C1.S1
end
section
namespace E1.C1.S1
open BF BF.Cocycle
open E1G.L1
open E1.J1 (qa)
variable {Y V : Type} [Group Y] [Group V] [Finite Y]
lemma qcL (p:Y→*V) (hp:Function.Surjective p) (hk:p.ker=sC Y)
    (hV:∀x:V,x*x=1) (c:Cocycle Y) :
    (zbit:c.Twist)∈qa c.Twist↔qT c∉LinearMap.range (inflate₂ p):=by
  constructor
  · intro hz h
    obtain⟨b,f,_,hbit⟩:=(qaG p c).mp h
    have e:f (zbit:c.Twist)=1:=qdm b f hV hz
    rw[hbit] at e
    exact (by decide:(1:Bit)≠0) (congrArg (fun w:b.Twist=>w.2) e)
  · intro h
    by_contra hz
    obtain⟨a,ha⟩:=qdt p hk c.projTwist c.z3 c.wq
      (vt c) ⟨zbit,qdE c⟩ hz
    exact h (qbk p c hp a ha)
lemma qba {d:ℕ} (p:Y→*Elementary.Vectors d)
    (hp:Function.Surjective p) (hk:p.ker=sC Y) (c:Cocycle Y) :
    (zbit:c.Twist)∈qa c.Twist↔qT c∉LinearMap.range (inflate₂ p):=
  qcL p hp hk (fun x=>show x.toAdd+x.toAdd=0 from zl _) c
end E1.C1.S1
end
section
namespace E1.D1
def tail {X:Type*} (S:Finset X) (a:X→ℕ) (j:ℕ):=(S.filter (fun x=>j≤ a x)).card
private lemma qdL {X:Type*} (S:Finset X) (a:X→ℕ) {j r:ℕ} (h:r≤ j) :
    (S.filter (fun x=>a x=j)).card≤ tail S a r:=by
  apply Finset.card_le_card
  intro x hx
  obtain⟨hm,he⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm,he▸h⟩
private lemma qdG {X:Type*} (S:Finset X) (a:X→ℕ) {j r k E pay M:ℕ} (h:r≤ j)
    (hk:k+pay≤ E) (ht:tail S a r*2^E≤ M*2^pay) :
    (S.filter (fun x=>a x=j)).card*2^k≤ M:=by
  apply Nat.le_of_mul_le_mul_right (c:=2^pay) _ (by positivity)
  rw[Nat.mul_assoc,←pow_add]
  exact (Nat.mul_le_mul (qdL S a h) (Nat.pow_le_pow_right (by decide) hk)).trans ht
private lemma qhv {d s i t u Δ:ℕ} (hd:10000≤ d) (hs:s≤ d)
    (hi:i+u+1=t) (ht:2*(s+t)≤ d+2*Δ+1) (hu:2*Δ+12≤ u) :
    u*(d/100)+d+(d*(s+i)+s)≤(d-1)*(d-2)/2:=by
  have hq:2*(d/100)≤ d:=by omega
  have hsize:2*(s+i)+2*u+1≤ d+2*Δ:=by omega
  have h₁:=Nat.mul_le_mul_left d hsize
  have h₂:=Nat.mul_le_mul_left d hu
  have h₃:=Nat.mul_le_mul_left u hq
  have hd1:d=(d-2)+2:=by omega
  have hd2:d-1=(d-2)+1:=by omega
  apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
  rw[hd2]
  nlinarith only [h₁,h₂,h₃,hs,hd1,congrArg (fun x:ℕ=>x*x) hd1,Nat.zero_le d]
private lemma qgS {d u Δ:ℕ} (hd:10000≤ d) (hΔ:1000*Δ≤ d+1000) (hu:u<2*Δ+12) :
    u*d≤9*d^2/20:=by
  apply (Nat.le_div_iff_mul_le (by decide:0<20)).mpr
  have h:20*u≤9*d:=by omega
  have hh:=Nat.mul_le_mul_right d h
  nlinarith only [hh]
lemma qaW {X:Type*} (S:Finset X) (a:X→ℕ)
    {M d s t i u Δ K:ℕ} (hM:S.card≤ M) (hd:10000≤ d) (hs:s≤ d) (hΔ:1000*Δ≤ d+1000)
    (hi:i+u+1=t) (ht:2*(s+t)≤ d+2*Δ+1) (hK:K≤ d*(s+i)+s)
    (had:∀x∈S,a x≤ d)
    (hone:tail S a 1*2^((d-1)*(d-2)/2)≤ M*2^(d+K))
    (hmid:∀ j,d/100≤ j→j≤ d→tail S a j*2^((d/2-1000)*j)≤ M)
    (hhundred:tail S a 100*2^(9*d^2/20)≤ M) :
    (∑ x∈S,2^(min u (d/2-1000)*a x))≤
      M*((d+3)*2^(if u<2*Δ+12 then 100*u else 0)):=by
  let z:=min u (d/2-1000)
  let cost:=if u<2*Δ+12 then 100*u else 0
  have hz:z≤ u:=min_le_left ..
  have hza:z≤ d/2-1000:=min_le_right ..
  have price (j:ℕ) (hj:j≤ d) :
      (S.filter (fun x=>a x=j)).card*2^(z*j)≤ M*2^cost:=by
    by_cases hnear:u<2*Δ+12
    · change _≤ M*2^(if _ then _ else _)
      rw[if_pos hnear]
      by_cases hj100:100≤ j
      · have hprod:z*j+0≤9*d^2/20:=by
          rw[Nat.add_zero];exact (Nat.mul_le_mul hz hj).trans (qgS hd hΔ hnear)
        have hb:=qdG S a (k:=z*j) hj100 hprod (by simpa using hhundred)
        exact hb.trans (Nat.le_mul_of_pos_right _ (by positivity))
      · apply Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hM)
        apply Nat.pow_le_pow_right (by decide)
        rw[Nat.mul_comm 100]
        exact Nat.mul_le_mul hz (by omega)
    · change _≤ M*2^(if _ then _ else _)
      rw[if_neg hnear,pow_zero,Nat.mul_one]
      by_cases hj0:j=0
      · simpa [hj0] using ((Finset.card_filter_le S (fun x=>a x=0)).trans hM)
      by_cases hm:d/100≤ j
      · exact (Nat.mul_le_mul (qdL S a (le_refl j))
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hza))).trans (hmid j hm hj)
      · apply qdG S a (r:=1) (by omega) _ hone
        have h₁:=Nat.mul_le_mul hz (show j≤ d/100 by omega)
        have h₂:=qhv hd hs hi ht (Nat.le_of_not_gt hnear)
        omega
  have hmaps:∀ x∈S,a x∈Finset.range (d+1):=fun x hx=>Finset.mem_range.mpr (Nat.lt_succ_of_le (had x hx))
  change (∑ x∈S,2^(z*a x))≤ M*((d+3)*2^cost)
  rw[←Finset.sum_fiberwise_of_maps_to' hmaps (fun j=>2^(z*j))]
  calc
    _≤∑ _j∈Finset.range (d+1),M*2^cost:=by
      apply Finset.sum_le_sum
      intro j hj
      simpa using price j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _=(d+1)*(M*2^cost):=by simp
    _≤(d+3)*(M*2^cost):=Nat.mul_le_mul_right _ (by omega)
    _=_:=by ring
end E1.D1
end
section
namespace E1.D1
private lemma qgP {d K:ℕ} (hd:10000≤ d) (hK:5*K≤3*d^2) :
    3*K/(d/100-2)≤400*d:=by
  let r:=d/100-2
  let v:=3*K/r
  have h₂:d≤200*r:=by dsimp[r];omega
  have h₃:v*r≤3*K:=Nat.div_mul_le_self _ _
  have h₄:=Nat.mul_le_mul_right v h₂
  have h₅:=Nat.mul_le_mul_left 200 h₃
  have hx:d*v≤ d*(400*d):=by nlinarith only [hK,h₄,h₅,Nat.zero_le (d^2)]
  exact Nat.le_of_mul_le_mul_left hx (by omega)
private lemma qcF {d K j:ℕ} (hd:10000≤ d) (hK:5*K≤3*d^2) (hdj:j≤ d) :
    (d/2-1000)*j+(3+(d/100)*(d-j)+3*K/(d/100-2))≤ d*(d-1)/2:=by
  have hz:d/100≤ d/2-1000:=by omega
  have hq:=Nat.mul_le_mul_right (d-j) hz
  have he:(d/2-1000)*j+(d/2-1000)*(d-j)=(d/2-1000)*d:=by rw[←Nat.mul_add,Nat.add_sub_of_le hdj]
  have hcost:=qgP hd hK
  have half:(d/2-1000)*2+2000≤ d:=by omega
  have hm:=Nat.mul_le_mul_left d half
  have hsub:d-1+1=d:=by omega
  have hsub':=congrArg (d*·) hsub
  apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
  nlinarith only [hq,he,hcost,hm,hsub',hd]
private lemma qaS {d K:ℕ} (hd:10000≤ d) (hK:5*K≤3*d^2) :
    9*d^2/20+(3+100*(d-100)+3*K/(100-2))≤ d*(d-1)/2:=by
  change 9*d^2/20+(3+100*(d-100)+3*K/98)≤ d*(d-1)/2
  have hq:=Nat.div_mul_le_self (3*K) 98
  have hth:=Nat.div_mul_le_self (9*d^2) 20
  have hsub:=congrArg (d*·) (show d-1+1=d by omega)
  have hpos:=Nat.mul_le_mul_left d hd
  have hle:d-100≤ d:=Nat.sub_le _ _
  apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
  nlinarith only [hq,hth,hsub,hpos,hle,hK,hd]
private lemma qfC {n c X B k:ℕ} (he:n*2^X≤ c*2^B) (hk:k+B≤ X) :
    n*2^k≤ c:=by
  apply Nat.le_of_mul_le_mul_right (c:=2^B) _ (by positivity)
  rw[Nat.mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hk)).trans he
lemma qce {X:Type*} (S:Finset X) (a:X→ℕ) {M d K:ℕ}
    (hd:10000≤ d) (hK:5*K≤3*d^2)
    (hg:∀ r j:ℕ,3≤ r→ r≤ j→j≤ d→
      tail S a j*2^(d*(d-1)/2)≤ M*2^(3+r*(d-j)+3*K/(r-2))) :
    (∀ j,d/100≤ j→j≤ d→tail S a j*2^((d/2-1000)*j)≤ M)∧
      tail S a 100*2^(9*d^2/20)≤ M:=by
  constructor
  · intro j hj hdj
    exact qfC (hg (d/100) j (by omega) hj hdj) (qcF hd hK hdj)
  · exact qfC (hg 100 100 (by decide) le_rfl (by omega)) (qaS hd hK)
end E1.D1
end
section
namespace E1.D1
private lemma qfR {d s t i u Δ K:ℕ} (hd:10000≤ d) (hs:s≤ d)
    (hΔ:1000*Δ≤ d+1000) (ht:2*(s+t)≤ d+2*Δ+1) (hi:i+u+1=t) (hK:K≤ d*(s+i)+s) :
    5*K≤3*d^2:=by
  have h₁:2*(s+i)≤ d+2*Δ+1:=by omega
  have h₂:=Nat.mul_le_mul_left d h₁
  have h₃:=Nat.mul_le_mul_left d hΔ
  nlinarith only [h₂,h₃,hK,hs,Nat.mul_le_mul_left d hd]
lemma qcH {X:Type*} (ch:ℕ→X→Finset X) (h:ℕ→X→ℕ)
    (a:ℕ→X→X→ℕ) (K:ℕ→X→ℕ) {d s t b Δ:ℕ}
    (hd:10000≤ d) (hs:s≤ d) (hΔ:1000*Δ≤ d+1000) (ht:2*(s+t)≤ d+2*Δ+1)
    (hcap:∀ i< t,∀x,h i x≤(2*s+1)*s+2*s*i)
    (hcard:∀ i< t,∀x,(ch i x).card≤2^(b+h i x))
    (hstep:∀ i< t,∀x,∀y∈ch i x,h (i+1) y≤ h i x+a i x y)
    (hgain:∀ i< t,∀x,∀y∈ch i x,a i x y≤ d)
    (hK:∀ i< t,∀x,K i x≤ d*(s+i)+s)
    (hone:∀ i< t,∀x,tail (ch i x) (a i x) 1*2^((d-1)*(d-2)/2)≤2^(b+h i x)*2^(d+K i x))
    (hgauss:∀ i< t,∀x,∀r j:ℕ,3≤ r→ r≤ j→j≤ d→
      tail (ch i x) (a i x) j*2^(d*(d-1)/2)≤2^(b+h i x)*2^(3+r*(d-j)+3*K i x/(r-2)))
    (root:X) :
    let w:=t-(d/2-1000)
    let U:=2*Δ+12
    qbP ch t 0 root≤(d+3)^t*2^(t*(b+h 0 root)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
  dsimp only
  have hm (i u) (hi:i+(u+1)=t) (x:X) :
      (∑ y∈ch i x,2^(min u (d/2-1000)*a i x y))≤
       2^(b+h i x)*((d+3)*2^(if u<2*Δ+12 then 100*u else 0)):=by
    have hit:i< t:=by omega
    have hi':i+u+1=t:=by omega
    have hK':=hK i hit x
    obtain⟨hmid,hhundred⟩:=qce _ _ hd (qfR hd hs hΔ ht hi' hK') (hgauss i hit x)
    exact qaW _ _ (hcard i hit x) hd hs hΔ hi' ht hK' (hgain i hit x) (hone i hit x) hmid hhundred
  apply (qg4 ch h a (fun i x=>2^(b+h i x)) t b (d/2-1000) ((2*s+1)*s) (2*s) d (2*Δ+12)
    hcap (fun _ _ _=>le_refl _) hstep hm root).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  let w:=t-(d/2-1000)
  have hcost:w*((2*s+1)*s+2*s*w)≤(2*s+1)*w*(s+w):=by nlinarith only [Nat.zero_le (w^2)]
  exact Nat.add_le_add_right (Nat.add_le_add_left hcost _) _
end E1.D1
end
section
namespace E1.D1.Actual
open BF BF.Cocycle BF.Elementary CategoryTheory
open E1.J1 (qa)
open E1.C1 E1.C1.S1 E1G.L1
structure Root (d s:ℕ) where
  group:FiniteGrp.{0}
  size:Nat.card group=2^(d+s)
  elementary:group→*Vectors d
  onto:Function.Surjective elementary
  ker_eq:elementary.ker=sC group
  deep_trivial:qa group=⊥
  width:Nat.card (sC group)=2^s
variable {d s : ℕ} (R : Root d s)
abbrev qaf:=Vertex R.group (d+s)
abbrev b₀ (d s:ℕ):=d*(d+1)/2-s
lemma qc3 (d:ℕ):d*(d-1)/2+d=d*(d+1)/2:=by
  have h:=O1.vg d
  dsimp only[O1.slotsN] at h
  rw[show d*(d+1)=d^2+d by ring,←h]
  omega
lemma qcl (x:qaf R) :
    Module.finrank Bit (LinearMap.range (inflate₂ (q8 R.elementary x)))=b₀ d s:=by
  have h:=vv R.elementary R.onto R.ker_eq R.deep_trivial R.width x
  dsimp only[b₀];omega
lemma qew (x:qaf R):b₀ d s≤ r₂ x.group:=by
  rw[←qcl R x]
  exact Submodule.finrank_le _
lemma qaD (x:qaf R):b₀ d s+qV (b₀ d s) x.depth x=r₂ x.group:=by
  simp only[qV,if_true]
  have h:=qew R x
  omega
lemma qac (x:qaf R) (a:vS x) :
    a.val∉LinearMap.range (inflate₂ (q8 R.elementary x)):=by
  rw[←zQ a.val]
  exact (qba (q8 R.elementary x) (R.onto.comp x.onto) (wN _ R.ker_eq x) _).mp (a.property rfl)
lemma qhE (x:qaf R) (a:vS x):b₀ d s< r₂ x.group:=by
  let S:=LinearMap.range (inflate₂ (q8 R.elementary x))
  have hs:S<⊤:=lt_top_iff_ne_top.mpr (fun hh=>qac R x a (show a.val∈S from hh.symm▸Submodule.mem_top))
  have h:=Submodule.finrank_lt_finrank_of_lt hs
  rw[finrank_top,qcl] at h
  exact h
noncomputable def loss (i:ℕ) (x:qaf R):=if i=x.depth then d*(s+i)+(d*(d-1)/2+d)-r₂ x.group else 0
lemma qiy (i:ℕ) (x:qaf R):loss R i x≤ d*(s+i)+s:=by
  by_cases h:i=x.depth
  · rw[loss,if_pos h,qc3]
    have h₁:=qew R x
    dsimp only[b₀] at h₁
    omega
  · simp[loss,h]
private lemma qhb {i:ℕ} (x:qaf R) (P:H₂ x.group→Prop)
    (test:qaf R→Prop) [DecidablePred test]
    (good:∀a:vS x,test (next x a)→P a.val) {n k:ℕ}
    (cc:Nat.card {z:H₂ x.group // z∉LinearMap.range (inflate₂ (q8 R.elementary x))∧P z}*n≤
      Nat.card {z:H₂ x.group // z∉LinearMap.range (inflate₂ (q8 R.elementary x))}*k) :
    ((q2 i x).filter test).card*n≤2^(r₂ x.group)*k:=by
  have h:=qdK i x (fun z=>z∉LinearMap.range (inflate₂ (q8 R.elementary x))∧P z) test (fun a h=>And.intro (qac R x a) (good a h))
  apply ((Nat.mul_le_mul_right n h).trans cc).trans
  apply Nat.mul_le_mul_right k
  have hc:=Nat.card_le_card_of_injective
    (Subtype.val:{z:H₂ x.group // z∉LinearMap.range (inflate₂ (q8 R.elementary x))}→H₂ x.group)
    Subtype.val_injective
  rwa [Module.natCard_eq_pow_finrank (K:=Bit) (V:=H₂ x.group),Nat.card_zmod] at hc
private lemma qga (x:qaf R):Nat.card x.group=2^(d+(s+x.depth)):=by
  rw[x.size,Nat.add_assoc]
private lemma qfy (x:qaf R):(q8 R.elementary x).ker≤ frattini x.group:=
  (wN _ R.ker_eq x).le.trans (qR (qga R x))
lemma qgt {i r j:ℕ} (x:qaf R) (hr:3≤ r) (hrj:r≤ j) (hjd:j≤ d) :
    tail (q2 i x) Vertex.gain j*2^(d*(d-1)/2)≤
      2^(b₀ d s+qV (b₀ d s) i x)*2^(3+r*(d-j)+3*loss R i x/(r-2)):=by
  classical
  by_cases hi:i=x.depth
  · subst i
    have est:=qc8 (qga R x) (q8 R.elementary x) (R.onto.comp x.onto) (qfy R x)
      (by omega:2< r) hrj hjd
    rw[Nat.choose_two_right] at est
    have h:=qhb R (i:=x.depth) x (fun z=>j≤ wo z) (fun v=>j≤ v.gain) (fun _ h=>h) est
    rw[qaD,loss,if_pos rfl]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp[tail,q2,hi]
lemma qi7 {i:ℕ} (x:qaf R) (hd:1≤ d) :
    tail (q2 i x) Vertex.gain 1*2^((d-1)*(d-2)/2)≤
      2^(b₀ d s+qV (b₀ d s) i x)*2^(d+loss R i x):=by
  classical
  by_cases hi:i=x.depth
  · subst i
    let L:=LinearMap.range (inflate₂ (q8 R.elementary x))
    let D:=d*(d-1)/2
    let K:=d*(s+x.depth)+(D+d)-r₂ x.group
    have cc:Nat.card {z:H₂ x.group // z∉L∧0< wo z}*2^(D+d)≤
        Nat.card {z:H₂ x.group // z∉L}*2^(d+K):=by
      apply wl
      intro z
      have h:=qeT (qga R x) (q8 R.elementary x) (R.onto.comp x.onto) (qfy R x) hd z
      apply h.trans
      rw[pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans_eq (by ring)
    have h:=qhb R (i:=x.depth) x (fun z=>0< wo z) (fun v=>1≤ v.gain) (fun _ h=>h) cc
    have he:(d-1)*(d-2)/2≤ D+d:=(Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le ..) (by omega))).trans (Nat.le_add_right ..)
    rw[qaD,loss,if_pos rfl]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) he)).trans h
  · simp[tail,q2,hi]
end E1.D1.Actual
end
section
namespace BinaryCapacity
open E1.J1 E1.C1 E1.C1.S1
open E1G.L1 K1
open scoped commutatorElement
lemma qcO {G H:Type*} [Group G] [Group H] (f:G→*H) :
    (sC G).map f≤ sC H:=by
  rw[sC,MonoidHom.map_closure,Subgroup.closure_le]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact (map_mul f x x).symm▸Subgroup.subset_closure ⟨f x,rfl⟩
lemma qcP {G H:Type*} [Group G] [Group H] (f:G→*H) :
    (qa G).map f≤ qa H:=by
  rw[qa,MonoidHom.map_closure,Subgroup.closure_le]
  have lift (x:sC G):f x.val∈sC H:=qcO f ⟨x.val,x.property,rfl⟩
  rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
  · rw[map_mul];exact Subgroup.subset_closure (.inl ⟨⟨_,lift x⟩,rfl⟩)
  · rw[map_commutatorElement];exact Subgroup.subset_closure (.inr ⟨(⟨_,lift x⟩,f y),rfl⟩)
lemma qcq (G:Type*) [Group G]:(sC G).Characteristic:=
  Subgroup.characteristic_iff_map_le.mpr (fun e=>qcO e.toMonoidHom)
lemma vh {G:Type*} [Group G] (H:Subgroup G) (h:sC G≤ H) :
    H.Normal:=by
  constructor
  intro x hx g
  have w:⁅g,x⁆∈H:=h (qL G (qc g x).property)
  have e:g*x*g⁻¹=⁅g,x⁆*x:=by rw[commutatorElement_def];group
  exact e▸H.mul_mem w hx
lemma qgM {G:Type} [Group G] [Finite G] {m:ℕ}
    (hc:Nat.card G=2^m) (h:sC G≤ qa G):sC G=⊥:=by
  induction m generalizing G with
  | zero=>
    have hx:Nat.card G=1:=hc
    have hsub:Subsingleton G:=(Nat.card_eq_one_iff_unique.mp hx).1
    exact eq_bot_iff.mpr (fun x _=>Subgroup.mem_bot.mpr (hsub.elim x 1))
  | succ m ih=>
    obtain⟨u,_,hz,ho⟩:=zb Nat.prime_two (IsPGroup.of_card hc) ⊤
      (by rw[Subgroup.card_top,hc];exact dvd_pow_self _ (Nat.succ_ne_zero _))
    let N:=Subgroup.zpowers u
    let _:N.Normal:=qI u hz
    let q:=QuotientGroup.mk' N
    have sq:=QuotientGroup.mk'_surjective N
    have hle:sC (G⧸N)≤ qa (G⧸N):=by
      rw[←qn q sq,←q7 q sq]
      exact Subgroup.map_mono h
    have hi:=ih (zj (by decide:0<2) ho hc) hle
    have hk:sC G≤ N:=(QuotientGroup.ker_mk' N)▸
      (Subgroup.map_eq_bot_iff _).mp ((qn q sq).trans hi)
    have hcard:Nat.card N=2:=(Nat.card_zpowers u).trans ho
    have hcent:N≤ Subgroup.center G:=Subgroup.zpowers_le.mpr hz
    have bit (x:N):x*x=1:=by
      simpa only [hcard,pow_two] using (pow_card_eq_one' (x:=x))
    have z:=qaL hc (by rw[qG hc];exact hk.trans hcent)
      (fun x=>by
        have hx:=hk ((qG hc).le x.property)
        exact Subtype.ext (congrArg (fun z:N=>z.val) (bit ⟨x.val,hx⟩)))
    exact eq_bot_iff.mpr (h.trans z.le)
lemma qhp {G:Type} [Group G] [Finite G] {m:ℕ} (hc:Nat.card G=2^m)
    (H:Subgroup G) (hH:sC G≤ H)
    (hspan:sC G≤(sC H).map H.subtype⊔qa G) :
    (sC H).map H.subtype=sC G:=by
  letI:=vh H hH
  letI:=qcq H
  let K:=(sC H).map H.subtype
  let q:=QuotientGroup.mk' K
  have sq:=QuotientGroup.mk'_surjective K
  have vanish:K.map q=⊥:=(Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).ge
  have le:=Subgroup.map_mono (f:=q) hspan
  change (sC G).map q≤(K⊔qa G).map q at le
  rw[qn q sq,Subgroup.map_sup,vanish,bot_sup_eq,q7 q sq] at le
  obtain⟨n,hn⟩:=((IsPGroup.of_card hc).to_quotient K).exists_card_eq
  have hbot:=qgM hn le
  have hk:sC G≤ q.ker:=(Subgroup.map_eq_bot_iff _).mp ((qn q sq).trans hbot)
  exact le_antisymm (qcO H.subtype) (hk.trans (QuotientGroup.ker_mk' K).le)
end BinaryCapacity
end
section
namespace BinaryCapacity
open E1.J1 E1.C1 E1.C1.S1
open E1G.L1
open scoped commutatorElement
lemma qiu {G:Type*} [Group G] (H:Subgroup G) (hH:sC G≤ H)
    (hΦ:(sC H).map H.subtype=sC G) :
    (qa H).map H.subtype=qa G:=by
  letI:=vh H hH
  let K:=(qa H).map H.subtype
  let q:=QuotientGroup.mk' K
  let h:=q.comp H.subtype
  have kill (x:H) (hx:x∈qa H):h x=1:=(QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩
  have square (x:sC H):h x.val*h x.val=1:=by
    rw[←map_mul]
    exact kill _ (Subgroup.subset_closure (.inl ⟨x,rfl⟩))
  have central (x:sC H) (y:H):h x.val*h y=h y*h x.val:=by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw[←map_commutatorElement]
    exact kill _ (Subgroup.subset_closure (.inr ⟨(x,y),rfl⟩))
  have fix (g:G) (x:H) (hx:x∈sC H) :
      q (g*x.val*g⁻¹)=h x:=by
    let h':=q.comp ((MulAut.conj g).toMonoidHom.comp H.subtype)
    apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=Set.range (fun y:H=>y*y)) _ hx
    rintro _ ⟨y,rfl⟩
    let n:=⁅g,y.val⁆
    have hn:n∈(sC H).map H.subtype:=hΦ.ge (qL G (qc g y.val).property)
    obtain⟨w,hw,he⟩:=hn
    have wh:g*y.val*g⁻¹=w.val*y.val:=by rw[←show n=w.val from he.symm];dsimp[n,commutatorElement_def];group
    have eq:h' y =h w*h y:=by change q (g*y.val*g⁻¹)=q w.val*q y.val;rw[wh,map_mul]
    rw[map_mul,map_mul,eq]
    have comm:=central ⟨w,hw⟩ y
    calc
      h w*h y*(h w*h y)=(h w*(h y*h w))*h y:=by group
      _=(h w*h w)*(h y*h y):=by rw[←comm];group
      _=h y*h y:=by rw[square ⟨w,hw⟩,one_mul]
  refine le_antisymm (qcP H.subtype) ?_
  change qa G≤ K
  rw[←QuotientGroup.ker_mk' K,qa,Subgroup.closure_le]
  rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
  · obtain⟨v,hv,e⟩:=hΦ.ge x.property
    change q (x.val*x.val)=1
    rw[←e,map_mul]
    exact square ⟨v,hv⟩
  · obtain⟨v,hv,e⟩:=hΦ.ge x.property
    have hg:=fix g v hv
    change q (g*v.val*g⁻¹)=q v.val at hg
    rw[map_mul,map_mul,map_inv] at hg
    have comm:=mul_inv_eq_iff_eq_mul.mp hg
    change q ⁅x.val,g⁆=1
    rw[←e,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr comm.symm
lemma qaE {G:Type} [Group G] [Finite G] {m:ℕ} (hc:Nat.card G=2^m)
    (H:Subgroup G) (hH:sC G≤ H)
    (hspan:sC G≤(sC H).map H.subtype⊔qa G) :
    (sC H).map H.subtype=sC G∧
      (qa H).map H.subtype=qa G:=by
  let h:=qhp hc H hH hspan
  exact⟨h,qiu H hH h⟩
end BinaryCapacity
end
section
namespace BinaryCapacity
open E1.J1 E1.C1.S1 E1G.L1 K1
def qfv {E G:Type*} [Group E] [Group G] (f:E→*G) (H:Subgroup G) :
    H.comap f→*H:=(f.comp (H.comap f).subtype).codRestrict H (fun x=>x.property)
lemma qb7 {E G:Type*} [Group E] [Group G]
    (f:E→*G) (hf:Function.Surjective f) (H:Subgroup G) :
    Function.Surjective (qfv f H):=by
  intro x
  obtain⟨y,hy⟩:=hf x.val
  exact⟨⟨y,show f y∈H from hy▸x.property⟩,Subtype.ext hy⟩
lemma qfc {E G:Type} [Group E] [Finite E] [Group G] {m:ℕ}
    (hc:Nat.card E=2^m) (f:E→*G) (hf:Function.Surjective f)
    (hk:f.ker≤ qa E) (H:Subgroup G) (hH:sC G≤ H)
    (hΦ:(sC H).map H.subtype=sC G) :
    (qa (H.comap f)).map (H.comap f).subtype=qa E:=by
  let M:=H.comap f
  let p:=qfv f H
  have sp:=qb7 f hf H
  have sq:sC E≤ M:=
    fun x hx=>hH ((qcO f) (show f x∈(sC E).map f from ⟨x,hx,rfl⟩))
  apply (qaE hc M sq _).2
  intro x hx
  obtain⟨v,hv,he⟩:=hΦ.ge ((qcO f) (show f x∈(sC E).map f from ⟨x,hx,rfl⟩))
  obtain⟨w,hw,ew⟩:=(qn p sp).ge hv
  have ew':f w.val=f x:=(congrArg Subtype.val ew).trans he
  have z:x*w.val⁻¹∈f.ker:=by rw[MonoidHom.mem_ker,map_mul,map_inv,ew',mul_inv_cancel]
  have m₁:x*w.val⁻¹∈(sC M).map M.subtype⊔qa E:=(show qa E≤(sC M).map M.subtype⊔qa E from le_sup_right) (hk z)
  have m₂:w.val∈(sC M).map M.subtype⊔qa E:=(show (sC M).map M.subtype≤(sC M).map M.subtype⊔qa E from le_sup_left) (show w.val∈(sC M).map M.subtype from ⟨w,hw,rfl⟩)
  simpa only [inv_mul_cancel_right] using Subgroup.mul_mem _ m₁ m₂
open BF BF.Cocycle
def wO {G:Type*} [Group G] (c:Cocycle G) (H:Subgroup G):Cocycle H:=
  z9 (vF H.subtype c.asCycle)
def qd6 {G:Type*} [Group G] (c:Cocycle G) (H:Subgroup G) :
    (wO c H).Twist≃*H.comap c.projTwist where
  toFun z:=⟨(z.1.val,z.2),z.1.property⟩
  invFun z:=(⟨z.val.1,z.property⟩,z.val.2)
  left_inv _:=rfl
  right_inv _:=rfl
  map_mul' _ _:=rfl
lemma qiz {G:Type*} [Group G] (c:Cocycle G) (S:Subgroup c.Twist)
    (h:zbit∈S):c.projTwist.ker≤ S:=by
  rintro⟨x,t⟩ (hx:x=1)
  subst x
  rcases zt t with rfl|rfl
  · exact S.one_mem
  · exact h
lemma qcx {G:Type} [Group G] [Finite G] {m:ℕ}
    (hc:Nat.card G=2^m) (H:Subgroup G) (hH:sC G≤ H)
    (hΦ:(sC H).map H.subtype=sC G) (c:Cocycle G) :
    zbit∈qa (wO c H).Twist↔zbit∈qa c.Twist:=by
  let e:=qd6 c H
  let M:=H.comap c.projTwist
  have hcE:Nat.card c.Twist=2^(m+1):=by rw[c.card_twist,hc,pow_succ,Nat.mul_comm]
  constructor
  · intro hx
    have h₁:e (zbit:(wO c H).Twist)∈qa M:=
      qcP e.toMonoidHom ⟨_,hx,rfl⟩
    exact qcP M.subtype ⟨_,h₁,rfl⟩
  · intro h
    have eq:=qfc hcE c.projTwist c.z3 (qiz c _ h) H hH hΦ
    obtain⟨x,hx,he⟩:=eq.ge h
    have eq':x=e (zbit:(wO c H).Twist):=Subtype.ext he
    rw[eq'] at hx
    obtain⟨y,hy,ey⟩:=(q7 e.toMonoidHom e.surjective).ge hx
    exact e.injective ey▸hy
end BinaryCapacity
end
section
namespace E1.J1
open scoped commutatorElement
lemma qb4 {I G:Type} [Fintype I] [Group G] [Finite G] (f:I→G)
    (gen:Subgroup.closure (Set.range f)=⊤) :
    ∃S:Finset I,Subgroup.closure (f '' (S:Set I))=⊤∧2^S.card≤ Nat.card G:=by
  classical
  let H (S:Finset I):=Subgroup.closure (f '' (S:Set I))
  let C:=Finset.univ.filter (fun S:Finset I=>2^S.card≤ Nat.card (H S))
  have ne:C.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp[H]⟩⟩
  obtain⟨S,hs,maxH⟩:=C.exists_max_image (fun S=>Nat.card (H S)) ne
  have bound:=(Finset.mem_filter.mp hs).2
  have top:H S=⊤:=by
    by_contra h
    have missing:∃i,f i∉H S:=by
      by_contra! hall
      exact h (top_unique (gen▸(Subgroup.closure_le (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
    obtain⟨i,hi⟩:=missing
    let T:=insert i S
    have ni:i∉S:=fun mem=>hi (Subgroup.subset_closure ⟨i,mem,rfl⟩)
    have sub:H S≤ H T:=Subgroup.closure_mono (Set.image_mono (by intro x hx;exact Finset.mem_insert_of_mem hx))
    have nle:¬H T≤ H S:=fun h'=>hi (h' (Subgroup.subset_closure ⟨i,Finset.mem_insert_self ..,rfl⟩))
    let j:=(H S).relIndex (H T)
    have jpos:0< j:=Nat.card_pos
    have jn:j≠1:=fun h'=> nle (Subgroup.relIndex_eq_one.mp h')
    have eq:j*Nat.card (H S)=Nat.card (H T):=by
      rw[←Nat.card_congr (Subgroup.subgroupOfEquivOfLe sub).toEquiv]
      exact ((H S).subgroupOf (H T)).index_mul_card
    have big:2*Nat.card (H S)≤ Nat.card (H T):=eq▸Nat.mul_le_mul_right _ (show 2≤ j by omega)
    have tc:T∈C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw[show T.card=S.card+1 from Finset.card_insert_of_notMem ni,pow_succ',Nat.mul_comm 2]
      exact (Nat.mul_le_mul_right 2 bound).trans ((Nat.mul_comm ..).le.trans big)⟩
    have hg:=maxH T tc
    have positive:=Nat.card_pos (α:=H S)
    omega
  refine ⟨S,top,bound.trans (H S).card_le_card_group⟩
end E1.J1
end
section
namespace Erdos1160.ChiefFactors
lemma qaV {d p:ℕ} (hp:0< p) {G:Type*} [Group G] (z:Fin d→G)
    (hz:∀ i,z i^p=1) (hc:Pairwise fun i j=>Commute (z i) (z j)) :
    Finite (Subgroup.closure (Set.range z))∧Nat.card (Subgroup.closure (Set.range z))≤ p^d:=by
  let S (i:Fin d):=Subgroup.zpowers (z i)
  have hco:Pairwise (fun i j:Fin d=>∀ (x:S i) (y:S j),Commute ((S i).subtype x) ((S j).subtype y)):=by
    change Pairwise (fun i j:Fin d=>∀ (x:S i) (y:S j),Commute (x:G) (y:G))
    intro i j h x y
    obtain⟨u,hu⟩:=x.property
    obtain⟨v,hv⟩:=y.property
    rw[←hu,←hv]
    exact ((hc h).zpow_left _).zpow_right _
  let f:=MonoidHom.noncommPiCoprod (fun i=>(S i).subtype) hco
  let _ (i:Fin d):Finite (S i):=Nat.finite_of_card_ne_zero (by
    rw[Nat.card_zpowers]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,hz i⟩).orderOf_pos.ne')
  have hsize (i:Fin d):Nat.card (S i)≤ p:=by
    rw[Nat.card_zpowers]
    exact Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one (hz i))
  have sub:Subgroup.closure (Set.range z)≤ f.range:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change z i∈(MonoidHom.noncommPiCoprod (fun i=>(S i).subtype) hco).range
    rw[MonoidHom.noncommPiCoprod_range (fun i=>(S i).subtype) (hcomm:=hco)]
    apply (le_iSup (fun i:Fin d=>(S i).subtype.range) i)
    exact⟨⟨z i,Subgroup.mem_zpowers _⟩,rfl⟩
  let _:Finite f.range:=Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hfin:Finite (Subgroup.closure (Set.range z)):=Finite.of_injective
    (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)
  refine ⟨hfin,?_⟩
  calc
    _≤ Nat.card f.range:=Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective sub)
    _≤ Nat.card ((i:Fin d)→S i):=Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
    _=∏ i:Fin d,Nat.card (S i):=Nat.card_pi
    _≤∏ _:Fin d,p:=Finset.prod_le_prod' (fun i _=>hsize i)
    _=_:=by simp
end Erdos1160.ChiefFactors
end
section
namespace Erdos1160.CohomCapacity
open E1.J1 E1G.L1
private lemma qe7 {Y:Type} [Group Y] (x y:Y⧸sC Y):Commute x y:=by
  have h (a:Y⧸sC Y):a*a=1:=by
    obtain⟨w,rfl⟩:=QuotientGroup.mk'_surjective (sC Y) a
    rw[←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)
  have hi (a:Y⧸sC Y):a⁻¹=a:=inv_eq_of_mul_eq_one_left (h a)
  exact calc x*y=(x*y)⁻¹:=(hi _).symm
             _=y*x:=by rw[mul_inv_rev,hi,hi]
lemma qcs (Y:Type) [Group Y] [Finite Y] {s:ℕ}
    (hs:Nat.card (sC (Y⧸qa Y))=2^s) :
    ∃ H:Subgroup Y,sC Y≤ H∧
      sC Y≤(sC H).map H.subtype⊔qa Y∧
      (sC Y).relIndex H≤2^s:=by
  classical
  let _:=Fintype.ofFinite Y
  let Q:=Y⧸qa Y
  let π:=QuotientGroup.mk' (qa Y)
  let sq (y:Y):sC Q:=⟨π y*π y,Subgroup.subset_closure ⟨π y,rfl⟩⟩
  have gen:Subgroup.closure (Set.range sq)=⊤:=by
    let D:=Subgroup.closure (Set.range sq)
    have all:sC Q≤ D.map (sC Q).subtype:=by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨w,rfl⟩
      obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective (qa Y) w
      exact⟨sq y,Subgroup.subset_closure ⟨y,rfl⟩,rfl⟩
    apply top_unique
    intro z _
    obtain⟨v,hv,h⟩:=all z.property
    exact (Subtype.ext h:v=z)▸hv
  obtain⟨T,hgen,hnum⟩:=qb4 sq gen
  let p:=QuotientGroup.mk' (sC Y)
  let e:=(Fintype.equivFin T).symm
  let z (i:Fin (Fintype.card T)):=p (e i).val
  let R:=Subgroup.closure (Set.range z)
  let H:=R.comap p
  have chosen (y:Y) (hy:y∈T):y∈H:=by
    apply Subgroup.subset_closure
    exact⟨e.symm ⟨y,hy⟩,by simp[z]⟩
  have h0:p.ker=sC Y:=QuotientGroup.ker_mk' _
  refine ⟨H,h0▸Subgroup.ker_le_comap _ _,?_,?_⟩
  · let D:=(sC H).map H.subtype
    let L:=D.map π
    have all:(sC Q)≤ L:=by
      have sub:Subgroup.closure (sq '' (T:Set Y))≤ L.comap (sC Q).subtype:=by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨y,hy,rfl⟩
        let w:H:=⟨y,chosen y hy⟩
        exact⟨y*y,⟨w*w,Subgroup.subset_closure ⟨w,rfl⟩,rfl⟩,map_mul π y y⟩
      rw[hgen] at sub
      exact fun x hx=>sub (Subgroup.mem_top (⟨x,hx⟩:sC Q))
    have hmap:(sC Y).map π≤ D.map π:=(K1.qn π (QuotientGroup.mk'_surjective _)).le.trans all
    have h:=(Subgroup.map_le_iff_le_comap).mp hmap
    rwa [Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at h
  · have order (i):(z i)^2=1:=by
      rw[pow_two,←show p ((e i).val*(e i).val)=z i*z i from map_mul ..]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨(e i).val,rfl⟩)
    have hc:=(ChiefFactors.qaV (by decide:0<2) z order
      (fun i j _=>qe7 ..)).2
    rw[←h0,Subgroup.relIndex_ker,Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _]
    exact hc.trans ((Fintype.card_coe T)▸hs▸hnum)
end Erdos1160.CohomCapacity
end
section
namespace BinaryCapacity
open E1.J1 (qa)
open E1.C1.S1 E1G.L1
open BF BF.Cocycle BF.Elementary
open K1
lemma qeJ {X Y:Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] [Finite X] [Finite Y]
    (L:Submodule Bit X) (M:Submodule Bit Y) (f:X→ₗ[Bit]Y)
    (hf:M.comap f=L):Module.finrank Bit (X⧸L)≤ Module.finrank Bit (Y⧸M):=by
  let g:=L.mapQ M f hf.ge
  have hker:LinearMap.ker g=⊥:=by
    apply eq_bot_iff.mpr
    intro t
    induction t using Submodule.Quotient.induction_on with
    | _ t=>
      intro ht
      change Submodule.Quotient.mk (p:=M) (f t)=0 at ht
      apply (Submodule.Quotient.mk_eq_zero L).mpr
      exact hf.le ((Submodule.Quotient.mk_eq_zero M).mp ht)
  exact LinearMap.finrank_le_finrank_of_injective (f:=g) (LinearMap.ker_eq_bot.mp hker)
def qin {G:Type} [Group G] {d:ℕ} (f:G→*Vectors d):=
  ∀c:Cocycle G,zbit∈qa c.Twist↔qT c∉LinearMap.range (inflate₂ f)
lemma qeH {G:Type} [Group G] [Finite G] {m d k:ℕ} (hc:Nat.card G=2^m)
    (H:Subgroup G) (hH:sC G≤ H) (hΦ:(sC H).map H.subtype=sC G)
    (f:G→*Vectors d) (p:H→*Vectors k) (detG:qin f) (detH:qin p) :
    Module.finrank Bit (H₂ G⧸LinearMap.range (inflate₂ f))≤
      Module.finrank Bit (H₂ H⧸LinearMap.range (inflate₂ p)):=by
  letI:Finite (H₂ G):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  letI:Finite (H₂ H):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  apply qeJ _ _ (inflate₂ H.subtype)
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ u=>
    let c:=z9 u
    change qT (wO c H)∈LinearMap.range (inflate₂ p)↔
      qT c∈LinearMap.range (inflate₂ f)
    exact not_iff_not.mp (((detH _).symm.trans (qcx hc H hH hΦ c)).trans (detG c))
lemma vM (G:Type) [Group G] :
    Nat.card (sC (G⧸qa G))=(qa G).relIndex (sC G):=by
  let q:=QuotientGroup.mk' (qa G)
  rw[←qn q (QuotientGroup.mk'_surjective _),←Subgroup.relIndex_ker,QuotientGroup.ker_mk']
lemma qcp {G:Type} [Group G] [Finite G] {k:ℕ}
    (hc:(sC G).index=2^k):∃p:G→*Vectors k,Function.Surjective p∧p.ker=sC G:=by
  let q:=QuotientGroup.mk' (sC G)
  have hq:=QuotientGroup.mk'_surjective (sC G)
  have sq (z:G⧸sC G):z*z=1:=by
    obtain⟨x,rfl⟩:=hq z
    rw[←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨x,rfl⟩)
  obtain⟨i⟩:=ql sq hc
  refine ⟨i.toMonoidHom.comp q,i.surjective.comp hq,?_⟩
  rw[←MonoidHom.comap_ker,MonoidHom.ker_eq_bot _ i.injective,MonoidHom.comap_bot,QuotientGroup.ker_mk']
lemma qct {G:Type} [Group G] [Finite G] {m d s j:ℕ}
    (hc:Nat.card G=2^m) (hs:Nat.card (sC (G⧸qa G))=2^s)
    (hj:Nat.card (qa G)=2^j) (f:G→*Vectors d) (hf:Function.Surjective f)
    (hker:f.ker=sC G)
    (detect:∀ {A:Type} [Group A] [Finite A] {v:ℕ} (p:A→*Vectors v),
      Function.Surjective p→p.ker=sC A→qin p) :
    r₂ G+s≤ d*(d+1)/2+(s*(s+1)+s*j):=by
  classical
  obtain⟨H,hH,hspan,hsmall⟩:=Erdos1160.CohomCapacity.qcs G hs
  obtain⟨sq,th⟩:=qaE hc H hH hspan
  have hsH:Nat.card (sC (H⧸qa H))=2^s:=by
    rw[vM,←Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective,th,sq,←vM,hs]
  have cardΦ:Nat.card (sC G)=2^(s+j):=by
    rw[vM] at hs
    have eq:(qa G).relIndex (sC G)*Nat.card (qa G)=Nat.card (sC G):=by
      rw[←Nat.card_congr (Subgroup.subgroupOfEquivOfLe (wg G)).toEquiv]
      exact ((qa G).subgroupOf (sC G)).index_mul_card
    rw[←eq,hs,hj,pow_add]
  have hΦH:Nat.card (sC H)=2^(s+j):=by
    rw[←Subgroup.card_map_of_injective H.subtype_injective,sq,cardΦ]
  have hix:(sC H).index≤2^s:=by
    have e:=Subgroup.relIndex_map_map_of_injective (sC H) ⊤ H.subtype_injective
    rw[sq,←MonoidHom.range_eq_map,H.range_subtype,Subgroup.relIndex_top_right] at e
    exact e.ge.trans hsmall
  obtain⟨k,hk⟩:=(((IsPGroup.of_card hc).to_subgroup H).to_quotient (sC H)).exists_card_eq
  change (sC H).index=2^k at hk
  have hks:k≤ s:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp (hk▸hix)
  obtain⟨p,hp,hpk⟩:=qcp hk
  have horder:Nat.card H=2^(k+(s+j)):=by rw[←(sC H).index_mul_card,hk,hΦH,←pow_add]
  have rel:=qeH hc H hH sq f p (detect f hf hker) (detect p hp hpk)
  letI:Finite (H₂ G):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  letI:Finite (H₂ H):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have rankG:=Submodule.finrank_quotient_add_finrank (LinearMap.range (inflate₂ f))
  have rankH:=Submodule.finrank_quotient_add_finrank (LinearMap.range (inflate₂ p))
  have dG:=zX f hf hker hs
  have dH:=zX p hp hpk hsH
  have hfr:p.ker≤ frattini H:=hpk.le.trans (qR horder)
  have growth:=(wj (zP k) (s+j) horder p hp hfr).1
  rw[zf,elementary_r₂] at growth
  have eq:k*(k-1)/2+k=k*(k+1)/2:=by
    have h:=O1.vg k
    dsimp only[O1.slotsN] at h
    have eq:k*(k+1)=k^2+k:=by ring
    rw[eq,←h];omega
  rw[eq] at growth
  change _=r₂ G at rankG
  change _=r₂ H at rankH
  have hl:=Nat.mul_le_mul_left (s+j) hks
  nlinarith only [rel,rankG,rankH,dG,dH,growth,hl]
end BinaryCapacity
end
section
namespace BinaryCapacity
open E1.J1 (qa)
open E1.C1.S1 E1G.L1
open BF BF.Elementary
lemma qeS {G:Type} [Group G] [Finite G] {m d s j:ℕ}
    (hc:Nat.card G=2^m) (hs:Nat.card (sC (G⧸qa G))=2^s)
    (hj:Nat.card (qa G)=2^j) (f:G→*Vectors d) (hf:Function.Surjective f)
    (hk:f.ker=sC G) :
    r₂ G+s≤ d*(d+1)/2+(s*(s+1)+s*j):=
  qct hc hs hj f hf hk (fun p hp hk=>qba p hp hk)
lemma qdC {G:Type} [Group G] [Finite G] {m d s j:ℕ}
    (hc:Nat.card G=2^m) (hs:Nat.card (sC (G⧸qa G))=2^s)
    (hj:Nat.card (qa G)=2^j) (f:G→*Vectors d) (hf:Function.Surjective f)
    (hk:f.ker=sC G) :
    r₂ G - (d*(d+1)/2-s)≤(2*s+1)*s+2*s*j:=by
  have h:=qeS hc hs hj f hf hk
  have g:=zX f hf hk hs
  have h₁:s≤ d*(d+1)/2:=by omega
  have hl:s*(s+1)+s*j≤(2*s+1)*s+2*s*j:=by nlinarith only [Nat.zero_le (s*s),Nat.zero_le (s*j)]
  omega
end BinaryCapacity
end
section
namespace E1.J1
lemma vp (d:ℕ):2*(d*(d-1)/2)=d*(d-1):=by
  rw[mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self d)]
lemma qi3 (n q:ℕ):q*(q-1)/2+q*n+n*(n-1)/2=(n+q)*(n+q-1)/2:=by
  cases n with
  | zero=>simp
  | succ n=>
    cases q with
    | zero=>simp
    | succ q=>
      have ha:=vp (q+1)
      have hb:=vp (n+1)
      have hc:=vp (n+1+(q+1))
      have hs:n+1+(q+1)-1=n+q+1:=by omega
      simp only[Nat.add_sub_cancel,hs] at ha hb hc ⊢
      nlinarith only [ha,hb,hc]
lemma array_card (q n s:ℕ) :
    Nat.card (vA q n s)=2^((q+s)*((n+q)*((n+q)-1)/2)):=by
  simp only[vA,Old,W,V,Nat.card_prod,Nat.card_fun,Nat.card_sum,Nat.card_fin,Nat.card_zmod,
    E1G.F1.zz,← pow_add,← pow_mul,← Nat.mul_add,qi3]
end E1.J1
end
section
namespace E1G.L1
open CategoryTheory
variable {d s : ℕ}
def qy (B:V d→+V d→+V s):O1.Q d s:=
  LinearMap.BilinMap.toQuadraticMap
    (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)
lemma qeb {B C:V d→+V d→+V s} (h:∀ x,B x x=C x x) :
    zy B+zv B=zy C+zv C:=by
  funext l
  rcases l with ⟨i,j⟩|i
  · let k:Fin d:=⟨j.val,j.isLt.trans i.isLt⟩
    have hk:k< i:=j.isLt
    change B (bit i) (bit k)+(if i=k then 0 else B (bit k) (bit i)) =
      C (bit i) (bit k)+(if i=k then 0 else C (bit k) (bit i))
    simp only[if_neg (ne_of_gt hk)]
    have H:=h (bit i+bit k)
    simp only[map_add,AddMonoidHom.add_apply] at H
    rw[h (bit i),h (bit k)] at H
    apply add_left_cancel (a:=C (bit i) (bit i)+C (bit k) (bit k))
    convert H using 1 <;> abel
  · change B (bit i) (bit i)+(if i=i then 0 else _) =
      C (bit i) (bit i)+(if i=i then 0 else _)
    simpa using h (bit i)
noncomputable def qib {B C:V d→+V d→+V s} (h:∀ x,B x x=C x x) :
    BE B≃*BE C:=by
  have he:=qeb h
  let e:=va B
  rw[he] at e
  exact e.trans (va C).symm
end E1G.L1
end
section
namespace E1.C1.S1
open E1G E1G.L1 E1.J1
open scoped commutatorElement
private lemma qi0 (d:ℕ):Fintype.card (Slot d)=d*(d+1)/2:=by
  classical
  change Fintype.card (((i:Fin d)×Fin i.val)⊕Fin d)=_
  rw[Fintype.card_sum,Fintype.card_sigma]
  simp only[Fintype.card_fin]
  rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) d,Finset.sum_range_id]
  have h:=E1.J1.vp d
  cases d with
  | zero=>decide
  | succ n=>
    simp only[Nat.add_sub_cancel] at h ⊢
    have h':=E1.J1.vp (n+2)
    have:n+2-1=n+1:=by omega
    rw[this,Nat.mul_comm (n+2) (n+1)] at h'
    change (n+1)*n/2+(n+1)=(n+1)*(n+2)/2
    nlinarith only [h,h']
private noncomputable def qiQ (d:ℕ):Slot d ≃ Fin (d*(d+1)/2):=
  Fintype.equivFinOfCardEq (qi0 d)
noncomputable def wE (d:ℕ):P d (d*(d+1)/2):=fun l=>bit ((qiQ d) l)
abbrev zL (d:ℕ):=G (wE d)
variable (d : ℕ)
private noncomputable def qf6 (i:Fin d):zL d:=⟨bit i,0⟩
noncomputable def vm:FreeGroup (Fin d)→*zL d:=FreeGroup.lift (qf6 d)
private def zw (w:K1.BitGroup (d*(d+1)/2)):zL d:=⟨0,w.toAdd⟩
noncomputable def qbv:K1.BitGroup (d*(d+1)/2)→*zL d where
  toFun w:=zw d w
  map_one':=rfl
  map_mul' u v:=by apply BE.ext <;> simp[zw]
private lemma xsq (i:Fin d):qf6 d i*qf6 d i=qbv d (K1.bit ((qiQ d) (.inr i))):=by
  apply BE.ext
  · change bit i+bit i=0;exact zl _
  · change 0+0+form (wE d) (bit i) (bit i)=_
    rw[zero_add,zero_add]
    exact zd _ (.inr i)
private lemma qjL (p:(i:Fin d)×Fin i.val) :
    ⁅qf6 d p.1,qf6 d ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩⁆ =
      qbv d (K1.bit ((qiQ d) (.inl p))):=by
  rw[BE.q6]
  apply BE.ext
  · rfl
  · change form (wE d) (bit (row (.inl p))) (bit (col (.inl p))) -
        form (wE d) (bit (col (.inl p))) (bit (row (.inl p)))=_
    rw[zd,vH _ _ _ (show col (.inl p)< row (.inl p) from p.2.isLt),sub_zero]
    rfl
lemma qgW:Function.Surjective (vm d):=by
  let H:=(vm d).range
  have hx (i:Fin d):qf6 d i∈H:=⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩
  have hz (i:Fin (d*(d+1)/2)):qbv d (K1.bit i)∈H:=by
    obtain⟨l,rfl⟩:=(qiQ d).surjective i
    rcases l with p|j
    · rw[←qjL]
      rw[commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem (hx _) (hx _)) (H.inv_mem (hx _))) (H.inv_mem (hx _))
    · rw[←xsq]
      exact H.mul_mem (hx _) (hx _)
  have hall (w:K1.BitGroup (d*(d+1)/2)):qbv d w∈H:=by
    obtain⟨l,rfl⟩:=K1.bits_word _ w
    rw[K1.word_map]
    exact K1.word_mem H _ hz _
  let proj:=BE.projection (form (wE d))
  have hb:Function.Surjective (proj.comp (vm d)):=by
    intro v
    obtain⟨l,rfl⟩:=K1.bits_word _ v
    change K1.word K1.bit l∈(proj.comp (vm d)).range
    apply K1.word_mem
    intro i
    exact⟨FreeGroup.of i,by change proj (FreeGroup.lift (qf6 d) (FreeGroup.of i))=_;rw[FreeGroup.lift_apply_of];rfl⟩
  intro v
  obtain⟨u,hu⟩:=hb (proj v)
  let h:=v*(vm d u)⁻¹
  have hh:proj h=1:=by
    change proj (v*(vm d u)⁻¹)=1
    rw[map_mul,map_inv,show proj (vm d u)=proj v from hu,mul_inv_cancel]
  have he:qbv d (.ofAdd h.fiber)=h:=BE.ext (show 0=h.base from hh.symm) rfl
  have hm:h∈H:=he▸hall (.ofAdd h.fiber)
  have hmem:=H.mul_mem hm (show vm d u∈H from ⟨u,rfl⟩)
  change v∈H
  simpa [h] using hmem
lemma qaB:Nat.card (zL d)=2^(d+d*(d+1)/2):=by
  change Nat.card (BE (form (wE d)))=_
  simp[BE.card,L1.V,←pow_add]
lemma qdf:qa (zL d)=⊥:=by
  let proj:=BE.projection (form (wE d))
  have hs:sC (zL d)≤ proj.ker:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,rfl⟩
    change v.base+v.base=0
    exact zl _
  have hc:proj.ker≤ Subgroup.center (zL d):=by
    rintro⟨x,w⟩ h
    have hx:x=0:=h
    subst x
    exact BE.qbf _
  have hb (u:proj.ker):u*u=1:=by
    obtain⟨⟨x,w⟩,hx⟩:=u
    have he:x=0:=hx
    subst x
    apply Subtype.ext
    apply BE.ext
    · simp
    · change w+w+form (wE d) 0 0=0
      rw[zl,map_zero];rfl
  apply qaL (qaB d)
  · exact (zD.trans hs).trans hc
  · intro u
    exact Subtype.ext (congrArg (fun z:proj.ker=>z.val) (hb ⟨u.val,hs (zD u.property)⟩))
end E1.C1.S1
end
section
namespace E1.J1
open scoped commutatorElement
private lemma qbe {G J ι:Type} [Group G] [Group J] (v:ι→G)
    (hgen:Subgroup.closure (Set.range v)=⊤) (π:G→*J) (hπ:Function.Surjective π) :
    Subgroup.closure (Set.range (π ∘ v))=⊤:=by
  rw[Set.range_comp,←MonoidHom.map_closure,hgen,Subgroup.map_top_of_surjective π hπ]
private lemma vw {A ι:Type} [CommGroup A] [Finite A] [Fintype ι]
    (v:ι→A) (hgen:Subgroup.closure (Set.range v)=⊤) :
    Nat.card (powMonoidHom (α:=A) 2).ker≤2^(Fintype.card ι):=by
  classical
  let s:=powMonoidHom (α:=A) 2
  let R:=s.range
  let π:=QuotientGroup.mk' R
  have heq:Nat.card s.ker=Nat.card (A⧸R):=by
    have h1:=s.ker.index_mul_card
    rw[Subgroup.index_ker] at h1
    have h2:=R.card_mul_index
    exact Nat.eq_of_mul_eq_mul_left (by exact Nat.card_pos:0< Nat.card R) (h1.trans h2.symm)
  let T:=Finset.univ.image (π ∘ v)
  have hc:Subgroup.closure (T:Set (A⧸R))=⊤:=by
    have eqs:(T:Set (A⧸R))=Set.range (π ∘ v):=by ext x;simp[T,Function.comp_def]
    rw[eqs];exact qbe v hgen π (QuotientGroup.mk'_surjective R)
  have hsize:Group.rank (A⧸R)≤ Fintype.card ι:=
    (Group.rank_le hc).trans (Finset.card_image_le.trans_eq (Finset.card_univ:(Finset.univ:Finset ι).card=_))
  have exp (x:A⧸R):x^2=1:=by
    obtain⟨q,rfl⟩:=QuotientGroup.mk'_surjective R x
    rw[←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨q,rfl⟩
  exact heq.le.trans ((Nat.le_of_dvd (Nat.two_pow_pos _) (card_dvd_exponent_pow_rank' _ exp)).trans
    (Nat.pow_le_pow_right (by decide) hsize))
lemma zV {d:ℕ} {Y Q:Type} [Group Y] [Group Q] [Finite Y] [Finite Q]
    (f:Y→*Q) (hf:Function.Surjective f) (hker2:∀ x:f.ker,x*x=1)
    (hY:qj Y≤ Subgroup.center Y) (g:FreeGroup (Fin d)→*Y) (hg:Function.Surjective g) :
    Nat.card Y≤ Nat.card Q*2^(d*(d+1)/2):=by
  classical
  let u (i:Fin d):=g (FreeGroup.of i)
  have hgen:Subgroup.closure (Set.range u)=⊤:=qbe _ (FreeGroup.closure_range_of _) g hg
  let T:=(i:Fin d)×Fin i.val
  let bracket (i:T):=⁅u i.1,u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩:Fin d)⁆
  let C:=Subgroup.closure (Set.range bracket)
  have hc:C≤ Subgroup.center Y:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact hY (qc (u i.1) (u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩:Fin d))).property
  letI:C.Normal:=⟨fun x hx y=>by
    rw[Subgroup.mem_center_iff.mp (hc hx) y,mul_inv_cancel_right];exact hx⟩
  let groupC:Group C:=inferInstance
  letI:CommGroup C:={ groupC with
    mul_comm:=fun a b=>Subtype.ext (Subgroup.mem_center_iff.mp (hc b.property) a) }
  let w (i:T):C:=⟨bracket i,Subgroup.subset_closure ⟨i,rfl⟩⟩
  have hCgen:Subgroup.closure (Set.range w)=⊤:=by
    apply Subgroup.map_injective C.subtype_injective
    rw[MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,C.range_subtype]
    rfl
  let π:=QuotientGroup.mk' C
  let q:=π ∘ u
  have hq:=qbe u hgen π (QuotientGroup.mk'_surjective C)
  have hpairs (i j:Fin d) (h:j< i):q i*q j=q j*q i:=by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change ⁅π (u i),π (u j)⁆=1
    rw[←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨⟨i,⟨j.val,h⟩⟩,rfl⟩)
  have hcomm:IsMulCommutative (Subgroup.closure (Set.range q)):=by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with h|h|h
    · exact (hpairs _ _ h).symm
    · rw[h]
    · exact hpairs _ _ h
  change Subgroup.closure (Set.range q)=⊤ at hq
  rw[hq] at hcomm
  let groupQ:Group (Y⧸C):=inferInstance
  letI:CommGroup (Y⧸C):={ groupQ with
    mul_comm:=fun a b=>congrArg Subtype.val (hcomm.is_comm.comm (⟨a,trivial⟩:(⊤:Subgroup (Y⧸C))) ⟨b,trivial⟩) }
  let ψ:=π.comp f.ker.subtype
  let qsq:=powMonoidHom (α:=Y⧸C) 2
  let csq:=powMonoidHom (α:=C) 2
  have him:ψ.range≤ qsq.ker:=by
    rintro _ ⟨x,rfl⟩
    change (ψ x)^2=1
    rw[←map_pow,pow_two,hker2,map_one]
  let lift (x:ψ.ker):C:=⟨x.val.val,(QuotientGroup.eq_one_iff _).mp x.property⟩
  let κ (x:ψ.ker):csq.ker:=⟨lift x,by
    apply Subtype.ext
    change x.val.val^2=1
    rw[pow_two]
    exact congrArg Subtype.val (hker2 x.val)⟩
  have inj:Function.Injective κ:=fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:csq.ker=>z.val.val) h))
  have hk:=(Nat.card_le_card_of_injective κ inj).trans (vw w hCgen)
  have hi:=(Nat.card_le_card_of_injective (Subgroup.inclusion him) (Subgroup.inclusion_injective him)).trans
    (vw q hq)
  have he:Nat.card f.ker=Nat.card ψ.range*Nat.card ψ.ker:=by
    rw[←Subgroup.index_ker,Subgroup.index_mul_card]
  have hcT:d+Fintype.card T=d*(d+1)/2:=by
    change d+Fintype.card (Σ i:Fin d,Fin i.val)=_
    rw[Fintype.card_sigma]
    simp only[Fintype.card_fin]
    rw[Fin.sum_univ_eq_sum_range (fun i=>i),Nat.add_comm,←Finset.sum_range_succ,Finset.sum_range_id]
    simp only[Nat.add_sub_cancel,Nat.mul_comm]
  calc
    _=Nat.card Q*Nat.card f.ker:=by
      rw[←f.ker.index_mul_card,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf,Subgroup.card_top]
    _≤ Nat.card Q*(2^Fintype.card (Fin d)*2^Fintype.card T):=Nat.mul_le_mul_left _ (he.le.trans (Nat.mul_le_mul hi hk))
    _=_:=by rw[←pow_add,Fintype.card_fin,hcT]
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
lemma v5 {d:ℕ} {Y Q:Type} [Group Y] [Group Q] [Finite Y] [Finite Q]
    (f:Y→*Q) (hf:Function.Surjective f) (hk:f.ker≤ Subgroup.center Y)
    (hker2:∀ x:f.ker,x*x=1) (hY:qj Y≤ Subgroup.center Y)
    (hQ:∀ q:Q,q*q∈qj Q)
    (g:FreeGroup (Fin d)→*Y) (hg:Function.Surjective g) :
    Nat.card Y≤2^(d+d*(d+1)/2):=by
  classical
  have hmap:=zr f hf 1
  change (qj Y).map f=qj Q at hmap
  have split (y:Y):∃ w∈qj Y,∃ k∈f.ker,y*y=w*k:=by
    obtain⟨w,hw,he⟩:=(show f (y*y)∈(qj Y).map f by rw[hmap,map_mul];exact hQ _)
    refine ⟨w,hw,w⁻¹*(y*y),?_,(mul_inv_cancel_left w _).symm⟩
    change f (w⁻¹*(y*y))=1
    rw[map_mul,map_inv,he,inv_mul_cancel]
  have hcent (y:Y):y*y∈Subgroup.center Y:=by
    obtain⟨w,hw,k,hk',e⟩:=split y
    rw[e]
    exact (Subgroup.center Y).mul_mem (hY hw) (hk hk')
  have hderived:=FrattiniSurvival.qei hY hcent
  let Z:Subgroup Y:={
    carrier:={v|v∈Subgroup.center Y∧v*v=1}
    one_mem':=⟨(Subgroup.center Y).one_mem,one_mul _⟩
    mul_mem':=by
      rintro u v ⟨hu,hs⟩ ⟨hv,ht⟩
      refine ⟨(Subgroup.center Y).mul_mem hu hv,?_⟩
      change (u*v)*(u*v)=1
      have eq1:=(show Commute u v from (Subgroup.mem_center_iff.mp hv u)).mul_pow 2
      simpa only [pow_two,hs,ht,one_mul] using eq1
    inv_mem':=by rintro u ⟨hu,hs⟩;exact⟨(Subgroup.center Y).inv_mem hu,by rw[←mul_inv_rev,hs,inv_one]⟩ }
  have hsq (y:Y):y*y∈Z:=by
    obtain⟨w,hw,k,hk',e⟩:=split y
    have h1:w∈Z:=⟨hY hw,hderived w hw⟩
    have h2:k∈Z:=⟨hk hk',congrArg Subtype.val (hker2 ⟨k,hk'⟩)⟩
    exact e▸Z.mul_mem h1 h2
  letI:Z.Normal:=⟨fun x hx y=>by
    rw[Subgroup.mem_center_iff.mp hx.1 y,mul_inv_cancel_right];exact hx⟩
  let π:=QuotientGroup.mk' Z
  have hπ:=QuotientGroup.mk'_surjective Z
  have hpow (q:Y⧸Z):q^2=1:=by
    obtain⟨y,rfl⟩:=hπ q
    rw[←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (by rw[pow_two];exact hsq _)
  have hinv (q:Y⧸Z):q⁻¹=q:=inv_eq_of_mul_eq_one_left (by have e:=hpow q;rwa [pow_two] at e)
  let groupQ:Group (Y⧸Z):=inferInstance
  letI:CommGroup (Y⧸Z):={ groupQ with
    mul_comm:=fun a b=>by rw[←hinv (a*b),mul_inv_rev,hinv,hinv] }
  let v (i:Fin d):=(π.comp g) (FreeGroup.of i)
  have hgen:Subgroup.closure (Set.range v)=⊤:=by
    change Subgroup.closure (Set.range ((π.comp g) ∘ FreeGroup.of))=⊤
    rw[Set.range_comp,←MonoidHom.map_closure,FreeGroup.closure_range_of,
      Subgroup.map_top_of_surjective (π.comp g) (show Function.Surjective (π.comp g) from hπ.comp hg)]
  let T:=Finset.univ.image v
  have ht:(T:Set (Y⧸Z))=Set.range v:=by ext x;simp[T]
  have hr:Group.rank (Y⧸Z)≤ d:=(Group.rank_le (show Subgroup.closure (T:Set (Y⧸Z))=⊤ by rw[ht,hgen])).trans
    (Finset.card_image_le.trans_eq (by simp))
  have hcard:Nat.card (Y⧸Z)≤2^d:=(Nat.le_of_dvd (Nat.two_pow_pos _)
    (card_dvd_exponent_pow_rank' _ hpow)).trans (Nat.pow_le_pow_right (by decide) hr)
  have bits (k:π.ker):k*k=1:=by
    apply Subtype.ext
    have hZ:k.val∈Z:=(QuotientGroup.eq_one_iff _).mp k.property
    exact hZ.2
  exact (zV π hπ bits hY g hg).trans
    ((Nat.mul_le_mul_right _ hcard).trans_eq (pow_add _ _ _).symm)
end E1.J1
end
section
namespace E1.C1.S1
open BF
open E1.J1 (C₂)
variable {d : ℕ} {Q : Type} [Group Q]
variable (π : FreeGroup (Fin d) →* Q)
def qK (c:Cocycle Q):FreeGroup (Fin d)→*c.Twist:=
  FreeGroup.lift (fun i=>(π (FreeGroup.of i),0))
lemma qbb (c:Cocycle Q) (w:FreeGroup (Fin d)):(qK π c w).1=π w:=by
  have he:c.projTwist.comp (qK π c)=π:=FreeGroup.ext_hom _ _ (fun i=>by
    exact congrArg (fun z:c.Twist=>z.1) (FreeGroup.lift_apply_of (β:=c.Twist) (f:=fun j:Fin d=>((π (FreeGroup.of j),0):c.Twist)) (x:=i)))
  exact DFunLike.congr_fun he w
lemma vL (c:Cocycle Q) (u v:FreeGroup (Fin d)) :
    (qK π c (u*v)).2=(qK π c u).2+(qK π c v).2+c.val (π u) (π v):=by
  rw[map_mul]
  change _+_+c.val (qK π c u).1 (qK π c v).1=_
  rw[qbb,qbb]
def qie (c:Cocycle Q):π.ker→*E1.J1.C₂ where
  toFun w:=.ofAdd (qK π c w.val).2
  map_one':=congrArg (fun z:c.Twist=>Multiplicative.ofAdd z.2) (qK π c).map_one
  map_mul' u v:=by
    change (qK π c (u.val*v.val)).2= (qK π c u.val).2+(qK π c v.val).2
    rw[vL,show π u.val=1 from u.property,c.norm_left,add_zero]
def qS (c:Cocycle Q):qg π:=
  ⟨qie π c,by
    intro g w
    have h:qK π c w.val∈c.projTwist.ker:=(qbb π c w.val).trans w.property
    have hc:=Subgroup.mem_center_iff.mp (c.wq h) (qK π c g)
    change Multiplicative.ofAdd (qK π c (g*w.val*g⁻¹)).2=Multiplicative.ofAdd (qK π c w.val).2
    rw[map_mul,map_mul,map_inv,hc,mul_inv_cancel_right]⟩
private def q5 (s:Q→FreeGroup (Fin d)) (hs:∀x,π (s x)=x) (x y:Q):π.ker:=
  ⟨s x*s y*(s (x*y))⁻¹,by change π _=1;rw[map_mul,map_mul,map_inv,hs,hs,hs,mul_inv_cancel]⟩
private lemma qcZ (s:Q→FreeGroup (Fin d)) (hs:∀x,π (s x)=x) (c:Cocycle Q) (x y:Q) :
    (qK π c (s x)).2+(qK π c (s y)).2+c.val x y =
      ((qS π c).val (q5 π s hs x y)).toAdd+(qK π c (s (x*y))).2:=by
  have h:s x*s y=(q5 π s hs x y).val*s (x*y):=by simp[q5]
  have he:=congrArg (fun z:FreeGroup (Fin d)=>(qK π c z).2) h
  change _=(qK π c (q5 π s hs x y).val).2+(qK π c (s (x*y))).2
  simpa only [vL,hs,show π (q5 π s hs x y).val=1 from (q5 π s hs x y).property,
    c.norm_left,add_zero] using he
lemma qaq [Finite Q] (hπ:Function.Surjective π):r₂ Q≤ vP π:=by
  classical
  let s (x:Q):FreeGroup (Fin d):=if x=1 then 1 else (hπ x).choose
  have hs (x:Q):π (s x)=x:=by
    dsimp only[s];split
    · rename_i h;rw[h,map_one]
    · exact (hπ x).choose_spec
  let rep (x:H₂ Q):=((Submodule.Quotient.mk_surjective (LinearMap.range (qm Q))) x).choose
  let f (x:H₂ Q):=qS π (z9 (rep x))
  have hf:Function.Injective f:=by
    intro x y he
    let c:=z9 (rep x)
    let h:=z9 (rep y)
    let t (z:Q):=(qK π c (s z)).2 - (qK π h (s z)).2
    have ht:t 1=0:=by simp only[t,s];exact sub_self (0:Bit)
    have hdh (u v:Q):t v+t (u*v)+t u=c.val u v-h.val u v:=by
      have hc:=qcZ π s hs c u v
      have hh:=qcZ π s hs h u v
      have he':(qS π c).val (q5 π s hs u v)=
        (qS π h).val (q5 π s hs u v):=
        congrArg (fun a:qg π=>a.val (q5 π s hs u v)) he
      rw[he'] at hc
      dsimp only[t]
      linear_combination (norm:=(ring_nf;simp[show (2:Bit)=0 by decide])) hc-hh
    have hb:(Submodule.Quotient.mk (rep x):H₂ Q)=Submodule.Quotient.mk (rep y):=by
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨⟨t,ht⟩,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext u v
      exact hdh u v
    exact ((Submodule.Quotient.mk_surjective (LinearMap.range (qm Q))) x).choose_spec.symm.trans
      (hb.trans ((Submodule.Quotient.mk_surjective (LinearMap.range (qm Q))) y).choose_spec)
  let _:Finite (cycles₂ Q):=Finite.of_injective (fun a:cycles₂ Q=>a.val.val) (fun _ _ e=>Subtype.ext (Subtype.ext e))
  let _:Finite (H₂ Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (LinearMap.range (qm Q)))
  let _:=Fintype.ofFinite (H₂ Q)
  let _:=Fintype.ofFinite (Additive (qg π))
  have hcard:=Nat.card_le_card_of_injective (fun x=>Additive.ofMul (f x)) (Additive.ofMul.injective.comp hf)
  have h₁:=Module.card_eq_pow_finrank (K:=Bit) (V:=H₂ Q)
  have h₂:=Module.card_eq_pow_finrank (K:=Bit) (V:=Additive (qg π))
  rw[←Nat.card_eq_fintype_card,ZMod.card] at h₁ h₂
  rw[h₁,h₂] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp hcard
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 E1G.L1
variable {d s m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma qas (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) :
    Nat.card (zK π⧸qa (zK π))≤2^(d+d*(d+1)/2):=by
  have hp:=w3 π hπ
  rw[hQ,←pow_add] at hp
  let _:Finite (zK π):=Nat.finite_of_card_ne_zero (hp▸Nat.ne_of_gt (Nat.two_pow_pos _))
  let Y:=zK π⧸qa (zK π)
  let p:=QuotientGroup.mk' (qa (zK π))
  let q:=QuotientGroup.mk' (sC Y)
  obtain⟨hc,hb⟩:=zH (zK π)
  have hkc:q.ker≤ Subgroup.center Y:=(QuotientGroup.ker_mk' _).le.trans hc
  have hkb (u:q.ker):u*u=1:=by
    apply Subtype.ext
    exact congrArg (fun v:sC Y=>v.val) (hb ⟨u.val,(QuotientGroup.ker_mk' _).le u.property⟩)
  have hx (u:Y⧸sC Y):u*u∈qj (Y⧸sC Y):=by
    obtain⟨w,rfl⟩:=QuotientGroup.mk'_surjective (sC Y) u
    rw[←map_mul,show q (w*w)=1 from (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)]
    exact Subgroup.one_mem _
  let g:=p.comp (QuotientGroup.mk' (qJ π))
  exact v5 q (QuotientGroup.mk'_surjective _) hkc hkb
    ((qL Y).trans hc) hx g ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 (C₂)
variable {d r m : ℕ} {Q : Type} [Group Q] [Finite Q]
def qal (π:FreeGroup (Fin d)→*Q) (a:qg π):Subgroup (FreeGroup (Fin d)):=
  a.val.ker.map π.ker.subtype
instance (π:FreeGroup (Fin d)→*Q) (a:qg π):(qal π a).Normal where
  conj_mem:=by
    rintro _ ⟨w,hw,rfl⟩ g
    exact⟨qx π g w,(a.property g w).trans hw,rfl⟩
omit [Finite Q] in
lemma qgH (π:FreeGroup (Fin d)→*Q) (a:qg π) (hn:a≠1) :
    Function.Surjective a.val:=by
  classical
  have h:∃ w,a.val w≠1:=by
    by_contra! he
    exact hn (Subtype.ext (MonoidHom.ext he))
  obtain⟨w,hw⟩:=h
  intro b
  rcases (show ∀b:C₂,b=1∨b=Multiplicative.ofAdd 1 by decide) b with rfl|rfl
  · exact⟨1,a.val.map_one⟩
  · exact⟨w,((show ∀b:C₂,b=1∨b=Multiplicative.ofAdd 1 by decide) _).resolve_left hw⟩
omit [Finite Q] in
lemma qgB (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (a:qg π) (ha:a≠1) :
    Nat.card (FreeGroup (Fin d)⧸qal π a)=2*Nat.card Q:=by
  rw[←Subgroup.index_eq_card,qal,Subgroup.index_map_subtype,Subgroup.index_ker,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (qgH π a ha),MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,
    Subgroup.card_top]
  exact congrArg (·*Nat.card Q) (Nat.card_zmod 2)
end E1.C1.S1
end
section
namespace E1.C1.S1
open BF
open E1.J1 (C₂)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
private def qgE (π:FreeGroup (Fin d)→*Q) (c:Cocycle Q) (L:FreeGroup (Fin d)→*c.Twist)
    (hL:c.projTwist.comp L=π):FreeGroup (Fin d)→*E1.J1.C₂ where
  toFun u:=.ofAdd ((qK π c u).2-(L u).2)
  map_one':=by rw[map_one,map_one];exact sub_self (0:Bit)
  map_mul' u v:=by
    have base (w:FreeGroup (Fin d)):(L w).1=π w:=DFunLike.congr_fun hL w
    change (qK π c (u*v)).2-(L (u*v)).2=(qK π c u).2-(L u).2+((qK π c v).2-(L v).2)
    rw[vL,map_mul]
    change _-((L u).2+(L v).2+c.val (L u).1 (L v).1)=_
    rw[base,base];abel
private lemma qha (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π) (hm:Nat.card Q=2^m)
    (hd:Nat.card (Q⧸frattini Q)=2^d) (c:Cocycle Q) (L:FreeGroup (Fin d)→*c.Twist)
    (hL:c.projTwist.comp L=π) (w:π.ker):((qS π c).val w).toAdd=(L w.val).2:=
  sub_eq_zero.mp (show (qK π c w.val).2-(L w.val).2=0 from
    vr π hπ hm hd (qgE π c L hL) w.property)
private def qes (Q:Type) [Group Q]:Cocycle Q:=
  ⟨0,fun _=>rfl,fun _=>rfl,fun _ _ _=>by simp[d₂]⟩
private def qbU:Q→*(qes Q).Twist where
  toFun x:=(x,0)
  map_one':=rfl
  map_mul' x y:=Prod.ext rfl (by change (0:Bit)=0+0+0;simp)
lemma vb (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hm:Nat.card Q=2^m) (hd:Nat.card (Q⧸frattini Q)=2^d) :
    Function.Surjective (fun x:H₂ Q=>qS π (qF x)):=by
  classical
  intro a
  by_cases he:a=1
  · subst a
    obtain⟨x,e,he⟩:=qaJ (qes Q)
    let L:=(e.toMonoidHom.comp qbU).comp π
    have hL:(qF x).projTwist.comp L=π:=
      MonoidHom.ext (fun u=>he (qbU (π u)))
    refine ⟨x,Subtype.ext (MonoidHom.ext (fun w=>?_))⟩
    change ((qS π (qF x)).val w).toAdd=0
    rw[qha π hπ hm hd _ L hL w]
    have h:L w.val=1:=by change (e.toMonoidHom.comp qbU) (π w.val)=1;rw[show π w.val=1 from w.property,map_one]
    exact congrArg (fun z:(qF x).Twist=>z.2) h
  · let N:=qal π a
    let E:=FreeGroup (Fin d)⧸N
    let p:=QuotientGroup.mk' N
    let k:E→*Q:=QuotientGroup.lift N π (fun _ ⟨w,_,h⟩=>h▸w.property)
    have hk:Function.Surjective k:=fun y=>by obtain⟨w,rfl⟩:=hπ y;exact⟨p w,rfl⟩
    have hE:Nat.card E=2^(m+1):=(qgB π hπ a he).trans (by rw[hm,pow_succ,Nat.mul_comm])
    have hc:Nat.card k.ker=2:=by simpa using qU Nat.prime_two hE hm k hk
    obtain⟨x,e,hx⟩:=qbw k hk (T2.wr k.ker hc) hc
    let L:=e.toMonoidHom.comp p
    have hL:(qF x).projTwist.comp L=π:=MonoidHom.ext (fun u=>hx (p u))
    refine ⟨x,Subtype.ext (MonoidHom.ext (fun w=>?_))⟩
    change ((qS π (qF x)).val w).toAdd=(a.val w).toAdd
    rw[qha π hπ hm hd _ L hL w]
    have hz:(L w.val).2=0↔(a.val w).toAdd=0:=by
      have hb:(L w.val).1=1:=(DFunLike.congr_fun hL w.val).trans w.property
      have hl:(L w.val).2=0↔L w.val=1:=⟨fun h=>Prod.ext hb h,fun h=>congrArg (fun z:(qF x).Twist=>z.2) h⟩
      rw[hl,show L w.val=1↔p w.val=1 from ⟨fun h=>e.injective (h.trans e.map_one.symm),fun h=>by change e (p w.val)=1;rw[h,e.map_one]⟩]
      change (QuotientGroup.mk' N) w.val=1↔_
      rw[QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
      constructor
      · rintro⟨v,hv,h⟩
        have heq:v=w:=Subtype.ext h
        exact heq▸hv
      · exact fun h=>⟨w,h,rfl⟩
    rcases zt (L w.val).2 with h|h
    · exact h.trans (hz.mp h).symm
    · exact h.trans ((zt (a.val w).toAdd).resolve_left (fun z=>by have:=hz.mpr z;rw[h] at this;exact (by decide:(1:Bit)≠0) this)).symm
lemma wS (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hm:Nat.card Q=2^m) (hd:Nat.card (Q⧸frattini Q)=2^d):r₂ Q=vP π:=by
  apply le_antisymm (qaq π hπ)
  let _:Finite (cycles₂ Q):=Finite.of_injective (fun a:cycles₂ Q=>a.val.val) (fun _ _ e=>Subtype.ext (Subtype.ext e))
  let _:Finite (H₂ Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (LinearMap.range (qm Q)))
  let _:=Fintype.ofFinite (H₂ Q)
  let _:=Fintype.ofFinite (Additive (qg π))
  have hcard:=Nat.card_le_card_of_surjective _ (vb π hπ hm hd)
  change Nat.card (Additive (qg π))≤ Nat.card (H₂ Q) at hcard
  have h₁:=Module.card_eq_pow_finrank (K:=Bit) (V:=H₂ Q)
  have h₂:=Module.card_eq_pow_finrank (K:=Bit) (V:=Additive (qg π))
  rw[←Nat.card_eq_fintype_card,ZMod.card] at h₁ h₂
  rw[h₁,h₂] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp hcard
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1G E1G.L1 E1.J1
private def qjl {d:ℕ} (i:Fin d):K1.BitGroup d→*C₂ where
  toFun w:=.ofAdd (w.toAdd i)
  map_one':=rfl
  map_mul' _ _:=rfl
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma qff (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π) (hm:Nat.card Q=2^m)
    (hd:Nat.card (Q⧸frattini Q)=2^d) :
    ∃ h:zK π→*zL d,Function.Surjective h:=by
  let F:=vm d
  let proj:=BE.projection (form (wE d))
  have mem (w:π.ker):(F w.val).base=0:=by
    funext j
    exact vr π hπ hm hd ((qjl j).comp (proj.comp F)) w.property
  have zmem (w:π.ker):F w.val∈Subgroup.center (zL d):=by
    have h:(⟨0,(F w.val).fiber⟩:zL d)=F w.val:=BE.ext (mem w).symm rfl
    exact h▸BE.qbf _
  let char (j:Fin (d*(d+1)/2)):π.ker→*C₂:={
    toFun w:=.ofAdd ((F w.val).fiber j)
    map_one':=congrArg (fun v:zL d=>Multiplicative.ofAdd (v.fiber j)) F.map_one
    map_mul' u v:=by
      change (F (u.val*v.val)).fiber j=(F u.val).fiber j+(F v.val).fiber j
      rw[map_mul,BE.mul_fiber,mem u,map_zero];simp }
  have inv (j:Fin (d*(d+1)/2)) (g:FreeGroup (Fin d)) (w:π.ker) :
      char j (qx π g w)=char j w:=by
    change Multiplicative.ofAdd ((F (g*w.val*g⁻¹)).fiber j)=_
    rw[map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (zmem w) (F g),mul_inv_cancel_right]
    rfl
  have hN:qJ π≤ F.ker:=by
    rintro _ ⟨w,hw,rfl⟩
    apply BE.ext (mem w)
    funext j
    let a:qg π:=⟨char j,inv j⟩
    exact congrArg (fun v:Multiplicative (qcN π)=>v.toAdd (Additive.ofMul a)) (show wT π w=1 from hw)
  let h:zK π→*zL d:=QuotientGroup.lift _ F hN
  refine ⟨h,fun z=>?_⟩
  obtain⟨w,rfl⟩:=qgW d z
  exact⟨QuotientGroup.mk' _ w,rfl⟩
lemma qco (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hm:Nat.card Q=2^m) (hd:Nat.card (Q⧸frattini Q)=2^d) :
    Nonempty ((zK π⧸qa (zK π))≃*zL d):=by
  obtain⟨h,hh⟩:=qff π hπ hm hd
  have hN:qa (zK π)≤ h.ker:=(Subgroup.map_eq_bot_iff _).mp
    ((q7 h hh).trans (qdf d))
  let g:=QuotientGroup.lift _ h hN
  have hg:Function.Surjective g:=fun z=>by obtain⟨x,rfl⟩:=hh z;exact⟨QuotientGroup.mk' _ x,rfl⟩
  have hcap:=qas π hπ hm
  rw[←qaB d] at hcap
  have hc:=w3 π hπ
  rw[hm,←pow_add] at hc
  let _:Finite (zK π):=Nat.finite_of_card_ne_zero (hc▸Nat.ne_of_gt (Nat.two_pow_pos _))
  exact⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).2
    ⟨hg,le_antisymm hcap (Nat.card_le_card_of_surjective g hg)⟩)⟩
lemma qcI (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    {s:ℕ} (hQ:Nat.card Q=2^(d+s)) (hd:Nat.card (Q⧸frattini Q)=2^d) :
    BF.r₂ Q+s=d*(d+1)/2+zE π:=by
  obtain⟨e⟩:=qco π hπ hQ hd
  have h:=(qa (zK π)).card_eq_card_quotient_mul_card_subgroup
  rw[w3 π hπ,hQ,(Nat.card_congr e.toEquiv).trans (qaB d),qbW π hπ hQ,←pow_add,←pow_add] at h
  have h':=Nat.pow_right_injective (by decide:2≤2) h
  rw[wS π hπ hQ hd]
  omega
end E1.C1.S1
end
section
namespace E1.D1
def qW (d s t:ℕ):=s+t-d/2
def qi (d s t:ℕ):=
  let w:=t-(d/2-1000)
  let U:=2*qW d s t+12
  (2*s+1)*w*(s+w)+50*U*(U+1)
private lemma qjF {d s t:ℕ} (hd:2000≤ d) :
    let Δ:=qW d s t
    qi d s t≤3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=by
  dsimp only
  let Δ:=qW d s t
  let w:=t-(d/2-1000)
  have hc:(2*s+1)*w*(s+w)≤3*(Δ+1001)^3:=by
    by_cases h:w=0
    · simp[h]
    · have hh:s+w≤Δ+1001:=by dsimp[w,Δ,qW] at *;omega
      have h₁:2*s+1≤3*(Δ+1001):=by omega
      have h₂:=Nat.mul_le_mul (Nat.mul_le_mul h₁ (show w≤Δ+1001 by omega)) hh
      nlinarith only [h₂]
  change _+50*(2*Δ+12)*(2*Δ+12+1)≤_
  exact Nat.add_le_add_right hc _
end E1.D1
end
section
namespace E1.D1.Actual
open BF BF.Cocycle BF.Elementary CategoryTheory
open E1.J1 (qa qQ)
open E1.C1 E1.C1.S1 E1G.L1
variable {d s : ℕ} (R : Root d s)
lemma qgR (i:ℕ) (x:qaf R):qV (b₀ d s) i x≤(2*s+1)*s+2*s*i:=by
  by_cases hi:i=x.depth
  · subst i
    have hb:qa x.group≤ x.overData.ker:=by
      intro u hu
      have h:x.overData u∈qa R.group:=qQ x.overData x.onto ⟨u,hu,rfl⟩
      rwa [R.deep_trivial] at h
    have he:x.overData.ker=qa x.group:=le_antisymm x.deep hb
    have hcard:=qU Nat.prime_two x.size R.size x.overData x.onto
    rw[he] at hcard
    simpa only [qV,if_true] using BinaryCapacity.qdC x.size (qgf x R.deep_trivial R.width)
      hcard (q8 R.elementary x) (R.onto.comp x.onto) (wN R.elementary R.ker_eq x)
  · simp[qV,hi]
lemma qhZ (i:ℕ) (x:qaf R):(q2 i x).card≤2^(b₀ d s+qV (b₀ d s) i x):=by
  by_cases hi:i=x.depth
  · subst i;rw[qaD];exact qiJ _ _
  · classical
    simp[q2,hi]
lemma qi4 (i:ℕ) {x y:qaf R} (hy:y∈q2 i x) :
    qV (b₀ d s) (i+1) y≤ qV (b₀ d s) i x+y.gain∧
    (y.exceptional=false→qV (b₀ d s) (i+1) y+1≤ qV (b₀ d s) i x)∧
    0< qV (b₀ d s) i x:=by
  obtain⟨hi,z,hz⟩:=vo.mp hy
  have hb:=qhE R x z
  have h:=qik hy hb (fun a he=>qac R x a (he▸Submodule.zero_mem _))
  exact⟨h.1,h.2,by simpa [qV,hi] using Nat.sub_pos_of_lt hb⟩
lemma qdu:Nat.card (R.group⧸frattini R.group)=2^d:=by
  have he:=QuotientGroup.quotientKerEquivOfSurjective R.elementary R.onto
  have h:=(Nat.card_congr he.toEquiv).trans (zP d)
  rwa [R.ker_eq,←qG R.size] at h
lemma qgo (π:FreeGroup (Fin d)→*R.group) (hπ:Function.Surjective π) :
    qV (b₀ d s) 0 (qaj R.size)=zE π:=by
  have h:=qcI π hπ R.size (qdu R)
  have hs:=vv R.elementary R.onto R.ker_eq R.deep_trivial R.width (qaj R.size)
  rw[show qV (b₀ d s) 0 (qaj R.size)=r₂ R.group-(d*(d+1)/2-s) by simp[qV,qaj,b₀];rfl]
  omega
lemma qio (π:FreeGroup (Fin d)→*R.group) (hπ:Function.Surjective π)
    {t Δ:ℕ} (hd:10000≤ d) (hs:s≤ d) (hΔ:1000*Δ≤ d+1000) (ht:2*(s+t)≤ d+2*Δ+1) :
    let w:=t-(d/2-1000)
    let U:=2*Δ+12
    (za R.group (d+s) t).ncard≤
      (d+3)^t*2^(t*(b₀ d s+zE π)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
  dsimp only
  have h:=qcH q2 (qV (b₀ d s)) (fun _ _ y=>y.gain) (loss R)
    (b:=b₀ d s) hd hs hΔ ht (fun i _ x=>qgR R i x) (fun i _ x=>qhZ R i x)
    (fun i _ x y hy=>(qi4 R i hy).1)
    (fun i _ x y hy=>qjE i hy R.elementary R.onto R.ker_eq)
    (fun i _ x=>qiy R i x) (fun i _ x=>qi7 R x (by omega)) (fun i _ x r j=>qgt R (r:=r) (j:=j) x)
    (qaj R.size)
  rw[qgo R π hπ] at h
  exact (qfZ R.size t).trans h
lemma qd0 (π:FreeGroup (Fin d)→*R.group) (hπ:Function.Surjective π)
    (hν:zE π=0) (j:ℕ):za R.group (d+s) (j+1)=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,hG,⟨f,hf,hk⟩,_⟩
  exact qan π hπ R.size hν j hG f hf hk
end E1.D1.Actual
end
section
namespace E1.J1
open K1
open scoped commutatorElement
variable {G : Type*} [Group G] {q n s : ℕ}
def qH (i:Fin q):Fin (n+q):=Fin.natAdd n i
def qZ (i:Fin n):Fin (n+q):=Fin.castAdd q i
end E1.J1
end
section
namespace O1
open E1.J1 (W qH qZ)
open scoped Matrix
def qf {d t:ℕ} (M:Matrix (Fin d) (Fin t) K) (x:V d) (w:V t):K:=
  x ⬝ᵥ M.mulVec w
def qk {d t:ℕ} (M:Matrix (Fin d) (Fin t) K) (F:Q d t):Prop:=
  ∀ x y z:V d,qf M x (QuadraticMap.polar F y z) =
    qf M y (QuadraticMap.polar F x z) - qf M z (QuadraticMap.polar F x y)
lemma z5 {d t:ℕ} (M:Matrix (Fin d) (Fin t) K) (i:Fin d) (w:V t) :
    qf M (qD i) w=M.mulVec w i:=by
  simp[qf,qD,dotProduct,Pi.single_apply]
def zc {q s:ℕ} (v:Equiv.Perm (Fin (q+s))) (w:V (q+s)):W q s:=
  (fun i=>w (v (finSumFinEquiv (.inl i))),fun j=>w (v (finSumFinEquiv (.inr j))))
def wF {q s:ℕ} (v:Equiv.Perm (Fin (q+s))):W q s→ₗ[K] V (q+s) where
  toFun p:=fun j=>Sum.elim p.1 p.2 (finSumFinEquiv.symm (v.symm j))
  map_add' x y:=by funext j;simp only[Pi.add_apply,Pi.smul_apply];cases finSumFinEquiv.symm (v.symm j) <;> rfl
  map_smul' c x:=by funext j;simp only[Pi.add_apply,Pi.smul_apply];cases finSumFinEquiv.symm (v.symm j) <;> rfl
lemma qbT {q s:ℕ} (v:Equiv.Perm (Fin (q+s))) (w:V (q+s)) :
    wF v (zc v w)=w:=by
  funext j
  have he (z:Fin q⊕Fin s) :
      Sum.elim (zc v w).1 (zc v w).2 z=w (v (finSumFinEquiv z)):=by
    cases z <;> rfl
  change Sum.elim _ _ _=w j
  rw[he]
  simp
lemma qiZ {q s:ℕ} (v:Equiv.Perm (Fin (q+s))):Function.Injective (zc v):=
  fun _ _ h=>(qbT v _).symm.trans ((congrArg (wF v) h).trans (qbT v _))
private def qir {n k:ℕ} (r:Fin k→Fin n):V n→ₗ[K] V k where
  toFun x:=x ∘ r
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def w0 {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))):W q s→+V q:=
  ((qir (u ∘ qH)).comp (M.mulVecLin.comp (wF v))).toAddMonoidHom
def wm {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))) (i:Fin n):W q s→+K:=
  ((LinearMap.proj (u (qZ i))).comp (M.mulVecLin.comp (wF v))).toAddMonoidHom
lemma qiF {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))) (w:V (q+s)) (i:Fin q) :
    w0 M u v (zc v w) i=qf M (qD (u (qH i))) w:=by
  rw[z5]
  change M.mulVec (wF v (zc v w)) _=_
  rw[qbT]
  rfl
lemma qdI {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))) (w:V (q+s)) (i:Fin n) :
    wm M u v i (zc v w)=qf M (qD (u (qZ i))) w:=by
  rw[z5]
  change M.mulVec (wF v (zc v w)) _=_
  rw[qbT]
lemma qiG {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))) (x:V q) :
    w0 M u v (x,0)=(M.submatrix (u ∘ qH) (fun i:Fin q=>v (finSumFinEquiv (.inl i)))).mulVec x:=by
  funext i
  change ∑ j,M (u (qH i)) j*wF v (x,0) j=_
  let f (j:Fin (q+s)):=M (u (qH i)) j*wF v (x,0) j
  change ∑ j,f j=_
  rw[← Equiv.sum_comp v f,← Equiv.sum_comp finSumFinEquiv (fun j=>f (v j)),Fintype.sum_sum_type]
  simp[f,wF,Matrix.mulVec,dotProduct,Matrix.submatrix]
lemma qeh {n q s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K) (h:q≤ M.rank) :
    ∃ u:Equiv.Perm (Fin (n+q)),∃ v:Equiv.Perm (Fin (q+s)),
      Function.Injective (fun x:V q=>w0 M u v (x,0)):=by
  classical
  obtain⟨rows,cols,hunit⟩:=qeP M h
  let col (i:Fin q):Fin (q+s):=finSumFinEquiv (.inl i)
  have hi:Function.Injective (@qH q n):=by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (show n+i.val=n+j.val from congrArg Fin.val h))
  obtain⟨u,hu⟩:=Equiv.Perm.exists_extending_pair (@qH q n) rows hi rows.injective
  obtain⟨v,hv⟩:=Equiv.Perm.exists_extending_pair col cols
    (finSumFinEquiv.injective.comp Sum.inl_injective) cols.injective
  have hr:u ∘ qH=rows:=funext hu
  have hc:(fun i:Fin q=>v (finSumFinEquiv (.inl i)))=cols:=funext hv
  refine ⟨u,v,fun x y e=>?_⟩
  simp only[qiG,hr,hc] at e
  exact Matrix.mulVec_injective_iff_isUnit.mpr hunit e
end O1
end
section
namespace O1
open E1.J1 (W vA Pair Old low qH qZ)
def wM {q n t:ℕ} (u:Equiv.Perm (Fin (n+q))) (F:Q (n+q) t) (i j:Fin (n+q)):=
  QuadraticMap.polar F (qD (u i)) (qD (u j))
def qbS {q n s t:ℕ} (u:Equiv.Perm (Fin (n+q))) (f:V t→W q s)
    (F:Q (n+q) t):vA q n s:=
  (Sum.elim
    (fun z=>f (wM (q:=q) (n:=n) u F (qH z.1) (qH (low z))))
    (fun z=>f (wM (q:=q) (n:=n) u F (qH z.1) (qZ z.2))),
    fun z=>f (wM (q:=q) (n:=n) u F (qZ z.1) (qZ (low z))))
private lemma qcj {X:Type} {k:ℕ} {f g:Fin k→Fin k→X}
    (sf:∀ i j,f i j=f j i) (sg:∀ i j,g i j=g j i) (hd:∀ i,f i i=g i i)
    (lowers:∀ a:Pair k,f a.1 (low a)=g a.1 (low a)) :
    ∀ i j,f i j=g i j:=by
  have lo (i j:Fin k) (h:j< i):f i j=g i j:=lowers ⟨i,⟨j.val,h⟩⟩
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact (sf i j).trans ((lo j i h).trans (sg j i))
  · exact hd i
  · exact lo i j h
set_option maxHeartbeats 1400000 in
lemma qdb {q n s t:ℕ} (u:Equiv.Perm (Fin (n+q))) (f:V t→W q s)
    (hf:Function.Injective f) {F G:Q (n+q) t} (diag:∀ i,F (qD i)=G (qD i))
    (h:qbS (q:=q) (n:=n) (s:=s) u f F=qbS (q:=q) (n:=n) (s:=s) u f G):F=G:=by
  let P:=wM (q:=q) (n:=n) u F
  let T:=wM (q:=q) (n:=n) u G
  have hp (i j):P i j=P j i:=QuadraticMap.polar_comm F _ _
  have ht (i j):T i j=T j i:=QuadraticMap.polar_comm G _ _
  have hd (i):P i i=T i i:=by simp only[P,T,wM,QuadraticMap.polar_self,diag]
  have cc (ij:Pair q):P (qH ij.1) (qH (low ij))=T (qH ij.1) (qH (low ij)):=
    hf (congrArg (fun z:vA q n s=>z.1 (.inl ij)) h)
  have oo (ij:Pair n):P (qZ ij.1) (qZ (low ij))=T (qZ ij.1) (qZ (low ij)):=
    hf (congrArg (fun z:vA q n s=>z.2 ij) h)
  have co (i:Fin q) (j:Fin n):P (qH i) (qZ j)= T (qH i) (qZ j):=
    hf (congrArg (fun z:vA q n s=>z.1 (.inr (i,j))) h)
  have ccall (i j:Fin q):P (qH i) (qH j)=T (qH i) (qH j):=
    qcj (f:=fun i j=>P (qH i) (qH j)) (g:=fun i j=>T (qH i) (qH j))
      (fun _ _=>hp _ _) (fun _ _=>ht _ _) (fun _=>hd _) cc i j
  have ooall (i j:Fin n):P (qZ i) (qZ j)=T (qZ i) (qZ j):=
    qcj (f:=fun i j=>P (qZ i) (qZ j)) (g:=fun i j=>T (qZ i) (qZ j))
      (fun _ _=>hp _ _) (fun _ _=>ht _ _) (fun _=>hd _) oo i j
  have all (i j:Fin (n+q)):P i j=T i j:=by
    induction i using Fin.addCases with
    | left i=>
      induction j using Fin.addCases with
      | left j=>exact ooall i j
      | right j=>exact (hp _ _).trans ((co j i).trans (ht _ _))
    | right i=>
      induction j using Fin.addCases with
      | left j=>exact co i j
      | right j=>exact ccall i j
  apply wf
  funext z
  rcases z with i|z
  · exact diag i
  · change QuadraticMap.polar F (qD z.1) (qD (low z))=QuadraticMap.polar G (qD z.1) (qD (low z))
    obtain⟨i,hi⟩:=u.surjective z.1
    obtain⟨j,hj⟩:=u.surjective (low z)
    simpa only [P,T,wM,hi,hj] using all i j
end O1
end
section
namespace O1
open E1.J1 (W vA compatible qH qZ low)
private lemma qfm {q n s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K)
    (u:Equiv.Perm (Fin (n+q))) (v:Equiv.Perm (Fin (q+s))) (F:Q (n+q) (q+s))
    (h:qk M F):compatible (w0 M u v) (wm M u v)
      (qbS (q:=q) (n:=n) (s:=s) u (zc v) F):=by
  intro ij c
  change w0 M u v (zc v (wM (q:=q) u F (qZ ij.1) (qZ (low ij)))) c =
    wm M u v ij.1 (zc v (wM (q:=q) u F (qH c) (qZ (low ij)))) -
    wm M u v (low ij) (zc v (wM (q:=q) u F (qH c) (qZ ij.1)))
  rw[qiF,qdI,qdI]
  exact h _ _ _
private lemma qh8 {q n s:ℕ} (M:Matrix (Fin (n+q)) (Fin (q+s)) K) (hr:q≤ M.rank) :
    Nat.card {F:Q (n+q) (q+s) // qk M F}*2^(q*(n*(n-1)/2))≤
      2^((q+s)*slotsN (n+q)):=by
  classical
  obtain⟨u,v,hpivot⟩:=qeh M hr
  let D:=Fin (n+q)→V (q+s)
  let C:={z:vA q n s // compatible (w0 M u v) (wm M u v) z}
  let f (x:{F:Q (n+q) (q+s) // qk M F}):D×C:=
    (fun i=>x.val (qD i),⟨qbS (q:=q) (n:=n) (s:=s) u (zc v) x.val,
      qfm M u v x.val x.property⟩)
  have hf:Function.Injective f:=by
    intro x y e
    apply Subtype.ext
    apply qdb u (zc v) (qiZ v)
    · exact congrFun (congrArg Prod.fst e)
    · exact congrArg (fun z:D×C=>z.2.val) e
  have hc:=E1.J1.qee (w0 M u v) (wm M u v) hpivot
  calc
    _≤ Nat.card (D×C)*2^(q*(n*(n-1)/2)):=Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hf)
    _=Nat.card D*(Nat.card C*2^(q*(n*(n-1)/2))):=by rw[Nat.card_prod,Nat.mul_assoc]
    _≤ Nat.card D*Nat.card (vA q n s):=Nat.mul_le_mul_left _ hc
    _=_:=by
      simp only[D,V,Nat.card_fun,Nat.card_fin,Nat.card_zmod,E1.J1.array_card,
        ←pow_mul,← pow_add,slotsN,Nat.mul_add]
lemma qef {d t q:ℕ} (M:Matrix (Fin d) (Fin t) K) (hr:q≤ M.rank) :
    Nat.card {F:Q d t // qk M F}*2^(q*((d-q)*(d-q-1)/2))≤2^(t*slotsN d):=by
  obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (hr.trans M.rank_le_height)
  obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le (hr.trans M.rank_le_width)
  simpa using qh8 M hr
end O1
end
section
namespace O1
abbrev v0 (d t:ℕ):=Matrix (Fin d) (Fin t) K
end O1
end
section
namespace E1.D1
open O1 MulAction
open scoped Classical
lemma qd8 (d s r:ℕ) :
    Nat.card {F:Q d s // ∃ M:v0 d s,M.rank=r∧qk M F} *
       2^(r*((d-r)*(d-r-1)/2))≤2^(s*slotsN d+r*(d+s)):=by
  classical
  letI:Finite (Q d s):=Finite.of_injective _ (@wf d s)
  let E:={M:v0 d s // M.rank=r}
  letI:=Fintype.ofFinite E
  let P (a:E):={F:Q d s // qk a.val F}
  let T:={F:Q d s // ∃ M:v0 d s,M.rank=r∧qk M F}
  let f (x:T):(a:E)×P a:=⟨⟨x.property.choose,x.property.choose_spec.1⟩,⟨x.val,x.property.choose_spec.2⟩⟩
  have hi:Function.Injective f:=fun _ _ e=>Subtype.ext (congrArg (fun t:(a:E)×P a=>t.2.val) e)
  have ca:=(Nat.card_le_card_of_injective
    (fun e:E=>(⟨e.val,e.property.le⟩:{M:v0 d s // M.rank≤ r}))
    (fun _ _ h=>Subtype.ext (congrArg (fun z:{M:v0 d s // M.rank≤ r}=>z.val) h))).trans (wJ d s r)
  have h:=Nat.mul_le_mul_right (2^(r*((d-r)*(d-r-1)/2))) (Nat.card_le_card_of_injective f hi)
  rw[Nat.card_sigma,Finset.sum_mul] at h
  have bp (a:E):Nat.card (P a)*2^(r*((d-r)*(d-r-1)/2))≤2^(s*slotsN d):=qef a.val a.property.ge
  apply (h.trans (Finset.sum_le_sum (fun a _=>bp a))).trans
  rw[Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul,pow_add,Nat.mul_comm (2^(s*slotsN d))]
  exact Nat.mul_le_mul_right _ ca
end E1.D1
end
section
namespace O1
open scoped Matrix
open E1.J1 (C₂)
variable {d t : ℕ}
private lemma qjo {k:ℕ} (f g:V k→K) (h0:f 0=g 0)
    (hadd:∀u v,f (u+v)=f u+f v) (gadd:∀u v,g (u+v)=g u+g v)
    (hb:∀i,f (qD i)=g (qD i)) (x:V k):f x=g x:=by
  induction x using Pi.single_induction with
  | zero=>exact h0
  | add u v hu hv=>rw[hadd,gadd,hu,hv]
  | single i b=>
    rcases (show ∀ b:K,b=0∨b=1 by decide) b with rfl|rfl
    · simpa only [Pi.single_zero] using h0
    · exact hb i
def qbd (b:Multiplicative (V t)→*(Multiplicative (V d)→*C₂)) :
    Matrix (Fin d) (Fin t) K:=fun i j=>(b (.ofAdd (qD j)) (.ofAdd (qD i))).toAdd
lemma qdw (b:Multiplicative (V t)→*(Multiplicative (V d)→*C₂)) (x:V d) (w:V t) :
    qf (qbd b) x w=(b (.ofAdd w) (.ofAdd x)).toAdd:=by
  let M:=qbd b
  apply qjo (fun x=>qf M x w) (fun x=>(b (.ofAdd w) (.ofAdd x)).toAdd) _ _ _ _ x
  · simp[qf]
  · intro u v
    exact add_dotProduct u v _
  · intro u v
    exact congrArg Multiplicative.toAdd ((b (.ofAdd w)).map_mul (.ofAdd u) (.ofAdd v))
  · intro i
    apply qjo (fun w=>qf M (qD i) w) (fun w=>(b (.ofAdd w) (.ofAdd (qD i))).toAdd) _ _ _ _ w
    · simp[qf]
    · intro u v
      simp only[z5,Matrix.mulVec_add,Pi.add_apply]
    · intro u v
      exact congrArg (fun h:Multiplicative (V d)→*C₂=>(h (.ofAdd (qD i))).toAdd)
        (b.map_mul (.ofAdd u) (.ofAdd v))
    · intro j
      rw[z5]
      change (∑ k,M i k*(Pi.single j 1:V t) k)=M i j
      simp[Pi.single_apply]
def qM (F:Q d t):Submodule K (V t):=
  Submodule.span K (Set.range (fun p:V d×V d=>QuadraticMap.polar F p.1 p.2))
end O1
end
section
namespace O1
open E1G E1G.L1
open E1.J1
open scoped commutatorElement
variable {d t : ℕ} (B : V d →+ V d →+ V t)
def qaw (w:V t):BE B:=⟨0,w⟩
def qhG (x:V d):BE B:=⟨x,0⟩
lemma qhc (w v:V t):qaw B (w+v)=qaw B w*qaw B v:=by
  apply BE.ext <;> simp[qaw]
def qjv (H:Subgroup (BE B)):Submodule K (V t) where
  carrier:={w|qaw B w∈H}
  zero_mem':=H.one_mem
  add_mem' hu hv:=by rw[Set.mem_ofPred_eq,qhc];exact H.mul_mem hu hv
  smul_mem' k w hw:=by
    rcases (show ∀ z:K,z=0∨z=1 by decide) k with rfl|rfl
    · rw[zero_smul];exact H.one_mem
    · rwa [one_smul]
lemma qg6 (x y:V d) :
    ⁅qhG B x,qhG B y⁆=qaw B (QuadraticMap.polar (qy B) x y):=by
  rw[BE.q6]
  apply BE.ext
  · rfl
  · change B x y - B y x=B (x+y) (x+y) - B x x - B y y
    simp only[map_add,AddMonoidHom.add_apply]
    have h (w:V t):-w=w:=by funext i;exact (show ∀b:K,-b=b by decide) (w i)
    rw[sub_eq_add_neg,h]
    abel
lemma qe0:Function.Surjective (BE.projection B):=
  fun x=>⟨qhG B x.toAdd,rfl⟩
end O1
end
section
namespace O1
open E1G E1G.L1 E1.J1
open scoped Matrix
def q1 {d t:ℕ} (F:Q d t):Submodule K (Matrix (Fin d) (Fin t) K) where
  carrier:={M|qk M F}
  zero_mem':=by intro x y z;simp[qf]
  add_mem':=by
    intro M N hM hN x y z
    have addP (x:V d) (w:V t):qf (M+N) x w=qf M x w+qf N x w:=by
      simp only[qf,Matrix.add_mulVec,dotProduct_add]
    rw[addP,addP,addP,hM x y z,hN x y z]
    abel
  smul_mem':=by
    intro a M hM
    rcases (show ∀b:K,b=0∨b=1 by decide) a with rfl|rfl
    · rw[zero_smul];intro x y z;simp[qf]
    · rwa [one_smul]
end O1
end
section
namespace O1
open scoped Matrix
variable {d s : ℕ}
noncomputable def zC (F:Q d s):ℕ:=by
  classical
  exact Finset.univ.sup (fun M:q1 F=>M.val.rank)
lemma qk.rank_le_peak {M:Matrix (Fin d) (Fin s) K} {F:Q d s} (h:qk M F) :
    M.rank≤ zC F:=by
  classical
  let x:q1 F:=⟨M,h⟩
  let f (N:q1 F):=N.val.rank
  have bound:f x≤ Finset.univ.sup f:=Finset.le_sup (s:=Finset.univ) (b:=x) (f:=f) (Finset.mem_univ x)
  exact bound
lemma qbV (F:Q d s) :
    ∃M:Matrix (Fin d) (Fin s) K,qk M F∧M.rank=zC F:=by
  classical
  obtain⟨M,_,h⟩:=Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α:=q1 F))
    (fun M:q1 F=>M.val.rank)
  exact⟨M.val,M.property,h.symm⟩
end O1
end
section
namespace O1.B1
open Polynomial
open scoped Polynomial
variable {E : Type} [Field E] [Algebra K E] [CharP E 2]
noncomputable def wZ {n:ℕ} (c:Fin n→E):E[X]:=
  ∑i:Fin n,monomial (2^i.val) (c i)
lemma qfb {n:ℕ} (c:Fin n→E) (i:Fin n):(wZ c).coeff (2^i.val)=c i:=by
  classical
  simp only[wZ,finsetSum_coeff,coeff_monomial]
  rw[Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact if_neg (fun eq=>hj (Fin.ext ((Nat.pow_right_injective (by decide:1<2)) eq)))
lemma qeN {n:ℕ} (c:Fin n→E):(wZ c).natDegree≤2^(n-1):=by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) (by omega))
noncomputable def zG {n:ℕ}:(Fin n→E)→ₗ[K] E→ₗ[K] E where
  toFun c:=(show E→+E from {
    toFun:=fun x=>∑i,(c i)*(iterateFrobenius E 2 i.val x)
    map_zero':=by simp
    map_add':=by intro x y;simp[mul_add,Finset.sum_add_distrib] }).toZModLinearMap 2
  map_add' c w:=by ext x;change (∑i,(c i+w i)*_)=_;simp[add_mul,Finset.sum_add_distrib]
  map_smul' k c:=by
    rcases (show ∀x:K,x=0∨x=1 by decide) k with rfl|rfl
    · simp only[map_zero,zero_smul];ext x;change (∑i,(0:Fin n→E) i*_)=(0:E);simp
    · simp
lemma qfP {n:ℕ} (c:Fin n→E) (x:E) :
    zG c x=(wZ c).eval x:=by
  simp only[wZ,eval_finsetSum,eval_monomial]
  rfl
lemma qgu {U:Type} [AddCommGroup U] [Module K U] [Finite U] {n:ℕ}
    (f:U→ₗ[K] E) (hf:Function.Injective f) (c:Fin n→E) (hc:c≠0) :
    Module.finrank K (LinearMap.ker ((zG c).comp f))≤ n-1:=by
  classical
  have nz:wZ c≠0:=fun eq=>hc (funext fun i=>
    (qfb c i).symm.trans (by rw[eq,coeff_zero];rfl))
  let h:=(zG c).comp f
  let roots:=(wZ c).roots.toFinset
  let g (x:LinearMap.ker h):roots:=⟨f x.val,by
    rw[Multiset.mem_toFinset,Polynomial.mem_roots nz]
    exact (qfP c (f x.val)).symm.trans x.property⟩
  have bd:=Nat.card_le_card_of_injective g (fun x y he=>Subtype.ext (hf (congrArg Subtype.val he)))
  rw[Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod,Nat.card_eq_finsetCard] at bd
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    (bd.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (qeN c))))
end O1.B1
end
section
namespace O1.B1
lemma qfU {U W:Type} [AddCommGroup U] [Module K U] [Finite U]
    [AddCommGroup W] [Module K W] [Finite W] (S:Submodule K (U→ₗ[K] W)) (R:ℕ)
    (sizes:Module.finrank K U≤ Module.finrank K W) (ranks:∀f:S,Module.finrank K (LinearMap.range f.val)≤ R) :
    Module.finrank K S≤ Module.finrank K W*R:=by
  classical
  let b:=Module.finrank K U
  let a:=Module.finrank K W
  have total:Module.finrank K (U→ₗ[K] W)=b*a:=Module.finrank_linearMap _ _ _ _
  by_cases large:b≤ R
  · exact (Submodule.finrank_le S).trans (total.le.trans (by change b*a≤ a*R;simpa [Nat.mul_comm] using Nat.mul_le_mul_right a large))
  have aPos:a≠0:=by change b≤ a at sizes;omega
  let E:=GaloisField 2 a
  have dimE:Module.finrank K E=a:=GaloisField.finrank 2 aPos
  obtain⟨f,hf⟩:∃f:U→ₗ[K] E,Function.Injective f:=(finrank_le_iff_exists_linearMap).mp (by rw[dimE];exact sizes)
  let q:E≃ₗ[K] W:=Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dimE)
  let n:=b-R
  let C:(Fin n→E)→ₗ[K] (U→ₗ[K] W):={
    toFun c:=q.toLinearMap.comp ((zG c).comp f)
    map_add' c z:=by ext x;change q (zG (c+z) (f x))=_;rw[map_add];simp
    map_smul' c z:=by ext x;change q (zG (c•z) (f x))=_;rw[map_smul];simp }
  have avoid (c:Fin n→E) (hc:c≠0) (hS:C c∈S):False:=by
    have kr:=qgu f hf c hc
    have hr:Module.finrank K (LinearMap.range (C c))≤ R:=ranks ⟨_,hS⟩
    have nu:=LinearMap.finrank_range_add_finrank_ker (C c)
    have eq:LinearMap.ker (C c)=LinearMap.ker ((zG c).comp f):=by
      change LinearMap.ker (q.toLinearMap.comp _)=_
      rw[LinearMap.ker_comp,q.ker,Submodule.comap_bot]
    rw[eq] at nu
    change _+_=b at nu
    dsimp[n] at kr
    omega
  have inj:Function.Injective (S.mkQ.comp C):=by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro c hc
    by_contra nc
    exact avoid c nc ((Submodule.Quotient.mk_eq_zero S).mp (show S.mkQ (C c)=0 from hc))
  have bd:=LinearMap.finrank_le_finrank_of_injective inj
  have dimC:Module.finrank K (Fin n→E)=n*a:=by rw[Module.finrank_pi_fintype];simp[dimE]
  rw[dimC] at bd
  have sum:=Submodule.finrank_quotient_add_finrank S
  rw[total] at sum
  have h:=Nat.sub_add_cancel (le_of_lt (lt_of_not_ge large))
  change Module.finrank K S≤ a*R
  have e:n*a+R*a=b*a:=by rw[←Nat.add_mul,h]
  rw[Nat.mul_comm a R]
  omega
end O1.B1
end
section
namespace O1.B1
private lemma qck {a b:ℕ} (h:b≤ a) (S:Submodule K (Matrix (Fin a) (Fin b) K))
    (R:ℕ) (hR:∀ A:S,A.val.rank≤ R):Module.finrank K S≤ a*R:=by
  let e:Matrix (Fin a) (Fin b) K ≃ₗ[K] ((Fin b→K)→ₗ[K] Fin a→K):=Matrix.toLin'
  let P:=S.map e.toLinearMap
  have hr (f:P):Module.finrank K (LinearMap.range f.val)≤ R:=by
    obtain⟨z,hz,eq⟩:=f.property
    rw[←eq]
    exact hR ⟨z,hz⟩
  have bound:=qfU P R (by simpa only [Module.finrank_fin_fun] using h) hr
  rw[Module.finrank_fin_fun,←(e.submoduleMap S).finrank_eq] at bound
  exact bound
lemma qf3 {a b:ℕ} (S:Submodule K (Matrix (Fin a) (Fin b) K))
    (R:ℕ) (hR:∀ A:S,A.val.rank≤ R):Module.finrank K S≤ max a b*R:=by
  classical
  rcases le_total b a with h|h
  · rw[max_eq_left h];exact qck h S R hR
  · rw[max_eq_right h]
    let e:=Matrix.transposeLinearEquiv (Fin a) (Fin b) K K
    let P:=S.map e.toLinearMap
    have ranks (A:P):A.val.rank≤ R:=by
      obtain⟨z,hz,eq⟩:=A.property
      rw[←eq]
      exact (Matrix.rank_transpose z).le.trans (hR ⟨z,hz⟩)
    exact (e.submoduleMap S).finrank_eq.le.trans (qck h P R ranks)
end O1.B1
end
section
namespace O1.B1
variable {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
private lemma qiO (x:K):x+x=0:=(show ∀x:K,x+x=0 by decide) x
private lemma qit (A:U→ₗ[K] U→ₗ[K] K) (alt:∀u,A u u=0) (x y:U):A y x=A x y:=by
  have eq:=alt (x+y)
  simp only[map_add,LinearMap.add_apply,alt,zero_add,add_zero] at eq
  have check:∀u v:K,u+v=0→u=v:=by decide
  exact check _ _ eq
lemma qaI (A:U→ₗ[K] U→ₗ[K] K) (alt:∀u,A u u=0) (l:U→ₗ[K] K) (hl:l≠0)
    (null:∀x y:U,l x=0→l y=0→A x y=0) (u v:U) (huv:A u v=1) (x:U) :
    l x=l u*A x v+l v*A u x:=by
  have ex:∃w,l w≠0:=by simpa only [ne_eq,LinearMap.ext_iff,LinearMap.zero_apply,not_forall] using hl
  obtain⟨w,hw⟩:=ex
  have lw:l w=1:=by rcases (show ∀a:K,a=0∨a=1 by decide) (l w) with h|h <;> tauto
  have kills (y:U):l (y+l y•w)=0:=by simp[map_add,map_smul,lw,qiO]
  have det (x y:U):A x y=l x*A w y+l y*A x w:=by
    have h:=null _ _ (kills x) (kills y)
    simp only[map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt w,mul_zero,add_zero] at h
    have e:∀a b c:K,a+b+c=0→a=b+c:=by decide
    exact e _ _ _ h
  calc l x=l x*A u v:=(mul_one _).symm.trans (congrArg (l x*·) huv.symm)
       _=l u*A x v+l v*A u x:=by
         rw[det u v,det x v,det u x,qit A alt w x]
         ring_nf <;> simp[show (2:K)=0 by decide]
lemma qbN (A:U→ₗ[K] U→ₗ[K] K) (alt:∀u,A u u=0)
    (u v:U) (huv:A u v=1) :
    Nat.card {l:U→ₗ[K] K // l≠0∧∀x y,l x=0→l y=0→A x y=0}≤3:=by
  classical
  let T:={l:U→ₗ[K] K // l≠0∧∀x y,l x=0→l y=0→A x y=0}
  let P:={p:K×K // p≠0}
  let c (l:T):P:=⟨(l.val u,l.val v),fun zero=>by
    have h:=l.property.2 _ _ (congrArg Prod.fst zero) (congrArg Prod.snd zero)
    exact one_ne_zero (huv.symm.trans h)⟩
  have inj:Function.Injective c:=by
    intro a b eq
    apply Subtype.ext;apply LinearMap.ext;intro x
    rw[qaI A alt _ a.property.1 a.property.2 u v huv x,
        qaI A alt _ b.property.1 b.property.2 u v huv x]
    rw[show a.val u=b.val u from congrArg (fun p:P=>p.val.1) eq,
        show a.val v=b.val v from congrArg (fun p:P=>p.val.2) eq]
  have h:=Nat.card_le_card_of_injective c inj
  exact h.trans (by rw[Nat.card_eq_fintype_card];decide)
end O1.B1
end
section
namespace O1.B1
variable {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
def valuesOn (β:U→ₗ[K] U→ₗ[K] W) (S:Submodule K U):Submodule K W:=
  Submodule.span K (Set.range (fun z:S×S=>β z.1.val z.2.val))
private def qhg (β:U→ₗ[K] U→ₗ[K] W) (S:Submodule K U) (z:W→ₗ[K] K):S→ₗ[K] S→ₗ[K] K where
  toFun x:=z.comp ((β x.val).comp S.subtype)
  map_add' a b:=by ext y;change z (β (a.val+b.val) y.val)=_;simp
  map_smul' a b:=by ext y;change z (β (a•b.val) y.val)=_;simp
private lemma qey (W:Type) [AddCommGroup W] [Module K W] [Finite W] :
    Nat.card {z:W→ₗ[K] K // z≠0}=2^Module.finrank K W-1:=by
  classical
  letI:Finite (W→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:=Fintype.ofFinite (W→ₗ[K] K)
  rw[Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    ←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod,Subspace.dual_finrank_eq]
  simp
lemma z6 [Finite U] [Finite W] (β:U→ₗ[K] U→ₗ[K] W)
    (alt:∀u,β u u=0) (spans:valuesOn β ⊤=⊤) :
    ∃S:Submodule K U,valuesOn β S=⊤∧Module.finrank K S≤ Module.finrank K W+1:=by
  classical
  let P (n:ℕ):=∃ S:Submodule K U,valuesOn β S=⊤∧Module.finrank K S=n
  have ex:∃n,P n:=⟨_,⊤,spans,rfl⟩
  obtain⟨S,hS,rank⟩:=Nat.find_spec ex
  refine ⟨S,hS,?_⟩
  letI:Finite (S→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:Finite (W→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let A:={a:S→ₗ[K] K // a≠0}
  let B:={b:W→ₗ[K] K // b≠0}
  have pick (l:A):∃z:B,∀x y:S,l.val x=0→l.val y=0→qhg β S z.val x y=0:=by
    let H:=l.val.ker
    let D:=H.map S.subtype
    have sm:Module.finrank K D< Module.finrank K S:=by
      rw[←(Submodule.equivMapOfInjective S.subtype S.subtype_injective H).finrank_eq]
      have proper:H<⊤:=lt_top_iff_ne_top.mpr (fun h=>l.property (LinearMap.ker_eq_top.mp h))
      exact (Submodule.finrank_lt_finrank_of_lt proper).trans_eq (finrank_top K S)
    have miss:valuesOn β D≠⊤:=fun e=>by
      have low:=Nat.find_min' ex (show P (Module.finrank K D) from ⟨D,e,rfl⟩)
      omega
    obtain⟨z,hz,hker⟩:=(valuesOn β D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr miss)
    refine ⟨⟨z,hz⟩,fun x y hx hy=>?_⟩
    exact hker (Submodule.subset_span ⟨(⟨x.val,⟨x,hx,rfl⟩⟩,⟨y.val,⟨y,hy,rfl⟩⟩),rfl⟩)
  choose select hselect using pick
  have pairs (z:B):∃u v:S,qhg β S z.val u v=1:=by
    by_contra! hn
    have hv:∀u v:S,z.val (β u.val v.val)=0:=fun u v=>by
      rcases (show ∀a:K,a=0∨a=1 by decide) (z.val (β u.val v.val)) with h|h
      · exact h
      · exact False.elim (hn u v h)
    have hz:valuesOn β S≤ z.val.ker:=Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩;exact hv x y)
    rw[hS] at hz
    exact z.property (LinearMap.ker_eq_top.mp (top_le_iff.mp hz))
  have count:=E1.P1.zh select 3 (by
    intro z
    obtain⟨u,v,huv⟩:=pairs z
    let T:={l:S→ₗ[K] K // l≠0∧∀x y,l x=0→l y=0→qhg β S z.val x y=0}
    let m (x:{l:A // select l=z}):T:=⟨x.val.val,x.val.property,by have h:=hselect x.val;rw[x.property] at h;exact h⟩
    have low:=Nat.card_le_card_of_injective m (fun x y eq=>Subtype.ext (Subtype.ext (congrArg (fun a:T=>a.val) eq)))
    exact low.trans (qbN (qhg β S z.val) (fun x=>by change z.val (β x.val x.val)=0;rw[alt,map_zero]) u v huv))
  change Nat.card {l:S→ₗ[K] K // l≠0}≤ Nat.card {z:W→ₗ[K] K // z≠0}*3 at count
  rw[qey,qey] at count
  by_contra! g
  have cmp:=Nat.pow_le_pow_right (n:=2) (by decide) (show Module.finrank K W+2≤ Module.finrank K S by omega)
  rw[pow_add] at cmp
  have:=Nat.two_pow_pos (Module.finrank K W)
  omega
end O1.B1
end
section
namespace O1
open scoped Matrix
def zo {d s:ℕ} (F:Q d s) :
    Submodule K ((Matrix (Fin d) (Fin s) K)×Module.Dual K (V s)) where
  carrier:={p|qk p.1 F∧
    ∀ x y,qf p.1 x (F y)=p.2 (QuadraticMap.polar F x y)+qf p.1 y (QuadraticMap.polar F x y)}
  zero_mem':=⟨(q1 F).zero_mem,by intro x y;simp[qf]⟩
  add_mem':=by
    rintro u v ⟨hu,h⟩ ⟨hv,k⟩
    refine ⟨(q1 F).add_mem hu hv,?_⟩
    intro x y
    have addP (x:V d) (w:V s):qf (u.1+v.1) x w=qf u.1 x w+qf v.1 x w:=by
      simp only[qf,Matrix.add_mulVec,dotProduct_add]
    change qf (u.1+v.1) _ _=(u.2 _+v.2 _)+qf (u.1+v.1) _ _
    rw[addP,addP,h,k];abel
  smul_mem':=by
    rintro k ⟨u,v⟩ h
    rcases (show ∀x:K,x=0∨x=1 by decide) k with rfl|rfl
    · rw[zero_smul];exact⟨(q1 F).zero_mem,by intro x y;simp[qf]⟩
    · rwa [one_smul]
end O1
end
section
namespace O1
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
def qbu (M:Matrix (Fin d) (Fin s) K) (x:V d):Module.Dual K (V s):=
  (dotProductBilin K K x).comp M.mulVecLin
lemma qak (x y:V d):QuadraticMap.polar F x y∈qM F:=
  Submodule.subset_span ⟨(x,y),rfl⟩
def zp:zo F→ₗ[K] (V d→qM F→K) where
  toFun p x y:=qf p.val.1 x y.val
  map_add' a b:=by funext x y;change qf (a.val.1+b.val.1) x y.val=_;simp only[qf,Matrix.add_mulVec,dotProduct_add];rfl
  map_smul' c a:=by
    rcases (show ∀ c:K,c=0∨c=1 by decide) c with rfl|rfl
    · simp only[zero_smul,RingHom.id_apply];funext x y;simp[qf]
    · simp
def qep:V d→ₗ[K] (V s⧸qM F) where
  toFun x:=(qM F).mkQ (F x)
  map_add' x y:=by
    rw[←map_add]
    apply (Submodule.Quotient.eq _).mpr
    have h:F (x+y)-(F x+F y)=QuadraticMap.polar F x y:=by dsimp only[QuadraticMap.polar];abel
    rw[h];exact qak F x y
  map_smul' c x:=by
    rcases (show ∀ c:K,c=0∨c=1 by decide) c with rfl|rfl <;> simp
lemma qdJ (hs:Submodule.span K (Set.range (F:V d→V s))=⊤) :
    Function.Surjective (qep F):=by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v _
  obtain⟨w,rfl⟩:=(qM F).mkQ_surjective v
  have le:Submodule.span K (Set.range (F:V d→V s))≤(qep F).range.comap (qM F).mkQ:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact⟨x,rfl⟩
  exact le (hs.symm▸(show w∈(⊤:Submodule K (V s)) from trivial))
private lemma w7 {W:Type} [AddCommGroup W] [Module K W] (B:Submodule K W)
    {k:ℕ} (b:Module.Basis (Fin k) K (W⧸B)) (w:Fin k→W) (hw:∀ i,B.mkQ (w i)=b i)
    (h:W→ₗ[K]K) (hB:B≤ h.ker) (hb:∀i,h (w i)=0):h=0:=by
  let L:=B.liftQ h hB
  have he:L=0:=by
    apply b.ext
    intro i
    rw[←hw]
    exact hb i
  apply LinearMap.ext
  intro y
  exact DFunLike.congr_fun he (B.mkQ y)
private abbrev qjf (k:ℕ):=(((i:Fin k)×Fin i.val)⊕Fin k)
private def qdS {k:ℕ} (x:Fin k→V d):LinearMap.ker (zp F)→ₗ[K] (qjf k→K) where
  toFun a:=Sum.elim (fun z=>qf a.val.val.1 (x z.1) (F (x ⟨z.2.val,lt_trans z.2.isLt z.1.isLt⟩)))
    (fun i=>a.val.val.2 (F (x i)))
  map_add' u v:=by
    funext z;cases z with
    | inl i=>change qf (u.val.val.1+v.val.val.1) _ _=_;simp only[qf,Matrix.add_mulVec,dotProduct_add];rfl
    | inr i=>rfl
  map_smul' c a:=by
    rcases (show ∀ c:K,c=0∨c=1 by decide) c with rfl|rfl
    · simp only[zero_smul,RingHom.id_apply];funext z;cases z with
      | inl i=>simp[qf]
      | inr i=>rfl
    · simp
lemma qbg (hs:Submodule.span K (Set.range (F:V d→V s))=⊤) :
    let k:=Module.finrank K (V s⧸qM F)
    Module.finrank K (LinearMap.ker (zp F))≤ k*(k+1)/2:=by
  let B:=qM F
  let k:=Module.finrank K (V s⧸B)
  let b:=Module.finBasis K (V s⧸B)
  choose x hx using fun i:Fin k=>qdJ F hs (b i)
  let q (i:Fin k):=F (x i)
  have hq (i:Fin k):B.mkQ (q i)=b i:=hx i
  have hrec:Function.Injective (qdS F x):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    let M:=u.val.val.1
    let δ:=u.val.val.2
    have van (y:V d) (w:V s) (hw:w∈B):qf M y w=0:=
      congrFun (congrFun (show zp F u.val=0 from u.property) y) ⟨w,hw⟩
    have compat (y z:V d):qf M y (F z)=δ (QuadraticMap.polar F y z):=by
      have h:=u.val.property.2 y z
      change qf M y (F z)=δ _+qf M z _ at h
      rw[van z _ (qak F y z),add_zero] at h
      exact h
    have sym (y z:V d):qf M y (F z)=qf M z (F y):=by
      rw[compat,compat,QuadraticMap.polar_comm F y z]
    have diag (y:V d):qf M y (F y)=0:=by
      rw[compat,F.polar_self]
      have h:2•F y=0:=by
        funext i;change 2•F y i=0;rw[two_nsmul];exact (show ∀a:K,a+a=0 by decide) _
      rw[h,map_zero]
    have low (i j:Fin k) (hj:j< i):qf M (x i) (q j)=0:=
      congrFun hu (.inl ⟨i,⟨j.val,hj⟩⟩)
    have allp (i j:Fin k):qf M (x i) (q j)=0:=by
      rcases lt_trichotomy j i with l|rfl|l
      · exact low i j l
      · exact diag (x j)
      · exact (sym (x i) (x j)).trans (low j i l)
    have onbasis (i:Fin k):qbu M (x i)=0:=
      w7 B b q hq _ (fun w hw=>van _ w hw) (allp i)
    have allrow (y:V d):qbu M y=0:=by
      apply w7 B b q hq (qbu M y) (fun w hw=>van y w hw)
      intro i
      exact (sym y (x i)).trans (DFunLike.congr_fun (onbasis i) (F y))
    have zeroM:M=0:=by
      ext i j
      have h:=DFunLike.congr_fun (allrow (qD i)) (qD j)
      change qf M (qD i) (qD j)=0 at h
      rw[z5] at h
      simpa [Matrix.mulVec,dotProduct,qD,Pi.single_apply,mul_ite] using h
    have le:B≤δ.ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨y,z⟩,rfl⟩
      exact (compat y z).symm.trans (DFunLike.congr_fun (allrow y) (F z))
    have zeroδ:=w7 B b q hq δ le (fun i=>congrFun hu (.inr i))
    exact Subtype.ext (Subtype.ext (Prod.ext zeroM zeroδ))
  have hdim:=LinearMap.finrank_le_finrank_of_injective hrec
  rw[Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card] at hdim
  change _≤ Nat.card ((((i:Fin k)×Fin i.val)⊕Fin k)) at hdim
  rw[Nat.card_sum,E1G.F1.zz,Nat.card_fin] at hdim
  have e:=vg k
  dsimp only[slotsN] at e
  change _≤ k*(k+1)/2
  have he:k*(k+1)=k^2+k:=by ring
  rw[he,←e];omega
end O1
end
section
namespace O1
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
lemma qcb {M:Matrix (Fin d) (Fin s) K}
    (h:qM F≤ M.mulVecLin.ker):qk M F:=by
  intro x y z
  have e (u v:V d):M.mulVec (QuadraticMap.polar F u v)=0:=h (qak F u v)
  simp only[qf,e,dotProduct_zero,sub_zero]
lemma qcB (hs:Submodule.span K (Set.range (F:V d→V s))=⊤) :
    ∃ M:Matrix (Fin d) (Fin s) K,qk M F∧M.rank=Module.finrank K (V s⧸qM F):=by
  let B:=qM F
  obtain⟨g,hg⟩:=(qep F).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (qdJ F hs))
  have hinj:Function.Injective g:=(show Function.LeftInverse (qep F) g from fun x=>DFunLike.congr_fun hg x).injective
  let h:=g.comp B.mkQ
  let M:=LinearMap.toMatrix' h
  have atM:M.mulVecLin=h:=LinearMap.ext (fun w=>LinearMap.toMatrix'_mulVec h w)
  refine ⟨M,qcb F (fun w hw=>?_),?_⟩
  · change M.mulVecLin w=0
    rw[atM]
    change g (B.mkQ w)=0
    rw[show B.mkQ w=0 from (Submodule.Quotient.mk_eq_zero B).mpr hw,map_zero]
  · change Module.finrank K M.mulVecLin.range=_
    rw[atM,LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr B.mkQ_surjective),LinearMap.finrank_range_of_inj hinj]
end O1
end
section
namespace O1
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
def wv:V d→ₗ[K] V d→ₗ[K] qM F where
  toFun x:=(F.polarBilin x).codRestrict _ (fun y=>qak F x y)
  map_add' x y:=LinearMap.ext (fun w=>Subtype.ext (DFunLike.congr_fun (F.polarBilin.map_add x y) w))
  map_smul' c x:=LinearMap.ext (fun w=>Subtype.ext (DFunLike.congr_fun (F.polarBilin.map_smul c x) w))
lemma qfJ:B1.valuesOn (wv F) ⊤=⊤:=by
  classical
  let B:=qM F
  let U:=B1.valuesOn (wv F) ⊤
  have core:B≤ U.map B.subtype:=Submodule.span_le.mpr (by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨wv F x y,Submodule.subset_span ⟨(⟨x,Submodule.mem_top⟩,⟨y,Submodule.mem_top⟩),rfl⟩,rfl⟩)
  apply top_unique
  intro w _
  obtain⟨v,hv,e⟩:=core w.property
  exact Subtype.ext e▸hv
lemma qfl {D:Submodule K (V d)} (spanD:B1.valuesOn (wv F) D=⊤)
    (M:Matrix (Fin d) (Fin s) K) (hJ:qk M F)
    (hz:∀x:D,∀w:qM F,qf M x.val w.val=0) :
    ∀x:V d,∀w:qM F,qf M x w.val=0:=by
  intro x
  let L:=(qbu M x).comp (qM F).subtype
  have ke:B1.valuesOn (wv F) D≤ L.ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,z⟩,rfl⟩
    change qf M x (QuadraticMap.polar F y.val z.val)=0
    have hy:qf M y.val (QuadraticMap.polar F x z.val)=0:=hz y (wv F x z.val)
    have hz':qf M z.val (QuadraticMap.polar F x y.val)=0:=hz z (wv F x y.val)
    rw[hJ x y.val z.val,hy,hz',sub_zero]
  rw[spanD] at ke
  exact fun w=>ke (Submodule.mem_top)
private lemma qfE {D:Submodule K (V d)}
    (M:Matrix (Fin d) (Fin s) K) {ι κ:Type} (A:Module.Basis ι K D) (B:Module.Basis κ K (qM F))
    (hz:∀i j,qf M (A i).val (B j).val=0) :
    ∀x:D,∀w:qM F,qf M x.val w.val=0:=by
  have on (i:ι):(qbu M (A i).val).comp (qM F).subtype=0:=
    B.ext (fun j=>hz i j)
  intro x w
  let L:=((dotProductBilin K K).flip (M.mulVec w.val)).comp D.subtype
  have e:L=0:=A.ext (fun i=>DFunLike.congr_fun (on i) w)
  exact DFunLike.congr_fun e x
lemma qe9 (R:ℕ) (hr:∀M:Matrix (Fin d) (Fin s) K,qk M F→M.rank≤ R) :
    Module.finrank K (LinearMap.range (zp F))≤(Module.finrank K (qM F)+1)*R:=by
  classical
  let B:=qM F
  obtain⟨D,sp,size⟩:=B1.z6 (wv F) (fun x=>by
    apply Subtype.ext;change QuadraticMap.polar F x x=0
    have hx:x+x=0:=by funext i;exact (show ∀t:K,t+t=0 by decide) _
    simp only[QuadraticMap.polar,hx,F.map_zero,zero_sub]
    ext i;change -(F x i)-F x i=0;exact (show ∀t:K,-t-t=0 by decide) _)
    (qfJ F)
  let a:=Module.finrank K D
  let b:=Module.finrank K B
  let A:=Module.finBasis K D
  let Z:=Module.finBasis K B
  let V₀:=LinearMap.range (zp F)
  let read:V₀→ₗ[K] Matrix (Fin a) (Fin b) K:={
    toFun:=fun f i j=>f.val (A i).val (Z j)
    map_add' _ _:=rfl,map_smul' _ _:=rfl }
  have inj:Function.Injective read:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    rintro⟨_,p,rfl⟩ hp
    apply Subtype.ext;funext x w
    exact qfl F sp p.val.1 p.property.1 (qfE F _ A Z (fun i j=>
      congrArg (fun m:Matrix (Fin a) (Fin b) K=>m i j) (show read _=0 from hp))) x w
  let X:Matrix (Fin a) (Fin d) K:=fun i=>(A i).val
  let Z':Matrix (Fin s) (Fin b) K:=fun i j=>(Z j).val i
  have rank (T:LinearMap.range read):T.val.rank≤ R:=by
    obtain⟨⟨_,p,rfl⟩,e⟩:=T.property
    have he:read ⟨zp F p,⟨p,rfl⟩⟩=X*(p.val.1*Z'):=by
      ext i j
      change qf p.val.1 (A i).val (Z j).val=_
      rfl
    rw[←e,he]
    exact ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)).trans (hr _ p.property.1)
  have bound:=B1.qf3 (LinearMap.range read) R rank
  rw[LinearMap.finrank_range_of_inj inj] at bound
  exact bound.trans (Nat.mul_le_mul_right R (max_le size (Nat.le_succ _)))
end O1
end
section
namespace O1
lemma qe8 {d s:ℕ} (F:Q d s)
    (hs:Submodule.span K (Set.range (F:V d→V s))=⊤)
    (R:ℕ) (hr:∀M:Matrix (Fin d) (Fin s) K,qk M F→M.rank≤ R) :
    Module.finrank K (zo F)≤(s+1)*R:=by
  let b:=Module.finrank K (qM F)
  let k:=Module.finrank K (V s⧸qM F)
  have sum:k+b=s:=(Submodule.finrank_quotient_add_finrank (qM F)).trans (Module.finrank_fin_fun K)
  have range:=qe9 F R hr
  have ker:=qbg F hs
  obtain⟨M,hM,hk⟩:=qcB F hs
  have kr:k≤ R:=hk.ge.trans (hr M hM)
  have eq:=LinearMap.finrank_range_add_finrank_ker (zp F)
  change _≤(b+1)*R at range
  change _≤ k*(k+1)/2 at ker
  have square:k*(k+1)/2≤ k*R:=by
    by_cases z:k=0
    · simp[z]
    have a:=Nat.mul_le_mul_left k (show k+1≤2*R by omega)
    apply (Nat.div_le_iff_le_mul_add_pred (by decide:0<2)).mpr
    nlinarith only [a]
  calc _=_:=eq.symm
       _≤(b+1)*R+k*R:=Nat.add_le_add range (ker.trans square)
       _=(s+1)*R:=by rw[←Nat.add_mul];congr 1;omega
end O1
end
section
namespace E1.C1.S1
open E1.J1 E1G.L1
open scoped commutatorElement
variable {E : Type*} [Group E]
def vU (x:E):sC E:=⟨x*x,Subgroup.subset_closure ⟨x,rfl⟩⟩
def ze (x y:E):sC E:=⟨⁅x,y⁆,qL E (qc x y).property⟩
def qaY (w:sC E):qa E:=⟨w.val*w.val,Subgroup.subset_closure (.inl ⟨w,rfl⟩)⟩
def qC (w:sC E) (x:E):qa E:=⟨⁅w.val,x⁆,Subgroup.subset_closure (.inr ⟨(w,x),rfl⟩)⟩
variable (hc : qa E ≤ Subgroup.center E) (hb : ∀ z : qa E, z*z=1)
include hc in
lemma qc1 (w:sC E) (x y:E):qC w (x*y)=qC w x*qC w y:=by
  apply Subtype.ext
  change ⁅w.val,x*y⁆=⁅w.val,x⁆*⁅w.val,y⁆
  have hz:=Subgroup.mem_center_iff.mp (hc (qC w y).property) x
  rw[commutatorElement_mul_right_eq_mul_conj]
  change x*⁅w.val,y⁆=⁅w.val,y⁆*x at hz
  calc ⁅w.val,x⁆*x*⁅w.val,y⁆*x⁻¹=⁅w.val,x⁆*(x*⁅w.val,y⁆)*x⁻¹:=by group
       _=_:=by rw[hz];group
include hc in
lemma qgT (w v:sC E) (x:E):qC (w*v) x=qC w x*qC v x:=by
  apply Subtype.ext
  change ⁅w.val*v.val,x⁆=⁅w.val,x⁆*⁅v.val,x⁆
  have hz:=Subgroup.mem_center_iff.mp (hc (qC v x).property) w.val
  have hz':=Subgroup.mem_center_iff.mp (hc (qC v x).property) ⁅w.val,x⁆
  change w.val*⁅v.val,x⁆=⁅v.val,x⁆*w.val at hz
  rw[commutatorElement_mul_left_eq_conj_mul,hz,mul_inv_cancel_right]
  exact hz'.symm
include hc hb in
lemma qag (w v:sC E):Commute w.val v.val:=by
  have h:sC E≤ Subgroup.centralizer {w.val}:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro z hz
    obtain rfl:=Set.mem_singleton_iff.mp hz
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have e:qC w (g*g)=1:=(qc1 hc w g g).trans (hb _)
    exact congrArg Subtype.val e
  exact Subgroup.mem_centralizer_iff.mp (h v.property) w.val (Set.mem_singleton _)
def qiw (μ:qa E→*C₂):sC E→*C₂ where
  toFun w:=μ (qaY w)
  map_one':=by rw[show qaY (1:sC E)=1 from Subtype.ext (one_mul _),map_one]
  map_mul' w v:=by
    rw[←map_mul]
    apply congrArg μ
    apply Subtype.ext
    exact (pow_two _).symm.trans (((qag hc hb w v).mul_pow 2).trans (by rw[pow_two,pow_two];rfl))
def qi5 (μ:qa E→*C₂):sC E→*(E→*C₂) where
  toFun w:={
    toFun x:=μ (qC w x)
    map_one':=by rw[show qC w 1=1 from Subtype.ext (by simp[qC]),map_one]
    map_mul' x y:=by rw[qc1 hc,map_mul] }
  map_one':=by ext x;change μ (qC 1 x)=1;rw[show qC (1:sC E) x=1 from Subtype.ext (by simp[qC]),map_one]
  map_mul' w v:=by ext x;change μ (qC (w*v) x)=_;rw[qgT hc,map_mul];rfl
include hc hb in
lemma qfn (μ:qa E→*C₂) (x y:E) :
    μ (qC (vU y) x)=μ (qaY (ze x y))*μ (qC (ze x y) y):=by
  let c:=⁅x,y⁆
  let h:=⁅c,y⁆
  have hh:h∈Subgroup.center E:=hc (qC (ze x y) y).property
  have invh:h⁻¹=h:=inv_eq_of_mul_eq_one_left (congrArg Subtype.val (hb (qC (ze x y) y)))
  have swap:y*c*y⁻¹=h*c:=by
    rw[←invh,commutatorElement_inv,commutatorElement_def];group
  have e:⁅x,y*y⁆=(c*c)*h:=by
    rw[commutatorElement_mul_right_eq_mul_conj]
    change c*y*c*y⁻¹=(c*c)*h
    calc c*y*c*y⁻¹=c*(y*c*y⁻¹):=by group
         _=_:=by rw[swap,←Subgroup.mem_center_iff.mp hh c];group
  have ei:⁅y*y,x⁆=⁅x,y*y⁆:=by
    exact ((inv_eq_of_mul_eq_one_left (congrArg Subtype.val (hb (qC (vU y) x)))).symm).trans (commutatorElement_inv ..)
  rw[←map_mul]
  exact congrArg μ (Subtype.ext (ei.trans e))
end E1.C1.S1
end
section
namespace O1
open E1.J1 E1G.L1 E1.C1.S1
open scoped Matrix commutatorElement
variable {E : Type*} [Group E] {d s : ℕ}
structure NucleusFrame (E:Type*) [Group E] {d s:ℕ} (F:Q d s) where
  base:E→*Multiplicative (V d)
  fiber:sC E→*Multiplicative (V s)
  base_onto:Function.Surjective base
  fiber_onto:Function.Surjective fiber
  central:qa E≤ Subgroup.center E
  binary:∀ z:qa E,z*z=1
  fiber_ker:∀ w:sC E,w∈fiber.ker→w.val∈Subgroup.center E∧w.val*w.val=1
  base_ker:∀ (w:sC E) (x:E),x∈base.ker→ Commute w.val x
  diag:∀ y,(fiber (vU y)).toAdd=F (base y).toAdd
  polar:∀ x y,(fiber (ze x y)).toAdd=QuadraticMap.polar F (base x).toAdd (base y).toAdd
structure PairReads {F:Q d s} (A:NucleusFrame E F) (μ:qa E→*C₂)
    (p:Matrix (Fin d) (Fin s) K×Module.Dual K (V s)):Prop where
  bracket:∀ w x,qf p.1 (A.base x).toAdd (A.fiber w).toAdd=(μ (qC w x)).toAdd
  square:∀ w,p.2 (A.fiber w).toAdd=(μ (qaY w)).toAdd
lemma qcQ {F:Q d s} (A:NucleusFrame E F) (μ:qa E→*C₂) :
    ∃ p:zo F,PairReads A μ p.val:=by
  let T:=qi5 A.central μ
  let S:=qiw A.central A.binary μ
  have hk (w:sC E) (hw:w∈A.fiber.ker):qaY w=1:=Subtype.ext (A.fiber_ker w hw).2
  have hkS:A.fiber.ker≤ S.ker:=by
    intro w hw
    change μ (qaY w)=1
    rw[hk w hw,map_one]
  let δ:=A.fiber.liftOfSurjective A.fiber_onto (⟨S,hkS⟩:{h:sC E→*C₂ // A.fiber.ker≤ h.ker})
  let l:V s→ₗ[K] K:=(show V s→+K from {
    toFun x:=(δ (.ofAdd x)).toAdd
    map_zero':=congrArg Multiplicative.toAdd δ.map_one
    map_add' x y:=congrArg Multiplicative.toAdd (δ.map_mul (.ofAdd x) (.ofAdd y)) }).toZModLinearMap 2
  have hl (w:sC E):l (A.fiber w).toAdd=(μ (qaY w)).toAdd:=
    congrArg (fun h:{h:sC E→*C₂ // A.fiber.ker≤ h.ker}=>(h.val w).toAdd)
       ((A.fiber.liftOfSurjective A.fiber_onto).left_inv ⟨S,hkS⟩)
  have hkT:A.fiber.ker≤ T.ker:=by
    intro w hw
    apply MonoidHom.ext
    intro x
    change μ (qC w x)=1
    rw[show qC w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (A.fiber_ker w hw).1 x).symm),map_one]
  have hkB (w:sC E):A.base.ker≤(T w).ker:=by
    intro x hx
    change μ (qC w x)=1
    rw[show qC w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (A.base_ker w x hx).eq),map_one]
  obtain⟨t,ht⟩:=qbZ A.fiber A.fiber_onto A.base A.base_onto T hkT hkB
  let M:=qbd t
  have read (w:sC E) (x:E):qf M (A.base x).toAdd (A.fiber w).toAdd=(μ (qC w x)).toAdd:=
    (qdw t ..).trans (congrArg Multiplicative.toAdd (ht w x))
  have hj:qk M F:=by
    intro x y z
    obtain⟨u,hu⟩:=A.base_onto (.ofAdd x)
    obtain⟨v,hv⟩:=A.base_onto (.ofAdd y)
    obtain⟨w,hw⟩:=A.base_onto (.ofAdd z)
    change (A.base u).toAdd=x at hu;change (A.base v).toAdd=y at hv;change (A.base w).toAdd=z at hw
    rw[←hu,←hv,←hw,←A.polar,←A.polar,←A.polar,read,read,read]
    have tri (a b c:E):⁅⁅a,b⁆,c⁆∈Subgroup.center E:=A.central (qC (ze a b) c).property
    have h:qC (ze v w) u=qC (ze u w) v*(qC (ze u v) w)⁻¹:=
      Subtype.ext (qa4 tri u v w)
    rw[h,map_mul,map_inv,sub_eq_add_neg];rfl
  refine ⟨⟨(M,l),hj,?_⟩,⟨read,hl⟩⟩
  intro x y
  obtain⟨u,hu⟩:=A.base_onto (.ofAdd x)
  obtain⟨v,hv⟩:=A.base_onto (.ofAdd y)
  change (A.base u).toAdd=x at hu;change (A.base v).toAdd=y at hv
  change qf M x (F y)=l (QuadraticMap.polar F x y)+qf M y (QuadraticMap.polar F x y)
  rw[←hu,←hv,←A.polar,←A.diag,read,read,hl]
  exact congrArg Multiplicative.toAdd (qfn A.central A.binary μ u v)
lemma qgp {F:Q d s} (A:NucleusFrame E F) {μ η:qa E→*C₂}
    {p:Matrix (Fin d) (Fin s) K×Module.Dual K (V s)}
    (hr:PairReads A μ p) (hs:PairReads A η p):μ=η:=by
  let L:=(μ.eqLocus η).map (qa E).subtype
  have sub:qa E≤ L:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
    · exact⟨qaY w,Multiplicative.toAdd.injective ((hr.square w).symm.trans (hs.square w)),rfl⟩
    · exact⟨qC w x,Multiplicative.toAdd.injective ((hr.bracket w x).symm.trans (hs.bracket w x)),rfl⟩
  apply MonoidHom.ext
  intro z
  obtain⟨w,hw,eq⟩:=sub z.property
  exact (Subtype.ext eq:w=z)▸hw
noncomputable def qcR {F:Q d s} (A:NucleusFrame E F) (μ:qa E→*C₂):zo F:=
  (qcQ A μ).choose
lemma qfM {F:Q d s} (A:NucleusFrame E F):Function.Injective (qcR A):=by
  intro μ η he
  have h:PairReads A η (qcR A μ).val:=by
    rw[he]
    exact (qcQ A η).choose_spec
  exact qgp A ((qcQ A μ).choose_spec) h
end O1
end
section
namespace O1
open E1G E1G.L1 E1.J1
open E1.C1.S1
open scoped Matrix commutatorElement
variable {d s : ℕ} (B : V d →+ V d →+ V s)
private lemma qcV {j:ℕ} (x:V j):x+x=0:=by
  funext i
  exact (show ∀ a:K,a+a=0 by decide) (x i)
lemma wU (x:BE B) :
    x*x=qaw B (qy B x.base):=by
  apply BE.ext
  · exact qcV _
  · change x.fiber+x.fiber+B x.base x.base=B x.base x.base
    rw[qcV,zero_add]
lemma qfo (x y:BE B) :
    ⁅x,y⁆=qaw B (QuadraticMap.polar (qy B) x.base y.base):=by
  rw[←qg6,BE.q6,BE.q6]
  rfl
lemma wV (hs:Submodule.span K (Set.range (qy B:V d→V s))=⊤) :
    sC (BE B)=(BE.projection B).ker:=by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,rfl⟩
    exact qcV _
  have h:Submodule.span K (Set.range (qy B:V d→V s))≤ qjv B (sC (BE B)):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change qaw B (qy B x)∈sC (BE B)
    exact (wU B (qhG B x))▸(vU (qhG B x)).property
  rw[hs] at h
  rintro⟨x,w⟩ (hx:x=0)
  subst x
  exact h (Submodule.mem_top:w∈(⊤:Submodule K (V s)))
variable {E : Type*} [Group E] (f : E →* BE B) (hf : Function.Surjective f)
variable (hs : Submodule.span K (Set.range (qy B : V d → V s))=⊤)
include hf hs in
lemma wp (w:sC E):(f w.val).base=0:=
  (wV B hs▸(K1.qn f hf).le ⟨w.val,w.property,rfl⟩ :
    f w.val∈(BE.projection B).ker)
def qbz:sC E→*Multiplicative (V s) where
  toFun w:=.ofAdd (f w.val).fiber
  map_one':=by change (f 1).fiber=0;rw[f.map_one];rfl
  map_mul' u v:=by
    change (f (u.val*v.val)).fiber= (f u.val).fiber+(f v.val).fiber
    rw[f.map_mul,BE.mul_fiber,wp B f hf hs u,B.map_zero]
    simp
lemma qcr:Function.Surjective (qbz B f hf hs):=by
  intro w
  have h:qaw B w.toAdd∈(sC E).map f:=by
    rw[K1.qn f hf,wV B hs]
    rfl
  obtain⟨u,hu,eq⟩:=h
  exact⟨⟨u,hu⟩,congrArg BE.fiber eq⟩
noncomputable def qcz (hc:f.ker≤ Subgroup.center E)
    (hb:∀ z:f.ker,z*z=1):NucleusFrame E (qy B):=by
  let base:=(BE.projection B).comp f
  let fiber:=qbz B f hf hs
  have kill:qa E≤ f.ker:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
    · change f (w.val*w.val)=1
      rw[f.map_mul,wU,wp B f hf hs w]
      have h:qy B 0=0:=(qy B).map_zero
      rw[h];rfl
    · change f ⁅w.val,x⁆=1
      rw[map_commutatorElement]
      have c:f w.val∈Subgroup.center (BE B):=by
        have e:f w.val=qaw B (f w.val).fiber:=
          BE.ext (wp B f hf hs w) rfl
        rw[e];exact BE.qbf _
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp c _).symm
  have binary (z:qa E):z*z=1:=Subtype.ext (congrArg (fun v:f.ker=>(v:E)) (hb ⟨z.val,kill z.property⟩))
  refine ⟨base,fiber,(qe0 B).comp hf,qcr B f hf hs,kill.trans hc,binary,?_,?_,?_,?_⟩
  · intro w hw
    have eq:f w.val=1:=BE.ext (wp B f hf hs w) (show (f w.val).fiber=0 from hw)
    exact⟨hc eq,congrArg Subtype.val (hb ⟨w.val,eq⟩)⟩
  · intro w x hx
    have mem:qaw B (f x).fiber∈(sC E).map f:=by
      rw[K1.qn f hf,wV B hs];rfl
    obtain⟨v,hv,eq⟩:=mem
    have eq':f v=f x:=eq.trans (BE.ext (show 0=(f x).base from Eq.symm hx) rfl)
    have cent:v⁻¹*x∈Subgroup.center E:=hc (show f (v⁻¹*x)=1 by rw[f.map_mul,f.map_inv,eq',inv_mul_cancel])
    have h1:=qag (kill.trans hc) binary w ⟨v,hv⟩
    have h2:Commute w.val (v⁻¹*x):=Subgroup.mem_center_iff.mp cent _
    simpa using h1.mul_right h2
  · intro x
    change (f (x*x)).fiber=qy B (f x).base
    rw[f.map_mul,wU];rfl
  · intro x y
    change (f ⁅x,y⁆).fiber=QuadraticMap.polar (qy B) (f x).base (f y).base
    rw[map_commutatorElement,qfo];rfl
end O1
end
section
namespace O1
open E1G E1G.L1 E1.J1
open E1.C1.S1
open scoped BigOperators
private lemma qci {S:Type*} [Group S] [Finite S] {k:ℕ}
    (hs:∀x:S,x*x=1) (hsize:Nat.card S=2^k):2^k≤ Nat.card (S→*C₂):=by
  obtain⟨i⟩:=ql hs hsize
  let dot (v:Fin k→ZMod 2):Multiplicative (Fin k→ZMod 2)→*C₂:={
    toFun:=fun x=>Multiplicative.ofAdd (∑j,v j*x.toAdd j)
    map_one':=by change (∑j,v j*0)=0;simp
    map_mul':=fun x y=>by
      change (∑j,v j*(x.toAdd j+y.toAdd j))=(∑j,v j*x.toAdd j)+(∑j,v j*y.toAdd j)
      simp[mul_add,Finset.sum_add_distrib] }
  let embed (v:Fin k→ZMod 2):S→*C₂:=(dot v).comp i.toMonoidHom
  have ev (v:Fin k→ZMod 2) (j:Fin k):embed v (i.symm (Multiplicative.ofAdd (Pi.single j 1))) =
      Multiplicative.ofAdd (v j):=by
    change (∑l:Fin k,v l*((i (i.symm (Multiplicative.ofAdd (Pi.single j 1)))).toAdd l))=_
    rw[i.apply_symm_apply]
    simp[Pi.single_apply,mul_ite]
    rfl
  have inj:Function.Injective embed:=by
    intro v w h
    funext j
    have h':=congrArg (fun g:S→*C₂=>g (i.symm (Multiplicative.ofAdd (Pi.single j 1)))) h
    exact (ev v j).symm.trans (h'.trans (ev w j))
  let _:Finite (S→*C₂):=Finite.of_injective (fun g:S→*C₂=>(g:S→C₂)) DFunLike.coe_injective
  simpa only [Nat.card_fun,Nat.card_zmod,Nat.card_fin] using Nat.card_le_card_of_injective _ inj
lemma qb9 {d s t:ℕ} (B:V d→+V d→+V s)
    (hs:Submodule.span K (Set.range (qy B:V d→V s))=⊤)
    (π:FreeGroup (Fin t)→*BE B) (hπ:Function.Surjective π) :
    zE π≤ Module.finrank K (zo (qy B)):=by
  let _:Finite (BE B):=Finite.of_equiv _ (BE.coordinateEquiv B).symm
  have hsize:Nat.card (BE B)=2^(d+s):=by simp[BE.card,V,←Nat.pow_add]
  have he:=w3 π hπ
  rw[hsize,←pow_add] at he
  let _:Finite (zK π):=Nat.finite_of_card_ne_zero (he▸Nat.ne_of_gt (Nat.two_pow_pos _))
  let A:=qcz B (zB π) (qgj π hπ) hs (vW π) (qb0 π)
  let _:Finite (Module.Dual K (V s)):=Finite.of_injective (fun l:Module.Dual K (V s)=>(l:V s→K)) DFunLike.coe_injective
  have h:=(qci A.binary (qbW π hπ hsize)).trans
    (Nat.card_le_card_of_injective (qcR A) (qfM A))
  let _:Fintype (zo (qy B)):=Fintype.ofFinite _
  have hd:=Module.card_eq_pow_finrank (K:=K) (V:=zo (qy B))
  rw[←Nat.card_eq_fintype_card,ZMod.card] at hd
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  exact h.trans_eq hd
end O1
end
section
namespace O1
open E1.C1.S1 E1G E1G.L1
lemma qhr {d s t:ℕ} (B:V d→+V d→+V s)
    (hs:Submodule.span K (Set.range (qy B:V d→V s))=⊤)
    (π:FreeGroup (Fin t)→*BE B) (hπ:Function.Surjective π)
    (R:ℕ) (hr:∀M:Matrix (Fin d) (Fin s) K,qk M (qy B)→M.rank≤ R) :
    zE π≤(s+1)*R:=
  (qb9 B hs π hπ).trans (qe8 (qy B) hs R hr)
end O1
end
section
namespace E1.C1.S1
variable {d r s : ℕ} {Q V : Type} [Group Q] [Group V] [Finite Q] [Finite V]
noncomputable def wK {m:ℕ} (c:qen 2 m):Fin (m*(m+1)/2)→FreeGroup (Fin m):=by
  classical
  let _:=Fintype.ofFinite (Gen m)
  let _:=Fintype.ofFinite (Rel m)
  let eg:Gen m ≃ Fin m:=Fintype.equivFinOfCardEq (by rw[←Nat.card_eq_fintype_card,qge])
  let er:Rel m ≃ Fin (m*(m+1)/2):=Fintype.equivFinOfCardEq (by rw[←Nat.card_eq_fintype_card,← qcX];simp)
  exact fun j=>FreeGroup.freeGroupCongr eg (wC c (er.symm j))
noncomputable def qiA {m:ℕ} (c:qen 2 m):qcM c≃*Grp (wK c):=by
  classical
  let _:=Fintype.ofFinite (Gen m)
  let _:=Fintype.ofFinite (Rel m)
  let eg:Gen m ≃ Fin m:=Fintype.equivFinOfCardEq (by rw[←Nat.card_eq_fintype_card,qge])
  let er:Rel m ≃ Fin (m*(m+1)/2):=Fintype.equivFinOfCardEq (by rw[←Nat.card_eq_fintype_card,← qcX];simp)
  have he:Set.range (wK c)=(FreeGroup.freeGroupCongr eg) '' Set.range (wC c):=by
    ext x
    constructor
    · rintro⟨j,rfl⟩
      exact⟨_,⟨er.symm j,rfl⟩,rfl⟩
    · rintro⟨_,⟨j,rfl⟩,rfl⟩
      exact⟨er j,by change (FreeGroup.freeGroupCongr eg) (wC c (er.symm (er j)))=_;rw[er.symm_apply_apply]⟩
  change _≃*PresentedGroup (Set.range _)
  rw[he]
  exact PresentedGroup.equivPresentedGroup _ eg
lemma qbI (hV:Nat.card V=2^d) (hQ:Nat.card Q=2^(d+s))
    (f:Q→*V) (hf:Function.Surjective f) (hΦ:f.ker≤ frattini Q) :
    ∃ R:Fin (d*(d+1)/2+s*d)→FreeGroup (Fin d),Nonempty (Grp R≃*Q):=by
  obtain⟨c,g,hg⟩:=qhj Nat.prime_two d V hV
  let _:=qex (p:=2) (by decide) d c
  let R:=wK c
  let equiv:=qiA c
  let _:Finite (Grp R):=Finite.of_equiv (qcM c) equiv.toEquiv
  have hc:Nat.card (qcM c)=2^d:=
    le_antisymm (qiM (by decide) d c) (hV▸Nat.card_le_card_of_surjective g hg)
  have hR:Nat.card (Grp R)=2^d:=(Nat.card_congr equiv.symm.toEquiv).trans hc
  obtain⟨a,v,hv⟩:=qgx R hR (g.comp equiv.symm.toMonoidHom) (hg.comp equiv.symm.surjective) hV s hQ f hf hΦ
  let _:=qdW R s a
  have H:Nat.card (Grp (run R a))=Nat.card Q:=by
    apply le_antisymm _ (Nat.card_le_card_of_surjective v hv)
    simpa only [hR,hQ,pow_add] using qhN R s a
  let iso:=MulEquiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).2 ⟨hv,H⟩)
  have h:∃ R':Fin (qbR d (d*(d+1)/2) s)→FreeGroup (Fin d),Nonempty (Grp R'≃*Q):=⟨run R a,⟨iso⟩⟩
  rw[← qiS d (d*(d+1)/2) s]
  exact h
end E1.C1.S1
end
section
namespace E1.D1.Actual
open BF.Elementary O1 E1G
open E1G.L1 (sC qy qR)
open E1.J1 (qa qQ)
open E1.C1 E1.C1.S1
variable {d s : ℕ} (R : Root d s) (B : V d →+ V d →+ V s)
lemma qh0 (hw:Nat.card (sC (BE B))=2^s) :
    Submodule.span K (Set.range (qy B:V d→V s))=⊤:=by
  let _:Finite (BE B):=Finite.of_equiv _ (BE.coordinateEquiv B).symm
  let W:=Submodule.span K (Set.range (qy B:V d→V s))
  let incl:Multiplicative (V s)→*BE B:=
    { toFun:=fun u=>qaw B u.toAdd,map_one':=rfl,map_mul':=fun u v=>qhc B _ _ }
  let H:=W.toAddSubgroup.toSubgroup.map incl
  have hsq:sC (BE B)≤ H:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact⟨Multiplicative.ofAdd (qy B x.base),
      (Submodule.subset_span ⟨x.base,rfl⟩:qy B x.base∈W),(wU B x).symm⟩
  let p:=BE.projection B
  have hk:H≤ p.ker:=by rintro _ ⟨w,hw,rfl⟩;rfl
  have hc:Nat.card (BE B)=2^(d+s):=by simp[BE.card,V,←Nat.pow_add]
  have hc':=qU Nat.prime_two hc (zP d) p (qe0 B)
  have eq:sC (BE B)=p.ker:=Subgroup.eq_of_le_of_card_ge (hsq.trans hk) (by omega)
  apply eq_top_iff.mpr
  intro w _
  have hm:qaw B w∈H:=hsq (eq.ge (show qaw B w∈p.ker from rfl))
  obtain⟨u,hu,he⟩:=hm
  have e:u.toAdd=w:=congrArg BE.fiber he
  exact e▸hu
lemma qeR {P Q:Type} [Group P] [Group Q] (e:P≃*Q) (m t:ℕ) :
    za P m t=za Q m t:=by
  have sub {A C:Type} [Group A] [Group C] (e:A≃*C) :
      za A m t⊆za C m t:=by
    rintro v ⟨G,h,⟨f,hf,hk⟩,he⟩
    refine ⟨G,h,⟨e.toMonoidHom.comp f,e.surjective.comp hf,?_⟩,he⟩
    exact fun x hx=>hk (e.injective ((show e (f x)=1 from hx).trans e.map_one.symm))
  exact Set.Subset.antisymm (sub e) (sub e.symm)
lemma qi2 (R:Root d s):∃π:FreeGroup (Fin d)→*R.group,Function.Surjective π:=by
  obtain⟨S,⟨e⟩⟩:=qbI (zP d) R.size R.elementary R.onto
    (R.ker_eq▸qR R.size)
  exact⟨e.toMonoidHom.comp (PresentedGroup.mk (Set.range S)),e.surjective.comp (PresentedGroup.mk_surjective _)⟩
lemma vs (e:BE B≃*R.group) :
    (∀t,0< t→(za R.group (d+s) t).Nonempty→0< zC (qy B))∧
    ∀ {t Δ:ℕ},10000≤ d→s≤ d→1000*Δ≤ d+1000→2*(s+t)≤ d+2*Δ+1→
      let w:=t-(d/2-1000)
      let U:=2*Δ+12
      (za R.group (d+s) t).ncard≤
        (d+3)^t*2^(t*(b₀ d s+(s+1)*zC (qy B))+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
  let _:Finite (BE B):=Finite.of_equiv R.group e.symm.toEquiv
  have hc:=(Nat.card_congr e.toEquiv).trans R.size
  have hw:=Nat.card_congr (e.subgroupMap (sC _)).toEquiv
  change Nat.card (sC (BE B))=Nat.card ((sC _).map e.toMonoidHom) at hw
  rw[K1.qn e.toMonoidHom e.surjective,R.width] at hw
  have span:=qh0 B hw
  have hz:qa (BE B)=⊥:=by
    apply eq_bot_iff.mpr
    intro x hx
    have h:=qQ e.toMonoidHom e.surjective ⟨x,hx,rfl⟩
    rw[R.deep_trivial] at h
    exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp h).trans e.map_one.symm))
  let M:Root d s:=⟨FiniteGrp.of (BE B),hc,BE.projection B,qe0 B,
    (wV B span).symm,hz,hw⟩
  obtain⟨π,hπ⟩:=qi2 M
  have hbound:=qhr B span π hπ (zC (qy B)) (fun _ h=>h.rank_le_peak)
  have heq (t:ℕ):za M.group (d+s) t=za R.group (d+s) t:=qeR e _ _
  constructor
  · rintro (_|j) ht hn
    · omega
    · by_contra! h
      have h0:zE π=0:=by rw[Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hbound;exact Nat.eq_zero_of_le_zero hbound
      rw[←heq,qd0 M π hπ h0] at hn
      exact Set.not_nonempty_empty hn
  · intro t Δ hd hs hΔ ht
    dsimp only
    rw[←heq]
    apply (qio M π hπ hd hs hΔ ht).trans
    gcongr <;> first|exact hbound|decide
end E1.D1.Actual
end
section
namespace E1.C1.S1
lemma card_twist (r:ℕ):Nat.card (Twist r)=2^r-1:=by
  classical
  change Nat.card {c:Fin r→Fin 2 // ¬ c=0}=_
  rw[Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simp
end E1.C1.S1
end
section
namespace E1.C1.S1
open CategoryTheory
instance (d r j:ℕ):Finite (zn d r j):=by
  induction j with
  | zero=>exact inferInstanceAs (Finite Unit)
  | succ j ih=>exact inferInstanceAs (Finite (zn d r j×Twist (qbR d r j)))
lemma qfX (d r j:ℕ) :
    Nat.card (zn d r j)=∏ i∈Finset.range j,(2^(r+i*d)-1):=by
  induction j with
  | zero=>simp[zn]
  | succ j ih=>
    change Nat.card (zn d r j×Twist (qbR d r j))=_
    rw[Nat.card_prod,ih,card_twist,qiS,Finset.prod_range_succ]
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
def wk (m j:ℕ) (Q:Type) [Group Q]:Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})):=
  {x|∃ G:FiniteGrp.{0},Nat.card G=2^(m+j)∧
    (∃ f:G→*Q,Function.Surjective f∧f.ker≤ frattini G)∧Quotient.mk _ G=x}
end E1.C1.S1
end
section
namespace E1.J1
open scoped commutatorElement
variable {q n s : ℕ} {G : Type*} [Group G]
abbrev zk (G:Type*) [Group G]:=(⊤:Subgroup G).lowerCentralSeries 2
def qim (x y z:G):zk G:=
  ⟨⁅⁅x,y⁆,z⁆,Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)) (Subgroup.mem_top z)⟩
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {G : Type*} [Group G]
lemma qdq (N:Subgroup G) [N.Normal] (h:∀ x y z:G,⁅⁅x,y⁆,z⁆∈N) :
    zk G≤ N:=by
  let f:=QuotientGroup.mk' N
  have hf:Function.Surjective f:=QuotientGroup.mk'_surjective _
  have hd:⁅(⊤:Subgroup (G⧸N)),⊤⁆≤ Subgroup.center (G⧸N):=by
    refine Subgroup.commutator_le.mpr ?_
    intro x _ y _
    obtain⟨a,rfl⟩:=hf x
    obtain⟨b,rfl⟩:=hf y
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain⟨c,rfl⟩:=hf z
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw[← map_commutatorElement f,← map_commutatorElement f]
    exact (QuotientGroup.eq_one_iff _).mpr (h _ _ _)
  have hz:zk (G⧸N)=⊥:=Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hd
  have hm:(zk G).map f=⊥:=(zr f hf 2).trans hz
  exact (Subgroup.map_eq_bot_iff (zk G)).mp hm |>.trans (by rw[QuotientGroup.ker_mk'])
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {G : Type*} [Group G]
def qp (w:qj G) (x:G):zk G:=
  ⟨⁅(w:G),x⁆,Subgroup.commutator_mem_commutator w.property (Subgroup.mem_top x)⟩
private lemma qbD {w:G} (h:w∈Subgroup.center G) (x:G) :
    x*w*x⁻¹=w:=by rw[Subgroup.mem_center_iff.mp h x,mul_inv_cancel_right]
lemma qeC (hc:zk G≤ Subgroup.center G) (a b:qj G) (x:G) :
    qp (a*b) x=qp a x*qp b x:=by
  apply Subtype.ext
  change ⁅(a:G)*b,x⁆=⁅(a:G),x⁆*⁅(b:G),x⁆
  have hb:⁅(b:G),x⁆∈Subgroup.center G:=hc (qp b x).property
  rw[commutatorElement_mul_left_eq_conj_mul,qbD hb]
  exact Subgroup.mem_center_iff.mp (hc (qp a x).property) _
lemma qd1 (hc:zk G≤ Subgroup.center G) (a:qj G) (x y:G) :
    qp a (x*y)=qp a x*qp a y:=by
  apply Subtype.ext
  change ⁅(a:G),x*y⁆=⁅(a:G),x⁆*⁅(a:G),y⁆
  have hy:⁅(a:G),y⁆∈Subgroup.center G:=hc (qp a y).property
  rw[commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅(a:G),x⁆ x,mul_assoc ⁅(a:G),x⁆,qbD hy]
def qh4 (hc:zk G≤ Subgroup.center G) (measure:zk G→*Multiplicative Bit) :
    qj G→*(G→*Multiplicative Bit) where
  toFun a:=
    { toFun x:=measure (qp a x)
      map_one':=by rw[show qp a 1=1 by apply Subtype.ext;exact commutatorElement_one_right _];exact measure.map_one
      map_mul' x y:=by rw[qd1 hc,map_mul] }
  map_one':=by
    apply MonoidHom.ext
    intro x
    change measure (qp 1 x)=1
    rw[show qp 1 x=1 by apply Subtype.ext;exact commutatorElement_one_left _,map_one]
  map_mul' a b:=by
    apply MonoidHom.ext
    intro x
    change measure (qp (a*b) x)=measure (qp a x)*measure (qp b x)
    rw[qeC hc,map_mul]
end E1.J1
end
section
namespace E1.J1
open scoped commutatorElement
variable {E Q : Type*} [Group E] [Group Q]
def z2 (f:E→*Q) (hf:Function.Surjective f):qj E→*qj Q:=
  (f.comp (qj E).subtype).codRestrict _ (fun w=>(zr f hf 1).le (show f w.val∈(qj E).map f from ⟨w.val,w.property,rfl⟩))
lemma qc0 (f:E→*Q) (hf:Function.Surjective f) :
    Function.Surjective (z2 f hf):=by
  intro w
  have h:w.val∈(qj E).map f:=(zr f hf 1).symm▸w.property
  obtain⟨v,hv,he⟩:=h
  exact⟨⟨v,hv⟩,Subtype.ext he⟩
lemma qeF (f:E→*Q) (hf:Function.Surjective f) (x y:E) :
    z2 f hf (qc x y)=qc (f x) (f y):=
  Subtype.ext (map_commutatorElement f x y)
end E1.J1
end
section
namespace T2
abbrev qhF (G:Type*) [Group G]:=(⊤:Subgroup G).lowerCentralSeries 2
lemma qhS {G:Type*} [Group G] :
    qhF G=⊥↔commutator G≤ Subgroup.center G:=by
  change ⁅commutator G,(⊤:Subgroup G)⁆=⊥↔_
  rw[Subgroup.commutator_eq_bot_iff_le_centralizer]
  simp[Subgroup.centralizer_univ]
lemma qb6 (G:Type*) [Group G] :
    commutator (G⧸qhF G)≤ Subgroup.center (G⧸qhF G):=by
  apply qhS.mp
  let q:=QuotientGroup.mk' (qhF G)
  have onto:(⊤:Subgroup G).map q=⊤:=by
    rw[←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  have he:=(⊤:Subgroup G).map_lowerCentralSeries q 2
  rw[onto] at he
  change (⊤:Subgroup (G⧸qhF G)).lowerCentralSeries 2=⊥
  rw[← he]
  exact (Subgroup.map_eq_bot_iff _).mpr (by rw[QuotientGroup.ker_mk'])
end T2
end
section
namespace K1
open scoped commutatorElement
def adjoin {G:Type*} [Group G] {d:ℕ} (N:Subgroup G) (x:Fin d→G):Subgroup G:=
  N⊔Subgroup.closure (Set.range x)
lemma qek {G:Type*} [Group G] [Finite G] {d:ℕ} (N:Subgroup G) [N.Normal]
    (x:Fin d→G) (n:Fin d→ℕ) (hn:∀ i,0< n i) (hsq:∀ i,x i^n i∈N) (hcomm:∀ i j,⁅x i,x j⁆∈N) :
    Nat.card (adjoin N x)≤(∏ i,n i)*Nat.card N:=by
  classical
  let π:=QuotientGroup.mk' N
  let S:=adjoin N x
  let f:=π.comp S.subtype
  let H (i:Fin d):=Subgroup.zpowers (π (x i))
  have van {g:G} (h:g∈N):π g=1:=(QuotientGroup.eq_one_iff _).mpr h
  have commute:Pairwise fun i j=>∀ z w:G⧸N,z∈H i→w∈H j→ Commute z w:=by
    intro i j _ z w hz hw
    obtain⟨m,rfl⟩:=hz
    obtain⟨n,rfl⟩:=hw
    have hc:Commute (π (x i)) (π (x j)):=
      commutatorElement_eq_one_iff_mul_comm.mp <| (map_commutatorElement π _ _).symm.trans (van (hcomm i j))
    exact hc.zpow_zpow _ _
  let p:=Subgroup.noncommPiCoprod commute
  have hSP:S≤ p.range.comap π:=by
    apply sup_le
    · intro z hz
      change π z∈p.range
      rw[van hz]
      exact p.range.one_mem
    · rw[Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change π (x i)∈p.range
      rw[show p.range=⨆ i,H i from Subgroup.noncommPiCoprod_range]
      exact (le_iSup H i) (Subgroup.mem_zpowers _)
  have hrange:f.range≤ p.range:=by
    rintro z ⟨w,rfl⟩
    exact hSP w.property
  have hp:Nat.card p.range≤∏ i,n i:=by
    apply (Nat.card_le_card_of_surjective _ p.rangeRestrict_surjective).trans
    rw[Nat.card_pi]
    apply Finset.prod_le_prod'
    intro i _
    change Nat.card (Subgroup.zpowers (π (x i)))≤ n i
    rw[Nat.card_zpowers]
    apply Nat.le_of_dvd (hn i)
    exact orderOf_dvd_of_pow_eq_one <| (map_pow π _ _).symm.trans (van (hsq i))
  have hk:Nat.card f.ker≤ Nat.card N:=by
    let m (z:f.ker):N:=⟨z.val.val,(QuotientGroup.eq_one_iff _).mp z.property⟩
    apply Nat.card_le_card_of_injective m
    intro z w hw
    apply Subtype.ext
    exact Subtype.ext (congrArg (fun q:N=>q.val) hw)
  change Nat.card S≤_
  rw[Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  apply Nat.mul_le_mul _ hk
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hrange)).trans hp
end K1
end
section
namespace K1
open scoped commutatorElement
lemma qdY {G J:Type*} [Group G] [Group J] {d:ℕ}
    (N:Subgroup G) (x:Fin d→G) (f:G→*J) :
    (adjoin N x).map f=adjoin (N.map f) (fun i=>f (x i)):=by
  rw[adjoin,adjoin,Subgroup.map_sup,MonoidHom.map_closure,← Set.range_comp]
  rfl
end K1
end
section
namespace K1
open scoped commutatorElement
abbrev vn (d:ℕ):=(i:Fin d)×Fin i.val
def qbO {d:ℕ} (p:vn d):Fin d:=⟨p.2.val,p.2.isLt.trans p.1.isLt⟩
end K1
end
section
namespace E1.C1.S1
def zO (P:Type) [Group P] (N:ℕ):=∀ (Y:Type) [Group Y] [Finite Y],
  IsPGroup 2 Y→∀ f:P→*Y,Function.Surjective f→Nat.card Y≤ N
variable {d r m N : ℕ} {P : Type} [Group P]
lemma qf2 (R:Fin r→FreeGroup (Fin d)) (hR:zO (Grp R) N) (c:Twist r) :
    zO (Grp (zZ R c)) (N*2):=by
  intro Y _ _ hY h hh
  let f:=h.comp (qdP R c)
  have hf:Function.Surjective f:=hh.comp (w8 R c)
  let u:=f (z R c.val)
  have hu:u∈Subgroup.center Y:=by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain⟨w,rfl⟩:=hf y
    exact (map_mul f _ _).symm.trans ((congrArg f (Subgroup.mem_center_iff.mp (qg9 R c.val) w)).trans (map_mul f _ _))
  let Z:=Subgroup.zpowers u
  let _:Z.Normal:=qI u hu
  have hz:Nat.card Z≤2:=by
    rw[show Nat.card Z=orderOf u by exact Nat.card_zpowers _]
    apply orderOf_le_of_pow_eq_one (by decide)
    exact (map_pow f _ _).symm.trans ((congrArg f (qjg R c.val)).trans f.map_one)
  let L:=Subgroup.zpowers (z R c.val)
  have hl:L≤ Z.comap f:=Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _)
  let ψ:=QuotientGroup.map L Z f hl
  have hp:Function.Surjective ψ:=by
    intro w
    obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective Z w
    obtain⟨x,rfl⟩:=hf y
    exact⟨QuotientGroup.mk' L x,rfl⟩
  let π:=ψ.comp (zM R c.val)
  have hπ:=hp.comp (we R c.val)
  have hQ:=hR (Y⧸Z) (hY.to_quotient Z) π hπ
  rw[Z.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul hQ hz
lemma qiT (R:Fin r→FreeGroup (Fin d)) (hR:zO (Grp R) N)
    (j:ℕ) (c:zn d r j):zO (Grp (run R c)) (N*2^j):=by
  induction j with
  | zero=>change zO (Grp R) (N*2^0);rw[pow_zero,mul_one];exact hR
  | succ j ih=>
    rw[pow_succ,←Nat.mul_assoc]
    exact qf2 _ (ih c.1) c.2
lemma qeM {E F:Type} [Group E] [Group F] [Finite E] [Finite F]
    (cap:zO P (2^m)) (hE:Nat.card E=2^m) (hF:Nat.card F=2^m)
    (f:P→*E) (g:P→*F) (hf:Function.Surjective f) (hg:Function.Surjective g) :
    Nonempty (E≃*F):=by
  let D:=(f.prod g).range
  have hp:IsPGroup 2 (E×F):=IsPGroup.of_card (show Nat.card (E×F)=2^(m+m) by
    rw[Nat.card_prod,hE,hF,pow_add])
  have hc:Nat.card D≤2^m:=cap D (hp.to_subgroup _) _ (f.prod g).rangeRestrict_surjective
  let fst:=(MonoidHom.fst E F).comp D.subtype
  let snd:=(MonoidHom.snd E F).comp D.subtype
  have hfst:Function.Surjective fst:=by
    intro y;obtain⟨x,rfl⟩:=hf y;exact⟨(f.prod g).rangeRestrict x,rfl⟩
  have hsnd:Function.Surjective snd:=by
    intro y;obtain⟨x,rfl⟩:=hg y;exact⟨(f.prod g).rangeRestrict x,rfl⟩
  have h1:Nat.card D=Nat.card E:=le_antisymm (hc.trans_eq hE.symm) (Nat.card_le_card_of_surjective fst hfst)
  have h2:Nat.card D=Nat.card F:=h1.trans (hE.trans hF.symm)
  let a:=MulEquiv.ofBijective fst ((Nat.bijective_iff_surjective_and_card fst).2 ⟨hfst,h1⟩)
  let b:=MulEquiv.ofBijective snd ((Nat.bijective_iff_surjective_and_card snd).2 ⟨hsnd,h2⟩)
  exact⟨a.symm.trans b⟩
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1 (C₂ wi)
variable {F Q : Type} [Group F] [Group Q]
private lemma qca {Y:Type} [Group Y] [Finite Y] (hp:IsPGroup 2 Y)
    (N:Subgroup Y) [N.Normal] (hn:N≠⊥):∃ (B:N→*C₂),
      Function.Surjective B∧∀ (g:Y) (r:N),B ⟨g*r.val*g⁻¹,(inferInstance:N.Normal).conj_mem _ r.property _⟩=B r:=by
  classical
  obtain⟨m,hm⟩:=hp.exists_card_eq
  obtain⟨k,hk⟩:=(hp.to_quotient N).exists_card_eq
  have hlt:k< m:=by
    have hq:=N.card_eq_card_quotient_mul_card_subgroup
    rw[hm,hk] at hq
    have hcard:1< Nat.card N:=by
      have:Nontrivial N:=N.nontrivial_iff_ne_bot.mpr hn
      exact Finite.one_lt_card
    exact lt_of_not_ge (fun hle=>by
      have H:=(Nat.pow_le_pow_right (by decide:0<2) hle).trans_lt
        (show 2^k<2^k*Nat.card N by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hcard (Nat.two_pow_pos k))
      exact H.ne hq)
  let j:=m-(k+1)
  have he:m=k+(j+1):=by dsimp[j];omega
  obtain⟨U,q,b,hq,hb,eq,hU⟩:=wi hk j (hm.trans (congrArg (2^·) he))
    (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hbc:Nat.card b.ker=2:=by simpa using qU Nat.prime_two hU hk b hb
  have hz:=T2.wr b.ker hbc
  have hker (r:N):q r.val∈b.ker:=by
    change (b.comp q) r.val=1
    rw[eq]
    exact (QuotientGroup.eq_one_iff _).mpr r.property
  let f:=(q.comp N.subtype).codRestrict b.ker hker
  have onto:Function.Surjective f:=by
    intro r
    obtain⟨g,hg⟩:=hq r.val
    have hg':g∈N:=(QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' N g=1;rw[←eq,MonoidHom.comp_apply,hg];exact r.property)
    exact⟨⟨g,hg'⟩,Subtype.ext hg⟩
  let c:b.ker≃*C₂:=mulEquivOfPrimeCardEq hbc (Nat.card_zmod 2)
  refine ⟨c.toMonoidHom.comp f,c.surjective.comp onto,?_⟩
  intro g r
  apply congrArg c
  apply Subtype.ext
  change q (g*r.val*g⁻¹)=q r.val
  rw[map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (hz (hker r)) (q g),mul_inv_cancel_right]
lemma qdB (π:F→*Q) {Y:Type} [Group Y] [Finite Y] (hp:IsPGroup 2 Y)
    (f:F→*Y) (hf:Function.Surjective f) (bad:¬π.ker≤ f.ker) :
    ∃ a:qg π,a≠1∧∀r:π.ker,f r.val=1→a.val r=1:=by
  let N:=π.ker.map f
  let _:N.Normal:=Subgroup.Normal.map (inferInstance:π.ker.Normal) f hf
  have hn:N≠⊥:=by
    intro he
    apply bad
    intro x hx
    exact Subgroup.mem_bot.mp (he▸(show f x∈N from ⟨x,hx,rfl⟩))
  obtain⟨χ,hχ,invχ⟩:=qca hp N hn
  let F₀:=(f.comp π.ker.subtype).codRestrict N (fun r=>⟨r.val,r.property,rfl⟩)
  have hF₀:Function.Surjective F₀:=by
    rintro⟨_,r,hr,rfl⟩
    exact⟨⟨r,hr⟩,rfl⟩
  let a:=χ.comp F₀
  have inv (g:F) (r:π.ker):a (qx π g r)=a r:=by
    apply Eq.trans _ (invχ (f g) (F₀ r))
    apply congrArg χ
    apply Subtype.ext
    change f (g*r.val*g⁻¹)=f g*f r.val*(f g)⁻¹
    simp
  refine ⟨⟨a,inv⟩,?_,?_⟩
  · intro he
    obtain⟨r,hr⟩:=(hχ.comp hF₀) (Multiplicative.ofAdd 1)
    have hz:=congrArg (fun u:qg π=>(u.val r).toAdd) he
    change (a r).toAdd=0 at hz
    change a r=Multiplicative.ofAdd 1 at hr
    rw[hr] at hz
    exact (by decide:(1:ZMod 2)≠0) hz
  · intro r hr
    have h:F₀ r=1:=Subtype.ext hr
    change χ (F₀ r)=1
    rw[h,χ.map_one]
end E1.C1.S1
end
section
namespace E1.C1.S1
open CategoryTheory
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
omit [Finite Q] in
lemma qgL (R:Fin r→FreeGroup (Fin d)) (hR:zO (Grp R) (2^m))
    (q0:Grp R→*Q) (hq0:Function.Surjective q0) (hQ:Nat.card Q=2^m)
    (j:ℕ) (hG:Nat.card G=2^(m+j)) (f:G→*Q) (hf:Function.Surjective f)
    (hΦ:f.ker≤ frattini G) :
    ∃ c:zn d r j,∃ v:Grp (run R c)→*G,Function.Surjective v:=by
  induction j generalizing G with
  | zero=>
    let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans hQ.symm⟩)
    exact⟨(),e.symm.toMonoidHom.comp q0,e.symm.surjective.comp hq0⟩
  | succ j ih=>
    have hsize:=qU Nat.prime_two hG hQ f hf
    obtain⟨u,hu,hz,ho⟩:=zb Nat.prime_two (IsPGroup.of_card hG) f.ker
      (hsize▸dvd_pow_self 2 (Nat.succ_ne_zero j))
    let N:=Subgroup.zpowers u
    let _:N.Normal:=qI u hz
    let π:=QuotientGroup.mk' N
    have hπ:=QuotientGroup.mk'_surjective N
    have hN:N≤ f.ker:=Subgroup.zpowers_le.mpr hu
    let F:=QuotientGroup.lift N f hN
    have ontoF:Function.Surjective F:=fun x=>by
      obtain⟨a,rfl⟩:=hf x
      exact⟨π a,rfl⟩
    have frF:F.ker≤ frattini (G⧸N):=by
      intro w hw
      obtain⟨a,rfl⟩:=hπ w
      exact (frattini_le_comap_frattini_of_surjective hπ) (hΦ (show a∈f.ker from hw))
    have cardQ:=zj (by decide:0<2) ho (k:=m+j) hG
    obtain⟨c,g,hg⟩:=ih cardQ F ontoF frF
    have noepi (v:Grp (run R c)→*G) (hv:Function.Surjective v):False:=by
      have h:=qiT R hR j c G (IsPGroup.of_card hG) v hv
      rw[←pow_add,hG] at h
      exact (Nat.pow_lt_pow_right (by decide:1<2) (show m+j< m+(j+1) by omega)).not_ge h
    have hk:π.ker≤ frattini G:=(QuotientGroup.ker_mk' N).le.trans (hN.trans hΦ)
    obtain⟨t,w,hw⟩:=vD (run R c) g hg noepi π hπ hk u ho hz (QuotientGroup.ker_mk' N)
    exact⟨(c,t),w,hw⟩
omit [Finite Q] in
lemma qb2 (R:Fin r→FreeGroup (Fin d)) (cap:zO (Grp R) (2^m))
    (q:Grp R→*Q) (hq:Function.Surjective q) (hQ:Nat.card Q=2^m) (j:ℕ) :
    (wk m j Q).ncard≤∏ i∈Finset.range j,(2^(r+i*d)-1):=by
  classical
  let S:=wk m j Q
  have reps (x:S):∃ (Y:FiniteGrp.{0}) (c:zn d r j) (v:Grp (run R c)→*Y),
      Quotient.mk _ Y=x.val∧Nat.card Y=2^(m+j)∧Function.Surjective v:=by
    obtain⟨Y,hY,⟨f,hf,hk⟩,eq⟩:=x.property
    obtain⟨c,v,hv⟩:=qgL R cap q hq hQ j hY f hf hk
    exact⟨Y,c,v,eq,hY,hv⟩
  choose Y c v eq hc hv using reps
  have hinj:Function.Injective c:=by
    intro x y he
    have hy:∃ f:Grp (run R (c x))→*Y y,Function.Surjective f:=he▸⟨v y,hv y⟩
    obtain⟨f,hf⟩:=hy
    have b:=qiT R cap j (c x)
    rw[←pow_add] at b
    obtain⟨e⟩:=qeM b (hc x) (hc y) (v x) f (hv x) hf
    apply Subtype.ext
    rw[←eq x,←eq y]
    apply Quotient.sound
    exact⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩
  exact (Nat.card_le_card_of_injective c hinj).trans (qfX d r j).le
end E1.C1.S1
end
section
namespace O1
lemma qae {K A I:Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (ev:I→Module.Dual K A)
    (separates:∀ x:A,(∀ i,ev i x=0)→x=0) :
    ∃ select:Fin (Module.finrank K A)→I,
      Function.Injective (fun x:A=>fun j=>ev (select j) x):=by
  classical
  let W:=Submodule.span K (Set.range ev)
  have hz:W.dualCoannihilator=⊥:=by
    apply le_bot_iff.mp
    intro x hx
    apply separates
    intro i
    exact (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have hr:Module.finrank K W=Module.finrank K A:=by
    have eq:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw[hz] at eq
    simpa using eq
  obtain⟨f,hf,hs,_⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
  choose j hj using hf
  let cast:=finCongr hr
  refine ⟨fun k=>j (cast.symm k),fun x y he=>?_⟩
  have hk:Submodule.span K (Set.range f)≤(Module.Dual.eval K A (x-y)).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change f k (x-y)=0
    rw[← hj k,map_sub,sub_eq_zero]
    have h:=congrFun he (cast k)
    simpa only [cast.symm_apply_apply] using h
  apply sub_eq_zero.mp
  apply separates
  intro i
  apply hk
  rw[hs]
  exact Submodule.subset_span ⟨i,rfl⟩
end O1
end
section
namespace E1.C1.S1
open E1.J1 (C₂)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma qaN (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π) :
    ∃ R:Fin (vP π)→FreeGroup (Fin d),zO (Grp R) (Nat.card Q)∧
      ∃ q:Grp R→*Q,Function.Surjective q:=by
  classical
  obtain⟨S,hS⟩:=O1.qae (qai π) (qa7 π)
  let R:Fin (vP π)→FreeGroup (Fin d):=fun j=>(S j).val
  have hR:Subgroup.normalClosure (Set.range R)≤π.ker:=by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    exact (S j).property
  let q:Grp R→*Q:=QuotientGroup.lift _ π hR
  have hq:Function.Surjective q:=fun y=>by
    obtain⟨x,rfl⟩:=hπ y
    exact⟨PresentedGroup.mk _ x,rfl⟩
  refine ⟨R,?_,q,hq⟩
  intro Y _ _ hp f hf
  let F:=f.comp (PresentedGroup.mk (Set.range R))
  have hF:Function.Surjective F:=hf.comp (PresentedGroup.mk_surjective _)
  have hker:π.ker≤ F.ker:=by
    by_contra bad
    obtain⟨a,ha,hkill⟩:=qdB π hp F hF bad
    apply ha
    have H:(fun j=>qai π (S j) (Additive.ofMul a))=(fun j=>qai π (S j) 0):=by
      funext j
      apply congrArg Multiplicative.toAdd
      apply hkill
      change f (PresentedGroup.mk (Set.range R) (R j))=1
      exact (congrArg f (qbo R j)).trans f.map_one
    exact hS H
  let ψ:=π.liftOfSurjective hπ ⟨F,hker⟩
  have he:=(π.liftOfSurjective hπ).left_inv (⟨F,hker⟩:{u:FreeGroup (Fin d)→*Y // π.ker≤ u.ker})
  have hy:Function.Surjective ψ:=by
    intro y
    obtain⟨x,rfl⟩:=hF y
    exact⟨π x,congrArg (fun u:{u:FreeGroup (Fin d)→*Y // π.ker≤ u.ker}=>u.val x) he⟩
  exact Nat.card_le_card_of_surjective ψ hy
lemma qao (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (j:ℕ) :
    (wk m j Q).ncard≤∏ i∈Finset.range j,(2^(vP π+i*d)-1):=by
  obtain⟨R,cap,q,hq⟩:=qaN π hπ
  exact qb2 R (hQ▸cap) q hq hQ j
end E1.C1.S1
end
section
namespace E1.J1
open scoped commutatorElement
def qP (Q:Type*) [Group Q]:Subgroup (qj Q→*(Q→*C₂)) where
  carrier:={t|∀ x y z:Q,t (qc y z) x =
    t (qc x z) y*(t (qc x y) z)⁻¹}
  one_mem':=by intros _ _ _;change (1:C₂)=1*1⁻¹;simp
  mul_mem':=by
    intro a b ha hb x y z
    change a _ _*b _ _=(a _ _*b _ _)*(a _ _*b _ _)⁻¹
    rw[ha x y z,hb x y z]
    simp only[mul_inv_rev,inv_inv]
    ac_rfl
  inv_mem':=by
    intro a ha x y z
    change (a _ _)⁻¹=(a _ _)⁻¹*((a _ _)⁻¹)⁻¹
    rw[ha x y z]
    simp only[mul_inv_rev,inv_inv]
    ac_rfl
instance jacobiDualFinite (Q:Type*) [Group Q] [Finite Q]:Finite (qP Q):=
  Finite.of_injective (fun t:qP Q=>fun (w:qj Q) (x:Q)=>t.val w x)
    (fun _ _ h=>Subtype.ext (MonoidHom.ext fun w=>MonoidHom.ext fun x=>congrFun (congrFun h w) x))
variable {E Q : Type*} [Group E] [Group Q]
private lemma zu (f:E→*Q) (hf:Function.Surjective f)
    (hker:f.ker≤ Subgroup.center E) (hc:zk E≤ Subgroup.center E)
    (mu:zk E→*C₂) :
    ∃ t:qP Q,∀u v,t.val (z2 f hf u) (f v)=mu (qp u v):=by
  let a:=qh4 hc mu
  have hzRight (w:qj E):f.ker≤(a w).ker:=by
    intro x hx
    change mu (qp w x)=1
    rw[show qp w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hker hx) _)),map_one]
  have hzLeft:(z2 f hf).ker≤ a.ker:=by
    intro w hw
    have hz:w.val∈Subgroup.center E:=hker (show w.val∈f.ker from congrArg Subtype.val hw)
    apply MonoidHom.ext
    intro x
    change mu (qp w x)=1
    rw[show qp w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hz x).symm),map_one]
  obtain⟨t,ht⟩:=qbZ (z2 f hf) (qc0 f hf) f hf a hzLeft hzRight
  have hval (x y z:E):t (qc (f x) (f y)) (f z)=mu (qim x y z):=by
    rw[←qeF f hf,ht];rfl
  refine ⟨⟨t,?_⟩,ht⟩
  intro x y z
  obtain⟨x,rfl⟩:=hf x
  obtain⟨y,rfl⟩:=hf y
  obtain⟨z,rfl⟩:=hf z
  rw[hval,hval,hval,←map_inv,←map_mul]
  exact congrArg mu (Subtype.ext (qa4 (fun a b c=>hc (qim a b c).property) x y z))
private lemma qhR {t u:qP Q} (f:E→*Q) (hf:Function.Surjective f)
    (h:∀w x,t.val (z2 f hf w) (f x)=u.val (z2 f hf w) (f x)):t=u:=by
  apply Subtype.ext
  apply MonoidHom.ext
  intro w
  apply MonoidHom.ext
  intro x
  obtain⟨w,rfl⟩:=qc0 f hf w
  obtain⟨x,rfl⟩:=hf x
  exact h w x
noncomputable def characterDual (f:E→*Q) (hf:Function.Surjective f)
    (hker:f.ker≤ Subgroup.center E) (hc:zk E≤ Subgroup.center E) :
    (zk E→*C₂)→*qP Q where
  toFun mu:=(zu f hf hker hc mu).choose
  map_one':=by
    apply qhR f hf
    intro w x
    exact (zu f hf hker hc 1).choose_spec w x
  map_mul' a b:=by
    apply qhR f hf
    intro w x
    exact ((zu f hf hker hc (a*b)).choose_spec w x).trans (congrArg₂ (·*·)
      ((zu f hf hker hc a).choose_spec w x).symm
      ((zu f hf hker hc b).choose_spec w x).symm)
lemma qah (f:E→*Q) (hf:Function.Surjective f)
    (hker:f.ker≤ Subgroup.center E) (hc:zk E≤ Subgroup.center E)
    (mu:zk E→*C₂) (w:qj E) (x:E) :
    (characterDual f hf hker hc mu).val (z2 f hf w) (f x)=mu (qp w x):=
  (zu f hf hker hc mu).choose_spec _ _
lemma qbL (f:E→*Q) (hf:Function.Surjective f)
    (hker:f.ker≤ Subgroup.center E) (hc:zk E≤ Subgroup.center E) :
    Function.Injective (characterDual f hf hker hc):=by
  intro a b h
  let K:=a.eqLocus b
  let N:=K.map (zk E).subtype
  have hcent:N≤ Subgroup.center E:=by rintro _ ⟨w,_,rfl⟩;exact hc w.property
  let _:N.Normal:=⟨fun x hx y=>by simpa [Subgroup.mem_center_iff.mp (hcent hx) y] using hx⟩
  have hg:zk E≤ N:=qdq N (fun x y z=>by
    refine ⟨qim x y z,?_,rfl⟩
    change a (qp (qc x y) z)=b (qp (qc x y) z)
    rw[←qah f hf hker hc,←qah f hf hker hc,h])
  apply MonoidHom.ext
  intro w
  obtain⟨u,hu,he⟩:=hg w.property
  have huw:u=w:=Subtype.ext he
  exact huw▸(show a u=b u from hu)
lemma qdD [Finite Q] (f:E→*Q) (hf:Function.Surjective f)
    (hker:f.ker≤ Subgroup.center E) (hc:zk E≤ Subgroup.center E) :
    Nat.card (zk E→*C₂)≤ Nat.card (qP Q):=
  Nat.card_le_card_of_injective _ (qbL f hf hker hc)
end E1.J1
end
section
namespace E1.J1
private lemma qhC (x:C₂):x*x=1:=by
  change x.toAdd+x.toAdd=0
  exact (show ∀x:ZMod 2,x+x=0 by decide) _
instance jacobiDualModule (Q:Type*) [Group Q]:Module (ZMod 2) (Additive (qP Q)):=
  AddCommGroup.zmodModule (fun u=>by
    rw[two_nsmul]
    apply Subtype.ext
    apply MonoidHom.ext
    intro w
    apply MonoidHom.ext
    intro x
    apply qhC)
variable {E Q : Type*} [Group E] [Group Q]
lemma qaP [Finite E] [Finite Q]
    (f:E→*Q) (hf:Function.Surjective f) (hker:f.ker≤ Subgroup.center E)
    (hc:zk E≤ Subgroup.center E) {k:ℕ}
    (hs:∀ w:zk E,w*w=1) (hsize:Nat.card (zk E)=2^k) :
    k≤ Module.finrank (ZMod 2) (Additive (qP Q)):=by
  obtain⟨i⟩:=E1G.L1.ql hs hsize
  let dot (v:Fin k→ZMod 2):Multiplicative (Fin k→ZMod 2)→*C₂:={
    toFun:=fun x=>Multiplicative.ofAdd (∑j,v j*x.toAdd j)
    map_one':=by change (∑j,v j*0)=0;simp
    map_mul':=fun x y=>by
      change (∑j,v j*(x.toAdd j+y.toAdd j))=(∑j,v j*x.toAdd j)+(∑j,v j*y.toAdd j)
      simp[mul_add,Finset.sum_add_distrib] }
  let embed (v:Fin k→ZMod 2):zk E→*C₂:=(dot v).comp i.toMonoidHom
  have ev (v:Fin k→ZMod 2) (j:Fin k):embed v (i.symm (Multiplicative.ofAdd (Pi.single j 1))) =
      Multiplicative.ofAdd (v j):=by
    change (∑l:Fin k,v l*((i (i.symm (Multiplicative.ofAdd (Pi.single j 1)))).toAdd l))=_
    rw[i.apply_symm_apply]
    simp[Pi.single_apply,mul_ite]
    rfl
  have inj:Function.Injective embed:=by
    intro v w h
    funext j
    have h':=congrArg (fun g:zk E→*C₂=>g (i.symm (Multiplicative.ofAdd (Pi.single j 1)))) h
    exact (ev v j).symm.trans (h'.trans (ev w j))
  let _:Finite (zk E→*C₂):=Finite.of_injective (fun g:zk E→*C₂=>(g:zk E→C₂)) DFunLike.coe_injective
  have hcard:Nat.card (Fin k→ZMod 2)≤ Nat.card (qP Q):=(Nat.card_le_card_of_injective _ inj).trans (qdD f hf hker hc)
  let _:Fintype (Additive (qP Q)):=Fintype.ofFinite _
  have hd:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Additive (qP Q))
  rw[←Nat.card_eq_fintype_card,ZMod.card] at hd
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  rw[←hd]
  change 2^k≤ Nat.card (qP Q)
  simpa only [Nat.card_fun,Nat.card_zmod,Nat.card_fin] using hcard
end E1.J1
end
section
namespace E1.Si
open E1.J1 E1.C1 E1.C1.S1
open E1G.L1
open scoped commutatorElement
variable {G Q : Type*} [Group G] [Group Q]
private def sq (D:Subgroup G):Subgroup G:=
  Subgroup.closure (Set.range (fun x:D=>x.val*x.val))
private lemma qjI (D:Subgroup G) (f:G→*Q):(sq D).map f=sq (D.map f):=by
  rw[sq,MonoidHom.map_closure,sq]
  apply congrArg Subgroup.closure
  ext x
  constructor
  · rintro⟨_,⟨v,rfl⟩,rfl⟩
    exact⟨⟨f v.val,⟨v.val,v.property,rfl⟩⟩,(f.map_mul ..).symm⟩
  · rintro⟨v,rfl⟩
    obtain⟨y,hy,he⟩:=v.property
    exact⟨y*y,⟨⟨y,hy⟩,rfl⟩,by rw[map_mul,he]⟩
private lemma qjM (D:Subgroup G):(sC D).map D.subtype=sq D:=by
  rw[sC,MonoidHom.map_closure,sq,←Set.range_comp]
  rfl
private lemma qgk {x z y:G} (hz:z∈Subgroup.center G):⁅x*z,y⁆=⁅x,y⁆:=by
  rw[commutatorElement_mul_left_eq_conj_mul,commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _).symm]
  simp
private lemma qiH {x z y:G} (hz:z∈Subgroup.center G):⁅x,y*z⁆=⁅x,y⁆:=by
  rw[commutatorElement_mul_right_eq_mul_conj,commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _)]
  simp
private lemma qht (H N:Subgroup G) [N.Normal] (hz:N≤ Subgroup.center G) :
    ⁅H⊔N,H⊔N⁆=⁅H,H⁆:=by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) (Subgroup.commutator_mono le_sup_left le_sup_left)
  intro x hx y hy
  obtain⟨u,hu,v,hv,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hx
  obtain⟨c,hc,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hy
  rw[qgk (hz hv),qiH (hz hb)]
  exact Subgroup.commutator_mem_commutator hu hc
private lemma qhA (H N:Subgroup G) [N.Normal] (hz:N≤ Subgroup.center G)
    (htwo:∀v∈N,v*v=1) (hD:commutator G≤⁅H,H⁆⊔N)
    (hgen:commutator G≤⁅H,H⁆⊔(⁅commutator G,⊤⁆⊔sq (commutator G))) :
    commutator G≤⁅H,H⁆:=by
  let L:=H⊔N
  letI:L.Normal:=Subgroup.Normal.of_commutator_le G
    (hD.trans (sup_le_sup_right H.commutator_le_self N))
  letI:(⁅H,H⁆:Subgroup G).Normal:=(qht H N hz)▸(inferInstance:(⁅L,L⁆:Subgroup G).Normal)
  have hthird:⁅commutator G,(⊤:Subgroup G)⁆≤⁅H,H⁆:=by
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    obtain⟨u,hu,v,hv,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp (hD hx)
    rw[qgk (hz hv)]
    exact Subgroup.commutator_top_right_le_iff.mpr inferInstance
      (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top y))
  have hsquare:sq (commutator G)≤⁅H,H⁆:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    obtain⟨u,hu,v,hv,he⟩:=Subgroup.mem_sup_of_normal_right.mp (hD x.property)
    change x.val*x.val∈⁅H,H⁆
    rw[←he,←pow_two,(show Commute u v from Subgroup.mem_center_iff.mp (hz hv) _).mul_pow,
      pow_two v,htwo v hv,mul_one]
    exact Subgroup.pow_mem _ hu _
  exact hgen.trans (sup_le le_rfl (sup_le hthird hsquare))
private lemma qic {G:Type*} [Group G] [Finite G] {m:ℕ}
    (hc:Nat.card G=2^m) (H:Subgroup G)
    (hgen:commutator G≤⁅H,H⁆⊔(⁅commutator G,⊤⁆⊔sq (commutator G))) :
    ⁅H,H⁆=commutator G:=by
  induction m generalizing G with
  | zero=>
    let _:=(Nat.card_eq_one_iff_unique.mp (show Nat.card G=1 from hc)).1
    exact Subsingleton.elim _ _
  | succ m ih=>
    obtain⟨j,hj,hcZ⟩:=IsPGroup.card_center_eq_prime_pow hc (Nat.succ_pos m)
    obtain⟨t,ht⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center G) 2
      (hcZ▸dvd_pow_self _ (Nat.ne_of_gt hj))
    let u:G:=t.val
    have hz:u∈Subgroup.center G:=t.property
    have ho:orderOf u=2:=(Subgroup.orderOf_coe t).trans ht
    let N:=Subgroup.zpowers u
    let _:N.Normal:=⟨fun n hn g=>by
      have h:=Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
      rwa [h,mul_inv_cancel_right]⟩
    let q:=QuotientGroup.mk' N
    have top:(⊤:Subgroup G).map q=⊤:=by
      rw[←MonoidHom.range_eq_map,MonoidHom.range_eq_top];exact QuotientGroup.mk'_surjective _
    have der:(commutator G).map q=commutator (G⧸N):=by
      rw[commutator_def,Subgroup.map_commutator,top];rfl
    have lift:=Subgroup.map_mono (f:=q) hgen
    simp only[Subgroup.map_sup,Subgroup.map_commutator,qjI,der,top] at lift
    have hquot:Nat.card (G⧸N)=2^m:=by
      have h:=N.card_mul_index
      rw[Subgroup.index_eq_card,show Nat.card N=2 from (Nat.card_zpowers u).trans ho,
        hc,pow_succ'] at h
      omega
    have eq:=ih hquot (H.map q) lift
    have le:(commutator G).map q≤(⁅H,H⁆:Subgroup G).map q:=by rw[der,Subgroup.map_commutator,eq]
    have hD:=Subgroup.map_le_iff_le_comap.mp le
    rw[Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at hD
    apply le_antisymm (Subgroup.commutator_mono le_top le_top)
    refine qhA H N (Subgroup.zpowers_le.mpr hz) ?_ hD hgen
    intro v hv
    let a:N:=⟨v,hv⟩
    have hcard:Nat.card N=2:=(Nat.card_zpowers u).trans ho
    have hh:=pow_card_eq_one' (x:=a)
    rw[hcard,pow_two] at hh
    exact congrArg (fun w:N=>w.val) hh
lemma qd2 {G:Type*} [Group G] [Finite G] (hG:IsPGroup 2 G)
    (H:Subgroup G) (hgen:commutator G≤(commutator H).map H.subtype⊔
      (zk G⊔(sC (commutator G)).map (commutator G).subtype)) :
    (commutator H).map H.subtype=commutator G:=by
  obtain⟨m,hm⟩:=hG.exists_card_eq
  rw[Subgroup.map_subtype_commutator,qjM] at *
  exact qic hm H hgen
end E1.Si
end
section
namespace E1.Si
open E1.J1
lemma qe1 {G:Type*} [Group G] (H:Subgroup G)
    (hh:(commutator H).map H.subtype=commutator G) :
    (zk H).map H.subtype=zk G:=by
  rw[Subgroup.map_subtype_commutator] at hh
  letI:H.Normal:=Subgroup.Normal.of_commutator_le G (hh▸H.commutator_le_self)
  let K:Subgroup G:=⁅⁅H,H⁆,H⁆
  change ((⊤:Subgroup H).lowerCentralSeries 2).map H.subtype=_
  rw[Subgroup.map_lowerCentralSeries,←MonoidHom.range_eq_map,H.range_subtype]
  change K=⁅commutator G,⊤⁆
  refine le_antisymm (Subgroup.commutator_mono hh.le le_top) ?_
  let q:=QuotientGroup.mk' K
  let U:=H.map q
  have qt:(⊤:Subgroup G).map q=⊤:=by
    rw[←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  have nil:⁅⁅U,U⁆,U⁆=⊥:=by
    change ⁅⁅H.map q,H.map q⁆,H.map q⁆=⊥
    rw[←Subgroup.map_commutator,←Subgroup.map_commutator]
    apply (Subgroup.map_eq_bot_iff _).mpr
    exact (QuotientGroup.ker_mk' K).ge
  have der:commutator (G⧸K)=⁅U,U⁆:=by
    have h:=congrArg (Subgroup.map q) hh
    rwa [commutator_def,Subgroup.map_commutator,Subgroup.map_commutator,qt,eq_comm] at h
  have left:⁅U,⊤⁆≤⁅U,U⁆:=(Subgroup.commutator_mono le_top le_rfl :
    ⁅U,⊤⁆≤ commutator (G⧸K)).trans der.le
  have right:⁅⊤,U⁆≤⁅U,U⁆:=(Subgroup.commutator_comm ..).le.trans left
  have z:⁅⁅U,U⁆,(⊤:Subgroup (G⧸K))⁆=⊥:=Subgroup.commutator_commutator_eq_bot_of_rotate
    (eq_bot_iff.mpr ((Subgroup.commutator_mono left le_rfl).trans nil.le))
    (eq_bot_iff.mpr ((Subgroup.commutator_mono right le_rfl).trans nil.le))
  apply (show ⁅commutator G,⊤⁆≤ q.ker→⁅commutator G,⊤⁆≤ K from fun h=>h.trans (QuotientGroup.ker_mk' K).le)
  apply (Subgroup.map_eq_bot_iff _).mp
  rw[←hh,Subgroup.map_commutator,Subgroup.map_commutator,qt]
  exact z
end E1.Si
end
section
namespace O1.M1
variable {d h k : ℕ}
abbrev zY (d h:ℕ):=Fin h→V d
noncomputable def wX (A:V d→ₗ[K] Module.Dual K (V d)) (x:zY d h):Submodule K (Module.Dual K (V d)):=
  Submodule.span K (Set.range (fun i=>A (x i)))
lemma qa1 (d h:ℕ):Nat.card (zY d h)=2^(d*h):=by
  simp only[zY,V,Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul]
private lemma qd7 (A:V d→ₗ[K] Module.Dual K (V d)) (x:zY d h) :
    Module.finrank K (Submodule.span K (Set.range (fun i=>A.rangeRestrict (x i))))=Module.finrank K (wX A x):=by
  let T:=Submodule.span K (Set.range (fun i=>A.rangeRestrict (x i)))
  have eq:T.map A.range.subtype=wX A x:=by
    simp only[T,Submodule.map_span,←Set.range_comp]
    rfl
  exact (Submodule.equivMapOfInjective A.range.subtype A.range.subtype_injective T).finrank_eq.trans (congrArg (fun S:Submodule K (Module.Dual K (V d))=>Module.finrank K S) eq)
lemma qh2 (A:V d→ₗ[K] Module.Dual K (V d)) (h k:ℕ) :
    let r:=Module.finrank K A.range
    Nat.card {x:zY d h // Module.finrank K (wX A x)≤ k}≤
      2^(k*(r+h)+(Module.finrank K A.ker)*h):=by
  classical
  let R:=A.range
  let X:={x:zY d h // Module.finrank K (wX A x)≤ k}
  let C:=(V k→ₗ[K] R)×zY k h×(Fin h→A.ker)
  let lift:R→V d:=Function.surjInv A.surjective_rangeRestrict
  have liftOk (w:R):A (lift w)=w.val:=congrArg Subtype.val (Function.rightInverse_surjInv A.surjective_rangeRestrict w)
  have fac (x:X):∃p:C,∀i,x.val i=lift (p.1 (p.2.1 i))+(p.2.2 i).val:=by
    let T:=Submodule.span K (Set.range (fun i=>A.rangeRestrict (x.val i)))
    have dim:Module.finrank K T≤ Module.finrank K (V k):=by
      rw[Module.finrank_fin_fun];exact (qd7 A x.val).le.trans x.property
    obtain⟨f,hf⟩:=finrank_le_iff_exists_linearMap.mp dim
    obtain⟨g,hg⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let xi (i:Fin h):T:=⟨A.rangeRestrict (x.val i),Submodule.subset_span ⟨i,rfl⟩⟩
    have ok (i):T.subtype (g (f (xi i)))=A.rangeRestrict (x.val i):=congrArg Subtype.val (DFunLike.congr_fun hg (xi i))
    let z (i):A.ker:=⟨x.val i-lift (A.rangeRestrict (x.val i)),by rw[LinearMap.mem_ker,map_sub,liftOk,sub_eq_zero];rfl⟩
    exact⟨(T.subtype.comp g,fun i=>f (xi i),z),fun i=>by simp only[LinearMap.comp_apply,ok,z];abel⟩
  choose c hc using fac
  have inj:Function.Injective c:=by
    intro x y e
    exact Subtype.ext (funext fun i=>(hc x i).trans ((congrArg (fun p:C=>lift (p.1 (p.2.1 i))+(p.2.2 i).val) e).trans (hc y i).symm))
  letI:Finite (Module.Dual K (V d)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:Finite (V k→ₗ[K] R):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have bd:=Nat.card_le_card_of_injective c inj
  have cover:Nat.card C=2^(k*(Module.finrank K R+h)+Module.finrank K A.ker*h):=by
    simp only[C,Nat.card_prod,qa1,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=A.ker),Module.natCard_eq_pow_finrank (K:=K) (V:=V k→ₗ[K] R),Nat.card_zmod,
      Module.finrank_linearMap,Module.finrank_fin_fun,←pow_mul,←pow_add]
    congr 1;ring
  exact bd.trans cover.le
lemma qiB (A:V d→ₗ[K] Module.Dual K (V d)) (x:zY d h) (high:k≤ Module.finrank K (wX A x)) :
    Nat.card {y:zY d h // ∀i j,A (x i) (y j)=0}≤2^((d-k)*h):=by
  classical
  let T:=wX A x
  let C:=T.dualCoannihilator
  let X:={y:zY d h // ∀i j,A (x i) (y j)=0}
  let into (y:X) (j:Fin h):C:=⟨y.val j,by
    rw[Submodule.mem_dualCoannihilator]
    intro l hl
    let g:=Module.Dual.eval K (V d) (y.val j)
    have le:T≤ g.ker:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact y.property i j)
    exact le hl⟩
  have inj:Function.Injective into:=fun x y e=>Subtype.ext (funext (fun j=>congrArg Subtype.val (congrFun e j)))
  have cap:=Subspace.finrank_add_finrank_dualCoannihilator_eq T
  rw[Module.finrank_fin_fun] at cap
  change Module.finrank K T+Module.finrank K C=d at cap
  change k≤ Module.finrank K T at high
  have bd:=Nat.card_le_card_of_injective into inj
  rw[Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=C),Nat.card_zmod,←pow_mul] at bd
  exact bd.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h (by omega)))
end O1.M1
end
section
namespace O1.M1
open scoped BigOperators
abbrev w4 (d k:ℕ):=zY d (2*k)×zY d (2*k)
def qbm {d k:ℕ} (A:V d→ₗ[K] Module.Dual K (V d)) (z:w4 d k):Prop:=∀i j,A (z.1 i) (z.2 j)=0
private lemma qh9 {X I:Type} [Finite X] [Fintype I] (p:I→X→Prop) :
    Nat.card {x:X // ∃i,p i x}≤∑i:I,Nat.card {x:X // p i x}:=by
  classical
  choose f hf using fun x:{x:X // ∃i,p i x}=>x.property
  let g (x:{x:X // ∃i,p i x}):(i:I)×{x:X // p i x}:=⟨f x,x.val,hf x⟩
  have inj:Function.Injective g:=fun x y e=>Subtype.ext (congrArg (fun z:(i:I)×{x:X // p i x}=>z.2.val) e)
  exact (Nat.card_le_card_of_injective g inj).trans_eq Nat.card_sigma
lemma qeK {d k:ℕ} (A:V d→ₗ[K] Module.Dual K (V d))
    (big:4*k≤ Module.finrank K A.range) :
    Nat.card {z:w4 d k // qbm A z}*2^(2*k*k)≤2*Nat.card (w4 d k):=by
  classical
  let h:=2*k
  let r:=Module.finrank K A.range
  let n:=Module.finrank K A.ker
  have size:r+n=d:=(LinearMap.finrank_range_add_finrank_ker A).trans (Module.finrank_fin_fun K)
  let low (x:zY d h):=Module.finrank K (wX A x)≤ k
  let L:={x:zY d h // low x}
  let H:={x:zY d h // ¬low x}
  let Z:={z:w4 d k // qbm A z}
  let Y (x:H):={y:zY d h // ∀i j,A (x.val i) (y j)=0}
  let C:=(L×zY d h)⊕((x:H)×Y x)
  let enc (z:Z):C:=if m:low z.val.1 then .inl (⟨z.val.1,m⟩,z.val.2)
    else .inr ⟨⟨z.val.1,m⟩,⟨z.val.2,z.property⟩⟩
  let dec:C→w4 d k:=Sum.elim (fun x=>(x.1.val,x.2)) (fun x=>(x.1.val,x.2.val))
  have left (z:Z):dec (enc z)=z.val:=by by_cases m:low z.val.1 <;> simp[enc,dec,m]
  have cut:=Nat.card_le_card_of_injective enc (fun x y e=>Subtype.ext ((left x).symm.trans ((congrArg dec e).trans (left y))))
  have hlow:Nat.card L≤2^(k*(r+h)+n*h):=qh2 A h k
  letI:=Fintype.ofFinite H
  have hi:Nat.card ((x:H)×Y x)≤2^(d*h)*2^((d-k)*h):=by
    rw[Nat.card_sigma]
    calc _≤∑_x:H,2^((d-k)*h):=Finset.sum_le_sum (fun x _=>qiB A x.val (by have:=x.property;unfold low at this;omega))
         _=Nat.card H*2^((d-k)*h):=by simp[←Nat.card_eq_fintype_card]
         _≤_:=Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective (fun x:H=>x.val) Subtype.val_injective).trans_eq (qa1 d h))
  change Nat.card Z*_≤_
  apply (Nat.mul_le_mul_right _ cut).trans
  change (Nat.card ((L×zY d h)⊕((x:H)×Y x)))*_≤_
  rw[Nat.card_sum,Nat.card_prod,qa1,Nat.add_mul]
  change _≤2*(Nat.card (zY d h×zY d h))
  rw[Nat.card_prod,qa1]
  conv_rhs=>rw[two_mul]
  apply Nat.add_le_add
  · grw[hlow]
    rw[←pow_add,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change 4*k≤ r at big
    dsimp[h];nlinarith only [Nat.mul_le_mul_right k big,congrArg (·*(2*k)) size]
  · grw[hi]
    rw[←pow_add,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have kLe:k≤ d:=by change 4*k≤ r at big;omega
    have e:=Nat.sub_add_cancel kLe
    dsimp[h];nlinarith only [congrArg (·*(2*k)) e]
lemma qb3 {d k b:ℕ} {I:Type} [Fintype I]
    (A:I→V d→ₗ[K] Module.Dual K (V d)) (hI:Nat.card I≤2^b) (budget:b+1<2*k*k) :
    ∃z:w4 d k,∀i,4*k≤ Module.finrank K (A i).range→¬qbm (A i) z:=by
  classical
  let H:={i:I // 4*k≤ Module.finrank K (A i).range}
  let X:=w4 d k
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>qeK (A (i:H).val) i.property)
  rw[←Finset.sum_mul] at sum
  simp only[Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at sum
  by_contra! fail
  have hit (x:X):∃i:H,qbm (A i.val) x:=by obtain⟨i,hi,h⟩:=fail x;exact⟨⟨i,hi⟩,h⟩
  have card:=qh9 (X:=X) (fun i:H=>qbm (k:=k) (A i.val))
  have all:Nat.card X≤ Nat.card {x:X // ∃i:H,qbm (A i.val) x}:=
    Nat.card_le_card_of_injective (fun x:X=>⟨x,hit x⟩) (fun _ _ e=>congrArg Subtype.val e)
  have lim:=(Nat.mul_le_mul_right _ (all.trans card)).trans sum
  change Nat.card X*2^(2*k*k)≤ Nat.card H*(2*Nat.card X) at lim
  have hc:Nat.card H≤2^b:=(Nat.card_le_card_of_injective (fun x:H=>x.val) Subtype.val_injective).trans hI
  have avoid:2^b*2<2^(2*k*k):=by rw[←pow_succ];exact Nat.pow_lt_pow_right (by decide) budget
  have:=Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ hc).trans_lt avoid) (Nat.card_pos (α:=X))
  nlinarith only [lim,this]
end O1.M1
end
section
namespace O1.M1
open B1
abbrev vl (d b:ℕ):=V d→ₗ[K] V d→ₗ[K] V b
def qz (d b σ:ℕ):={β:vl d b //
    (∀x,β x x=0)∧valuesOn β ⊤=⊤∧(∃S,valuesOn β S=⊤∧Module.finrank K S=σ)∧
    ∀S,valuesOn β S=⊤→σ≤ Module.finrank K S}
def push {U W Z:Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (f:W→ₗ[K] Z) (β:U→ₗ[K] U→ₗ[K] W):U→ₗ[K] U→ₗ[K] Z where
  toFun x:=f.comp (β x)
  map_add' x y:=LinearMap.ext (fun z=>by change f (β (x+y) z)=_;rw[map_add,LinearMap.add_apply,map_add];rfl)
  map_smul' c x:=LinearMap.ext (fun z=>by change f (β (c•x) z)=_;rw[map_smul,LinearMap.smul_apply,map_smul];rfl)
lemma qfu {U W Z:Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (f:W→ₗ[K] Z) (β:U→ₗ[K] U→ₗ[K] W) (S:Submodule K U) :
    valuesOn (push f β) S=(valuesOn β S).map f:=by
  simp only[valuesOn,Submodule.map_span,←Set.range_comp];rfl
lemma qfq {U W:Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (β:U→ₗ[K] U→ₗ[K] W) {S T:Submodule K U} (h:S≤ T):valuesOn β S≤ valuesOn β T:=by
  apply Submodule.span_mono
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact⟨(⟨x.val,h x.property⟩,⟨y.val,h y.property⟩),rfl⟩
lemma qf0 {d b σ:ℕ} (β:qz d b σ) (S:Submodule K (V d)) :
    σ≤ Module.finrank K S+Module.finrank K (valuesOn β.val S).dualAnnihilator+1:=by
  classical
  let T:=valuesOn β.val S
  let q:=T.mkQ
  let A:=push q β.val
  have ha (x):A x x=0:=by change q (β.val x x)=0;rw[β.property.1,map_zero]
  have full:valuesOn A ⊤=⊤:=by
    rw[qfu,β.property.2.1,Submodule.map_top,LinearMap.range_eq_top]
    exact T.mkQ_surjective
  letI:Finite (V b⧸T):=Finite.of_surjective _ T.mkQ_surjective
  obtain⟨U,hu,dim⟩:=z6 A ha full
  let P:=valuesOn β.val (S⊔U)
  have whole:P=⊤:=by
    have incl:T≤ P:=qfq _ le_sup_left
    have un:(valuesOn β.val U).map q=⊤:=(qfu q β.val U).symm.trans hu
    have im:P.map q=⊤:=top_unique (un.ge.trans (Submodule.map_mono (qfq _ le_sup_right)))
    have pre:=congrArg (Submodule.comap q) im
    rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr incl,Submodule.comap_top] at pre
  have min:=β.property.2.2.2 _ whole
  have plus:=Submodule.finrank_sup_add_finrank_inf_eq S U
  have quo:Module.finrank K (V b⧸T)=Module.finrank K T.dualAnnihilator:=(Subspace.quotEquivAnnihilator T).finrank_eq
  change Module.finrank K U≤ Module.finrank K (V b⧸T)+1 at dim
  rw[quo] at dim
  change σ≤ Module.finrank K S+Module.finrank K T.dualAnnihilator+1
  omega
lemma zU {d b σ k:ℕ} (β:qz d b σ)
    (budget:b+1<2*k*k) :
    ∃ T:Submodule K (Module.Dual K (V b)),
      σ≤4*k+Module.finrank K T+1∧∀f∈T,Module.finrank K (push f β.val).range<4*k:=by
  classical
  letI:Finite (Module.Dual K (V b)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:=Fintype.ofFinite (Module.Dual K (V b))
  have card:Nat.card (Module.Dual K (V b))=2^b:=by rw[Module.natCard_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,Module.finrank_fin_fun,Nat.card_zmod]
  obtain⟨z,hz⟩:=qb3 (d:=d) (fun f:Module.Dual K (V b)=>push f β.val) card.le budget
  let S₁:=Submodule.span K (Set.range z.1)
  let S₂:=Submodule.span K (Set.range z.2)
  let S:=S₁⊔S₂
  let T:=valuesOn β.val S
  have h₁:Module.finrank K S₁≤2*k:=(finrank_range_le_card _).trans_eq (Fintype.card_fin _)
  have h₂:Module.finrank K S₂≤2*k:=(finrank_range_le_card _).trans_eq (Fintype.card_fin _)
  have hS:Module.finrank K S≤4*k:=by have h:=Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂;change Module.finrank K (S₁⊔S₂:Submodule K (V d))≤4*k;omega
  have complete:=qf0 β S
  change σ≤ Module.finrank K S+Module.finrank K T.dualAnnihilator+1 at complete
  refine ⟨T.dualAnnihilator,by change σ≤4*k+Module.finrank K T.dualAnnihilator+1;omega,fun f hf=>?_⟩
  by_contra! big
  apply hz f big
  intro i j
  change f (β.val (z.1 i) (z.2 j))=0
  apply (T.mem_dualAnnihilator f).mp hf
  exact Submodule.subset_span ⟨(⟨z.1 i,(show S₁≤ S from le_sup_left) (Submodule.subset_span ⟨i,rfl⟩)⟩,
    ⟨z.2 j,(show S₂≤ S from le_sup_right) (Submodule.subset_span ⟨j,rfl⟩)⟩),rfl⟩
end O1.M1
end
section
namespace E1.Si
open E1.J1 E1G.L1
open scoped commutatorElement
def qe (G:Type*) [Group G]:Subgroup G:=
  zk G⊔(sC (commutator G)).map (commutator G).subtype
variable {G J : Type*} [Group G] [Group J]
lemma zI (G:Type*) [Group G]:qe G≤ commutator G:=by
  refine sup_le ?_ ?_
  · exact Subgroup.commutator_le_left (commutator G) ⊤
  · rintro _ ⟨w,_,rfl⟩;exact w.property
lemma wt (f:G→*J) (h₂:(commutator G).map f=commutator J)
    (h₃:(zk G).map f=zk J):(qe G).map f=qe J:=by
  let a:=(f.comp (commutator G).subtype).codRestrict (commutator J) (fun w=>h₂▸
    (show f w.val∈(commutator G).map f from ⟨w.val,w.property,rfl⟩))
  have onto:Function.Surjective a:=by
    intro w
    obtain⟨v,hv,he⟩:=h₂.ge w.property
    exact⟨⟨v,hv⟩,Subtype.ext he⟩
  rw[qe,qe,Subgroup.map_sup,h₃,Subgroup.map_map,←K1.qn a onto,Subgroup.map_map]
  rfl
lemma qaK (f:G→*J) (hf:Function.Surjective f) :
    (qe G).map f=qe J:=
  wt f (zr f hf 1) (zr f hf 2)
instance (G:Type*) [Group G]:(qe G).Characteristic:=
  Subgroup.characteristic_iff_map_le.mpr fun e=>(qaK e.toMonoidHom e.surjective).le
lemma qby (H:Subgroup G) (hh:(commutator H).map H.subtype=commutator G) :
    (qe H).map H.subtype=qe G:=
  wt _ hh (qe1 H hh)
lemma wW (G:Type*) [Group G] :
    let Q:=G⧸qe G
    qj Q≤ Subgroup.center Q∧∀w:qj Q,w*w=1:=by
  let q:=QuotientGroup.mk' (qe G)
  have sq:=QuotientGroup.mk'_surjective (qe G)
  have van:(qe G).map q=⊥:=(Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge
  rw[qaK q sq] at van
  refine ⟨?_,?_⟩
  · intro w hw
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (van▸
      ((show zk _≤ qe (G⧸qe G) from le_sup_left) (show ⁅w,x⁆∈zk (G⧸qe G) from Subgroup.commutator_mem_commutator hw (Subgroup.mem_top x)) :
        ⁅w,x⁆∈qe (G⧸qe G))))).symm
  · intro w
    apply Subtype.ext
    apply Subgroup.mem_bot.mp
    rw[←van]
    apply (show (sC (qj (G⧸qe G))).map (qj _).subtype≤ qe _ from le_sup_right)
    exact⟨w*w,Subgroup.subset_closure ⟨w,rfl⟩,rfl⟩
end E1.Si
end
section
namespace K1
open scoped commutatorElement
lemma qfL {E F:Type*} [Group E] [Group F] [Finite E] [Finite F] {d:ℕ}
    (T:Subgroup (E×F)) (x:Fin d→E×F)
    (genE:adjoin (T.map (MonoidHom.fst E F)) (fun i=>(x i).1)=⊤)
    (genF:adjoin (T.map (MonoidHom.snd E F)) (fun i=>(x i).2)=⊤)
    (ce:Nat.card (adjoin T x)≤ Nat.card E) (cf:Nat.card (adjoin T x)≤ Nat.card F) :
    Nonempty (E≃*F):=by
  let S:=adjoin T x
  let a:=(MonoidHom.fst E F).comp S.subtype
  let b:=(MonoidHom.snd E F).comp S.subtype
  have sa:Function.Surjective a:=by
    intro y
    change y∈a.range
    rw[MonoidHom.range_comp,Subgroup.range_subtype,qdY]
    exact genE▸(show y∈(⊤:Subgroup E) from trivial)
  have sb:Function.Surjective b:=by
    intro y
    change y∈b.range
    rw[MonoidHom.range_comp,Subgroup.range_subtype,qdY]
    exact genF▸(show y∈(⊤:Subgroup F) from trivial)
  exact⟨(MulEquiv.ofBijective a (sa.bijective_of_nat_card_le ce)).symm.trans
    (MulEquiv.ofBijective b (sb.bijective_of_nat_card_le cf))⟩
end K1
end
section
namespace K1
open scoped commutatorElement
lemma v8 {G:Type*} [Group G] [Finite G] {d:ℕ} (T:Subgroup G)
    (x:Fin d→G) (ord:Fin d→ℕ) (ho:∀ i,0< ord i) (hn:∀ i,x i∈Subgroup.normalizer T)
    (hs:∀ i,x i^ord i∈T) (hc:∀ i j,⁅x i,x j⁆∈T) :
    Nat.card (adjoin T x)≤(∏ i,ord i)*Nat.card T:=by
  let N:=Subgroup.normalizer (T:Set G)
  let U:=T.subgroupOf N
  let y (i:Fin d):N:=⟨x i,hn i⟩
  have su (i:Fin d):y i^ord i∈U:=hs i
  have cu (i j:Fin d):⁅y i,y j⁆∈U:=hc i j
  have count:=qek U y ord ho su cu
  have lower:U.map N.subtype=T:=Subgroup.map_subgroupOf_eq_of_le T.le_normalizer
  have map_eq:(adjoin U y).map N.subtype=adjoin T x:=(qdY ..).trans (by rw[lower];rfl)
  calc
    _=Nat.card (adjoin U y):=map_eq▸Subgroup.card_map_of_injective N.subtype_injective
    _≤(∏ i,ord i)*Nat.card U:=count
    _=_:=congrArg ((∏ i,ord i)*·) (Nat.card_congr (Subgroup.subgroupOfEquivOfLe T.le_normalizer).toEquiv)
end K1
end
section
namespace E1.Si
open K1
open scoped commutatorElement
abbrev zi (n t:ℕ):=(Fin n×Fin t)⊕vn n
structure ExtensionMark (H E:Type*) [Group H] [Group E] (n:ℕ) where
  incl:H→*E
  x:Fin n→E
  generate:adjoin incl.range x=⊤
def wn {H E:Type*} [Group H] [Group E] {n t:ℕ} (m:ExtensionMark H E n)
    (base:Fin t→H) (ord:Fin n→ℕ) (power:Fin n→H) (comm:zi n t→H):Prop:=
  (∀i,m.x i^ord i=m.incl (power i))∧
  (∀i j,⁅m.x i,m.incl (base j)⁆=m.incl (comm (.inl (i,j))))∧
  (∀z:vn n,⁅m.x z.1,m.x (qbO z)⁆=m.incl (comm (.inr z)))
lemma vx {H E J:Type*} [Group H] [Group E] [Group J]
    [Finite H] [Finite E] [Finite J] {n t:ℕ} (m:ExtensionMark H E n) (m':ExtensionMark H J n)
    (base:Fin t→H) (hbase:Subgroup.closure (Set.range base)=⊤)
    (ord:Fin n→ℕ) (ho:∀i,0< ord i) (power:Fin n→H) (comm:zi n t→H)
    (he:wn m base ord power comm) (hj:wn m' base ord power comm)
    (ce:(∏i,ord i)*Nat.card H≤ Nat.card E) (cj:(∏i,ord i)*Nat.card H≤ Nat.card J) :
    Nonempty (E≃*J):=by
  let f:=m.incl.prod m'.incl
  let T:=f.range
  let x (i:Fin n):=(m.x i,m'.x i)
  have tgen:Subgroup.closure (Set.range (f ∘ base))=T:=by
    rw[Set.range_comp,←MonoidHom.map_closure,hbase,←f.range_eq_map]
  have normal (i:Fin n):x i∈Subgroup.normalizer T:=by
    let c:=(MulAut.conj (x i)).toMonoidHom
    have le:T.map c≤ T:=by
      calc
        T.map c=Subgroup.closure (c '' Set.range (f ∘ base)):=by rw[←MonoidHom.map_closure,tgen]
        _≤ T:=?_
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      change x i*f (base j)*(x i)⁻¹∈T
      have eq:x i*f (base j)*(x i)⁻¹=⁅x i,f (base j)⁆*f (base j):=by rw[commutatorElement_def];group
      rw[eq]
      exact T.mul_mem ⟨comm (.inl (i,j)),Prod.ext (he.2.1 i j).symm (hj.2.1 i j).symm⟩ ⟨base j,rfl⟩
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge le
      (Subgroup.card_map_of_injective (MulAut.conj (x i)).injective).ge)
  have pw (i:Fin n):x i^ord i∈T:=⟨power i,Prod.ext (he.1 i).symm (hj.1 i).symm⟩
  have half (z:vn n):⁅x z.1,x (qbO z)⁆∈T:=
    ⟨comm (.inr z),Prod.ext (he.2.2 z).symm (hj.2.2 z).symm⟩
  have cross (i j:Fin n):⁅x i,x j⁆∈T:=by
    rcases lt_trichotomy i j with h|rfl|h
    · rw[←commutatorElement_inv];exact T.inv_mem (half ⟨j,⟨i.val,h⟩⟩)
    · simpa using T.one_mem
    · exact half ⟨i,⟨j.val,h⟩⟩
  have bound:=(v8 T x ord ho normal pw cross).trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective))
  apply qfL T x _ _ (bound.trans ce) (bound.trans cj)
  · change adjoin (f.range.map _) m.x=⊤
    rw[←MonoidHom.range_comp];exact m.generate
  · change adjoin (f.range.map _) m'.x=⊤
    rw[←MonoidHom.range_comp];exact m'.generate
lemma qgz (n t:ℕ):Nat.card (zi n t)=n*t+n*(n-1)/2:=by
  rw[zi,Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  congr 1
  rw[vn,Nat.card_sigma]
  simp only[Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) n).trans (Finset.sum_range_id n)
end E1.Si
end
section
namespace E1.Si
open K1
private lemma qg1 {H V:Type*} [Group H] [Group V] [Finite H] (π:H→*V) (v:V) :
    Nat.card {w:H // π w=v}≤ Nat.card π.ker:=by
  classical
  by_cases h:Nonempty {w:H // π w=v}
  · let z:=h.some
    let T (w:{w:H // π w=v}):π.ker:=⟨w.val*z.val⁻¹,by
      change π (_*_)=1;rw[map_mul,map_inv,w.property,z.property,mul_inv_cancel]⟩
    exact Nat.card_le_card_of_injective T (fun a b e=>Subtype.ext (mul_right_cancel (congrArg (fun k:π.ker=>k.val) e)))
  · let _:IsEmpty {w:H // π w=v}:=not_nonempty_iff.mp h
    simp
lemma wB {I H V:Type} [Group H] [Finite H] [Group V] {n t:ℕ}
    (E:I→Type) [∀i,Group (E i)] [∀i,Finite (E i)] (mark:∀i,ExtensionMark H (E i) n)
    (base:Fin t→H) (hbase:Subgroup.closure (Set.range base)=⊤)
    (ord:Fin n→ℕ) (ho:∀i,0< ord i) (π:H→*V) (pattern:zi n t→V)
    (w:I→Fin n→H) (c:I→zi n t→H) (hc:∀i z,π (c i z)=pattern z)
    (fits:∀i,wn (mark i) base ord (w i) (c i))
    (size:∀i,(∏j,ord j)*Nat.card H≤ Nat.card (E i))
    (sep:∀i j,Nonempty (E i≃*E j)→i=j) :
    Nat.card I≤ Nat.card H^n*Nat.card π.ker^(n*t+n*(n-1)/2):=by
  classical
  let C (z:zi n t):={v:H // π v=pattern z}
  let enc (i:I):(Fin n→H)×((z:zi n t)→C z):=
    (w i,fun z=>⟨c i z,hc i z⟩)
  have hi:Function.Injective enc:=by
    intro i j h
    have e₁:w i=w j:=congrArg Prod.fst h
    have e₂:c i=c j:=funext (fun z=>congrArg (fun a:(Fin n→H)×((z:zi n t)→C z)=>(a.2 z).val) h)
    apply sep i j
    exact vx (mark i) (mark j) base hbase ord ho (w i) (c i) (fits i)
      (e₁▸e₂▸fits j) (size i) (size j)
  calc
    _≤ Nat.card ((Fin n→H)×((z:zi n t)→C z)):=Nat.card_le_card_of_injective _ hi
    _=Nat.card H^n*∏ z,Nat.card (C z):=by rw[Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_pi]
    _≤ Nat.card H^n*∏ _z:zi n t,Nat.card π.ker:=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun z _=>qg1 π (pattern z)))
    _=_:=by simp only[Finset.prod_const,Finset.card_univ,←Nat.card_eq_fintype_card,qgz]
end E1.Si
end
section
namespace E1.Si
open E1.J1 (qj qc zr)
open E1G.L1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] (H : Subgroup G)
abbrev z0 (G:Type) [Group G]:=G⧸qe G
abbrev vQ (G:Type) [Group G]:G→*z0 G:=QuotientGroup.mk' (qe G)
abbrev zq:=(H.map (vQ G))
def vf:H→*zq H:=((vQ G).comp H.subtype).codRestrict _ (fun x=>⟨x.val,x.property,rfl⟩)
lemma qcY:Function.Surjective (vf H):=by
  rintro⟨_,x,hx,rfl⟩
  exact⟨⟨x,hx⟩,rfl⟩
lemma qbx (hh:(commutator H).map H.subtype=commutator G) :
    (vf H).ker=qe H:=by
  apply Subgroup.map_injective H.subtype_injective
  rw[qby H hh]
  ext x
  constructor
  · rintro⟨y,hy,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (congrArg (fun v:zq H=>v.val) hy)
  · intro hx
    have incl:qe G≤ H:=(zI G).trans
      (hh▸(Subgroup.map_subtype_le _))
    refine ⟨⟨x,incl hx⟩,?_,rfl⟩
    exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hx)
lemma qec (hh:(commutator H).map H.subtype=commutator G) :
    (qj (zq H)).map (zq H).subtype=qj (z0 G):=by
  have part:(qj H).map (vf H)=qj (zq H):=zr _ (qcY H) 1
  rw[←part,Subgroup.map_map,
    show (zq H).subtype.comp (vf H)=(vQ G).comp H.subtype from rfl,←Subgroup.map_map]
  change ((commutator H).map H.subtype).map _=_
  rw[hh];exact zr _ (QuotientGroup.mk'_surjective _) 1
noncomputable def vO (hh:(commutator H).map H.subtype=commutator G) :
    qj (zq H)≃*qj (z0 G):=
  ((qj (zq H)).equivMapOfInjective (zq H).subtype (zq H).subtype_injective).trans
    (MulEquiv.subgroupCongr (qec H hh))
lemma qa8:qj (zq H)≤ Subgroup.center (zq H):=by
  intro x hx
  have le:(commutator (zq H)).map (zq H).subtype≤ commutator (z0 G):=by
    rw[Subgroup.map_subtype_commutator];exact Subgroup.commutator_mono le_top le_top
  have mem:(x:z0 G)∈qj (z0 G):=le ⟨x,hx,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact Subtype.ext (Subgroup.mem_center_iff.mp ((wW G).1 mem) y.val)
lemma qcc (hh:(commutator H).map H.subtype=commutator G) :
    ∀w:qj (zq H),w*w=1:=by
  intro w
  apply (vO H hh).injective
  rw[map_mul,map_one]
  exact (wW G).2 _
lemma qbK {m:ℕ} (hH:Nat.card H=2^m)
    (hh:(commutator H).map H.subtype=commutator G):(vf H).ker≤ frattini H:=by
  rw[qbx H hh,qG hH]
  exact (zI H).trans (E1.C1.S1.qL H)
end E1.Si
end
section
namespace E1.Si
open E1.J1 E1G.L1
open O1 O1.M1
open scoped commutatorElement
variable {G J W : Type*} [Group G] [Group J] [CommGroup W]
private lemma qdl (hc:qj J≤ Subgroup.center J) (x y z:J) :
    qc (x*y) z=qc x z*qc y z:=by
  apply Subtype.ext
  change ⁅x*y,z⁆=⁅x,z⁆*⁅y,z⁆
  have a:=Subgroup.mem_center_iff.mp (hc (qc y z).property) x
  have b:=Subgroup.mem_center_iff.mp (hc (qc x z).property) ⁅y,z⁆
  change x*⁅y,z⁆=⁅y,z⁆*x at a
  change ⁅y,z⁆*⁅x,z⁆=⁅x,z⁆*⁅y,z⁆ at b
  rw[commutatorElement_mul_left_eq_conj_mul,a,mul_inv_cancel_right,b]
private lemma qcK (hc:qj J≤ Subgroup.center J) (x y z:J) :
    qc x (y*z)=qc x y*qc x z:=by
  apply Subtype.ext
  change ⁅x,y*z⁆=⁅x,y⁆*⁅x,z⁆
  have a:=Subgroup.mem_center_iff.mp (hc (qc x z).property) y
  change y*⁅x,z⁆=⁅x,z⁆*y at a
  rw[commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅x,y⁆ y,mul_assoc ⁅x,y⁆,a,mul_inv_cancel_right]
def qi9 (q:G→*J) (hc:qj J≤ Subgroup.center J) (a:qj J→*W) :
    G→*(G→*W) where
  toFun x:={
    toFun y:=a (qc (q x) (q y))
    map_one':=by rw[q.map_one,show qc (q x) 1=1 from Subtype.ext (commutatorElement_one_right _),a.map_one]
    map_mul' y z:=by rw[q.map_mul,qcK hc,a.map_mul] }
  map_one':=by
    apply MonoidHom.ext;intro y
    change a (qc (q 1) (q y))=1
    rw[q.map_one,show qc 1 (q y)=1 from Subtype.ext (commutatorElement_one_left _),a.map_one]
  map_mul' x y:=by
    apply MonoidHom.ext;intro z
    change a (qc (q (x*y)) (q z))=a (qc (q x) (q z))*a (qc (q y) (q z))
    rw[q.map_mul,qdl hc,a.map_mul]
lemma qa5 {E K:Type*} [Group E] [Group K] (v:E→*K) (hb:∀x:K,x*x=1) :
    sC E≤ v.ker:=by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  change v (x*x)=1
  rw[v.map_mul,hb]
lemma qeg {d b:ℕ} (p:G→*Multiplicative (O1.V d)) (sp:Function.Surjective p)
    (kp:p.ker=sC G) (q:G→*J) (sq:Function.Surjective q) (hc:qj J≤ Subgroup.center J)
    (a:qj J≃*Multiplicative (O1.V b)) :
    ∃ β:vl d b,(∀x,β x x=0)∧B1.valuesOn β ⊤=⊤∧
      ∀x y,β (p x).toAdd (p y).toAdd=(a (qc (q x) (q y))).toAdd:=by
  let A:=qi9 q hc a.toMonoidHom
  have bin (w:Multiplicative (O1.V b)):w*w=1:=by
    apply Multiplicative.toAdd.injective
    funext i
    exact (show ∀z:O1.K,z+z=0 by decide) _
  obtain⟨B,hB⟩:=qbZ p sp p sp A (kp▸qa5 A (fun v=>MonoidHom.ext fun _=>bin _))
    (fun x=>kp▸qa5 (A x) bin)
  let B':O1.V d→+O1.V d→+O1.V b:={
    toFun x:=(B (.ofAdd x)).toAdditive
    map_zero':=by rw[show Multiplicative.ofAdd (0:O1.V d)=1 from rfl,B.map_one];rfl
    map_add' x y:=by rw[show Multiplicative.ofAdd (x+y)=Multiplicative.ofAdd x*Multiplicative.ofAdd y from rfl,B.map_mul];rfl }
  let β:vl d b:=(((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B').toZModLinearMap 2)
  have spec (x y:G):β (p x).toAdd (p y).toAdd=(a (qc (q x) (q y))).toAdd:=
    congrArg Multiplicative.toAdd (hB x y)
  refine ⟨β,?_,?_,spec⟩
  · intro x
    obtain⟨u,hu⟩:=sp (.ofAdd x)
    have e:(p u).toAdd=x:=congrArg Multiplicative.toAdd hu
    rw[←e,spec,show qc (q u) (q u)=1 from Subtype.ext (commutatorElement_self _),a.map_one]
    rfl
  · let L:=B1.valuesOn β ⊤
    let T:Subgroup (qj J):={
      carrier:={w|(a w).toAdd∈L}
      one_mem':=by change (a 1).toAdd∈L;rw[a.map_one];exact L.zero_mem
      mul_mem':=fun {x y} hx hy=>by change (a (x*y)).toAdd∈L;rw[map_mul];exact L.add_mem hx hy
      inv_mem':=fun {x} hx=>by change (a x⁻¹).toAdd∈L;rw[map_inv];exact L.neg_mem hx }
    have all:commutator J≤ T.map (qj J).subtype:=by
      rw[commutator_eq_closure,Subgroup.closure_le]
      rintro _ ⟨u,v,rfl⟩
      obtain⟨x,rfl⟩:=sq u
      obtain⟨y,rfl⟩:=sq v
      refine ⟨qc _ _,?_,rfl⟩
      change (a (qc (q x) (q y))).toAdd∈L
      rw[←spec]
      exact Submodule.subset_span ⟨(⟨_,Submodule.mem_top⟩,⟨_,Submodule.mem_top⟩),rfl⟩
    apply top_unique
    intro u _
    let w:=a.symm (.ofAdd u)
    obtain⟨v,hv,e⟩:=all w.property
    have h:v=w:=Subtype.ext e
    change (a v).toAdd∈L at hv
    rw[h,show a w=.ofAdd u from a.apply_symm_apply _] at hv
    exact hv
end E1.Si
end
section
namespace E1.Si
open E1.J1 (qj z2 qc)
open O1 O1.M1
open O1.B1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {d b : ℕ}
def ve {d:ℕ} (H:Subgroup (Multiplicative (V d))):Submodule K (V d) where
  carrier:={x|Multiplicative.ofAdd x∈H}
  zero_mem':=H.one_mem
  add_mem':=H.mul_mem
  smul_mem' k x hx:=by
    rcases (show ∀k:K,k=0∨k=1 by decide) k with rfl|rfl
    · rw[zero_smul];exact H.one_mem
    · rwa [one_smul]
lemma qc7 (hG:IsPGroup 2 G) (p:G→*Multiplicative (V d))
    (a:qj (G⧸qe G)≃*Multiplicative (V b)) (β:vl d b)
    (spec:∀x y,β (p x).toAdd (p y).toAdd=(a (qc
      ((QuotientGroup.mk' (qe G)) x) ((QuotientGroup.mk' (qe G)) y))).toAdd)
    (H:Subgroup G) (S:Submodule K (V d)) (hS:valuesOn β S=⊤)
    (covers:∀u:S,∃x:H,(p x.val).toAdd=u.val) :
    (commutator H).map H.subtype=commutator G:=by
  let q:=QuotientGroup.mk' (qe G)
  have sq:=QuotientGroup.mk'_surjective (qe G)
  let D:=(commutator H).map H.subtype
  have hD:D≤ commutator G:=by
    rw[show D=⁅H,H⁆ from Subgroup.map_subtype_commutator H]
    exact Subgroup.commutator_mono le_top le_top
  let z:=(D.map q).comap (qj (G⧸qe G)).subtype
  let W:=ve (z.map a.toMonoidHom)
  have incl:valuesOn β S≤ W:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    obtain⟨x,ex⟩:=covers u
    obtain⟨y,ey⟩:=covers v
    change β u.val v.val∈W
    rw[←ex,←ey,spec]
    refine ⟨qc (q x.val) (q y.val),?_,rfl⟩
    exact⟨⁅x.val,y.val⁆,⟨(qc x y).val,(qc x y).property,rfl⟩,map_commutatorElement q _ _⟩
  rw[hS] at incl
  have all:(commutator G).map q≤ D.map q:=by
    rintro _ ⟨u,hu,rfl⟩
    let w:=z2 q sq ⟨u,hu⟩
    have mem:=incl (Submodule.mem_top:(a w).toAdd∈⊤)
    obtain⟨v,hv,ev⟩:=mem
    change v.val∈D.map q at hv
    rw[a.injective ev] at hv
    exact hv
  apply qd2 hG H
  have hh:=Subgroup.map_le_iff_le_comap.mp all
  rw[Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at hh
  exact hh
omit [Finite G] in
lemma qgU (p:G→*Multiplicative (V d)) (sp:Function.Surjective p)
    (S:Submodule K (V d)) :
    ∃ (H:Subgroup G) (x:Fin (Module.finrank K S)→H),
      Subgroup.closure (Set.range x)=⊤∧ve (H.map p)=S:=by
  classical
  let B:=Module.finBasis K S
  choose y hy using fun i=>sp (Multiplicative.ofAdd (B i).val)
  let H:=Subgroup.closure (Set.range y)
  let x (i):H:=⟨y i,Subgroup.subset_closure ⟨i,rfl⟩⟩
  have hx:Subgroup.closure (Set.range x)=⊤:=by
    apply Subgroup.map_injective H.subtype_injective
    rw[MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,H.range_subtype]
    rfl
  refine ⟨H,x,hx,le_antisymm ?_ ?_⟩
  · let T:=S.toAddSubgroup.toSubgroup
    have le:H.map p≤ T:=by
      rw[show H=Subgroup.closure (Set.range y) from rfl,MonoidHom.map_closure,Subgroup.closure_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw[hy]
      exact (B i).property
    exact le
  · have bc:Submodule.span K (Set.range (fun i=>(B i).val))=S:=by
      rw[show (fun i=>(B i).val)=S.subtype ∘ B from rfl,Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]
    rw[←bc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact⟨y i,(x i).property,hy i⟩
end E1.Si
end
section
namespace E1.Si
open E1.J1 (qj)
open E1G.L1 (sC)
open E1.C1.S1 (qL)
open O1
variable {G : Type} [Group G] [Finite G] {m d b : ℕ}
lemma qbC (hG:Nat.card G=2^m) (p:G→*Multiplicative (V d)) (sp:Function.Surjective p)
    (kp:p.ker=sC G) (der:Nat.card (qj (z0 G))=2^b) {t:ℕ}
    (tail:Nat.card (qe G)=2^t):d+b+t≤ m:=by
  have van:qe G≤ p.ker:=kp▸(zI G).trans (qL G)
  let f:=QuotientGroup.lift (qe G) p van
  have sf:Function.Surjective f:=by
    intro w
    obtain⟨u,rfl⟩:=sp w
    exact⟨(vQ G) u,rfl⟩
  have incl:qj (z0 G)≤ f.ker:=Abelianization.commutator_subset_ker f
  have large:2^b≤ Nat.card f.ker:=der▸Nat.card_le_card_of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)
  have ix:f.ker.index=2^d:=by
    rw[Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f sf,Subgroup.card_top]
    change Nat.card (Fin d→ZMod 2)=_
    rw[Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have hhead:=f.ker.index_mul_card
  rw[ix] at hhead
  have ch:2^d*2^b≤ Nat.card (z0 G):=(Nat.mul_le_mul_left _ large).trans_eq hhead
  have eq:=(qe G).card_eq_card_quotient_mul_card_subgroup
  rw[hG,tail] at eq
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  rw[pow_add,pow_add]
  exact (Nat.mul_le_mul_right _ ch).trans_eq eq.symm
lemma qbB (H:Subgroup G) (hh:(commutator H).map H.subtype=commutator G) :
    Nat.card (vf H).ker=Nat.card (qe G):=by
  rw[qbx H hh,←qby H hh,Subgroup.card_map_of_injective H.subtype_injective]
lemma qhB {A B:Type*} [Group A] [Group B] (f:A→*B) (sf:Function.Surjective f) :
    Nat.card A=Nat.card B*Nat.card f.ker:=by
  rw[←f.ker.index_mul_card,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f sf,Subgroup.card_top]
end E1.Si
end
section
namespace E1.C1.S1
open E1.J1
open scoped commutatorElement
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
noncomputable def zT (Q:Type) [Group Q]:=Module.finrank (ZMod 2) (Additive (qP Q))
lemma v6 (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (hclass:qj Q≤ Subgroup.center Q) :
    ∃ (Y:FiniteGrp.{0}) (j:ℕ) (f:Y→*Q) (g:FreeGroup (Fin d)→*Y),
      Function.Surjective f∧Function.Surjective g∧IsPGroup 2 Y∧qj Y≤ Subgroup.center Y∧
      f.ker≤ Subgroup.center Y∧(∀x:f.ker,x*x=1)∧j≤ zT Q∧
      Nat.card (zK π)=Nat.card Y*2^j:=by
  let φ:=zB π
  have hφ:=qgj π hπ
  have hc:=w3 π hπ
  rw[hQ,←pow_add] at hc
  let _:Finite (zK π):=Nat.finite_of_card_ne_zero (hc▸Nat.ne_of_gt (Nat.two_pow_pos _))
  have hp:=IsPGroup.of_card hc
  let N:=zk (zK π)
  have hN:N≤φ.ker:=by
    apply Subgroup.commutator_le.mpr
    intro w hw x _
    rw[MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hclass (z2 φ hφ ⟨w,hw⟩).property) _).symm
  let Y:=zK π⧸N
  let h:=QuotientGroup.mk' N
  have sh:=QuotientGroup.mk'_surjective N
  let f:=QuotientGroup.lift N φ hN
  have sf:Function.Surjective f:=fun z=>by obtain⟨u,rfl⟩:=hφ z;exact⟨h u,rfl⟩
  let g:=h.comp (QuotientGroup.mk' (qJ π))
  have sg:=sh.comp (QuotientGroup.mk'_surjective _)
  have hfc:f.ker≤ Subgroup.center Y:=by
    intro u hu
    obtain⟨w,rfl⟩:=sh u
    have hw:w∈φ.ker:=hu
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain⟨v,rfl⟩:=sh z
    exact (map_mul h _ _).symm.trans ((congrArg h (Subgroup.mem_center_iff.mp (vW π hw) v)).trans (map_mul h _ _))
  have hfs (u:f.ker):u*u=1:=by
    apply Subtype.ext
    obtain⟨w,hw⟩:=sh u.val
    have hφw:w∈φ.ker:=by change f (h w)=1;rw[hw];exact u.property
    change u.val*u.val=1
    rw[←hw,←map_mul,show w*w=1 from congrArg Subtype.val (qb0 π ⟨w,hφw⟩),map_one]
  obtain⟨j,hj⟩:=(hp.to_subgroup N).exists_card_eq
  have hns (u:N):u*u=1:=Subtype.ext (congrArg (fun v:(zB π).ker=>v.val) (qb0 π ⟨u.val,hN u.property⟩))
  have rank:=qaP φ hφ (vW π) (hN.trans (vW π)) hns hj
  exact⟨FiniteGrp.of Y,j,f,g,sf,sg,hp.to_quotient N,T2.qb6 _,hfc,hfs,rank,
    N.card_eq_card_quotient_mul_card_subgroup.trans (congrArg (Nat.card Y*·) hj)⟩
lemma vj (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (hclass:qj Q≤ Subgroup.center Q) {D:ℕ}
    (h:∀ (Y:FiniteGrp.{0}) (f:Y→*Q) (g:FreeGroup (Fin d)→*Y),
      Function.Surjective f→Function.Surjective g→IsPGroup 2 Y→qj Y≤ Subgroup.center Y→
      f.ker≤ Subgroup.center Y→(∀x:f.ker,x*x=1)→Nat.card Y≤ Nat.card Q*2^D) :
    vP π≤ D+zT Q:=by
  obtain⟨Y,j,f,g,hf,hg,hp,hc,hk,hb,hj,hcard⟩:=v6 π hπ hQ hclass
  have a:=Nat.mul_le_mul (h Y f g hf hg hp hc hk hb) (Nat.pow_le_pow_right (by decide:0<2) hj)
  rw[←hcard,w3 π hπ,Nat.mul_assoc,←pow_add,Nat.mul_comm (2^(vP π)),hQ,←pow_add,←pow_add] at a
  have n:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp a
  omega
end E1.C1.S1
end
section
namespace E1.C1.S1
open E1.J1
variable {d t m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma v7 (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (hclass:qj Q≤ Subgroup.center Q) :
    vP π≤ d*(d+1)/2+zT Q:=
  vj π hπ hQ hclass
    (fun _ f g hf hg _ hc _ hb=>zV f hf hb hc g hg)
lemma qap (π:FreeGroup (Fin d)→*Q) (hπ:Function.Surjective π)
    (hQ:Nat.card Q=2^m) (hclass:qj Q≤ Subgroup.center Q) (j:ℕ) :
    (wk m j Q).ncard≤∏ i∈Finset.range j,(2^(d*(d+1)/2+zT Q+i*d)-1):=by
  apply (qao π hπ hQ j).trans
  apply Finset.prod_le_prod'
  intro i _
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (v7 π hπ hQ hclass) _)
end E1.C1.S1
end
section
namespace E1.Si
open K1
open scoped commutatorElement
lemma qd5 {I W:Type} [Group W] [Finite W] {r b:ℕ}
    (E:I→Type) [∀i,Group (E i)] [∀i,Finite (E i)] (mark:∀i,ExtensionMark W (E i) r)
    (base:Fin b→W) (hbase:Subgroup.closure (Set.range base)=⊤)
    (central:∀i,(mark i).incl.range≤ Subgroup.center (E i))
    (ord:Fin r→ℕ) (ho:∀i,0< ord i) (pattern:vn r→W)
    (pows:∀i j,∃v,(mark i).x j^ord j=(mark i).incl v)
    (comm:∀i (z:vn r),⁅(mark i).x z.1,(mark i).x (qbO z)⁆=(mark i).incl (pattern z))
    (size:∀i,(∏j,ord j)*Nat.card W≤ Nat.card (E i))
    (sep:∀i j,Nonempty (E i≃*E j)→i=j):Nat.card I≤ Nat.card W^r:=by
  classical
  choose w hw using pows
  let c:zi r b→W:=Sum.elim (fun _=>1) pattern
  have fits (i:I):wn (mark i) base ord (w i) c:=by
    refine ⟨hw i,?_,comm i⟩
    intro j k
    have h:=(Subgroup.mem_center_iff.mp (central i (show (mark i).incl (base k)∈(mark i).incl.range from ⟨_,rfl⟩))) ((mark i).x j)
    change ⁅_,_⁆=(mark i).incl 1
    rw[map_one,commutatorElement_eq_one_iff_mul_comm]
    exact h
  have h:=wB E mark base hbase ord ho (MonoidHom.id W) c w (fun _=>c)
    (fun _ _=>rfl) fits size sep
  simpa using h
end E1.Si
end
section
namespace O1.M1
open B1
variable {d b : ℕ}
abbrev qhK (d:ℕ):=V d→ₗ[K] Module.Dual K (V d)
abbrev Edge (d:ℕ):=(i:Fin d)×Fin i.val
private noncomputable def qhH (d:ℕ):=(Pi.basisFun K (Fin d)).dualBasis.equivFun
noncomputable def wd (A:qhK d):Matrix (Fin d) (Fin d) K:=
  LinearMap.toMatrix' ((qhH d).toLinearMap.comp A)
lemma qeG (A:qhK d):(wd A).rank=Module.finrank K A.range:=by
  have e:(wd A).mulVecLin=(qhH d).toLinearMap.comp A:=by
    apply LinearMap.ext;intro x;exact LinearMap.toMatrix'_mulVec ((qhH d).toLinearMap.comp A) x
  rw[Matrix.rank,e,LinearMap.range_comp]
  exact ((qhH d).submoduleMap A.range).finrank_eq.symm
lemma qe4:Function.Injective (@wd d):=by
  intro x y e
  have eq:=LinearMap.toMatrix'.injective e
  exact LinearMap.ext (fun i=>(qhH d).injective (DFunLike.congr_fun eq i))
def edge (A:qhK d) (i:Edge d):=A (qD i.1) (qD ⟨i.2.val,lt_trans i.2.isLt i.1.isLt⟩)
private lemma qiV (A:qhK d) (alt:∀x,A x x=0) (u v:V d):A u v=A v u:=by
  have e:=alt (u+v)
  simp only[map_add,LinearMap.add_apply,alt,zero_add,add_zero] at e
  exact (show ∀x y:K,x+y=0→y=x by decide) _ _ e
lemma qjw (A B:qhK d) (ha:∀x,A x x=0) (hb:∀x,B x x=0) (eq:edge A=edge B):A=B:=by
  apply (Pi.basisFun K (Fin d)).ext;intro i;rw[Pi.basisFun_apply]
  apply (Pi.basisFun K (Fin d)).ext;intro j;rw[Pi.basisFun_apply]
  change A (qD i) (qD j)=B (qD i) (qD j)
  rcases lt_trichotomy j i with h|rfl|h
  · exact congrFun eq ⟨i,⟨j.val,h⟩⟩
  · rw[ha,hb]
  · rw[qiV A ha,qiV B hb];exact congrFun eq ⟨j,⟨i.val,h⟩⟩
structure SplitDual (b p:ℕ) where
  low:Fin p→Module.Dual K (V b)
  high:Fin (b-p)→Module.Dual K (V b)
  sep:∀x y:V b,(∀i,low i x=low i y)→(∀i,high i x=high i y)→x=y
lemma qhU {p:ℕ} (T:Submodule K (Module.Dual K (V b))) (hp:p≤ Module.finrank K T) :
    ∃a:SplitDual b p,∀i,a.low i∈T:=by
  classical
  obtain⟨i,hi⟩:=finrank_le_iff_exists_linearMap.mp (show Module.finrank K (V p)≤ Module.finrank K T from (Module.finrank_fin_fun _).le.trans hp)
  let f:=T.subtype.comp i
  have hfi:Function.Injective f:=T.subtype_injective.comp hi
  let L:=f.range
  have rank:Module.finrank K L=p:=(LinearMap.finrank_range_of_inj hfi).trans (Module.finrank_fin_fun K)
  obtain⟨H,hH⟩:=Submodule.exists_isCompl L
  have dims:=Submodule.finrank_add_eq_of_isCompl hH
  rw[Subspace.dual_finrank_eq,Module.finrank_fin_fun,rank] at dims
  let A:=(Module.finBasis K L).reindex (finCongr rank)
  let B:=(Module.finBasis K H).reindex (finCongr (show Module.finrank K H=b-p by omega))
  refine ⟨⟨fun j=>(A j).val,fun j=>(B j).val,?_⟩,fun j=>?_⟩
  · intro x y lo hi
    let g:=Module.Dual.eval K (V b) x - Module.Dual.eval K (V b) y
    have van {U:Submodule K (Module.Dual K (V b))} {ι:Type} (C:Module.Basis ι K U)
        (hz:∀j,(C j).val x=(C j).val y):U≤ g.ker:=by
      have zg:g.comp U.subtype=0:=C.ext (fun j=>sub_eq_zero.mpr (hz j))
      intro jj h
      exact (show g jj=0 from DFunLike.congr_fun zg (⟨jj,h⟩:U))
    have all:L⊔H≤ g.ker:=sup_le (van A lo) (van B hi)
    rw[hH.sup_eq_top] at all
    funext j
    exact sub_eq_zero.mp (all (x:=LinearMap.proj j) Submodule.mem_top)
  · obtain⟨x,h⟩:=(A j).property
    change (A j).val∈T
    rw[←h]
    exact (i x).property
end O1.M1
end
section
namespace O1.M1
open B1
lemma qfN {d b σ k:ℕ} (budget:b+1<2*k*k) :
    let p:=σ-1-4*k
    Nat.card (qz d b σ)≤
      2^(b*b+8*k*d*p+(b-p)*d.choose 2):=by
  classical
  let p:=σ-1-4*k
  let X:=qz d b σ
  let L:={M:Matrix (Fin d) (Fin d) K // M.rank≤4*k}
  let D:=Module.Dual K (V b)
  letI:Finite D:=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  by_cases existsX:Nonempty X
  swap
  · haveI:IsEmpty X:=not_nonempty_iff.mp existsX
    change Nat.card X≤_
    simp
  have frames (x:X):∃ a:SplitDual b p,
      ∀j,(wd (push (a.low j) x.val)).rank≤4*k:=by
    obtain⟨T,hσ,low⟩:=zU x budget
    obtain⟨a,good⟩:=qhU T (show p≤ Module.finrank K T by dsimp[p];omega)
    exact⟨a,fun j=>by rw[qeG];exact (low _ (good j)).le⟩
  choose a hlow using frames
  let C:=(Fin p→D)×(Fin (b-p)→D)×(Fin p→L)×(Fin (b-p)→Edge d→K)
  let code (x:X):C:=
    ((a x).low,(a x).high,fun j=>⟨wd (push ((a x).low j) x.val),hlow x j⟩,
      fun j=>edge (push ((a x).high j) x.val))
  have inject:Function.Injective code:=by
    intro x y h
    have l:=congrArg (fun c:C=>c.1) h
    have h':=congrArg (fun c:C=>c.2.1) h
    have ml:=congrArg (fun c:C=>c.2.2.1) h
    have mh:=congrArg (fun c:C=>c.2.2.2) h
    change (a x).low=(a y).low at l
    change (a x).high=(a y).high at h'
    apply Subtype.ext
    apply LinearMap.ext;intro u
    apply LinearMap.ext;intro v
    apply (a x).sep
    · intro j
      have E:=congrArg Subtype.val (congrFun ml j)
      change wd (push ((a x).low j) x.val)=wd (push ((a y).low j) y.val) at E
      rw[←l] at E
      exact DFunLike.congr_fun (DFunLike.congr_fun (qe4 E) u) v
    · intro j
      have E:=congrFun mh j
      change edge (push ((a x).high j) x.val)=edge (push ((a y).high j) y.val) at E
      rw[←h'] at E
      have alt (z:X) (w:V d):push ((a x).high j) z.val w w=0:=by
        change (a x).high j (z.val w w)=0
        rw[z.property.1 w,map_zero]
      exact DFunLike.congr_fun (DFunLike.congr_fun (qjw _ _ (alt x) (alt y) E) u) v
  have hcard:=Nat.card_le_card_of_injective code inject
  have Dcard:Nat.card D=2^b:=by
    rw[Module.natCard_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,Module.finrank_fin_fun,Nat.card_zmod]
  have Ecard:Nat.card (Edge d)=d.choose 2:=by
    rw[Nat.choose_two_right];exact E1G.F1.zz d
  have cardL:Nat.card L≤2^(8*k*d):=by
    convert wJ d d (4*k) using 2 <;> ring
  have pb:p≤ b:=by
    obtain⟨x⟩:=existsX
    obtain⟨T,h,_⟩:=zU x budget
    have hb:=Submodule.finrank_le T
    rw[Subspace.dual_finrank_eq,Module.finrank_fin_fun] at hb
    dsimp[p];omega
  change Nat.card X≤_
  refine hcard.trans ?_
  change Nat.card ((Fin p→D)×(Fin (b-p)→D)×(Fin p→L)×(Fin (b-p)→Edge d→K))≤_
  simp only[Nat.card_prod,Nat.card_fun,Nat.card_fin,Dcard,Ecard,Nat.card_zmod]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cardL p)))).trans ?_
  simp only[←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide:0<2)
  have ep:b*p+b*(b-p)=b*b:=by rw[←Nat.mul_add,Nat.add_sub_of_le pb]
  nlinarith only [ep]
end O1.M1
end
section
namespace O1.M1
lemma qfO {d b σ m:ℕ} (hd:d≤ m) (hb:b≤ m) :
    Nat.card (qz d b σ)≤
      2^((b-(σ-1))*d.choose 2+13*(m.sqrt+1)*m^2):=by
  classical
  by_cases hx:Nonempty (qz d b σ)
  swap
  · haveI:IsEmpty (qz d b σ):=not_nonempty_iff.mp hx
    simp
  let k:=m.sqrt+1
  let p:=σ-1-4*k
  have hk:1≤ k:=by dsimp[k];omega
  have budget:b+1<2*k*k:=by
    have H:m< k*k:=Nat.lt_succ_sqrt m
    have h:0< k*k:=Nat.mul_pos hk hk
    nlinarith
  have pb:p≤ b:=by
    obtain⟨β⟩:=hx
    obtain⟨T,h,_⟩:=zU β budget
    have hh:=Submodule.finrank_le T
    rw[Subspace.dual_finrank_eq,Module.finrank_fin_fun] at hh
    dsimp[p];omega
  have base:=qfN (d:=d) (σ:=σ) budget
  change Nat.card _≤2^(b*b+8*k*d*p+(b-p)*d.choose 2) at base
  refine base.trans (Nat.pow_le_pow_right (by decide) ?_)
  have D:d.choose 2≤ m*m:=by
    rw[Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd ((Nat.sub_le ..).trans hd))
  have sub:b-p≤(b-(σ-1))+4*k:=by dsimp[p];omega
  have charge:=(Nat.mul_le_mul_right (d.choose 2) sub).trans_eq (Nat.add_mul ..)
  have B:b*b≤ k*(m*m):=(Nat.mul_le_mul hb hb).trans (Nat.le_mul_of_pos_left _ hk)
  have mid:8*k*d*p≤8*k*(m*m):=by
    rw[Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (pb.trans hb))
  have last:=Nat.mul_le_mul_left (4*k) D
  change b*b+8*k*d*p+(b-p)*d.choose 2≤(b-(σ-1))*d.choose 2+13*k*m^2
  nlinarith only [B,mid,last,charge]
end O1.M1
end
section
namespace K1
open CategoryTheory E1G.L1
open scoped commutatorElement
noncomputable def qho {t:ℕ} (v:BitGroup t):List (Fin t):=
  (bits_word t v).choose
lemma qc9 {t:ℕ} (v:BitGroup t):word bit (qho v)=v:=
  (bits_word t v).choose_spec
end K1
end
section
namespace O1.Shadow
universe u
variable {J : Type u} [Fintype J] [LinearOrder J]
def qhJ (w:J→K) (i:J):Prop:=w i≠0∧∀j,i< j→w j=0
noncomputable def qfp (F:Submodule K (J→K)):Finset J:=by
  classical exact Finset.univ.filter (fun i=>∃w:F,qhJ w.val i)
lemma qdo (F:Submodule K (J→K)) (i:J):i∈qfp F↔∃w:F,qhJ w.val i:=by
  classical simp[qfp]
lemma qfB (F:Submodule K (J→K)):(qfp F).card=Module.finrank K F:=by
  classical
  let L:=↥(qfp F)
  have witness (i:L):∃v:F,qhJ v.val i.val:=(qdo F i.val).mp i.property
  choose w hw using witness
  have ind:LinearIndependent K w:=by
    rw[linearIndependent_iff']
    intro s c zero i hi
    by_contra hn
    let p:=s.filter (fun j=>c j≠0)
    have non:p.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
    let k:=p.max' non
    have hk:=Finset.mem_filter.mp (show k∈p from p.max'_mem non)
    have z:(∑j∈s,c j*(w j).val k.val)=0:=by
      have h:=congrArg (fun v:F=>v.val k.val) zero
      simpa only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply] using h
    rw[Finset.sum_eq_single k] at z
    · exact (mul_ne_zero hk.2 (hw k).1) z
    · intro j hj ne
      by_cases cj:c j=0
      · simp[cj]
      have lt:j< k:=lt_of_le_of_ne (p.le_max' j (Finset.mem_filter.mpr ⟨hj,cj⟩)) ne
      rw[(hw j).2 k.val lt,mul_zero]
    · exact fun h=>False.elim (h hk.1)
  have le:=ind.fintype_card_le_finrank
  have ge:Module.finrank K F≤ Fintype.card L:=by
    let projection:F→ₗ[K] (L→K):={toFun:=fun w i=>w.val i.val,map_add' _ _:=rfl,map_smul' _ _:=rfl}
    have inj:Function.Injective projection:=by
      apply LinearMap.ker_eq_bot.mp
      apply le_bot_iff.mp
      intro w hz
      change w=0
      by_contra nz
      have n:∃i,w.val i≠0:=by
        by_contra! h
        exact nz (Subtype.ext (funext h))
      let support:=Finset.univ.filter (fun i=>w.val i≠0)
      have hn:support.Nonempty:=n.imp (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
      let i:=support.max' hn
      have hi:=(Finset.mem_filter.mp (show i∈support from support.max'_mem hn)).2
      have im:i∈qfp F:=(qdo F i).mpr ⟨w,hi,fun j hj=>by
        by_contra hyp
        exact hj.not_ge (support.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hyp⟩))⟩
      exact hi (congrFun (show projection w=0 from hz) ⟨i,im⟩)
    exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (Module.finrank_fintype_fun_eq_card K)
  simpa only [L,Fintype.card_coe] using le_antisymm le ge
lemma qhl {P Q:Type*} [DecidableEq Q] (f:P→Finset Q)
    (overlap:∀i j,i≠j→((f i)∩(f j)).card≤1) (s:Finset P) :
    (∑i∈s,(f i).card)≤(s.biUnion f).card+s.card.choose 2:=by
  classical
  induction s using Finset.induction with
  | empty=>simp
  | @insert i s hi ih=>
    have e:=Finset.card_union_add_card_inter (f i) (s.biUnion f)
    have inter:((f i)∩s.biUnion f).card≤ s.card:=by
      rw[Finset.inter_biUnion]
      exact (Finset.card_biUnion_le_card_mul _ _ 1 (fun j hj=>overlap i j (fun h=>hi (h▸hj)))).trans_eq (Nat.mul_one _)
    simp only[Finset.sum_insert hi,Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Nat.choose_succ_succ,Nat.choose_one_right]
    change (f i).card+(∑j∈s,(f j).card)≤(f i∪s.biUnion f).card+(s.card+s.card.choose 2)
    omega
end O1.Shadow
end
section
namespace O1.Shadow
noncomputable section
variable {d n : ℕ}
noncomputable def vG (s:Multiset (Fin d)):=
  (MonomialOrder.lex (σ:=Fin d)).toSyn (Multiset.toFinsupp s)
noncomputable def qhL (n:ℕ):LinearOrder (Sym (Fin d) n):=
  LinearOrder.lift' (fun s=>vG s.val) (fun x y eq=>Subtype.ext (Multiset.toFinsupp.injective ((MonomialOrder.lex (σ:=Fin d)).toSyn.injective eq)))
local instance {n:ℕ}:LinearOrder (Sym (Fin d) n):=qhL n
lemma qhs (i:Fin d) (s t:Sym (Fin d) n) :
    Sym.cons i s< Sym.cons i t↔s< t:=by
  change vG (i ::ₘ s.val)< vG (i ::ₘ t.val)↔vG s.val< vG t.val
  simp only[vG,←Multiset.singleton_add,map_add,add_lt_add_iff_left]
def qeY (s:Sym (Fin d) n):Finset (Sym (Fin d) (n+1)):=
  Finset.univ.image (fun i=>Sym.cons i s)
lemma qeL {s t:Sym (Fin d) n} (h:s≠t):((qeY s)∩qeY t).card≤1:=by
  rw[Finset.card_le_one]
  intro x hx y hy
  obtain⟨hx₁,hx₂⟩:=Finset.mem_inter.mp hx
  obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hx₁
  obtain⟨j,_,e⟩:=Finset.mem_image.mp hx₂
  obtain⟨hy₁,hy₂⟩:=Finset.mem_inter.mp hy
  obtain⟨u,_,rfl⟩:=Finset.mem_image.mp hy₁
  obtain⟨v,_,f⟩:=Finset.mem_image.mp hy₂
  have ij:i≠j:=fun he=>h ((Sym.cons_inj_right i s t).mp (he▸e.symm))
  have eq (p q:Fin d) (e:Sym.cons p s=Sym.cons q t):({p}:Multiset (Fin d))+s.val={q}+t.val:=by
    rw[Multiset.singleton_add,Multiset.singleton_add];exact congrArg (fun z:Sym (Fin d) (n+1)=>z.val) e
  have h₁:=eq _ _ e.symm
  have h₂:=eq _ _ f.symm
  have mulEq:({i}:Multiset (Fin d))+{v}={j}+{u}:=by
    apply add_right_cancel (b:=s.val)
    calc ({i}+{v})+s.val={v}+({i}+s.val):=by ac_rfl
         _={v}+({j}+t.val):=by rw[h₁]
         _={j}+({v}+t.val):=by ac_rfl
         _={j}+({u}+s.val):=by rw[←h₂]
         _=({j}+{u})+s.val:=by ac_rfl
  have hi:i∈({j}+{u}:Multiset (Fin d)):=mulEq▸(show i∈({i}+{v}:Multiset (Fin d)) by simp)
  have iu:i=u:=by simpa [ij] using hi
  rw[iu]
end
end O1.Shadow
end
section
namespace O1.Shadow
noncomputable section
variable {d n : ℕ}
def zF (s:Face (Fin d) n):Sym (Fin d) n:=⟨s.val.val,s.property⟩
lemma qaC:Function.Injective (@zF d n):=fun x y eq=>Subtype.ext (Finset.val_inj.mp (congrArg Subtype.val eq))
local instance {n:ℕ}:LinearOrder (Sym (Fin d) n):=qhL n
local instance {n:ℕ}:LinearOrder (Face (Fin d) n):=LinearOrder.lift' zF qaC
def vI (s:Face (Fin d) 2) (i:Fin d) (hi:i∉s.val):Face (Fin d) 3:=
  ⟨insert i s.val,by rw[Finset.card_insert_of_notMem hi,s.property]⟩
lemma wQ (s:Face (Fin d) 2) (i:Fin d) (hi:i∉s.val) :
    zF (vI s i hi)=Sym.cons i (zF s):=Subtype.ext (Finset.insert_val_of_notMem hi)
lemma qgA {w:Face (Fin d) 2→K} {s:Face (Fin d) 2} (hs:qhJ w s) (i:Fin d) (hi:i∉s.val) :
    qhJ (qB i w) (vI s i hi):=by
  refine ⟨fun eq=>hs.1 ((qY i w s hi).symm.trans eq),?_⟩
  intro t ht
  by_cases h:i∈t.val
  · let u:Face (Fin d) 2:=⟨t.val.erase i,by rw[Finset.card_erase_of_mem h,t.property]⟩
    have miss:i∉u.val:=by simp[u]
    have eq:vI u i miss=t:=Subtype.ext (Finset.insert_erase h)
    change zF (vI s i hi)< zF t at ht
    rw[←eq,wQ,wQ] at ht
    have hu:zF s< zF u:=(qhs i _ _).mp ht
    exact ((congrArg ((qB i) w) eq.symm).trans (qY _ _ _ miss)).trans (hs.2 _ hu)
  · exact wI i w t h
def w1 (s:Face (Fin d) 2):Finset (Face (Fin d) 3):=
  Finset.univ.image (fun i:{i // i∉s.val}=>vI s i.val i.property)
lemma qf1 (s:Face (Fin d) 2):(w1 s).card=d-2:=by
  have inj:Function.Injective (fun i:{i // i∉s.val}=>vI s i.val i.property):=by
    intro i j eq
    have im:=congrArg zF eq
    rw[wQ,wQ] at im
    exact Subtype.ext ((Sym.cons_inj_left ..).mp im)
  rw[w1,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,s.property]
lemma qeO {s t:Face (Fin d) 2} (hne:s≠t) :
    ((w1 s)∩w1 t).card≤1:=by
  have inc (s:Face (Fin d) 2) (x:Face (Fin d) 3) (h:x∈w1 s):zF x∈qeY (zF s):=by
    obtain⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.val,Finset.mem_univ _,(wQ ..).symm⟩
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply qaC
  have h:=Finset.card_le_one.mp (qeL (fun eq=>hne (qaC eq)))
  exact h _ (Finset.mem_inter.mpr ⟨inc _ _ (Finset.mem_inter.mp hx).1,inc _ _ (Finset.mem_inter.mp hx).2⟩)
    _ (Finset.mem_inter.mpr ⟨inc _ _ (Finset.mem_inter.mp hy).1,inc _ _ (Finset.mem_inter.mp hy).2⟩)
lemma qcv (d:ℕ) (F:Submodule K (Face (Fin d) 2→K)) (W:Submodule K (Face (Fin d) 3→K))
    (hs:∀i,F.map (qB i)≤ W) :
    (d-2)*Module.finrank K F≤ Module.finrank K W+(Module.finrank K F).choose 2:=by
  classical
  have cov:(qfp F).biUnion w1⊆qfp W:=by
    intro x hx
    obtain⟨s,h,hx⟩:=Finset.mem_biUnion.mp hx
    obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    obtain⟨w,hw⟩:=(qdo F s).mp h
    exact (qdo W _).mpr ⟨⟨_,hs i.val ⟨w.val,w.property,rfl⟩⟩,qgA hw i.val i.property⟩
  have h:=qhl w1 (fun _ _ n=>qeO n) (qfp F)
  simp only[qf1,Finset.sum_const,smul_eq_mul,qfB] at h
  rw[Nat.mul_comm]
  exact h.trans (Nat.add_le_add_right ((Finset.card_le_card cov).trans_eq (qfB W)) _)
end
end O1.Shadow
end
section
namespace O1.Shadow
noncomputable def wu {d:ℕ} (F:Submodule K (Face (Fin d) 2→K)) :
    (Fin d→F)→ₗ[K] (Face (Fin d) 3→K):=
  ∑i:Fin d,((qB i).comp F.subtype).comp (LinearMap.proj i)
lemma qcW {d:ℕ} (F:Submodule K (Face (Fin d) 2→K)) (c:Fin d→F) (s:Face (Fin d) 3) :
    wu F c s=∑i:Fin d,qB i (c i).val s:=by
  simp only[wu,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,Finset.sum_apply]
end O1.Shadow
end
section
namespace E1.Si
open O1 O1.Shadow
open BF.Elementary (pair TripleRep qau)
variable {d b : ℕ}
lemma qad (P:Submodule K (Face (Fin d) 2→K)) {v:ℕ}
    (hv:v≤ Module.finrank K P) :
    Module.finrank K (LinearMap.ker (wu P))+(d-2)*v≤ d*Module.finrank K P+v.choose 2:=by
  classical
  obtain⟨h,inj⟩:=finrank_le_iff_exists_linearMap.mp
    (show Module.finrank K (V v)≤ Module.finrank K P from (Module.finrank_fin_fun _).le.trans hv)
  let f:=P.subtype.comp h
  have fi:Function.Injective f:=P.subtype_injective.comp inj
  let U:=f.range
  have rank:Module.finrank K U=v:=
    (LinearMap.finrank_range_of_inj fi).trans (Module.finrank_fin_fun K)
  let W:=LinearMap.range (wu P)
  have inc (i:Fin d):U.map (qB i)≤ W:=by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨Pi.single i (h x),?_⟩
    funext z
    rw[qcW,Fintype.sum_eq_single i]
    · simp[f]
    · intro j hj;rw[Pi.single_eq_of_ne hj];simp
  have sh:=qcv d U W inc
  rw[rank] at sh
  have rn:=LinearMap.finrank_range_add_finrank_ker (wu P)
  rw[Module.finrank_pi_fintype] at rn
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rn
  change Module.finrank K W+_=d*_ at rn
  omega
lemma qgC (P:Submodule K (Face (Fin d) 2→K)) (c:Fin d→P) (z:Face (Fin d) 3)
    (t:TripleRep z) :
    wu P c z=(c t.i).val (pair t.j t.k t.hjk)+(c t.j).val (pair t.i t.k t.hik)+(c t.k).val (pair t.i t.j t.hij):=by
  classical
  have vd (i j k:Fin d) (ne:j≠k) (hi:i≠j) (hk:i≠k) (eq:z.val=insert i (pair j k ne).val) :
      qB i (c i).val z=(c i).val (pair j k ne):=by
    have miss:i∉(pair j k ne).val:=by simp[pair,hi,hk]
    exact (congrArg ((qB i) (c i).val) (show z=⟨insert i (pair j k ne).val,_⟩ from Subtype.ext eq)).trans (qY _ _ _ miss)
  have hi:=vd _ _ _ t.hjk t.hij t.hik t.support
  have hj:=vd _ _ _ t.hik t.hij.symm t.hjk (t.support.trans (Finset.insert_comm ..))
  have hk:=vd _ _ _ t.hij t.hik.symm t.hjk.symm (by rw[t.support];ext;simp[pair];tauto)
  rw[qcW,←Finset.sum_subset (Finset.subset_univ z.val) (fun i _ h=>wI _ _ _ h)]
  change (∑i∈z.val,qB i (c i).val z)=_
  conv_lhs=>arg 1;rw[t.support]
  simp[hi,hj,hk,t.hij,t.hik,t.hjk,add_assoc]
end E1.Si
end
section
namespace E1.Si
open O1 O1.Shadow BF BF.Elementary E1.J1
open E1.C1.S1 (zT)
open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q] {r : ℕ}
private noncomputable def qax (z:Face (Fin r) 2) :
    {v:Fin r×Fin r // v.1≠v.2∧z.val={v.1,v.2}}:=
  Classical.choice (by obtain⟨i,j,hn,he⟩:=Finset.card_eq_two.mp z.property
                       exact⟨⟨(i,j),hn,he⟩⟩)
private noncomputable def zN (x:Fin r→Q) (z:Face (Fin r) 2):qj Q:=
  qc (x (qax z).val.1) (x (qax z).val.2)
private lemma qam (x:Fin r→Q) (hb:∀w:qj Q,w*w=1) (i j:Fin r) (ne:i≠j) :
    zN x (pair i j ne)=qc (x i) (x j):=by
  let z:=pair i j ne
  let u:=(qax z).val.1
  let v:=(qax z).val.2
  have he:({i,j}:Finset (Fin r))={u,v}:=(qax z).property.2
  have hs:({i,j}:Set (Fin r))={u,v}:=by simpa using congrArg (fun s:Finset (Fin r)=>(s:Set (Fin r))) he
  change qc (x u) (x v)=qc (x i) (x j)
  obtain⟨hu,hv⟩|⟨hu,hv⟩:=Set.pair_eq_pair_iff.mp hs
  · rw[←hu,←hv]
  · rw[←hu,←hv]
    let w:=qc (x i) (x j)
    have inv:w⁻¹=w:=inv_eq_of_mul_eq_one_left (hb w)
    exact (show qc (x j) (x i)=w⁻¹ from Subtype.ext (commutatorElement_inv ..).symm).trans inv
private lemma qig (x:Fin r→Q) (hx:Subgroup.closure (Set.range x)=⊤)
    (hc:qj Q≤ Subgroup.center Q) (hb:∀w:qj Q,w*w=1) :
    Subgroup.closure (Set.range (zN x))=⊤:=by
  let C:=Subgroup.closure (Set.range (fun z=>(zN x z).val))
  have cent:C≤ Subgroup.center Q:=by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨z,rfl⟩;exact hc (zN x z).property
  letI:C.Normal:=⟨fun a ha b=>by rw[Subgroup.mem_center_iff.mp (cent ha) b,mul_inv_cancel_right];exact ha⟩
  let f:=QuotientGroup.mk' C
  have gen:Subgroup.closure (Set.range (f ∘ x))=⊤:=by
    rw[Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective _)]
  have comm:IsMulCommutative (Subgroup.closure (Set.range (f ∘ x))):=by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases eq_or_ne i j with rfl|hne
    · rfl
    · apply commutatorElement_eq_one_iff_mul_comm.mp
      change ⁅f (x i),f (x j)⁆=1
      rw[←map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_closure ⟨pair i j hne,congrArg Subtype.val (qam x hb i j hne)⟩)
  rw[gen] at comm
  have derived:qj Q≤ C:=by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    apply (QuotientGroup.eq_one_iff _).mp
    change f ⁅a,b⁆=1
    rw[map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact congrArg Subtype.val (comm.is_comm.comm (⟨f a,trivial⟩:(⊤:Subgroup (Q⧸C))) ⟨f b,trivial⟩)
  apply Subgroup.map_injective (qj Q).subtype_injective
  rw[MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  exact le_antisymm (by apply (Subgroup.closure_le _).mpr;rintro _ ⟨z,rfl⟩;exact (zN x z).property) derived
private noncomputable def qf7 (x:Fin r→Q):qh (qj Q)→ₗ[K] qdF r where
  toFun a z:=a.val (zN x z)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
private def qjG {A:Type} [Group A] (a:qh A):A→*C₂ where
  toFun v:=.ofAdd (a.val v)
  map_mul' u v:=congrArg Multiplicative.ofAdd (a.property u v)
  map_one':=by change a.val 1=0;simpa using a.property 1 1
private lemma qiR (x:Fin r→Q) (hx:Subgroup.closure (Set.range x)=⊤)
    (hc:qj Q≤ Subgroup.center Q) (hb:∀w:qj Q,w*w=1) :
    Function.Injective (qf7 x):=by
  intro a b he
  have equal:qjG a=qjG b:=MonoidHom.eq_of_eqOn_dense (qig x hx hc hb) (by
    rintro _ ⟨z,rfl⟩;exact congrArg Multiplicative.ofAdd (congrFun he z))
  exact Subtype.ext (funext fun y=>congrArg (fun f:qj Q→*C₂=>(f y).toAdd) equal)
private def qi1 (a:qP Q) (v:Q):qh (qj Q):=
  ⟨fun w=>(a.val w v).toAdd,fun w u=>congrArg (fun f:Q→*C₂=>(f v).toAdd) (a.val.map_mul w u)⟩
private noncomputable def rows (x:Fin r→Q) (a:qP Q):Fin r→(qf7 x).range:=
  fun i=>⟨qf7 x (qi1 a (x i)),⟨_,rfl⟩⟩
private lemma qhX (x:Fin r→Q) (hb:∀w:qj Q,w*w=1) (a:qP Q) :
    rows x a∈(wu (qf7 x).range).ker:=by
  funext z
  let t:=qau z
  rw[qgC _ _ _ t]
  change (a.val (zN x _) (x t.i)).toAdd+(a.val (zN x _) (x t.j)).toAdd+
    (a.val (zN x _) (x t.k)).toAdd=0
  rw[qam x hb,qam x hb,qam x hb]
  exact (show ∀u v w:C₂,u=v*w⁻¹→u.toAdd+v.toAdd+w.toAdd=0 by decide) _ _ _ (a.property ..)
private lemma qjr (x:Fin r→Q) (hx:Subgroup.closure (Set.range x)=⊤)
    (hc:qj Q≤ Subgroup.center Q) (hb:∀w:qj Q,w*w=1):Function.Injective (rows x):=by
  intro a b he
  apply Subtype.ext
  apply MonoidHom.ext
  intro w
  apply MonoidHom.eq_of_eqOn_dense hx
  rintro _ ⟨i,rfl⟩
  have h:=qiR x hx hc hb (congrArg Subtype.val (congrFun he i))
  exact congrArg (fun f:qh (qj Q)=>Multiplicative.ofAdd (f.val w)) h
lemma qbh {b:ℕ} (x:Fin r→Q) (hx:Subgroup.closure (Set.range x)=⊤)
    (hc:qj Q≤ Subgroup.center Q) (hb:∀w:qj Q,w*w=1)
    (hw:Nat.card (qj Q)=2^b) (hr:r-1≤ b) :
    zT Q+(r-1).choose 2≤ r*b:=by
  obtain⟨e⟩:=E1G.L1.ql hb hw
  let P:=(qf7 x).range
  have hP:Module.finrank K P=b:=
    (LinearMap.finrank_range_of_inj (qiR x hx hc hb)).trans
      ((qc4 e).finrank_eq.symm.trans (zf b))
  let emb (a:qP Q):(wu P).ker:=⟨rows x a,qhX x hb a⟩
  have he:Function.Injective emb:=fun a b eq=>qjr x hx hc hb (congrArg Subtype.val eq)
  have comp:=Nat.card_le_card_of_injective emb he
  change Nat.card (Additive (qP Q))≤ Nat.card (wu P).ker at comp
  rw[Module.natCard_eq_pow_finrank (K:=K) (V:=Additive (qP Q)),
    Module.natCard_eq_pow_finrank (K:=K) (V:=(wu P).ker),Nat.card_zmod] at comp
  have dim:zT Q≤ Module.finrank K (wu P).ker:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp comp
  have sh:=qad P (v:=r-1) (hP▸hr)
  rw[hP] at sh
  have twice:2*((r-1).choose 2)=(r-2)*(r-1):=by
    rcases r with _|(_|r)
    · decide
    · decide
    · change 2*(r+1).choose 2=r*(r+1)
      simpa only [Nat.choose_one_right,Nat.mul_comm] using (Nat.add_one_mul_choose_eq r 1).symm
  omega
end E1.Si
end
section
namespace E1.Si
open K1 O1 O1.M1
open E1.J1 (qj)
open E1.C1.S1
open scoped commutatorElement
abbrev W (b:ℕ):=Multiplicative (V b)
structure Shape (m d σ:ℕ) where
  r:ℕ
  n:ℕ
  h:ℕ
  t:ℕ
  r_le:r≤σ
  n_le:n+σ≤ d
  ht_le:h+t≤ m
  rootOrder:Fin r→Fin (2^m)
  extOrder:Fin n→Fin (2^m)
  rootVec:Fin r→V d
  baseVec:Fin σ→V d
  extVec:Fin n→V d
def qfs {m d b σ} (S:Shape m d σ) (β:vl d b) (z:vn S.r):W b:=
  .ofAdd (β (S.rootVec z.1) (S.rootVec (qbO z)))
def qbX {m d b σ} (S:Shape m d σ) (β:vl d b):zi S.n σ→W b:=
  Sum.elim (fun p=>.ofAdd (β (S.extVec p.1) (S.baseVec p.2)))
    (fun z=>.ofAdd (β (S.extVec z.1) (S.extVec (qbO z))))
structure SimsFrame {m d b σ} (S:Shape m d σ) (β:vl d b) (E:FiniteGrp.{0}) where
  Q:FiniteGrp.{0}
  H:FiniteGrp.{0}
  root:ExtensionMark (W b) Q S.r
  central:root.incl.range≤ Subgroup.center Q
  rootPowers:∀i,∃v,root.x i^((S.rootOrder i).val+1)=root.incl v
  rootComms:∀z:vn S.r,⁅root.x z.1,root.x (qbO z)⁆=root.incl (qfs S β z)
  rootSize:(∏i,((S.rootOrder i).val+1))*Nat.card (W b)≤ Nat.card Q
  qsize:Nat.card Q=2^S.h
  hsize:Nat.card H=2^(S.h+S.t)
  π:H→*Q
  onto:Function.Surjective π
  kerFrattini:π.ker≤ frattini H
  kerSize:Nat.card π.ker≤2^S.t
  base:Fin σ→H
  gen:Subgroup.closure (Set.range base)=⊤
  classTwo:qj Q≤ Subgroup.center Q
  elementary:∀w:qj Q,w*w=1
  dimDerived:Nat.card (qj Q)=2^b
  ext:ExtensionMark H E S.n
  powers:Fin S.n→H
  comms:zi S.n σ→H
  patterns:∀z,π (comms z)=root.incl (qbX S β z)
  fits:wn ext base (fun i=>(S.extOrder i).val+1) powers comms
  size:(∏i,((S.extOrder i).val+1))*Nat.card H≤ Nat.card E
  tail:S.t≤ m-d-b
end E1.Si
end
section
namespace E1.Si
open O1 O1.M1 O1.B1
open E1.J1 (qj qc)
open E1G.L1 (sC ql)
structure Seed (G:Type) [Group G] [Finite G] (d b σ:ℕ) where
  p:G→*W d
  onto:Function.Surjective p
  ker:p.ker=sC G
  a:qj (z0 G)≃*W b
  β:qz d b σ
  compatible:∀x y,β.val (p x).toAdd (p y).toAdd=(a (qc (vQ G x) (vQ G y))).toAdd
  H:Subgroup G
  x:Fin σ→H
  generates:Subgroup.closure (Set.range x)=⊤
  derived:(commutator H).map H.subtype=commutator G
  subrank:Module.finrank K (ve (H.map p))=σ
lemma qhV {G:Type} [Group G] [Finite G] {d m:ℕ} (size:Nat.card G=2^m)
    (rank:Nat.card (G⧸sC G)=2^d):∃ b σ,d+b≤ m∧σ≤ d∧σ-1≤ b∧Nonempty (Seed G d b σ):=by
  classical
  have pg:=IsPGroup.of_card size
  let π:=QuotientGroup.mk' (sC G)
  have sq (v:G⧸sC G):v*v=1:=by
    obtain⟨w,rfl⟩:=QuotientGroup.mk'_surjective (sC G) v
    rw[←map_mul];exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)
  obtain⟨i⟩:=ql sq rank
  let p:=i.toMonoidHom.comp π
  have sp:=i.surjective.comp (QuotientGroup.mk'_surjective (sC G))
  have kp:p.ker=sC G:=by
    ext x
    change i (π x)=1↔x∈_
    rw[←i.map_one,i.injective.eq_iff];exact QuotientGroup.eq_one_iff _
  obtain⟨b,hb⟩:=((pg.to_quotient (qe G)).to_subgroup (qj (z0 G))).exists_card_eq
  obtain⟨a⟩:=ql (wW G).2 hb
  obtain⟨β,alt,full,spec⟩:=qeg p sp kp (vQ G) (QuotientGroup.mk'_surjective _)
    (wW G).1 a
  let prop (s:ℕ):=∃S:Submodule K (V d),valuesOn β S=⊤∧Module.finrank K S=s
  have ex:∃s,prop s:=⟨_,⊤,full,rfl⟩
  let σ:=Nat.find ex
  obtain⟨S,hS,hσ⟩:=Nat.find_spec ex
  have minimal (T:Submodule K (V d)) (hT:valuesOn β T=⊤):σ≤ Module.finrank K T:=
    Nat.find_min' ex ⟨T,hT,rfl⟩
  obtain⟨H,x,hx,hs⟩:=qgU p sp S
  have cov (u:S):∃x:H,(p x.val).toAdd=u.val:=by
    obtain⟨w,hw,eq⟩:=(show u.val∈ve (H.map p) from hs▸u.property)
    exact⟨⟨w,hw⟩,congrArg Multiplicative.toAdd eq⟩
  have hh:=qc7 pg p a β spec H S hS cov
  have sd:=minimal ⊤ full
  rw[finrank_top,Module.finrank_fin_fun] at sd
  obtain⟨T,hT,small⟩:=z6 β alt full
  have ss:=(minimal T hT).trans small
  rw[Module.finrank_fin_fun] at ss
  obtain⟨t,ht⟩:=(pg.to_subgroup (qe G)).exists_card_eq
  have bound:=qbC size p sp kp hb ht
  refine ⟨b,σ,by omega,sd,by omega,⟨?_,?_,?_,?_,?_,?_,H,?_,?_,hh,?_⟩⟩
  · exact p
  · exact sp
  · exact kp
  · exact a
  · exact⟨β,alt,full,⟨S,hS,hσ⟩,minimal⟩
  · exact spec
  · exact x ∘ (finCongr hσ).symm
  · rw[Set.range_comp,(finCongr hσ).symm.surjective.range_eq,Set.image_univ];exact hx
  · rw[hs];exact hσ
end E1.Si
end
section
namespace E1.Si
open K1 O1 O1.M1
open E1.J1 (qj qc)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {d b σ : ℕ} (C : Seed G d b σ)
noncomputable def Seed.headEquiv:qj (zq C.H)≃*W b:=
  (vO C.H C.derived).trans C.a
noncomputable def Seed.headIncl:W b→*zq C.H:=
  (qj (zq C.H)).subtype.comp C.headEquiv.symm.toMonoidHom
lemma Seed.headIncl_range:C.headIncl.range=qj (zq C.H):=by
  rw[Seed.headIncl,MonoidHom.range_comp,MonoidHom.range_eq_top_of_surjective _ C.headEquiv.symm.surjective,
    ←MonoidHom.range_eq_map,Subgroup.range_subtype]
lemma Seed.headIncl_value (v:W b):(C.headIncl v).val=(C.a.symm v).val:=by
  have e:=C.headEquiv.apply_symm_apply v
  change C.a (vO C.H C.derived (C.headEquiv.symm v))=v at e
  exact congrArg (fun z:qj (z0 G)=>z.val) (C.a.injective (e.trans (C.a.apply_symm_apply v).symm))
lemma Seed.compatible_of_lift (x y:G) (u:C.H) (e:u.val=⁅x,y⁆) :
    vf C.H u=C.headIncl (.ofAdd (C.β.val (C.p x).toAdd (C.p y).toAdd)):=by
  apply Subtype.ext
  rw[C.headIncl_value,C.compatible]
  change _=(C.a.symm (C.a (qc _ _))).val
  rw[C.a.symm_apply_apply]
  change vQ G u.val=⁅vQ G x,vQ G y⁆
  rw[e,map_commutatorElement]
lemma Seed.commutator_le:commutator G≤ C.H:=
  C.derived▸Subgroup.map_subtype_le _
lemma Seed.head_order:Nat.card (qj (zq C.H))=2^b:=by
  rw[Nat.card_congr C.headEquiv.toEquiv]
  change Nat.card (Fin b→ZMod 2)=_
  rw[Nat.card_fun,Nat.card_fin,Nat.card_zmod]
end E1.Si
end
section
namespace C2
open scoped commutatorElement
abbrev Cyc (n:ℕ):=Multiplicative (ZMod (2^n))
abbrev qdn {r:ℕ} (e:Fin r→ℕ):=(i:Fin r)→Cyc (e i)
def gen {r:ℕ} (e:Fin r→ℕ) (i:Fin r):qdn e:=
  Pi.mulSingle i (Multiplicative.ofAdd 1)
lemma qjD {r:ℕ} (e:Fin r→ℕ) (i:Fin r):gen e i^(2^(e i))=1:=by
  rw[gen,← Pi.mulSingle_pow]
  have h:(Multiplicative.ofAdd (1:ZMod (2^(e i))))^(2^(e i))=1:=by
    change (2^(e i))•(1:ZMod (2^(e i)))=0
    simp[nsmul_eq_mul]
  rw[h,Pi.mulSingle_one]
lemma qh5 {r:ℕ} (e:Fin r→ℕ):Subgroup.closure (Set.range (gen e))=⊤:=by
  apply top_unique
  intro v hv
  clear hv
  induction v using Pi.mulSingle_induction with
  | one=>exact Subgroup.one_mem _
  | mul x y hx hy=>exact Subgroup.mul_mem _ hx hy
  | mulSingle i x=>
    let j:=x.toAdd.val
    have hx:x=(Multiplicative.ofAdd (1:ZMod (2^(e i))))^j:=by
      change x.toAdd=j•(1:ZMod (2^(e i)))
      simp[j,nsmul_eq_mul]
    rw[hx,Pi.mulSingle_pow]
    exact Subgroup.pow_mem _ (show gen e i∈Subgroup.closure (Set.range (gen e)) from Subgroup.subset_closure ⟨i,rfl⟩) _
lemma qeA {r:ℕ} (e:Fin r→ℕ):Nat.card (qdn e)=2^(∑ i,e i):=by
  rw[Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _=>Nat.card_zmod _
namespace Data
abbrev Tor {s:ℕ} (k:ℕ) (b:Fin s→ℕ):={w:qdn b // w^(2^k)=1}
end Data
end C2
end
section
namespace C2
variable {d s : ℕ} (e : Fin d→ℕ) (b : Fin s→ℕ)
lemma qjy (k:ℕ) :
    Nat.card (Data.Tor k b)=2^(∑ i,min k (b i)):=by
  let f:Data.Tor k b ≃ ∀ i,(powMonoidHom (2^k):Cyc (b i)→*Cyc (b i)).ker:=
    { toFun:=fun w i=>⟨w.1 i,congrFun w.2 i⟩
      invFun:=fun w=>⟨fun i=>w i,funext (fun i=>(w i).2)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  rw[Nat.card_congr f,Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw[IsCyclic.card_powMonoidHom_ker]
  change (Nat.card (ZMod (2^(b i)))).gcd (2^k)=_
  rw[Nat.card_zmod]
  rcases le_total k (b i) with h|h
  · rw[min_eq_left h,Nat.gcd_eq_right (pow_dvd_pow 2 h)]
  · rw[min_eq_right h,Nat.gcd_eq_left (pow_dvd_pow 2 h)]
end C2
end
section
namespace C2
open E1G.L1
lemma qdr (A:Type*) [CommGroup A]:sC A=(powMonoidHom 2:A→*A).range:=by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact⟨a,sq a⟩
  · rintro _ ⟨u,rfl⟩
    exact Subgroup.subset_closure ⟨u,(sq u).symm⟩
lemma qfF {A:Type} [CommGroup A] {s:ℕ} {b:Fin s→ℕ}
    (f:A≃*qdn b) (hb:∀ i,0< b i) :
    Nat.card (sC A)*2^s=2^(∑ i,b i):=by
  let g:=(powMonoidHom 2:A→*A)
  let kerE:g.ker ≃ Data.Tor 1 b:=
    { toFun:=fun w=>⟨f w.val,by change (f w.val)^2=1;rw[←map_pow,show w.val^2=1 from w.2,map_one]⟩
      invFun:=fun w=>⟨f.symm w.val,by change (f.symm w.val)^2=1;rw[←map_pow,show w.val^2=1 from w.2,map_one]⟩
      left_inv:=by intro w;exact Subtype.ext (f.symm_apply_apply _)
      right_inv:=by intro w;exact Subtype.ext (f.apply_symm_apply _) }
  have hk:Nat.card g.ker=2^s:=by
    rw[Nat.card_congr kerE,qjy]
    have he (i:Fin s):min 1 (b i)=1:=min_eq_left (show 1≤ b i from hb i)
    simp[he]
  have h:=g.ker.index_mul_card
  rw[Subgroup.index_ker,hk,Nat.card_congr f.toEquiv,qeA] at h
  rw[qdr]
  exact h
end C2
end
section
namespace C2
lemma qdg (A:Type) [CommGroup A] [Finite A] {m:ℕ}
    (hc:Nat.card A=2^m) :
    ∃ (d:ℕ) (e:Fin d→ℕ),(∀ i,0< e i)∧(∑ i,e i)=m∧Nonempty (A≃*qdn e):=by
  classical
  obtain⟨ι,_,n,hn,⟨f⟩⟩:=CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hor:∏ i,n i=2^m:=by
    rw[←hc,Nat.card_congr f.toEquiv,Nat.card_pi]
    exact Finset.prod_congr rfl fun i _=>(Nat.card_zmod _).symm
  have pow (i:ι):∃ a≤ m,n i=2^a:=by
    apply (Nat.dvd_prime_pow Nat.prime_two).mp
    rw[←hor]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  let e' (i:ι):=(pow i).choose
  have hn' (i:ι):n i=2^(e' i):=(pow i).choose_spec.2
  let t:=Fintype.equivFin ι
  let e:=e' ∘ t.symm
  let reindex:((i:ι)→Multiplicative (ZMod (n i)))≃*
      ((j:Fin (Fintype.card ι))→Multiplicative (ZMod (n (t.symm j)))):=
    { Equiv.piCongrLeft' _ t with map_mul':=by intros;rfl }
  let factorIso:((j:Fin (Fintype.card ι))→Multiplicative (ZMod (n (t.symm j))))≃*qdn e:=
    MulEquiv.piCongrRight fun j=>by change Multiplicative (ZMod (n (t.symm j)))≃*Multiplicative (ZMod (2^(e' (t.symm j))));rw[hn']
  let h:=(f.trans reindex).trans factorIso
  refine ⟨_,e,?_,?_,⟨h⟩⟩
  · intro i
    have hni:=hn (t.symm i)
    rw[hn'] at hni
    change 0< e' _
    by_contra! he
    simp[Nat.eq_zero_of_le_zero he] at hni
  · apply Nat.pow_right_injective (by decide:1<2)
    change 2^(∑ i,e i)=2^m
    rw[←hc,Nat.card_congr h.toEquiv,qeA]
end C2
end
section
namespace E1.Si
open K1 C2 O1
open E1G.L1 (sC)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]
structure QuotientMark (H:Subgroup G) [H.Normal] (n:ℕ) where
  ord:Fin n→ℕ
  positive:∀i,0< ord i
  bounded:∀i,ord i≤ Nat.card G
  y:Fin n→G
  powers:∀i,y i^ord i∈H
  generates:adjoin H y=⊤
  size:(∏i,ord i)*Nat.card H=Nat.card G
  rank:(sC (G⧸H)).index=2^n
lemma v2 (hG:IsPGroup 2 G) (H:Subgroup G) [H.Normal] (hc:commutator G≤ H) :
    ∃n,Nonempty (QuotientMark H n):=by
  classical
  let q:=QuotientGroup.mk' H
  have sq:=QuotientGroup.mk'_surjective H
  let commutes (a b:G⧸H):a*b=b*a:=by
    obtain⟨u,rfl⟩:=sq a
    obtain⟨v,rfl⟩:=sq b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw[←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
  letI:CommGroup (G⧸H):={ (inferInstance:Group (G⧸H)) with mul_comm:=commutes }
  letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  obtain⟨m,hm⟩:=IsPGroup.iff_card.mp (hG.to_quotient H)
  obtain⟨n,e,he,hes,⟨f⟩⟩:=qdg (G⧸H) hm
  let π:=f.toMonoidHom.comp q
  have hπ:Function.Surjective π:=f.surjective.comp sq
  choose y hy using fun i=>hπ (gen e i)
  have hk:π.ker=H:=by
    rw[show π.ker=(f.toMonoidHom.ker).comap q from rfl,MonoidHom.ker_eq_bot _ f.injective,
      MonoidHom.comap_bot,QuotientGroup.ker_mk']
  have prod:(∏i,2^(e i))=H.index:=by rw[Finset.prod_pow_eq_pow_sum,hes,←hm];rfl
  have genc:adjoin H y=⊤:=by
    let A:=adjoin H y
    have im:A.map π=⊤:=by
      rw[←top_le_iff,←qh5 e,Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      refine ⟨y i,?_,hy i⟩
      exact le_sup_right (a:=H) (Subgroup.subset_closure ⟨i,rfl⟩)
    have h:=congrArg (Subgroup.comap π) im
    rw[Subgroup.comap_map_eq,Subgroup.comap_top,hk,sup_eq_left.mpr (show H≤ A from le_sup_left)] at h
    exact h
  have hidx:(sC (G⧸H)).index=2^n:=by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=sC (G⧸H)))
    rw[Subgroup.card_mul_index,hm,←hes]
    exact (qfF f he).symm
  refine ⟨n,⟨⟨(fun i=>2^(e i)),fun i=>Nat.two_pow_pos _,?_,y,?_,genc,prod▸H.index_mul_card,hidx⟩⟩⟩
  · intro i
    have hi:e i≤∑j,e j:=Finset.single_le_sum (f:=e) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.pow_le_pow_right (by decide:0<2) hi).trans ((hes▸hm.symm.le).trans (Nat.card_le_card_of_surjective q sq))
  · intro i
    rw[←hk,MonoidHom.mem_ker,map_pow,hy,qjD]
lemma qdx {d:ℕ} (hG:IsPGroup 2 G) (p:G→*Multiplicative (V d))
    (hp:Function.Surjective p) (hk:p.ker=sC G)
    (H:Subgroup G) [H.Normal] (hc:commutator G≤ H) :
    ∃ n,Nonempty (QuotientMark H n)∧n+Module.finrank K (ve (H.map p))=d:=by
  obtain⟨n,⟨M⟩⟩:=v2 hG H hc
  have hIdx:(H.map p).index=2^n:=by
    let q:=QuotientGroup.mk' H
    have sq:=QuotientGroup.mk'_surjective H
    rw[←M.rank,←K1.qn q sq,Subgroup.index_map,Subgroup.index_map,
      p.range_eq_top_of_surjective hp,q.range_eq_top_of_surjective sq]
    simp only[Subgroup.index_top,mul_one,q,QuotientGroup.ker_mk',hk,sup_comm]
  have hCard:Nat.card (H.map p)=2^(Module.finrank K (ve (H.map p))):=by
    change Nat.card (ve (H.map p))=_
    rw[Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod]
  refine ⟨n,⟨M⟩,Nat.pow_right_injective (by decide:1<2) ?_⟩
  change 2^(n+Module.finrank K (ve (H.map p)))=2^d
  rw[pow_add,←hIdx,←hCard,Subgroup.index_mul_card]
  change Nat.card (Fin d→ZMod 2)=_
  rw[Nat.card_fun,Nat.card_fin,Nat.card_zmod]
private lemma qcd {A:Type} [Group A] [Finite A] {r:ℕ} (x:Fin r→A)
    (hx:Subgroup.closure (Set.range x)=⊤):(sC A).index≤2^r:=by
  classical
  let H:=sC A
  let π:=QuotientGroup.mk' H
  have onto:=QuotientGroup.mk'_surjective H
  have hb (v:A⧸H):v^2=1:=by
    obtain⟨u,rfl⟩:=onto v
    rw[←map_pow,pow_two]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨u,rfl⟩)
  have inv (v:A⧸H):v⁻¹=v:=inv_eq_of_mul_eq_one_left (by rw[←pow_two];exact hb _)
  letI:CommGroup (A⧸H):={ (inferInstance:Group (A⧸H)) with
    mul_comm:=fun a b=>by rw[←inv (a*b),mul_inv_rev,inv,inv] }
  let y:=π ∘ x
  let T:=Finset.univ.image y
  have hT:(T:Set (A⧸H))=Set.range y:=by ext;simp[T]
  have hgen:Subgroup.closure (T:Set (A⧸H))=⊤:=by
    rw[hT,Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective π onto]
  have rank:Group.rank (A⧸H)≤ r:=(Group.rank_le hgen).trans (Finset.card_image_le.trans_eq (by simp))
  exact (Nat.le_of_dvd (Nat.two_pow_pos _) (card_dvd_exponent_pow_rank' _ hb)).trans (Nat.pow_le_pow_right (by decide) rank)
lemma qdz {r:ℕ} (hG:IsPGroup 2 G) (x:Fin r→G)
    (hx:Subgroup.closure (Set.range x)=⊤) (H:Subgroup G) [H.Normal] (hc:commutator G≤ H) :
    ∃ n,Nonempty (QuotientMark H n)∧n≤ r:=by
  obtain⟨n,⟨M⟩⟩:=v2 hG H hc
  let q:=QuotientGroup.mk' H
  have sq:=QuotientGroup.mk'_surjective H
  have gen:Subgroup.closure (Set.range (q ∘ x))=⊤:=by
    rw[Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective q sq]
  refine ⟨n,⟨M⟩,(Nat.pow_le_pow_iff_right (by decide:1<2)).mp ?_⟩
  rw[←M.rank]
  exact qcd _ gen
end E1.Si
end
section
namespace E1.Si
open K1 O1 O1.M1
open E1.J1 (qj qc)
open E1G.L1 (sC)
open scoped commutatorElement
lemma qgY {m d b σ:ℕ} (E:FiniteGrp.{0}) (size:Nat.card E=2^m)
    (C:Seed E d b σ):∃ S:Shape m d σ,Nonempty (SimsFrame S C.β.val E):=by
  classical
  let H:=C.H
  let Q:=zq H
  let π:=vf H
  have sp:=qcY H
  letI:H.Normal:=Subgroup.Normal.of_commutator_le E C.commutator_le
  have pg:=IsPGroup.of_card size
  have pH:=pg.to_subgroup H
  have pQ:=(pg.to_quotient (qe E)).to_subgroup Q
  have genQ:Subgroup.closure (Set.range (π ∘ C.x))=⊤:=by
    rw[Set.range_comp,←MonoidHom.map_closure,C.generates,Subgroup.map_top_of_surjective π sp]
  obtain⟨n,⟨ext⟩,ns⟩:=qdx pg C.p C.onto C.ker H C.commutator_le
  rw[C.subrank] at ns
  obtain⟨r,⟨root⟩,rs⟩:=qdz pQ (π ∘ C.x) genQ (commutator Q) le_rfl
  obtain⟨h,hQ⟩:=pQ.exists_card_eq
  obtain⟨t,ht⟩:=(pg.to_subgroup (qe E)).exists_card_eq
  have hs:Nat.card H=2^(h+t):=by
    rw[qhB π sp,qbB H C.derived,ht,hQ,pow_add]
  have hHm:h+t≤ m:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp (hs▸size▸Subgroup.card_le_card_group H)
  have hQm:Nat.card Q≤2^m:=(Nat.card_le_card_of_surjective π sp).trans (size▸Subgroup.card_le_card_group H)
  have hW:Nat.card (W b)=2^b:=by change Nat.card (Fin b→ZMod 2)=_;rw[Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have hb:Nat.card (qj (z0 E))=2^b:=(Nat.card_congr C.a.toEquiv).trans hW
  have mt:=qbC size C.p C.onto C.ker hb ht
  choose lift hlift using fun j=>sp (root.y j)
  let ro (j:Fin r):Fin (2^m):=⟨root.ord j-1,by have:=(root.bounded j).trans hQm;have:=root.positive j;omega⟩
  let xo (j:Fin n):Fin (2^m):=⟨ext.ord j-1,by have:=ext.bounded j;rw[size] at this;have:=ext.positive j;omega⟩
  have rord (j:Fin r):(ro j).val+1=root.ord j:=by change root.ord j-1+1=_;have:=root.positive j;omega
  have xord (j:Fin n):(xo j).val+1=ext.ord j:=by change ext.ord j-1+1=_;have:=ext.positive j;omega
  let S:Shape m d σ:=⟨r,n,h,t,rs,ns.le,hHm,ro,xo,fun i=>(C.p (lift i).val).toAdd,
    fun i=>(C.p (C.x i).val).toAdd,fun i=>(C.p (ext.y i)).toAdd⟩
  let R:ExtensionMark (W b) Q r:=⟨C.headIncl,root.y,by rw[C.headIncl_range];exact root.generates⟩
  let X:ExtensionMark H E n:=⟨H.subtype,ext.y,by rw[H.range_subtype];exact ext.generates⟩
  let comm (x y:E):H:=⟨⁅x,y⁆,C.commutator_le (qc x y).property⟩
  let c:zi n σ→H:=Sum.elim (fun z=>comm (ext.y z.1) (C.x z.2).val)
    (fun z=>comm (ext.y z.1) (ext.y (qbO z)))
  let v (j:Fin n):H:=⟨ext.y j^ext.ord j,ext.powers j⟩
  refine ⟨S,⟨⟨FiniteGrp.of Q,FiniteGrp.of H,R,?_,?_,?_,?_,hQ,hs,π,sp,?_,?_,C.x,C.generates,
    qa8 H,qcc H C.derived,C.head_order,X,v,c,?_,?_,?_,by change t≤ m-d-b;omega⟩⟩⟩
  · change C.headIncl.range≤ Subgroup.center Q
    rw[C.headIncl_range];exact qa8 H
  · intro i
    change ∃ v,root.y i^((ro i).val+1)=C.headIncl v
    rw[rord]
    obtain⟨v,hv⟩:=(C.headIncl_range▸root.powers i:root.y i^root.ord i∈C.headIncl.range)
    exact⟨v,hv.symm⟩
  · intro z
    change ⁅root.y z.1,root.y (qbO z)⁆=C.headIncl (.ofAdd (C.β.val _ _))
    rw[←hlift,←hlift,←map_commutatorElement]
    exact C.compatible_of_lift _ _ ⁅lift z.1,lift (qbO z)⁆ rfl
  · change (∏i,((ro i).val+1))*Nat.card (W b)≤ Nat.card Q
    simp only[rord,hW,←C.head_order]
    exact root.size.le
  · exact qbK H hs C.derived
  · exact ((qbB H C.derived).trans ht).le
  · intro z
    rcases z with z|z <;> exact C.compatible_of_lift _ _ _ rfl
  · refine ⟨fun i=>?_,fun _ _=>rfl,fun _=>rfl⟩
    change ext.y i^((xo i).val+1)=ext.y i^ext.ord i
    rw[xord]
  · change (∏i,((xo i).val+1))*Nat.card H≤ Nat.card E
    simpa only [xord] using ext.size.le
lemma qh3 {m d:ℕ} (E:FiniteGrp.{0}) (size:Nat.card E=2^m)
    (rank:Nat.card (E⧸sC E)=2^d) :
    ∃ b σ,d+b≤ m∧σ≤ d∧σ-1≤ b∧∃(β:qz d b σ)(S:Shape m d σ),
      Nonempty (SimsFrame S β.val E):=by
  obtain⟨b,σ,hd,hs,hb,⟨C⟩⟩:=qhV size rank
  obtain⟨S,frame⟩:=qgY E size C
  exact⟨b,σ,hd,hs,hb,C.β,S,frame⟩
end E1.Si
end
section
namespace E1.O2
open CategoryTheory
abbrev q4 (n:ℕ):=T1.oC n
noncomputable def qA {n:ℕ} (c:q4 n):FiniteGrp.{0}:=c.property.choose
lemma qbn {n:ℕ} (c:q4 n):Nat.card (qA c)=n:=c.property.choose_spec.1
end E1.O2
end
section
namespace E1.O2
open CategoryTheory
open scoped BigOperators
noncomputable instance classFintype (n:ℕ):Fintype (q4 n):=(T1.zW n).fintype
end E1.O2
end
section
namespace E1.P8
open O2
open E1.J1 (qa)
open E1G.L1
open scoped Classical
def qO (m d:ℕ):Prop:=
  1000*(2*m-3*d)≤2*d∧1000*(3*d-2*m)≤2*d
noncomputable def qu {m:ℕ} (c:q4 (2^m)):=
  Nat.log 2 (frattini (qA c)).index
end E1.P8
end
section
namespace E1.Si
open E1.O2 E1.P8 O1.M1
open E1G.L1 (sC qG)
lemma qgy {m:ℕ} (c:q4 (2^m)) :
    let d:=qu c
    ∃ b σ,d+b≤ m∧σ≤ d∧σ-1≤ b∧∃(β:qz d b σ)(S:Shape m d σ),
      Nonempty (SimsFrame S β.val (qA c)):=by
  let G:=qA c
  have hG:Nat.card G=2^m:=qbn c
  obtain⟨d,hd⟩:=((IsPGroup.of_card hG).to_quotient (frattini G)).exists_card_eq
  change (frattini G).index=2^d at hd
  have hd':qu c=d:=by
    change Nat.log 2 (frattini G).index=d
    rw[hd,Nat.log_pow (by decide:1<2)]
  dsimp only
  rw[hd']
  exact qh3 G hG (by rw[←qG hG];exact hd)
end E1.Si
end
section
namespace E1.Si
open K1 O1.M1
open scoped commutatorElement
lemma qdR (b:ℕ):Subgroup.closure (Set.range (bit:Fin b→W b))=⊤:=by
  apply top_unique
  intro v _
  rw[←qc9 v]
  exact word_mem (Subgroup.closure (Set.range (bit:Fin b→W b))) bit (fun i=>Subgroup.subset_closure ⟨i,rfl⟩) _
lemma qev {H Q:Type} [Group H] [Group Q] [Finite Q] {s:ℕ}
    (a:Fin s→H) (ha:Subgroup.closure (Set.range a)=⊤):Nat.card (H→*Q)≤ Nat.card Q^s:=by
  let ev (f:H→*Q) (i:Fin s):=f (a i)
  have inj:Function.Injective ev:=by
    intro f g eq
    apply MonoidHom.eq_of_eqOn_dense ha
    rintro _ ⟨i,rfl⟩
    exact congrFun eq i
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective ev inj
structure FixedPair {m d b σ} (S:Shape m d σ) (β:vl d b)
    (H Q E:FiniteGrp.{0}) where
  base:Fin σ→H
  gen:Subgroup.closure (Set.range base)=⊤
  π:H→*Q
  kerSize:Nat.card π.ker≤2^S.t
  incl:W b→*Q
  mark:ExtensionMark H E S.n
  pw:Fin S.n→H
  co:zi S.n σ→H
  pat:∀z,π (co z)=incl (qbX S β z)
  fits:wn mark base (fun i=>(S.extOrder i).val+1) pw co
  size:(∏i,((S.extOrder i).val+1))*Nat.card H≤ Nat.card E
def SimsFrame.overPair {m d b σ} {S:Shape m d σ} {β:vl d b} {E H Q:FiniteGrp.{0}}
    (D:SimsFrame S β E) (e:D.H≃*H) (v:D.Q≃*Q):FixedPair S β H Q E:=by
  let π:=v.toMonoidHom.comp (D.π.comp e.symm.toMonoidHom)
  have ke:D.π.ker.map e.toMonoidHom=π.ker:=by
    ext w
    constructor
    · rintro⟨x,hx,rfl⟩
      change v (D.π (e.symm (e x)))=1
      rw[e.symm_apply_apply,show D.π x=1 from hx,v.map_one]
    · intro hw
      refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
      apply v.injective
      exact (show v (D.π (e.symm w))=1 from hw).trans v.map_one.symm
  let z:ExtensionMark H E S.n:={
    incl:=D.ext.incl.comp e.symm.toMonoidHom
    x:=D.ext.x
    generate:=by
      change adjoin (D.ext.incl.comp e.symm.toMonoidHom).range D.ext.x=⊤
      rw[MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.symm.surjective,←MonoidHom.range_eq_map];exact D.ext.generate }
  refine ⟨e ∘ D.base,?_,π,?_,v.toMonoidHom.comp D.root.incl,z,e ∘ D.powers,e ∘ D.comms,?_,?_,?_⟩
  · change Subgroup.closure (Set.range (e.toMonoidHom ∘ D.base))=⊤
    rw[Set.range_comp,←MonoidHom.map_closure (f:=e.toMonoidHom),D.gen,←MonoidHom.range_eq_map,
      MonoidHom.range_eq_top];exact e.surjective
  · rw[←ke,Subgroup.card_map_of_injective e.injective];exact D.kerSize
  · intro j;change v (D.π (e.symm (e (D.comms j))))=v (D.root.incl _)
    rw[e.symm_apply_apply,D.patterns]
  · refine ⟨fun i=>?_,fun i j=>?_,fun z=>?_⟩
    · change D.ext.x i^_=D.ext.incl (e.symm (e (D.powers i)))
      simpa only [e.symm_apply_apply] using D.fits.1 i
    · change ⁅D.ext.x i,D.ext.incl (e.symm (e (D.base j)))⁆=D.ext.incl (e.symm (e (D.comms (.inl (i,j)))))
      simpa only [e.symm_apply_apply] using D.fits.2.1 i j
    · change ⁅_,_⁆=D.ext.incl (e.symm (e (D.comms (.inr z))))
      simpa only [e.symm_apply_apply] using D.fits.2.2 z
  · rw[←Nat.card_congr e.toEquiv];exact D.size
lemma qfg {I:Type} [Finite I] {m d b σ} {S:Shape m d σ} {β:vl d b}
    {H Q:FiniteGrp.{0}} (E:I→FiniteGrp.{0}) (D:∀i,FixedPair S β H Q (E i))
    (sep:∀i j,Nonempty (E i≃*E j)→i=j) :
    Nat.card I≤(Nat.card H^σ*(Nat.card Q^σ*Nat.card Q^b))*
      (Nat.card H^S.n*(2^S.t)^(S.n*σ+S.n*(S.n-1)/2)):=by
  classical
  cases isEmpty_or_nonempty I with
  | inl h=>simp
  | inr h=>
    let i0:=h.some
    let A:=(Fin σ→H)×(H→*Q)×(W b→*Q)
    let key (i:I):A:=((D i).base,(D i).π,(D i).incl)
    haveI:Finite (H→*Q):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
    haveI:Finite (W b→*Q):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have cov:Nat.card A≤ Nat.card H^σ*(Nat.card Q^σ*Nat.card Q^b):=by
      dsimp only[A]
      rw[Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (qev (D i0).base (D i0).gen)
        (qev bit (qdR b)))
    refine (P1.zh key _ (fun a=>?_)).trans (Nat.mul_le_mul_right _ cov)
    let F:={i:I // key i=a}
    by_cases hf:Nonempty F
    swap
    · haveI:IsEmpty F:=not_nonempty_iff.mp hf
      change Nat.card F≤_;simp
    let j:=hf.some
    have parts (i:F):(D i.val).base=(D j.val).base∧(D i.val).π=(D j.val).π∧(D i.val).incl=(D j.val).incl:=by
      have h:=i.property.trans j.property.symm
      exact⟨congrArg Prod.fst h,congrArg (fun z:A=>z.2.1) h,congrArg (fun z:A=>z.2.2) h⟩
    let pat:=(D j.val).incl ∘ qbX S β
    have step:=wB (fun i:F=>(E i.val:Type)) (fun i=>(D i.val).mark)
      (D j.val).base (D j.val).gen (fun i=>(S.extOrder i).val+1) (fun _=>Nat.succ_pos _)
      (D j.val).π pat (fun i=>(D i.val).pw) (fun i=>(D i.val).co)
      (fun i z=>by dsimp[pat];rw[←(parts i).2.1,←(parts i).2.2];exact (D i.val).pat z)
      (fun i=>by rw[←(parts i).1];exact (D i.val).fits)
      (fun i=>(D i.val).size) (fun i j e=>Subtype.ext (sep _ _ e))
    exact step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (D j.val).kerSize _))
end E1.Si
end
section
namespace E1.Si
open CategoryTheory K1 O1.M1
open E1.C1.S1
open E1.J1 (qj)
abbrev qbr:=Quotient (isIsomorphicSetoid FiniteGrp.{0})
abbrev cls (G:FiniteGrp.{0}):qbr:=Quotient.mk _ G
private lemma qhW {G H:FiniteGrp.{0}} (h:Nonempty (G≃*H)):cls G=cls H:=
  Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X:=G.toGrp) (Y:=H.toGrp) h.some)⟩
private noncomputable def qfx {G H:FiniteGrp.{0}} (h:cls G=cls H):G≃*H:=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Quotient.exact h).some).groupIsoToMulEquiv
lemma qc5 {I:Type} [Finite I] (X:I→FiniteGrp.{0}) {B M:ℕ}
    (keys:∀{P:Type} [Finite P] (f:P→I),(∀a b,Nonempty (X (f a)≃*X (f b))→a=b)→Nat.card P≤ B)
    (fiber:∀{P:Type} [Finite P] (f:P→I),Function.Injective f→∀ r:I,
      (∀a,Nonempty (X (f a)≃*X r))→Nat.card P≤ M):Nat.card I≤ B*M:=by
  classical
  let R:=Setoid.ker (fun i=>cls (X i))
  let P:=Quotient R
  let key:I→P:=Quotient.mk _
  have keybd:Nat.card P≤ B:=keys (fun c:P=>c.out) (fun a b h=>by
    have eq:key a.out=key b.out:=Quotient.sound (qhW h)
    simpa only [key,Quotient.out_eq] using eq)
  apply (P1.zh key M (fun p=>?_)).trans (Nat.mul_le_mul_right M keybd)
  apply fiber (fun a:{i:I // key i=p}=>a.val) Subtype.val_injective p.out
  intro a
  have e:key a.val=key p.out:=a.property.trans (Quotient.out_eq p).symm
  exact⟨qfx (Quotient.exact e)⟩
lemma qe5 {I:Type} [Finite I] {m d b σ} {S:Shape m d σ} {β:vl d b}
    (E:I→FiniteGrp.{0}) (D:∀i,SimsFrame S β (E i))
    (sep:∀i j,Nonempty ((D i).Q≃*(D j).Q)→i=j):Nat.card I≤2^(b*S.r):=by
  have h:=qd5 (fun i=>(D i).Q) (fun i=>(D i).root) bit (qdR b)
    (fun i=>(D i).central) (fun i=>(S.rootOrder i).val+1) (fun _=>Nat.succ_pos _) (qfs S β)
    (fun i=>(D i).rootPowers) (fun i=>(D i).rootComms) (fun i=>(D i).rootSize) sep
  exact h.trans_eq (by change (Nat.card (Fin b→ZMod 2))^S.r=_;rw[Nat.card_fun,Nat.card_fin,Nat.card_zmod,←pow_mul])
lemma qeB {I:Type} [Finite I] {m d b σ} {S:Shape m d σ} {β:vl d b}
    (E:I→FiniteGrp.{0}) (D:∀i,SimsFrame S β (E i)) {E₀:FiniteGrp.{0}} (A:SimsFrame S β E₀)
    (same:∀i,Nonempty ((D i).Q≃*A.Q))
    (sep:∀i j,Nonempty ((D i).H≃*(D j).H)→i=j) :
    Nat.card I≤2^(S.t*(σ*(σ+1)/2+zT A.Q)+σ*S.t.choose 2):=by
  classical
  let Q:=A.Q
  let T:=wk S.h S.t Q
  have fin:T.Finite:=(T1.zW (2^(S.h+S.t))).subset (by
    rintro _ ⟨G,sz,_,rfl⟩;exact⟨G,sz,rfl⟩)
  haveI:Finite T:=fin.to_subtype
  let key (i:I):T:=⟨cls (D i).H,(D i).H,(D i).hsize,⟨(same i).some.toMonoidHom.comp (D i).π,
    (same i).some.surjective.comp (D i).onto,by
      intro x hx
      apply (D i).kerFrattini
      apply (same i).some.injective
      exact (show (same i).some ((D i).π x)=1 from hx).trans (same i).some.map_one.symm⟩,rfl⟩
  have inj:Function.Injective key:=fun i j h=>sep i j ⟨qfx (congrArg Subtype.val h)⟩
  have keyBound:Nat.card I≤ T.ncard:=(Nat.card_le_card_of_injective _ inj).trans_eq (Nat.card_coe_set_eq ..)
  let a:Fin σ→Q:=A.π ∘ A.base
  have gen:Subgroup.closure (Set.range a)=⊤:=by
    dsimp[a]
    rw[Set.range_comp,←MonoidHom.map_closure,A.gen,←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
    exact A.onto
  have hi:=qap (FreeGroup.lift a) (MonoidHom.range_eq_top.mp ((FreeGroup.range_lift_eq_closure).trans gen))
    A.qsize A.classTwo S.t
  refine keyBound.trans (hi.trans ?_)
  calc
    _≤∏i∈Finset.range S.t,2^(σ*(σ+1)/2+zT Q+i*σ):=
      Finset.prod_le_prod' (fun _ _=>Nat.sub_le ..)
    _=_:=by
      rw[Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        ←Finset.sum_mul,Finset.sum_range_id,←Nat.choose_two_right,Nat.mul_comm (S.t.choose 2)]
      rfl
end E1.Si
end
section
namespace E1.G1
noncomputable def F (x:ℝ):=x^2*(1-x)/2
noncomputable def qbs (x y z w:ℝ):=
  x^2*(y+z-w)/2+x*y*w/2+(w*y-w^2/2)*z+w*z^2/2
noncomputable def zs (x y z w:ℝ):=
  x^2*(y+z-w)/2+(w*y-w^2/2)*z+w*z^2/2
lemma qjs (x:ℝ):2/27 - F x=(x-2/3)^2*(x+1/3)/2:=by unfold F;ring
lemma qi8 {x y z w:ℝ} (hs:x+y+z=1) (hx:3/5≤ x)
    (hy:0≤ y) (hz:0≤ z) (hw:0≤ w):qbs x y z w≤ F x:=by
  have hx0:0≤ x:=by linarith
  have hx1:x≤1:=by linarith
  have h:x/2-x^2+(1-3*x/2)*z-z^2/2-w*z/2≤0:=by
    nlinarith only [hx,mul_nonneg hx0 (sub_nonneg.mpr hx1),
      sq_nonneg (z-(1-3*x/2)),mul_nonneg hw hz]
  have hy':y=1-x-z:=by linarith
  unfold qbs F
  rw[hy']
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw h]
private lemma qix {x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hy:y≤2/3):F x≤ F y:=by
  have hy0:0≤ y:=hx.trans hxy
  have h₁:x^2+x*y+y^2≤3*y*(x+y)/2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤2*x+y by linarith)]
  have h₂:x^2+x*y+y^2≤ x+y:=by nlinarith only [h₁,mul_nonneg (show 0≤2-3*y by linarith) (add_nonneg hx hy0)]
  unfold F
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h₂)]
private noncomputable def qbp (x w:ℝ):=F x+w*(1-2*x)/2-w^2*(1-x)/2
private lemma qgJ {x y z w:ℝ} (hs:x+y+z=1) (hw:0≤ w)
    (hy:w≤ y):zs x y z w≤ qbp x w:=by
  have hz:z=1-x-y:=by linarith
  unfold zs qbp F
  rw[hz]
  nlinarith only [mul_nonneg (mul_nonneg hw (hw.trans hy)) (sub_nonneg.mpr hy)]
private lemma qhw {x w:ℝ} (hx:0≤ x) (hw:0≤ w) (hwx:w≤ x)
    (hx':x≤1/2):qbp x w≤1/16:=by
  by_cases hlow:x≤2/7
  · have base:0≤1-4*x+2*x^2:=by
      have h:0≤(2/7-x)*(4-2*(x+2/7)):=by
        apply mul_nonneg <;> linarith
      nlinarith only [h]
    have delta:0≤(1-2*x)-(1-x)*(w+x):=by
      nlinarith only [base,mul_nonneg (sub_nonneg.mpr hwx) (show 0≤1-x by linarith)]
    unfold qbp F
    nlinarith only [mul_nonneg (sub_nonneg.mpr hwx) delta,sq_nonneg (x-1/4)]
  · have xlo:2/7≤ x:=by linarith
    have b:0≤4*((x-1/2)^2+(1/2-x)*(3/14)+(3/14)^2)+2:=by
      nlinarith only [sq_nonneg (x-1/2),hx']
    have poly:0≤4*x^3-6*x^2+5*x-1:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr xlo) b]
    have bound:16*(1-x)*(qbp x w-1/16)≤0:=by
      unfold qbp F
      nlinarith only [mul_nonneg (show 0≤1-2*x by linarith) poly,
        sq_nonneg (2*(1-x)*w-(1-2*x))]
    by_contra! h
    exact (not_lt_of_ge bound) (mul_pos (by linarith) (sub_pos.mpr h))
lemma qju {x y z w:ℝ} (hs:x+y+z=1) (hx:0≤ x) (hhi:x≤3/5)
    (hw:0≤ w) (hwy:w≤ y) (hwx:w≤ x) (hz:0≤ z):zs x y z w≤9/125:=by
  by_cases hm:x≤1/2
  · exact ((qgJ hs hw hwy).trans (qhw hx hw hwx hm)).trans (by norm_num)
  · have ys:z=1-x-y:=by linarith
    have hb:zs x y z w≤ F x:=by
      have hneg:0≤ w*(2*x-1+y^2)+w^2*z:=by
        apply add_nonneg
        · apply mul_nonneg hw;nlinarith only [hm,sq_nonneg y]
        · exact mul_nonneg (sq_nonneg w) hz
      rw[ys] at hneg ⊢
      unfold zs F
      nlinarith only [hneg]
    have hf:=qix hx hhi (by norm_num:(3:ℝ)/5≤2/3)
    exact hb.trans (hf.trans (by norm_num [F]))
lemma qds {x y z w ε:ℝ} (hs:x+y+z=1) (hx:3/5≤ x)
    (hy:0≤ y) (hz:0≤ z) (hw:0≤ w) (hε:ε^2≤(x-2/3)^2) :
    qbs x y z w≤2/27-7*ε^2/15:=by
  have coef:(14:ℝ)/15≤ x+1/3:=by linarith
  have h₁:=mul_le_mul_of_nonneg_left coef (sq_nonneg (x-2/3))
  linarith only [qi8 hs hx hy hz hw,qjs x,hε,h₁]
end E1.G1
end
section
namespace E1.G1
def zA (d b u q:ℕ):ℕ:=
  (b-q)*d.choose 2+(d.choose 2)*u+(q*b-q.choose 2)*u+q*u.choose 2
private lemma qiY {m d:ℕ} (hm:0< m)
    (out:¬(1000*(2*m-3*d)≤2*d∧1000*(3*d-2*m)≤2*d)) :
    (1/3000:ℝ)^2≤((d:ℝ)/m-2/3)^2:=by
  have hmR:(0:ℝ)< m:=by exact_mod_cast hm
  have split:3000*d+ m≤2000*m∨2000*m+m≤3000*d:=by omega
  rcases split with h|h
  · have hR:3000*(d:ℝ)+m≤2000*m:=by exact_mod_cast h
    have low:(d:ℝ)/m≤2/3-1/3000:=(div_le_iff₀ hmR).mpr (by linarith)
    nlinarith only [mul_nonneg (show 0≤2/3-(d:ℝ)/m-1/3000 by linarith)
      (show 0≤2/3-(d:ℝ)/m+1/3000 by linarith)]
  · have hR:2000*(m:ℝ)+m≤3000*d:=by exact_mod_cast h
    have high:(2/3+1/3000:ℝ)≤ d/m:=(le_div_iff₀ hmR).mpr (by linarith)
    nlinarith only [mul_nonneg (show 0≤(d:ℝ)/m-2/3-1/3000 by linarith)
      (show 0≤(d:ℝ)/m-2/3+1/3000 by linarith)]
lemma qb8 {m d b u q:ℕ} (hm:0< m) (sum:d+b+u=m)
    (hqb:q≤ b) (hqd:q≤ d)
    (out:¬(1000*(2*m-3*d)≤2*d∧1000*(3*d-2*m)≤2*d)) :
    27*100000000*zA d b u q+27*m^3≤2*100000000*m^3:=by
  have hmR:(0:ℝ)< m:=by exact_mod_cast hm
  let x:ℝ:=d/m
  let y:ℝ:=b/m
  let z:ℝ:=u/m
  let w:ℝ:=q/m
  have hh:x+y+z=1:=by
    have H:(d:ℝ)+b+u=m:=by exact_mod_cast sum
    dsimp[x,y,z];rw[←add_div,←add_div,H,div_self hmR.ne']
  have hx:0≤ x:=by dsimp[x];positivity
  have hy:0≤ y:=by dsimp[y];positivity
  have hz:0≤ z:=by dsimp[z];positivity
  have hw:0≤ w:=by dsimp[w];positivity
  have hwx:w≤ x:=div_le_div_of_nonneg_right (by exact_mod_cast hqd) hmR.le
  have hwy:w≤ y:=div_le_div_of_nonneg_right (by exact_mod_cast hqb) hmR.le
  have upper:zs x y z w≤2/27-1/100000000:=by
    by_cases hi:3/5≤ x
    · have h:=qds hh hi hy hz hw (qiY hm out)
      have leweak:zs x y z w≤ qbs x y z w:=by
        unfold zs qbs
        nlinarith only [mul_nonneg (mul_nonneg hx hy) hw]
      linarith
    · have h:=qju hh hx (le_of_not_ge hi) hw hwy hwx hz
      linarith
  have scale:zs x y z w*(m:ℝ)^3 =
      (d:ℝ)^2*(b+u-q)/2+((q:ℝ)*b-(q:ℝ)^2/2)*u+(q:ℝ)*u^2/2:=by
    dsimp[x,y,z,w,zs]
    field_simp[hmR.ne']
  have small:(zA d b u q:ℝ)≤ zs x y z w*(m:ℝ)^3:=by
    have qq:q.choose 2≤ q*b:=by
      rw[Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hqb))
    rw[scale,zA]
    push_cast [Nat.cast_sub hqb,Nat.cast_sub qq,Nat.cast_choose_two]
    nlinarith only [mul_nonneg (show 0≤(b:ℝ)-q by exact sub_nonneg.mpr (by exact_mod_cast hqb))
      (Nat.cast_nonneg d (α:=ℝ)),mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) (Nat.cast_nonneg u (α:=ℝ))]
  have bnd:=mul_le_mul_of_nonneg_right upper (show 0≤(m:ℝ)^3 by positivity)
  have ans:27*100000000*(zA d b u q:ℝ)+27*(m:ℝ)^3≤2*100000000*(m:ℝ)^3:=by
    linarith only [small,bnd]
  exact_mod_cast ans
end E1.G1
end
section
namespace E1.G1
private lemma qgG (a b:ℕ) :
    (a+b).choose 2=a.choose 2+a*b+b.choose 2:=by
  induction b with
  | zero=>simp
  | succ b ih=>
    rw[Nat.add_succ,Nat.choose_succ_succ,Nat.choose_succ_succ b,
      Nat.choose_one_right,Nat.choose_one_right,ih]
    ring
lemma qda {m d b σ n q ν t u:ℕ} (hdb:d+b≤ m)
    (hu:u=m-d-b) (ht:t≤ u) (hn:n+σ≤ d) (hq:q=σ-1) (hb:q≤ b)
    (hν:ν+q.choose 2≤σ*b) :
    t*(σ*(σ+1)/2+ν)+σ*t.choose 2+t*(n*σ+n.choose 2)≤
      d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+4*m^2:=by
  have choose_bound (a:ℕ):a.choose 2≤ a*a:=by
    rw[Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have qsub:q.choose 2≤ q*b:=(choose_bound q).trans (Nat.mul_le_mul_left q hb)
  have hσ:σ≤ q+1:=by omega
  have hs:σ*b≤ q*b+b:=by simpa [Nat.add_mul] using Nat.mul_le_mul_right b hσ
  have nu:ν≤ q*b-q.choose 2+b:=by omega
  have tr:σ*(σ+1)/2=σ.choose 2+σ:=by
    calc
      _=(σ+1).choose 2:=by rw[Nat.choose_two_right];simp[Nat.mul_comm]
      _=_:=by rw[Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  have bin:=Nat.choose_le_choose 2 hn
  rw[qgG] at bin
  have block:σ*(σ+1)/2+(n*σ+n.choose 2)≤ d.choose 2+σ:=by rw[tr];omega
  have uM:u≤ m:=by omega
  have dM:σ≤ m:=by omega
  have tM:=ht.trans uM
  have bM:b≤ m:=by omega
  have tσ:=Nat.mul_le_mul tM dM
  have tb:=Nat.mul_le_mul tM bM
  have tu:=Nat.choose_le_choose 2 ht
  have uu:=(choose_bound u).trans (Nat.mul_le_mul uM uM)
  have hw:=Nat.mul_le_mul hσ tu
  have p₁:=Nat.mul_le_mul_left t block
  have p₂:=Nat.mul_le_mul_left t nu
  have dt:=Nat.mul_le_mul_left (d.choose 2) ht
  have qt:=Nat.mul_le_mul_left (q*b-q.choose 2) ht
  nlinarith only [p₁,p₂,tσ,tb,hw,uu,dt,qt]
end E1.G1
end
section
namespace E1.Si
open K1 O1.M1 E1.C1.S1
open G1
lemma qe2 {I:Type} [Finite I] {m d b σ} {S:Shape m d σ} {β:vl d b}
    (E:I→FiniteGrp.{0}) (D:∀i,SimsFrame S β (E i)) (hdb:d+b≤ m) (hq:σ-1≤ b)
    (sep:∀i j,Nonempty (E i≃*E j)→i=j) :
    let t:=m-d-b
    Nat.card I≤2^(d.choose 2*t+((σ-1)*b-(σ-1).choose 2)*t+(σ-1)*t.choose 2+9*m^2):=by
  classical
  cases isEmpty_or_nonempty I with
  | inl h=>simp
  | inr h=>
    let q:=σ-1
    let u:=m-d-b
    let L:=σ*b-q.choose 2
    let head:=S.t*(σ*(σ+1)/2+L)+σ*S.t.choose 2
    let extra:=S.t*(S.n*σ+S.n.choose 2)
    have hl:L+q.choose 2≤σ*b:=by
      have ch:q.choose 2≤ q*b:=by
        rw[Nat.choose_two_right]
        exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hq))
      dsimp only[L];rw[Nat.sub_add_cancel (ch.trans (Nat.mul_le_mul_right b (Nat.sub_le σ 1)))]
    have hd:d≤ m:=by omega
    have hb:b≤ m:=by omega
    have hs:σ≤ m:=by have:=S.n_le;omega
    have hn:S.n≤ m:=by have:=S.n_le;omega
    have cost:=qda hdb (u:=u) rfl (D h.some).tail S.n_le (q:=q) rfl hq hl
    have total:Nat.card I≤2^(m^2)*(2^head*2^(4*m^2+extra)):=by
      apply qc5 (fun i=>(D i).Q)
      · intro P _ f separated
        exact (qe5 (fun i=>E (f i)) (fun i=>D (f i)) separated).trans
          (Nat.pow_le_pow_right (by decide) (by simpa only [pow_two] using Nat.mul_le_mul hb (S.r_le.trans hs)))
      · intro P _ f hf r same
        apply qc5 (fun i:P=>(D (f i)).H)
        · intro J _ g disj
          have bnd:=qeB (fun i:J=>E (f (g i))) (fun i=>D (f (g i))) (D r) (fun i=>same (g i)) disj
          have gen:Subgroup.closure (Set.range ((D r).π ∘ (D r).base))=⊤:=by
            rw[Set.range_comp,←MonoidHom.map_closure,(D r).gen,←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
            exact (D r).onto
          have cap:=qbh _ gen (D r).classTwo (D r).elementary (D r).dimDerived hq
          have bound:zT (D r).Q≤ L:=by dsimp[L,q];omega
          exact bnd.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)) _))
        · intro J _ g hg s sameH
          let H:=(D (f s)).H
          let Q:=(D r).Q
          let M (i:J):FixedPair S β H Q (E (f (g i))):=
            (D (f (g i))).overPair (sameH i).some (same (g i)).some
          have ext:=qfg (fun i=>E (f (g i))) M (fun i j e=>hg (hf (sep _ _ e)))
          have cH:Nat.card H≤2^m:=(D (f s)).hsize.le.trans (Nat.pow_le_pow_right (by decide) S.ht_le)
          have cQ:Nat.card Q≤2^m:=(D r).qsize.le.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right ..).trans S.ht_le))
          have field {X l:ℕ} (a:X≤2^m) (c:l≤ m):X^l≤2^(m^2):=by
            refine (Nat.pow_le_pow_left a _).trans ?_;rw[←pow_mul,pow_two];exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ c)
          have rem:(2^S.t)^(S.n*σ+S.n*(S.n-1)/2)=2^extra:=by rw[←pow_mul,←Nat.choose_two_right]
          apply ext.trans
          rw[rem]
          refine (Nat.mul_le_mul (Nat.mul_le_mul (field cH hs) (Nat.mul_le_mul (field cQ hs) (field cQ hb)))
              (Nat.mul_le_mul_right _ (field cH hn))).trans_eq ?_
          simp only[←pow_add]
          congr 1;ring
    refine total.trans ?_
    rw[←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change m^2+(head+(4*m^2+extra))≤_
    dsimp only[head,extra,u,q,L] at *
    omega
end E1.Si
end
section
namespace E1.Si
open O1
private abbrev qhI (m d σ:ℕ):=Fin (σ+1)×Fin (d+1)×Fin (m+1)×Fin (m+1)
private abbrev qhk (m d σ:ℕ) (v:qhI m d σ):=
  (Fin v.1.val→Fin (2^m))×(Fin v.2.1.val→Fin (2^m))×
  (Fin v.1.val→V d)×(Fin σ→V d)×(Fin v.2.1.val→V d)
private abbrev qjp (m d σ:ℕ):=(v:qhI m d σ)×qhk m d σ v
private def qdS {m d σ:ℕ} (x:Shape m d σ):qjp m d σ:=
  ⟨(⟨x.r,by have:=x.r_le;omega⟩,⟨x.n,by have:=x.n_le;omega⟩,
    ⟨x.h,by have:=x.ht_le;omega⟩,⟨x.t,by have:=x.ht_le;omega⟩),
    x.rootOrder,x.extOrder,x.rootVec,x.baseVec,x.extVec⟩
private def qdX {m d σ:ℕ} (v:qjp m d σ):Option (Shape m d σ):=
  if hn:v.1.2.1.val+σ≤ d then
    if ht:v.1.2.2.1.val+v.1.2.2.2.val≤ m then
      some ⟨v.1.1.val,v.1.2.1.val,v.1.2.2.1.val,v.1.2.2.2.val,by have:=v.1.1.isLt;omega,hn,ht,
        v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
    else none
  else none
private lemma qft {m d σ:ℕ} (x:Shape m d σ):qdX (qdS x)=some x:=by
  cases x with
  | mk r n h t hr hn ht a b c e f=>simp[qdS,qdX,hn,ht]
private lemma qgg {m d σ:ℕ}:Function.Injective (@qdS m d σ):=by
  intro x y h
  exact Option.some.inj ((qft x).symm.trans ((congrArg qdX h).trans (qft y)))
instance (m d σ:ℕ):Finite (Shape m d σ):=Finite.of_injective qdS qgg
lemma qiq {m d σ:ℕ} (hs:σ≤ d) (hd:d≤ m) :
    Nat.card (Shape m d σ)≤2^(10*m^2+10):=by
  classical
  have qaj:=Nat.card_le_card_of_injective (@qdS m d σ) qgg
  apply qaj.trans
  rw[Nat.card_sigma]
  have per (v:qhI m d σ):Nat.card (qhk m d σ v)≤2^(5*m^2):=by
    have r:v.1.val≤ m:=by have:=v.1.isLt;omega
    have n:v.2.1.val≤ m:=by have:=v.2.1.isLt;omega
    have s:=hs.trans hd
    simp only[qhk,Nat.card_prod,Nat.card_fun,Nat.card_fin,V,K,Nat.card_zmod,
      ←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.mul_le_mul (le_refl m) r,Nat.mul_le_mul (le_refl m) n,
      Nat.mul_le_mul hd r,Nat.mul_le_mul hd s,Nat.mul_le_mul hd n]
  apply (Finset.sum_le_sum (g:=fun _=>2^(5*m^2)) (fun v _=>per v)).trans
  rw[Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,nsmul_eq_mul]
  have n:m+1≤2^m:=Nat.lt_two_pow_self
  have b:Nat.card (qhI m d σ)≤2^(4*m):=by
    simp only[qhI,Nat.card_prod,Nat.card_fin]
    calc
      _≤2^m*(2^m*(2^m*2^m)):=Nat.mul_le_mul ((Nat.add_le_add_right (hs.trans hd) 1).trans n)
        (Nat.mul_le_mul ((Nat.add_le_add_right hd 1).trans n) (Nat.mul_le_mul n n))
      _=_:=by rw[←pow_add,←pow_add,←pow_add];congr 1;omega
  apply (Nat.mul_le_mul_right _ b).trans
  rw[←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.le_self_pow (by decide:2≠0) m]
end E1.Si
end
section
namespace E1.Si
open O1.M1 G1
open O1 (V K)
lemma qd4 {I:Type} [Finite I] {m d b σ} (E:I→FiniteGrp.{0})
    (frames:∀i,∃(β:qz d b σ) (S:Shape m d σ),Nonempty (SimsFrame S β.val (E i)))
    (hdb:d+b≤ m) (hs:σ≤ d) (hq:σ-1≤ b) (sep:∀i j,Nonempty (E i≃*E j)→i=j) :
    Nat.card I≤2^(zA d b (m-d-b) (σ-1)+13*(m.sqrt+1)*m^2+19*m^2+19):=by
  classical
  letI:Finite (V d→ₗ[K]V b):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:Finite (vl d b):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI:Finite (qz d b σ):=inferInstanceAs (Finite (Subtype _))
  choose β S H using frames
  let key (i:I):qz d b σ×Shape m d σ:=(β i,S i)
  let q:=σ-1
  let u:=m-d-b
  let P:=d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+9*m^2
  have total:=P1.zh key (2^P) (fun a=>by
    let F:={i:I // key i=a}
    have D (i:F):SimsFrame a.2 a.1.val (E i.val):=by
      have eq:=i.property
      have eb:β i.val=a.1:=congrArg Prod.fst eq
      have es:S i.val=a.2:=congrArg Prod.snd eq
      rw[←eb,←es];exact (H i.val).some
    exact qe2 (fun i:F=>E i.val) D hdb hq (fun i j e=>Subtype.ext (sep _ _ e)))
  have hd:d≤ m:=by omega
  have hb:b≤ m:=by omega
  rw[Nat.card_prod] at total
  refine total.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (qfO hd hb) (qiq hs hd))).trans ?_)
  rw[←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  dsimp[P,q,u,zA]
  omega
end E1.Si
end
section
namespace E1.G1
open Filter
private lemma qfk (C J:ℕ):∀ᶠ m:ℕ in atTop,
    J*(13*(m.sqrt+1)*m^2+C*m^2+C+3*m)≤ m^3:=by
  let B:=J*(29+2*C)
  filter_upwards [eventually_ge_atTop (max 1 (B*B))] with m hm
  have h1:1≤ m:=(le_max_left _ _).trans hm
  have hs:1≤ m.sqrt:=Nat.le_sqrt.mpr h1
  have big:B≤ m.sqrt:=Nat.le_sqrt.mpr ((le_max_right _ _).trans hm)
  have self:=(Nat.mul_le_mul_right m.sqrt big).trans (Nat.sqrt_le m)
  have cap:=Nat.mul_le_mul_right (m^2) self
  have mq:1≤ m^2:=Nat.one_le_pow _ _ h1
  have mq':m≤ m^2:=by nlinarith only [Nat.mul_le_mul_right m h1]
  have error:13*(m.sqrt+1)*m^2+C*m^2+C+3*m≤(29+2*C)*m.sqrt*m^2:=by
    have h:=Nat.mul_le_mul_right (m^2) (Nat.mul_le_mul_left (16+2*C) hs)
    have c:=Nat.mul_le_mul_left C mq
    nlinarith only [h,c,mq']
  have h:=Nat.mul_le_mul_left J error
  dsimp[B] at cap
  nlinarith only [cap,h]
lemma qdc (C:ℕ) :
    ∀ᶠ m:ℕ in atTop,
    ∀ {I:Type} [Fintype I] (f:I→ℕ),
      Fintype.card I≤(m+1)^3→
      (∀i,f i=0∨∃d b u q,d+b+u=m∧q≤ b∧q≤ d∧
        ¬(1000*(2*m-3*d)≤2*d∧1000*(3*d-2*m)≤2*d)∧
        f i≤2^(zA d b u q+13*(m.sqrt+1)*m^2+C*m^2+C))→
      (∑i,f i)^(27*100000000)*2^(m^3)≤2^(2*100000000*m^3):=by
  filter_upwards [qfk C (27*100000000),eventually_ge_atTop 1] with m hm h1
  classical
  intro I _ f card price
  cases isEmpty_or_nonempty I with
  | inl h=>simp
  | inr h=>
    obtain⟨i,_,maxi⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have size:∑i,f i≤2^(3*m)*f i:=by
      have sum:=Finset.sum_le_card_nsmul Finset.univ f (f i) maxi
      rw[Finset.card_univ,nsmul_eq_mul] at sum
      have bound:=Nat.pow_le_pow_left (show m+1≤2^m from Nat.lt_two_pow_self) 3
      rw[←pow_mul,Nat.mul_comm m] at bound
      exact sum.trans (Nat.mul_le_mul_right _ (card.trans bound))
    rcases price i with zero|⟨d,b,u,q,total,qb,qd,out,pr⟩
    · rw[zero,Nat.mul_zero] at size
      simp[Nat.le_zero.mp size]
    · have single:=qb8 h1 total qb qd out
      have tot:=size.trans (Nat.mul_le_mul_left _ pr)
      rw[←pow_add] at tot
      apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tot _)).trans
      rw[←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [single,hm]
end E1.G1
end
section
namespace E1.Si
open O2 P8 G1 Filter
private lemma qgN {m:ℕ} (a b:q4 (2^m)) (e:Nonempty (qA a≃*qA b)):a=b:=by
  apply Subtype.ext
  rw[←a.property.choose_spec.2,←b.property.choose_spec.2]
  apply Quotient.sound
  exact⟨CategoryTheory.InducedCategory.isoMk (F:=FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X:=(qA a).toGrp) (Y:=(qA b).toGrp) e.some)⟩
lemma qip:∀ᶠ m:ℕ in atTop,
    (Nat.card {c:q4 (2^m) // ¬qO m (qu c)})^(27*100000000) *
      2^(m^3)≤2^(2*100000000*m^3):=by
  classical
  filter_upwards [qdc 19] with m bound
  let I:={c:q4 (2^m) // ¬qO m (qu c)}
  let J:=Fin (m+1)×Fin (m+1)×Fin (m+1)
  let d (i:I):=qu i.val
  choose b σ db sd qb frames using fun i:I=>qgy i.val
  let key (i:I):J:=(⟨d i,by have:=db i;change d i+b i≤ m at this;omega⟩,
    ⟨b i,by have:=db i;omega⟩,⟨σ i,by have:=sd i;have:=db i;omega⟩)
  let C (j:J):={i:I // key i=j}
  let f (j:J):=Nat.card (C j)
  have partition:Nat.card I=∑j:J,f j:=by
    rw[←Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv key)).symm
  change (Nat.card I)^_*_≤_
  rw[partition]
  apply bound f (by dsimp[J];simp[pow_succ,Nat.mul_assoc])
  intro j
  by_cases hj:Nonempty (C j)
  swap
  · left
    haveI:IsEmpty (C j):=not_nonempty_iff.mp hj
    exact Nat.card_of_isEmpty
  right
  let r:=hj.some.val
  have parts (i:C j):d i.val=d r∧b i.val=b r∧σ i.val=σ r:=by
    have eq:=i.property.trans hj.some.property.symm
    exact⟨congrArg (fun k:J=>k.1.val) eq,congrArg (fun k:J=>k.2.1.val) eq,congrArg (fun k:J=>k.2.2.val) eq⟩
  have s:σ r≤ d r:=sd r
  have sum:d r+b r≤ m:=db r
  refine ⟨d r,b r,m-d r-b r,σ r-1,by omega,qb r,by omega,r.property,?_⟩
  let e:=(Fintype.equivFin (C j)).symm
  change Nat.card (C j)≤_
  rw[←Nat.card_congr e]
  refine qd4 (fun i=>qA (e i).val.val) ?_ sum s (qb r) ?_
  · intro i
    rw[←(parts (e i)).1,←(parts (e i)).2.1,←(parts (e i)).2.2]
    exact frames (e i).val
  · intro i k h
    exact e.injective (Subtype.ext (Subtype.ext (qgN _ _ h)))
end E1.Si
end
namespace E1.Si
open Filter O2 P8
lemma qaT:∀ᶠ m:ℕ in atTop,∀ C:Set (q4 (2^m)),
    (∀c∈C,¬qO m (qu c))→
    (4*C.ncard)^27*2^(9*m^2)≤2^(2*m^3):=by
  classical
  filter_upwards [qip,eventually_ge_atTop (100*100000000)] with m cap hm
  intro C hc
  let X:={c:q4 (2^m) // ¬qO m (qu c)}
  let emb:C→X:=fun c=>⟨c.val,hc c.val c.property⟩
  have sub:C.ncard≤ Nat.card X:=by
    rw[←Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective emb (fun _ _ e=>Subtype.ext (congrArg (fun v:X=>v.val) e))
  have cost:(54+9*m^2)*100000000≤ m^3:=by
    have h1:1≤ m^2:=Nat.one_le_pow _ _ (by omega)
    have big:=Nat.mul_le_mul_right (m^2) hm
    nlinarith only [h1,big]
  apply (Nat.pow_le_pow_iff_left (by decide:100000000≠0)).mp
  calc
    _=C.ncard^(27*100000000)*2^((54+9*m^2)*100000000):=by
      have z:(4*C.ncard)^27*2^(9*m^2)=C.ncard^27*2^(54+9*m^2):=by
        rw[mul_pow,pow_add]
        rw[Nat.mul_comm (4^27),Nat.mul_assoc]
        rfl
      rw[z,mul_pow,←pow_mul,←pow_mul]
    _≤(Nat.card X)^(27*100000000)*2^(m^3):=
      Nat.mul_le_mul (Nat.pow_le_pow_left sub _) (Nat.pow_le_pow_right (by decide) cost)
    _≤2^(2*100000000*m^3):=cap
    _=_:=by rw[←pow_mul];congr 1;ring
end E1.Si
section
namespace E1.P1
open CategoryTheory
lemma qaX {A C:Type*} [Finite A] [Finite C] {n:ℕ}
    (X:A→FiniteGrp.{0}) (hN:∀ a,Nat.card (X a)=n)
    (code:∀ a b:A,(X a≃*X b)→C)
    (sep:∀ (a b r:A) (e:X a≃*X r) (f:X b≃*X r),
      code a r e=code b r f→a=b) :
    Nat.card A≤ Erdos1160.g n*Nat.card C:=by
  classical
  let classOf (a:A):T1.oC n:=⟨Quotient.mk _ (X a),X a,hN a,rfl⟩
  let:Finite (T1.oC n):=(T1.zW n).to_subtype
  apply zh classOf (Nat.card C)
  intro c
  let F:={a:A // classOf a=c}
  by_cases hn:Nonempty F
  · let r:=Classical.choice hn
    have sameClass (a:F):Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val):=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a:F):X a.val≃*X r.val:=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let qf8 (a:F):C:=code a.val r.val (transport a)
    exact Nat.card_le_card_of_injective qf8 (fun {a b} h=>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty:IsEmpty F:=not_nonempty_iff.mp hn
    change Nat.card F≤ Nat.card C
    simp
end E1.P1
namespace E1G.BE
open scoped commutatorElement
private lemma qcU {s:ℕ} (w:Fin s→ZMod 2):w+w=0:=by
  funext i
  have h:∀ z:ZMod 2,z+z=0:=by decide
  exact h (w i)
lemma qaR {V:Type*} [AddCommGroup V] {s:ℕ}
    {B:V→+V→+(Fin s→ZMod 2)} {a b:BE B} (h:a.base=b.base) :
    a*a=b*b:=by
  apply BE.ext
  · simp only[qjt,h]
  · simp only[mul_fiber,qcU,zero_add,h]
lemma v4 {V W:Type*} [AddCommGroup V] [AddCommGroup W]
    {B:V→+V→+W} {a b c d:BE B}
    (hac:a.base=c.base) (hbd:b.base=d.base) :
    ⁅a,b⁆=⁅c,d⁆:=by
  rw[q6,q6,hac,hbd]
end E1G.BE
open scoped BigOperators commutatorElement
open scoped commutatorElement
namespace E1G.F1
abbrev V (d:ℕ):=Fin d→ZMod 2
abbrev Slot (d s:ℕ):=(Σ i:Fin d,Fin i.val)⊕Fin (d-s)
abbrev wL (d s:ℕ):=Slot d s→V s
variable {d s : ℕ}
def qD {k:ℕ} (i:Fin k):V k:=Pi.single i 1
def vd (t:wL d s) (i j:Fin d):V s:=
  if h:j< i then t (.inl ⟨i,⟨j.val,h⟩⟩)
  else if i=j then
    if hl:i.val< s then qD ⟨i.val,hl⟩
    else t (.inr ⟨i.val - s,by have:=i.isLt;omega⟩)
  else 0
lemma qia {t:wL d s} (i:Fin s) (hs:s≤ d) :
    vd t (Fin.castLE hs i) (Fin.castLE hs i)=qD i:=by
  simp[vd,i.isLt]
lemma qcT {t:wL d s} {i j:Fin d} (h:i< j):vd t i j=0:=by
  simp[vd,not_lt_of_ge (le_of_lt h),ne_of_lt h]
lemma qfY {t u:wL d s} (h:∀ i j,vd t i j=vd u i j):t=u:=by
  funext k
  rcases k with ⟨i,j⟩|k
  · let j':Fin d:=⟨j.val,j.isLt.trans i.isLt⟩
    have hj:j'< i:=j.isLt
    simpa [vd,hj,j'] using h i j'
  · have hk:s+k.val< d:=by have:=k.isLt;omega
    let i:Fin d:=⟨s+k.val,hk⟩
    have hi:¬ i.val< s:=by simp[i]
    simpa [vd,hi,i] using h i i
def form (t:wL d s):V d→+V d→+V s where
  toFun a:=
    { toFun:=fun b k=>∑ i,∑ j,a i*b j*vd t i j k
      map_zero':=by funext k;simp
      map_add':=by
        intro b c
        funext k
        simp[mul_add,add_mul,Finset.sum_add_distrib] }
  map_zero':=by ext b k;simp
  map_add':=by
    intro a b
    ext c k
    simp[add_mul,Finset.sum_add_distrib]
abbrev G (t:wL d s):=BE (form t)
def gen (t:wL d s) (i:Fin d):G t:=⟨qD i,0⟩
def Z (t:wL d s) (z:V s):G t:=⟨0,z⟩
lemma qdZ (t:wL d s) (i j:Fin d) :
    form t (qD i) (qD j)=vd t i j:=by
  funext k
  change (∑ a,∑ b,qD i a*qD j b*vd t a b k)=_
  simp[qD,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_eq']
lemma qcU {k:ℕ} (v:V k):v+v=0:=by
  funext j
  exact (show ∀ x:ZMod 2,x+x=0 by decide) (v j)
lemma qjn (t:wL d s) (i:Fin d):gen t i*gen t i=Z t (vd t i i):=by
  apply BE.ext
  · exact qcU (qD i)
  · change 0+0+form t (qD i) (qD i)=vd t i i
    rw[zero_add,zero_add,qdZ]
lemma qhQ (t:wL d s) (i j:Fin d) (h:j< i) :
    ⁅gen t i,gen t j⁆=Z t (vd t i j):=by
  rw[BE.q6]
  apply BE.ext
  · rfl
  · change form t (qD i) (qD j) - form t (qD j) (qD i)=_
    rw[qdZ,qdZ,qcT h,sub_zero]
    rfl
lemma qil (t:wL d s):Function.Injective (Z t):=
  fun _ _ h=>congrArg BE.fiber h
lemma qjH (t:wL d s) (u v:V s):Z t (u+v)=Z t u*Z t v:=by
  apply BE.ext <;> simp[Z]
end E1G.F1
namespace E1G.F1
open scoped commutatorElement
variable {d s : ℕ}
lemma qh1 {R:Type*} [Group R] {t u:wL d s}
    (e:G t→*R) (f:G u→*R)
    (h:∀ i:Fin s,e (Z t (qD i))=f (Z u (qD i))) (w:V s) :
    e (Z t w)=f (Z u w):=by
  have hz:e (Z t 0)=f (Z u 0):=e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero=>exact hz
  | add a b ha hb=>rw[qjH,qjH,map_mul,map_mul,ha,hb]
  | single i x=>
    have bit:∀ b:ZMod 2,b=0∨b=1:=by decide
    rcases bit x with rfl|rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i
lemma qcy (hs:s≤ d) (t u r:wL d s)
    (e:G t≃*G r) (f:G u≃*G r)
    (h:∀ i:Fin d,(e (gen t i)).base=(f (gen u i)).base):t=u:=by
  have hsquare (i:Fin d):e (Z t (vd t i i))=f (Z u (vd u i i)):=by
    rw[← qjn,← qjn,map_mul,map_mul]
    exact BE.qaR (h i)
  have hfix (i:Fin s):e (Z t (qD i))=f (Z u (qD i)):=by
    simpa only [qia i hs] using hsquare (Fin.castLE hs i)
  have qf5 {v w:V s} (hv:e (Z t v)=f (Z u w)):v=w:=by
    have hsame:=qh1 e.toMonoidHom f.toMonoidHom hfix v
    exact qil u (f.injective (hsame.symm.trans hv))
  apply qfY
  intro i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · rw[qcT hij,qcT hij]
  · exact qf5 (hsquare i)
  · apply qf5
    rw[← qhQ t i j hji,← qhQ u i j hji,map_commutatorElement,map_commutatorElement]
    exact BE.v4 (h i) (h j)
end E1G.F1
namespace E1G.F1
end E1G.F1
namespace E1G.F1
private instance {d s:ℕ} (t:wL d s):Finite (G t):=
  Finite.of_equiv _ (BE.coordinateEquiv (form t)).symm
private def qaZ {d s:ℕ} (t:wL d s):FiniteGrp.{0}:=FiniteGrp.of (G t)
private lemma qg5 {d s:ℕ} (t:wL d s):Nat.card (qaZ t)=2^(d+s):=by
  change Nat.card (BE (form t))=_
  rw[BE.card]
  simp only[V,Nat.card_fun,Nat.card_zmod,Nat.card_fin,pow_add]
lemma qgs {d s:ℕ} (hs:s≤ d) :
    Nat.card (wL d s)=2^(s*(d*(d - 1) / 2+d - s)):=by
  change Nat.card (Slot d s→Fin s→ZMod 2)=_
  rw[Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_fin,← pow_mul]
  unfold Slot
  rw[Nat.card_sum,zz,Nat.card_fin]
  have h:d*(d - 1) / 2+(d - s)=d*(d - 1) / 2+d - s:=by omega
  rw[h]
lemma qcu {d s:ℕ} (hs:s≤ d) :
    2^(s*(d*(d - 1) / 2+d - s))≤
      Erdos1160.g (2^(d+s))*2^(d*d):=by
  let code (a r:wL d s) (e:qaZ a≃*qaZ r) (i:Fin d):V d:=
    (e (gen a i):G r).base
  have sep (a b r:wL d s) (e:qaZ a≃*qaZ r) (f:qaZ b≃*qaZ r)
      (h:code a r e=code b r f):a=b:=
    qcy hs a b r e f (congrFun h)
  have h:=E1.P1.qaX qaZ qg5 code sep
  rw[qgs hs] at h
  change _≤_*Nat.card (Fin d→Fin d→ZMod 2) at h
  simpa only [Nat.card_fun,Nat.card_fin,Nat.card_zmod,← pow_mul] using h
end E1G.F1
namespace E1G.F1
private lemma qab (m d s:ℕ) (hs:s≤ d) (horder:d+s=m)
    (hexp:2*m^3+(d*d)*27≤(s*(d*(d-1)/2+d-s))*27+12*m^2) :
    2^(2*m^3)≤ Erdos1160.g (2^m)^27*2^(12*m^2):=by
  have count:=Nat.pow_le_pow_left (qcu hs) 27
  rw[Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,horder] at count
  apply Nat.le_of_mul_le_mul_right (c:=2^((d*d)*27)) _ (Nat.pow_pos (by decide))
  calc
    2^(2*m^3)*2^((d*d)*27)=2^(2*m^3+(d*d)*27):=(pow_add _ _ _).symm
    _≤2^((s*(d*(d-1)/2+d-s))*27+12*m^2):=Nat.pow_le_pow_right (by decide) hexp
    _=_:=pow_add _ _ _
    _≤(Erdos1160.g (2^m)^27*2^((d*d)*27))*2^(12*m^2):=
      Nat.mul_le_mul_right _ count
    _=_:=Nat.mul_right_comm _ _ _
private lemma qdH (u:ℕ) :
    (2*u)*(2*u-1)/2=u*(2*u-1):=by
  rw[Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
private lemma qhn (u:ℕ) :
    (2*u+1)*(2*u+1-1)/2=(2*u+1)*u:=by
  have h:2*u+1-1=2*u:=by omega
  rw[h,show (2*u+1)*(2*u)=(2*u+1)*u*2 by ring,Nat.mul_div_cancel _ (by decide)]
lemma qfe (m:ℕ) (hm:3≤ m) :
    2^(2*m^3)≤ Erdos1160.g (2^m)^27*2^(12*m^2):=by
  let k:=m/3-1
  have cases_m:m=3*(k+1)∨m=3*(k+1)+1∨m=3*(k+1)+2:=by
    dsimp[k]
    omega
  have even_pred:2*(k+1)-1=2*k+1:=by omega
  rcases cases_m with h|h|h
  · apply qab m (2*(k+1)) (k+1) (by omega) (by omega)
    rw[h,qdH,even_pred]
    have sub_id:(k+1)*(2*k+1)+2*(k+1)-(k+1)=(k+1)*(2*k+1)+(k+1):=by omega
    rw[sub_id]
    exact le_of_eq (by ring)
  · apply qab m (2*(k+1)) (k+2) (by omega) (by omega)
    rw[h,qdH,even_pred]
    have sub_id:(k+1)*(2*k+1)+2*(k+1)-(k+2)=(k+1)*(2*k+1)+k:=by omega
    rw[sub_id]
    apply Nat.le.intro (k:=27*k+10)
    ring
  · apply qab m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw[h,qhn]
    have sub_id:(2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1):=by omega
    rw[sub_id]
    apply Nat.le.intro (k:=18*k+23)
    ring
end E1G.F1
end
section
namespace OMA.R3H1R2H1Proof
open Filter CategoryTheory Erdos1160
open E1G E1G.L1
open E1.C1.S1 E1.O2 E1.P8
open E1.J1 (qa)
open E1.D1 E1.D1.Actual
open O1 (Q v0 qk zC qbV slotsN vg)
open scoped commutatorElement
private lemma wH {α ι:Type*} (s:Finset ι) (f:ι→Set α) :
    (⋃ i∈s,f i).ncard≤∑ i∈s,(f i).ncard:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha ih=>
    rw[Finset.set_biUnion_insert,Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) _).trans (Nat.add_le_add_left ih _)
private lemma z8 {E:Type*} [Group E]
    (hbot:qa E=⊥) :
    sC E≤ Subgroup.center E∧∀ x:sC E,x*x=1:=by
  constructor
  · intro f hf
    rw[Subgroup.mem_center_iff]
    intro g
    have hm:⁅f,g⁆∈qa E:=
      Subgroup.subset_closure (Or.inr ⟨(⟨f,hf⟩,g),rfl⟩)
    rw[hbot] at hm
    exact ((commutatorElement_eq_one_iff_mul_comm).mp (Subgroup.mem_bot.mp hm)).symm
  · intro x
    apply Subtype.ext
    have hm:x.val*x.val∈qa E:=
      Subgroup.subset_closure (Or.inl ⟨x,rfl⟩)
    rw[hbot] at hm
    exact Subgroup.mem_bot.mp hm
private lemma wR {E:Type*} [Group E] (hbot:qa E=⊥) :
    (sC E).Normal:=
  ⟨fun _ hn g=>by
    rw[(Subgroup.mem_center_iff.mp ((z8 hbot).1 hn)) g,
      mul_inv_cancel_right]
    exact hn⟩
private lemma qa6 {E:Type} [Group E] [Finite E] {d s:ℕ}
    (hE:Nat.card E=2^(d+s)) (hs:Nat.card (sC E)=2^s)
    (hbot:qa E=⊥) :
    ∃ B:V d→+V d→+V s,Nonempty (BE B≃*E):=by
  have ⟨hcen,hsq⟩:=z8 hbot
  haveI:(sC E).Normal:=wR hbot
  have hcardV:Nat.card (E⧸sC E)=2^d:=by
    have h:=(sC E).card_eq_card_quotient_mul_card_subgroup
    rw[hE,hs,pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h.symm
  have helem:∀ z:E⧸sC E,z*z=1:=by
    intro z
    obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective (sC E) z
    rw[← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
  obtain⟨h⟩:=ql hsq hs
  obtain⟨j⟩:=ql helem hcardV
  let S:=qgF (sC E) hcen h j
  obtain⟨σ,B,hπ,hmul⟩:=S.vi
  exact⟨B,⟨S.sE σ B hπ hmul⟩⟩
private lemma v3 (m d s:ℕ) (h:d+s=m) :
    27*(s*(d*(d+1) / 2))≤2*m^3+27*m^2:=by
  have h2:2*(d*(d+1) / 2)=d*(d+1):=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one d)
  have hcube:27*s*d^2≤4*m^3:=by
    have hz:(0:ℤ)≤(3*(d:ℤ) - 2*(m:ℤ))^2*(3*(d:ℤ)+(m:ℤ)):=by
      positivity
    have hid:(4*(m:ℤ)^3 - 27*(s:ℤ)*(d:ℤ)^2) =
        (3*(d:ℤ) - 2*(m:ℤ))^2*(3*(d:ℤ)+(m:ℤ)):=by
      have hs':(s:ℤ)=(m:ℤ) - (d:ℤ):=by omega
      rw[hs'];ring
    have:27*(s:ℤ)*(d:ℤ)^2≤4*(m:ℤ)^3:=by linarith
    exact_mod_cast this
  have hsd:s*d≤ m^2:=by
    have:s≤ m:=by omega
    have:d≤ m:=by omega
    nlinarith
  have hmul:2*(27*(s*(d*(d+1) / 2)))=27*s*d^2+27*(s*d):=by
    calc 2*(27*(s*(d*(d+1) / 2)))
        = 27*s*(2*(d*(d+1) / 2)):=by ring
      _=27*s*(d*(d+1)):=by rw[h2]
      _=27*s*d^2+27*(s*d):=by ring
  omega
private lemma qje (d s:ℕ):Nat.card (P d s)≤2^(s*(d*(d+1) / 2)):=by
  rw[Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have hslot:Nat.card (Slot d)=d*(d - 1) / 2+d:=by
    rw[Nat.card_sum,Nat.card_sigma,Nat.card_fin]
    have htri:=E1G.F1.zz d
    have:(∑ i:Fin d,Nat.card (Fin i.val))=d*(d - 1) / 2:=by
      simpa [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin] using htri
    rw[this]
  rw[hslot,E1.D1.Actual.qc3 d]
private lemma qhY (m:ℕ) :
    ({c:q4 (2^m)|qa (qA c)=⊥}).ncard^27≤
      2^(2*m^3+54*(m+1)^2):=by
  classical
  let R:Set (q4 (2^m)):={c|qa (qA c)=⊥}
  let fiber (s:Fin (m+1)):Set (q4 (2^m)):=
    {c|qa (qA c)=⊥∧Nat.card (sC (qA c))=2^s.val}
  have hcov:R⊆⋃ s:Fin (m+1),fiber s:=by
    intro c hc
    have hp:=IsPGroup.of_card (qbn c)
    obtain⟨s,hs⟩:=(hp.to_subgroup (sC (qA c))).exists_card_eq
    have hle:2^s≤2^m:=calc
      2^s=Nat.card (sC (qA c)):=hs.symm
      _≤ Nat.card (qA c):=Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _=2^m:=qbn c
    have hsm:s< m+1:=Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp hle)
    exact Set.mem_iUnion.mpr ⟨⟨s,hsm⟩,hc,hs⟩
  have hfiber (s:Fin (m+1)):(fiber s).ncard≤2^(s.val*((m - s.val)*(m - s.val+1) / 2)):=by
    let d:=m - s.val
    have hds:d+s.val=m:=by dsimp[d];omega
    let mkClass (a:P d s.val):Quotient (isIsomorphicSetoid FiniteGrp.{0}):=
      Quotient.mk _ (FiniteGrp.of (G a))
    have hsub:Subtype.val '' fiber s⊆Set.range mkClass:=by
      rintro _ ⟨c,⟨hbot,hs⟩,rfl⟩
      have hcard:Nat.card (qA c)=2^(d+s.val):=by rw[hds];exact qbn c
      obtain⟨B,⟨e⟩⟩:=qa6 hcard hs hbot
      let a:=zy B+zv B
      have ea:G a≃*qA c:=(va B).symm.trans e
      refine ⟨a,?_⟩
      rw[← c.property.choose_spec.2]
      exact Quotient.sound ⟨CategoryTheory.InducedCategory.isoMk (F:=FiniteGrp.toGrp)
        (MulEquiv.toGrpIso (X:=(FiniteGrp.of (G a)).toGrp) (Y:=(qA c).toGrp) ea)⟩
    have h1:(fiber s).ncard≤(Set.range mkClass).ncard:=by
      rw[← Set.ncard_image_of_injective (fiber s) Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.finite_range _)
    have h2:(Set.range mkClass).ncard≤ Nat.card (P d s.val):=by
      simpa only [Set.image_univ,Set.ncard_univ] using Set.ncard_image_le (f:=mkClass) (s:=Set.univ)
    exact (h1.trans h2).trans (qje d s.val)
  have hsum:R.ncard≤∑ s:Fin (m+1),(fiber s).ncard:=by
    have hfin:∀ s:Fin (m+1),(fiber s).Finite:=fun _=>Set.toFinite _
    calc R.ncard≤(⋃ s:Fin (m+1),fiber s).ncard:=Set.ncard_le_ncard hcov (Set.finite_iUnion hfin)
      _≤∑ s:Fin (m+1),(fiber s).ncard:=by
        simpa using wH (Finset.univ:Finset (Fin (m+1))) fiber
  have hpow:∀ s:Fin (m+1),(fiber s).ncard^27≤2^(2*m^3+27*m^2):=by
    intro s
    calc (fiber s).ncard^27
        ≤(2^(s.val*((m - s.val)*(m - s.val+1) / 2)))^27:=Nat.pow_le_pow_left (hfiber s) 27
      _=2^(27*(s.val*((m - s.val)*(m - s.val+1) / 2))):=by rw[← pow_mul,Nat.mul_comm]
      _≤2^(2*m^3+27*m^2):=
          Nat.pow_le_pow_right (by decide) (v3 m (m - s.val) s.val (by omega))
  obtain⟨s0,_,hs0⟩:=Finset.exists_max_image Finset.univ (fun s:Fin (m+1)=>(fiber s).ncard) Finset.univ_nonempty
  have hle:R.ncard≤(m+1)*(fiber s0).ncard:=by
    calc R.ncard≤∑ s:Fin (m+1),(fiber s).ncard:=hsum
      _≤∑ _s:Fin (m+1),(fiber s0).ncard:=Finset.sum_le_sum (fun s _=>hs0 s (Finset.mem_univ s))
      _=(m+1)*(fiber s0).ncard:=by simp
  have hm1:(m+1)^27≤2^(27*m):=by
    calc (m+1)^27≤(2^m)^27:=Nat.pow_le_pow_left Nat.lt_two_pow_self 27
      _=2^(27*m):=by rw[← pow_mul,Nat.mul_comm]
  calc R.ncard^27
      ≤((m+1)*(fiber s0).ncard)^27:=Nat.pow_le_pow_left hle 27
    _=(m+1)^27*(fiber s0).ncard^27:=mul_pow ..
    _≤2^(27*m)*2^(2*m^3+27*m^2):=Nat.mul_le_mul hm1 (hpow s0)
    _=2^(2*m^3+27*m^2+27*m):=by rw[← pow_add];congr 1;ring
    _≤2^(2*m^3+54*(m+1)^2):=Nat.pow_le_pow_right (by decide) (by nlinarith)
private lemma qeI {d s t r:ℕ}
    (hd:10000≤ d) (hr1:1≤ r) (hrs:r≤ s) (hz:2000*(s+t)≤1002*d) :
    r*(d+s)+t*((s+1)*r)≤ r*((d - r)*(d - r - 1) / 2):=by
  have h4ts:4*(t*s)≤(s+t)^2:=by nlinarith [sq_nonneg ((s:ℤ) - (t:ℤ))]
  have hts:15*(t*s)≤ d^2:=by nlinarith
  have hdr:998*d≤2000*(d - r):=by omega
  have hsq:d^2≤9*((d - r)*(d - r - 1) / 2):=by
    have hsub:d - r - 1+1=d - r:=by omega
    have h2:2*((d - r)*(d - r - 1) / 2)=(d - r)*(d - r - 1):=by
      have:=Nat.two_dvd_mul_add_one (d - r - 1)
      rw[hsub,Nat.mul_comm] at this
      exact Nat.mul_div_cancel' this
    have hmul:(d - r)*(d - r - 1)+(d - r)=(d - r)*(d - r):=by
      calc (d - r)*(d - r - 1)+(d - r)=(d - r)*(d - r - 1+1):=by ring
        _=(d - r)*(d - r):=by rw[hsub]
    nlinarith
  have h1:(d+s)+t*(s+1)≤(d - r)*(d - r - 1) / 2:=by nlinarith
  calc r*(d+s)+t*((s+1)*r)=r*((d+s)+t*(s+1)):=by ring
    _≤ r*((d - r)*(d - r - 1) / 2):=Nat.mul_le_mul_left r h1
private lemma qbA (d:ℕ):slotsN d=d*(d+1) / 2:=by
  have h:=vg d
  have h2:2*(d*(d+1) / 2)=d*(d+1):=Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one d)
  have:d*(d+1)=d^2+d:=by ring
  omega
private lemma qej {d s t:ℕ} (hd:2000≤ d) :
    let Δ:=qW d s t
    qi d s t≤3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=by
  dsimp only
  let Δ:=qW d s t
  let w:=t - (d / 2 - 1000)
  have hc:(2*s+1)*w*(s+w)≤3*(Δ+1001)^3:=by
    by_cases h:w=0
    · simp[h]
    · have hh:s+w≤Δ+1001:=by dsimp[w,Δ,qW] at *;omega
      have h1:2*s+1≤3*(Δ+1001):=by omega
      have h2:=Nat.mul_le_mul (Nat.mul_le_mul h1 (show w≤Δ+1001 by omega)) hh
      nlinarith only [h2]
  change (2*s+1)*w*(s+w)+50*(2*Δ+12)*(2*Δ+12+1)≤_
  exact Nat.add_le_add_right hc _
private lemma qbM {m d s t:ℕ}
    (hd:10000≤ d) (hsum:d+s+t=m) (hstrip:qO m d) :
    27*((s+t)*slotsN d+qi d s t)≤2*m^3+20000*(m+1)^2:=by
  rw[qbA]
  have hcn:=qej (d:=d) (s:=s) (t:=t) (by omega)
  dsimp only at hcn
  let Δ:=qW d s t
  have hΔ_eq:Δ=s+t - d / 2:=rfl
  have hΔ_bound:1000*Δ≤ d+1000:=by
    have h1:=hstrip.1;omega
  by_cases hsmall:Δ≤1001
  · have hcc:qi d s t≤25000000000:=by
      have h1:(Δ+1001)^3≤2002^3:=Nat.pow_le_pow_left (by omega) 3
      have h1b:2002^3≤8100000000:=by norm_num
      have h2:50*(2*Δ+12)*(2*Δ+13)≤50*2014*2015:=
        Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by omega)) (by omega)
      have h2b:50*2014*2015≤210000000:=by norm_num
      have h3:3*8100000000+210000000≤25000000000:=by norm_num
      calc qi d s t
          ≤3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=hcn
        _≤3*8100000000+210000000:=
            Nat.add_le_add (Nat.mul_le_mul_left 3 (h1.trans h1b)) (h2.trans h2b)
        _≤25000000000:=h3
    have hc:=v3 m d (s+t) (by omega)
    have hm10:10000≤ m+1:=by omega
    have h1e8:100000000≤(m+1)^2:=by
      calc 100000000=10000^2:=by norm_num
        _≤(m+1)^2:=Nat.pow_le_pow_left hm10 2
    have hm_le:m^2≤(m+1)^2:=Nat.pow_le_pow_left (by omega) 2
    have hB:27*25000000000≤7000*(m+1)^2:=by
      have:27*25000000000≤7000*100000000:=by norm_num
      exact this.trans (Nat.mul_le_mul_left 7000 h1e8)
    have hA:27*m^2≤27*(m+1)^2:=Nat.mul_le_mul_left 27 hm_le
    omega
  · have hΔ_big:1002≤Δ:=by omega
    have hcc:qi d s t≤24*Δ^3+300*Δ^2:=by
      have h1:Δ+1001≤2*Δ:=by omega
      have h2:(Δ+1001)^3≤8*Δ^3:=by
        calc (Δ+1001)^3≤(2*Δ)^3:=Nat.pow_le_pow_left h1 3
          _=8*Δ^3:=by ring
      have h3:50*(2*Δ+12)*(2*Δ+13)≤300*Δ^2:=by nlinarith
      calc qi d s t
          ≤3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=hcn
        _≤3*(8*Δ^3)+300*Δ^2:=Nat.add_le_add (Nat.mul_le_mul_left 3 h2) h3
        _=24*Δ^3+300*Δ^2:=by ring
    have hΔ500:500*Δ≤ d:=by omega
    have h2z_ge:d+Δ≤2*(s+t):=by omega
    have h2s:2*(d*(d+1) / 2)=d*(d+1):=Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one d)
    have hid_z:(4*(m:ℤ)^3 - 27*((s+t:ℕ):ℤ)*(d:ℤ)^2) =
        (3*(d:ℤ) - 2*(m:ℤ))^2*(3*(d:ℤ)+(m:ℤ)):=by
      have hs':((s+t:ℕ):ℤ)=(m:ℤ) - (d:ℤ):=by omega
      rw[hs'];ring
    have hdiff_z:(Δ:ℤ)≤2*(m:ℤ) - 3*(d:ℤ):=by omega
    have hsq_z:(Δ:ℤ)^2≤(3*(d:ℤ) - 2*(m:ℤ))^2:=by nlinarith
    have h3dm:3*(d:ℤ)*(Δ:ℤ)^2≤(3*(d:ℤ) - 2*(m:ℤ))^2*(3*(d:ℤ)+(m:ℤ)):=by
      nlinarith
    have h3dm_nat:27*(s+t)*d^2+3*d*Δ^2≤4*m^3:=by
      have hz':(27*((s+t:ℕ):ℤ)*(d:ℤ)^2+3*(d:ℤ)*(Δ:ℤ)^2:ℤ)≤4*(m:ℤ)^3:=by
        linarith
      exact_mod_cast hz'
    have hcube:54*(24*Δ^3)≤3*d*Δ^2:=by nlinarith
    have hΔm:Δ≤ m:=by omega
    have hsd:(s+t)*d≤(m+1)^2:=by nlinarith
    have hΔsq:Δ^2≤(m+1)^2:=Nat.pow_le_pow_left (by omega) 2
    have h2lhs:2*(27*((s+t)*(d*(d+1) / 2)+qi d s t)) =
        27*(s+t)*d^2+27*((s+t)*d)+54*qi d s t:=by
      calc 2*(27*((s+t)*(d*(d+1) / 2)+qi d s t))
          = 27*(s+t)*(2*(d*(d+1) / 2))+54*qi d s t:=by ring
        _=27*(s+t)*(d*(d+1))+54*qi d s t:=by rw[h2s]
        _=27*(s+t)*d^2+27*((s+t)*d)+54*qi d s t:=by ring
    omega
private lemma qar {m d s t:ℕ}
    (hd:10000≤ d) (ht:1≤ t) (hsum:d+s+t=m) (hstrip:qO m d) :
    ({c:q4 (2^m)|qa (qA c)≠⊥∧qu c=d∧
      Nat.card (qa (qA c))=2^t}).ncard^27≤
      2^(2*m^3+20100*(m+1)^2):=by
  classical
  let Cell:Set (q4 (2^m)):=
    {c|qa (qA c)≠⊥∧qu c=d∧
      Nat.card (qa (qA c))=2^t}
  let HasRoot (q:Q d s):Prop:=
    ∃ (R:Root d s) (B:V d→+V d→+V s),qy B=q∧Nonempty (BE B≃*R.group)
  letI:Finite (Q d s):=Finite.of_injective _ (@O1.wf d s)
  letI:Fintype (Q d s):=Fintype.ofFinite (Q d s)
  let rootOf (q:{q:Q d s // HasRoot q}):Root d s:=q.property.choose
  let modelB (q:{q:Q d s // HasRoot q}):V d→+V d→+V s:=q.property.choose_spec.choose
  have hmodelB (q:{q:Q d s // HasRoot q}):qy (modelB q)=q.val:=
    q.property.choose_spec.choose_spec.1
  have heqR (q:{q:Q d s // HasRoot q}):Nonempty (BE (modelB q)≃*(rootOf q).group):=
    q.property.choose_spec.choose_spec.2
  let descOf (q:{q:Q d s // HasRoot q}):Set qbr:=
    za (rootOf q).group (d+s) t
  have hcover:Subtype.val '' Cell⊆
      ⋃ r∈Finset.Icc 1 (min d s),
        ⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val:=by
    rintro _ ⟨c,⟨hne,hrank,htcard⟩,rfl⟩
    let P:=qA c
    let K:=qa P
    let Y:=P⧸K
    let p:=QuotientGroup.mk' K
    have hp:=QuotientGroup.mk'_surjective K
    have hP:Nat.card P=2^m:=qbn c
    have hY:Nat.card Y=2^(d+s):=by
      have h:=K.card_eq_card_quotient_mul_card_subgroup
      rw[hP,htcard,← hsum,pow_add] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h.symm
    have hbot:qa Y=⊥:=
      (q7 p hp).symm.trans ((Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).ge)
    haveI:(sC Y).Normal:=wR hbot
    have hidxP:(frattini P).index=2^d:=by
      have hpP:=IsPGroup.of_card hP
      obtain⟨d',hd'⟩:=(hpP.to_quotient (frattini P)).exists_card_eq
      change (frattini P).index=2^d' at hd'
      have:d'=d:=by
        rw[← hrank];dsimp[qu];rw[hd',Nat.log_pow (by decide:1<2)]
      rwa [this] at hd'
    have hsY:Nat.card (sC Y)=2^s:=by
      have hsqP:sC P=frattini P:=(qG hP).symm
      have hKP:K≤ sC P:=by
        apply (Subgroup.closure_le _).mpr
        rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
        · exact (sC P).mul_mem x.property x.property
        · exact qL P (Subgroup.commutator_mem_commutator (Subgroup.mem_top x.val) (Subgroup.mem_top g))
      have hidxY:(sC Y).index=2^d:=by
        have hmap:(sC P).map p=sC Y:=K1.qn p hp
        have heq:(P⧸sC P)≃*(Y⧸sC Y):=
          (QuotientGroup.quotientQuotientEquivQuotient K (sC P) hKP).symm.trans
            (QuotientGroup.quotientMulEquivOfEq hmap)
        have h1:(sC Y).index=(sC P).index:=by
          rw[Subgroup.index_eq_card,Subgroup.index_eq_card]
          exact Nat.card_congr heq.symm.toEquiv
        rw[h1,hsqP,hidxP]
      have hmul:=(sC Y).index_mul_card
      rw[hidxY,hY,pow_add] at hmul
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hmul
    obtain⟨B,⟨e⟩⟩:=qa6 hY hsY hbot
    have hR0:HasRoot (qy B):=by
      have cardV:Nat.card (Y⧸sC Y)=2^d:=by
        have h:=(sC Y).card_eq_card_quotient_mul_card_subgroup
        rw[hY,hsY,pow_add] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h.symm
      have elem:∀ z:Y⧸sC Y,z*z=1:=by
        intro z
        obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective (sC Y) z
        rw[← map_mul]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
      obtain⟨j⟩:=ql elem cardV
      let f:=j.toMonoidHom.comp (QuotientGroup.mk' (sC Y))
      have hker:f.ker=sC Y:=by
        rw[← QuotientGroup.ker_mk' (sC Y)]
        ext y;exact j.map_eq_one_iff
      exact⟨⟨FiniteGrp.of Y,hY,f,j.surjective.comp (QuotientGroup.mk'_surjective (sC Y)),hker,hbot,hsY⟩,
        B,rfl,⟨e⟩⟩
    let q:{q:Q d s // HasRoot q}:=⟨qy B,hR0⟩
    have eB:BE (modelB q)≃*BE B:=
      qib (fun x=>congrArg (fun f:Q d s=>f x) (hmodelB q))
    have eYR:Y≃*(rootOf q).group:=(e.symm.trans eB.symm).trans (heqR q).some
    have hmem:c.val∈descOf q:=by
      refine ⟨P,by rw[hsum];exact hP,⟨eYR.toMonoidHom.comp p,eYR.surjective.comp hp,?_⟩,
        c.property.choose_spec.2⟩
      intro x hx
      have:p x=1:=eYR.injective (hx.trans eYR.map_one.symm)
      exact (QuotientGroup.eq_one_iff x).mp this
    have hpos:0< zC q.val:=by
      have h1:=(vs (R:=rootOf q) (B:=modelB q) (heqR q).some).1 t (by omega)
      rw[← hmodelB q]
      exact h1 ⟨c.val,hmem⟩
    have hrle:zC q.val≤ min d s:=by
      obtain⟨M,_,hM⟩:=qbV q.val
      rw[← hM]
      exact le_min (M.rank_le_height.trans (by simp)) (M.rank_le_width.trans (by simp))
    refine Set.mem_iUnion₂.mpr ⟨zC q.val,Finset.mem_Icc.mpr ⟨hpos,hrle⟩,?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨q,rfl⟩,hmem⟩
  have hz:2000*(s+t)≤1002*d:=by have:=hstrip.1;omega
  have hsd:s≤ d:=by omega
  have hΔ:1000*qW d s t≤ d+1000:=by have:=hstrip.1;dsimp[qW];omega
  have h2st:2*(s+t)≤ d+2*qW d s t+1:=by dsimp[qW];omega
  have hfiber_r:∀ r∈Finset.Icc 1 (min d s),
      (⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val).ncard≤
        (d+3)^t*2^((s+t)*slotsN d+qi d s t):=by
    intro r hr
    obtain⟨hr1,hrmin⟩:=Finset.mem_Icc.mp hr
    have hrs:r≤ s:=hrmin.trans (min_le_right d s)
    let Qr:={q:{q:Q d s // HasRoot q} // zC q.val=r}
    letI:Fintype Qr:=Fintype.ofFinite Qr
    have hdesc:∀ q:Qr,(descOf q.val).ncard≤
        (d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t):=by
      intro q
      have h2:=(vs (R:=rootOf q.val) (B:=modelB q.val) (heqR q.val).some).2
        (t:=t) (Δ:=qW d s t) hd hsd hΔ h2st
      rw[hmodelB q.val,q.property] at h2
      dsimp only[descOf,qi] at h2 ⊢
      rwa [Nat.add_assoc] at h2
    have hunion:(⋃ q:Qr,descOf q.val).ncard≤
        Nat.card Qr*((d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t)):=by
      calc (⋃ q:Qr,descOf q.val).ncard
          ≤∑ q:Qr,(descOf q.val).ncard:=by
            simpa using wH (Finset.univ:Finset Qr) (fun q=>descOf q.val)
        _≤∑ _q:Qr,((d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t)):=
            Finset.sum_le_sum (fun q _=>hdesc q)
        _=Nat.card Qr*_:=by simp[Nat.card_eq_fintype_card]
    have hQr_le:Nat.card Qr≤
        Nat.card {F:Q d s // ∃ M:v0 d s,M.rank=r∧qk M F}:=by
      let emb:Qr→{F:Q d s // ∃ M:v0 d s,M.rank=r∧qk M F}:=
        fun q=>⟨q.val.val,by
          obtain⟨M,hJ,hM⟩:=qbV q.val.val
          exact⟨M,hM.trans q.property,hJ⟩⟩
      refine Nat.card_le_card_of_injective emb ?_
      intro a b hab
      have hval:(emb a).val=(emb b).val:=congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext hval)
    have hrl:=(Nat.mul_le_mul_right _ hQr_le).trans (qd8 d s r)
    have hgain:=qeI hd hr1 hrs hz
    have hb0:b₀ d s≤ slotsN d:=by
      rw[qbA];dsimp[b₀];omega
    have hexp:s*slotsN d+r*(d+s)+(t*(b₀ d s+(s+1)*r)+qi d s t)≤
        (s+t)*slotsN d+qi d s t+r*((d - r)*(d - r - 1) / 2):=by
      have htb:t*b₀ d s≤ t*slotsN d:=Nat.mul_le_mul_left t hb0
      have hmul:t*(b₀ d s+(s+1)*r)=t*b₀ d s+t*((s+1)*r):=by ring
      have hst:(s+t)*slotsN d=s*slotsN d+t*slotsN d:=by ring
      omega
    have hstep:(⋃ q:Qr,descOf q.val).ncard*2^(r*((d - r)*(d - r - 1) / 2))≤
        ((d+3)^t*2^((s+t)*slotsN d+qi d s t)) *
          2^(r*((d - r)*(d - r - 1) / 2)):=by
      calc (⋃ q:Qr,descOf q.val).ncard*2^(r*((d - r)*(d - r - 1) / 2))
          ≤(Nat.card Qr*((d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t))) *
              2^(r*((d - r)*(d - r - 1) / 2)):=Nat.mul_le_mul_right _ hunion
        _=(Nat.card Qr*2^(r*((d - r)*(d - r - 1) / 2))) *
              ((d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t)):=by ring
        _≤2^(s*slotsN d+r*(d+s)) *
              ((d+3)^t*2^(t*(b₀ d s+(s+1)*r)+qi d s t)):=
            Nat.mul_le_mul_right _ hrl
        _=(d+3)^t*2^(s*slotsN d+r*(d+s) +
              (t*(b₀ d s+(s+1)*r)+qi d s t)):=by
            rw[Nat.mul_left_comm,← pow_add]
        _≤(d+3)^t*2^((s+t)*slotsN d+qi d s t +
              r*((d - r)*(d - r - 1) / 2)):=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
        _=_:=by rw[pow_add];ring
    exact Nat.le_of_mul_le_mul_right hstep (Nat.two_pow_pos _)
  have hcell_le:Cell.ncard≤
      d*((d+3)^t*2^((s+t)*slotsN d+qi d s t)):=by
    have hfin_r:∀ r∈Finset.Icc 1 (min d s),
        (⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val).Finite:=by
      intro r _
      apply Set.finite_iUnion
      intro q
      apply (E1.T1.zW (2^(d+s+t))).subset
      rintro _ ⟨G,hG,_,rfl⟩
      exact⟨G,hG,rfl⟩
    have h1:Cell.ncard≤(⋃ r∈Finset.Icc 1 (min d s),
        ⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val).ncard:=by
      rw[← Set.ncard_image_of_injective Cell Subtype.val_injective]
      exact Set.ncard_le_ncard hcover (Finset.finite_toSet _ |>.biUnion hfin_r)
    have h2:(⋃ r∈Finset.Icc 1 (min d s),
        ⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val).ncard≤
        ∑ r∈Finset.Icc 1 (min d s),
          (⋃ q:{q:{q:Q d s // HasRoot q} // zC q.val=r},descOf q.val).ncard:=
      wH ..
    have h3:(Finset.Icc 1 (min d s)).card≤ d:=by
      simp only[Nat.card_Icc];omega
    calc Cell.ncard≤∑ _r∈Finset.Icc 1 (min d s),
          ((d+3)^t*2^((s+t)*slotsN d+qi d s t)):=
          (h1.trans h2).trans (Finset.sum_le_sum hfiber_r)
      _=(Finset.Icc 1 (min d s)).card*_:=by simp
      _≤ d*_:=Nat.mul_le_mul_right _ h3
  have hd3:d+3≤2^d:=by
    have:d+3≤2*d:=by omega
    have h2d:2*d≤2^d:=by
      have:∀ k,2≤ k→2*k≤2^k:=by
        intro k hk
        induction k with
        | zero=>omega
        | succ k ih=>
          by_cases h2:2≤ k
          · have:=ih h2;rw[pow_succ];omega
          · have:k=1:=by omega
            subst this;decide
      exact this d (by omega)
    exact this.trans h2d
  have hdt:(d+3)^t≤2^(m^2):=by
    calc (d+3)^t≤(2^d)^t:=Nat.pow_le_pow_left hd3 t
      _=2^(d*t):=by rw[← pow_mul]
      _≤2^(m^2):=Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hdm:d≤2^m:=(show d≤ m by omega).trans Nat.lt_two_pow_self.le
  have hcell2:Cell.ncard≤2^(m+m^2+((s+t)*slotsN d+qi d s t)):=by
    calc Cell.ncard≤2^m*(2^(m^2)*2^((s+t)*slotsN d+qi d s t)):=
          hcell_le.trans (Nat.mul_le_mul hdm (Nat.mul_le_mul_right _ hdt))
      _=_:=by simp only[← pow_add,Nat.add_assoc]
  have hbud:=qbM hd hsum hstrip
  have hlin:27*m+27*m^2≤100*(m+1)^2:=by nlinarith
  calc Cell.ncard^27
      ≤(2^(m+m^2+((s+t)*slotsN d+qi d s t)))^27:=
        Nat.pow_le_pow_left hcell2 27
    _=2^(27*m+27*m^2+27*((s+t)*slotsN d+qi d s t)):=by
        rw[← pow_mul,Nat.mul_comm _ 27,Nat.mul_add,Nat.mul_add]
    _≤2^(2*m^3+20100*(m+1)^2):=
        Nat.pow_le_pow_right (by decide) (by omega)
private lemma qch :
    ∀ᶠ m:ℕ in atTop,
      ({c:q4 (2^m)|qO m (qu c)∧
        qa (qA c)≠⊥}).ncard^27≤
        2^(2*m^3+20200*(m+1)^2):=by
  classical
  filter_upwards [eventually_ge_atTop 20000] with m hm
  let NR:Set (q4 (2^m)):=
    {c|qO m (qu c)∧qa (qA c)≠⊥}
  let Cell (p:Fin (m+1)×Fin (m+1)):Set (q4 (2^m)):=
    {c|qO m p.1.val∧qa (qA c)≠⊥∧
      qu c=p.1.val∧Nat.card (qa (qA c))=2^p.2.val∧1≤ p.2.val∧
      p.1.val+p.2.val≤ m}
  have hcov:NR⊆⋃ p:Fin (m+1)×Fin (m+1),Cell p:=by
    intro c ⟨hstrip,hne⟩
    let P:=qA c
    have hP:Nat.card P=2^m:=qbn c
    have hp:=IsPGroup.of_card hP
    obtain⟨d',hd'⟩:=(hp.to_quotient (frattini P)).exists_card_eq
    change (frattini P).index=2^d' at hd'
    have hrank:qu c=d':=by
      dsimp[qu];rw[hd',Nat.log_pow (by decide:1<2)]
    obtain⟨t,ht⟩:=(hp.to_subgroup (qa P)).exists_card_eq
    have ht1:1≤ t:=by
      by_contra h0
      have:t=0:=by omega
      rw[this,pow_zero] at ht
      exact hne ((qa P).eq_bot_of_card_le ht.le)
    have hKP:qa P≤ frattini P:=by
      rw[qG hP]
      apply (Subgroup.closure_le _).mpr
      rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
      · exact (sC P).mul_mem x.property x.property
      · exact qL P (Subgroup.commutator_mem_commutator (Subgroup.mem_top x.val) (Subgroup.mem_top g))
    have hdt_le:d'+t≤ m:=by
      have h1:2^d'*2^t≤2^m:=by
        calc 2^d'*2^t=(frattini P).index*Nat.card (qa P):=by rw[hd',ht]
          _≤(frattini P).index*Nat.card (frattini P):=
              Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hKP)
          _=Nat.card P:=(frattini P).index_mul_card
          _=2^m:=hP
      rw[← pow_add] at h1
      exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp h1
    refine Set.mem_iUnion.mpr ⟨(⟨d',by omega⟩,⟨t,by omega⟩),?_⟩
    exact⟨hrank▸hstrip,hne,hrank,ht,ht1,hdt_le⟩
  have hcell (p:Fin (m+1)×Fin (m+1)) :
      (Cell p).ncard^27≤2^(2*m^3+20100*(m+1)^2):=by
    by_cases hcond:qO m p.1.val∧1≤ p.2.val∧p.1.val+p.2.val≤ m
    · obtain⟨hstrip,ht1,hdt⟩:=hcond
      have hd10:10000≤ p.1.val:=by
        have:=hstrip.1;omega
      have hsub:Cell p⊆{c:q4 (2^m)|qa (qA c)≠⊥∧
          qu c=p.1.val∧Nat.card (qa (qA c))=2^p.2.val}:=by
        intro c hc;exact⟨hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
      have hle:(Cell p).ncard≤({c:q4 (2^m)|qa (qA c)≠⊥∧
          qu c=p.1.val∧Nat.card (qa (qA c))=2^p.2.val}).ncard:=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      exact (Nat.pow_le_pow_left hle 27).trans
        (qar (s:=m - p.1.val - p.2.val) hd10 ht1 (by omega) hstrip)
    · have hemp:Cell p=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro c hc
        exact hcond ⟨hc.1,hc.2.2.2.2.1,hc.2.2.2.2.2⟩
      rw[hemp,Set.ncard_empty,zero_pow (by decide:27≠0)]
      exact Nat.zero_le _
  have hsum:NR.ncard≤∑ p:Fin (m+1)×Fin (m+1),(Cell p).ncard:=by
    calc NR.ncard≤(⋃ p:Fin (m+1)×Fin (m+1),Cell p).ncard:=
          Set.ncard_le_ncard hcov (Set.finite_iUnion (fun _=>Set.toFinite _))
      _≤_:=by simpa using wH (Finset.univ:Finset (Fin (m+1)×Fin (m+1))) Cell
  obtain⟨p0,_,hp0⟩:=Finset.exists_max_image Finset.univ (fun p=>(Cell p).ncard) Finset.univ_nonempty
  have hle:NR.ncard≤(m+1)^2*(Cell p0).ncard:=by
    calc NR.ncard≤∑ _p:Fin (m+1)×Fin (m+1),(Cell p0).ncard:=
          hsum.trans (Finset.sum_le_sum (fun p _=>hp0 p (Finset.mem_univ p)))
      _=(m+1)^2*(Cell p0).ncard:=by simp[pow_two]
  have hm2:((m+1)^2)^27≤2^(54*m):=by
    calc ((m+1)^2)^27=(m+1)^54:=by rw[← pow_mul]
      _≤(2^m)^54:=Nat.pow_le_pow_left Nat.lt_two_pow_self 54
      _=2^(54*m):=by rw[← pow_mul,Nat.mul_comm]
  have hlin:54*m≤100*(m+1)^2:=by nlinarith
  calc NR.ncard^27
      ≤((m+1)^2*(Cell p0).ncard)^27:=Nat.pow_le_pow_left hle 27
    _=((m+1)^2)^27*(Cell p0).ncard^27:=mul_pow ..
    _≤2^(54*m)*2^(2*m^3+20100*(m+1)^2):=Nat.mul_le_mul hm2 (hcell p0)
    _=2^(2*m^3+20100*(m+1)^2+54*m):=by rw[← pow_add];congr 1;ring
    _≤2^(2*m^3+20200*(m+1)^2):=Nat.pow_le_pow_right (by decide) (by omega)
private lemma qbj :
    ∀ᶠ m:ℕ in atTop,g (2^m)^27≤2^(2*m^3+20300*(m+1)^2):=by
  classical
  filter_upwards [E1.Si.qaT,qch] with m hoff hnr
  let Ext:Set (q4 (2^m)):={c|¬ qO m (qu c)}
  let R:Set (q4 (2^m)):={c|qa (qA c)=⊥}
  let NR:Set (q4 (2^m)):={c|qO m (qu c)∧qa (qA c)≠⊥}
  have hcov:(Set.univ:Set (q4 (2^m)))=Ext∪R∪NR:=by
    ext c
    simp only[Set.mem_univ,Set.mem_union,Ext,R,NR,Set.mem_ofPred_eq,true_iff]
    by_cases hs:qO m (qu c)
    · by_cases hk:qa (qA c)=⊥
      · exact Or.inl (Or.inr hk)
      · exact Or.inr ⟨hs,hk⟩
    · exact Or.inl (Or.inl hs)
  have hsum:g (2^m)≤ Ext.ncard+R.ncard+NR.ncard:=by
    have h1:g (2^m)=(Set.univ:Set (q4 (2^m))).ncard:=by
      rw[Set.ncard_univ,Nat.card_coe_set_eq];rfl
    rw[h1,hcov]
    exact (Set.ncard_union_le (Ext∪R) NR).trans
      (Nat.add_le_add_right (Set.ncard_union_le Ext R) _)
  have hExt:Ext.ncard^27≤2^(2*m^3+20200*(m+1)^2):=by
    have h1:=hoff Ext (fun _ h=>h)
    calc Ext.ncard^27≤(4*Ext.ncard)^27:=Nat.pow_le_pow_left (by omega) 27
      _≤(4*Ext.ncard)^27*2^(9*m^2):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      _≤2^(2*m^3):=h1
      _≤_:=Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hR:R.ncard^27≤2^(2*m^3+20200*(m+1)^2):=
    (qhY m).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let M:=max (max Ext.ncard R.ncard) NR.ncard
  have hM:M^27≤2^(2*m^3+20200*(m+1)^2):=by
    have hc:M=Ext.ncard∨M=R.ncard∨M=NR.ncard:=by dsimp[M];omega
    rcases hc with e|e|e <;> rw[e]
    · exact hExt
    · exact hR
    · exact hnr
  have h3M:g (2^m)≤3*M:=by
    have h1:Ext.ncard≤ M:=(le_max_left _ _).trans (le_max_left _ _)
    have h2:R.ncard≤ M:=(le_max_right _ _).trans (le_max_left _ _)
    have h3:NR.ncard≤ M:=le_max_right _ _
    omega
  have h327:(3:ℕ)^27≤2^54:=by
    calc (3:ℕ)^27≤(2^2)^27:=Nat.pow_le_pow_left (by decide) 27
      _=2^54:=by rw[← pow_mul]
  have h54:54≤100*(m+1)^2:=by
    have h1:1≤(m+1)^2:=Nat.one_le_pow 2 (m+1) (Nat.succ_pos m)
    omega
  calc g (2^m)^27
      ≤(3*M)^27:=Nat.pow_le_pow_left h3M 27
    _=3^27*M^27:=mul_pow ..
    _≤2^54*2^(2*m^3+20200*(m+1)^2):=Nat.mul_le_mul h327 hM
    _=2^(2*m^3+20200*(m+1)^2+54):=by rw[← pow_add,Nat.add_comm 54]
    _≤2^(2*m^3+20300*(m+1)^2):=Nat.pow_le_pow_right (by decide) (by omega)
end OMA.R3H1R2H1Proof
end
theorem OMA.solution:OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2.H1:=by
  obtain⟨N,hN⟩:=Filter.eventually_atTop.mp OMA.R3H1R2H1Proof.qbj
  let K:=∑ j∈Finset.range N,Erdos1160.g (2^j)^27
  let B:=20300+K
  have hupper (a:ℕ):Erdos1160.g (2^a)^27≤2^(2*a^3+B*(a+1)^2):=by
    by_cases ha:N≤ a
    · exact (hN a ha).trans (Nat.pow_le_pow_right (by decide) (by dsimp[B];nlinarith))
    · have hsmall:Erdos1160.g (2^a)^27≤ K:=
        Finset.single_le_sum (f:=fun j=>Erdos1160.g (2^j)^27)
          (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpos:1≤(a+1)^2:=Nat.succ_le_of_lt (by positivity)
      have hcost:K≤ B*(a+1)^2:=
        (by dsimp[B];omega:K≤ B).trans (by simpa using Nat.mul_le_mul_left B hpos)
      have hg:Erdos1160.g (2^a)^27≤2^(Erdos1160.g (2^a)^27):=
        Nat.le_of_lt Nat.lt_two_pow_self
      exact hg.trans (Nat.pow_le_pow_right (by decide) (hsmall.trans (hcost.trans (Nat.le_add_left ..))))
  refine ⟨B+12,fun a m hm ham=>?_⟩
  have ha:=Nat.pow_le_pow_left (show a+1≤ m+1 by omega) 2
  have hm':=Nat.pow_le_pow_left (show m≤ m+1 by omega) 2
  calc 2^(2*m^3)*Erdos1160.g (2^a)^27
      ≤(Erdos1160.g (2^m)^27*2^(12*m^2))*2^(2*a^3+B*(a+1)^2):=
        Nat.mul_le_mul (E1G.F1.qfe m hm) (hupper a)
    _=Erdos1160.g (2^m)^27*2^(12*m^2+(2*a^3+B*(a+1)^2)):=by
        simp only[pow_add];ring
    _≤ Erdos1160.g (2^m)^27*2^(2*a^3+(B+12)*(m+1)^2):=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (by nlinarith only [Nat.mul_le_mul_left B ha,Nat.mul_le_mul_left 12 hm']))
