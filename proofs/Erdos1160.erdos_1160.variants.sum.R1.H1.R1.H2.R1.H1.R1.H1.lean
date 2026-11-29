import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open Erdos1160
abbrev FG_ := FiniteGrp.{0}
lemma QS_ {G : Type*} [Group G] (N : Subgroup G) [N.Normal] : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
lemma CI_ {α β : Type*} [Finite β] (f : α → β) (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := Nat.card_le_card_of_injective f hf
lemma MLL_ (c : ℕ) {a b : ℕ} (h : a ≤ b) : c * a ≤ c * b := Nat.mul_le_mul_left c h
lemma MLR_ (c : ℕ) {a b : ℕ} (h : a ≤ b) : a * c ≤ b * c := Nat.mul_le_mul_right c h
lemma SE_ {α : Sort*} {p : α → Prop} {a1 a2 : { x // p x }} (h : a1.val = a2.val) : a1 = a2 := Subtype.ext h
lemma CA_ {α : Sort*} {β : Sort*} {a1 a2 : α} (f : α → β) (h : a1 = a2) : f a1 = f a2 := congrArg f h
lemma CF_ {α : Sort*} {β : α → Sort*} {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a := congrFun h a
lemma PLR_ {n : ℕ} (h : 0 < n) {m k : ℕ} (h2 : m ≤ k) : n ^ m ≤ n ^ k := Nat.pow_le_pow_right h h2
lemma PLL_ {n m : ℕ} (h : n ≤ m) (i : ℕ) : n ^ i ≤ m ^ i := Nat.pow_le_pow_left h i
namespace zh
end zh
namespace WI
end WI
section
namespace zf
abbrev Bit:=ZMod 2
lemma zO (a : Bit) : a+a=0:=(show ∀ a : Bit,a+a=0 by decide) a
lemma xb (a : Bit) : a=0 ∨ a=1:=(show ∀ a : Bit,a=0 ∨ a=1 by decide) a
variable {G : Type*} [Group G]
abbrev Kr (G : Type*):=G → Bit
abbrev zX (G : Type*):=G → G → Bit
abbrev kl (G : Type*):=G → G → G → Bit
def vl (F : zX G) (x y z : G) : Bit:=F y z+F (x*y) z+F x (y*z)+F x y
structure zr (G : Type*) [Group G] where
 val : zX G
 norm_left : ∀ x,val 1 x=0
 norm_right : ∀ x,val x 1=0
 condition : ∀ x y z,vl val x y z=0
namespace zr
variable (c : zr G)
def prod (v w : G × Bit) : G × Bit:=(v.1*w.1,v.2+w.2+c.val v.1 w.1)
lemma prod_assoc (u v w : G×Bit) : c.prod (c.prod u v) w=c.prod u (c.prod v w):=by
 apply Prod.ext (mul_assoc ..)
 change _+_+c.val (u.1*v.1) w.1=_+_+c.val u.1 (v.1*w.1)
 have h:=c.condition u.1 v.1 w.1
 dsimp [vl] at h
 change u.2+v.2+c.val u.1 v.1+w.2+c.val (u.1*v.1) w.1 =
   u.2+(v.2+w.2+c.val v.1 w.1)+c.val u.1 (v.1*w.1)
 linear_combination h - (zO (c.val v.1 w.1)) - (zO (c.val u.1 (v.1*w.1)))
def base (x : G) : G×Bit:=(x,0)
def qg : G×Bit:=(1,1)
def vs : G×Bit:=(1,0)
def de₁ (t : Kr (G×Bit)) (x y : G×Bit) : Bit:=t x+t y+t (c.prod x y)
def de₂ (F : zX (G×Bit)) (x y z : G×Bit) : Bit :=
 F y z+F (c.prod x y) z+F x (c.prod y z)+F x y
def yV (x y z : G) : Bit :=
 c.val x y*c.val (x*y) z+c.val y z*c.val x (y*z)
def form (u : zX G) (chi : Kr G) (eps : Bit) (x y : G×Bit) : Bit :=
 u x.1 y.1+chi x.1*y.2+eps*(x.2*y.2+(x.2+y.2)*c.val x.1 y.1)
lemma vU (u : zX G) (chi : Kr G) (eps : Bit) (x y z : G×Bit) :
   c.de₂ (c.form u chi eps) x y z =
     vl u x.1 y.1 z.1+chi x.1*c.val y.1 z.1+eps*c.yV x.1 y.1 z.1 +
     (chi x.1+chi y.1+chi (x.1*y.1))*z.2:=by
 have h:=c.condition x.1 y.1 z.1
 dsimp only [vl] at h
 dsimp only [de₂,form,prod,vl,yV]
 linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) (eps*(x.2+y.2+z.2))*h
def vc (F : zX (G×Bit)) : Prop :=
 (∀x,F vs x=0) ∧ (∀x,F x vs=0)
def relative (F : zX (G×Bit)) : Prop :=
 ∀ x y z,x.1=1 ∨ y.1=1 ∨ z.1=1 → c.de₂ F x y z=0
def vC (F : zX (G×Bit)) (x : G×Bit) : Bit:=x.2*F qg (base x.1)
def clean (F : zX (G×Bit)) (x y : G×Bit) : Bit:=F x y+c.de₁ (vC F) x y
lemma J5 (v : G×Bit) : c.prod vs v=v:=by
 cases v; simp [prod,vs,c.norm_left]
lemma Jb (v : G×Bit) : c.prod v vs=v:=by
 cases v; simp [prod,vs,c.norm_right]
lemma XI {F : zX (G×Bit)} (hn : vc F) : vc (c.clean F):=by
 constructor
 · intro x
   rw [clean,de₁,c.J5,hn.1]
   simp [vC,vs,zO]
 · intro x
   rw [clean,de₁,c.Jb,hn.2]
   simp [vC,vs,zO]
lemma vu (F : zX (G×Bit)) (x y z : G×Bit) :
   c.de₂ (c.clean F) x y z=c.de₂ F x y z:=by
 simp only [de₂,clean,de₁,c.prod_assoc]
 ring_nf <;> simp [show (2:Bit)=0 by decide]
lemma yl {F : zX (G×Bit)} (hn : vc F) (x : G) : c.clean F qg (base x)=0:=by
 simp [clean,vC,de₁,qg,base,prod,c.norm_left,show F (1,1) (1,0)=0 from hn.2 _,zO]
end zr
end zf
end
section
namespace zf.zr
open zf
variable {G : Type*} [Group G] (c : zr G)
lemma JW (x : G) : c.prod qg (base x)=(x,1):=by simp [qg,base,prod,c.norm_left]
lemma base_bit (x : G) : c.prod (base x) qg=(x,1):=by simp [qg,base,prod,c.norm_right]
lemma zbV : c.prod (qg (G:=G)) qg=vs:=by simp [qg,vs,prod,c.norm_left,zO]
lemma zaI (x y : G) (j : Bit) : c.prod (base x) (y,j)=(x*y,j+c.val x y):=by simp [base,prod]
lemma KY {x y : Bit} (h : x+y=0) : x=y:=by
 linear_combination h-(zO y)
lemma kh (F : zX (G×Bit)) (hn : vc F) (hr : c.relative F)
   (hg : ∀x,F qg (base x)=0) :
   ∃ (u : zX G) (chi : Kr G) (eps : Bit),F=c.form u chi eps ∧ (∀x,u 1 x=0) ∧ (∀x,u x 1=0) ∧ (∀x y,chi (x*y)=chi x+chi y):=by
 let eps:=F qg qg
 let chi (x : G):=F (base x) qg
 let u (x y : G):=F (base x) (base y)
 have h2 (x : G) (i : Bit) : F qg (x,i)=eps*i:=by
   rcases xb i with rfl|rfl
   · simpa only [mul_zero,base] using hg x
   · rw [mul_one]
     have h:=hr qg qg (base x) (Or.inl rfl)
     simp only [de₂,c.zbV,c.JW,hn.1,hg,zero_add,add_zero] at h
     exact KY h
 have h0 (x y : G) (j : Bit) :
     F (x,1) (y,j)=F (base x) (y,j)+eps*(j+c.val x y):=by
   have h:=hr qg (base x) (y,j) (Or.inl rfl)
   simp only [de₂,c.JW,c.zaI,hg,add_zero,h2] at h
   linear_combination h-(zO (F (base x) (y,j)))-(zO (eps*(j+c.val x y)))
 have h1 (x y : G) : F (base x) (y,1)=u x y+chi x+eps*c.val x y:=by
   have h:=hr (base x) qg (base y) (Or.inr (Or.inl rfl))
   simp only [de₂,c.base_bit,c.JW,hg,zero_add] at h
   have hs:=h0 x y 0
   simp only [zero_add] at hs
   change F (x,1) (base y)=u x y+eps*c.val x y at hs
   rw [hs] at h
   dsimp only [chi]
   linear_combination h-(zO (u x y))-(zO (F (base x) qg))-(zO (eps*c.val x y))
 have he : F=c.form u chi eps:=by
   funext x y
   obtain ⟨x,i⟩:=x
   obtain ⟨y,j⟩:=y
   rcases xb i with rfl|rfl <;> rcases xb j with rfl|rfl
   · simp only [form,zero_mul,mul_zero,add_zero];rfl
   · simpa [form,base,add_assoc,add_comm,add_left_comm] using h1 x y
   · simpa [form,u,base] using h0 x y 0
   · rw [h0,h1]
     dsimp only [form]
     ring_nf <;> simp [show (2:Bit)=0 by decide]
 refine ⟨u,chi,eps,he,fun x=>hn.1 _,fun x=>hn.2 _,?_⟩
 intro x y
 have h:=hr (base x) (base y) qg (Or.inr (Or.inr rfl))
 rw [he,c.vU] at h
 have hz (x : G) : u x 1=0:=hn.2 _
 simp only [base,qg,vl,yV,hz,c.norm_right,mul_one,zero_mul,mul_zero,add_zero,zero_add] at h
 linear_combination h-(zO (chi x))-(zO (chi y))-(zO (u x y))
end zf.zr
end
section
namespace zf.zr
open zf
variable {G : Type*} [Group G] (c : zr G)
def WM (u : zX G) : Prop:=(∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def Wq (z : kl G) : Prop:=(∀x y,z 1 x y=0) ∧ (∀x y,z x 1 y=0) ∧ (∀x y,z x y 1=0)
def VL (a : Kr G) : Prop := ∀ x y,a (x*y)=a x+a y
def yD (z : kl G) : Prop :=
 ∃ F : zX (G×Bit),vc F ∧ ∀ x y w,c.de₂ F x y w=z x.1 y.1 w.1
lemma KW (z : kl G) (hn : Wq z) :
   c.yD z ↔ ∃ (u : zX G) (chi : Kr G) (eps : Bit),WM u ∧ VL chi ∧
     ∀ x y w,z x y w=vl u x y w+chi x*c.val y w+eps*c.yV x y w:=by
 constructor
 · rintro ⟨F,hF,hz⟩
   have h4 : c.relative F:=by
     intro x y w h
     rw [hz]
     rcases h with h|h|h
     · rw [h,hn.1]
     · rw [h,hn.2.1]
     · rw [h,hn.2.2]
   have hrel' : c.relative (c.clean F):=fun x y w h=>(c.vu F x y w).trans (h4 _ _ _ h)
   obtain ⟨u,chi,eps,h5,h3,h2,h0⟩:=c.kh (c.clean F) (c.XI hF) hrel' (c.yl hF)
   refine ⟨u,chi,eps,⟨h3,h2⟩,h0,fun x y w=>?_⟩
   have h:=(hz (base x) (base y) (base w)).symm
   rw [←c.vu F,h5,c.vU] at h
   simpa [base] using h
 · rintro ⟨u,chi,eps,hu,h0,hz⟩
   have h1 : chi 1=0:=by simpa using h0 1 1
   refine ⟨c.form u chi eps,⟨?_,?_⟩,?_⟩
   · intro x; simp [form,vs,hu.1,h1,c.norm_left]
   · intro x; simp [form,vs,hu.2,c.norm_right]
   · intro x y w
     rw [c.vU,hz,h0]
     simp [zO]
end zf.zr
end
section
namespace zf
open zr
variable (G : Type*) [Group G]
def qM : Submodule Bit (Kr G) where
 carrier:={u | u 1=0}
 zero_mem' := rfl
 add_mem' := by intro x y hx hy; change x 1+y 1=0; rw [show x 1=0 from hx,show y 1=0 from hy,add_zero]
 smul_mem' := by intro k x hx; change k*x 1=0; rw [show x 1=0 from hx,mul_zero]
def kW : Submodule Bit (zX G) where
 carrier:={u | WM u}
 zero_mem' := ⟨fun _=>rfl,fun _=>rfl⟩
 add_mem' := by
   rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
   exact ⟨fun i=>(congrArg₂ (·+·) (hx i) (hy i)).trans (zero_add _),fun i=>(congrArg₂ (·+·) (hx' i) (hy' i)).trans (zero_add _)⟩
 smul_mem' := by
   rintro k x ⟨hx,hx'⟩
   exact ⟨fun i=>(CA_ (k*·) (hx i)).trans (mul_zero _),fun i=>(CA_ (k*·) (hx' i)).trans (mul_zero _)⟩
def zt : Submodule Bit (Kr G) where
 carrier:={u | VL u}
 zero_mem' := fun _ _=>by change (0:Bit)=0+0;simp
 add_mem' := by
   intro a b ha hb x y
   change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
   rw [ha x y,hb x y];abel
 smul_mem' := by
   intro k a ha x y
   change k*a (x*y)=k*a x+k*a y
   rw [ha x y,mul_add]
def YS : (qM G) →ₗ[Bit] (kW G) where
 toFun g:=⟨fun x y=>g.val y+g.val (x*y)+g.val x,by
   have hz : g.val 1=0:=g.property
   exact ⟨fun y=>by simp [one_mul,hz,zO],fun x=>by simp [mul_one,hz,zO]⟩⟩
 map_add' u v:=by apply Subtype.ext;funext x y;change (u.val y+v.val y)+(u.val (x*y)+v.val (x*y))+(u.val x+v.val x)=_;dsimp;abel
 map_smul' k u:=by apply SE_;funext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def JJ : (kW G) →ₗ[Bit] kl G where
 toFun:=fun u=>vl u.val
 map_add' u v:=by funext x y z;dsimp [vl];abel
 map_smul' k u:=by funext x y z;dsimp [vl];simp [mul_add]
abbrev zm:=LinearMap.range (JJ G)
abbrev zB:=LinearMap.ker (JJ G)
variable {G} (c : zr G)
def k2 : (zt G × Bit) →ₗ[Bit] kl G where
 toFun:=fun a x y w=>a.1.val x*c.val y w+a.2*c.yV x y w
 map_add' a b:=by funext x y w;dsimp;ring
 map_smul' k a:=by funext x y w;dsimp;ring
def zJ : (zt G × Bit) →ₗ[Bit] ((kl G) ⧸ zm G) :=
 (zm G).mkQ.comp (k2 c)
lemma Jc {z : kl G} (hn : Wq z) :
   c.yD z ↔ (zm G).mkQ z ∈ LinearMap.range (zJ c):=by
 rw [c.KW z hn]
 constructor
 · rintro ⟨u,a,e,hu,ha,h⟩
   refine ⟨(⟨a,ha⟩,e),?_⟩
   change Submodule.Quotient.mk (p:=zm G) (fun x y w=>a x*c.val y w+e*c.yV x y w)=Submodule.Quotient.mk z
   apply (Submodule.Quotient.eq (zm G)).mpr
   refine ⟨⟨u,hu⟩,?_⟩
   funext x y w
   change vl u x y w=(a x*c.val y w+e*c.yV x y w)-z x y w
   rw [h]
   linear_combination zO (vl u x y w)
 · rintro ⟨⟨a,e⟩,he⟩
   change Submodule.Quotient.mk (p:=zm G) (fun x y w=>a.val x*c.val y w+e*c.yV x y w)=Submodule.Quotient.mk z at he
   obtain ⟨u,hu⟩:=(Submodule.Quotient.eq (zm G)).mp he
   refine ⟨u.val,a.val,e,u.property,a.property,fun x y w=>?_⟩
   have hh:=CF_ (CF_ (CF_ hu x) y) w
   change vl u.val x y w=(a.val x*c.val y w+e*c.yV x y w)-z x y w at hh
   linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) hh
lemma Zi [Finite G] :
   Module.finrank Bit (LinearMap.range (zJ c)) +
     Module.finrank Bit (LinearMap.ker (zJ c)) =
     Module.finrank Bit (zt G)+1:=by
 have H:=LinearMap.finrank_range_add_finrank_ker (zJ c)
 rw [Module.finrank_prod,Module.finrank_self] at H
 exact H
end zf
end
section
namespace zf.zr
open zf
variable {G : Type*} [Group G] (c : zr G)
def Twist (_ : zr G):=G × Bit
instance : Group c.Twist where
 one:=vs
 mul:=c.prod
 mul_assoc:=c.prod_assoc
 one_mul x:=by
   obtain ⟨x,j⟩:=x
   change c.prod vs (x,j)=(x,j)
   simp [prod,vs,c.norm_left]
 mul_one x:=by
   obtain ⟨x,j⟩:=x
   change c.prod (x,j) vs=(x,j)
   simp [prod,vs,c.norm_right]
 inv x:=(x.1⁻¹,x.2+c.val x.1⁻¹ x.1)
 inv_mul_cancel x:=by
   obtain ⟨x,j⟩:=x
   change (x⁻¹*x,j+c.val x⁻¹ x+j+c.val x⁻¹ x)=vs
   rw [inv_mul_cancel]
   apply CA_ (fun b:Bit=>((1:G),b))
   change j+c.val x⁻¹ x+j+c.val x⁻¹ x=0
   ring_nf
   simp [show (2:Bit)=0 by decide]
instance [Finite G] : Finite c.Twist:=inferInstanceAs (Finite (G×Bit))
def zK : c.Twist →* G where
 toFun:=Prod.fst
 map_one' := rfl
 map_mul' _ _:=rfl
lemma x0 : Function.Surjective c.zK:=fun x=>⟨base x,rfl⟩
lemma vo : c.zK.ker ≤ Subgroup.center c.Twist:=by
 rintro ⟨x,j⟩ (hx : x=1)
 subst x
 apply Subgroup.mem_center_iff.mpr
 rintro ⟨y,k⟩
 change c.prod (y,k) (1,j)=c.prod (1,j) (y,k)
 simp [prod,c.norm_left,c.norm_right,add_comm]
lemma kZ [Finite G] : Nat.card c.Twist=2*Nat.card G:=by
 change Nat.card (G×Bit)=_
 rw [Nat.card_prod,Nat.card_zmod,Nat.mul_comm]
end zf.zr
end
section
namespace zf.zr
open zf
variable {G : Type*} [Group G] (c : zr G)
def qG (F : zX (G×Bit)) (x : G) : Bit:=F (base x) qg+F qg (base x)
def x6 (F : zX (G×Bit)) : Bit:=F qg qg
def kj (F : zX (G×Bit)) (x y : G) : Bit:=c.clean F (base x) (base y)
lemma VO {F : zX (G×Bit)} (hn : vc F) (hr : c.relative F) :
   VL (qG F) ∧ WM (c.kj F) ∧
     c.clean F=c.form (c.kj F) (qG F) (x6 F):=by
 have h4 : c.relative (c.clean F):=fun x y z h=>(c.vu F x y z).trans (hr _ _ _ h)
 obtain ⟨u,h5,ep,he,h3,h2,h1⟩:=c.kh (c.clean F)
   (c.XI hn) h4 (c.yl hn)
 have h6 : h5 1=0:=by simpa using h1 1 1
 have eu : c.kj F=u:=by
   funext x y
   change c.clean F (base x) (base y)=u x y
   rw [he]
   simp [form,base]
 have em : qG F=h5:=by
   funext x
   have h:=CF_ (CF_ he (base x)) qg
   have h0 : F ((1,1) : G×Bit) (1,0)=0:=hn.2 _
   simpa [clean,vC,de₁,qg,base,prod,form,qG,h0,c.norm_right,h2] using h
 have es : x6 F=ep:=by
   have h:=CF_ (CF_ he qg) qg
   have h0 : F ((1,1) : G×Bit) (1,0)=0:=hn.2 _
   simpa [clean,vC,de₁,qg,base,prod,form,x6,h0,c.norm_left,h3,h6,zO] using h
 rw [eu,em,es]
 exact ⟨h1,⟨h3,h2⟩,he⟩
lemma wf (v : zB c.Twist) : c.relative v.val.val:=by
 intro x y z _
 exact CF_ (CF_ (CF_ v.property x) y) z
lemma jS (v : zB c.Twist) : vc v.val.val:=v.val.property
def yO : (zB c.Twist) →ₗ[Bit] (zt G × Bit) where
 toFun v:=(⟨qG v.val.val,(c.VO (c.jS v) (c.wf v)).1⟩,x6 v.val.val)
 map_add' v w:=by
   apply Prod.ext
   · apply SE_
     funext x
     change (v.val.val (base x) qg+w.val.val (base x) qg)+(v.val.val qg (base x)+w.val.val qg (base x))=_
     dsimp [qG];abel
   · rfl
 map_smul' k v:=by
   apply Prod.ext
   · apply SE_
     funext x
     change k*v.val.val (base x) qg+k*v.val.val qg (base x)=k*(v.val.val (base x) qg+v.val.val qg (base x))
     ring
   · rfl
lemma Y0 : LinearMap.range (c.yO)=LinearMap.ker (zJ c):=by
 ext p
 constructor
 · rintro ⟨v,rfl⟩
   obtain ⟨h2,hu,he⟩:=c.VO (c.jS v) (c.wf v)
   apply (Submodule.Quotient.mk_eq_zero _).mpr
   refine ⟨⟨c.kj v.val.val,hu⟩,?_⟩
   funext x y z
   have h : c.de₂ v.val.val (base x) (base y) (base z)=0 :=
     CF_ (CF_ (CF_ v.property (base x)) (base y)) (base z)
   rw [←c.vu v.val.val,he,c.vU] at h
   simp only [base,mul_zero,add_zero] at h
   change vl _ x y z=qG v.val.val x*c.val y z+x6 v.val.val*c.yV x y z
   linear_combination h-(zO (qG v.val.val x*c.val y z))-(zO (x6 v.val.val*c.yV x y z))
 · intro hp
   have hz:=(Submodule.Quotient.mk_eq_zero (zm G)).mp (show (Submodule.Quotient.mk (p:=zm G) (k2 c p))=0 from hp)
   obtain ⟨u,hu⟩:=hz
   have h1 : p.1.val 1=0:=by simpa using p.1.property 1 1
   have hn : vc (c.form u.val p.1.val p.2):=by
     exact ⟨fun x=>by simp [form,vs,u.property.1,h1,c.norm_left],
            fun x=>by simp [form,vs,u.property.2,c.norm_right]⟩
   let h0 : zB c.Twist:=⟨⟨c.form u.val p.1.val p.2,hn⟩,by
     funext x y z
     change G×Bit at x y z
     change c.de₂ (c.form u.val p.1.val p.2) x y z=0
     rw [c.vU,p.1.property]
     have h:=CF_ (CF_ (CF_ hu x.1) y.1) z.1
     change vl u.val x.1 y.1 z.1=p.1.val x.1*c.val y.1 z.1+p.2*c.yV x.1 y.1 z.1 at h
     rw [h]
     ring_nf <;> simp [show (2:Bit)=0 by decide]⟩
   refine ⟨h0,?_⟩
   apply Prod.ext
   · apply SE_
     funext x
     change qG (c.form u.val p.1.val p.2) x=p.1.val x
     simp [qG,form,base,qg,u.property.1,u.property.2,c.norm_left,c.norm_right,h1]
   · change x6 (c.form u.val p.1.val p.2)=p.2
     simp [x6,form,qg,u.property.1,c.norm_left,h1,zO]
end zf.zr
end
section
namespace zf.zr
open zf
variable {G : Type*} [Group G] (c : zr G)
def x9 (g : qM G) (x : G×Bit):=x.2*g.val x.1
def assemble (u : zB G) (g : qM G) (x y : G×Bit) : Bit :=
 u.val.val x.1 y.1+c.de₁ (x9 g) x y
lemma KN (u : zB G) (g : qM G) : vc (c.assemble u g):=by
 have h0 : g.val 1=0:=g.property
 exact ⟨fun x=>by simp [assemble,de₁,vs,prod,x9,c.norm_left,u.val.property.1,h0,zO],
   fun x=>by simp [assemble,de₁,vs,prod,x9,c.norm_right,u.val.property.2,h0,zO]⟩
lemma Jo (u : zB G) (g : qM G) :
   ∀ x y z,c.de₂ (c.assemble u g) x y z=0:=by
 intro x y z
 have h:=CF_ (CF_ (CF_ u.property x.1) y.1) z.1
 change vl u.val.val x.1 y.1 z.1=0 at h
 simp only [de₂,assemble,de₁,c.prod_assoc]
 dsimp only [prod] at *
 dsimp only [vl] at h
 linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h
def Qb : (zB G × qM G) →ₗ[Bit] zB c.Twist where
 toFun a:=⟨⟨c.assemble a.1 a.2,c.KN ..⟩,by
   funext x y z;exact c.Jo a.1 a.2 x y z⟩
 map_add' a b:=by
   apply SE_;apply SE_
   funext x y
   change c.assemble (a.1+b.1) (a.2+b.2) x y=c.assemble a.1 a.2 x y+c.assemble b.1 b.2 x y
   dsimp [assemble,de₁,x9];ring
 map_smul' k a:=by
   apply SE_;apply SE_
   funext x y
   change c.assemble (k•a.1) (k•a.2) x y=k*c.assemble a.1 a.2 x y
   dsimp [assemble,de₁,x9];ring
lemma jt (u : zB G) (g : qM G) (x : G) :
   c.assemble u g qg (base x)=g.val x:=by
 simp [assemble,de₁,qg,base,prod,x9,u.val.property.1,show g.val 1=0 from g.property,c.norm_left]
lemma XR (u : zB G) (g : qM G) (x : G) :
   c.assemble u g (base x) qg=g.val x:=by
 simp [assemble,de₁,qg,base,prod,x9,u.val.property.2,show g.val 1=0 from g.property,c.norm_right]
lemma wg (u : zB G) (g : qM G) (x y : G) :
   c.assemble u g (base x) (base y)=u.val.val x y+c.val x y*g.val (x*y):=by
 simp [assemble,de₁,base,prod,x9]
lemma Xn : Function.Injective (c.Qb):=by
 rintro ⟨u,g⟩ ⟨v,h⟩ he
 have hx (x y : G×Bit) : c.assemble u g x y=c.assemble v h x y :=
   CA_ (fun a : zB c.Twist=>a.val.val x y) he
 have hh : g=h:=by
   apply SE_
   funext x
   exact (c.jt u g x).symm.trans ((hx qg (base x)).trans (c.jt v h x))
 subst h
 apply CA_ (fun a : zB G=>(a,g))
 apply SE_;apply SE_
 funext x y
 have e:=hx (base x) (base y)
 rwa [c.wg,c.wg,add_left_inj] at e
lemma Kv : LinearMap.range (c.Qb)=LinearMap.ker (c.yO):=by
 ext v
 constructor
 · rintro ⟨⟨u,g⟩,rfl⟩
   apply Prod.ext
   · apply SE_;funext x
     change c.assemble u g (base x) qg+c.assemble u g qg (base x)=0
     rw [c.XR,c.jt,zO]
   · change c.assemble u g qg qg=0
     simp [assemble,de₁,qg,prod,x9,c.norm_left,show g.val 1=0 from g.property,u.val.property.1]
 · intro h
   have hx : qG v.val.val=0:=CA_ (fun a : zt G × Bit=>a.1.val) h
   have hz : x6 v.val.val=0:=CA_ Prod.snd (show c.yO v=0 from h)
   obtain ⟨_,hu,he⟩:=c.VO (c.jS v) (c.wf v)
   rw [hx,hz] at he
   have h0 (x y : G×Bit) : c.clean v.val.val x y=c.kj v.val.val x.1 y.1:=by
     simpa [form] using congrFun (congrFun he x) y
   let g : qM G:=⟨fun x=>v.val.val qg (base x),v.val.property.2 _⟩
   let u : zB G:=⟨⟨c.kj v.val.val,hu⟩,by
     funext x y z
     have h:=(c.vu v.val.val (base x) (base y) (base z)).trans (CF_ (CF_ (CF_ v.property (base x)) (base y)) (base z))
     change c.de₂ (c.clean v.val.val) (base x) (base y) (base z)=0 at h
     change vl (c.kj v.val.val) x y z=0
     simpa only [de₂,h0,base,prod,vl] using h⟩
   refine ⟨(u,g),?_⟩
   apply SE_;apply SE_;funext x y
   change c.kj v.val.val x.1 y.1+c.de₁ (vC v.val.val) x y=v.val.val x y
   have hh:=h0 x y
   dsimp only [clean] at hh
   linear_combination (zO (c.de₁ (vC v.val.val) x y))-hh
lemma Z7 [Finite G] :
   Module.finrank Bit (zB c.Twist)=Module.finrank Bit (zB G) +
     Module.finrank Bit (qM G)+Module.finrank Bit (LinearMap.ker (zJ c)):=by
 have h:=LinearMap.finrank_range_add_finrank_ker (c.yO)
 rw [c.Y0,←c.Kv,LinearMap.finrank_range_of_inj c.Xn,Module.finrank_prod] at h
 omega
end zf.zr
end
section
namespace zf
open zr
variable (G : Type*) [Group G]
def zD : qM G →ₗ[Bit] zB G :=
 (YS G).codRestrict _ (fun g=>by
   funext x y z
   change (g.val z+g.val (y*z)+g.val y)+(g.val z+g.val ((x*y)*z)+g.val (x*y))+
     (g.val (y*z)+g.val (x*(y*z))+g.val x)+(g.val y+g.val (x*y)+g.val x)=0
   rw [mul_assoc]
   ring_nf <;> simp [show (2:Bit)=0 by decide])
abbrev qf:=(zB G) ⧸ LinearMap.range (zD G)
noncomputable abbrev q4:=Module.finrank Bit (qf G)
noncomputable abbrev ZT:=Module.finrank Bit (zt G)
def XE : (LinearMap.ker (zD G)) ≃ₗ[Bit] (zt G) where
 toFun g:=⟨g.val.val,fun x y=>by
   have h:=CA_ (fun a : zB G=>a.val.val x y) g.property
   change g.val.val y+g.val.val (x*y)+g.val.val x=0 at h
   linear_combination h-(zO (g.val.val y))-(zO (g.val.val x))⟩
 invFun a:=⟨⟨a.val,by change a.val 1=0; simpa using a.property 1 1⟩,by
   apply SE_;apply SE_;funext x y
   change a.val y+a.val (x*y)+a.val x=0
   rw [a.property];ring_nf <;> simp [show (2:Bit)=0 by decide]⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma j9 [Finite G] :
   q4 G+Module.finrank Bit (qM G)=Module.finrank Bit (zB G)+ZT G:=by
 have hr:=(LinearMap.range (zD G)).finrank_quotient_add_finrank
 have hb:=LinearMap.finrank_range_add_finrank_ker (zD G)
 rw [(XE G).finrank_eq] at hb
 change Module.finrank Bit (qf G)+Module.finrank Bit (LinearMap.range (zD G))=Module.finrank Bit (zB G) at hr
 change Module.finrank Bit (qf G)+_=_+Module.finrank Bit (zt G)
 omega
lemma vm [Finite G] : Module.finrank Bit (qM G)+1=Nat.card G:=by
 classical
 let _:=Fintype.ofFinite G
 let f : (G→Bit) →ₗ[Bit] Bit:=LinearMap.proj (1:G)
 have hf : Function.Surjective f:=fun x=>⟨fun _=>x,rfl⟩
 have hk : f.ker=qM G:=rfl
 have h:=LinearMap.finrank_range_add_finrank_ker f
 rw [hk,LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at h
 rw [Nat.card_eq_fintype_card]
 exact (Nat.add_comm ..).trans h
variable {G} (c : zr G)
def k1 : zt G →ₗ[Bit] zt c.Twist where
 toFun a:=⟨fun x=>a.val x.1,fun x y=>a.property x.1 y.1⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma Xh : Function.Injective (k1 c):=by
 intro a b h;apply SE_;funext x
 exact CA_ (fun f : zt c.Twist=>f.val (base x)) h
def jZ : Prop := ∀a : zt c.Twist,a.val qg=0
lemma QF (hi : jZ c) : Function.Surjective (k1 c):=by
 intro a
 have ha (x : G) (j : Bit) : a.val ((x,j) : G×Bit)=a.val (base x):=by
   rcases xb j with rfl|rfl
   · rfl
   · have h:=a.property (qg : c.Twist) (base x)
     have hp : c.prod qg (base x)=(x,1):=by simp [prod,qg,base,c.norm_left]
     change a.val (c.prod qg (base x))=_ at h
     rwa [hp,hi,zero_add] at h
 have h0 (x y : G) : a.val (base (x*y))=a.val (base x)+a.val (base y):=by
   have h:=a.property (base x) (base y)
   change a.val (c.prod (base x) (base y))=_ at h
   simpa only [base,prod,zero_add,ha] using h
 refine ⟨⟨fun x=>a.val (base x),h0⟩,?_⟩
 apply SE_;funext x
 exact (ha x.1 x.2).symm
lemma Km (hi : jZ c) : ZT c.Twist=ZT G :=
 (LinearEquiv.ofBijective (k1 c) ⟨Xh c,QF c hi⟩).finrank_eq.symm
end zf
end
section
namespace ze
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
structure za (B : V →+ V →+ W) where
 base : V
 fiber : W
namespace za
variable {B : V →+ V →+ W}
lemma ext {x y : za B} (hb : x.base=y.base) (hf : x.fiber=y.fiber) : x=y:=by
 cases x
 cases y
 congr
instance : Mul (za B) :=
 ⟨fun x y=>⟨x.base+y.base,x.fiber+y.fiber+B x.base y.base⟩⟩
instance : One (za B):=⟨⟨0,0⟩⟩
instance : Inv (za B) :=
 ⟨fun x=>⟨-x.base,-x.fiber+B x.base x.base⟩⟩
@[simp] theorem Yc (x y : za B) :
 (x*y).base=x.base+y.base:=rfl
@[simp] theorem Vy (x y : za B) :
 (x*y).fiber=x.fiber+y.fiber+B x.base y.base:=rfl
@[simp] theorem inv_base (x : za B) : (x⁻¹).base = -x.base:=rfl
@[simp] theorem zcq (x : za B) :
 (x⁻¹).fiber = -x.fiber+B x.base x.base:=rfl
@[simp] theorem zbo : (1 : za B).base=0:=rfl
@[simp] theorem zaE : (1 : za B).fiber=0:=rfl
instance : Group (za B) where
 mul_assoc x y z:=by
   apply za.ext <;> simp [map_add] <;> abel
 one_mul x:=by
   apply za.ext <;> simp
 mul_one x:=by
   apply za.ext <;> simp
 inv_mul_cancel x:=by
   apply za.ext <;> simp
def qP (B : V →+ V →+ W) : za B →* Multiplicative V where
 toFun x:=Multiplicative.ofAdd x.base
 map_mul' _ _:=rfl
 map_one' := rfl
def xA (B : V →+ V →+ W) : za B ≃ V × W where
 toFun x:=(x.base,x.fiber)
 invFun x:=⟨x.1,x.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
lemma card (B : V →+ V →+ W) :
   Nat.card (za B)=Nat.card V*Nat.card W:=by
 rw [Nat.card_congr (xA B),Nat.card_prod]
open scoped commutatorElement
lemma z9 (x y : za B) :
   ⁅x,y⁆ = ⟨0,B x.base y.base - B y.base x.base⟩:=by
 rw [commutatorElement_def]
 apply za.ext <;> simp [map_add,map_neg]
 abel
lemma wR (w : W) :
   (⟨0,w⟩ : za B) ∈ Subgroup.center (za B):=by
 rw [Subgroup.mem_center_iff]
 intro y
 apply za.ext <;> simp
 abel
def zL (B : V →+ V →+ W) : Prop :=
 ∀ w : W,∃ u v : V,B u v - B v u=w
variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}
end za
end ze
end
namespace ze.vw
lemma xC (d : ℕ) :
   Nat.card ((i : Fin d) × Fin i.val)=d*(d - 1) / 2:=by
 rw [Nat.card_sigma]
 simp only [Nat.card_fin]
 exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)
end ze.vw

section
namespace ze.zc
open CategoryTheory
abbrev V (d : ℕ):=Fin d → ZMod 2
abbrev yU (d : ℕ):=(Σ i : Fin d,Fin i.val) ⊕ Fin d
abbrev P (d s : ℕ):=yU d → V s
variable {d s : ℕ}
def row : yU d → Fin d:=Sum.elim Sigma.fst id
def col : yU d → Fin d :=
 Sum.elim (fun h=>⟨h.2.val,h.2.isLt.trans h.1.isLt⟩) id
def form (a : P d s) : V d →+ V d →+ V s where
 toFun x :=
   { toFun:=fun y => ∑ l,(x (row l)*y (col l)) • a l
     map_zero' := by simp
     map_add' := by
       intro y z
       simp only [Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib] }
 map_zero' := by ext y; simp
 map_add' := by
   intro x y
   ext z
   simp [add_mul,add_smul,Finset.sum_add_distrib]
abbrev G (a : P d s):=za (form a)
instance (a : P d s) : Finite (G a):=Finite.of_equiv _ (za.xA _).symm
end ze.zc
end
section
namespace ze.zc
variable {d s : ℕ}
lemma Kb (a b : P d s) : form (a+b)=form a+form b:=by
 apply AddMonoidHom.ext
 intro x
 apply AddMonoidHom.ext
 intro y
 change (∑ l,(x (row l)*y (col l)) • (a l+b l)) =
   (∑ l,(x (row l)*y (col l)) • a l) + ∑ l,(x (row l)*y (col l)) • b l
 simp only [smul_add,Finset.sum_add_distrib]
lemma qX (v : V s) : v+v=0:=by
 ext i
 exact (show ∀ z : ZMod 2,z+z=0 by decide) (v i)
def KR (A B : V d →+ V d →+ V s) :
   za (A+B.flip) ≃* za (A+B) where
 toFun x:=⟨x.base,x.fiber+B x.base x.base⟩
 invFun x:=⟨x.base,x.fiber - B x.base x.base⟩
 left_inv x:=by
                  apply za.ext; · rfl
                  exact add_sub_cancel_right _ _
 right_inv x:=by
                   apply za.ext; · rfl
                   exact sub_add_cancel _ _
 map_mul' x y:=by
   apply za.ext
   · rfl
   · change (x.fiber+y.fiber+(A x.base y.base+B y.base x.base)) +
       B (x.base+y.base) (x.base+y.base) =
       (x.fiber+B x.base x.base)+(y.fiber+B y.base y.base) +
         (A x.base y.base+B x.base y.base)
     simp only [map_add,AddMonoidHom.add_apply]
     nth_rewrite 2 [← add_zero (B x.base y.base)]
     rw [← qX (B y.base x.base)]
     abel
noncomputable def Vv (a b : P d s) :
   za (form a+(form b).flip) ≃* G (a+b):=by
 unfold G
 rw [Kb]
 exact KR (form a) (form b)
end ze.zc
end
section
namespace ze.zc
variable {d s : ℕ}
def bit (i : Fin d) : V d:=Pi.single i 1
lemma YW (l : yU d) : col l ≤ row l:=by
 rcases l with ⟨i,j⟩|i
 · exact j.isLt.le
 · exact le_rfl
lemma za6 : Function.Injective (fun l : yU d=>(row l,col l)):=by
 rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
 · obtain rfl : i=k:=CA_ Prod.fst h
   have h0 : j.val=n.val:=CA_ (fun p=>(p.2 : Fin d).val) h
   obtain rfl : j=n:=Fin.ext h0
   rfl
 · have h1 : i=k:=CA_ Prod.fst h
   have h2 : j.val=k.val:=CA_ (fun p=>(p.2 : Fin d).val) h
   have hj:=j.isLt
   subst k
   omega
 · have h1 : i=k:=CA_ Prod.fst h
   have h2 : i.val=n.val:=CA_ (fun p=>(p.2 : Fin d).val) h
   have hn:=n.isLt
   subst i
   omega
 · obtain rfl : i=k:=CA_ Prod.fst h
   rfl
lemma qO (a : P d s) (l : yU d) :
   form a (bit (row l)) (bit (col l))=a l:=by
 change (∑ k,(bit (row l) (row k)*bit (col l) (col k)) • a k)=a l
 rw [Fintype.sum_eq_single l]
 · simp [bit]
 · intro k hk
   by_cases hr : row k=row l
   · have hc : col k ≠ col l:=fun hc=>hk (za6 <| Prod.ext hr hc)
     simp [bit,Pi.single_apply,hc]
   · simp [bit,Pi.single_apply,hr]
lemma jU (a : P d s) (i j : Fin d) (h : i < j) :
   form a (bit i) (bit j)=0:=by
 change (∑ l,(bit i (row l)*bit j (col l)) • a l)=0
 apply Finset.sum_eq_zero
 intro l _
 by_cases hr : row l=i
 · have hc : col l ≠ j:=by
     intro hc
     have h0:=YW l
     rw [hr,hc] at h0
     exact h.not_ge h0
   simp [bit,Pi.single_apply,hc]
 · simp [bit,Pi.single_apply,hr]
lemma ZG {W : Type*} [AddCommGroup W] (b c : V d →+ W)
   (h : ∀ i,b (bit i)=c (bit i)) : b=c:=by
 apply AddMonoidHom.ext
 intro x
 induction x using Pi.single_induction with
 | zero=>simp
 | add x y hx hy=>simp [hx,hy]
 | single i a =>
   have h0 : ∀ b : ZMod 2,b=0 ∨ b=1:=by decide
   rcases h0 a with rfl|rfl
   · simp
   · exact h i
def xf (B : V d →+ V d →+ V s) : P d s:=fun l=>B (bit (row l)) (bit (col l))
def xd (B : V d →+ V d →+ V s) : P d s:=fun l =>
 if row l=col l then 0 else B (bit (col l)) (bit (row l))
lemma XA (B : V d →+ V d →+ V s) :
   B=form (xf B)+(form (xd B)).flip:=by
 apply ZG
 intro i
 apply ZG
 intro j
 change B (bit i) (bit j)=form (xf B) (bit i) (bit j) +
   form (xd B) (bit j) (bit i)
 rcases lt_trichotomy i j with hij | rfl | hji
 · let l : yU d := .inl ⟨j,⟨i.val,hij⟩⟩
   rw [jU _ _ _ hij,zero_add]
   change _=form (xd B) (bit (row l)) (bit (col l))
   rw [qO]
   simp [xd,l,row,col,ne_of_gt hij]
 · let l : yU d := .inr i
   change _=form (xf B) (bit (row l)) (bit (col l)) +
     form (xd B) (bit (row l)) (bit (col l))
   rw [qO,qO]
   simp [l,row,col,xf,xd]
 · let l : yU d := .inl ⟨i,⟨j.val,hji⟩⟩
   rw [jU _ _ _ hji,add_zero]
   change _=form (xf B) (bit (row l)) (bit (col l))
   rw [qO]
   rfl
noncomputable def jg (B : V d →+ V d →+ V s) :
   za B ≃* G (xf B+xd B):=by
 let zbO {b c : V d →+ V d →+ V s} (h : b=c) : za b ≃* za c:=h ▸ MulEquiv.refl _
 apply (zbO (XA B)).trans
 exact Vv _ _
end ze.zc
end
section
namespace ze.zc
open scoped commutatorElement
structure qc (E : Type*) [Group E] (d s : ℕ) where
 incl : Multiplicative (V s) →* E
 proj : E →* Multiplicative (V d)
 wY : Function.Injective incl
 VP : Function.Surjective proj
 wU : proj.ker=incl.range
 central : ∀ v : Multiplicative (V s),∀ x : E,Commute (incl v) x
namespace qc
variable {E : Type*} [Group E] {d s : ℕ} (S : qc E d s)
def liftK (w : V s) : E:=S.incl (Multiplicative.ofAdd w)
def base (x : E) : V d:=(S.proj x).toAdd
@[simp] lemma zaa : S.liftK 0=1:=S.incl.map_one
@[simp] lemma Wm (a b : V s) : S.liftK (a+b)=S.liftK a*S.liftK b:=S.incl.map_mul ..
@[simp] lemma base_one : S.base 1=0:=congrArg Multiplicative.toAdd S.proj.map_one
@[simp] lemma Ks (x y : E) : S.base (x*y)=S.base x+S.base y :=
 CA_ Multiplicative.toAdd (S.proj.map_mul ..)
lemma yR (v : V s) (x : E) : Commute (S.liftK v) x:=S.central _ _
lemma zaQ : Function.Injective S.liftK:=fun _ _ h=>CA_ Multiplicative.toAdd (S.wY h)
lemma zaJ (v : V s) : S.base (S.liftK v)=0:=by
 change S.liftK v ∈ S.proj.ker
 rw [S.wU]
 exact ⟨_,rfl⟩
lemma exists_lift {x : E} (hx : S.base x=0) : ∃ w : V s,S.liftK w=x:=by
 change x ∈ S.proj.ker at hx
 rw [S.wU] at hx
 exact hx
lemma jl : Function.Surjective S.base:=fun w=>S.VP (Multiplicative.ofAdd w)
lemma QV (x : E) : ∃ w,S.liftK w=x*x:=by
 apply S.exists_lift
 rw [Ks,qX]
end qc
end ze.zc
end
namespace ze.zc
lemma zC {G : Type*} [Group G] [Finite G] {d : ℕ}
   (h : ∀ x : G,x*x=1) (hcard : Nat.card G=2^d) :
   Nonempty (G ≃* Multiplicative (V d)):=by
 classical
 have h0 (x : G) : x⁻¹=x:=inv_eq_of_mul_eq_one_left (h x)
 let _ : CommGroup G:={ ‹Group G› with
   mul_comm:=fun x y=>by
     calc x*y=(x*y)⁻¹ := (h0 _).symm
          _=y*x:=by rw [mul_inv_rev,h0,h0] }
 let _ : Module (ZMod 2) (Additive G):=AddCommGroup.zmodModule (fun x=>by
   rw [two_nsmul]
   exact h x.toMul)
 let _ : Fintype (Additive G):=Fintype.ofFinite _
 have hc:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Additive G)
 rw [← Nat.card_eq_fintype_card,ZMod.card] at hc
 change Nat.card G=2^Module.finrank (ZMod 2) (Additive G) at hc
 rw [hcard] at hc
 have hd : Module.finrank (ZMod 2) (Additive G)=d :=
   Nat.pow_right_injective (by decide : 2 ≤ 2) hc.symm
 let e:=(Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd).equivFun
 exact ⟨e.toAddEquiv.toMultiplicativeRight⟩
noncomputable def Kp {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {d s : ℕ}
   (hc : H ≤ Subgroup.center G) (h : H ≃* Multiplicative (V s))
   (q : G ⧸ H ≃* Multiplicative (V d)) : qc G d s where
 incl:=H.subtype.comp h.symm.toMonoidHom
 proj:=q.toMonoidHom.comp (QuotientGroup.mk' H)
 wY:=Subtype.val_injective.comp h.symm.injective
 VP:=q.surjective.comp (QS_ H)
 wU:=by
   ext x
   constructor
   · intro hx
     change q ((QuotientGroup.mk' H) x)=1 at hx
     have hh : x ∈ H:=(QuotientGroup.eq_one_iff x).mp (q.injective (hx.trans q.map_one.symm))
     exact ⟨h ⟨x,hh⟩,by simp⟩
   · rintro ⟨w,rfl⟩
     change q ((QuotientGroup.mk' H) ((h.symm w : H) : G))=1
     simp
 central v x:=by
   have hcomm:=Subgroup.mem_center_iff.mp (hc (h.symm v).property) x
   exact hcomm.symm
end ze.zc

section
namespace ze.zc.qc
open CategoryTheory
variable {E : Type*} [Group E] {d s : ℕ}
variable (S : qc E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x,S.base (σ x)=x)
variable (hmul : ∀ x y,σ x * σ y=S.liftK (B x y) * σ (x+y))
include hmul in
lemma X0 : σ 0=1:=by
 have he:=hmul 0 0
 simp only [map_zero,S.zaa,one_mul,zero_add] at he
 exact mul_right_cancel (b := σ 0) (he.trans (one_mul _).symm)
include hπ in
lemma Ku (z : E) : ∃ w,S.liftK w * σ (S.base z)=z:=by
 have hb : S.base (z*(σ (S.base z))⁻¹)=0:=by
   change (S.proj (z*(σ (S.base z))⁻¹)).toAdd=0
   rw [map_mul,map_inv]
   change S.base z + -S.base (σ (S.base z))=0
   rw [hπ,add_neg_cancel]
 obtain ⟨w,hw⟩:=S.exists_lift hb
 exact ⟨w,by rw [hw,mul_assoc,inv_mul_cancel,mul_one]⟩
def zai : za B →* E where
 toFun z:=S.liftK z.fiber * σ z.base
 map_one' := by simp [X0 S σ B hmul]
 map_mul' x y:=by
   change S.liftK (x.fiber+y.fiber+B x.base y.base)*σ (x.base+y.base)=_
   rw [S.Wm,S.Wm,mul_assoc,mul_assoc,← hmul]
   rw [mul_assoc,(S.yR y.fiber (σ x.base)).symm.left_comm]
noncomputable def Wy : za B ≃* E:=by
 apply MulEquiv.ofBijective (zai S σ B hmul)
 constructor
 · rintro ⟨u,w⟩ ⟨v,t⟩ h
   change S.liftK w * σ u=S.liftK t * σ v at h
   have hb:=CA_ S.base h
   simp only [S.Ks,S.zaJ,zero_add,hπ] at hb
   subst v
   obtain rfl:=S.zaQ (mul_right_cancel h)
   rfl
 · intro z
   obtain ⟨w,hw⟩:=S.Ku σ hπ z
   exact ⟨⟨S.base z,w⟩,hw⟩
end ze.zc.qc
end
section
namespace ze.zc.qc
open scoped commutatorElement
lemma Zd {E : Type*} [Group E] {d s : ℕ} (S : qc E d s) (g : E) :
   ∃ h : E →* Multiplicative (V s),(∀ x,g*x=S.liftK (h x).toAdd*x*g) ∧
     (∀ w,h (S.liftK w)=1):=by
 classical
 have hc (x : E) : ⁅g,x⁆ ∈ S.incl.range:=by
   rw [← S.wU]
   change S.proj ⁅g,x⁆ = 1
   simpa only [map_commutatorElement] using
     (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (S.proj g) (S.proj x)))
 choose c he using hc
 have central (x y : E) : Commute ⁅g,x⁆ y:=he x ▸ S.central (c x) y
 let h : E →* Multiplicative (V s):={
   toFun:=c
   map_one' := S.wY (by rw [he,commutatorElement_one_right,S.incl.map_one])
   map_mul' := fun x y=>S.wY (by
     rw [he,S.incl.map_mul,he,he,commutatorElement_mul_right_eq_mul_conj]
     rw [mul_assoc ⁅g,x⁆ x,(central y x).symm.eq,← mul_assoc,mul_inv_cancel_right]) }
 refine ⟨h,?_,?_⟩
 · intro x
   change g*x=S.incl (c x)*x*g
   rw [he,commutatorElement_def]
   group
 · intro w
   apply S.wY
   change S.incl (c (S.liftK w))=S.incl 1
   rw [he,S.incl.map_one]
   exact (S.yR w g).symm.commutator_eq
end ze.zc.qc
end
section
namespace ze.zc.qc
variable {E : Type*} [Group E] {d s : ℕ} (S : qc E d s)
structure yj where
 sec : V d → E
 bil : V d →+ V d →+ V s
 X6 : sec 0=1
 XW : ∀ x y,sec x*sec y=S.liftK (bil x y)*sec (x+y)
lemma J2 (b : ZMod 2) : b=0 ∨ b=1 :=
 (show ∀ b : ZMod 2,b=0 ∨ b=1 by decide) b
def kx (g : E) (b : ZMod 2) : E:=if b=1 then g else 1
lemma WV (g : E) (z : V s) (hz : S.liftK z=g*g) (a b : ZMod 2) :
   kx g a*kx g b=S.liftK ((a*b) • z)*kx g (a+b):=by
 rcases J2 a with rfl|rfl <;> rcases J2 b with rfl|rfl <;>
   simp [kx,show (1+1 : ZMod 2)=0 by decide,hz]
lemma zaN (g y : E) (v : V s) (h : g*y=S.liftK v*y*g) (u : ZMod 2) :
   kx g u*y=S.liftK (u • v)*y*kx g u:=by
 rcases J2 u with rfl|rfl <;> simp [kx,h]
lemma Jd (x b y b' X B : E) (a c z : V s)
   (hbase : x*y=S.liftK a*X)
   (hcross : b*y=S.liftK c*y*b)
   (hbit : b*b' = S.liftK z*B) :
   (x*b)*(y*b')=S.liftK (a+c+z)*(X*B):=by
 calc
   _=x*(b*y)*b' := by group
   _=(x*S.liftK c)*(y*(b*b')):=by rw [hcross]; group
   _=S.liftK c*((x*y)*(b*b')):=by rw [←(S.yR c x).eq]; group
   _=S.liftK c*((S.liftK a*X)*(S.liftK z*B)):=by rw [hbase,hbit]
   _=S.liftK c*(S.liftK a*(X*S.liftK z)*B):=by group
   _=S.liftK (c+a+z)*(X*B):=by rw [←(S.yR z X).eq]; simp [mul_assoc]
   _=_:=by rw [add_comm c a]
def KQ (i : Fin d) (L : V d →+ V s) (z : V s) : V d →+ V d →+ V s where
 toFun x :=
   { toFun:=fun y=>x i • L y+(x i*y i) • z
     map_zero' := by simp
     map_add' := by intro a b; simp [map_add,smul_add,mul_add,add_smul]; abel }
 map_zero' := by apply AddMonoidHom.ext; intro x; simp
 map_add' := by
   intro x y
   apply AddMonoidHom.ext
   intro v
   simp [add_mul,add_smul]
   abel
noncomputable def Y4 (C : yj S) (h : E →* Multiplicative (V s))
   (hc : ∀ w,h (S.liftK w)=1) : V d →+ V s where
 toFun x:=(h (C.sec x)).toAdd
 map_zero' := by rw [C.X6,map_one]; rfl
 map_add' x y:=by
   have hm:=CA_ h (C.XW x y)
   rw [map_mul,map_mul,hc,one_mul] at hm
   exact CA_ Multiplicative.toAdd hm.symm
noncomputable def adjoin (C : yj S) (g : E) (i : Fin d) : yj S:=by
 let z:=Classical.choose (S.QV g)
 have hz : S.liftK z=g*g:=Classical.choose_spec (S.QV g)
 let h:=Classical.choose (S.Zd g)
 have hh:=Classical.choose_spec (S.Zd g)
 let L:=S.Y4 C h hh.2
 exact
   { sec:=fun x=>C.sec x*kx g (x i)
     bil:=C.bil+KQ i L z
     X6:=by simp [C.X6,kx]
     XW:=by
       intro x y
       exact S.Jd _ _ _ _ _ _ (C.bil x y) (x i • L y) ((x i*y i) • z)
         (C.XW x y) (S.zaN g (C.sec y) (L y) (hh.1 _) (x i))
         (S.WV g z hz (x i) (y i)) |>.trans (by
           congr 2
           exact add_assoc _ _ _) }
end ze.zc.qc
end
section
namespace ze.zc.qc
variable {E : Type*} [Group E] {d s : ℕ} (S : qc E d s)
def ZO : yj S where
 sec _:=1
 bil:=0
 X6:=rfl
 XW x y:=by change 1*1=S.liftK 0*1; simp
lemma Yl (g : E) (i : Fin d) (hg : S.base g=bit i) (b : ZMod 2) :
   S.base (kx g b)=Pi.single i b:=by
 rcases (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) b with rfl|rfl <;>
   simp [kx,bit,hg]
lemma WE (I : Finset (Fin d)) :
   ∃ C : yj S,∀ x,S.base (C.sec x) = ∑ i ∈ I,Pi.single i (x i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact ⟨S.ZO,fun x=>by simp [ZO]⟩
 | insert i I hi ih =>
   obtain ⟨C,hC⟩:=ih
   obtain ⟨g,hg⟩:=S.jl (bit i)
   refine ⟨S.adjoin C g i,?_⟩
   intro x
   change S.base (C.sec x*kx g (x i))=_
   rw [S.Ks,hC,S.Yl g i hg,Finset.sum_insert hi,add_comm]
lemma jm :
   ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
     (∀ x,S.base (σ x)=x) ∧ (∀ x y,σ x * σ y=S.liftK (B x y) * σ (x+y)):=by
 obtain ⟨C,hC⟩:=S.WE Finset.univ
 refine ⟨C.sec,C.bil,?_,C.XW⟩
 intro x
 exact (hC x).trans (Finset.univ_sum_single x)
end ze.zc.qc
end
section
namespace ze.zc
open CategoryTheory
def zb (E : Type*) [Group E] : Subgroup E :=
 Subgroup.closure (Set.range fun x : E=>x*x)
end ze.zc
end
namespace ze.zc
lemma YD : frattini (Multiplicative (ZMod 2)) = ⊥ := by
 let _ : Fact (Nat.card (Multiplicative (ZMod 2))).Prime:=⟨by
   change (Nat.card (ZMod 2)).Prime
   rw [Nat.card_zmod]
   decide⟩
 apply le_antisymm _ bot_le
 apply frattini_le_coatom
 refine ⟨bot_ne_top,?_⟩
 intro H h
 exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance zat {E : Type*} [Group E] : (zb E).Normal:=by
 apply Subgroup.normalizer_eq_top_iff.mp
 apply top_unique
 apply Subgroup.le_normalizer_closure_iff.mpr
 rintro h _ _ ⟨g,rfl⟩
 apply Subgroup.subset_closure
 exact ⟨h*g*h⁻¹,by group⟩
lemma xn {E : Type*} [Group E] [Finite E] : frattini E ≤ zb E:=by
 let K:=zb E
 let π := QuotientGroup.mk' K
 have hq (x : E ⧸ K) : x*x=1:=by
   obtain ⟨y,rfl⟩:=QS_ K x
   rw [← map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
 have h2 : IsPGroup 2 (E ⧸ K):=fun x=>⟨1,by rw [pow_one,pow_two]; exact hq x⟩
 obtain ⟨n,hn⟩:=h2.exists_card_eq
 obtain ⟨e⟩:=zC hq hn
 intro x hx
 apply (QuotientGroup.eq_one_iff x).mp
 apply e.injective
 rw [map_one]
 have h1 (i : Fin n) :
     ((e (π x)).toAdd i)=0:=by
   let f : Multiplicative (V n) →* Multiplicative (ZMod 2) :=
     { toFun:=fun v=>Multiplicative.ofAdd (v.toAdd i)
       map_mul' := fun _ _=>rfl
       map_one' := rfl }
   have h3 : Function.Surjective f:=fun v=>⟨Multiplicative.ofAdd (fun _=>v.toAdd),rfl⟩
   let ψ := f.comp (e.toMonoidHom.comp π)
   have hφ : Function.Surjective ψ := h3.comp (e.surjective.comp (QS_ K))
   have h0:=(frattini_le_comap_frattini_of_surjective hφ) hx
   change ψ x ∈ frattini (Multiplicative (ZMod 2)) at h0
   rw [YD] at h0
   exact CA_ Multiplicative.toAdd (Subgroup.mem_bot.mp h0)
 exact CA_ Multiplicative.ofAdd (funext h1)
end ze.zc

namespace ze.zc
lemma y8 {G : Type*} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
   (hc : Nat.card G=p^m) (H : Subgroup G) (hH : IsCoatom H) : H.index=p:=by
 let hp:=(Fact.out : p.Prime)
 have hg : IsPGroup p G:=IsPGroup.of_card hc
 obtain ⟨h,hh⟩:=(hg.to_subgroup H).exists_card_eq
 have h4 : h < m:=by
   have ht : Nat.card H < Nat.card G:=lt_of_le_of_ne (H.card_le_card_group) (fun he=>hH.1 (H.eq_top_of_card_eq he))
   rw [hh,hc] at ht
   exact lt_of_not_ge (fun hi=>ht.not_ge (PLR_ hp.pos hi))
 obtain ⟨J,hJ,h3⟩:=Sylow.exists_subgroup_card_pow_succ (G:=G)
   (hc ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) hh
 have h2 : H ≠ J:=by
   intro he
   rw [← he,hh] at hJ
   exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self h)).ne hJ
 have h0:=hH.2 J (lt_of_le_of_ne h3 h2)
 have h1:=H.index_mul_card
 rw [h0,Subgroup.card_top] at hJ
 rw [hJ,hh,pow_succ,Nat.mul_comm (p^h) p] at h1
 exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) h1
lemma qp {G : Type*} [Group G] [Finite G] {m : ℕ}
   (hc : Nat.card G=2^m) :
   Subgroup.closure (Set.range (fun z : G=>z*z)) ≤ frattini G:=by
 simp only [frattini,Order.radical,le_iInf_iff]
 intro H hH
 apply (Subgroup.closure_le _).mpr
 rintro _ ⟨z,rfl⟩
 exact H.mul_self_mem_of_index_two (y8 hc H hH) z
end ze.zc

section
namespace ze.zc
open CategoryTheory
lemma zA {G : Type*} [Group G] [Finite G] {m : ℕ}
   (h : Nat.card G=2^m) : frattini G=zb G :=
 le_antisymm xn (qp h)
end ze.zc
end
section
namespace zf
open zr
variable {G : Type*} [Group G] (c : zr G)
def xW : (zt G) →ₗ[Bit] (kl G ⧸ zm G) :=
 (zJ c).comp (LinearMap.inl Bit _ _)
abbrev Q0:=LinearMap.ker (xW c)
def v9 : LinearMap.ker (zJ c) →ₗ[Bit] Bit :=
 (LinearMap.snd Bit _ _).comp (LinearMap.ker (zJ c)).subtype
noncomputable def j5:=Module.finrank Bit (LinearMap.range (v9 c))
lemma J4 : j5 c ≤ 1 :=
 (Submodule.finrank_le (LinearMap.range (v9 c))).trans_eq (Module.finrank_self ..)
def zbn : Q0 c ≃ₗ[Bit] (LinearMap.ker (v9 c)) where
 toFun a:=⟨⟨(a.val,0),a.property⟩,rfl⟩
 invFun p:=⟨p.val.val.1,by
   have hz : p.val.val.2=0:=p.property
   change zJ c (p.val.val.1,0)=0
   rw [←hz];exact p.val.property⟩
 left_inv _:=rfl
 right_inv p:=by
   apply SE_;apply SE_
   exact Prod.ext rfl (show p.val.val.2=0 from p.property).symm
 map_add' _ _:=by rfl
 map_smul' _ _:=by rfl
lemma QA [Finite G] :
   Module.finrank Bit (LinearMap.ker (zJ c)) =
     Module.finrank Bit (Q0 c)+j5 c:=by
 have h:=LinearMap.finrank_range_add_finrank_ker (v9 c)
 rw [←(zbn c).finrank_eq] at h
 exact h.symm.trans (Nat.add_comm ..)
lemma YU [Finite G] (hi : jZ c) :
   q4 c.Twist+1=q4 G+Module.finrank Bit (LinearMap.ker (zJ c)):=by
 have h0 := j9 c.Twist
 have h2 := j9 G
 have h4 := c.Z7
 have h1 := vm c.Twist
 have h3 := vm G
 rw [c.kZ] at h1
 rw [Km c hi] at h0
 omega
lemma wc [Finite G] (hi : jZ c) :
   q4 c.Twist+1=q4 G+Module.finrank Bit (Q0 c)+j5 c ∧
     Module.finrank Bit (LinearMap.range (zJ c))+q4 c.Twist=ZT G+q4 G:=by
 have h:=YU c hi
 have h' := Zi c
 refine ⟨by rw [h,QA,Nat.add_assoc],?_⟩
 change _=Module.finrank Bit (zt G)+q4 G
 omega
lemma Zq [Finite G] (h : (qg : c.Twist) ∈ frattini c.Twist) : jZ c:=by
 intro a
 let f : c.Twist →* Multiplicative Bit:={
   toFun:=fun x=>Multiplicative.ofAdd (a.val x)
   map_one' := by change a.val 1=0; simpa using a.property 1 1
   map_mul' := fun x y=>a.property x y }
 have h0 : ze.zc.zb c.Twist ≤ f.ker:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨x,rfl⟩
   change a.val (x*x)=0
   rw [a.property,zO]
 exact h0 (ze.zc.xn h)
end zf
end
section
namespace zf
open zr
variable {G H J : Type*} [Group G] [Group H] [Group J]
def Kh (f : H→*G) : kl G →ₗ[Bit] kl H where
 toFun θ x y z := θ (f x) (f y) (f z)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def QX (f : H→*G) : kW G →ₗ[Bit] kW H where
 toFun u:=⟨fun x y=>u.val (f x) (f y),⟨fun x=>by change u.val (f 1) (f x)=0;rw [map_one]; exact u.property.1 _,fun y=>by change u.val (f y) (f 1)=0;rw [map_one];exact u.property.2 _⟩⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def zF (f : H→*G) : (kl G ⧸ zm G) →ₗ[Bit] (kl H ⧸ zm H) :=
 (zm G).mapQ (zm H) (Kh f) (by
   rintro _ ⟨u,rfl⟩
   refine ⟨QX f u,?_⟩
   funext x y z
   change u.val (f y) (f z)+u.val (f (x*y)) (f z)+u.val (f x) (f (y*z))+u.val (f x) (f y)=_
   simp only [map_mul];rfl)
lemma kz (f : H→*G) (g : J→*H) : zF (f.comp g)=(zF g).comp (zF f):=by
 apply LinearMap.ext
 intro θ
 induction θ using Submodule.Quotient.induction_on with
 | _ θ => rfl
lemma jb (c : zr G) :
   LinearMap.range (zJ c)=LinearMap.ker (zF c.zK):=by
 ext v
 induction v using Submodule.Quotient.induction_on with
 | _ θ =>
   have h4 : Submodule.Quotient.mk (p:=zm G) θ ∈ LinearMap.ker (zF c.zK) ↔ c.yD θ := by
     change Submodule.Quotient.mk (p:=zm c.Twist) (Kh c.zK θ)=0 ↔ _
     rw [Submodule.Quotient.mk_eq_zero]
     constructor
     · rintro ⟨F,h⟩
       exact ⟨F.val,F.property,fun x y z=>CF_ (CF_ (CF_ h x) y) z⟩
     · rintro ⟨F,hF,h⟩
       exact ⟨⟨F,hF⟩,funext (fun x=>funext (fun y=>funext (fun z=>h x y z)))⟩
   rw [h4]
   apply Iff.symm
   by_cases hn : Wq θ
   · exact Jc c hn
   · apply iff_of_false
     · rintro ⟨F,hF,he⟩
       have h0 (g:G×Bit) : F (1,0) g=0:=hF.1 _
       have h2 (g:G×Bit) : F g (1,0)=0:=hF.2 _
       apply hn
       refine ⟨fun x y=>?_,fun x y=>?_,fun x y=>?_⟩
       · have h:=(he vs (base x) (base y)).symm
         change θ 1 x y=c.de₂ F vs (base x) (base y) at h
         simpa [de₂,prod,vs,base,c.norm_left,h0,zO] using h
       · have h:=(he (base x) vs (base y)).symm
         change θ x 1 y=c.de₂ F (base x) vs (base y) at h
         simpa [de₂,prod,vs,base,c.norm_left,c.norm_right,h0,h2,zO] using h
       · have h:=(he (base x) (base y) vs).symm
         change θ x y 1=c.de₂ F (base x) (base y) vs at h
         simpa [de₂,prod,vs,base,c.norm_right,h2,zO] using h
     · rintro ⟨p,hp⟩
       change Submodule.Quotient.mk (p:=zm G) (k2 c p)=Submodule.Quotient.mk θ at hp
       obtain ⟨u,hu⟩:=(Submodule.Quotient.eq (zm G)).mp hp
       have h3 (x y z : G) : θ x y z=vl u.val x y z+p.1.val x*c.val y z+p.2*c.yV x y z:=by
         have h:=CF_ (CF_ (CF_ hu x) y) z
         change vl u.val x y z=p.1.val x*c.val y z+p.2*c.yV x y z-θ x y z at h
         linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h
       have h1 : p.1.val 1=0:=by simpa using p.1.property 1 1
       apply hn
       refine ⟨fun x y=>?_,fun x y=>?_,fun x y=>?_⟩ <;>
         rw [h3] <;> simp [vl,yV,c.norm_right,c.norm_left,h1,u.property.1,u.property.2,zO]
lemma Qt [Finite G] (c : zr G) (hi : jZ c) :
   Module.finrank Bit (LinearMap.ker (zF c.zK))+q4 c.Twist=ZT G+q4 G:=by
 rw [←jb c]
 exact (wc c hi).2
end zf
end
section
namespace zf
open zr
variable {A : Type*} [CommGroup A]
def vv (θ : kl A) (x y z : A) : Bit :=
 θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma kF (u : zX A) (x y z : A) : vv (vl u) x y z=0:=by
 simp only [vv,vl,mul_comm y x,mul_comm z x,mul_comm z y]
 ring_nf <;> simp [show (2:Bit)=0 by decide]
def yB {I : Type*} (e : I → A) : (kl A ⧸ zm A) →ₗ[Bit] (I→I→I→Bit) :=
 (zm A).liftQ ({
   toFun:=fun θ i j k=>vv θ (e i) (e j) (e k)
   map_add' := by intro θ σ;funext i j k;dsimp [vv];abel
   map_smul' := by intro r θ;funext i j k;dsimp [vv];ring
   } : kl A →ₗ[Bit] (I→I→I→Bit)) (by
   rintro _ ⟨u,rfl⟩
   funext i j k
   exact kF u.val _ _ _)
def QY {X : Type*} (chi : Kr X) (u : zX X) (x y z : X) : Bit:=chi x*u y z
def wC {I : Type*} (chi : I→Bit) (B : I→I→Bit) (i j k : I) : Bit :=
 chi i*B j k+chi j*B i k+chi k*B i j
def jY {X : Type*} (u : zX X) (x y : X):=u x y+u y x
lemma Vo {I : Type*} (e : I→A) (chi : Kr A) (u : zX A) :
   yB e ((zm A).mkQ (QY chi u)) =
     wC (fun i=>chi (e i)) (fun i j=>jY u (e i) (e j)):=by
 funext i j k
 change vv (QY chi u) (e i) (e j) (e k)=_
 dsimp [vv,jY,QY,wC]
 ring
variable {Y : Type*} [Group Y]
end zf
end
section
namespace zf
variable {E G : Type*} [Group E] [Group G]
lemma wy (F : E →* G) (onto : Function.Surjective F)
   (central : F.ker ≤ Subgroup.center E) (hcard : Nat.card F.ker=2) :
   ∃ c : zr G,∃ e : E ≃* c.Twist,∀ x,c.zK (e x)=F x:=by
 classical
 let i : Multiplicative Bit ≃* F.ker:=mulEquivOfPrimeCardEq
   (by change Nat.card (ZMod 2)=2; simp) hcard
 let k (b : Bit) : E:=i (.ofAdd b)
 have k0 : k 0=1:=CA_ Subtype.val i.map_one
 have h5 (b d : Bit) : k (b+d)=k b*k d:=CA_ Subtype.val (i.map_mul (.ofAdd b) (.ofAdd d))
 have ki : Function.Injective k:=fun _ _ e=>CA_ Multiplicative.toAdd (i.injective (SE_ e))
 have kc (x : E) (b : Bit) : x*k b=k b*x:=Subgroup.mem_center_iff.mp (central (i (.ofAdd b)).property) x
 let s (x : G) : E:=if x=1 then 1 else (onto x).choose
 have h1 : s 1=1:=if_pos rfl
 have hs (x : G) : F (s x)=x:=by
   by_cases hx : x=1
   · subst x; rw [h1,F.map_one]
   · simpa [s,hx] using (onto x).choose_spec
 let X (x : G) (b : Bit):=k b*s x
 have xp (x : G) (b : Bit) : F (X x b)=x:=by
   change F (k b*s x)=x
   rw [F.map_mul,(show F (k b)=1 from (i (.ofAdd b)).property),hs,one_mul]
 have xi (x : G) : Function.Injective (X x):=fun _ _ e=>ki (mul_right_cancel e)
 have xs (u : E) : ∃ b,X (F u) b=u:=by
   let n : F.ker:=⟨u*(s (F u))⁻¹,by change F (_*_)=1; rw [F.map_mul,F.map_inv,hs,mul_inv_cancel]⟩
   refine ⟨(i.symm n).toAdd,?_⟩
   change (i (i.symm n) : E)*s (F u)=u
   rw [i.apply_symm_apply]
   exact inv_mul_cancel_right u _
 have h2 (x y : G) : ∃ b,X (x*y) b=s x*s y:=by
   obtain ⟨b,hb⟩:=xs (s x*s y)
   rw [F.map_mul,hs,hs] at hb
   exact ⟨b,hb⟩
 let f (x y : G):=(h2 x y).choose
 have h0 (x y : G) : X (x*y) (f x y)=s x*s y:=(h2 x y).choose_spec
 have xl (x y : G) (b d : Bit) : X x b*X y d=X (x*y) (b+d+f x y):=by
   change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
   rw [h5,h5,mul_assoc (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,h0]
   rw [mul_assoc (k b) (s x),←mul_assoc (s x),kc,mul_assoc,mul_assoc]
 have h3 (x : G) : X x 0=s x:=by change k 0*s x=_;rw [k0,one_mul]
 let c : zr G:={
   val:=f
   norm_left:=fun x=>xi x (by simpa only [one_mul,h1,h3] using (h0 1 x))
   norm_right:=fun x=>xi x (by simpa only [mul_one,h1,h3] using (h0 x 1))
   condition:=fun x y z=>by
     have eq:=mul_assoc (X x 0) (X y 0) (X z 0)
     simp only [xl,zero_add,add_zero,mul_assoc] at eq
     have hf:=xi _ eq
     dsimp only [vl]
     linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) hf
 }
 let h6 : c.Twist →* E:={
   toFun:=fun z=>X z.1 z.2
   map_one' := (h3 1).trans h1
   map_mul' := fun x y=>(xl _ _ _ _).symm
 }
 have h4 : Function.Bijective h6:=by
   constructor
   · rintro ⟨x,b⟩ ⟨y,d⟩ h
     change X x b=X y d at h
     have he:=(xp x b).symm.trans ((CA_ F h).trans (xp y d))
     subst y
     exact Prod.ext rfl (xi x h)
   · intro u
     obtain ⟨b,hb⟩:=xs u
     exact ⟨((F u,b) : G×Bit),hb⟩
 let e:=MulEquiv.ofBijective h6 h4
 refine ⟨c,e.symm,fun x => ?_⟩
 obtain ⟨u,rfl⟩:=e.surjective x
 rw [e.symm_apply_apply]
 exact (xp u.1 u.2).symm
end zf
end
section
namespace zf
open zr
variable {E G H : Type*} [Group E] [Group G] [Group H]
def zQ (f : E→*G) : zt G →ₗ[Bit] zt E where
 toFun a:=⟨fun x=>a.val (f x),fun x y=>by
   change a.val (f (x*y))=a.val (f x)+a.val (f y)
   rw [map_mul,a.property]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def j2 (f : E→*G) : zB G →ₗ[Bit] zB E where
 toFun u:=⟨QX f u.val,by
   funext x y z
   have h:=CF_ (CF_ (CF_ u.property (f x)) (f y)) (f z)
   change vl u.val.val (f x) (f y) (f z)=0 at h
   change u.val.val (f y) (f z)+u.val.val (f (x*y)) (f z)+u.val.val (f x) (f (y*z))+u.val.val (f x) (f y)=0
   simpa only [map_mul,vl] using h⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def ZK (i : E≃*G) : zt G ≃ₗ[Bit] zt E :=
 LinearEquiv.ofLinear (zQ i.toMonoidHom) (zQ i.symm.toMonoidHom)
   (by ext a x;change a.val (i.symm (i x))=a.val x;rw [i.symm_apply_apply])
   (by ext a x;change a.val (i (i.symm x))=a.val x;rw [i.apply_symm_apply])
def YO (i : E≃*G) : zB G ≃ₗ[Bit] zB E :=
 LinearEquiv.ofLinear (j2 i.toMonoidHom) (j2 i.symm.toMonoidHom)
   (by
       apply LinearMap.ext; intro a;apply SE_;apply SE_;funext x y
       change a.val.val (i.symm (i x)) (i.symm (i y))=a.val.val x y
       rw [i.symm_apply_apply,i.symm_apply_apply])
   (by
       apply LinearMap.ext; intro a;apply SE_;apply SE_;funext x y
       change a.val.val (i (i.symm x)) (i (i.symm y))=a.val.val x y
       rw [i.apply_symm_apply,i.apply_symm_apply])
lemma Q9 (i : E≃*G) : ZT E=ZT G:=(ZK i).finrank_eq.symm
lemma J1 [Finite E] [Finite G] (i : E≃*G) : q4 E=q4 G:=by
 have h1 := j9 E
 have h3 := j9 G
 have h0 := vm E
 have h2 := vm G
 rw [Nat.card_congr i.toEquiv] at h0
 rw [Q9 i,←(YO i).finrank_eq] at h1
 omega
lemma v3 (i : E≃*G) : Function.Injective (zF i.toMonoidHom):=by
 have h0 : Function.LeftInverse (zF i.symm.toMonoidHom) (zF i.toMonoidHom):=by
   intro x
   induction x using Submodule.Quotient.induction_on with
   | _ x =>
     apply congrArg (Submodule.Quotient.mk (p:=zm G))
     funext a b c
     change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
     rw [i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
 exact h0.injective
lemma Vh [Finite E] [Finite G] (f : E→*G) (hf : Function.Surjective f)
   (central : f.ker ≤ Subgroup.center E) (hc : Nat.card f.ker=2) (hΦ : f.ker ≤ frattini E) :
   Module.finrank Bit (LinearMap.ker (zF f))+q4 E=ZT G+q4 G ∧ ZT E=ZT G:=by
 obtain ⟨c,⟨i,hi⟩⟩:=wy f hf central hc
 have h3 : c.zK.comp i.toMonoidHom=f:=MonoidHom.ext hi
 have h1 : (qg:c.Twist) ∈ frattini c.Twist:=by
   obtain ⟨u,hu⟩:=i.surjective (qg:c.Twist)
   have h0 : u ∈ f.ker:=by
     rw [MonoidHom.mem_ker,←hi u,hu];rfl
   have h2 : i u∈frattini c.Twist:=frattini_le_comap_frattini_of_surjective (φ:=i.toMonoidHom) i.surjective (hΦ h0)
   rwa [hu] at h2
 have hz:=Zq c h1
 refine ⟨?_,(Q9 i).trans (Km c hz)⟩
 rw [J1 i,←h3,kz,LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr (v3 i),Submodule.comap_bot]
 exact Qt c hz
end zf
end
section
namespace zf
open zr
variable {E G : Type*} [Group E] [Group G]
def zp (f : E→*G) : qf G →ₗ[Bit] qf E :=
 (LinearMap.range (zD G)).mapQ (LinearMap.range (zD E)) (j2 f) (by
   rintro _ ⟨u,rfl⟩
   refine ⟨⟨fun x=>u.val (f x),by change u.val (f 1)=0;rw [map_one];exact u.property⟩,?_⟩
   apply SE_;apply SE_
   funext x y
   change u.val (f y)+u.val (f (x*y))+u.val (f x)=u.val (f y)+u.val (f x*f y)+u.val (f x)
   rw [map_mul])
def zbl (a : zt G) : zB G →ₗ[Bit] kl G where
 toFun u:=QY a.val u.val.val
 map_add' u v:=by funext x y z;change a.val x*(u.val.val y z+v.val.val y z)=_;rw [mul_add];rfl
 map_smul' k u:=by funext x y z;change a.val x*(k*u.val.val y z)=k*(a.val x*u.val.val y z);ring
def qe (a : zt G) : qf G →ₗ[Bit] (kl G ⧸ zm G) :=
 (LinearMap.range (zD G)).mapQ (zm G) (zbl a) (by
   rintro _ ⟨t,rfl⟩
   have ha : a.val 1=0:=by simpa using a.property 1 1
   have ht : t.val 1=0:=t.property
   let u (x y : G) : Bit:=a.val x*t.val y
   refine ⟨⟨u,⟨fun x=>by simp [u,ha],fun x=>by simp [u,ht]⟩⟩,?_⟩
   funext x y z
   change vl u x y z=a.val x*(t.val z+t.val (y*z)+t.val y)
   dsimp [vl,u]
   rw [a.property]
   ring_nf <;> simp [show (2:Bit)=0 by decide])
lemma wz (f : E→*G) (a : zt G) (v : qf G) :
   zF f (qe a v)=qe (zQ f a) (zp f v):=by
 induction v using Submodule.Quotient.induction_on with
 | _ u=>rfl
lemma xZ (c : zr G) (a : zt G) :
   qe a (Submodule.Quotient.mk (⟨⟨c.val,⟨c.norm_left,c.norm_right⟩⟩,
     funext fun x=>funext fun y=>funext fun z=>c.condition x y z⟩ : zB G))=xW c a:=by
 apply congrArg (Submodule.Quotient.mk (p:=zm G))
 funext x y z
 change a.val x*c.val y z=a.val x*c.val y z+0*_
 simp
end zf
end
section
namespace zf
open zr
variable {G : Type*} [Group G] (c : zr G)
def qu : qf G:=Submodule.Quotient.mk (⟨⟨c.val,⟨c.norm_left,c.norm_right⟩⟩,
 funext fun x=>funext fun y=>funext fun z=>c.condition x y z⟩ : zB G)
lemma Zw (h : qu c≠0) : jZ c:=by
 intro a
 by_contra hn
 have ha : a.val qg=1:=(xb _).resolve_left hn
 have hh (x : G) (i : Bit) : a.val ((x,i) : G×Bit)=a.val (base x)+i:=by
   rcases xb i with rfl|rfl
   · simp [base]
   · have hp : c.prod (base x) qg=(x,1):=by simp [prod,qg,base,c.norm_right]
     have hh:=a.property (base x) qg
     change a.val (c.prod (base x) qg)=_ at hh
     rwa [hp,ha] at hh
 apply h
 apply (Submodule.Quotient.mk_eq_zero _).mpr
 let t : qM G:=⟨fun x=>a.val (base x),by
   change a.val (1:c.Twist)=0
   simpa using a.property 1 1⟩
 refine ⟨t,?_⟩
 apply SE_;apply SE_;funext x y
 have he:=a.property (base x) (base y)
 change a.val (c.prod (base x) (base y))=a.val (base x)+a.val (base y) at he
 change a.val ((x*y,0+0+c.val x y) : G×Bit)=a.val (base x)+a.val (base y) at he
 rw [zero_add,zero_add,hh] at he
 change a.val (base y)+a.val (base (x*y))+a.val (base x)=c.val x y
 linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) he
def vJ : kl G ⧸ zm G:=(zm G).mkQ c.yV
lemma k9 (a : zt G) (e : Bit) :
   zJ c (a,e)=xW c a+e • vJ c:=by
 change (zm G).mkQ _=(zm G).mkQ _+e • (zm G).mkQ _
 rw [←map_smul,←map_add]
 congr 1
 funext x y z
 change a.val x*c.val y z+e*c.yV x y z=(a.val x*c.val y z+0*c.yV x y z)+e*c.yV x y z
 simp
lemma Vn :
   j5 c=1 ↔ vJ c ∈ LinearMap.range (xW c):=by
 have h0 : LinearMap.range (v9 c)=⊤ ↔ (1:Bit) ∈ LinearMap.range (v9 c):=by
   constructor
   · intro h;rw [h];trivial
   · intro h;apply top_unique;intro x _
     rcases xb x with rfl|rfl
     · exact Submodule.zero_mem _
     · exact h
 have h1 : j5 c=1 ↔ LinearMap.range (v9 c)=⊤ := by
   constructor
   · intro h;exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_self ..).symm)
   · intro h;rw [j5,h,finrank_top,Module.finrank_self]
 rw [h1,h0]
 constructor
 · rintro ⟨p,hp⟩
   have he : p.val.2=1:=hp
   refine ⟨p.val.1,?_⟩
   have hz : zJ c (p.val.1,p.val.2)=0:=p.property
   rw [k9,he,one_smul] at hz
   have hs : vJ c+vJ c=0:=by rw [←two_smul Bit,show (2:Bit)=0 by decide,zero_smul]
   exact add_right_cancel (hz.trans hs.symm)
 · rintro ⟨a,ha⟩
   refine ⟨⟨(a,1),?_⟩,rfl⟩
   change zJ c (a,1)=0
   rw [k9,one_smul,ha,←two_smul Bit,show (2:Bit)=0 by decide,zero_smul]
end zf
end
section
namespace zf
open zr
variable {G : Type*} [Group G]
def zr.JE (c : zr G) : zB G :=
 ⟨⟨c.val,c.norm_left,c.norm_right⟩,by funext x y z; exact c.condition x y z⟩
def va (z : zB G) : zr G :=
 ⟨z.val.val,z.val.property.1,z.val.property.2,
   fun x y w=>CF_ (CF_ (CF_ z.property x) y) w⟩
def YY (c h : zr G) (t : G → Bit)
   (eq : ∀ x y,t y+t (x*y)+t x=c.val x y - h.val x y) : c.Twist ≃* h.Twist where
 toFun x:=(x.1,x.2+t x.1)
 invFun x:=(x.1,x.2+t x.1)
 left_inv x:=Prod.ext rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,zO,add_zero])
 right_inv x:=Prod.ext rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,zO,add_zero])
 map_mul' x y:=by
   change ((x.1*y.1,x.2+y.2+c.val x.1 y.1+t (x.1*y.1)) : G × Bit) =
     (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.val x.1 y.1)
   congr 1
   linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) -(eq x.1 y.1)
noncomputable def z0 (x : qf G) : zr G :=
 va ((Submodule.Quotient.mk_surjective (LinearMap.range (zD G))) x).choose
lemma wj (c : zr G) :
   ∃ x : qf G,∃ e : c.Twist ≃* (z0 x).Twist,
     ∀ g : c.Twist,(z0 x).zK (e g)=c.zK g:=by
 let x : qf G:=Submodule.Quotient.mk c.JE
 let a:=((Submodule.Quotient.mk_surjective (LinearMap.range (zD G))) x).choose
 have h : (Submodule.Quotient.mk c.JE : qf G)=Submodule.Quotient.mk a :=
   ((Submodule.Quotient.mk_surjective (LinearMap.range (zD G))) x).choose_spec.symm
 obtain ⟨t,ht⟩:=(Submodule.Quotient.eq _).mp h
 have eq (y z : G) : t.val z+t.val (y*z)+t.val y=c.val y z - (z0 x).val y z :=
   CA_ (fun j : zB G=>j.val.val y z) ht
 exact ⟨x,YY c (z0 x) t.val eq,fun _=>rfl⟩
end zf
end
section
namespace zf
open zr
variable {G E : Type*} [Group G] [Group E]
lemma Wt :
 ∀ a b c d A B C D : Bit,a+b+c+d=0 → A+B+C+D=0 →
 a*A+b*B+c*C+d*D =
   (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c+(D*B+A*C)):=by decide
def x3 (u v w : Bit):=w+u*v+u*w+v*w
lemma JY :
 ∀ x y z xy yz xyz : Bit,
   x3 y z yz+x3 xy z xyz+x3 x yz xyz+x3 x y xy =
   (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x):=by decide
lemma VW (u : Bit) : x3 0 u u=0 ∧ x3 u 0 u=0 :=
 (show ∀u : Bit,x3 0 u u=0 ∧ x3 u 0 u=0 by decide) u
def Y9 (G : Type*) [Group G] : zB G →ₗ[Bit] (kl G ⧸ zm G) where
 toFun u:=vJ (va u)
 map_add' u v:=by
   change Submodule.Quotient.mk _=Submodule.Quotient.mk _+Submodule.Quotient.mk _
   rw [←Submodule.Quotient.mk_add]
   apply (Submodule.Quotient.eq _).mpr
   let F (x y : G):=u.val.val x y*v.val.val x y
   refine ⟨⟨F,⟨fun y=>by simp [F,u.val.property.1],fun x=>by simp [F,u.val.property.2]⟩⟩,?_⟩
   funext x y z
   have hu:=(va u).condition x y z
   have hv:=(va v).condition x y z
   exact Wt _ _ _ _ _ _ _ _ hu hv
 map_smul' k u:=by
   change vJ (va (k • u))=k • vJ (va u)
   rcases xb k with rfl|rfl
   · rw [zero_smul,zero_smul]
     apply (Submodule.Quotient.mk_eq_zero _).mpr
     exact ⟨0,by funext x y z; change (0:Bit)=0*0+0*0;simp⟩
   · rw [one_smul,one_smul]
def zbx (G : Type*) [Group G] : qf G →ₗ[Bit] (kl G ⧸ zm G) :=
 (LinearMap.range (zD G)).liftQ (Y9 G) (by
   rintro _ ⟨t,rfl⟩
   apply (Submodule.Quotient.mk_eq_zero _).mpr
   let F (x y : G):=x3 (t.val x) (t.val y) (t.val (x*y))
   have h0 : t.val 1=0:=t.property
   refine ⟨⟨F,⟨fun y=>by simpa only [F,h0,one_mul] using (VW (t.val y)).1,
     fun x=>by simpa only [F,h0,mul_one] using (VW (t.val x)).2⟩⟩,?_⟩
   funext x y z
   change x3 _ _ _+x3 _ _ (t.val ((x*y)*z)) +
     x3 _ _ _+x3 _ _ _ =
     (t.val y+t.val (x*y)+t.val x)*(t.val z+t.val ((x*y)*z)+t.val (x*y))+
     (t.val z+t.val (y*z)+t.val y)*(t.val (y*z)+t.val (x*(y*z))+t.val x)
   rw [mul_assoc]
   exact JY ..)
lemma w7 (c : zr G) : zbx G (qu c)=vJ c:=rfl
end zf
end
section
namespace zf.zx
open ze.zc
open zf
abbrev zu (d : ℕ):=Multiplicative (Fin d → Bit)
abbrev Vk (d : ℕ):=yU d → Bit
def jJ {d : ℕ} (u : Vk d) : P d 1:=fun l _=>u l
def zbh {d : ℕ} (B : V d →+ V d →+ V 1) : zB (zu d) :=
 ⟨⟨fun x y=>B x.toAdd y.toAdd 0,
   fun y=>by change B 0 y.toAdd 0=0; simp,
   fun x=>by change B x.toAdd 0 0=0; simp⟩,by
   funext x y z
   change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
     B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
   simp only [map_add,AddMonoidHom.add_apply,Pi.add_apply]
   ring_nf <;> simp [show (2:Bit)=0 by decide]⟩
def vx (d : ℕ) : Vk d →ₗ[Bit] zB (zu d) where
 toFun u:=zbh (form (jJ u))
 map_add' u v:=by
   apply SE_;apply SE_;funext x y
   change form (jJ u+jJ v) x.toAdd y.toAdd 0=_
   rw [Kb];rfl
 map_smul' a u:=by
   rcases xb a with rfl|rfl
   · simp only [zero_smul,map_zero]
     apply SE_; apply SE_; funext x y
     change form (0: P d 1) x.toAdd y.toAdd 0=0
     simp [form]
   · simp
def yp (d : ℕ) : Vk d →ₗ[Bit] qf (zu d) :=
 (LinearMap.range (zD (zu d))).mkQ.comp (vx d)
lemma WR (d : ℕ) : Function.Injective (yp d):=by
 apply LinearMap.ker_eq_bot.mp
 apply le_bot_iff.mp
 intro u hu
 obtain ⟨g,hg⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show yp d u=0 from hu)
 let C (x y : V d) : Bit:=form (jJ u) x y 0
 have eq (x y : V d) : g.val (.ofAdd y)+g.val (.ofAdd (x+y))+g.val (.ofAdd x)=C x y :=
   CA_ (fun z : zB (zu d)=>z.val.val (.ofAdd x) (.ofAdd y)) hg
 have h2 (x y : V d) : C x y=C y x:=by
   rw [←eq,←eq y x,add_comm y x]
   abel
 have h0 (x : V d) : C x x=0:=by
   rw [←eq,qX]
   rw [show g.val (.ofAdd 0)=0 from g.property,add_zero,zO]
 change u=0
 funext l
 rcases l with p | i
 · let k:=(Sum.inl p : yU d)
   have h1 : col k < row k:=p.2.isLt
   calc
     u (.inl p)=C (bit (row k)) (bit (col k)):=(CF_ (qO (jJ u) k) 0).symm
     _=C (bit (col k)) (bit (row k)):=h2 _ _
     _=0:=CF_ (jU (jJ u) _ _ h1) 0
 · exact (CF_ (qO (jJ u) (.inr i)) 0).symm.trans (h0 (bit i))
end zf.zx
end
section
namespace zf.zx
open ze.zc
open zf zr
def Wo {d : ℕ} (c : zr (zu d)) : Multiplicative (V 1) →* c.Twist where
 toFun w:=(1,w.toAdd 0)
 map_one' := rfl
 map_mul' u v:=by
   change ((1 : zu d),u.toAdd 0+v.toAdd 0)=c.prod (1,u.toAdd 0) (1,v.toAdd 0)
   simp [prod,c.norm_left]
def zcI {d : ℕ} (c : zr (zu d)) : qc c.Twist d 1 where
 incl:=Wo c
 proj:=c.zK
 wY:=by
   intro w z h
   have eq : w.toAdd 0=z.toAdd 0:=CA_ Prod.snd h
   apply Multiplicative.toAdd.injective; funext j
   exact (Subsingleton.elim j (0:Fin 1)) ▸ eq
 VP:=c.x0
 wU:=by
   ext z
   constructor
   · intro h
     refine ⟨.ofAdd (fun _=>z.2),?_⟩
     exact Prod.ext (show 1=z.1 from h.symm) rfl
   · rintro ⟨w,rfl⟩; rfl
 central w x:=(Subgroup.mem_center_iff.mp (c.vo (show Wo c w ∈ c.zK.ker from rfl)) x).symm
lemma Jx {d : ℕ} (c : zr (zu d)) :
   ∃ (B : V d →+ V d →+ V 1) (u : Kr (zu d)),u 1=0 ∧
     ∀ x y : zu d,u x+u y+c.val x y=B x.toAdd y.toAdd 0+u (x*y):=by
 obtain ⟨σ,B,hπ,hm⟩:=(zcI c).jm
 refine ⟨B,fun x=>(σ x.toAdd).2,CA_ Prod.snd (qc.X0 (zcI c) σ B hm),?_⟩
 intro x y
 have h:=CA_ Prod.snd (hm x.toAdd y.toAdd)
 have hx (a : zu d) : (σ a.toAdd).1=a:=CA_ Multiplicative.ofAdd (hπ a.toAdd)
 change (σ x.toAdd).2+(σ y.toAdd).2+c.val (σ x.toAdd).1 (σ y.toAdd).1 =
   B x.toAdd y.toAdd 0+(σ (x.toAdd+y.toAdd)).2+c.val 1 (σ (x.toAdd+y.toAdd)).1 at h
 rw [hx,hx,c.norm_left,add_zero] at h
 exact h
lemma QK (d : ℕ) : Function.Surjective (yp d):=by
 intro z
 obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (zD (zu d))) z
 let c:=va b
 obtain ⟨B,u,hu,he⟩:=Jx c
 let U:=form (xd B)
 let T:=xf B+xd B
 let t : Vk d:=fun l=>T l 0
 have h1 : jJ t=T:=by
   funext l i
   exact CA_ (T l) (Subsingleton.elim (0:Fin 1) i)
 refine ⟨t,(Submodule.Quotient.eq _).mpr ?_⟩
 let f : qM (zu d):=⟨fun x=>u x+U x.toAdd x.toAdd 0,by
   change u 1+U 0 0 0=0; rw [hu,U.map_zero];rfl⟩
 refine ⟨f,SE_ (SE_ (funext (fun x=>funext (fun y => ?_))))⟩
 have h0:=CA_ (fun Z : V d →+ V d →+ V 1=>Z x.toAdd y.toAdd 0) (XA B)
 change B x.toAdd y.toAdd 0=form (xf B) x.toAdd y.toAdd 0+U y.toAdd x.toAdd 0 at h0
 have h:=he x y
 change (u y+U y.toAdd y.toAdd 0)+(u (x*y)+U (x.toAdd+y.toAdd) (x.toAdd+y.toAdd) 0)+
   (u x+U x.toAdd x.toAdd 0)=form (jJ t) x.toAdd y.toAdd 0 - c.val x y
 rw [h1,show form T=form (xf B)+U from Kb ..]
 simp only [map_add,AddMonoidHom.add_apply,Pi.add_apply]
 linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h+h0
noncomputable def xA (d : ℕ) : Vk d ≃ₗ[Bit] qf (zu d) :=
 LinearEquiv.ofBijective (yp d) ⟨WR d,QK d⟩
end zf.zx
end
section
namespace zf.zx
open ze.zc
lemma vg (d : ℕ) : q4 (zu d)=d*(d-1)/2+d:=by
 classical
 change Module.finrank Bit (qf (zu d))=_
 rw [←(xA d).finrank_eq]
 change Module.finrank Bit (yU d → Bit)=_
 rw [Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card]
 simp only [yU,Nat.card_sum,ze.vw.xC,Nat.card_fin]
end zf.zx
end
section
namespace zf.zx
open ze.zc
def xN (d : ℕ) : zt (zu d) ≃ₗ[Bit] Module.Dual Bit (V d) where
 toFun a :=
   let h : V d →+ Bit:={
     toFun:=fun x=>a.val (.ofAdd x)
     map_zero' := by have h:=a.property 1 1; change a.val 1=0; simpa using h
     map_add' x y:=a.property (.ofAdd x) (.ofAdd y)
   }
   h.toZModLinearMap 2
 invFun f:=⟨fun x=>f x.toAdd,fun x y=>f.map_add x.toAdd y.toAdd⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma Xs {d r : ℕ} (a : Fin r → zt (zu d)) (h : LinearIndependent Bit a) :
   ∃ (χ : Module.Basis (Fin d) Bit (zt (zu d))) (e : Fin d → zu d)
     (idx : Fin r ↪ Fin d),(∀ i,χ (idx i)=a i) ∧
       ∀ i j,(χ i).val (e j)=if i=j then 1 else 0:=by
 classical
 let J:=h.linearIndepOn_id.extend (Set.subset_univ (Set.range a))
 let B : Module.Basis J Bit (zt (zu d)):=Module.Basis.extend h.linearIndepOn_id
 let _ : Fintype J:=Fintype.ofFinite _
 let H:=xN d
 have hd : Fintype.card J=d:=by
   rw [← Module.finrank_eq_card_basis B,H.finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
 let j:=Fintype.equivFinOfCardEq hd
 let χ := B.reindex j
 let D := χ.map H
 let e (i : Fin d) : zu d := .ofAdd ((Module.evalEquiv Bit (V d)).symm (D.dualBasis i))
 let h1 (i : Fin r) : J:=⟨a i,h.linearIndepOn_id.subset_extend _ ⟨i,rfl⟩⟩
 let h0 : Fin r ↪ Fin d:=⟨j ∘ h1,j.injective.comp (fun _ _ h' => h.injective (CA_ Subtype.val h'))⟩
 refine ⟨χ,e,h0,fun i=>?_,fun i k=>?_⟩
 · change B.reindex j (j (h1 i))=a i
   rw [Module.Basis.reindex_apply,j.symm_apply_apply]
   exact Module.Basis.extend_apply_self h.linearIndepOn_id _
 · change D i ((Module.evalEquiv Bit (V d)).symm (D.dualBasis k))=_
   rw [Module.apply_evalEquiv_symm_apply,D.dualBasis_apply_self]
end zf.zx
end
section
namespace zf.zx
open ze.zc
lemma jx {d r : ℕ} (a : Fin r → zt (zu d))
   (h : LinearIndependent Bit a) :
   ∃ (φ : zu d ≃* zu d) (idx : Fin r ↪ Fin d),
     ∀ i (x : zu d),(a i).val (φ x)=x.toAdd (idx i):=by
 classical
 obtain ⟨χ,_,idx,ha,_⟩:=Xs a h
 let D := χ.map (xN d)
 let L:=(Module.evalEquiv Bit (V d)).trans D.dualBasis.equivFun
 let φ := L.symm.toAddEquiv.toMultiplicative
 refine ⟨φ,idx,fun i x=>?_⟩
 rw [←ha i]
 change D (idx i) (L.symm x.toAdd)=_
 have he:=CF_ (L.apply_symm_apply x.toAdd) (idx i)
 simpa only [L,LinearEquiv.trans_apply,Module.Basis.dualBasis_equivFun,
   Module.evalEquiv_apply,Module.Dual.eval_apply] using he
end zf.zx
end
section
namespace zk
open scoped BigOperators Matrix
abbrev K:=ZMod 2
abbrev V (d : ℕ):=Fin d → K
abbrev Q (d s : ℕ):=QuadraticMap K (V d) (V s)
abbrev L (d : ℕ):=V d ≃ₗ[K] V d
def qh {d : ℕ} (i : Fin d) : V d:=Pi.single i 1
lemma zbU {d : ℕ} (w : V d) : w+w=0:=by
 funext i
 have h : ∀ z : K,z+z=0:=by decide
 exact h (w i)
lemma j1 {d s : ℕ} {f g : V d → V s} (hz : f 0=g 0)
   (hadd : ∀ x y,f x=g x → f y=g y → f (x+y)=g (x+y))
   (hb : ∀ i,f (qh i)=g (qh i)) (x : V d) : f x=g x:=by
 induction x using Pi.single_induction with
 | zero=>exact hz
 | add a b ha hb' => exact hadd a b ha hb'
 | single i x =>
   have h : ∀ b : K,b=0 ∨ b=1:=by decide
   rcases h x with rfl | rfl
   · simpa only [Pi.single_zero] using hz
   · exact hb i
abbrev XX (d : ℕ):=Fin d ⊕ ((i : Fin d) × Fin i.val)
def yZ {d s : ℕ} (q : Q d s) : XX d → V s :=
 Sum.elim (fun i=>q (qh i))
   (fun z=>QuadraticMap.polar q (qh z.1) (qh ⟨z.2.val,z.2.isLt.trans z.1.isLt⟩))
lemma xm {d s : ℕ} : Function.Injective (@yZ d s):=by
 intro q r he
 have hd (i : Fin d) : q (qh i)=r (qh i):=CF_ he (.inl i)
 have h1 (i j : Fin d) (h : j < i) : QuadraticMap.polar q (qh i) (qh j) =
     QuadraticMap.polar r (qh i) (qh j):=CF_ he (.inr ⟨i,⟨j.val,h⟩⟩)
 have h0 (i j : Fin d) : QuadraticMap.polar q (qh i) (qh j) =
     QuadraticMap.polar r (qh i) (qh j):=by
   rcases lt_trichotomy i j with h | rfl | h
   · rw [QuadraticMap.polar_comm q,QuadraticMap.polar_comm r]
     exact h1 j i h
   · simp only [QuadraticMap.polar_self,two_nsmul,zbU]
   · exact h1 i j h
 have h2 (x y : V d) : QuadraticMap.polar q x y=QuadraticMap.polar r x y:=by
   apply j1 _ _ _ x
   · simp
   · intro u v hu hv
     simp only [QuadraticMap.polar_add_left,hu,hv]
   · intro i
     apply j1 _ _ (h0 i) y
     · simp
     · intro u v hu hv
       simp only [QuadraticMap.polar_add_right,hu,hv]
 apply QuadraticMap.ext
 intro x
 apply j1 _ _ hd x
 · simp
 · intro u v hu hv
   rw [QuadraticMap.map_add q,QuadraticMap.map_add r,hu,hv,h2]
end zk
end
section
namespace zk
abbrev Xa (d s : ℕ):=L d × L s
noncomputable def change {d s : ℕ} (g : Xa d s) (q : Q d s) : Q d s :=
 g.2.toLinearMap.compQuadraticMap (q.comp g.1.symm.toLinearMap)
noncomputable instance {d s : ℕ} : MulAction (Xa d s) (Q d s) where
 smul:=change
 one_smul q:=by ext x; rfl
 mul_smul g h q:=by ext x; rfl
private instance zbT (d s : ℕ) : Finite (Q d s) :=
 Finite.of_injective (@yZ d s) xm
private instance zbE (d : ℕ) : Finite (L d) :=
 Finite.of_injective (fun e : L d=>(e : V d → V d)) (by intro f g h; exact LinearEquiv.ext (fun v=>CF_ h v))
abbrev yC (d s : ℕ):=MulAction.orbitRel.Quotient (Xa d s) (Q d s)
end zk
end
namespace zk
def X3 {k s : ℕ} (t : XX k → V s) (i j : Fin k) : V s :=
 if h : j < i then t (.inr ⟨i,⟨j.val,h⟩⟩)
 else if i=j then t (.inl i) else 0
end zk

namespace zk
lemma vL (d t r : ℕ) :
   Nat.card {A : Matrix (Fin d) (Fin t) K // A.rank ≤ r} ≤ 2^(r*(d+t)):=by
 classical
 let _ (p q : ℕ) : Finite (V p →ₗ[K] V q) :=
   Finite.of_equiv (Matrix (Fin q) (Fin p) K) LinearMap.toMatrix'.symm.toEquiv
 have card (p q : ℕ) : Nat.card (V p →ₗ[K] V q)=2^(p*q):=by
   rw [Nat.card_congr (LinearMap.toMatrix' : (V p →ₗ[K] V q) ≃ₗ[K] Matrix (Fin q) (Fin p) K).toEquiv]
   change Nat.card (Fin q → Fin p → ZMod 2)=_
   simp only [Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul]
 let S:={A : Matrix (Fin d) (Fin t) K // A.rank ≤ r}
 let f (A : S):=A.val.mulVecLin
 have h1 (A : S) : ∃ z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d),z.2.comp z.1=f A:=by
   have h2 : Module.finrank K (LinearMap.range (f A)) ≤ Module.finrank K (V r):=by
     rw [Module.finrank_fin_fun]; exact A.property
   obtain ⟨i,hi⟩:=finrank_le_iff_exists_linearMap.mp h2
   obtain ⟨p,hp⟩:=i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
   refine ⟨⟨i.comp (f A).rangeRestrict,(f A).range.subtype.comp p⟩,?_⟩
   apply LinearMap.ext
   intro x
   exact CA_ Subtype.val (DFunLike.congr_fun hp ((f A).rangeRestrict x))
 let h0 (A : S):=(h1 A).choose
 have hi : Function.Injective h0:=by
   intro A B h
   have he : f A=f B:=(h1 A).choose_spec.symm.trans
     ((CA_ (fun z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d)=>z.2.comp z.1) h).trans (h1 B).choose_spec)
   apply SE_
   exact Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply'] using he)
 calc
   _ ≤ Nat.card ((V t →ₗ[K] V r) × (V r →ₗ[K] V d)):=CI_ h0 hi
   _=_:=by rw [Nat.card_prod,card,card,←pow_add]; congr 1; ring
end zk

namespace zk
lemma v5 {ι M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
   (f : ι → M) (k : ℕ) (hk : k ≤ Module.finrank K (Submodule.span K (Set.range f))) :
   ∃ e : Fin k ↪ ι,LinearIndependent K (f ∘ e):=by
 classical
 obtain ⟨T,h3,h1,_,h2⟩:=Submodule.exists_finset_span_eq_linearIndepOn K (Set.range f)
 let j : Fin k ↪ T:=(Fin.castLEEmb (hk.trans_eq h1.symm)).trans T.equivFin.symm.toEmbedding
 have hv (i : Fin k) : ∃ z : ι,f z=(j i).val:=h3 (j i).property
 choose z hz using hv
 have h0 : (f ∘ z)=fun i=>(j i).val:=funext hz
 have h4 : LinearIndependent K (f ∘ z):=by
   rw [h0]
   exact h2.comp j j.injective
 exact ⟨⟨z,fun i l h=>h4.injective (CA_ f h)⟩,h4⟩
lemma XD {d t k : ℕ} (A : Matrix (Fin d) (Fin t) K) (hk : k ≤ A.rank) :
   ∃ rows : Fin k ↪ Fin d,∃ cols : Fin k ↪ Fin t,IsUnit (A.submatrix rows cols):=by
 classical
 obtain ⟨rows,hr⟩:=v5 A.row k (A.rank_eq_finrank_span_row ▸ hk)
 let B:=A.submatrix rows id
 have h0 : LinearIndependent K B.row:=hr
 have h1 : k ≤ Module.finrank K (Submodule.span K (Set.range B.col)):=by
   rw [← B.rank_eq_finrank_span_cols,h0.rank_matrix,Fintype.card_fin]
 obtain ⟨cols,hc⟩:=v5 B.col k h1
 exact ⟨rows,cols,Matrix.linearIndependent_cols_iff_isUnit.mp hc⟩
end zk

namespace zk
lemma ye {J : Type} [Fintype J] (W : Submodule K (J→K)) :
   ∃p : Fin (Module.finrank K W) ↪ J,Function.Injective (fun w : W=>fun i=>w.val (p i)):=by
 classical
 let B:=Module.finBasis K W
 let r:=Module.finrank K W
 let A : Matrix (Fin r) J K:=fun i j=>(B i).val j
 have hi : LinearIndependent K A.row:=B.linearIndependent.map' W.subtype W.ker_subtype
 have h1 : r ≤ Module.finrank K (Submodule.span K (Set.range A.col)):=by
   rw [← A.rank_eq_finrank_span_cols,hi.rank_matrix,Fintype.card_fin]
 obtain ⟨p,hp⟩:=v5 A.col r h1
 let M:=A.submatrix id p
 have vs : IsUnit M:=Matrix.linearIndependent_cols_iff_isUnit.mp hp
 have h0 (w : W) : Matrix.vecMul (fun i=>B.repr w i) M=fun i=>w.val (p i):=by
   funext j
   have h:=CA_ (fun z : W=>z.val (p j)) (B.sum_repr w)
   change (∑ i,(B.repr w) i*(B i).val (p j))=w.val (p j)
   simpa only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
 refine ⟨p,?_⟩
 intro w z eq
 have h:=Matrix.vecMul_injective_iff_isUnit.mpr vs ((h0 w).trans (eq.trans (h0 z).symm))
 exact B.repr.injective (Finsupp.ext (fun i=>CF_ h i))
lemma jO {I J : Type} [Fintype I] [Fintype J] (W : Submodule K (J→K))
   (U : I→Submodule K (J→K)) (incl : ∀i,U i ≤ W) (touch : J→Finset I) (h : ℕ)
   (deg : ∀j,(touch j).card ≤ h)
   (support : ∀i (w:U i) j,i∉touch j→w.val j=0) :
   (∑i,Module.finrank K (U i)) ≤ h*Module.finrank K W:=by
 classical
 obtain ⟨p,hp⟩:=ye W
 let r:=Module.finrank K W
 have h0 (i : I) : Module.finrank K (U i) ≤ (Finset.univ.filter (fun j:Fin r=>i∈touch (p j))).card:=by
   let S:={j : Fin r // i∈touch (p j)}
   let f : U i →ₗ[K] (S→K) :=
     { toFun:=fun v j=>v.val (p j.val),map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl }
   have h1 : Function.Injective f:=by
     intro x y eq
     let im (v : U i) : W:=⟨v.val,incl i v.property⟩
     have hx : im x=im y:=hp (funext (fun j=>by
       by_cases hj : i∈touch (p j)
       · exact CF_ eq ⟨j,hj⟩
       · exact (support i x (p j) hj).trans (support i y (p j) hj).symm))
     exact SE_ (CA_ (fun o : W=>o.val) hx)
   have hs:=LinearMap.finrank_le_finrank_of_injective h1
   simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
     S,Fintype.card_subtype,Finset.card_filter] using hs
 calc
   _ ≤ ∑i,(Finset.univ.filter (fun j:Fin r=>i∈touch (p j))).card:=Finset.sum_le_sum (fun i _=>h0 i)
   _ = ∑j : Fin r,(touch (p j)).card:=by
     simp only [Finset.card_filter]
     rw [Finset.sum_comm]
     apply Finset.sum_congr rfl
     intro j _
     simp [Finset.sum_ite]
   _ ≤ ∑_j : Fin r,h:=Finset.sum_le_sum (fun j _=>deg _)
   _=_:=by simp [r,Nat.mul_comm]
end zk

namespace zk
abbrev xT (J : Type) (p : ℕ):={s : Finset J // s.card=p}
def zV {J : Type} [DecidableEq J] (i : J) : (xT J 2→K) →ₗ[K] (xT J 3→K) where
 toFun v s:=if hi:i∈s.val then v ⟨s.val.erase i,by rw [Finset.card_erase_of_mem hi,s.property]⟩ else 0
 map_add' x y:=by funext s;by_cases h : i∈s.val <;> simp [h]
 map_smul' c x:=by funext s;by_cases h : i∈s.val <;> simp [h]
lemma vH {J : Type} [DecidableEq J] (i : J) (w : xT J 2→K) (s : xT J 3) (h : i∉s.val) :
 zV i w s=0:=by simp [zV,h]
lemma qB {J : Type} [DecidableEq J] (i : J) (w : xT J 2→K) (s : xT J 2) (h : i∉s.val) :
   zV i w ⟨insert i s.val,by rw [Finset.card_insert_of_notMem h,s.property]⟩=w s:=by
 simp [zV,h]
lemma y3 {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (idx : I↪J)
   (F : Submodule K (xT J 2→K)) (W : Submodule K (xT J 3→K))
   (span : ∀i,(F.map (zV (idx i))) ≤ W) :
   Fintype.card I*Module.finrank K F ≤ 2*Module.finrank K F+3*Module.finrank K W:=by
 classical
 let T (i : I):=(zV (idx i)).comp F.subtype
 let R (i : I):=LinearMap.range (T i)
 let N (i : I):=(LinearMap.ker (T i)).map F.subtype
 let h0 {p : ℕ} (s : xT J p):=Finset.univ.filter (fun i : I=>idx i∈s.val)
 have YB {p : ℕ} (s : xT J p) : (h0 s).card ≤ p:=by
   let f (i : ↥(h0 s)) : ↥s.val:=⟨idx i.val,(Finset.mem_filter.mp i.property).2⟩
   have h4 : Function.Injective f:=fun x y h=>SE_ (idx.injective (CA_ Subtype.val h))
   simpa only [Fintype.card_coe,s.property] using Fintype.card_le_of_injective f h4
 have rn (i) : R i ≤ W:=by
   rintro _ ⟨f,rfl⟩
   exact span i ⟨f.val,f.property,rfl⟩
 have h7:=jO W R rn (h0 (p:=3)) 3 YB (by
   intro i v s hi
   obtain ⟨f,hf⟩:=v.property
   rw [←hf]
   exact vH _ _ _ (by simpa [h0] using hi))
 have h5 (i) : N i ≤ F:=by rintro _ ⟨x,_,rfl⟩;exact x.property
 have h3:=jO F N h5 (h0 (p:=2)) 2 YB (by
   intro i v s hi
   obtain ⟨x,hx,eq⟩:=v.property
   have h1 : idx i∉s.val:=by simpa [h0] using hi
   let t : xT J 3:=⟨insert (idx i) s.val,by rw [Finset.card_insert_of_notMem h1,s.property]⟩
   rw [← eq]
   have hh : (T i x) t=0:=CF_ (show T i x=0 from hx) t
   exact (qB _ _ _ h1).symm.trans hh)
 have h2 (i : I) : Module.finrank K (R i)+Module.finrank K (N i)=Module.finrank K F:=by
   have f:=Submodule.equivMapOfInjective F.subtype F.subtype_injective (LinearMap.ker (T i))
   change Module.finrank K (LinearMap.range (T i))+Module.finrank K ((LinearMap.ker (T i)).map F.subtype)=_
   rw [←f.finrank_eq]
   exact LinearMap.finrank_range_add_finrank_ker _
 have h6 : (∑i,Module.finrank K (R i))+(∑i,Module.finrank K (N i))=Fintype.card I*Module.finrank K F:=by
   rw [←Finset.sum_add_distrib];simp [h2]
 omega
end zk

section
namespace zf.zx
open zk zr ze.zc
abbrev QP (d : ℕ):=xT (Fin d) 2 → Bit
abbrev zax (d : ℕ):=xT (Fin d) 3 → Bit
def jB {d : ℕ} (i j : Fin d) (h : i ≠ j) : xT (Fin d) 2:=⟨{i,j},Finset.card_pair h⟩
def vy (d : ℕ) : QP d →ₗ[Bit] Vk d where
 toFun w l:=match l with
   | .inl ⟨i,j⟩=>w (jB i ⟨j.val,lt_trans j.isLt i.isLt⟩ (Fin.ne_of_gt j.isLt))
   | .inr _=>0
 map_add' x y:=by funext l;cases l <;> rfl
 map_smul' c x:=by funext l;cases l <;> rfl
def vG (d : ℕ) : QP d →ₗ[Bit] qf (zu d):=(yp d).comp (vy d)
def z1 {d : ℕ} (i : Fin d) : zu d:=Multiplicative.ofAdd (bit i)
lemma QU {d : ℕ} (w : QP d) {i j : Fin d} (h : j < i) :
   (vx d (vy d w)).val.val (z1 i) (z1 j)=w (jB i j h.ne'):=by
 let l : yU d := .inl ⟨i,⟨j.val,h⟩⟩
 exact CF_ (qO (jJ (vy d w)) l) 0
lemma Qe {d : ℕ} (w : QP d) {i j : Fin d} (h : i < j) :
   (vx d (vy d w)).val.val (z1 i) (z1 j)=0 :=
 CF_ (jU (jJ (vy d w)) _ _ h) 0
lemma y4 {d : ℕ} (w : QP d) (i j : Fin d) (h : i≠j) :
   jY ((vx d (vy d w)).val.val) (z1 i) (z1 j)=w (jB i j h):=by
 rcases lt_or_gt_of_ne h with hij|hji
 · rw [jY,Qe _ hij,QU _ hij,zero_add]
   congr 1
   exact SE_ (Finset.pair_comm _ _)
 · rw [jY,Qe _ hji,QU _ hji,add_zero]
structure Vu {d : ℕ} (s : xT (Fin d) 3) where
 i : Fin d
 j : Fin d
 k : Fin d
 hij : i≠j
 hik : i≠k
 hjk : j≠k
 support : s.val={i,j,k}
noncomputable def kX {d : ℕ} (s : xT (Fin d) 3) : Vu s :=
 Classical.choice (by
                      obtain ⟨i,j,k,h₁,h₂,h₃,h₄⟩:=Finset.card_eq_three.mp s.property
                      exact ⟨⟨i,j,k,h₁,h₂,h₃,h₄⟩⟩)
noncomputable def V4 (d : ℕ) : (Fin d→Fin d→Fin d→Bit) →ₗ[Bit] zax d where
 toFun θ s := θ (kX s).i (kX s).j (kX s).k
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
noncomputable def Xq (d : ℕ) : (kl (zu d) ⧸ zm (zu d)) →ₗ[Bit] zax d :=
 (V4 d).comp (yB z1)
set_option maxHeartbeats 3000000 in
lemma Jq {d : ℕ} (a : zt (zu d)) (i : Fin d)
   (ha : ∀j,a.val (z1 j)=if j=i then 1 else 0) (w : QP d) :
   Xq d (qe a (vG d w))=zV i w:=by
 change V4 d (yB z1 ((zm (zu d)).mkQ (QY a.val ((vx d (vy d w)).val.val))))=_
 rw [Vo]
 funext s
 let t:=kX s
 change wC (fun j=>(a.val (z1 j))) (fun j k=>jY ((vx d (vy d w)).val.val) (z1 j) (z1 k)) t.i t.j t.k=zV i w s
 rw [wC,y4 _ _ _ t.hjk,y4 _ _ _ t.hik,y4 _ _ _ t.hij,ha,ha,ha]
 rcases eq_or_ne t.i i with h|h
 · subst i
   simp only [if_true,if_neg t.hij.symm,if_neg t.hik.symm,one_mul,zero_mul,add_zero]
   have e : s.val=insert t.i (jB t.j t.k t.hjk).val:=t.support
   have hs : s=⟨insert t.i (jB t.j t.k t.hjk).val,by rw [← e];exact s.property⟩:=Subtype.ext e
   exact ((qB t.i w (jB t.j t.k t.hjk) (by simp [jB,t.hij,t.hik])).symm).trans (congrArg ((zV t.i) w) hs.symm)
 rcases eq_or_ne t.j i with h'|h'
 · subst i
   simp only [if_true,if_neg h,if_neg t.hjk.symm,one_mul,zero_mul,zero_add,add_zero]
   have e : s.val=insert t.j (jB t.i t.k t.hik).val:=t.support.trans (Finset.insert_comm ..)
   have hs : s=⟨insert t.j (jB t.i t.k t.hik).val,by rw [← e];exact s.property⟩:=Subtype.ext e
   exact ((qB t.j w (jB t.i t.k t.hik) (by simp [jB,t.hij.symm,t.hjk])).symm).trans (congrArg ((zV t.j) w) hs.symm)
 rcases eq_or_ne t.k i with h''|h''
 · subst i
   simp only [if_true,if_neg h,if_neg h',one_mul,zero_mul,zero_add]
   have e : s.val=insert t.k (jB t.i t.j t.hij).val:=by rw [t.support];ext; simp [jB];tauto
   have hs : s=⟨insert t.k (jB t.i t.j t.hij).val,by rw [← e];exact s.property⟩:=Subtype.ext e
   exact ((qB t.k w (jB t.i t.j t.hij) (by simp [jB,t.hik.symm,t.hjk.symm])).symm).trans (congrArg ((zV t.k) w) hs.symm)
 simp only [if_neg h,if_neg h',if_neg h'',zero_mul,zero_add]
 exact (vH _ _ _ (by rw [t.support];simp [Ne.symm h,Ne.symm h',Ne.symm h''])).symm
end zf.zx
end
section
namespace zf.zx
open zk zr
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
noncomputable def Kw (a : Fin r→zt Y) :
   qf Y →ₗ[Bit] (Fin r→kl Y ⧸ zm Y) :=
 LinearMap.pi (fun i=>qe (a i))
lemma Xj (f : Y→*zu d) (idx : Fin r↪Fin d)
   (a : Fin r→zt (zu d)) (ha : ∀i j,(a i).val (z1 j)=if j=idx i then 1 else 0) :
   let H:=(Kw (fun i=>zQ f (a i))).comp ((zp f).comp (vG d))
   (r-2)*Module.finrank Bit (LinearMap.ker H) ≤ 3*Module.finrank Bit (LinearMap.ker (zF f)):=by
 classical
 dsimp only
 let H:=(Kw (fun i=>zQ f (a i))).comp ((zp f).comp (vG d))
 let F:=LinearMap.ker H
 let W:=(LinearMap.ker (zF f)).map (Xq d)
 have h0 (i : Fin r) : F.map (zV (idx i)) ≤ W:=by
   rintro _ ⟨w,hw,rfl⟩
   refine ⟨qe (a i) (vG d w),?_,Jq _ _ (ha i) _⟩
   change zF f (qe (a i) (vG d w))=0
   rw [wz]
   exact CF_ (show H w=0 from hw) i
 have h:=y3 idx F W h0
 rw [Fintype.card_fin] at h
 change r*Module.finrank Bit F ≤ 2*Module.finrank Bit F+3*Module.finrank Bit W at h
 have z:=Submodule.finrank_map_le (Xq d) (LinearMap.ker (zF f))
 change Module.finrank Bit W ≤ _ at z
 change (r-2)*Module.finrank Bit F ≤ _
 by_cases hr : 2 ≤ r
 · have eq:=Nat.sub_mul r 2 (Module.finrank Bit F)
   omega
 · simp [Nat.sub_eq_zero_of_le (by omega : r ≤ 2)]
lemma wS {S : Type} [AddCommGroup S] [Module Bit S] [Finite S]
   (f : Y→*zu d) (idx : Fin r↪Fin d) (a : Fin r→zt (zu d))
   (ha : ∀i j,(a i).val (z1 j)=if j=idx i then 1 else 0)
   (sample : S→ₗ[Bit] qf Y) (pairs : QP d→ₗ[Bit] S)
   (agree : sample.comp pairs=(zp f).comp (vG d))
   (qs : qf Y) (hr : 2 < r) (K₀ : ℕ)
   (hK : Module.finrank Bit (LinearMap.ker (zF f)) ≤ K₀) :
   Nat.card {x : S // ∀i,qe (zQ f (a i)) (qs+sample x)=0}*2^(d.choose 2)
    ≤ Nat.card S*2^(3*K₀/(r-2)):=by
 classical
 let C:=Kw (fun i=>zQ f (a i))
 let T:=C.comp sample
 let U:=T.comp pairs
 let P:={x : S // ∀i,qe (zQ f (a i)) (qs+sample x)=0}
 have h0:=Xj f idx a ha
 change (r-2)*Module.finrank Bit (LinearMap.ker (C.comp ((zp f).comp (vG d)))) ≤ _ at h0
 rw [←agree] at h0
 change (r-2)*Module.finrank Bit (LinearMap.ker U) ≤ _ at h0
 have hk : Module.finrank Bit (LinearMap.ker U)≤ 3*K₀/(r-2):=by
   apply (Nat.le_div_iff_mul_le (by omega : 0 < r-2)).2
   rw [Nat.mul_comm]
   exact h0.trans (MLL_ _ hK)
 have hu:=LinearMap.finrank_range_add_finrank_ker U
 have ht:=LinearMap.finrank_range_add_finrank_ker T
 have h5 : Module.finrank Bit (LinearMap.range U) ≤ Module.finrank Bit (LinearMap.range T) :=
   Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
 have h4 : Module.finrank Bit (QP d)=d.choose 2:=by
   change Module.finrank Bit (xT (Fin d) 2→Bit)=_
   rw [Module.finrank_fintype_fun_eq_card,Fintype.card_finset_len,Fintype.card_fin]
 rw [h4] at hu
 have h3 : Module.finrank Bit (LinearMap.ker T)+d.choose 2 ≤ Module.finrank Bit S+3*K₀/(r-2):=by omega
 have h2 : Nat.card P ≤ Nat.card (LinearMap.ker T):=by
   by_cases non : Nonempty P
   · let y:=Classical.choice non
     have cy (x : P) : C (qs+sample x.val)=0:=funext x.property
     let h1 (x : P) : LinearMap.ker T:=⟨x.val-y.val,by
       rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
       exact add_left_cancel (a:=C qs) ((map_add C _ _).symm.trans
         ((cy x).trans ((cy y).symm.trans (map_add C _ _))))⟩
     exact CI_ h1 (fun x z h=>SE_ (sub_left_inj.mp (CA_ Subtype.val h)))
   · haveI : IsEmpty P:=not_nonempty_iff.mp non
     simp
 change Nat.card P*_ ≤ _
 apply (MLR_ _ h2).trans
 rw [Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker T),Module.natCard_eq_pow_finrank (K:=Bit) (V:=S),Nat.card_zmod,←pow_add,←pow_add]
 exact PLR_ (by decide) h3
end zf.zx
end
section
namespace zf.zx
open zr
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
lemma VF (f : Y→*zu d) (a : Fin r→zt (zu d))
   (ha : LinearIndependent Bit a) (qs : qf Y) (hr : 2 < r) (K₀ : ℕ)
   (hK : Module.finrank Bit (LinearMap.ker (zF f)) ≤ K₀) :
   Nat.card {x : LinearMap.range (zp f) //
     ∀i,qe (zQ f (a i)) (qs+x.val)=0}*2^(d.choose 2)
     ≤ Nat.card (LinearMap.range (zp f))*2^(3*K₀/(r-2)):=by
 classical
 obtain ⟨φ,h3,hφ⟩:=jx a ha
 let g := φ.symm.toMonoidHom.comp f
 let b (i : Fin r):=zQ φ.toMonoidHom (a i)
 have hb (i : Fin r) (j : Fin d) : (b i).val (z1 j)=if j=h3 i then 1 else 0:=by
   change (a i).val (φ (z1 j))=_
   rw [hφ]
   simp only [z1,ze.zc.bit,Pi.single_apply]
   split <;> rename_i h <;> simp_all
 have h2 (i : Fin r) : zQ g (b i)=zQ f (a i):=by
   apply SE_;funext x
   change (a i).val (φ (φ.symm (f x)))=_
   rw [φ.apply_symm_apply]
   rfl
 let I:=LinearMap.range (zp f)
 let h6:=(zp φ.symm.toMonoidHom).comp (vG d)
 let h0 : QP d→ₗ[Bit] I:=(zp f).rangeRestrict.comp h6
 have h1 : I.subtype.comp h0=(zp g).comp (vG d):=by
   have eq : zp g=(zp f).comp (zp φ.symm.toMonoidHom):=by
     apply LinearMap.ext;intro z
     induction z using Submodule.Quotient.induction_on with
     | _ v=>rfl
   rw [eq];rfl
 have hk : Module.finrank Bit (LinearMap.ker (zF g)) ≤ K₀ := by
   rw [show zF g=(zF f).comp (zF φ.symm.toMonoidHom) from kz ..]
   let A:=zF f
   let B:=zF φ.symm.toMonoidHom
   let X:=LinearMap.ker (A.comp B)
   let t : X →ₗ[Bit] LinearMap.ker A:=(B.comp X.subtype).codRestrict _ (fun x=>x.property)
   have h4 : Function.Injective t:=fun x y eq=>SE_ (v3 φ.symm (CA_ Subtype.val eq))
   exact (LinearMap.finrank_le_finrank_of_injective h4).trans hK
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 have h5:=wS g h3 b hb I.subtype h0 h1 qs hr K₀ hk
 simpa only [h2,Submodule.subtype_apply] using h5
end zf.zx
end
section
namespace zf.zx
open zr ze.zc
def wN {G : Type*} (θ : kl G) (x y : G) : Bit := θ x x y+θ x y x+θ y x x
lemma yE {G : Type*} [CommGroup G] (g : kW G) (x y : G) (hx : x*x=1) :
   wN (vl g.val) x y=0:=by
 dsimp [wN,vl]
 rw [hx,g.property.1,g.property.2,mul_comm y x]
 ring_nf <;> simp [show (2:Bit)=0 by decide]
lemma Vc {G : Type*} [Group G] (g : kW G) (x : G) (hx : x*x=1) :
 vl g.val x x x=0:=by simp [vl,hx,g.property.1,g.property.2,zO]
lemma zbD {d : ℕ} (i : Fin d) : z1 i*z1 i=1 :=
 CA_ Multiplicative.ofAdd (qX (bit i))
lemma wQ {d : ℕ} (a : zt (zu d)) (k : Fin d)
   (ha : ∀i,(a.val (z1 i))=if i=k then 1 else 0) : Function.Injective (qe a):=by
 apply LinearMap.ker_eq_bot.mp
 apply le_bot_iff.mp
 intro v hv
 obtain ⟨w,rfl⟩:=QK d v
 let z:=vx d w
 let u (i j : Fin d):=z.val.val (z1 i) (z1 j)
 let θ := QY a.val z.val.val
 obtain ⟨g,hg⟩:=(Submodule.Quotient.mk_eq_zero (zm (zu d))).mp
   (show (zm (zu d)).mkQ θ=0 from hv)
 have eq : vl g.val=θ := hg
 have h3 (i j : Fin d) : a.val (z1 i)*u i j+a.val (z1 i)*u j i+a.val (z1 j)*u i i=0:=by
   change wN θ (z1 i) (z1 j)=0
   rw [←eq]
   exact yE _ _ _ (zbD i)
 have h7 (i j l : Fin d) : a.val (z1 i)*(u j l+u l j)+a.val (z1 j)*(u i l+u l i)+
     a.val (z1 l)*(u i j+u j i)=0:=by
   have h:=kF g.val (z1 i) (z1 j) (z1 l)
   rw [eq] at h
   dsimp [vv,θ,QY] at h
   simpa only [u,mul_add,add_assoc] using h
 have ak : a.val (z1 k)=1:=by simp [ha]
 have h0 (i : Fin d) : u i i=0:=by
   by_cases h : i=k
   · subst i
     have h:=Vc g (z1 k) (zbD k)
     rw [eq] at h
     change a.val (z1 k)*u k k=0 at h
     simpa only [ak,one_mul] using h
   · simpa [ha,h] using h3 i k
 have h6 (i j : Fin d) (ne : i≠j) : u i j+u j i=0:=by
   by_cases hi : i=k
   · subst i
     simpa [ak,h0] using h3 k j
   by_cases hj : j=k
   · subst j
     simpa [ak,h0,add_comm] using h3 k i
   simpa [ha,hi,hj] using h7 k i j
 have h5 : w=0:=by
   funext slot
   rcases slot with p|i
   · let l : yU d := .inl p
     have h4 : col l < row l:=p.2.isLt
     have h:=h6 (row l) (col l) h4.ne'
     have h2 : u (row l) (col l)=w l:=CF_ (qO (jJ w) l) 0
     have h1 : u (col l) (row l)=0:=CF_ (jU (jJ w) _ _ h4) 0
     simpa [h2,h1,l] using h
   · exact (CF_ (qO (jJ w) (.inr i)) 0).symm.trans (h0 i)
 change yp d w=0
 rw [h5,map_zero]
end zf.zx
end
section
namespace zf.zx
open zr
lemma vf {S : Type*} [AddCommGroup S] [Module Bit S] [Finite S]
   (L : Submodule Bit S) (P : S→Prop) (m n : ℕ)
   (each : ∀s : S,Nat.card {x : L // P (s+x.val)}*m ≤ Nat.card L*n) :
   Nat.card {x : S // x∉L ∧ P x}*m ≤ Nat.card {x : S // x∉L}*n:=by
 classical
 let X:={s : S // s∉L}
 let G:={s : S // s∉L ∧ P s}
 let W:=(s : X) × {x : L // P (s.val+x.val)}
 letI:=Fintype.ofFinite X
 letI:=Fintype.ofFinite L
 let e : W ≃ G×L:={
   toFun z:=(⟨z.1.val+z.2.val.val,fun h=>z.1.property ((L.add_mem_iff_left z.2.val.property).mp h),z.2.property⟩,z.2.val)
   invFun z:=⟨⟨z.1.val-z.2.val,fun h=>z.1.property.1 (by simpa only [sub_add_cancel] using L.add_mem h z.2.property)⟩,
     ⟨z.2,by simpa only [sub_add_cancel] using z.1.property.2⟩⟩
   left_inv:=by
     rintro ⟨⟨x,h⟩,⟨l,hl⟩⟩
     apply Sigma.ext (SE_ (add_sub_cancel_right x l.val))
     apply (Subtype.heq_iff_coe_eq (by intro u;change P (x+l.val-l.val+u.val) ↔ _;rw [add_sub_cancel_right])).2
     rfl
   right_inv:=by rintro ⟨⟨x,h⟩,⟨l,hl⟩⟩;simp only [sub_add_cancel] }
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun x (_ : x∈Finset.univ)=>each (x : X).val)
 rw [←Finset.sum_mul] at h
 have hc : (∑x:X,Nat.card {l : L // P (x.val+l.val)})=Nat.card G*Nat.card L:=by
   rw [←Nat.card_prod,←Nat.card_congr e]
   change _=Nat.card ((x : X) × {l : L // P (x.val+l.val)})
   rw [Nat.card_sigma]
 rw [hc,Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at h
 have h0 : (Nat.card G*m)*Nat.card L≤(Nat.card X*n)*Nat.card L:=by
   convert h using 1 <;> ac_rfl
 exact Nat.le_of_mul_le_mul_right h0 Nat.card_pos
end zf.zx
end
section
namespace zf.zx
open zr
lemma K6 {d : ℕ} (a : zt (zu d)) (ha : a≠0) : Function.Injective (qe a):=by
 obtain ⟨φ,i,hi⟩:=jx (fun _ : Fin 1=>a) (linearIndependent_unique_iff.mpr ha)
 let b:=zQ φ.toMonoidHom a
 have h1 (j : Fin d) : b.val (z1 j)=if j=i 0 then 1 else 0:=by
   change a.val (φ (z1 j))=_
   rw [hi (0:Fin 1)]
   simp [z1,ze.zc.bit,Pi.single_apply,eq_comm]
 have h2:=wQ b (i 0) h1
 intro x y h
 have eq:=CA_ (zF φ.toMonoidHom) h
 rw [wz,wz] at eq
 have hz:=CA_ (zp φ.symm.toMonoidHom) (h2 eq)
 have h0 (z : qf (zu d)) : zp φ.symm.toMonoidHom (zp φ.toMonoidHom z)=z:=by
   induction z using Submodule.Quotient.induction_on with
   | _ u =>
     apply congrArg (Submodule.Quotient.mk (p:=LinearMap.range (zD (zu d))))
     apply SE_;apply SE_;funext x y
     change u.val.val (φ (φ.symm x)) (φ (φ.symm y))=_
     rw [φ.apply_symm_apply,φ.apply_symm_apply]
 exact (h0 x).symm.trans (hz.trans (h0 y))
lemma Vd {S T : Type*} [AddCommGroup S] [Module Bit S] [Finite S]
   [AddCommGroup T] [Module Bit T] (f : S→ₗ[Bit] T) (c : T) :
   Nat.card {x : S // c+f x=0}≤Nat.card (LinearMap.ker f):=by
 classical
 let P:={x : S // c+f x=0}
 by_cases h : Nonempty P
 · let b:=Classical.choice h
   let m (x : P) : LinearMap.ker f:=⟨x.val-b.val,by
     rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
     exact add_left_cancel (x.property.trans b.property.symm)⟩
   exact CI_ m (fun x y h=>SE_ (sub_left_inj.mp (CA_ Subtype.val h)))
 · haveI : IsEmpty P:=not_nonempty_iff.mp h
   change Nat.card P≤_
   simp
lemma Q4 {Y : Type} [Group Y] [Finite Y] {d : ℕ} (f : Y→*zu d)
   (a : zt (zu d)) (ha : a≠0) (qs : qf Y) (K₀ : ℕ)
   (hK : Module.finrank Bit (LinearMap.ker (zF f)) ≤ K₀) :
   Nat.card {x : LinearMap.range (zp f) // qe (zQ f a) (qs+x.val)=0} *
     2^(q4 (zu d)) ≤ Nat.card (LinearMap.range (zp f))*2^K₀ := by
 classical
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 letI : Finite (qf (zu d)):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 let S:=LinearMap.range (zp f)
 let T:=(qe (zQ f a)).comp S.subtype
 let W:=T.comp (zp f).rangeRestrict
 let ev : LinearMap.ker W →ₗ[Bit] LinearMap.ker (zF f) :=
   ((qe a).comp (LinearMap.ker W).subtype).codRestrict _ (fun x=>by
     change zF f (qe a x.val)=0
     rw [wz]
     exact x.property)
 have h : Module.finrank Bit (LinearMap.ker W) ≤ K₀ :=
   (LinearMap.finrank_le_finrank_of_injective (f:=ev) (fun x y eq=>Subtype.ext (K6 a ha (congrArg (fun t:LinearMap.ker (zF f)=>t.val) eq)))).trans hK
 have h1 := LinearMap.finrank_range_add_finrank_ker W
 have h2 := LinearMap.finrank_range_add_finrank_ker T
 have h0 : Module.finrank Bit (LinearMap.range W) ≤ Module.finrank Bit (LinearMap.range T) :=
   Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
 have e : Module.finrank Bit (LinearMap.ker T)+q4 (zu d) ≤ Module.finrank Bit S+K₀ := by
   unfold q4;omega
 simp only [map_add]
 apply (MLR_ _ (Vd T (qe (zQ f a) qs))).trans
 change Nat.card (LinearMap.ker T)*_ ≤ Nat.card S*_
 rw [Module.natCard_eq_pow_finrank (K:=Bit) (V:=S),Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker T),Nat.card_zmod,←pow_add,←pow_add]
 exact PLR_ (by decide) e
end zf.zx
end
section
namespace JR
open CategoryTheory
def y5 (n : ℕ) : Set (Quotient (isIsomorphicSetoid FG_)) :=
 Quotient.mk _ '' {G : FG_ | Nat.card G=n}
def jT (n : ℕ) :=
 { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n),s.mul=t }
instance {n : ℕ} : Finite (jT n):=by
 unfold jT
 infer_instance
noncomputable abbrev model {n : ℕ} (t : jT n) : FG_ :=
 @FiniteGrp.of (Fin n) t.property.choose inferInstance
def WB (G : FiniteGrp) (a b : G) : G:=a*b
lemma za0 {n : ℕ} (t : jT n) (a b : Fin n) :
   WB (model t) a b=t.val a b :=
 CF_ (CF_ t.property.choose_spec a) b
noncomputable def YQ {n : ℕ} (t : jT n) :
   Quotient (isIsomorphicSetoid FG_) :=
 Quotient.mk _ (model t)
lemma Vr {G H : FiniteGrp} (e : G ≃ H)
   (h : ∀ a b,e (WB G a b)=WB H (e a) (e b)) : Nonempty (G ≅ H):=by
 let f : G ≃* H:={ e with map_mul' := h }
 exact ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) f.toGrpIso⟩
lemma VR (n : ℕ) : Set.range (@YQ n)=y5 n:=by
 ext c
 constructor
 · rintro ⟨t,rfl⟩
   exact ⟨model t,Nat.card_fin n,rfl⟩
 · rintro ⟨G,hG,rfl⟩
   let e : Fin n ≃ G:=((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
     (finCongr hG)).symm
   let h0 : Group (Fin n):=e.group
   let t : jT n:=⟨h0.mul,h0,rfl⟩
   refine ⟨t,Quotient.sound ?_⟩
   apply Vr e
   intro a b
   exact (CA_ (fun z=>e z) (za0 t a b)).trans (e.apply_symm_apply (e a*e b))
lemma vN (n : ℕ) : (y5 n).Finite:=by
 rw [← VR]
 exact Set.finite_range _
end JR
end
section
namespace zh
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
abbrev Grp (R : J → FreeGroup I):=PresentedGroup (Set.range R)
def xR (R : J → FreeGroup I) (c : J → Fin p) : Unit ⊕ (I ⊕ J) → FreeGroup (Option I)
 | .inl _=>FreeGroup.of none^p
 | .inr (.inl i) => ⁅FreeGroup.of (none : Option I),FreeGroup.of (some i)⁆
 | .inr (.inr j)=>FreeGroup.map some (R j)*(FreeGroup.of none^(c j).val)⁻¹
abbrev Vi (R : J → FreeGroup I) (c : J → Fin p):=Grp (xR R c)
def z (R : J → FreeGroup I) (c : J → Fin p) : Vi R c:=PresentedGroup.of none
def old (R : J → FreeGroup I) (c : J → Fin p) (i : I) : Vi R c:=PresentedGroup.of (some i)
lemma w9 {A B : Type} (S : B → FreeGroup A) (j : B) :
   PresentedGroup.mk (Set.range S) (S j)=1 :=
 PresentedGroup.one_of_mem ⟨j,rfl⟩
lemma zbz (R : J → FreeGroup I) (c : J → Fin p) : z R c^p=1:=by
 simpa only [xR,map_pow,z,PresentedGroup.of] using w9 (xR R c) (.inl ())
lemma Ky (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
   Commute (z R c) (old R c i):=by
 apply commutatorElement_eq_one_iff_commute.mp
 simpa only [xR,map_commutatorElement,z,old,PresentedGroup.of] using
   w9 (xR R c) (.inr (.inl i))
lemma Wk (R : J → FreeGroup I) (c : J → Fin p) :
   z R c ∈ Subgroup.center (Vi R c):=by
 rw [Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (Set.range (xR R c)))]
 simp only [Subgroup.mem_iInf,Subgroup.mem_centralizer_singleton_iff]
 rintro _ ⟨_ | i,rfl⟩
 · rfl
 · exact (Ky R c i).eq
instance zct (R : J → FreeGroup I) (c : J → Fin p) :
   (Subgroup.zpowers (z R c)).Normal where
 conj_mem n hn g:=by
   have hcenter : n ∈ Subgroup.center (Vi R c):=(Subgroup.zpowers_le.mpr (Wk R c)) hn
   have hc:=Subgroup.mem_center_iff.mp hcenter g
   rwa [hc,mul_inv_cancel_right]
def inc (R : J → FreeGroup I) (c : J → Fin p) : FreeGroup I →* Vi R c :=
 (PresentedGroup.mk (Set.range (xR R c))).comp (FreeGroup.map some)
lemma zbM (R : J → FreeGroup I) (c : J → Fin p) (j : J) :
   inc R c (R j)=z R c^(c j).val:=by
 apply eq_of_mul_inv_eq_one
 simpa only [xR,map_mul,map_inv,map_pow,inc,MonoidHom.comp_apply,z,PresentedGroup.of]
   using w9 (xR R c) (.inr (.inr j))
def xJ (R : J → FreeGroup I) (c : J → Fin p) :
   Grp R →* (Vi R c ⧸ Subgroup.zpowers (z R c)) :=
 QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (inc R c)) (by
   apply Subgroup.normalClosure_le_normal
   rintro _ ⟨j,rfl⟩
   change (QuotientGroup.mk' _) (inc R c (R j))=1
   rw [zbM,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
   exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
lemma Jn (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
 xJ R c (PresentedGroup.of i)=(QuotientGroup.mk' _) (old R c i):=by rfl
lemma x8 (R : J → FreeGroup I) (c : J → Fin p) :
   Function.Surjective (xJ R c):=by
 intro y
 obtain ⟨x,rfl⟩:=QS_ (Subgroup.zpowers (z R c)) y
 change (QuotientGroup.mk' _) x ∈ (xJ R c).range
 have h : (xJ R c).range.comap (QuotientGroup.mk' (Subgroup.zpowers (z R c))) = ⊤ := by
   apply top_unique
   rw [← PresentedGroup.closure_range_of (Set.range (xR R c))]
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨_ | i,rfl⟩
   · change (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) ∈ (xJ R c).range
     have hz : (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c)=1 :=
       (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
     rw [hz]
     exact Subgroup.one_mem _
   · exact ⟨PresentedGroup.of i,Jn R c i⟩
 exact (show x ∈ (xJ R c).range.comap (QuotientGroup.mk' _) by rw [h]; trivial)
lemma Wj (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
   Nat.card (Vi R c) ≤ Nat.card (Grp R)*p:=by
 let N:=Subgroup.zpowers (z R c)
 have hc : Nat.card N ≤ p:=by
   rw [show Nat.card N=orderOf (z R c) from Nat.card_zpowers _]
   exact Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr (zbz R c))
 rw [Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=N)),Nat.card_prod]
 exact Nat.mul_le_mul (Nat.card_le_card_of_surjective (xJ R c) (x8 R c)) hc
lemma ZI (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
   Finite (Vi R c):=by
 let N:=Subgroup.zpowers (z R c)
 have hd:=orderOf_dvd_iff_pow_eq_one.mpr (zbz R c)
 let : Finite N:=Nat.finite_of_card_ne_zero (by rw [show Nat.card N=orderOf (z R c) from Nat.card_zpowers _]; exact fun e=>by simp [e] at hd; omega)
 let : Finite (Vi R c ⧸ N):=Finite.of_surjective (xJ R c) (x8 R c)
 exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s:=N)).symm
end zh
end
section
namespace zh
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
lemma Jk {U Q : Type} [Group U] [Group Q] [Finite U]
   (R : J → FreeGroup I) (q : U →* Q) (hq : Function.Surjective q)
   (u : U) (hu : orderOf u=p) (hcenter : u ∈ Subgroup.center U)
   (hker : q.ker=Subgroup.zpowers u) (e : Grp R →* Q) (he : Function.Surjective e) :
   ∃ c : J → Fin p,∃ f : Vi R c →* U,Function.Surjective f:=by
 classical
 choose x hx using (fun i : I=>hq (e (PresentedGroup.of i)))
 let X:=FreeGroup.lift x
 have h8 : q.comp X=e.comp (PresentedGroup.mk (Set.range R)) :=
   FreeGroup.ext_hom _ _ (fun i=>by simpa [X,PresentedGroup.of] using hx i)
 have h4 (j : J) : X (R j) ∈ Subgroup.zpowers u:=by
   rw [← hker,MonoidHom.mem_ker]
   change (q.comp X) (R j)=1
   rw [h8,MonoidHom.comp_apply,w9,map_one]
 have Yf (j : J) : ∃ t : Fin p,X (R j)=u^t.val:=by
   have h:=(isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (h4 j)
   obtain ⟨k,hk,h9⟩:=Finset.mem_image.mp h
   exact ⟨⟨k,hu ▸ Finset.mem_range.mp hk⟩,h9.symm⟩
 choose c hc using Yf
 let y : Option I → U:=fun o=>o.elim u x
 let Y:=FreeGroup.lift y
 have h3 : Y (FreeGroup.of none)=u:=by simp [Y,y]
 have h6 (i : I) : Y (FreeGroup.of (some i))=x i:=by simp [Y,y]
 have hd : Y.comp (FreeGroup.map some)=X:=FreeGroup.ext_hom _ _ (fun i=>by simp [Y,X,y])
 have h1 : ∀ w ∈ Set.range (xR R c),Y w=1:=by
   rintro w ⟨(_ | (i | j)),rfl⟩
   · simpa only [xR,map_pow,h3,← hu] using pow_orderOf_eq_one u
   · rw [xR,map_commutatorElement,h3,h6,commutatorElement_eq_one_iff_mul_comm]
     exact (Subgroup.mem_center_iff.mp hcenter _).symm
   · simp only [xR,map_mul,map_inv,map_pow,h3]
     change (Y.comp (FreeGroup.map some)) (R j)*(u^(c j).val)⁻¹ = 1
     rw [hd,hc,mul_inv_cancel]
 let f : Vi R c →* U:=PresentedGroup.toGroup h1
 have h5 (i : Option I) : f (PresentedGroup.of i)=y i:=PresentedGroup.toGroup.of h1
 have h2 : (q.comp f).comp (inc R c)=e.comp (PresentedGroup.mk (Set.range R)):=by
   apply FreeGroup.ext_hom
   intro i
   change q (f (PresentedGroup.of (some i)))=e (PresentedGroup.of i)
   rw [h5]
   exact hx i
 refine ⟨c,f,?_⟩
 have h7 : u ∈ f.range:=⟨PresentedGroup.of none,h5 none⟩
 have h0 : q.ker ≤ f.range:=hker ▸ (Subgroup.zpowers_le.mpr h7)
 intro a
 obtain ⟨b,hb⟩:=he (q a)
 obtain ⟨w,rfl⟩:=PresentedGroup.mk_surjective (Set.range R) b
 let v:=inc R c w
 have qv : q (f v)=q a:=(DFunLike.congr_fun h2 w).trans hb
 have ha : a*(f v)⁻¹ ∈ q.ker:=by rw [MonoidHom.mem_ker,map_mul,map_inv,qv,mul_inv_cancel]
 obtain ⟨r,hr⟩:=h0 ha
 exact ⟨r*v,by rw [map_mul,hr,inv_mul_cancel_right]⟩
lemma Qh {p k : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
   (h : Nat.card G=p^(k+1)) :
   ∃ u : G,u ∈ Subgroup.center G ∧ orderOf u=p:=by
 obtain ⟨j,hj,hz⟩:=IsPGroup.card_center_eq_prime_pow h (by omega)
 obtain ⟨t,ht⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center G) p
   (hz ▸ (dvd_pow_self _ (Nat.ne_of_gt hj)))
 exact ⟨t.val,t.property,(Subgroup.orderOf_coe t).trans ht⟩
lemma z5 {G : Type} [Group G] (u : G) (hz : u ∈ Subgroup.center G) :
   (Subgroup.zpowers u).Normal where
 conj_mem n hn g:=by
   have hc:=Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
   rwa [hc,mul_inv_cancel_right]
lemma qV {G : Type} [Group G] {u : G}
   [_n : (Subgroup.zpowers u).Normal] {p k : ℕ} (hp : 0 < p)
   (ho : orderOf u=p) (h : Nat.card G=p^(k+1)) :
   Nat.card (G ⧸ Subgroup.zpowers u)=p^k:=by
 apply Nat.mul_left_cancel hp
 calc
   p*Nat.card (G ⧸ Subgroup.zpowers u)=Nat.card (Subgroup.zpowers u)*(Subgroup.zpowers u).index:=by
     rw [Nat.card_zpowers,ho,Subgroup.index_eq_card]
   _=Nat.card G:=Subgroup.card_mul_index _
   _=p*p^k:=by rw [h,pow_succ,mul_comm]
end zh
end
namespace zh
def Gen : ℕ → Type
 | 0=>Empty
 | k+1=>Option (Gen k)
def Rel : ℕ → Type
 | 0=>Empty
 | k+1=>Unit ⊕ (Gen k ⊕ Rel k)
def XT (p : ℕ) : ℕ → Type
 | 0=>Unit
 | k+1=>XT p k × (Rel k → Fin p)
def vK {p : ℕ} : {k : ℕ} → XT p k → Rel k → FreeGroup (Gen k)
 | 0,_,r=>nomatch r
 | k+1,c,r=>xR (vK (k:=k) c.1) c.2 r
instance zcr (k : ℕ) : Finite (Gen k):=by
 induction k with
 | zero=>exact inferInstanceAs (Finite Empty)
 | succ k ih=>exact inferInstanceAs (Finite (Option (Gen k)))
instance zcs (k : ℕ) : Finite (Rel k):=by
 induction k with
 | zero=>exact inferInstanceAs (Finite Empty)
 | succ k ih=>exact inferInstanceAs (Finite (Unit ⊕ (Gen k ⊕ Rel k)))
lemma J8 (k : ℕ) : Nat.card (Gen k)=k:=by
 induction k with
 | zero=>simp [Gen]
 | succ k ih =>
   change Nat.card (Option (Gen k))=k+1
   letI:=Fintype.ofFinite (Gen k)
   simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using congrArg (· + 1) ih
lemma ZS (k : ℕ) : 2*Nat.card (Rel k)=k*(k+1):=by
 induction k with
 | zero=>simp [Rel]
 | succ k ih =>
   change 2*Nat.card (Unit ⊕ (Gen k ⊕ Rel k))=(k+1)*(k+1+1)
   simp only [Nat.card_sum,Nat.card_unique,J8]
   nlinarith only [ih]
end zh

section
namespace zh
open CategoryTheory
abbrev ZF {p k : ℕ} (c : XT p k):=Grp (vK c)
lemma XK {p : ℕ} (c : XT p 0) : Subsingleton (ZF c):=by
 let : IsEmpty (Gen 0):=inferInstanceAs (IsEmpty Empty)
 have h:=PresentedGroup.closure_range_of (Set.range (vK c))
 rw [Set.range_eq_empty (PresentedGroup.of : Gen 0 → ZF c),Subgroup.closure_empty] at h
 exact (subsingleton_iff_forall_eq (1 : ZF c)).2 (fun g =>
   ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)
lemma XS {p : ℕ} (hp : 0 < p) (k : ℕ) (c : XT p k) : Finite (ZF c):=by
 induction k with
 | zero=>let:=XK c; infer_instance
 | succ k ih =>
   let : Finite (ZF c.1):=ih c.1
   exact ZI (vK c.1) c.2 hp
lemma YI {p : ℕ} (hp : 0 < p) (k : ℕ) (c : XT p k) : Nat.card (ZF c) ≤ p^k:=by
 induction k with
 | zero =>
   let:=XK c
   rw [Nat.card_unique,pow_zero]
 | succ k ih =>
   let : Finite (ZF c.1):=XS hp _ _
   exact (Wj (vK c.1) c.2 hp).trans (by
     rw [pow_succ]; exact Nat.mul_le_mul_right _ (ih c.1))
lemma JF {p : ℕ} (hp : p.Prime) (k : ℕ) (G : Type) [Group G] [Finite G]
   (hG : Nat.card G=p^k) :
   ∃ c : XT p k,∃ f : ZF c →* G,Function.Surjective f:=by
 let : Fact p.Prime:=⟨hp⟩
 induction k generalizing G with
 | zero =>
   have h0 : Nat.card G=1:=hG.trans (pow_zero _)
   let : Subsingleton G:=(Nat.card_eq_one_iff_unique.mp h0).1
   exact ⟨(),1,fun g=>⟨1,Subsingleton.elim _ _⟩⟩
 | succ k ih =>
   obtain ⟨u,hz,ho⟩:=Qh hG
   let N:=Subgroup.zpowers u
   let : N.Normal:=z5 u hz
   have hQ:=qV hp.pos ho hG
   obtain ⟨c,f,hf⟩:=ih (G ⧸ N) hQ
   obtain ⟨j,v,hv⟩:=Jk (vK c) (QuotientGroup.mk' N) (QS_ N)
     u ho hz (QuotientGroup.ker_mk' N) f hf
   exact ⟨(c,j),v,hv⟩
end zh
end
section
namespace zh
open CategoryTheory
variable {p m : ℕ} {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
lemma qN (hp : p.Prime) (hG : IsPGroup p G)
   (N : Subgroup G) [N.Normal] (hd : p ∣ Nat.card N) :
   ∃ u : G,u ∈ N ∧ u ∈ Subgroup.center G ∧ orderOf u=p:=by
 let _ : Fact p.Prime:=⟨hp⟩
 have hp' := hG.of_equiv ConjAct.toConjAct
 have h0 : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N:=fun _=>smul_one _
 obtain ⟨b,hb,h1⟩:=hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd h0
 let C:=N ⊓ Subgroup.center G
 have hc : (b : G) ∈ Subgroup.center G:=by
   apply Subgroup.mem_center_iff.mpr
   intro g
   have h:=CA_ ((↑) : N → G) (hb (ConjAct.toConjAct g))
   change g*(b:G)*g⁻¹ = b at h
   exact mul_inv_eq_iff_eq_mul.mp h
 have hn : Nontrivial C:=(Subgroup.nontrivial_iff_exists_ne_one C).mpr
   ⟨b,⟨b.property,hc⟩,fun e=>h1 (SE_ e.symm)⟩
 obtain ⟨k,hk,hC⟩:=(hG.to_subgroup C).nontrivial_iff_card.mp hn
 obtain ⟨u,hu⟩:=exists_prime_orderOf_dvd_card' (G:=C) p (hC ▸ dvd_pow_self _ (Nat.ne_of_gt hk))
 exact ⟨u,u.property.1,u.property.2,(Subgroup.orderOf_coe u).trans hu⟩
omit [Finite G] [Finite Q] in
lemma qy (hp : p.Prime) {e : ℕ} (hG : Nat.card G=p^(m+e))
   (hQ : Nat.card Q=p^m) (f : G →* Q) (hf : Function.Surjective f) :
   Nat.card f.ker=p^e:=by
 apply Nat.mul_left_cancel (n:=p^m) (pow_pos hp.pos _)
 calc
   p^m*Nat.card f.ker=f.ker.index*Nat.card f.ker:=by
     rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf]
     simp [hQ]
   _=Nat.card G:=f.ker.index_mul_card
   _=p^m*p^e:=hG.trans (pow_add _ _ _)
end zh
end
section
namespace zf
open zh
lemma JL {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
   [Module Bit U] [Module Bit V] [Module Bit W] [Finite U] [Finite V]
   (f : U →ₗ[Bit] V) (g : V →ₗ[Bit] W) :
   Module.finrank Bit (LinearMap.ker (g.comp f)) ≤
     Module.finrank Bit (LinearMap.ker g)+Module.finrank Bit (LinearMap.ker f):=by
 let h : (LinearMap.ker (g.comp f)) →ₗ[Bit] (LinearMap.ker g) :=
   (f.comp (LinearMap.ker (g.comp f)).subtype).codRestrict _ (fun u=>u.property)
 let k : (LinearMap.ker h) →ₗ[Bit] (LinearMap.ker f):={
   toFun:=fun x=>⟨x.val.val,CA_ Subtype.val x.property⟩
   map_add' := fun _ _=>rfl
   map_smul' := fun _ _=>rfl }
 have h1 := LinearMap.finrank_range_add_finrank_ker h
 have h2 := Submodule.finrank_le (LinearMap.range h)
 have h0 := LinearMap.finrank_le_finrank_of_injective (f:=k)
   (show Function.Injective k from fun _ _ h=>SE_ (SE_ (CA_ (fun z : LinearMap.ker f=>z.val) h)))
 omega
lemma vh {Q Y : Type} [Group Q] [Finite Q] [Group Y] [Finite Y] {m : ℕ}
   (hQ : Nat.card Q=2^m) (j : ℕ) (hY : Nat.card Y=2^(m+j))
   (f : Y→*Q) (hf : Function.Surjective f) (hΦ : f.ker ≤ frattini Y) :
   Module.finrank Bit (LinearMap.ker (zF f))+q4 Y ≤ j*ZT Q+q4 Q ∧ ZT Y=ZT Q:=by
 induction j generalizing Y with
 | zero =>
   let i:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hY.trans hQ.symm⟩)
   have h8 : LinearMap.ker (zF i.toMonoidHom)=⊥ := LinearMap.ker_eq_bot.mpr (v3 i)
   change Module.finrank Bit (LinearMap.ker (zF i.toMonoidHom))+_≤_ ∧ _
   have hr : Module.finrank Bit (LinearMap.ker (zF i.toMonoidHom))=0:=by rw [h8];exact finrank_bot ..
   exact ⟨by rw [hr,zero_add,zero_mul,zero_add];exact (J1 i).le,Q9 i⟩
 | succ j ih =>
   have h6:=qy Nat.prime_two hY hQ f hf
   obtain ⟨u,hu,hz,ho⟩:=qN Nat.prime_two (IsPGroup.of_card hY) f.ker
     (h6 ▸ dvd_pow_self 2 (Nat.succ_ne_zero j))
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=z5 u hz
   let q:=QuotientGroup.mk' N
   have hq:=QS_ N
   have hN : N ≤ f.ker:=Subgroup.zpowers_le.mpr hu
   let F:=QuotientGroup.lift N f hN
   have hF : Function.Surjective F:=fun x=>by obtain ⟨a,rfl⟩:=hf x;exact ⟨q a,rfl⟩
   have ha : F.ker ≤ frattini (Y ⧸ N):=by
     intro w hw
     obtain ⟨a,rfl⟩:=hq w
     exact frattini_le_comap_frattini_of_surjective hq (hΦ (show a∈f.ker from hw))
   have h0:=qV (by decide : 0 < 2) ho (k:=m+j) hY
   obtain ⟨h4,h1⟩:=ih h0 F hF ha
   have hk : q.ker=N:=QuotientGroup.ker_mk' _
   have hc : Nat.card q.ker=2:=by rw [hk];exact (Nat.card_zpowers u).trans ho
   have h5 : q.ker ≤ Subgroup.center Y:=hk.le.trans (Subgroup.zpowers_le.mpr hz)
   obtain ⟨h9,h3⟩:=Vh q hq h5 hc (hk.le.trans (hN.trans hΦ))
   have h7 : F.comp q=f:=rfl
   let _ : Finite (kl Q ⧸ zm Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (zm Q))
   let _ : Finite (kl (Y ⧸ N) ⧸ zm (Y ⧸ N)):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (zm (Y ⧸ N)))
   have h2:=JL (zF F) (zF q)
   rw [←kz,h7] at h2
   change Module.finrank Bit (LinearMap.ker (zF F))+q4 (Y ⧸ N) ≤ j*ZT Q+q4 Q at h4
   change ZT (Y ⧸ N)=ZT Q at h1
   rw [h1] at h9
   rw [Nat.succ_mul]
   exact ⟨by omega,h3.trans h1⟩
end zf
end
section
namespace zf.zx
open zr
lemma xK (d : ℕ) : Nat.card (zu d)=2^d:=by
 change Nat.card (Fin d→Bit)=_
 rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]
lemma qR (d : ℕ) : ZT (zu d)=d:=by
 change Module.finrank Bit (zt (zu d))=_
 rw [(xN d).finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
lemma wi {U : Type} [AddCommGroup U] [Module Bit U] (A : Submodule Bit U) {ι : Type} (B : Module.Basis ι Bit A) : LinearIndependent Bit (fun i=>(B i).val) :=
 B.linearIndependent.map' A.subtype A.ker_subtype
set_option maxHeartbeats 500000 in
lemma Xr {Y : Type} [Group Y] [Finite Y] {d n r : ℕ}
   (hY : Nat.card Y=2^(d+n)) (f : Y→*zu d) (hf : Function.Surjective f)
   (hΦ : f.ker ≤ frattini Y) (A : Submodule Bit (zt Y)) (hA : Module.finrank Bit A=r)
   (qs : qf Y) (hr : 2 < r) :
   Nat.card {x : LinearMap.range (zp f) // ∀a : A,qe a.val (qs+x.val)=0}*2^(d.choose 2)
   ≤ Nat.card (LinearMap.range (zp f))*2^(3*(d*n+(d*(d-1)/2+d)-q4 Y)/(r-2)):=by
 classical
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 obtain ⟨h1,h3⟩:=vh (xK d) n hY f hf hΦ
 rw [qR,vg,Nat.mul_comm n d] at h1
 have h7 : Module.finrank Bit (LinearMap.ker (zF f))≤ d*n+(d*(d-1)/2+d)-q4 Y:=by omega
 let F:=zQ f
 have h5 : Function.Injective F:=by
   intro a b eq
   apply SE_;funext x
   obtain ⟨y,rfl⟩:=hf x
   exact CA_ (fun χ : zt Y=>χ.val y) eq
 have h4 : Function.Surjective F:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3.symm).1 h5
 let B:=(Module.finBasis Bit A).reindex (finCongr hA)
 choose a ha using fun i=>h4 (B i).val
 have h0 : LinearIndependent Bit a:=by
   apply LinearIndependent.of_comp F
   have eq : F ∘ a=fun i=>(B i).val:=funext ha
   rw [eq]
   exact wi A B
 have h6:=VF f a h0 qs hr _ h7
 let X:={x : LinearMap.range (zp f) // ∀z : A,qe z.val (qs+x.val)=0}
 let T:={x : LinearMap.range (zp f) // ∀i,qe (zQ f (a i)) (qs+x.val)=0}
 let h2 (x : X) : T:=⟨x.val,fun i=>by change qe (F (a i)) _=0;rw [ha];exact x.property (B i)⟩
 exact (MLR_ _ (CI_ h2 (fun x z h=>SE_ (CA_ (fun v:T=>v.val) h)))).trans h6
end zf.zx
end
namespace zf
def qz (b r : ℕ) : ℕ := ∏i ∈ Finset.range r,(b-2^i)
lemma YK (b r : ℕ) : qz b r ≤ b^r:=by
 have h:=Finset.prod_le_prod' (s:=Finset.range r) (f:=fun i=>b-2^i) (g:=fun _=>b)
   (fun i _=>Nat.sub_le _ _)
 simpa [qz] using h
lemma WA (b r : ℕ) (h : 2^r ≤ b) :
   b^r*b ≤ qz b r*b+(2^r-1)*b^r:=by
 induction r with
 | zero=>simp [qz]
 | succ r ih =>
   have hr : 2^r ≤ b:=(PLR_ (by decide) (Nat.le_succ r)).trans h
   have hb:=Nat.sub_add_cancel hr
   have hp:=YK b r
   have hi:=MLR_ b (ih hr)
   have hu:=MLR_ (2^r*b) hp
   have h1 := Nat.sub_add_cancel (show 1 ≤ 2^r from Nat.two_pow_pos _)
   have h0 := Nat.sub_add_cancel (show 1 ≤ 2^(r+1) from Nat.two_pow_pos _)
   have h2 : qz b (r+1)=qz b r*(b-2^r):=Finset.prod_range_succ ..
   simp only [h2,pow_succ]
   rw [pow_succ] at h0
   nlinarith only [hi,hu,CA_ (fun t=>t*(qz b r*b)) hb,
     CA_ (fun t=>t*(b^r*b)) h1,CA_ (fun t=>t*(b^r*b)) h0]
lemma KP (k r : ℕ) (hr : r ≤ k) :
   2^(k*r) ≤ 4*(∏i : Fin r,(2^k-2^i.val)):=by
 rw [Fin.prod_univ_eq_prod_range (fun i : ℕ=>2^k-2^i) r]
 change 2^(k*r) ≤ 4*qz (2^k) r
 rw [pow_mul]
 cases r with
 | zero=>simp [qz]
 | succ n =>
   let b:=2^k
   have hd : 2^n*2 ≤ b:=by simpa only [pow_succ] using (Nat.pow_le_pow_right (n:=2) (by decide) hr)
   have hl:=WA b n (by omega)
   have hx:=Nat.sub_add_cancel (show 1 ≤ 2^n from Nat.two_pow_pos _)
   have hh : b^n*b ≤ 2*(qz b n)*b:=by
     nlinarith only [hl,MLR_ (b^n) hd,CA_ (fun t=>t*b^n) hx]
   have hb : 0 < b:=by dsimp [b];positivity
   have h1 : b^n ≤ 2*qz b n:=(Nat.le_of_mul_le_mul_right hh hb)
   have h3 : b ≤ 2*(b-2^n):=by omega
   have h0:=Nat.mul_le_mul h1 h3
   have h2 : qz b (n+1)=qz b n*(b-2^n):=Finset.prod_range_succ ..
   change b^(n+1) ≤ _
   rw [pow_succ,h2]
   nlinarith only [h0]
end zf

section
namespace zf
open Finset
abbrev xB (k r : ℕ) := ∏i : Fin r,(2^k-2^i.val)
lemma Zc {X T : Type*} [Finite X] [AddCommGroup T] [Module Bit T] [Finite T]
   (S : X→Submodule Bit T) {r a M B : ℕ} (hr : r ≤ a) (had : a ≤ Module.finrank Bit T)
   (test : ∀v : Fin r→T,LinearIndependent Bit v →
     Nat.card {x : X // ∀i,v i ∈ S x}*M ≤ B) :
   Nat.card {x : X // a ≤ Module.finrank Bit (S x)}*xB a r*M ≤
     xB (Module.finrank Bit T) r*B:=by
 classical
 let h2:={x : X // a ≤ Module.finrank Bit (S x)}
 let h0:={v : Fin r→T // LinearIndependent Bit v}
 let _:=Fintype.ofFinite h2
 let _:=Fintype.ofFinite h0
 let R (x : h2) (v : h0) := ∀i,v.val i∈S x.val
 let left (x : h2):=(univ : Finset h0).bipartiteAbove R x
 let right (v : h0):=(univ : Finset h2).bipartiteBelow R v
 have h5 (x : h2) : xB a r ≤ (left x).card:=by
   let U:=S x.val
   let f (v : {u : Fin r→U // LinearIndependent Bit u}) : left x :=
     ⟨⟨fun i=>(v.val i).val,v.property.map' _ U.ker_subtype⟩,mem_filter.mpr ⟨mem_univ _,fun i=>(v.val i).property⟩⟩
   have hi : Function.Injective f:=by
     intro u v h
     apply SE_
     funext i
     exact SE_ (CA_ (fun z : left x=>z.val.val i) h)
   have le:=CI_ f hi
   rw [card_linearIndependent (hr.trans x.property),ZMod.card,Nat.card_eq_finsetCard] at le
   exact (prod_le_prod' (fun (i : Fin r) _=>Nat.sub_le_sub_right (Nat.pow_le_pow_right (n:=2) (by decide) x.property) (2^i.val))).trans le
 have h6 (v : h0) : (right v).card*M ≤ B:=by
   let f (x : right v) : {z : X // ∀i,v.val i∈S z} :=
     ⟨x.val.val,(mem_filter.mp x.property).2⟩
   have hi : Function.Injective f:=fun _ _ h=>SE_ (SE_ (CA_ (fun t : {z : X // ∀i,v.val i∈S z}=>t.val) h))
   have le:=CI_ f hi
   rw [Nat.card_eq_finsetCard] at le
   exact (MLR_ _ le).trans (test v.val v.property)
 have h3:=(Finset.univ : Finset h2).card_nsmul_le_sum _ _ (fun x _=>h5 x)
 have h1:=(Finset.univ : Finset h0).sum_le_card_nsmul _ _ (fun v _=>h6 v)
 have h4 : (∑x : h2,(left x).card)=(∑v : h0,(right v).card) :=
   Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
 simp only [nsmul_eq_mul,card_univ] at h3 h1
 rw [←sum_mul,←h4] at h1
 have h7:=(MLR_ M h3).trans h1
 rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at h7
 simpa only [Nat.cast_id,h0,h2,card_linearIndependent (hr.trans had),ZMod.card,xB] using h7
end zf
end
section
namespace zf
open zr
variable {G : Type*} [Group G]
def Xy (v : qf G) : zt G →ₗ[Bit] (kl G ⧸ zm G) where
 toFun a:=qe a v
 map_add' a b:=by
   induction v using Submodule.Quotient.induction_on with
   | _ u =>
     change (zm G).mkQ _=(zm G).mkQ _+(zm G).mkQ _
     rw [←map_add];congr 1;funext x y z
     change (a.val x+b.val x)*u.val.val y z=a.val x*u.val.val y z+b.val x*u.val.val y z
     rw [add_mul]
 map_smul' k a:=by
   induction v using Submodule.Quotient.induction_on with
   | _ u =>
     change (zm G).mkQ _=k • (zm G).mkQ _
     rw [←map_smul];congr 1;funext x y z
     change (k*a.val x)*u.val.val y z=k*(a.val x*u.val.val y z)
     rw [mul_assoc]
noncomputable def vp (v : qf G):=Module.finrank Bit (LinearMap.ker (Xy v))
lemma jd (c : zr G) : vp (qu c)=Module.finrank Bit (Q0 c):=by
 have eq : Xy (qu c)=xW c:=LinearMap.ext (xZ c)
 rw [vp,eq]
end zf
end
section
namespace zf.zx
open zr
lemma XJ {Y : Type} [Group Y] [Finite Y] {d n : ℕ}
   (hY : Nat.card Y=2^(d+n)) (f : Y→*zu d) (hf : Function.Surjective f)
   (hΦ : f.ker ≤ frattini Y) (hd : 1 ≤ d) (qs : qf Y) :
   Nat.card {x : LinearMap.range (zp f) // 0 < vp (qs+x.val)}*2^(d*(d-1)/2+d) ≤
     (2^d-1)*(Nat.card (LinearMap.range (zp f))*2^(d*n+(d*(d-1)/2+d)-q4 Y)):=by
 classical
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 obtain ⟨h2,h3⟩:=vh (xK d) n hY f hf hΦ
 rw [qR,vg,Nat.mul_comm n d] at h2
 have dY : Module.finrank Bit (zt Y)=d:=h3.trans (qR d)
 let h0 := d*n+(d*(d-1)/2+d)-q4 Y
 have h6 : Module.finrank Bit (LinearMap.ker (zF f)) ≤ h0 := by dsimp [h0];omega
 have h5 : Function.Injective (zQ f):=by
   intro a b eq;apply SE_;funext x;obtain ⟨y,rfl⟩:=hf x
   exact CA_ (fun h : zt Y=>h.val y) eq
 have h4:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3.symm).1 h5
 let L:=LinearMap.range (zp f)
 let S (x : L):=LinearMap.ker (Xy (qs+x.val))
 have h:=Zc S (r:=1) (a:=1) le_rfl (dY ▸ hd)
   (M:=2^(q4 (zu d))) (B:=Nat.card L*2^h0) (by
     intro v hv
     obtain ⟨a,ha⟩:=h4 (v 0)
     have an : a≠0:=fun eq=>hv.ne_zero 0 (ha.symm.trans (eq ▸ map_zero _))
     let I:={x : L // ∀i,v i∈S x}
     let T:={x : L // qe (zQ f a) (qs+x.val)=0}
     let m (x : I) : T:=⟨x.val,by rw [ha];exact x.property 0⟩
     have h1:=CI_ m (fun x y eq=>SE_ (CA_ (fun z:T=>z.val) eq))
     exact (MLR_ _ h1).trans (Q4 f a an qs _ h6))
 simpa only [S,vp,Nat.succ_le_iff,xB,Fin.prod_univ_one,Fin.val_zero,pow_zero,
   dY,vg,one_pow,show 2^1-1=1 by decide,mul_one] using h
end zf.zx
end
section
namespace zf.zx
open zr
def zaz {Y : Type*} [Group Y] (v : qf Y) := ∃a : zt Y,(zbx Y-qe a) v=0
def exceptional {Y : Type*} [Group Y] (v : qf Y):=0 < vp v ∨ zaz v
lemma Yt {Y : Type*} [Group Y] (c : zr Y) :
   zaz (qu c) ↔ j5 c=1:=by
 rw [Vn]
 constructor
 · rintro ⟨a,ha⟩
   refine ⟨a,?_⟩
   exact (sub_eq_zero.mp (show vJ c-xW c a=0 from by
     rw [←w7,←xZ];exact ha)).symm
 · rintro ⟨a,ha⟩
   refine ⟨a,?_⟩
   change zbx Y (qu c)-qe a (qu c)=0
   rw [sub_eq_zero,w7]
   exact ha.symm.trans (xZ c a).symm
lemma Jp {Y : Type*} [Group Y] (c : zr Y) :
   exceptional (qu c) ↔ 0 < Module.finrank Bit (Q0 c) ∨ j5 c=1:=by
 rw [exceptional,jd,Yt]
end zf.zx
end
section
namespace zh
variable {I J : Type} {p : ℕ}
def xe (w : FreeGroup I) : FreeGroup (Option I) →* FreeGroup I :=
 FreeGroup.lift (fun o=>o.elim w FreeGroup.of)
def ja (R : J → FreeGroup I) (c : J → Fin p) (w : FreeGroup I) :
 Unit ⊕ (I ⊕ J) → FreeGroup I:=fun r=>xe w (xR R c r)
def J3 (R : J → FreeGroup I) (c : J → Fin p) (w : FreeGroup I) :
   Vi R c →* Grp (ja R c w) :=
 PresentedGroup.map (xe w) (by rintro _ ⟨r,rfl⟩; exact ⟨r,rfl⟩)
lemma W2 (R : J → FreeGroup I) (c : J → Fin p) (w : FreeGroup I) (a : FreeGroup (Option I)) :
 J3 R c w (PresentedGroup.mk _ a)=PresentedGroup.mk _ (xe w a):=rfl
lemma K2 (R : J → FreeGroup I) (c : J → Fin p) (w : FreeGroup I) :
   Function.Surjective (J3 R c w):=by
 have h0 : (xe w).comp (FreeGroup.map some)=MonoidHom.id _ :=
   FreeGroup.ext_hom _ _ (fun i=>by simp [xe])
 intro x
 obtain ⟨a,rfl⟩:=PresentedGroup.mk_surjective _ x
 refine ⟨PresentedGroup.mk _ (FreeGroup.map some a),?_⟩
 rw [W2]
 exact CA_ (PresentedGroup.mk _) (DFunLike.congr_fun h0 a)
end zh
end
namespace zh.zn
abbrev Twist (r : ℕ):={c : Fin r → Fin 2 // c ≠ 0}
lemma Kz {r : ℕ} (c : Twist r) : ∃ j,(c.val j).val=1:=by
 by_contra! h
 apply c.property
 funext j
 apply Fin.ext
 change (c.val j).val=0
 have:=h j
 have:=(c.val j).isLt
 omega
noncomputable def jM {r : ℕ} (c : Twist r) : Fin r:=(Kz c).choose
lemma WX {r : ℕ} (c : Twist r) : (c.val (jM c)).val=1:=(Kz c).choose_spec
abbrev zck (d : ℕ) {r : ℕ} (c : Twist r):=Unit ⊕ (Fin d ⊕ {j : Fin r // j ≠ jM c})
lemma Wa (d : ℕ) {r : ℕ} (c : Twist r) : Fintype.card (zck d c)=r+d:=by
 classical
 have h:=(jM c).isLt
 change Fintype.card (Unit ⊕ (Fin d ⊕ {j : Fin r // ¬j=jM c}))=_
 rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype_compl]
 simp only [Fintype.card_unit,Fintype.card_fin,Fintype.card_subtype_eq]
 omega
def W0 {d r : ℕ} (c : Twist r) : zck d c → Unit ⊕ (Fin d ⊕ Fin r)
 | .inl u => .inl u
 | .inr (.inl i) => .inr (.inl i)
 | .inr (.inr j) => .inr (.inr j.val)
noncomputable def x5 {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
   Fin (r+d) → FreeGroup (Fin d):=fun j =>
 ja R c.val (R (jM c)) (W0 c ((Fintype.equivFinOfCardEq (Wa d c)).symm j))
lemma Kq {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
   ja R c.val (R (jM c)) (.inr (.inr (jM c)))=1:=by
 have h : (xe (R (jM c))).comp (FreeGroup.map some)=MonoidHom.id _ :=
   FreeGroup.ext_hom _ _ (fun i=>by simp [xe])
 have h0 (w : FreeGroup (Fin d)) : xe (R (jM c)) (FreeGroup.map some w)=w :=
   DFunLike.congr_fun h w
 simp only [ja,xR,WX,pow_one,map_mul,map_inv,h0]
 simp [xe]
lemma K5 {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
   Subgroup.normalClosure (Set.range (ja R c.val (R (jM c)))) =
     Subgroup.normalClosure (Set.range (x5 R c)):=by
 let e:=Fintype.equivFinOfCardEq (Wa d c)
 have h0 (j : zck d c) : ja R c.val (R (jM c)) (W0 c j) ∈
     Subgroup.normalClosure (Set.range (x5 R c)):=by
   apply Subgroup.subset_normalClosure
   exact ⟨e j,by simp [x5,e]⟩
 apply le_antisymm
 · apply Subgroup.normalClosure_le_normal
   rintro _ ⟨j,rfl⟩
   rcases j with u | (i | j)
   · exact h0 (.inl u)
   · exact h0 (.inr (.inl i))
   · by_cases he : j=jM c
     · subst j; rw [Kq]; exact Subgroup.one_mem _
     · exact h0 (.inr (.inr ⟨j,he⟩))
 · apply Subgroup.normalClosure_mono
   rintro _ ⟨j,rfl⟩
   exact ⟨_,rfl⟩
noncomputable def Ys {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
   Grp (ja R c.val (R (jM c))) ≃* Grp (x5 R c) :=
 QuotientGroup.quotientMulEquivOfEq (K5 R c)
noncomputable def QR {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
 Vi R c.val →* Grp (x5 R c):=(Ys R c).toMonoidHom.comp (J3 R c.val (R (jM c)))
lemma v6 {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) :
 Function.Surjective (QR R c):=(Ys R c).surjective.comp (K2 R c.val (R (jM c)))
lemma WF {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) [Finite (Grp R)] :
   Finite (Grp (x5 R c)):=by
 let _:=ZI R c.val (by decide)
 exact Finite.of_surjective _ (v6 R c)
lemma zaf {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) (c : Twist r) [Finite (Grp R)] :
   Nat.card (Grp (x5 R c)) ≤ Nat.card (Grp R)*2:=by
 let _:=ZI R c.val (by decide)
 exact (Nat.card_le_card_of_surjective _ (v6 R c)).trans (Wj R c.val (by decide))
end zh.zn

section
namespace zh.zn
open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {d r : ℕ}
omit [Finite H] in
lemma Kx {F : Type} [Group F] (q : G →* H) (hΦ : q.ker ≤ frattini G)
   (x : F →* G) (h : Function.Surjective (q.comp x)) : Function.Surjective x:=by
 apply MonoidHom.range_eq_top.mp
 apply frattini_nongenerating
 apply top_unique
 intro g _
 obtain ⟨w,hw⟩:=h (q g)
 have hd : g*(x w)⁻¹ ∈ q.ker:=by
   change q (g*(x w)⁻¹)=1
   rw [map_mul,map_inv,←show q (x w)=q g from hw,mul_inv_cancel]
 have h' := (x.range ⊔ frattini G).mul_mem (show g*(x w)⁻¹ ∈ x.range ⊔ frattini G from (show frattini G ≤ x.range ⊔ frattini G from le_sup_right) (hΦ hd))
   (show x w ∈ x.range ⊔ frattini G from (show x.range ≤ x.range ⊔ frattini G from le_sup_left) ⟨w,rfl⟩)
 simpa using h'
omit [Finite H] in
lemma jN (R : Fin r → FreeGroup (Fin d)) (g : Grp R →* H)
   (hg : Function.Surjective g) (zcb : ∀v : Grp R →* G,¬Function.Surjective v)
   (q : G →* H) (hq : Function.Surjective q) (hΦ : q.ker ≤ frattini G)
   (u : G) (ho : orderOf u=2) (hz : u ∈ Subgroup.center G) (hker : q.ker=Subgroup.zpowers u) :
   ∃ c : Twist r,∃ v : Grp (x5 R c) →* G,Function.Surjective v:=by
 classical
 choose x hx using (fun i : Fin d=>hq (g (PresentedGroup.of i)))
 let X:=FreeGroup.lift x
 have h0 : q.comp X=g.comp (PresentedGroup.mk (Set.range R)) :=
   FreeGroup.ext_hom _ _ (fun i=>by simpa [X,PresentedGroup.of] using hx i)
 have hX : Function.Surjective X:=Kx q hΦ X (h0 ▸ hg.comp (PresentedGroup.mk_surjective _))
 have h3 (j : Fin r) : X (R j) ∈ Subgroup.zpowers u:=by
   rw [←hker,MonoidHom.mem_ker]
   change (q.comp X) (R j)=1
   rw [h0,MonoidHom.comp_apply,w9,map_one]
 have h1 (j : Fin r) : ∃ a : Fin 2,X (R j)=u^a.val:=by
   obtain ⟨v,hv,he⟩:=Finset.mem_image.mp ((isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (h3 j))
   exact ⟨⟨v,ho ▸ Finset.mem_range.mp hv⟩,he.symm⟩
 choose c hc using h1
 have h6 : c≠0:=by
   intro h
   have h2 : ∀ w ∈ Set.range R,X w=1:=by
     rintro w ⟨j,rfl⟩
     rw [hc,h]; exact pow_zero _
   let v : Grp R →* G:=QuotientGroup.lift _ X (Subgroup.normalClosure_le_normal h2)
   have hv : Function.Surjective v:=by
     intro a
     obtain ⟨w,rfl⟩:=hX a
     exact ⟨PresentedGroup.mk _ w,rfl⟩
   exact zcb v hv
 let t : Twist r:=⟨c,h6⟩
 have hw : X (R (jM t))=u:=by rw [hc,show (c (jM t)).val=1 from WX t,pow_one]
 let Y:=X.comp (xe (R (jM t)))
 have hy : Y.comp (FreeGroup.map some)=X:=FreeGroup.ext_hom _ _ (fun i=>by simp [Y,X,xe])
 have h4 : Y (FreeGroup.of none)=u:=by simpa [Y,xe] using hw
 have h2 (j : Unit ⊕ (Fin d ⊕ Fin r)) : Y (xR R c j)=1:=by
   rcases j with _ | (i | j)
   · simpa only [xR,map_pow,h4,←ho] using pow_orderOf_eq_one u
   · rw [xR,map_commutatorElement,h4,commutatorElement_eq_one_iff_mul_comm]
     exact (Subgroup.mem_center_iff.mp hz _).symm
   · have hY : Y (FreeGroup.map some (R j))=X (R j):=DFunLike.congr_fun hy (R j)
     rw [xR,map_mul,map_inv,map_pow,h4,hY,hc,mul_inv_cancel]
 have h5 : ∀ w ∈ Set.range (x5 R t),X w=1:=by
   rintro _ ⟨j,rfl⟩
   exact h2 _
 let v : Grp (x5 R t) →* G:=QuotientGroup.lift _ X (Subgroup.normalClosure_le_normal h5)
 refine ⟨t,v,?_⟩
 intro a
 obtain ⟨w,rfl⟩:=hX a
 exact ⟨PresentedGroup.mk _ w,rfl⟩
lemma Yp (R : Fin r → FreeGroup (Fin d)) [Finite (Grp R)] (g : Grp R →* H)
   (hg : Function.Surjective g) (hcard : Nat.card (Grp R) < Nat.card G)
   (q : G →* H) (hq : Function.Surjective q) (hΦ : q.ker ≤ frattini G)
   (u : G) (ho : orderOf u=2) (hz : u ∈ Subgroup.center G) (hker : q.ker=Subgroup.zpowers u) :
   ∃ c : Twist r,∃ v : Grp (x5 R c) →* G,Function.Surjective v :=
 jN R g hg (fun v hv=>hcard.not_ge (Nat.card_le_card_of_surjective v hv))
   q hq hΦ u ho hz hker
end zh.zn
end
section
namespace zh.zn
open CategoryTheory
def y2 (d r : ℕ) : ℕ → ℕ
 | 0=>r
 | j+1=>y2 d r j+d
def q3 (d r : ℕ) : ℕ → Type
 | 0=>Unit
 | j+1=>q3 d r j × Twist (y2 d r j)
lemma zaC (d r j : ℕ) : y2 d r j=r+j*d:=by
 induction j with
 | zero=>simp [y2]
 | succ j ih=>simp [y2,ih,Nat.succ_mul,Nat.add_assoc]
noncomputable def run {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) :
   {j : ℕ} → q3 d r j → Fin (y2 d r j) → FreeGroup (Fin d)
 | 0,_=>R
 | _+1,c=>x5 (run R c.1) c.2
lemma Q2 {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) [Finite (Grp R)]
   (j : ℕ) (c : q3 d r j) : Finite (Grp (run R c)):=by
 induction j with
 | zero=>exact inferInstanceAs (Finite (Grp R))
 | succ j ih =>
   let _:=ih c.1
   exact WF (run R c.1) c.2
lemma W8 {d r : ℕ} (R : Fin r → FreeGroup (Fin d)) [Finite (Grp R)]
   (j : ℕ) (c : q3 d r j) : Nat.card (Grp (run R c)) ≤ Nat.card (Grp R)*2^j:=by
 induction j with
 | zero=>rw [pow_zero,Nat.mul_one]; exact Nat.le_refl _
 | succ j ih =>
   let _:=Q2 R j c.1
   exact (zaf (run R c.1) c.2).trans ((Nat.mul_le_mul_right 2 (ih c.1)).trans (by rw [pow_succ,Nat.mul_assoc]))
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
omit [Finite Q] in
lemma Ko (R : Fin r → FreeGroup (Fin d)) [Finite (Grp R)] (hR : Nat.card (Grp R)=2^m)
   (q0 : Grp R →* Q) (hq0 : Function.Surjective q0) (hQ : Nat.card Q=2^m)
   (j : ℕ) (hG : Nat.card G=2^(m+j)) (f : G →* Q) (hf : Function.Surjective f)
   (hΦ : f.ker ≤ frattini G) :
   ∃ c : q3 d r j,∃ v : Grp (run R c) →* G,Function.Surjective v:=by
 induction j generalizing G with
 | zero =>
   let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans hQ.symm⟩)
   exact ⟨(),e.symm.toMonoidHom.comp q0,e.symm.surjective.comp hq0⟩
 | succ j ih =>
   have h0:=qy Nat.prime_two hG hQ f hf
   obtain ⟨u,hu,hz,ho⟩:=qN Nat.prime_two (IsPGroup.of_card hG) f.ker
     (h0 ▸ dvd_pow_self 2 (Nat.succ_ne_zero j))
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=z5 u hz
   let π := QuotientGroup.mk' N
   have hπ := QS_ N
   have hN : N ≤ f.ker:=Subgroup.zpowers_le.mpr hu
   let F:=QuotientGroup.lift N f hN
   have Yr : Function.Surjective F:=fun x=>by
     obtain ⟨a,rfl⟩:=hf x
     exact ⟨π a,rfl⟩
   have h2 : F.ker ≤ frattini (G ⧸ N):=by
     intro w hw
     obtain ⟨a,rfl⟩:=hπ w
     exact (frattini_le_comap_frattini_of_surjective hπ) (hΦ (show a∈f.ker from hw))
   have h1:=qV (by decide : 0 < 2) ho (k:=m+j) hG
   obtain ⟨c,g,hg⟩:=ih h1 F Yr h2
   let _:=Q2 R j c
   have hc : Nat.card (Grp (run R c)) < Nat.card G:=by
     have h:=W8 R j c
     rw [hR,←pow_add] at h
     rw [hG]
     exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
   have hk : π.ker ≤ frattini G:=(QuotientGroup.ker_mk' N).le.trans (hN.trans hΦ)
   obtain ⟨t,w,hw⟩:=Yp (run R c) g hg hc π hπ hk u ho hz (QuotientGroup.ker_mk' N)
   exact ⟨(c,t),w,hw⟩
end zh.zn
end
section
namespace zj
abbrev Bit:=ZMod 2
abbrev V (s : ℕ):=Fin s → Bit
abbrev W (q s : ℕ):=V q × V s
abbrev JV (n : ℕ):=(i : Fin n) × Fin i.val
abbrev Old (q n : ℕ):=JV q ⊕ (Fin q × Fin n)
abbrev jP (q n s : ℕ):=(Old q n → W q s) × (JV n → W q s)
abbrev zbK (q n s : ℕ):=(Old q n → W q s) × (JV n → V s)
variable {q n s : ℕ}
def zac (a : jP q n s) : zbK q n s:=(a.1,fun ij=>(a.2 ij).2)
def zbc (a : jP q n s) (c : Fin q) (i : Fin n) : W q s:=a.1 (.inr (c,i))
def low (ij : JV n) : Fin n:=⟨ij.2.val,lt_trans ij.2.isLt ij.1.isLt⟩
def compatible (core : W q s →+ V q) (outside : Fin n → W q s →+ Bit)
   (a : jP q n s) : Prop :=
 ∀ ij : JV n,∀ c : Fin q,core (a.2 ij) c =
   outside ij.1 (zbc a c (low ij)) - outside (low ij) (zbc a c ij.1)
lemma Ja (core : W q s →+ V q)
   (h : Function.Injective (fun v : V q=>core (v,0)))
   {u v : W q s} (hs : u.2=v.2) (hc : core u=core v) : u=v:=by
 apply Prod.ext _ hs
 apply h
 have hu : u=(u.1,0)+(0,u.2):=by simp
 have hv : v=(v.1,0)+(0,v.2):=by simp
 calc
   core (u.1,0)=core u - core (0,u.2):=by conv=>rhs; rw [hu,map_add]; simp
   _=core v - core (0,v.2):=by rw [hc,hs]
   _=core (v.1,0):=by conv=>lhs; rw [hv,map_add]; simp
lemma zbW (core : W q s →+ V q) (outside : Fin n → W q s →+ Bit)
   (h : Function.Injective (fun v : V q=>core (v,0)))
   {a b : jP q n s} (ha : compatible core outside a) (hb : compatible core outside b)
   (e : zac a=zac b) : a=b:=by
 have h1 : a.1=b.1:=CA_ (fun w : zbK q n s=>w.1) e
 have h0 : ∀ ij,(a.2 ij).2=(b.2 ij).2:=CF_ (CA_ (fun w : zbK q n s=>w.2) e)
 apply Prod.ext h1
 funext ij
 apply Ja core h (h0 ij)
 funext c
 rw [ha ij c,hb ij c]
 simp only [zbc,h1]
lemma zah (q n s : ℕ) :
   Nat.card (zbK q n s)*2^(q*(n*(n-1)/2))=Nat.card (jP q n s):=by
 change Nat.card ((Old q n → W q s) × (JV n → V s))*_ =
   Nat.card ((Old q n → W q s) × (JV n → W q s))
 rw [Nat.card_prod,Nat.card_prod,Nat.mul_assoc]
 apply CA_ (Nat.card (Old q n → W q s) * ·)
 simp only [W,V,Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_zmod,
   ← pow_add,← pow_mul,ze.vw.xC n]
 congr 1
 ring
lemma Xb (core : W q s →+ V q) (outside : Fin n → W q s →+ Bit)
   (h : Function.Injective (fun v : V q=>core (v,0))) :
   Nat.card {a : jP q n s // compatible core outside a}*2^(q*(n*(n-1)/2))
     ≤ Nat.card (jP q n s):=by
 have he : Function.Injective (fun a : {a : jP q n s // compatible core outside a}=>zac a.val) :=
   fun a b hab=>SE_ (zbW core outside h a.property b.property hab)
 simpa only [zah] using Nat.mul_le_mul_right (2^(q*(n*(n-1)/2))) (Nat.card_le_card_of_injective _ he)
end zj
end
section
namespace zj
open scoped commutatorElement
variable {G : Type*} [Group G]
def j8 (G : Type*) [Group G] : Prop :=
 ∀ a b c : G,⁅⁅a,b⁆,c⁆ ∈ Subgroup.center G
lemma wE (a : G) {v : G} (hv : v ∈ Subgroup.center G) : a*v*a⁻¹=v:=by
 rw [Subgroup.mem_center_iff.mp hv a,mul_inv_cancel_right]
lemma Zx {v : G} (hv : v ∈ Subgroup.center G) (b c : G) :
   ⁅v*b,c⁆ = ⁅b,c⁆ := by
 have h0 := (Subgroup.mem_center_iff.mp hv ⁅b,c⁆).symm
 have h1 : Commute v c:=(Subgroup.mem_center_iff.mp hv c).symm
 rw [commutatorElement_mul_left_eq_conj_mul,h0,mul_inv_cancel_right,h1.commutator_eq,mul_one]
lemma kB (H : j8 G) (a b c : G) :
   ⁅⁅a⁻¹,b⁆,c⁆ = ⁅⁅b,a⁆,c⁆ := by
 have h : ⁅a⁻¹,⁅b,a⁆⁆ ∈ Subgroup.center G:=by
   rw [← commutatorElement_inv]
   exact (Subgroup.center G).inv_mem (H b a a⁻¹)
 have he : a⁻¹*⁅b,a⁆*a = ⁅a⁻¹,⁅b,a⁆⁆ * ⁅b,a⁆ := by
   rw [commutatorElement_def (a⁻¹) ⁅b,a⁆]
   group
 rw [commutatorElement_inv_left,he,Zx h]
lemma WL (H : j8 G) (x y z : G) :
   ⁅⁅x,y⁆,z⁆ * ⁅⁅z,x⁆,y⁆ * ⁅⁅y,z⁆,x⁆ = 1:=by
 have h:=conj_commutatorElement_left_commutatorElement_mul y x z
 rw [kB H y x z,kB H z y x,kB H x z y] at h
 have hg : y*⁅⁅x,y⁆,z⁆*y⁻¹ * (z*⁅⁅y,z⁆,x⁆*z⁻¹)*(x*⁅⁅z,x⁆,y⁆*x⁻¹)=1:=by
   simpa only [mul_assoc] using h
 rw [wE y (H x y z),wE z (H y z x),wE x (H z x y)] at hg
 have hc:=Subgroup.mem_center_iff.mp (H y z x) ⁅⁅z,x⁆,y⁆
 simpa only [mul_assoc,hc] using hg
lemma Ye (H : j8 G) (a b c : G) :
   ⁅⁅b,a⁆,c⁆ = ⁅⁅a,b⁆,c⁆⁻¹ := by
 rw [← commutatorElement_inv a b,commutatorElement_inv_left]
 rw [← commutatorElement_inv ⁅a,b⁆ c]
 have h:=(Subgroup.center G).inv_mem (H a b c)
 simpa using wE (⁅a,b⁆⁻¹) h
lemma wA (H : j8 G) (x y z : G) :
   ⁅⁅y,z⁆,x⁆ = ⁅⁅x,z⁆,y⁆ * ⁅⁅x,y⁆,z⁆⁻¹ := by
 have hc:=WL H x y z
 rw [Ye H x z y] at hc
 exact (eq_inv_of_mul_eq_one_right hc).trans (by simp)
end zj
end
section
namespace zj
open scoped commutatorElement
variable {G : Type*} [Group G]
lemma q7 {K : Type*} [Group K] (f : G →* K) (hf : Function.Surjective f) (n : ℕ) :
   ((⊤ : Subgroup G).lowerCentralSeries n).map f=(⊤ : Subgroup K).lowerCentralSeries n:=by
 rw [Subgroup.map_lowerCentralSeries,← MonoidHom.range_eq_map,MonoidHom.range_eq_top_of_surjective f hf]
end zj
end
section
namespace zj
open scoped commutatorElement
variable {G : Type*} [Group G]
abbrev zy (G : Type*) [Group G]:=(⊤ : Subgroup G).lowerCentralSeries 1
def zl (x y : G) : zy G :=
 ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
end zj
end
section
namespace yr
open scoped commutatorElement
lemma XO {E : Type*} [Group E] (x y : E)
   (hx : x*x ∈ Subgroup.center E) (hc : ⁅x,y⁆ ∈ Subgroup.center E) :
   ⁅x,y⁆ * ⁅x,y⁆=1:=by
 have h : ⁅x*x,y⁆=1:=commutatorElement_eq_one_iff_mul_comm.mpr
   (Subgroup.mem_center_iff.mp hx y).symm
 rw [commutatorElement_mul_left_eq_conj_mul,Subgroup.mem_center_iff.mp hc x,
   mul_inv_cancel_right] at h
 exact h
lemma Q6 {E : Type*} [Group E]
   (hcomm : commutator E ≤ Subgroup.center E) (hsq : ∀ x : E,x*x ∈ Subgroup.center E) :
   ∀ w ∈ commutator E,w*w=1:=by
 let z : Subgroup E:={
   carrier:={w | w ∈ Subgroup.center E ∧ w*w=1}
   one_mem' := ⟨Subgroup.one_mem _,one_mul _⟩
   mul_mem' := by
     rintro u v ⟨hu,hus⟩ ⟨hv,hvs⟩
     refine ⟨Subgroup.mul_mem _ hu hv,?_⟩
     change (u*v)*(u*v)=1
     calc (u*v)*(u*v)=(u*u)*(v*v):=by
            calc (u*v)*(u*v)=u*(v*u)*v:=by group
                 _=u*(u*v)*v:=by rw [Subgroup.mem_center_iff.mp hu v]
                 _=_:=by group
          _=1:=by rw [hus,hvs,one_mul]
   inv_mem' := by
     rintro w ⟨hw,hs⟩
     exact ⟨Subgroup.inv_mem _ hw,by change w⁻¹*w⁻¹=1; rw [←mul_inv_rev,hs,inv_one]⟩ }
 have hz : commutator E ≤ z:=by
   rw [commutator_eq_closure]
   apply (Subgroup.closure_le _).mpr
   intro _ hg
   obtain ⟨u,v,rfl⟩:=mem_commutatorSet_iff.mp hg
   have hc : ⁅u,v⁆ ∈ Subgroup.center E:=hcomm
     (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
   exact ⟨hc,XO u v (hsq u) hc⟩
 intro w hw
 exact (hz hw).2
end yr
end
section
namespace zj
open scoped commutatorElement
abbrev zX:=Multiplicative Bit
noncomputable def Wu {X Y Z : Type*} [Group X] [Group Y] [Group Z]
   (f : X →* Y) (hf : Function.Surjective f) (g : X →* Z) (hk : f.ker ≤ g.ker) : Y →* Z :=
 f.liftOfSurjective hf ⟨g,hk⟩
lemma QW {X Y Z : Type*} [Group X] [Group Y] [Group Z]
   (f : X →* Y) (hf : Function.Surjective f) (g : X →* Z) (hk : f.ker ≤ g.ker) (x : X) :
   Wu f hf g hk (f x)=g x:=by
 have h:=(f.liftOfSurjective hf).left_inv (⟨g,hk⟩ : {g : X →* Z // f.ker ≤ g.ker})
 exact CA_ (fun u : {g : X →* Z // f.ker ≤ g.ker}=>u.val x) h
lemma y1 {U V Q R B : Type*} [Group U] [Group V] [Group Q] [Group R] [CommGroup B]
   (f : U →* Q) (hf : Function.Surjective f) (g : V →* R) (hg : Function.Surjective g)
   (a : U →* (V →* B)) (hk₁ : f.ker ≤ a.ker) (hk₂ : ∀u,g.ker ≤ (a u).ker) :
   ∃ t : Q →* (R →* B),∀u v,t (f u) (g v)=a u v:=by
 let h0 (u : U):=Wu g hg (a u) (hk₂ u)
 have he (u : U) (v : V) : h0 u (g v)=a u v:=QW ..
 let t : U →* (R →* B):={
   toFun:=h0
   map_one' := by
     apply MonoidHom.ext
     intro r
     obtain ⟨v,rfl⟩:=hg r
     rw [he,a.map_one]; rfl
   map_mul' u w:=by
     apply MonoidHom.ext
     intro r
     obtain ⟨v,rfl⟩:=hg r
     change h0 (u*w) (g v)=h0 u (g v)*h0 w (g v)
     rw [he,he,he,a.map_mul]; rfl }
 have hk : f.ker ≤ t.ker:=by
   intro u hu
   apply MonoidHom.ext
   intro r
   obtain ⟨v,rfl⟩:=hg r
   change h0 u (g v)=1
   rw [he,show a u=1 from hk₁ hu]; rfl
 refine ⟨Wu f hf t hk,fun u v => ?_⟩
 rw [QW]; exact he u v
variable {E Q : Type*} [Group E] [Group Q]
end zj
end
namespace qD
lemma vn {G : Type*} [Group G] (K : Subgroup G) [hn : K.Normal]
   (hc : Nat.card K=2) : K ≤ Subgroup.center G:=by
 intro x hx
 apply Subgroup.mem_center_iff.mpr
 intro y
 by_cases h : x=1
 · simp [h]
 let a : K:=⟨x,hx⟩
 let b : K:=⟨y*x*y⁻¹,hn.conj_mem _ hx y⟩
 have ha : a ≠ 1:=fun e=>h (CA_ Subtype.val e)
 have hb : b ≠ 1:=by
   intro h'
   have he : y*x*y⁻¹=1:=CA_ Subtype.val h'
   have he' : (y*x*y⁻¹)*y=y:=by rw [he,one_mul]
   exact h (by simpa using he')
 have h0:=(Nat.card_eq_two_iff' (1 : K)).mp hc
 have eq : b=a:=h0.unique hb ha
 have hh : y*x*y⁻¹=x:=CA_ Subtype.val eq
 simpa using congrArg (· * y) hh
end qD

section
namespace zi
open scoped commutatorElement
def K4 {G : Type*} [Group G] {t : ℕ} (y : Fin t → G) (w : List (Fin t)):=(w.map y).prod
end zi
end
section
namespace zi
open scoped commutatorElement
abbrev ko (d : ℕ):=Multiplicative (Fin d → ZMod 2)
def bit {d : ℕ} (i : Fin d) : ko d:=Multiplicative.ofAdd (Pi.single i 1)
lemma zbd {G H : Type*} [Group G] [Group H] {t : ℕ}
   (f : G →* H) (y : Fin t → G) (l : List (Fin t)) :
   f (K4 y l)=K4 (fun i=>f (y i)) l:=by
 induction l with
 | nil=>exact f.map_one
 | cons i l h=>exact (f.map_mul ..).trans (CA_ _ h)
lemma J7 {G : Type*} [Group G] {t : ℕ}
   (S : Subgroup G) (y : Fin t → G) (hy : ∀ i,y i ∈ S) (l : List (Fin t)) : K4 y l ∈ S:=by
 induction l with
 | nil=>exact S.one_mem
 | cons i l h=>exact S.mul_mem (hy i) h
lemma Ql (d : ℕ) (w : ko d) : ∃ l,K4 bit l=w:=by
 change ∃ l,K4 bit l=Multiplicative.ofAdd w.toAdd
 induction w.toAdd using Pi.single_induction with
 | zero=>exact ⟨[],rfl⟩
 | add x y hx hy =>
   obtain ⟨l,hl⟩:=hx
   obtain ⟨r,hr⟩:=hy
   use l++r
   simpa only [K4,List.map_append,List.prod_append,ofAdd_add] using congrArg₂ (·*·) hl hr
 | single i c =>
   rcases (show ∀ c : ZMod 2,c=0 ∨ c=1 by decide) c with rfl|rfl
   · exact ⟨[],by simp [K4]⟩
   · exact ⟨[i],by simp [K4,bit]⟩
end zi
end
section
namespace xI
open CategoryTheory
lemma xk {A B : Type*} [Finite A] [Finite B] (f : A → B)
   (M : ℕ) (h : ∀ b : B,Nat.card {a : A // f a=b} ≤ M) :
   Nat.card A ≤ Nat.card B*M:=by
 classical
 let : Fintype B:=Fintype.ofFinite B
 calc
   Nat.card A = ∑ b : B,Nat.card {a : A // f a=b}:=by
     rw [← Nat.card_sigma]
     exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
   _ ≤ ∑ _b : B,M:=Finset.sum_le_sum (fun b _=>h b)
   _=Nat.card B*M:=by simp [Nat.card_eq_fintype_card]
end xI
end
section
namespace zi
open CategoryTheory ze.zc
lemma zE {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
   (zb G).map f=zb H:=by
 rw [zb,zb,MonoidHom.map_closure]
 congr 1
 ext y
 constructor
 · rintro ⟨_,⟨g,rfl⟩,rfl⟩
   exact ⟨f g,(f.map_mul ..).symm⟩
 · rintro ⟨g,rfl⟩
   obtain ⟨x,rfl⟩:=hf g
   exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
end zi
end
section
namespace zj
open scoped commutatorElement
open ze.zc zh
def zd (G : Type*) [Group G] : Subgroup G :=
 Subgroup.closure (Set.range (fun x : zb G=>x.val*x.val) ∪
   Set.range (fun z : zb G × G => ⁅z.1.val,z.2⁆))
lemma ql {G H : Type*} [Group G] [Group H] (q : G →* H) (hq : Function.Surjective q) :
   (zd G).map q ≤ zd H:=by
 rw [zd,MonoidHom.map_closure,Subgroup.closure_le]
 have h (u : zb G) : q u.val ∈ zb H :=
   (zi.zE q hq).le (show q u.val ∈ (zb G).map q from ⟨_,u.property,rfl⟩)
 rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
 · rw [map_mul]
   exact Subgroup.subset_closure (.inl ⟨⟨q u.val,h u⟩,rfl⟩)
 · rw [map_commutatorElement]
   exact Subgroup.subset_closure (.inr ⟨(⟨q u.val,h u⟩,q x),rfl⟩)
instance {G : Type*} [Group G] : (zd G).Characteristic :=
 Subgroup.characteristic_iff_map_le.mpr fun e=>ql e.toMonoidHom e.surjective
lemma k7 {G : Type*} [Group G] [Finite G] {m : ℕ} (hG : Nat.card G=2^m)
   (hc : frattini G ≤ Subgroup.center G) (hs : ∀u:frattini G,u*u=1) : zd G=⊥ := by
 apply eq_bot_iff.mpr
 rw [zd,Subgroup.closure_le]
 have hΦ := zA hG
 rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
 · let w : frattini G:=⟨v.val,hΦ.ge v.property⟩
   exact Subgroup.mem_bot.mpr (CA_ Subtype.val (hs w))
 · exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
     (Subgroup.mem_center_iff.mp (hc (hΦ.ge v.property)) x).symm)
variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {m : ℕ}
omit [Finite Q] in
lemma vi (hQ : Nat.card Q=2^m) (j : ℕ) (hG : Nat.card G=2^(m+(j+1)))
   (f : G →* Q) (hf : Function.Surjective f) :
   ∃ (Y : FG_) (q : G →* Y) (k : Y →* Q),Function.Surjective q ∧
     Function.Surjective k ∧ k.comp q=f ∧ Nat.card Y=2^(m+1):=by
 induction j generalizing G with
 | zero=>exact ⟨FiniteGrp.of G,MonoidHom.id G,f,Function.surjective_id,hf,rfl,hG⟩
 | succ j ih =>
   have h0:=qy Nat.prime_two hG hQ f hf
   obtain ⟨u,hu,hz,ho⟩:=qN Nat.prime_two (IsPGroup.of_card hG) f.ker
     (h0 ▸ dvd_pow_self 2 (Nat.succ_ne_zero _))
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=z5 u hz
   let π := QuotientGroup.mk' N
   let F:=QuotientGroup.lift N f (Subgroup.zpowers_le.mpr hu)
   have Yr : Function.Surjective F:=fun y=>by
     obtain ⟨x,rfl⟩:=hf y
     exact ⟨π x,rfl⟩
   obtain ⟨Y,q,k,hq,hk,he,hY⟩:=ih (qV (by decide : 0 < 2) ho (k:=m+(j+1)) hG) F Yr
   exact ⟨Y,q.comp π,k,hq.comp (QS_ N),hk,
     by rw [←MonoidHom.comp_assoc,he];rfl,hY⟩
omit [Finite G] [Finite Q] in
lemma X2 {Y : Type*} [Group Y] (q : G →* Y) (hq : Function.Surjective q)
   (k : Y →* Q) (f : G →* Q) (he : k.comp q=f) : k.ker ≤ f.ker.map q:=by
 intro y hy
 obtain ⟨x,rfl⟩:=hq y
 exact ⟨x,he ▸ hy,rfl⟩
end zj
end
section
namespace zh.zn
open zj (zX vi)
variable {F Q : Type} [Group F] [Group Q]
def zT (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
 ⟨g*r.val*g⁻¹,(inferInstance : π.ker.Normal).conj_mem _ r.property _⟩
def zs (π : F →* Q) : Subgroup (π.ker →* zX) where
 carrier:={chi | ∀g r,chi (zT π g r)=chi r}
 one_mem' := fun _ _=>rfl
 mul_mem' := by intro a b ha hb g r; change a _*b _=a r*b r; rw [ha g r,hb g r]
 inv_mem' := by intro a ha g r; change (a _)⁻¹ = (a r)⁻¹; rw [ha g r]
instance {π : F →* Q} [Group.FG F] [Finite Q] : Finite (zs π):=by
 have hf : Group.FG π.ker:=inferInstance
 obtain ⟨ι,_,f,hf⟩:=Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hf
 let C (a : zs π) (i : ι) : zX:=a.val (f (FreeGroup.of i))
 apply Finite.of_injective C
 intro a b he
 apply SE_
 have h : a.val.comp f=b.val.comp f:=FreeGroup.ext_hom _ _ (fun i=>CF_ he i)
 apply MonoidHom.ext
 intro r
 obtain ⟨v,rfl⟩:=hf r
 exact DFunLike.congr_fun h v
instance (π : F →* Q) : Module (ZMod 2) (Additive (zs π)) :=
 AddCommGroup.zmodModule (fun x=>by
   rw [two_nsmul]
   apply SE_
   apply MonoidHom.ext
   intro r
   change x.toMul.val r*x.toMul.val r=1
   exact (show ∀v : zX,v*v=1 by decide) _)
def kP (π : F →* Q) (r : π.ker) : Additive (zs π) →ₗ[ZMod 2] ZMod 2 :=
 (show Additive (zs π) →+ ZMod 2 from
   { toFun:=fun a=>(a.toMul.val r).toAdd
     map_zero' := rfl
     map_add' := fun _ _=>rfl }).toZModLinearMap 2
lemma wH (π : F →* Q) (a : Additive (zs π)) (h : ∀r,kP π r a=0) : a=0:=by
 change a.toMul=1
 apply SE_
 apply MonoidHom.ext
 intro r
 exact (show (a.toMul.val r).toAdd=0 from h r)
end zh.zn
end
section
namespace zh.zn
open zj (zX)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
noncomputable def j4 (π : FreeGroup (Fin d) →* Q) :=
 Module.finrank (ZMod 2) (Additive (zs π))
end zh.zn
end
section
namespace zh.zn
variable {d : ℕ} {Q : Type} [Group Q] [Finite Q]
abbrev Z6 (π : FreeGroup (Fin d) →* Q):=Module.Dual (ZMod 2) (Additive (zs π))
def vW (π : FreeGroup (Fin d) →* Q) : π.ker →* Multiplicative (Z6 π) where
 toFun r := .ofAdd (kP π r)
 map_one' := by
   apply Multiplicative.ofAdd.injective
   apply LinearMap.ext
   intro a
   exact CA_ Multiplicative.toAdd (a.toMul.val.map_one)
 map_mul' r s:=by
   apply Multiplicative.ofAdd.injective
   apply LinearMap.ext
   intro a
   exact CA_ Multiplicative.toAdd (a.toMul.val.map_mul r s)
lemma zaY (π : FreeGroup (Fin d) →* Q) : Function.Surjective (vW π):=by
 let W : Submodule (ZMod 2) (Z6 π):={
   carrier:=Set.range (kP π)
   zero_mem' := ⟨1,CA_ Multiplicative.toAdd (vW π).map_one⟩
   add_mem' := by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩;exact ⟨r*s,CA_ Multiplicative.toAdd ((vW π).map_mul r s)⟩
   smul_mem' := by
     rintro k _ ⟨r,rfl⟩
     rcases (show ∀k:ZMod 2,k=0 ∨ k=1 by decide) k with rfl|rfl
     · rw [zero_smul];exact ⟨1,congrArg Multiplicative.toAdd (vW π).map_one⟩
     · rw [one_smul];exact ⟨r,rfl⟩ }
 have hz : W.dualCoannihilator=⊥ := by
   apply le_bot_iff.mp
   intro a ha
   apply wH π
   intro r
   exact (Submodule.mem_dualCoannihilator a).mp ha _ (show kP π r∈W from ⟨r,rfl⟩)
 have h0 : W=⊤ := by
   apply Submodule.eq_top_of_finrank_eq
   have h:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
   rw [hz] at h
   simpa using h
 intro b
 have hb : b.toAdd ∈ W:=h0.ge Submodule.mem_top
 obtain ⟨r,hr⟩:=hb
 exact ⟨r,CA_ Multiplicative.ofAdd hr⟩
def z7 (π : FreeGroup (Fin d) →* Q):=(vW π).ker.map π.ker.subtype
instance (π : FreeGroup (Fin d) →* Q) : (z7 π).Normal where
 conj_mem:=by
   rintro _ ⟨w,hw,rfl⟩ g
   refine ⟨zT π g w,?_,rfl⟩
   change Multiplicative.ofAdd (kP π (zT π g w))=1
   apply Multiplicative.ofAdd.injective
   apply LinearMap.ext
   intro a
   have h:=CA_ (fun v : Multiplicative (Z6 π)=>v.toAdd a)
     (show vW π w=1 from hw)
   exact (CA_ Multiplicative.toAdd (a.toMul.property g w)).trans h
abbrev xM (π : FreeGroup (Fin d) →*Q):=FreeGroup (Fin d) ⧸ z7 π
def xh (π : FreeGroup (Fin d) →*Q) : xM π →*Q :=
 QuotientGroup.lift _ π (fun _ ⟨w,_,eq⟩=>eq ▸ w.property)
omit [Finite Q] in
lemma Kc (π : FreeGroup (Fin d) →*Q) (hπ : Function.Surjective π) :
   Function.Surjective (xh π):=fun z=>by
 obtain ⟨x,rfl⟩:=hπ z
 exact ⟨QuotientGroup.mk' _ x,rfl⟩
lemma v8 (π : FreeGroup (Fin d) →*Q) (hπ : Function.Surjective π) :
   Nat.card (xM π)=2^(j4 π)*Nat.card Q:=by
 change Nat.card (FreeGroup (Fin d) ⧸ z7 π)=_
 rw [←Subgroup.index_eq_card,z7,Subgroup.index_map_subtype,Subgroup.index_ker,Subgroup.index_ker,
   MonoidHom.range_eq_top.mpr (zaY π),MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,Subgroup.card_top]
 congr 1
 change Nat.card (Z6 π)=_
 let _ : Finite (Z6 π):=Finite.of_injective (fun f : Z6 π => (f : _ → ZMod 2)) DFunLike.coe_injective
 let _:=Fintype.ofFinite (Z6 π)
 have h:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Z6 π)
 rw [←Nat.card_eq_fintype_card,ZMod.card] at h
 simpa only [Z6,Subspace.dual_finrank_eq,j4] using h
omit [Finite Q] in
lemma j3 (π : FreeGroup (Fin d) →*Q) : (xh π).ker ≤ Subgroup.center (xM π):=by
 intro z hz
 obtain ⟨u,rfl⟩:=QS_ (z7 π) z
 let w : π.ker:=⟨u,hz⟩
 apply Subgroup.mem_center_iff.mpr
 intro a
 obtain ⟨v,rfl⟩:=QS_ (z7 π) a
 apply commutatorElement_eq_one_iff_mul_comm.mp
 rw [←map_commutatorElement]
 apply (QuotientGroup.eq_one_iff _).mpr
 let g:=zT π v w*w⁻¹
 refine ⟨g,?_,rfl⟩
 change vW π g=1
 have h : vW π (zT π v w)=vW π w:=by
   apply Multiplicative.ofAdd.injective
   apply LinearMap.ext
   intro b
   exact CA_ Multiplicative.toAdd (b.toMul.property v w)
 rw [show g=zT π v w*w⁻¹ from rfl,map_mul,map_inv,h,mul_inv_cancel]
omit [Finite Q] in
lemma yH (π : FreeGroup (Fin d) →*Q) (v : (xh π).ker) : v*v=1:=by
 apply SE_
 obtain ⟨u,hu⟩:=QS_ (z7 π) v.val
 have hz : π u=1:=by change xh π (QuotientGroup.mk' (z7 π) u)=1;rw [hu];exact v.property
 change v.val*v.val=1
 rw [←hu,←map_mul]
 apply (QuotientGroup.eq_one_iff _).mpr
 let w : π.ker:=⟨u,hz⟩
 refine ⟨w*w,?_,rfl⟩
 change vW π (w*w)=1
 rw [map_mul]
 apply Multiplicative.ofAdd.injective
 apply LinearMap.ext
 intro a
 exact (show ∀x : ZMod 2,x+x=0 by decide) (kP π w a)
end zh.zn
end
section
namespace zh.zn
open zj ze.zc
open scoped commutatorElement
variable {d : ℕ} {Q : Type} [Group Q]
noncomputable def xq (π : FreeGroup (Fin d) →* Q):=Nat.log 2 (Nat.card (zd (xM π)))
lemma qw (U : Type*) [Group U] : zy U ≤ zb U:=by
 apply Subgroup.commutator_le.mpr
 intro x _ y _
 have sq (z : U) : z*z∈zb U:=Subgroup.subset_closure ⟨z,rfl⟩
 have he : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹):=by rw [commutatorElement_def];group
 rw [he]
 exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (sq x) (sq (x⁻¹*y))) (sq y⁻¹)
lemma qJ (U : Type*) [Group U] :
   let Y:=U ⧸ zd U
   zb Y ≤ Subgroup.center Y ∧ ∀v:zb Y,v*v=1:=by
 dsimp only
 let π := QuotientGroup.mk' (zd U)
 have hπ := QS_ (zd U)
 have h0 (v : zb (U ⧸ zd U)) : ∃u:zb U,π u.val=v.val:=by
   have h : v.val ∈ (zb U).map π := (zi.zE π hπ).ge v.property
   obtain ⟨y,hy,he⟩:=h
   exact ⟨⟨y,hy⟩,he⟩
 constructor
 · intro v hv
   obtain ⟨u,hu⟩:=h0 ⟨v,hv⟩
   apply Subgroup.mem_center_iff.mpr
   intro y
   obtain ⟨w,rfl⟩:=hπ y
   change π w*v=v * π w
   rw [←show π u.val=v from hu]
   apply Eq.symm
   apply commutatorElement_eq_one_iff_mul_comm.mp
   rw [←map_commutatorElement]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inr ⟨(u,w),rfl⟩))
 · intro v
   obtain ⟨u,hu⟩:=h0 v
   apply SE_
   change v.val*v.val=1
   rw [←hu,←map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inl ⟨u,rfl⟩))
lemma yw [Finite Q] {m : ℕ} (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) : Nat.card (zd (xM π))=2^(xq π):=by
 have hc:=v8 π hπ
 rw [hQ,←pow_add] at hc
 let _ : Finite (xM π):=Nat.finite_of_card_ne_zero (hc ▸ Nat.ne_of_gt (Nat.two_pow_pos _))
 obtain ⟨j,hj⟩:=((IsPGroup.of_card hc).to_subgroup (zd (xM π))).exists_card_eq
 rw [xq,hj,Nat.log_pow (by decide : 1 < 2)]
end zh.zn
end
section
namespace zh.zn
open zj ze.zc
open scoped commutatorElement
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma qx {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
   (zd G).map f=zd H:=by
 apply le_antisymm (ql f hf)
 have h0 (w : zb H) : ∃u:zb G,f u.val=w.val:=by
   obtain ⟨x,hx,e⟩:=(zi.zE f hf).ge w.property
   exact ⟨⟨x,hx⟩,e⟩
 apply (Subgroup.closure_le _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · obtain ⟨w,hw⟩:=h0 u
   exact ⟨w.val*w.val,Subgroup.subset_closure (.inl ⟨w,rfl⟩),by rw [map_mul,hw]⟩
 · obtain ⟨v,rfl⟩:=hf x
   obtain ⟨w,hw⟩:=h0 u
   exact ⟨⁅w.val,v⁆,Subgroup.subset_closure (.inr ⟨(w,v),rfl⟩),by rw [map_commutatorElement,hw]⟩
lemma qj (Y : Type*) [Group Y] : zd Y ≤ zb Y:=by
 apply (Subgroup.closure_le _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · exact (zb Y).mul_mem u.property u.property
 · exact qw Y (zl u.val x).property
omit [Finite Q] in
lemma Z8 (π : FreeGroup (Fin d) →* Q)
   {Y : Type} [Group Y] (k : Y →* Q) (hker : Nat.card k.ker=2)
   (hc : k.ker ≤ Subgroup.center Y) (F : FreeGroup (Fin d) →* Y) (he : k.comp F=π) :
   ∃ h : xM π →* Y,h.comp (QuotientGroup.mk' (z7 π))=F:=by
 have h0 (r : π.ker) : F r.val∈k.ker:=he ▸ r.property
 let f:=(F.comp π.ker.subtype).codRestrict k.ker h0
 let b : k.ker ≃* zX:=mulEquivOfPrimeCardEq hker (Nat.card_zmod 2)
 let a:=b.toMonoidHom.comp f
 have h2 (g : FreeGroup (Fin d)) (r : π.ker) : a (zT π g r)=a r:=by
   apply CA_ b
   apply SE_
   change F (g*r.val*g⁻¹)=F r.val
   rw [map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (hc (h0 r)) (F g),mul_inv_cancel_right]
 let c : zs π := ⟨a,h2⟩
 have hN : z7 π ≤ F.ker:=by
   rintro _ ⟨r,hr,rfl⟩
   have h:=CA_ (fun v : Multiplicative (Z6 π)=>v.toAdd (Additive.ofMul c)) (show vW π r=1 from hr)
   have h1 : b (f r)=b 1:=(show a r=1 from h).trans b.map_one.symm
   exact CA_ Subtype.val (b.injective h1)
 exact ⟨QuotientGroup.lift _ F hN,rfl⟩
lemma kN (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (hν : xq π=0)
   {G : Type} [Group G] [Finite G] (j : ℕ) (hG : Nat.card G=2^(m+(j+1)))
   (f : G →* Q) (hf : Function.Surjective f) (hk : f.ker ≤ zd G) : False:=by
 have hb : zd (xM π)=⊥ := (zd (xM π)).eq_bot_of_card_eq
   (by rw [yw π hπ hQ,hν,pow_zero])
 obtain ⟨Y,q,k,sq,sk,eq,hY⟩:=vi hQ j hG f hf
 have h0 : Nat.card k.ker=2:=by simpa using qy Nat.prime_two hY hQ k sk
 have h2:=(X2 q sq k f eq).trans ((Subgroup.map_mono (f:=q) hk).trans (ql q sq))
 have hΦ := h2.trans ((qj Y).trans (qp hY))
 choose x hx using fun i : Fin d=>sk (π (FreeGroup.of i))
 let F:=FreeGroup.lift x
 have h1 : k.comp F=π := FreeGroup.ext_hom _ _ (fun i=>by simpa [F] using hx i)
 have hF:=Kx k hΦ F (h1 ▸ hπ)
 obtain ⟨h,hh⟩:=Z8 π k h0 (qD.vn _ h0) F h1
 have sh : Function.Surjective h:=by
   intro a
   obtain ⟨g,rfl⟩:=hF a
   exact ⟨QuotientGroup.mk' _ g,DFunLike.congr_fun hh g⟩
 have he:=qx h sh
 rw [hb,Subgroup.map_bot] at he
 have h3:=le_antisymm (h2.trans he.ge) bot_le
 simp [h3] at h0
end zh.zn
end
section
namespace zf
open CategoryTheory
lemma w6 {E G : Type*} [Group E] [Group G] (F : E →* G) (onto : Function.Surjective F)
   (hc : F.ker ≤ Subgroup.center E) (ho : Nat.card F.ker=2) :
   ∃ x : qf G,∃ e : E ≃* (z0 x).Twist,∀ g,(z0 x).zK (e g)=F g:=by
 obtain ⟨c,i,hi⟩:=wy F onto hc ho
 obtain ⟨x,j,hj⟩:=wj c
 exact ⟨x,i.trans j,fun g=>(hj (i g)).trans (hi g)⟩
end zf
end
namespace zv
def yQ {X : Type*} (ch : ℕ → X → Finset X) : ℕ → ℕ → X → ℕ
 | 0,_,_=>1
 | k+1,i,x => ∑ y ∈ ch i x,yQ ch k (i+1) y
def xQ (U k : ℕ):=100 * ∑ j ∈ Finset.range (min k U),j
lemma Yi (U k : ℕ) : xQ U (k+1)=xQ U k+(if k < U then 100*k else 0):=by
 by_cases hk : k < U
 · simp [xQ,hk,min_eq_left (Nat.succ_le_of_lt hk),min_eq_left hk.le,Finset.sum_range_succ,Nat.mul_add]
 · have h:=Nat.le_of_not_gt hk
   simp [xQ,hk,min_eq_right h,min_eq_right (h.trans (Nat.le_succ k))]
lemma zaP (U k : ℕ) : xQ U k ≤ 50*U*(U+1):=by
 have h0 : (∑ j ∈ Finset.range (min k U),j) ≤ ∑ j ∈ Finset.range U,j :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right ..)) (by simp)
 have hs:=Finset.sum_range_id_mul_two U
 unfold xQ
 have h1:=MLL_ U (show U-1 ≤ U+1 by omega)
 nlinarith only [hs,h0,h1]
lemma za1 {i k t α B A h : ℕ} (ht : i+(k+1)=t) (hc : h ≤ B+A*i) :
   h+min k α*h+(k-α)*(B+A*(t-α)) ≤ min (k+1) α*h+((k+1)-α)*(B+A*(t-α)):=by
 by_cases hl : k < α
 · rw [min_eq_left hl.le,min_eq_left (Nat.succ_le_of_lt hl),Nat.sub_eq_zero_of_le hl.le,
     Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hl)]
   simp [Nat.succ_mul,Nat.add_comm]
 · have hα := Nat.le_of_not_gt hl
   rw [min_eq_right hα,min_eq_right (hα.trans (Nat.le_succ k))]
   have h0 : h ≤ B+A*(t-α):=hc.trans (Nat.add_le_add_left (MLL_ _ (by omega : i ≤ t-α)) _)
   rw [show k+1-α=(k-α)+1 by omega,Nat.add_mul,one_mul]
   omega
lemma K7 {X : Type*} (ch : ℕ → X → Finset X) (height : ℕ → X → ℕ)
   (gain : ℕ → X → X → ℕ) (budget : ℕ → X → ℕ) (t b α B A d U : ℕ)
   (hc : ∀ i < t,∀x,height i x ≤ B+A*i)
   (hb : ∀ i < t,∀x,budget i x ≤ 2^(b+height i x))
   (hg : ∀ i < t,∀x,∀ y ∈ ch i x,height (i+1) y ≤ height i x+gain i x y)
   (hm : ∀ i u,i+(u+1)=t → ∀x,(∑ y ∈ ch i x,2^(min u α*gain i x y)) ≤
     budget i x*((d+3)*2^(if u < U then 100*u else 0))) (root : X) :
   yQ ch t 0 root ≤ (d+3)^t*2^(t*(b+height 0 root)+(t-α)*(B+A*(t-α))+50*U*(U+1)):=by
 let C:=B+A*(t-α)
 have h2 (k i : ℕ) (hi : i+k=t) (x : X) :
     yQ ch k i x ≤ (d+3)^k*2^(k*b+min k α*height i x+(k-α)*C+xQ U k):=by
   induction k generalizing i x with
   | zero=>simp [yQ,xQ]
   | succ k ih =>
     let z:=min k α
     let h:=height i x
     let L:=k*b+z*h+(k-α)*C+xQ U k
     let w:=if k < U then 100*k else 0
     have h0 : i < t:=by omega
     have f (y) (hy : y ∈ ch i x) : yQ ch k (i+1) y ≤
         ((d+3)^k*2^L)*2^(z*gain i x y):=by
       apply (ih (i+1) (by omega) y).trans
       rw [Nat.mul_assoc,←pow_add]
       apply MLL_
       apply PLR_ (by decide)
       have hg' := MLL_ z (hg i h0 x y hy)
       change k*b+z*height (i+1) y+(k-α)*C+xQ U k ≤ _
       dsimp [L,h]
       rw [Nat.mul_add] at hg'
       omega
     have hh:=(hm i k hi x).trans (MLR_ _ (hb i h0 x))
     have h1:=za1 (α:=α) hi (hc i h0 x)
     calc
       _ ≤ ∑ y ∈ ch i x,((d+3)^k*2^L)*2^(z*gain i x y):=Finset.sum_le_sum f
       _=((d+3)^k*2^L)*(∑ y ∈ ch i x,2^(z*gain i x y)):=(Finset.mul_sum ..).symm
       _ ≤ ((d+3)^k*2^L)*(2^(b+h)*((d+3)*2^w)):=MLL_ _ hh
       _=(d+3)^(k+1)*2^(L+(b+h)+w):=by rw [pow_succ (d+3),pow_add,pow_add]; ring
       _ ≤ _:=by
         apply MLL_
         apply PLR_ (by decide)
         dsimp only [L,h,z,w,C]
         rw [Yi,Nat.succ_mul k b]
         omega
 apply (h2 t 0 (by simp) root).trans
 apply MLL_
 apply PLR_ (by decide)
 have hl:=MLR_ (height 0 root) (min_le_left t α)
 have hs:=zaP U t
 dsimp [C]
 rw [Nat.mul_add t b (height 0 root)]
 omega
end zv

section
namespace zv.vO
open CategoryTheory zf zf.zr zf.zx
open zj zh zh.zn
structure xt (Q : Type) [Group Q] (m : ℕ) where
 group : FG_
 xu : group →* Q
 onto : Function.Surjective xu
 deep : xu.ker ≤ zd group
 depth : ℕ
 size : Nat.card group=2^(m+depth)
 gain : ℕ
 exceptional : Bool
variable {Q : Type} [Group Q] {m : ℕ}
def j6 [Finite Q] (hQ : Nat.card Q=2^m) : xt Q m :=
 ⟨FiniteGrp.of Q,MonoidHom.id Q,Function.surjective_id,by
   intro g hg; exact (show g=1 from hg) ▸ (zd Q).one_mem,0,hQ,0,false⟩
lemma za5 {A B : Type} [Group A] [Group B] (g : A→*B) (hg : Function.Surjective g)
   (hk : g.ker ≤ zd A) (k : B→*Q) (hk' : k.ker ≤ zd B) :
   (k.comp g).ker ≤ zd A:=by
 have eq:=Subgroup.comap_map_eq_self hk
 rw [qx g hg] at eq
 exact (Subgroup.comap_mono (f:=g) hk').trans eq.le
abbrev kf (x : xt Q m) :=
 {z : qf x.group // (z0 z).zK.ker ≤ zd (z0 z).Twist}
noncomputable def WT (x : xt Q m) (a : kf x) : xt Q m:=by
 classical
 let c:=z0 a.val
 refine ⟨FiniteGrp.of c.Twist,x.xu.comp c.zK,x.onto.comp c.x0,
   za5 c.zK c.x0 a.property x.xu x.deep,x.depth+1,?_,
   vp a.val,decide (zx.exceptional a.val)⟩
 rw [show Nat.card (FiniteGrp.of c.Twist)=Nat.card c.Twist from rfl,c.kZ,x.size,
   ←Nat.add_assoc,pow_succ,Nat.mul_comm]
noncomputable def qA (i : ℕ) (x : xt Q m) : Finset (xt Q m):=by
 classical
 letI : Finite (qf x.group):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 letI:=Fintype.ofFinite (kf x)
 exact if i=x.depth then Finset.univ.image (WT x) else ∅
lemma jy {i : ℕ} {x y : xt Q m} : y∈qA i x ↔ i=x.depth ∧ ∃a,y=WT x a:=by
 classical
 letI : Finite (qf x.group):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 letI:=Fintype.ofFinite (kf x)
 by_cases h : i=x.depth
 · simp [qA,h,eq_comm]
 · simp [qA,h]
noncomputable def kV {X T : Type*} [DecidableEq T] (labels : X→T) (ch : ℕ→X→Finset X) :
   ℕ→ℕ→X→Finset T
 | 0,_,x=>{labels x}
 | k+1,i,x=>(ch i x).biUnion (fun y=>kV labels ch k (i+1) y)
lemma JG {X T : Type*} [DecidableEq T] (labels : X→T) (ch : ℕ→X→Finset X)
   (t i : ℕ) (x : X) : (kV labels ch t i x).card ≤ yQ ch t i x:=by
 induction t generalizing i x with
 | zero=>simp [kV,yQ]
 | succ t ih =>
   exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y _=>ih (i+1) y))
abbrev Z5:=Quotient (isIsomorphicSetoid FG_)
def zay (x : xt Q m) : Z5:=Quotient.mk _ x.group
lemma JF [DecidableEq Z5] {G : Type} [Group G] [Finite G] (t : ℕ) (x : xt Q m)
   (hG : Nat.card G=2^(m+x.depth+t)) (f : G→*x.group) (hf : Function.Surjective f)
   (hk : f.ker ≤ zd G) :
   Quotient.mk (isIsomorphicSetoid FG_) (FiniteGrp.of G) ∈ kV zay qA t x.depth x:=by
 induction t generalizing G x with
 | zero =>
   let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans x.size.symm⟩)
   apply Finset.mem_singleton.mpr
   exact Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩
 | succ j ih =>
   obtain ⟨Y,q,k,hq,h4,he,hY⟩:=vi x.size j hG f hf
   have hc : Nat.card k.ker=2:=by simpa using qy Nat.prime_two hY x.size k h4
   have h2 : k.ker ≤ zd Y :=
     (X2 q hq k f he).trans ((Subgroup.map_mono (f:=q) hk).trans (ql q hq))
   obtain ⟨z,e,h5⟩:=w6 k h4 (qD.vn _ hc) hc
   let c:=z0 z
   have h3 : c.zK.ker ≤ zd c.Twist:=by
     intro a ha
     obtain ⟨b,rfl⟩:=e.surjective a
     have hb : k b=1:=(h5 b).symm.trans ha
     exact ql e.toMonoidHom e.surjective ⟨b,h2 hb,rfl⟩
   let a : kf x:=⟨z,h3⟩
   let y:=WT x a
   let g:=e.toMonoidHom.comp q
   have hg : g.ker ≤ zd G:=by
     intro b hb;apply hk
     change f b=1
     rw [←he,MonoidHom.comp_apply]
     have hz : q b=1:=e.injective ((show e (q b)=1 from hb).trans e.map_one.symm)
     rw [hz,map_one]
   have h0 : Nat.card G=2^(m+y.depth+j):=by
     change Nat.card G=2^(m+(x.depth+1)+j)
     convert hG using 2 <;> omega
   have h1:=ih y h0 g (e.surjective.comp hq) hg
   exact Finset.mem_biUnion.mpr ⟨y,jy.mpr ⟨rfl,⟨a,rfl⟩⟩,h1⟩
def qn (Q : Type) [Group Q] (m t : ℕ) : Set Z5 :=
 {v | ∃G : FG_,Nat.card G=2^(m+t) ∧
   (∃ f : G→*Q,Function.Surjective f ∧ f.ker ≤ zd G) ∧ Quotient.mk _ G=v}
lemma Jf [Finite Q] (hQ : Nat.card Q=2^m) (t : ℕ) :
   (qn Q m t).ncard ≤ yQ qA t 0 (j6 hQ):=by
 classical
 let v:=j6 hQ
 have h0 : qn Q m t ⊆ ↑(kV zay qA t 0 v):=by
   rintro _ ⟨G,hG,⟨f,hf,hk⟩,rfl⟩
   exact JF t v hG f hf hk
 exact ((Set.ncard_le_ncard h0 (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
   (JG zay qA t 0 v)
end zv.vO
end
section
namespace zh.zn
open ze.zc
lemma ZX {d m : ℕ} {Q : Type*} [Group Q] [Finite Q]
   (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hm : Nat.card Q=2^m) (hd : Nat.card (Q ⧸ frattini Q)=2^d)
   (χ : FreeGroup (Fin d) →* Multiplicative (ZMod 2)) :
   ∃ h : Q →* Multiplicative (ZMod 2),h.comp π=χ := by
 classical
 let p:=QuotientGroup.mk' (frattini Q)
 have hs (x : Q ⧸ frattini Q) : x*x=1:=by
   obtain ⟨y,rfl⟩:=QS_ (frattini Q) x
   rw [←map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (qp hm (Subgroup.subset_closure ⟨y,rfl⟩))
 obtain ⟨E⟩:=zC hs hd
 let P:=E.toMonoidHom.comp p
 let u:=P.comp π
 have hu : Function.Surjective u:=E.surjective.comp ((QS_ _).comp hπ)
 let h0 (v : V d) : Multiplicative (V d) →* Multiplicative (ZMod 2):={
   toFun w := .ofAdd (∑j,v j*w.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' x y:=by
     change (∑j,v j*(x.toAdd j+y.toAdd j))=_
     simp [mul_add,Finset.sum_add_distrib];rfl }
 have Wc (v : V d) (i : Fin d) :
     (h0 v (.ofAdd (Pi.single i 1))).toAdd=v i:=by
   change (∑j,v j*((Pi.single i 1 : V d) j))=v i
   simp [Pi.single_apply,mul_ite]
 let ev (v : V d) (j : Fin d):=(h0 v (u (FreeGroup.of j))).toAdd
 have h1 : Function.Injective ev:=by
   intro v w hv
   have he : (h0 v).comp u=(h0 w).comp u:=FreeGroup.ext_hom _ _ (fun j=>CF_ hv j)
   funext j
   obtain ⟨x,hx⟩:=hu (.ofAdd (Pi.single j 1))
   rw [←Wc v j,←Wc w j,←hx]
   exact CA_ Multiplicative.toAdd (DFunLike.congr_fun he x)
 obtain ⟨w,hw⟩:=Finite.surjective_of_injective h1 (fun j=>(χ (FreeGroup.of j)).toAdd)
 exact ⟨(h0 w).comp P,FreeGroup.ext_hom _ _ (fun i=>CF_ hw i)⟩
lemma jC {d m : ℕ} {Q : Type*} [Group Q] [Finite Q]
   (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hm : Nat.card Q=2^m) (hd : Nat.card (Q ⧸ frattini Q)=2^d)
   (χ : FreeGroup (Fin d) →* Multiplicative (ZMod 2)) : π.ker ≤ χ.ker:=by
 obtain ⟨h,rfl⟩:=ZX π hπ hm hd χ
 intro x hx
 change h (π x)=1
 rw [show π x=1 from hx,map_one]
end zh.zn
end
section
namespace zh.zn
open zj (zX zd)
open ze.zc
open zf
open scoped commutatorElement
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V) (hk : p.ker=zb Y)
include hk in
lemma jK (a : zs p) :
   zd Y ≤ a.val.ker.map p.ker.subtype:=by
 apply (Subgroup.closure_le _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · let w : p.ker:=⟨u.val,by rw [hk];exact u.property⟩
   refine ⟨w*w,?_,rfl⟩
   change a.val (w*w)=1
   rw [map_mul]
   exact (show ∀ t : zj.zX,t*t=1 by decide) _
 · let w : p.ker:=⟨u.val,by rw [hk];exact u.property⟩
   refine ⟨w*zT p x w⁻¹,?_,?_⟩
   · change a.val (_*_)=1
     rw [map_mul,a.property,map_inv,mul_inv_cancel]
   · change u.val*(x*u.val⁻¹*x⁻¹)=⁅u.val,x⁆
     rw [commutatorElement_def];group
noncomputable def Zf :
   (zb (Y ⧸ zd Y) →* zj.zX) ≃ zs p:=by
 let q:=QuotientGroup.mk' (zd Y)
 let W:=zb (Y ⧸ zd Y)
 have hq:=QS_ (zd Y)
 have hW : (zb Y).map q=W:=zi.zE q hq
 let f:=(q.comp p.ker.subtype).codRestrict W (fun w=>hW ▸ (show q w.val ∈ (zb Y).map q from ⟨w.val,hk ▸ w.property,rfl⟩))
 have hf : Function.Surjective f:=by
   intro z
   obtain ⟨w,hw,h⟩:=hW.ge z.property
   exact ⟨⟨w,hk ▸ hw⟩,SE_ h⟩
 let g (c : W →* zj.zX) : zs p:=⟨c.comp f,fun x w=>by
   apply CA_ c
   apply SE_
   change q (x*w.val*x⁻¹)=q w.val
   have he : q x*q w.val=q w.val*q x:=Subgroup.mem_center_iff.mp ((qJ Y).1 (f w).property) (q x)
   rw [map_mul,map_mul,map_inv,he,mul_inv_cancel_right]⟩
 apply Equiv.ofBijective g
 constructor
 · intro u v he
   apply MonoidHom.ext
   intro x
   obtain ⟨y,rfl⟩:=hf x
   exact CA_ (fun a : zs p=>a.val y) he
 · intro a
   have hN : f.ker ≤ a.val.ker:=by
     intro w hw
     have h : q w.val=1:=CA_ Subtype.val (show f w=1 from hw)
     obtain ⟨v,hv,e⟩:=jK p hk a ((QuotientGroup.eq_one_iff _).mp h)
     exact (show v=w from SE_ e) ▸ hv
   exact ⟨f.liftOfSurjective hf ⟨a.val,hN⟩,SE_ (f.liftOfRightInverse_comp _ _ _)⟩
lemma ws {A : Type} [Group A] [Finite A] {s : ℕ}
   (ha : ∀x:A,x*x=1) (hs : Nat.card A=2^s) :
   Nat.card (A →* zj.zX)=2^s:=by
 classical
 obtain ⟨e⟩:=zC ha hs
 let h : (zx.zu s →* zj.zX) ≃ zt (zx.zu s):={
   toFun f:=⟨fun x=>(f x).toAdd,fun x y=>f.map_mul x y⟩
   invFun a:={
                 toFun:=fun x=>.ofAdd (a.val x)
                 map_one' := by change a.val 1=0;simpa using a.property 1 1
                 map_mul' := a.property }
   left_inv _:=rfl
   right_inv _:=rfl }
 rw [Nat.card_congr ((e.monoidHomCongrLeftEquiv.trans h).trans (zx.xN s).toEquiv)]
 let _ : Finite (Module.Dual Bit (ze.zc.V s)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 let _:=Fintype.ofFinite (Module.Dual Bit (ze.zc.V s))
 rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=Bit),Subspace.dual_finrank_eq,Module.finrank_fin_fun,ZMod.card]
include hk in
lemma ZB {s : ℕ} [Finite Y] [Finite V]
   (hs : Nat.card (zb (Y ⧸ zd Y))=2^s) :
   Module.finrank Bit (Additive (zs p))=s:=by
 classical
 let _:=Fintype.ofFinite (Additive (zs p))
 have h : Nat.card (Additive (zs p))=2^s :=
   (Nat.card_congr (Zf p hk).symm).trans
     (ws (qJ Y).2 hs)
 rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=Bit),ZMod.card] at h
 exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
end zh.zn
end
section
namespace zh.zn
open zf
open zj (zX)
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V)
structure V6 where
 s : V → Y
 one : s 1=1
 right : ∀x,p (s x)=x
noncomputable def V0 (hp : Function.Surjective p) : V6 p:=by
 classical
 let s (x : V) : Y:=if x=1 then 1 else (hp x).choose
 refine ⟨s,if_pos rfl,fun x => ?_⟩
 dsimp only [s]
 split
 · rename_i hx;rw [hx,map_one]
 · exact (hp x).choose_spec
variable {p} (S : V6 p)
def ks (y : Y) : p.ker :=
 ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw [map_mul,map_inv,S.right,mul_inv_cancel]⟩
def yF (x y : V) : p.ker :=
 ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw [map_mul,map_mul,map_inv,S.right,S.right,S.right,mul_inv_cancel]⟩
variable (a : Additive (zs p))
def zP (y : Y) : Bit:=(a.toMul.val (ks S y)).toAdd
def vt (x y : V) : Bit:=(a.toMul.val (yF S x y)).toAdd
lemma v7 : zP S a 1=0:=by
 have h : ks S 1=1:=Subtype.ext (by simp [ks,S.one])
 simp [zP,h]
lemma jQ (w : p.ker) : zP S a w.val=(a.toMul.val w).toAdd:=by
 have h : ks S w.val=w:=Subtype.ext (by simp [ks,show p w.val=1 from w.property,S.one])
 simp [zP,h]
lemma kb (x y : Y) :
   zP S a (x*y)=zP S a x+zP S a y+vt S a (p x) (p y):=by
 have eq : ks S (x*y)=ks S x*zT p (S.s (p x)) (ks S y) *
     yF S (p x) (p y):=by
   apply SE_
   change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
     (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
   rw [map_mul];group
 rw [zP,eq,a.toMul.val.map_mul,a.toMul.val.map_mul,a.toMul.property]
 rfl
def qW : zB V :=
 ⟨⟨vt S a,fun x=>by
     have e : yF S 1 x=1:=Subtype.ext (by simp [yF,S.one])
     simp [vt,e],
   fun x=>by
     have e : yF S x 1=1:=Subtype.ext (by simp [yF,S.one])
     simp [vt,e]⟩,by
   funext x y z
   change vl (vt S a) x y z=0
   have h:=CA_ (zP S a) (mul_assoc (S.s x) (S.s y) (S.s z))
   simp only [kb,map_mul,S.right] at h
   dsimp only [vl]
   linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h⟩
noncomputable def ka : Additive (zs p) →+ qf V where
 toFun a:=Submodule.Quotient.mk (qW S a)
 map_zero' := congrArg (Submodule.Quotient.mk (p:=LinearMap.range (zD V))) (show qW S 0=0 by rfl)
 map_add' a b:=congrArg (Submodule.Quotient.mk (p:=LinearMap.range (zD V))) (show qW S (a+b)=qW S a+qW S b by rfl)
lemma yh (a : Additive (zs p)) : ka S a ∈ LinearMap.ker (zp p):=by
 change (Submodule.Quotient.mk (j2 p (qW S a)) : qf Y)=0
 apply (Submodule.Quotient.mk_eq_zero _).mpr
 refine ⟨⟨zP S a,v7 S a⟩,?_⟩
 apply SE_;apply SE_;funext x y
 change zP S a y+zP S a (x*y)+zP S a x=vt S a (p x) (p y)
 rw [kb]
 ring_nf <;> simp [show (2:Bit)=0 by decide]
lemma yo
   (hmin : ∀ χ : Y→*zj.zX,p.ker ≤ χ.ker) : Function.Injective (ka S):=by
 apply (injective_iff_map_eq_zero _).mpr
 intro a ha
 obtain ⟨t,ht⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show (Submodule.Quotient.mk (qW S a) : qf V)=0 from ha)
 have ht' (x y : V) : t.val y+t.val (x*y)+t.val x=vt S a x y :=
   CA_ (fun z : zB V=>z.val.val x y) ht
 let χ : Y →* zj.zX:={
   toFun y := .ofAdd (zP S a y+t.val (p y))
   map_one' := by change zP S a 1+t.val (p 1)=0;rw [map_one,v7,zero_add];exact t.property
   map_mul' x y:=by
     change zP S a (x*y)+t.val (p (x*y))=(zP S a x+t.val (p x))+(zP S a y+t.val (p y))
     rw [kb,map_mul,←ht']
     ring_nf <;> simp [show (2:Bit)=0 by decide] }
 apply SE_;apply MonoidHom.ext;intro w
 have hk:=hmin χ w.property
 change zP S a w.val+t.val (p w.val)=0 at hk
 rw [jQ,show p w.val=1 from w.property,show t.val 1=0 from t.property,add_zero] at hk
 exact hk
lemma Qr (x : qf V) (hx : x ∈ LinearMap.ker (zp p)) :
   ∃ a : Additive (zs p),ka S a=x:=by
 obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (zD V)) x
 obtain ⟨t,ht⟩:=(Submodule.Quotient.mk_eq_zero _).mp (show (Submodule.Quotient.mk (j2 p z) : qf Y)=0 from hx)
 let c:=va z
 have dt (u v : Y) : t.val v+t.val (u*v)+t.val u=c.val (p u) (p v) :=
   CA_ (fun z : zB Y=>z.val.val u v) ht
 have left (v : Y) (w : p.ker) : t.val (w.val*v)=t.val w.val+t.val v:=by
   have h:=dt w.val v
   rw [show p w.val=1 from w.property,c.norm_left] at h
   linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h
 have right (v : Y) (w : p.ker) : t.val (v*w.val)=t.val v+t.val w.val:=by
   have h:=dt v w.val
   rw [show p w.val=1 from w.property,c.norm_right] at h
   linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h
 let χ : p.ker →* zj.zX:={
   toFun w := .ofAdd (t.val w.val)
   map_one' := t.property
   map_mul' w v:=left v.val w }
 have ih (g : Y) (w : p.ker) : χ (zT p g w)=χ w:=by
   have h:=left g (zT p g w)
   change t.val (g*w.val*g⁻¹*g)=t.val (g*w.val*g⁻¹)+t.val g at h
   rw [inv_mul_cancel_right,right g w] at h
   change t.val (g*w.val*g⁻¹)=t.val w.val
   linear_combination -h
 let a:=Additive.ofMul (⟨χ,ih⟩ : zs p)
 refine ⟨a,(Submodule.Quotient.eq _).mpr ?_⟩
 refine ⟨⟨fun v=>t.val (S.s v),by change t.val (S.s 1)=0;rw [S.one];exact t.property⟩,?_⟩
 apply SE_;apply SE_;funext u v
 have h:=dt (S.s u) (S.s v)
 rw [S.right,S.right] at h
 have l:=left (S.s (u*v)) (yF S u v)
 change t.val (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.val (yF S u v).val+t.val (S.s (u*v)) at l
 rw [inv_mul_cancel_right] at l
 change t.val (S.s v)+t.val (S.s (u*v))+t.val (S.s u)=t.val (yF S u v).val-c.val u v
 linear_combination (norm:=(ring_nf <;> simp [show (2:Bit)=0 by decide])) h-l
noncomputable def Qf (hp : Function.Surjective p)
   (hmin : ∀ χ : Y→*zj.zX,p.ker ≤ χ.ker) :
   Additive (zs p) ≃ₗ[Bit] LinearMap.ker (zp p):=by
 let S:=V0 p hp
 let f:=((ka S).toZModLinearMap 2).codRestrict _ (yh S)
 exact LinearEquiv.ofBijective f ⟨fun _ _ e=>yo S hmin (CA_ Subtype.val e),
   fun y=>by obtain ⟨a,ha⟩:=Qr S y.val y.property;exact ⟨a,SE_ ha⟩⟩
end zh.zn
end
namespace zk
abbrev zZ (d : ℕ):=d+d*(d-1)/2
lemma jk (d : ℕ) : 2*zZ d=d^2+d:=by
 cases d with
 | zero=>decide
 | succ n =>
   have he : 2*((n+1)*n/2)=(n+1)*n:=by
     rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
     · have h' : (n+1)*n=2*((n+1)*k):=by rw [h];ring
       rw [h',Nat.mul_div_cancel_left _ (by decide)]
     · have h' : (n+1)*n=2*((k+1)*n):=by rw [h];ring
       rw [h',Nat.mul_div_cancel_left _ (by decide)]
   dsimp only [zZ]
   simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
   nlinarith only [he]
end zk

section
namespace zh.zn
open zf ze.zc
open zj (zd)
lemma wu {Y : Type} [Group Y] (χ : Y→* zj.zX) :
   zb Y≤χ.ker:=by
 apply (Subgroup.closure_le _).mpr
 rintro _ ⟨u,rfl⟩
 change χ (u*u)=1
 rw [map_mul]
 exact (show ∀v : zj.zX,v*v=1 by decide) _
lemma kU {Y V : Type} [Group Y] [Group V] [Finite Y] [Finite V]
   (p : Y→*V) (hp : Function.Surjective p) (hk : p.ker=zb Y) {s : ℕ}
   (hs : Nat.card (zb (Y ⧸ zd Y))=2^s) :
   Module.finrank Bit (LinearMap.range (zp p))+s=q4 V:=by
 let e:=Qf hp (fun χ => hk ▸ wu χ)
 have h:=e.finrank_eq
 rw [ZB p hk hs] at h
 have hr:=LinearMap.finrank_range_add_finrank_ker (zp p)
 rw [←h] at hr
 exact hr
lemma xU {Y : Type} [Group Y] [Finite Y] {d s : ℕ}
   (p : Y→*zx.zu d) (hp : Function.Surjective p) (hk : p.ker=zb Y)
   (hs : Nat.card (zb (Y ⧸ zd Y))=2^s) :
   Module.finrank Bit (LinearMap.range (zp p))+s=d*(d+1)/2:=by
 rw [kU p hp hk hs,zx.vg]
 have h:=zk.jk d
 dsimp only [zk.zZ] at h
 have eq : d*(d+1)=d^2+d:=by ring
 rw [eq,←h]
 omega
end zh.zn
end
section
namespace zf.zx
open zr
variable {Y : Type} [Group Y] [Finite Y]
lemma Jh {d n r a : ℕ} (hY : Nat.card Y=2^(d+n))
   (f : Y→*zu d) (hf : Function.Surjective f) (hΦ : f.ker ≤ frattini Y)
   (z : qf Y) (hr : 2 < r) (hra : r ≤ a) (had : a ≤ d) :
   Nat.card {x : LinearMap.range (zp f) // a ≤ vp (z+x.val)} *
     xB a r*2^(d.choose 2) ≤ xB d r *
     (Nat.card (LinearMap.range (zp f))*2^(3*(d*n+(d*(d-1)/2+d)-q4 Y)/(r-2))):=by
 classical
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 have h3 : Module.finrank Bit (zt Y)=d :=
   (vh (xK d) n hY f hf hΦ).2.trans (qR d)
 let L:=LinearMap.range (zp f)
 let S (x : L):=LinearMap.ker (Xy (z+x.val))
 have h2 (v : Fin r→zt Y) (h : LinearIndependent Bit v) :
     Nat.card {x : L // ∀i,v i∈S x}*2^(d.choose 2) ≤
       Nat.card L*2^(3*(d*n+(d*(d-1)/2+d)-q4 Y)/(r-2)):=by
   let A:=Submodule.span Bit (Set.range v)
   have hA : Module.finrank Bit A=r:=by unfold A;rw [finrank_span_eq_card h,Fintype.card_fin]
   let h0 (x : {x : L // ∀i,v i∈S x}) :
       {x : L // ∀b : A,qe b.val (z+x.val)=0} :=
     ⟨x.val,fun b=>by
       have h4 : A ≤ S x.val:=Submodule.span_le.mpr (fun y ⟨i,hi⟩=>hi ▸ x.property i)
       exact h4 b.property⟩
   have hi : Function.Injective h0:=fun _ _ he=>SE_ (CA_ (fun w : {x : L // ∀b : A,qe b.val (z+x.val)=0}=>w.val) he)
   exact (MLR_ _ (CI_ h0 hi)).trans
     (Xr hY f hf hΦ A hA z hr)
 have h1:=Zc S hra (had.trans_eq h3.symm) h2
 rw [h3] at h1
 exact h1
lemma zaX (d r : ℕ) : xB d r ≤ 2^(d*r):=by
 have h:=Finset.prod_le_prod' (s:=(Finset.univ : Finset (Fin r)))
   (f:=fun i=>2^d-2^i.val) (g:=fun _=>2^d) (fun i _=>Nat.sub_le _ _)
 simpa [xB,pow_mul] using h
lemma JM {c z a d r M k : ℕ} (hr : r ≤ a) (hd : a ≤ d)
   (h : c*xB a r*M ≤ xB d r*(z*2^k)) :
   c*M ≤ z*2^(2+r*(d-a)+k):=by
 have h1:=MLR_ (c*M) (KP a r hr)
 have h0:=MLL_ 4 (h.trans (MLR_ _ (zaX d r)))
 have eq : d*r=a*r+r*(d-a):=by
   have h:=Nat.sub_add_cancel hd
   nlinarith only [CA_ (fun t=>t*r) h]
 rw [eq,pow_add] at h0
 apply Nat.le_of_mul_le_mul_right (c:=2^(a*r)) _ (Nat.two_pow_pos _)
 rw [pow_add,pow_add]
 change c*M*2^(a*r) ≤ z*(4*2^(r*(d-a))*2^k)*2^(a*r)
 change 2^(a*r)*(c*M) ≤ 4*xB a r*(c*M) at h1
 nlinarith only [h1,h0]
lemma X8 {d n r a : ℕ} (hY : Nat.card Y=2^(d+n))
   (f : Y→*zu d) (hf : Function.Surjective f) (hΦ : f.ker ≤ frattini Y)
   (z : qf Y) (hr : 2 < r) (hra : r ≤ a) (had : a ≤ d) :
   Nat.card {x : LinearMap.range (zp f) // a ≤ vp (z+x.val)}*2^(d.choose 2) ≤
     Nat.card (LinearMap.range (zp f))*2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-q4 Y)/(r-2)) :=
 JM hra had (Jh hY f hf hΦ z hr hra had)
lemma ZV {d n r a : ℕ} (hY : Nat.card Y=2^(d+n))
   (f : Y→*zu d) (hf : Function.Surjective f) (hΦ : f.ker ≤ frattini Y)
   (hr : 2 < r) (hra : r ≤ a) (had : a ≤ d) :
   Nat.card {x : qf Y // x∉LinearMap.range (zp f) ∧ a ≤ vp x}*2^(d.choose 2) ≤
     Nat.card {x : qf Y // x∉LinearMap.range (zp f)} *
       2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-q4 Y)/(r-2)):=by
 letI : Finite (qf Y):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 exact vf _ (a ≤ vp ·) _ _ (fun z=>
   X8 hY f hf hΦ z hr hra had)
end zf.zx
end
section
namespace zv.vO
open CategoryTheory zf zf.zr zf.zx
open zj (zd ql)
open zh zh.zn
open ze.zc
variable {Q : Type} [Group Q] {m d s : ℕ}
lemma KZ (x : xt Q m) (hQ : zd Q=⊥) :
   Nonempty ((x.group ⧸ zd x.group) ≃* Q):=by
 have hb : zd x.group ≤ x.xu.ker:=by
   intro u hu
   have h : x.xu u∈zd Q:=ql x.xu x.onto ⟨u,hu,rfl⟩
   rw [hQ] at h; exact h
 exact ⟨(QuotientGroup.quotientMulEquivOfEq (le_antisymm hb x.deep)).trans
   (QuotientGroup.quotientKerEquivOfSurjective x.xu x.onto)⟩
lemma J9 (x : xt Q m) (hQ : zd Q=⊥) (hs : Nat.card (zb Q)=2^s) :
   Nat.card (zb (x.group ⧸ zd x.group))=2^s:=by
 obtain ⟨e⟩:=KZ x hQ
 have b:=Nat.card_congr (e.subgroupMap (zb _)).toEquiv
 change Nat.card (zb _)=Nat.card ((zb _).map e.toMonoidHom) at b
 rw [zi.zE e.toMonoidHom e.surjective] at b
 exact b.trans hs
def qK (p : Q →* zu d) (x : xt Q m):=p.comp x.xu
lemma vR (p : Q →* zu d) (hp : p.ker=zb Q) (x : xt Q m) :
   (qK p x).ker=zb x.group:=by
 have eq:=Subgroup.comap_map_eq_self (x.deep.trans (qj x.group))
 rwa [zi.zE x.xu x.onto,←hp] at eq
lemma jI (p : Q→*zu d) (hf : Function.Surjective p) (hp : p.ker=zb Q)
   (hQ : zd Q=⊥) (hs : Nat.card (zb Q)=2^s) (x : xt Q m) :
   Module.finrank Bit (LinearMap.range (zp (qK p x)))+s=d*(d+1)/2 :=
 xU (qK p x) (hf.comp x.onto) (vR p hp x) (J9 x hQ hs)
instance zb1 (G : Type*) [Group G] [Finite G] : Finite (qf G) :=
 Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
lemma QN (i : ℕ) (x : xt Q m) (P : qf x.group→Prop) (test : xt Q m→Prop)
   [DecidablePred test] (h : ∀z : kf x,test (WT x z)→P z.val) :
   ((qA i x).filter test).card ≤ Nat.card {z : qf x.group // P z}:=by
 classical
 let S:=(qA i x).filter test
 have h0 (y : S) : ∃ a : kf x,y.val=WT x a :=
   (jy.mp (Finset.mem_filter.mp y.property).1).2
 let a (y : S):=(h0 y).choose
 have ha (y : S) : y.val=WT x (a y):=(h0 y).choose_spec
 let h1 (y : S) : {z : qf x.group // P z} :=
   ⟨(a y).val,h _ ((ha y) ▸ (Finset.mem_filter.mp y.property).2)⟩
 have h2 : Function.Injective h1:=by
   intro y w eq
   have eq' : a y=a w:=SE_ (CA_ (fun z : {z : qf x.group // P z}=>z.val) eq)
   exact SE_ ((ha y).trans ((CA_ (WT x) eq').trans (ha w).symm))
 simpa only [Nat.card_eq_finsetCard,S] using Nat.card_le_card_of_injective h1 h2
lemma Y2 (i : ℕ) (x : xt Q m) : (qA i x).card ≤ 2^(q4 x.group):=by
 classical
 have h:=QN i x (fun _=>True) (fun _=>True) (fun _ _=>trivial)
 simpa [
   Module.natCard_eq_pow_finrank (K:=Bit) (V:=qf x.group),Nat.card_zmod,q4] using h
lemma xL {G : Type*} [Group G] (z : qf G) : qu (z0 z)=z :=
 (Submodule.Quotient.mk_surjective (LinearMap.range (zD G)) z).choose_spec
lemma zbJ (i : ℕ) {x y : xt Q (d+s)} (hy : y∈qA i x)
   (p : Q→*zu d) (hf : Function.Surjective p) (hp : p.ker=zb Q) :
   y.gain ≤ d:=by
 obtain ⟨_,z,rfl⟩:=jy.mp hy
 have hs : Nat.card x.group=2^(d+(s+x.depth)):=by rw [x.size,Nat.add_assoc]
 have h0:=(vh (xK d) (s+x.depth) hs (qK p x) (hf.comp x.onto)
   ((vR p hp x).le.trans (qp hs))).2.trans (qR d)
 change Module.finrank Bit (LinearMap.ker (Xy z.val)) ≤ d
 exact (Submodule.finrank_le _).trans_eq h0
noncomputable def height (b i : ℕ) (x : xt Q m):=if i=x.depth then q4 x.group-b else 0
lemma Yb {b i : ℕ} {x y : xt Q m} (hy : y∈qA i x) (hb : b < q4 x.group)
   (hν : ∀a : kf x,a.val≠0) :
   height b (i+1) y ≤ height b i x+y.gain ∧
     (y.exceptional=false → height b (i+1) y+1 ≤ height b i x):=by
 classical
 obtain ⟨rfl,z,rfl⟩:=jy.mp hy
 let c:=z0 z.val
 have hc:=wc c (Zw _ ((xL z.val) ▸ hν z))
 have h1:=hc.1
 rw [←jd,xL] at h1
 have eb:=J4 c
 have hd : (WT x z).depth=x.depth+1:=rfl
 simp only [height,hd,if_true]
 constructor
 · change q4 c.Twist-b ≤ q4 x.group-b+vp z.val
   omega
 · intro hn
   have h0 : ¬zx.exceptional z.val:=of_decide_eq_false hn
   rw [←xL z.val,Jp] at h0
   change ¬(0 < Module.finrank Bit (Q0 c) ∨ j5 c=1) at h0
   have hε : j5 c=0:=by omega
   have hâ : Module.finrank Bit (Q0 c)=0:=by omega
   have en:=jd c
   rw [xL] at en
   change q4 c.Twist-b+1 ≤ q4 x.group-b
   omega
end zv.vO
end
section
namespace zh.zn
open zf zf.zr
open ze.zc
open zj (zd)
variable {Y V : Type} [Group Y] [Group V] (p : Y→*V) (c : zr Y)
lemma k6 : qu c ∈ LinearMap.range (zp p) ↔
   ∃ b : zr V,∃ f : c.Twist →* b.Twist,b.zK.comp f=p.comp c.zK ∧
     f qg=qg:=by
 constructor
 · rintro ⟨x,hx⟩
   obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (zD V)) x
   let b:=va z
   obtain ⟨t,ht⟩:=(Submodule.Quotient.eq _).mp (show (Submodule.Quotient.mk (j2 p z) : qf Y)=Submodule.Quotient.mk c.JE from hx)
   have dt (x y : Y) : t.val y+t.val (x*y)+t.val x=b.val (p x) (p y)-c.val x y :=
     CA_ (fun a : zB Y=>a.val.val x y) ht
   let f : c.Twist →* b.Twist:={
     toFun v:=(p v.1,v.2+t.val v.1)
     map_one' := Prod.ext p.map_one (by change 0+t.val 1=0;rw [zero_add];exact t.property)
     map_mul' x y:=Prod.ext (p.map_mul x.1 y.1) (by
       change x.2+y.2+c.val x.1 y.1+t.val (x.1*y.1)=(x.2+t.val x.1)+(y.2+t.val y.1)+b.val (p x.1) (p y.1)
       linear_combination (norm:=(ring_nf; simp [show (2:Bit)=0 by decide])) dt x.1 y.1) }
   exact ⟨b,f,rfl,Prod.ext p.map_one (by change 1+t.val 1=1;rw [show t.val 1=0 from t.property,add_zero])⟩
 · rintro ⟨b,f,hf,hb⟩
   have h1 (v : c.Twist) : (f v).1=p v.1:=DFunLike.congr_fun hf v
   let h0 (x : Y) : c.Twist:=(x,0)
   let We : c.Twist:=qg
   let t (x : Y):=(f (h0 x)).2
   have t0 : t 1=0:=CA_ (fun z : b.Twist=>z.2) f.map_one
   have h2 (v : Y) (i : Bit) : (f ((v,i) : c.Twist)).2=t v+i:=by
     rcases xb i with rfl|rfl
     · exact (add_zero _).symm
     · have hz : ((v,1) : c.Twist)=h0 v*We:=by
         change (v,1)=c.prod (v,0) (1,1)
         simp [prod,c.norm_right]
       rw [hz,f.map_mul,show f We=qg from hb]
       change (f (h0 v)).2+1+b.val (f (h0 v)).1 1=t v+1
       rw [b.norm_right,add_zero]
   refine ⟨qu b,(Submodule.Quotient.eq _).mpr ?_⟩
   refine ⟨⟨t,t0⟩,?_⟩
   apply SE_;apply SE_;funext u v
   have h:=CA_ (fun z : b.Twist=>z.2) (f.map_mul (h0 u) (h0 v))
   change (f ((u*v,0+0+c.val u v):c.Twist)).2=(f (h0 u)).2+(f (h0 v)).2+b.val (f (h0 u)).1 (f (h0 v)).1 at h
   rw [zero_add,zero_add,h2,h1 (h0 u),h1 (h0 v)] at h
   change t (u*v)+c.val u v=t u+t v+b.val (p u) (p v) at h
   change t v+t (u*v)+t u=b.val (p u) (p v)-c.val u v
   linear_combination (norm:=(ring_nf; simp [show (2:Bit)=0 by decide])) h
lemma js {X : Type} [Group X] (b : zr X) (k : b.zK.ker) :
   k.val*k.val=1:=by
 rcases k with ⟨⟨x,i⟩,h⟩
 change x=1 at h
 subst x
 change b.prod (1,i) (1,i)=(1,0)
 simp [prod,b.norm_left,zO]
lemma QB {X : Type} [Group X] (b : zr X) :
 (qg : b.Twist) ∈ b.zK.ker:=rfl
open scoped commutatorElement in
lemma ZW {X E : Type} [Group X] [Group E]
   (b : zr X) (f : E →* b.Twist) (hs : ∀x:X,x*x=1) :
   zd E ≤ f.ker:=by
 have sq : zb E ≤ (b.zK.comp f).ker:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨y,rfl⟩
   change (b.zK.comp f) (y*y)=1
   rw [map_mul];exact hs _
 apply (Subgroup.closure_le _).mpr
 rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
 · change f (w.val*w.val)=1
   rw [f.map_mul]
   exact js b ⟨f w.val,sq w.property⟩
 · change f ⁅w.val,x⁆=1
   rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
   exact (Subgroup.mem_center_iff.mp (b.vo (sq w.property)) (f x)).symm
lemma wK (hp : Function.Surjective p)
   (a : zs (p.comp c.zK))
   (ha : (a.val ⟨qg,show p 1=1 from map_one p⟩).toAdd=1) :
   qu c ∈ LinearMap.range (zp p):=by
 let g:=p.comp c.zK
 let S:=V0 g (hp.comp c.x0)
 let A:=Additive.ofMul a
 let b:=va (qW S A)
 let f : c.Twist →* b.Twist:={
   toFun x:=(g x,zP S A x)
   map_one' := Prod.ext g.map_one (v7 S A)
   map_mul' x y:=Prod.ext (g.map_mul x y) (kb S A x y) }
 apply (k6 p c).mpr
 refine ⟨b,f,rfl,Prod.ext (map_one p) ?_⟩
 exact (jQ S A ⟨qg,show p 1=1 from map_one p⟩).trans ha
end zh.zn
end
section
namespace zh.zn
open zf ze.zc
open zj (zd)
lemma ZP {A : Type} [Group A] [Finite A]
   (hs : ∀x:A,x*x=1) (w : A) (hw : w≠1) :
   ∃ χ : A →* zj.zX,(χ w).toAdd=1:=by
 have hp : IsPGroup 2 A:=fun u=>⟨1,by simpa only [pow_one,pow_two] using hs u⟩
 obtain ⟨s,h0⟩:=hp.exists_card_eq
 obtain ⟨i⟩:=zC hs h0
 have he : ∃ j,(i w).toAdd j≠0:=by
   by_contra! h
   apply hw
   exact i.injective ((show i w=1 from funext h).trans i.map_one.symm)
 obtain ⟨j,hj⟩:=he
 let χ : A →* zj.zX :=
   (show Multiplicative (ze.zc.V s) →* zj.zX from
     { toFun:=fun x=>.ofAdd (x.toAdd j)
       map_one' := rfl
       map_mul' _ _:=rfl }).comp i.toMonoidHom
 exact ⟨χ,(xb _).resolve_left hj⟩
variable {E Y V : Type} [Group E] [Group Y] [Group V]
lemma Zz (f : E→*Y) (hf : Function.Surjective f)
   (hc : f.ker ≤ Subgroup.center E) (hb : ∀x:f.ker,x.val*x.val=1)
   (w : E) (hw : f w∈zb Y) :
   let q:=QuotientGroup.mk' (zd E)
   q w∈Subgroup.center (E ⧸ zd E) ∧ q w*q w=1:=by
 let q:=QuotientGroup.mk' (zd E)
 have hq:=QS_ (zd E)
 obtain ⟨v,hv,e⟩:=(zi.zE f hf).ge hw
 let k : f.ker:=⟨v⁻¹*w,by change f (_*_)=1;rw [map_mul,map_inv,e,inv_mul_cancel]⟩
 have eq : w=v*k.val:=by simp [k]
 have h1 : q v∈Subgroup.center (E ⧸ zd E):=(qJ E).1
   ((zi.zE q hq).le ⟨v,hv,rfl⟩)
 have h2 : q v*q v=1:=CA_ Subtype.val ((qJ E).2
   ⟨q v,(zi.zE q hq).le ⟨v,hv,rfl⟩⟩)
 have h4 : q k.val∈Subgroup.center (E ⧸ zd E):=by
   apply Subgroup.mem_center_iff.mpr
   intro z
   obtain ⟨x,rfl⟩:=hq z
   rw [←map_mul,←map_mul,Subgroup.mem_center_iff.mp (hc k.property) x]
 have h3 : q k.val*q k.val=1:=(q.map_mul ..).symm.trans (by rw [hb k,map_one])
 change q w∈_ ∧ q w*q w=1
 rw [eq,q.map_mul]
 refine ⟨(Subgroup.center _).mul_mem h1 h4,?_⟩
 have h0 : Commute (q v) (q k.val):=(Subgroup.mem_center_iff.mp h1 _).symm
 calc
   q v*q k.val*(q v*q k.val)=(q v*q k.val)^2:=(pow_two _).symm
   _=q v^2*q k.val^2:=h0.mul_pow 2
   _=1:=by rw [pow_two,pow_two,h2,h3,one_mul]
lemma Qv [Finite E] (p : Y→*V) (hk : p.ker=zb Y)
   (f : E→*Y) (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center E)
   (hb : ∀x:f.ker,x.val*x.val=1) (z : f.ker) (hz : z.val∉zd E) :
   ∃ a : zs (p.comp f),(a.val ⟨z.val,by change p (f z.val)=1;rw [show f z.val=1 from z.property,map_one]⟩).toAdd=1:=by
 let q:=QuotientGroup.mk' (zd E)
 let g:=p.comp f
 let W:=g.ker.map q
 let h:=(q.comp g.ker.subtype).codRestrict W (fun x=>⟨x.val,x.property,rfl⟩)
 have h1 (w : g.ker):=Zz f hf hc hb w.val (hk ▸ (show f w.val∈p.ker from w.property))
 have sq (v : W) : v*v=1:=by
   obtain ⟨w,hw,e⟩:=v.property
   apply SE_
   change v.val*v.val=1
   rw [←e]
   exact (h1 ⟨w,hw⟩).2
 let h0 : g.ker:=⟨z.val,by change p (f z.val)=1;rw [show f z.val=1 from z.property,map_one]⟩
 have hn : h h0≠1:=by
   intro he;apply hz
   exact (QuotientGroup.eq_one_iff _).mp (CA_ Subtype.val he)
 obtain ⟨χ,hχ⟩:=ZP sq (h h0) hn
 let a := χ.comp h
 refine ⟨⟨a,?_⟩,hχ⟩
 intro x w
 apply CA_ χ
 apply SE_
 change q (x*w.val*x⁻¹)=q w.val
 rw [map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (h1 w).1 (q x),mul_inv_cancel_right]
end zh.zn
end
section
namespace zh.zn
open zf zf.zr
open ze.zc
open zj (zd)
variable {Y V : Type} [Group Y] [Group V] [Finite Y]
lemma ZA (p : Y→*V) (hp : Function.Surjective p) (hk : p.ker=zb Y)
   (hV : ∀x:V,x*x=1) (c : zr Y) :
   (qg : c.Twist) ∈ zd c.Twist ↔ qu c ∉ LinearMap.range (zp p):=by
 constructor
 · intro hz h
   obtain ⟨b,f,_,h0⟩:=(k6 p c).mp h
   have e : f (qg : c.Twist)=1:=ZW b f hV hz
   rw [h0] at e
   exact (by decide : (1:Bit)≠0) (CA_ (fun w : b.Twist=>w.2) e)
 · intro h
   by_contra hz
   obtain ⟨a,ha⟩:=Qv p hk c.zK c.x0 c.vo
     (js c) ⟨qg,QB c⟩ hz
   exact h (wK p c hp a ha)
lemma wx {d : ℕ} (p : Y→*zx.zu d)
   (hp : Function.Surjective p) (hk : p.ker=zb Y) (c : zr Y) :
   (qg : c.Twist) ∈ zd c.Twist ↔ qu c ∉ LinearMap.range (zp p) :=
 ZA p hp hk (fun x=>show x.toAdd+x.toAdd=0 from qX _) c
end zh.zn
end
namespace zv
def tail {X : Type*} (S : Finset X) (a : X → ℕ) (j : ℕ):=(S.filter (fun x=>j ≤ a x)).card
lemma QM {X : Type*} (S : Finset X) (a : X → ℕ) {j r : ℕ} (h : r ≤ j) :
   (S.filter (fun x=>a x=j)).card ≤ tail S a r:=by
 apply Finset.card_le_card
 intro x hx
 obtain ⟨hm,he⟩:=Finset.mem_filter.mp hx
 exact Finset.mem_filter.mpr ⟨hm,he ▸ h⟩
lemma QQ {X : Type*} (S : Finset X) (a : X → ℕ) {j r k E pay M : ℕ} (h : r ≤ j)
   (hk : k+pay ≤ E) (ht : tail S a r*2^E ≤ M*2^pay) :
   (S.filter (fun x=>a x=j)).card*2^k ≤ M:=by
 apply Nat.le_of_mul_le_mul_right (c:=2^pay) _ (by positivity)
 rw [Nat.mul_assoc,←pow_add]
 exact (Nat.mul_le_mul (QM S a h) (PLR_ (by decide) hk)).trans ht
lemma WK {d s i t u Δ : ℕ} (hd : 10000 ≤ d) (hs : s ≤ d)
   (hi : i+u+1=t) (ht : 2*(s+t) ≤ d+2*Δ+1) (hu : 2*Δ+12 ≤ u) :
   u*(d/100)+d+(d*(s+i)+s) ≤ (d-1)*(d-2)/2:=by
 have hq : 2*(d/100) ≤ d:=by omega
 have h0 : 2*(s+i)+2*u+1 ≤ d+2*Δ := by omega
 have h2 := MLL_ d h0
 have h1 := MLL_ d hu
 have h3 := MLL_ u hq
 have h4 : d=(d-2)+2:=by omega
 have h5 : d-1=(d-2)+1:=by omega
 apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
 rw [h5]
 nlinarith only [h2,h1,h3,hs,h4,CA_ (fun x : ℕ => x*x) h4,Nat.zero_le d]
lemma KK {d u Δ : ℕ} (hd : 10000 ≤ d) (hΔ : 1000*Δ ≤ d+1000) (hu : u < 2*Δ+12) :
   u*d ≤ 9*d^2/20:=by
 apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
 have h : 20*u ≤ 9*d:=by omega
 have hh:=MLR_ d h
 nlinarith only [hh]
lemma wr {X : Type*} (S : Finset X) (a : X → ℕ)
   {M d s t i u Δ K : ℕ} (hM : S.card ≤ M) (hd : 10000 ≤ d) (hs : s ≤ d) (hΔ : 1000*Δ ≤ d+1000)
   (hi : i+u+1=t) (ht : 2*(s+t) ≤ d+2*Δ+1) (hK : K ≤ d*(s+i)+s)
   (had : ∀x∈S,a x ≤ d)
   (hone : tail S a 1*2^((d-1)*(d-2)/2) ≤ M*2^(d+K))
   (hmid : ∀ j,d/100 ≤ j → j ≤ d → tail S a j*2^((d/2-1000)*j) ≤ M)
   (KC : tail S a 100*2^(9*d^2/20) ≤ M) :
   (∑ x ∈ S,2^(min u (d/2-1000)*a x)) ≤
     M*((d+3)*2^(if u < 2*Δ+12 then 100*u else 0)):=by
 let z:=min u (d/2-1000)
 let h0:=if u < 2*Δ+12 then 100*u else 0
 have hz : z ≤ u:=min_le_left ..
 have h4 : z ≤ d/2-1000:=min_le_right ..
 have h1 (j : ℕ) (hj : j ≤ d) :
     (S.filter (fun x=>a x=j)).card*2^(z*j) ≤ M*2^h0:=by
   by_cases hnear : u < 2*Δ+12
   · change _ ≤ M*2^(if _ then _ else _)
     rw [if_pos hnear]
     by_cases zcT : 100 ≤ j
     · have h3 : z*j+0 ≤ 9*d^2/20:=by
         rw [Nat.add_zero]; exact (Nat.mul_le_mul hz hj).trans (KK hd hΔ hnear)
       have hb:=QQ S a (k:=z*j) zcT h3 (by simpa using KC)
       exact hb.trans (Nat.le_mul_of_pos_right _ (by positivity))
     · apply Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hM)
       apply PLR_ (by decide)
       rw [Nat.mul_comm 100]
       exact Nat.mul_le_mul hz (by omega)
   · change _ ≤ M*2^(if _ then _ else _)
     rw [if_neg hnear,pow_zero,Nat.mul_one]
     by_cases hj0 : j=0
     · simpa [hj0] using ((Finset.card_filter_le S (fun x=>a x=0)).trans hM)
     by_cases hm : d/100 ≤ j
     · exact (Nat.mul_le_mul (QM S a (le_refl j))
         (PLR_ (by decide) (MLR_ _ h4))).trans (hmid j hm hj)
     · apply QQ S a (r:=1) (by omega) _ hone
       have h6 := Nat.mul_le_mul hz (show j ≤ d/100 by omega)
       have h5 := WK hd hs hi ht (Nat.le_of_not_gt hnear)
       omega
 have h2 : ∀ x ∈ S,a x ∈ Finset.range (d+1):=fun x hx=>Finset.mem_range.mpr (Nat.lt_succ_of_le (had x hx))
 change (∑ x ∈ S,2^(z*a x)) ≤ M*((d+3)*2^h0)
 rw [←Finset.sum_fiberwise_of_maps_to' h2 (fun j=>2^(z*j))]
 calc
   _ ≤ ∑ _j ∈ Finset.range (d+1),M*2^h0:=by
     apply Finset.sum_le_sum
     intro j hj
     simpa using h1 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
   _=(d+1)*(M*2^h0):=by simp
   _ ≤ (d+3)*(M*2^h0):=MLR_ _ (by omega)
   _=_:=by ring
end zv

namespace zv
lemma KH {d K : ℕ} (hd : 10000 ≤ d) (hK : 5*K ≤ 3*d^2) :
   3*K/(d/100-2) ≤ 400*d:=by
 let r:=d/100-2
 let v:=3*K/r
 have h3 : d ≤ 200*r:=by dsimp [r]; omega
 have h2 : v*r ≤ 3*K:=Nat.div_mul_le_self _ _
 have h0 := MLR_ v h3
 have h1 := MLL_ 200 h2
 have hx : d*v ≤ d*(400*d):=by nlinarith only [hK,h0,h1,Nat.zero_le (d^2)]
 exact Nat.le_of_mul_le_mul_left hx (by omega)
lemma Zn {d K j : ℕ} (hd : 10000 ≤ d) (hK : 5*K ≤ 3*d^2) (hdj : j ≤ d) :
   (d/2-1000)*j+(3+(d/100)*(d-j)+3*K/(d/100-2)) ≤ d*(d-1)/2:=by
 have hz : d/100 ≤ d/2-1000:=by omega
 have hq:=MLR_ (d-j) hz
 have he : (d/2-1000)*j+(d/2-1000)*(d-j)=(d/2-1000)*d:=by rw [←Nat.mul_add,Nat.add_sub_of_le hdj]
 have h0:=KH hd hK
 have h1 : (d/2-1000)*2+2000 ≤ d:=by omega
 have hm:=MLL_ d h1
 have h2 : d-1+1=d:=by omega
 have hsub' := CA_ (d*·) h2
 apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
 nlinarith only [hq,he,h0,hm,hsub',hd]
lemma wv {d K : ℕ} (hd : 10000 ≤ d) (hK : 5*K ≤ 3*d^2) :
   9*d^2/20+(3+100*(d-100)+3*K/(100-2)) ≤ d*(d-1)/2:=by
 change 9*d^2/20+(3+100*(d-100)+3*K/98) ≤ d*(d-1)/2
 have hq:=Nat.div_mul_le_self (3*K) 98
 have h2:=Nat.div_mul_le_self (9*d^2) 20
 have h0:=CA_ (d*·) (show d-1+1=d by omega)
 have h1:=MLL_ d hd
 have h3 : d-100 ≤ d:=Nat.sub_le _ _
 apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
 nlinarith only [hq,h2,h0,h1,h3,hK,hd]
lemma V1 {n c X B k : ℕ} (he : n*2^X ≤ c*2^B) (hk : k+B ≤ X) :
   n*2^k ≤ c:=by
 apply Nat.le_of_mul_le_mul_right (c:=2^B) _ (by positivity)
 rw [Nat.mul_assoc,←pow_add]
 exact (MLL_ n (PLR_ (by decide) hk)).trans he
lemma yK {X : Type*} (S : Finset X) (a : X → ℕ) {M d K : ℕ}
   (hd : 10000 ≤ d) (hK : 5*K ≤ 3*d^2)
   (hg : ∀ r j : ℕ,3 ≤ r → r ≤ j → j ≤ d →
     tail S a j*2^(d*(d-1)/2) ≤ M*2^(3+r*(d-j)+3*K/(r-2))) :
   (∀ j,d/100 ≤ j → j ≤ d → tail S a j*2^((d/2-1000)*j) ≤ M) ∧
     tail S a 100*2^(9*d^2/20) ≤ M:=by
 constructor
 · intro j hj hdj
   exact V1 (hg (d/100) j (by omega) hj hdj) (Zn hd hK hdj)
 · exact V1 (hg 100 100 (by decide) le_rfl (by omega)) (wv hd hK)
end zv

namespace zv
lemma V9 {d s t i u Δ K : ℕ} (hd : 10000 ≤ d) (hs : s ≤ d)
   (hΔ : 1000*Δ ≤ d+1000) (ht : 2*(s+t) ≤ d+2*Δ+1) (hi : i+u+1=t) (hK : K ≤ d*(s+i)+s) :
   5*K ≤ 3*d^2:=by
 have h1 : 2*(s+i) ≤ d+2*Δ+1:=by omega
 have h2 := MLL_ d h1
 have h0 := MLL_ d hΔ
 nlinarith only [h2,h0,hK,hs,MLL_ d hd]
lemma Zv {X : Type*} (ch : ℕ → X → Finset X) (h : ℕ → X → ℕ)
   (a : ℕ → X → X → ℕ) (K : ℕ → X → ℕ) {d s t b Δ : ℕ}
   (hd : 10000 ≤ d) (hs : s ≤ d) (hΔ : 1000*Δ ≤ d+1000) (ht : 2*(s+t) ≤ d+2*Δ+1)
   (hcap : ∀ i < t,∀x,h i x ≤ (2*s+1)*s+2*s*i)
   (hcard : ∀ i < t,∀x,(ch i x).card ≤ 2^(b+h i x))
   (hstep : ∀ i < t,∀x,∀y∈ch i x,h (i+1) y ≤ h i x+a i x y)
   (hgain : ∀ i < t,∀x,∀y∈ch i x,a i x y ≤ d)
   (hK : ∀ i < t,∀x,K i x ≤ d*(s+i)+s)
   (hone : ∀ i < t,∀x,tail (ch i x) (a i x) 1*2^((d-1)*(d-2)/2) ≤ 2^(b+h i x)*2^(d+K i x))
   (zci : ∀ i < t,∀x,∀r j : ℕ,3 ≤ r → r ≤ j → j ≤ d →
     tail (ch i x) (a i x) j*2^(d*(d-1)/2) ≤ 2^(b+h i x)*2^(3+r*(d-j)+3*K i x/(r-2)))
   (root : X) :
   let w:=t-(d/2-1000)
   let U:=2*Δ+12
   yQ ch t 0 root ≤ (d+3)^t*2^(t*(b+h 0 root)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 dsimp only
 have hm (i u) (hi : i+(u+1)=t) (x : X) :
     (∑ y ∈ ch i x,2^(min u (d/2-1000)*a i x y)) ≤
      2^(b+h i x)*((d+3)*2^(if u < 2*Δ+12 then 100*u else 0)):=by
   have h0 : i < t:=by omega
   have hi' : i+u+1=t:=by omega
   have hK' := hK i h0 x
   obtain ⟨h2,KC⟩:=yK _ _ hd (V9 hd hs hΔ ht hi' hK') (zci i h0 x)
   exact wr _ _ (hcard i h0 x) hd hs hΔ hi' ht hK' (hgain i h0 x) (hone i h0 x) h2 KC
 apply (K7 ch h a (fun i x=>2^(b+h i x)) t b (d/2-1000) ((2*s+1)*s) (2*s) d (2*Δ+12)
   hcap (fun _ _ _=>le_refl _) hstep hm root).trans
 apply MLL_
 apply PLR_ (by decide)
 let w:=t-(d/2-1000)
 have h1 : w*((2*s+1)*s+2*s*w)≤(2*s+1)*w*(s+w):=by nlinarith only [Nat.zero_le (w^2)]
 exact Nat.add_le_add_right (Nat.add_le_add_left h1 _) _
end zv

section
namespace zv.vO
open zf zf.zr zf.zx CategoryTheory
open zj (zd)
open zh zh.zn ze.zc
structure Y6 (d s : ℕ) where
 group : FG_
 size : Nat.card group=2^(d+s)
 elementary : group →* zu d
 onto : Function.Surjective elementary
 ker_eq : elementary.ker=zb group
 jz : zd group=⊥
 width : Nat.card (zb group)=2^s
variable {d s : ℕ} (R : Y6 d s)
abbrev kH:=xt R.group (d+s)
abbrev xz (d s : ℕ):=d*(d+1)/2-s
lemma ZD (d : ℕ) : d*(d-1)/2+d=d*(d+1)/2:=by
 have h:=zk.jk d
 dsimp only [zk.zZ] at h
 rw [show d*(d+1)=d^2+d by ring,←h]
 omega
lemma y9 (x : kH R) :
   Module.finrank Bit (LinearMap.range (zp (qK R.elementary x)))=xz d s:=by
 have h:=jI R.elementary R.onto R.ker_eq R.jz R.width x
 dsimp only [xz];omega
lemma XY (x : kH R) : xz d s ≤ q4 x.group:=by
 rw [←y9 R x]
 exact Submodule.finrank_le _
lemma wa (x : kH R) : xz d s+height (xz d s) x.depth x=q4 x.group:=by
 simp only [height,if_true]
 have h:=XY R x
 omega
lemma kw (x : kH R) (a : kf x) :
   a.val∉LinearMap.range (zp (qK R.elementary x)):=by
 rw [←xL a.val]
 exact (wx (qK R.elementary x) (R.onto.comp x.onto) (vR _ R.ker_eq x) _).mp (a.property rfl)
lemma Wv (x : kH R) (a : kf x) : xz d s < q4 x.group:=by
 let S:=LinearMap.range (zp (qK R.elementary x))
 have hs : S<⊤ := lt_top_iff_ne_top.mpr (fun hh=>kw R x a (show a.val∈S from hh.symm ▸ Submodule.mem_top))
 have h:=Submodule.finrank_lt_finrank_of_lt hs
 rw [finrank_top,y9] at h
 exact h
noncomputable def loss (i : ℕ) (x : kH R):=if i=x.depth then d*(s+i)+(d*(d-1)/2+d)-q4 x.group else 0
lemma Y8 (i : ℕ) (x : kH R) : loss R i x ≤ d*(s+i)+s:=by
 by_cases h : i=x.depth
 · rw [loss,if_pos h,ZD]
   have h0 := XY R x
   dsimp only [xz] at h0
   omega
 · simp [loss,h]
lemma Wf {i : ℕ} (x : kH R) (P : qf x.group→Prop)
   (test : kH R→Prop) [DecidablePred test]
   (good : ∀a : kf x,test (WT x a)→P a.val) {n k : ℕ}
   (cc : Nat.card {z:qf x.group // z∉LinearMap.range (zp (qK R.elementary x)) ∧ P z}*n ≤
     Nat.card {z:qf x.group // z∉LinearMap.range (zp (qK R.elementary x))}*k) :
   ((qA i x).filter test).card*n ≤ 2^(q4 x.group)*k:=by
 have h:=QN i x (fun z=>z∉LinearMap.range (zp (qK R.elementary x)) ∧ P z) test (fun a h=>And.intro (kw R x a) (good a h))
 apply ((MLR_ n h).trans cc).trans
 apply MLR_ k
 have hc:=CI_
   (Subtype.val : {z:qf x.group // z∉LinearMap.range (zp (qK R.elementary x))}→qf x.group)
   Subtype.val_injective
 rwa [Module.natCard_eq_pow_finrank (K:=Bit) (V:=qf x.group),Nat.card_zmod] at hc
lemma KB (x : kH R) : Nat.card x.group=2^(d+(s+x.depth)):=by
 rw [x.size,Nat.add_assoc]
lemma VT (x : kH R) : (qK R.elementary x).ker ≤ frattini x.group :=
 (vR _ R.ker_eq x).le.trans (qp (KB R x))
lemma JT {i r j : ℕ} (x : kH R) (hr : 3 ≤ r) (hrj : r ≤ j) (hjd : j ≤ d) :
   tail (qA i x) xt.gain j*2^(d*(d-1)/2) ≤
     2^(xz d s+height (xz d s) i x)*2^(3+r*(d-j)+3*loss R i x/(r-2)):=by
 classical
 by_cases hi : i=x.depth
 · subst i
   have h0:=ZV (KB R x) (qK R.elementary x) (R.onto.comp x.onto) (VT R x)
     (by omega : 2 < r) hrj hjd
   rw [Nat.choose_two_right] at h0
   have h:=Wf R (i:=x.depth) x (fun z=>j ≤ vp z) (fun v=>j ≤ v.gain) (fun _ h=>h) h0
   rw [wa,loss,if_pos rfl]
   exact h.trans (MLL_ _ (PLR_ (by decide) (by omega)))
 · simp [tail,qA,hi]
lemma zaK {i : ℕ} (x : kH R) (hd : 1 ≤ d) :
   tail (qA i x) xt.gain 1*2^((d-1)*(d-2)/2) ≤
     2^(xz d s+height (xz d s) i x)*2^(d+loss R i x):=by
 classical
 by_cases hi : i=x.depth
 · subst i
   let L:=LinearMap.range (zp (qK R.elementary x))
   let D:=d*(d-1)/2
   let K:=d*(s+x.depth)+(D+d)-q4 x.group
   have cc : Nat.card {z : qf x.group // z∉L ∧ 0 < vp z}*2^(D+d) ≤
       Nat.card {z : qf x.group // z∉L}*2^(d+K):=by
     apply vf
     intro z
     have h:=XJ (KB R x) (qK R.elementary x) (R.onto.comp x.onto) (VT R x) hd z
     apply h.trans
     rw [pow_add]
     exact (MLR_ _ (Nat.sub_le ..)).trans_eq (by ring)
   have h:=Wf R (i:=x.depth) x (fun z=>0 < vp z) (fun v=>1 ≤ v.gain) (fun _ h=>h) cc
   have he : (d-1)*(d-2)/2 ≤ D+d:=(Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le ..) (by omega))).trans (Nat.le_add_right ..)
   rw [wa,loss,if_pos rfl]
   exact (MLL_ _ (PLR_ (by decide : 0 < 2) he)).trans h
 · simp [tail,qA,hi]
end zv.vO
end
section
namespace qH
open zj zh zh.zn
open ze.zc zi
open scoped commutatorElement
lemma ZZ {G H : Type*} [Group G] [Group H] (f : G→*H) :
   (zb G).map f ≤ zb H:=by
 rw [zb,MonoidHom.map_closure,Subgroup.closure_le]
 rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
 exact (map_mul f x x).symm ▸ Subgroup.subset_closure ⟨f x,rfl⟩
lemma Qa {G H : Type*} [Group G] [Group H] (f : G→*H) :
   (zd G).map f ≤ zd H:=by
 rw [zd,MonoidHom.map_closure,Subgroup.closure_le]
 have h0 (x : zb G) : f x.val∈zb H:=ZZ f ⟨x.val,x.property,rfl⟩
 rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
 · rw [map_mul];exact Subgroup.subset_closure (.inl ⟨⟨_,h0 x⟩,rfl⟩)
 · rw [map_commutatorElement];exact Subgroup.subset_closure (.inr ⟨(⟨_,h0 x⟩,f y),rfl⟩)
lemma Zm (G : Type*) [Group G] : (zb G).Characteristic :=
 Subgroup.characteristic_iff_map_le.mpr (fun e=>ZZ e.toMonoidHom)
lemma jq {G : Type*} [Group G] (H : Subgroup G) (h : zb G ≤ H) :
   H.Normal:=by
 constructor
 intro x hx g
 have w : ⁅g,x⁆∈H:=h (qw G (zl g x).property)
 have e : g*x*g⁻¹=⁅g,x⁆*x:=by rw [commutatorElement_def];group
 exact e ▸ H.mul_mem w hx
lemma KG {G : Type} [Group G] [Finite G] {m : ℕ}
   (hc : Nat.card G=2^m) (h : zb G ≤ zd G) : zb G=⊥ := by
 induction m generalizing G with
 | zero =>
   have hx : Nat.card G=1:=hc
   have h2 : Subsingleton G:=(Nat.card_eq_one_iff_unique.mp hx).1
   exact eq_bot_iff.mpr (fun x _=>Subgroup.mem_bot.mpr (h2.elim x 1))
 | succ m ih =>
   obtain ⟨u,_,hz,ho⟩:=qN Nat.prime_two (IsPGroup.of_card hc) ⊤
     (by rw [Subgroup.card_top,hc];exact dvd_pow_self _ (Nat.succ_ne_zero _))
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=z5 u hz
   let q:=QuotientGroup.mk' N
   have sq:=QS_ N
   have h3 : zb (G ⧸ N) ≤ zd (G ⧸ N):=by
     rw [←zE q sq,←qx q sq]
     exact Subgroup.map_mono h
   have hi:=ih (qV (by decide : 0 < 2) ho hc) h3
   have hk : zb G ≤ N:=(QuotientGroup.ker_mk' N) ▸
     (Subgroup.map_eq_bot_iff _).mp ((zE q sq).trans hi)
   have h0 : Nat.card N=2:=(Nat.card_zpowers u).trans ho
   have h1 : N ≤ Subgroup.center G:=Subgroup.zpowers_le.mpr hz
   have h4 (x : N) : x*x=1:=by
     simpa only [h0,pow_two] using (pow_card_eq_one' (x:=x))
   have z:=k7 hc (by rw [zA hc];exact hk.trans h1)
     (fun x=>by
       have hx:=hk ((zA hc).le x.property)
       exact SE_ (CA_ (fun z : N=>z.val) (h4 ⟨x.val,hx⟩)))
   exact eq_bot_iff.mpr (h.trans z.le)
lemma WO {G : Type} [Group G] [Finite G] {m : ℕ} (hc : Nat.card G=2^m)
   (H : Subgroup G) (hH : zb G ≤ H)
   (hspan : zb G≤(zb H).map H.subtype ⊔ zd G) :
   (zb H).map H.subtype=zb G:=by
 letI:=jq H hH
 letI:=Zm H
 let K:=(zb H).map H.subtype
 let q:=QuotientGroup.mk' K
 have sq:=QS_ K
 have h0 : K.map q=⊥ := (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).ge
 have le:=Subgroup.map_mono (f:=q) hspan
 change (zb G).map q ≤ (K ⊔ zd G).map q at le
 rw [zE q sq,Subgroup.map_sup,h0,bot_sup_eq,qx q sq] at le
 obtain ⟨n,hn⟩:=((IsPGroup.of_card hc).to_quotient K).exists_card_eq
 have h1:=KG hn le
 have hk : zb G ≤ q.ker:=(Subgroup.map_eq_bot_iff _).mp ((zE q sq).trans h1)
 exact le_antisymm (ZZ H.subtype) (hk.trans (QuotientGroup.ker_mk' K).le)
end qH
end
section
namespace qH
open zj zh zh.zn
open ze.zc
open scoped commutatorElement
lemma YM {G : Type*} [Group G] (H : Subgroup G) (hH : zb G ≤ H)
   (hΦ : (zb H).map H.subtype=zb G) :
   (zd H).map H.subtype=zd G:=by
 letI:=jq H hH
 let K:=(zd H).map H.subtype
 let q:=QuotientGroup.mk' K
 let h:=q.comp H.subtype
 have h3 (x : H) (hx : x∈zd H) : h x=1:=(QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩
 have h0 (x : zb H) : h x.val*h x.val=1:=by
   rw [←map_mul]
   exact h3 _ (Subgroup.subset_closure (.inl ⟨x,rfl⟩))
 have h1 (x : zb H) (y : H) : h x.val*h y=h y*h x.val:=by
   apply commutatorElement_eq_one_iff_mul_comm.mp
   rw [←map_commutatorElement]
   exact h3 _ (Subgroup.subset_closure (.inr ⟨(x,y),rfl⟩))
 have h4 (g : G) (x : H) (hx : x∈zb H) :
     q (g*x.val*g⁻¹)=h x:=by
   let h' := q.comp ((MulAut.conj g).toMonoidHom.comp H.subtype)
   apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=Set.range (fun y : H=>y*y)) _ hx
   rintro _ ⟨y,rfl⟩
   let n := ⁅g,y.val⁆
   have hn : n∈(zb H).map H.subtype:=hΦ.ge (qw G (zl g y.val).property)
   obtain ⟨w,hw,he⟩:=hn
   have wh : g*y.val*g⁻¹=w.val*y.val:=by rw [←show n=w.val from he.symm];dsimp [n,commutatorElement_def];group
   have eq : h' y=h w*h y:=by change q (g*y.val*g⁻¹)=q w.val*q y.val;rw [wh,map_mul]
   rw [map_mul,map_mul,eq]
   have h2:=h1 ⟨w,hw⟩ y
   calc
     h w*h y*(h w*h y)=(h w*(h y*h w))*h y:=by group
     _=(h w*h w)*(h y*h y):=by rw [←h2];group
     _=h y*h y:=by rw [h0 ⟨w,hw⟩,one_mul]
 refine le_antisymm (Qa H.subtype) ?_
 change zd G ≤ K
 rw [←QuotientGroup.ker_mk' K,zd,Subgroup.closure_le]
 rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
 · obtain ⟨v,hv,e⟩:=hΦ.ge x.property
   change q (x.val*x.val)=1
   rw [←e,map_mul]
   exact h0 ⟨v,hv⟩
 · obtain ⟨v,hv,e⟩:=hΦ.ge x.property
   have hg:=h4 g v hv
   change q (g*v.val*g⁻¹)=q v.val at hg
   rw [map_mul,map_mul,map_inv] at hg
   have h2:=mul_inv_eq_iff_eq_mul.mp hg
   change q ⁅x.val,g⁆=1
   rw [←e,map_commutatorElement]
   exact commutatorElement_eq_one_iff_mul_comm.mpr h2.symm
lemma wm {G : Type} [Group G] [Finite G] {m : ℕ} (hc : Nat.card G=2^m)
   (H : Subgroup G) (hH : zb G ≤ H)
   (hspan : zb G≤(zb H).map H.subtype ⊔ zd G) :
   (zb H).map H.subtype=zb G ∧
     (zd H).map H.subtype=zd G:=by
 let h:=WO hc H hH hspan
 exact ⟨h,YM H hH h⟩
end qH
end
section
namespace qH
open zj zh.zn ze.zc zi
def V7 {E G : Type*} [Group E] [Group G] (f : E→*G) (H : Subgroup G) :
 H.comap f →* H:=(f.comp (H.comap f).subtype).codRestrict H (fun x=>x.property)
lemma yx {E G : Type*} [Group E] [Group G]
   (f : E→*G) (hf : Function.Surjective f) (H : Subgroup G) :
   Function.Surjective (V7 f H):=by
 intro x
 obtain ⟨y,hy⟩:=hf x.val
 exact ⟨⟨y,show f y∈H from hy ▸ x.property⟩,SE_ hy⟩
lemma VQ {E G : Type} [Group E] [Finite E] [Group G] {m : ℕ}
   (hc : Nat.card E=2^m) (f : E→*G) (hf : Function.Surjective f)
   (hk : f.ker ≤ zd E) (H : Subgroup G) (hH : zb G ≤ H)
   (hΦ : (zb H).map H.subtype=zb G) :
   (zd (H.comap f)).map (H.comap f).subtype=zd E:=by
 let M:=H.comap f
 let p:=V7 f H
 have sp:=yx f hf H
 have sq : zb E ≤ M :=
   fun x hx=>hH ((ZZ f) (show f x ∈ (zb E).map f from ⟨x,hx,rfl⟩))
 apply (wm hc M sq _).2
 intro x hx
 obtain ⟨v,hv,he⟩:=hΦ.ge ((ZZ f) (show f x∈(zb E).map f from ⟨x,hx,rfl⟩))
 obtain ⟨w,hw,ew⟩:=(zE p sp).ge hv
 have ew' : f w.val=f x:=(CA_ Subtype.val ew).trans he
 have z : x*w.val⁻¹∈f.ker:=by rw [MonoidHom.mem_ker,map_mul,map_inv,ew',mul_inv_cancel]
 have h0 : x*w.val⁻¹∈(zb M).map M.subtype ⊔ zd E:=(show zd E ≤ (zb M).map M.subtype ⊔ zd E from le_sup_right) (hk z)
 have h1 : w.val∈(zb M).map M.subtype ⊔ zd E:=(show (zb M).map M.subtype ≤ (zb M).map M.subtype ⊔ zd E from le_sup_left) (show w.val∈(zb M).map M.subtype from ⟨w,hw,rfl⟩)
 simpa only [inv_mul_cancel_right] using Subgroup.mul_mem _ h0 h1
open zf zf.zr
def vP {G : Type*} [Group G] (c : zr G) (H : Subgroup G) : zr H :=
 va (j2 H.subtype c.JE)
def Q7 {G : Type*} [Group G] (c : zr G) (H : Subgroup G) :
   (vP c H).Twist ≃* H.comap c.zK where
 toFun z:=⟨(z.1.val,z.2),z.1.property⟩
 invFun z:=(⟨z.val.1,z.property⟩,z.val.2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
lemma zab {G : Type*} [Group G] (c : zr G) (S : Subgroup c.Twist)
   (h : qg∈S) : c.zK.ker ≤ S:=by
 rintro ⟨x,t⟩ (hx : x=1)
 subst x
 rcases xb t with rfl|rfl
 · exact S.one_mem
 · exact h
lemma Zu {G : Type} [Group G] [Finite G] {m : ℕ}
   (hc : Nat.card G=2^m) (H : Subgroup G) (hH : zb G ≤ H)
   (hΦ : (zb H).map H.subtype=zb G) (c : zr G) :
   qg∈zd (vP c H).Twist ↔ qg∈zd c.Twist:=by
 let e:=Q7 c H
 let M:=H.comap c.zK
 have h1 : Nat.card c.Twist=2^(m+1):=by rw [c.kZ,hc,pow_succ,Nat.mul_comm]
 constructor
 · intro hx
   have h0 : e (qg:(vP c H).Twist)∈zd M :=
     Qa e.toMonoidHom ⟨_,hx,rfl⟩
   exact Qa M.subtype ⟨_,h0,rfl⟩
 · intro h
   have eq:=VQ h1 c.zK c.x0 (zab c _ h) H hH hΦ
   obtain ⟨x,hx,he⟩:=eq.ge h
   have eq' : x=e (qg:(vP c H).Twist):=SE_ he
   rw [eq'] at hx
   obtain ⟨y,hy,ey⟩:=(qx e.toMonoidHom e.surjective).ge hx
   exact e.injective ey ▸ hy
end qH
end
section
namespace zj
open scoped commutatorElement
lemma y6 {I G : Type} [Fintype I] [Group G] [Finite G] (f : I→G)
   (gen : Subgroup.closure (Set.range f)=⊤) :
   ∃S : Finset I,Subgroup.closure (f '' (S : Set I))=⊤ ∧ 2^S.card ≤ Nat.card G:=by
 classical
 let H (S : Finset I):=Subgroup.closure (f '' (S : Set I))
 let C:=Finset.univ.filter (fun S : Finset I=>2^S.card ≤ Nat.card (H S))
 have ne : C.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [H]⟩⟩
 obtain ⟨S,hs,h3⟩:=C.exists_max_image (fun S=>Nat.card (H S)) ne
 have h1:=(Finset.mem_filter.mp hs).2
 have h8 : H S=⊤ := by
   by_contra h
   have h0 : ∃i,f i∉H S:=by
     by_contra! hall
     exact h (top_unique (gen ▸ (Subgroup.closure_le (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
   obtain ⟨i,hi⟩:=h0
   let T:=insert i S
   have ni : i∉S:=fun mem=>hi (Subgroup.subset_closure ⟨i,mem,rfl⟩)
   have h7 : H S ≤ H T:=Subgroup.closure_mono (Set.image_mono (by intro x hx;exact Finset.mem_insert_of_mem hx))
   have h5 : ¬H T ≤ H S:=fun h'=>hi (h' (Subgroup.subset_closure ⟨i,Finset.mem_insert_self ..,rfl⟩))
   let j:=(H S).relIndex (H T)
   have h4 : 0 < j:=Nat.card_pos
   have jn : j≠1:=fun h'=> h5 (Subgroup.relIndex_eq_one.mp h')
   have eq : j*Nat.card (H S)=Nat.card (H T):=by
     rw [←Nat.card_congr (Subgroup.subgroupOfEquivOfLe h7).toEquiv]
     exact ((H S).subgroupOf (H T)).index_mul_card
   have h6 : 2*Nat.card (H S) ≤ Nat.card (H T):=eq ▸ MLR_ _ (show 2 ≤ j by omega)
   have tc : T∈C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
     rw [show T.card=S.card+1 from Finset.card_insert_of_notMem ni,pow_succ',Nat.mul_comm 2]
     exact (MLR_ 2 h1).trans ((Nat.mul_comm ..).le.trans h6)⟩
   have hg:=h3 T tc
   have h2:=Nat.card_pos (α:=H S)
   omega
 refine ⟨S,h8,h1.trans (H S).card_le_card_group⟩
end zj
end
namespace XH
lemma wt {d p : ℕ} (hp : 0 < p) {G : Type*} [Group G] (z : Fin d → G)
   (hz : ∀ i,z i^p=1) (hc : Pairwise fun i j=>Commute (z i) (z j)) :
   Finite (Subgroup.closure (Set.range z)) ∧ Nat.card (Subgroup.closure (Set.range z)) ≤ p^d:=by
 let S (i : Fin d):=Subgroup.zpowers (z i)
 have h2 : Pairwise (fun i j : Fin d => ∀ (x:S i) (y:S j),Commute ((S i).subtype x) ((S j).subtype y)):=by
   change Pairwise (fun i j : Fin d => ∀ (x:S i) (y:S j),Commute (x:G) (y:G))
   intro i j h x y
   obtain ⟨u,hu⟩:=x.property
   obtain ⟨v,hv⟩:=y.property
   rw [←hu,←hv]
   exact ((hc h).zpow_left _).zpow_right _
 let f:=MonoidHom.noncommPiCoprod (fun i=>(S i).subtype) h2
 let _ (i : Fin d) : Finite (S i):=Nat.finite_of_card_ne_zero (by
   rw [Nat.card_zpowers]
   exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,hz i⟩).orderOf_pos.ne')
 have h0 (i : Fin d) : Nat.card (S i) ≤ p:=by
   rw [Nat.card_zpowers]
   exact Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one (hz i))
 have h3 : Subgroup.closure (Set.range z) ≤ f.range:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨i,rfl⟩
   change z i ∈ (MonoidHom.noncommPiCoprod (fun i=>(S i).subtype) h2).range
   rw [MonoidHom.noncommPiCoprod_range (fun i=>(S i).subtype) (hcomm:=h2)]
   apply (le_iSup (fun i : Fin d=>(S i).subtype.range) i)
   exact ⟨⟨z i,Subgroup.mem_zpowers _⟩,rfl⟩
 let _ : Finite f.range:=Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
 have h1 : Finite (Subgroup.closure (Set.range z)):=Finite.of_injective
   (Subgroup.inclusion h3) (Subgroup.inclusion_injective h3)
 refine ⟨h1,?_⟩
 calc
   _ ≤ Nat.card f.range:=CI_ _ (Subgroup.inclusion_injective h3)
   _ ≤ Nat.card ((i:Fin d) → S i):=Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
   _ = ∏ i : Fin d,Nat.card (S i):=Nat.card_pi
   _ ≤ ∏ _ : Fin d,p:=Finset.prod_le_prod' (fun i _=>h0 i)
   _=_:=by simp
end XH

section
namespace QL
open zj ze.zc
lemma Vj {Y : Type} [Group Y] (x y : Y ⧸ zb Y) : Commute x y:=by
 have h (a : Y ⧸ zb Y) : a*a=1:=by
   obtain ⟨w,rfl⟩:=QS_ (zb Y) a
   rw [←map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)
 have hi (a : Y ⧸ zb Y) : a⁻¹=a:=inv_eq_of_mul_eq_one_left (h a)
 exact calc x*y=(x*y)⁻¹ := (hi _).symm
            _=y*x:=by rw [mul_inv_rev,hi,hi]
lemma Zs (Y : Type) [Group Y] [Finite Y] {s : ℕ}
   (hs : Nat.card (zb (Y ⧸ zd Y))=2^s) :
   ∃ H : Subgroup Y,zb Y ≤ H ∧
     zb Y ≤ (zb H).map H.subtype ⊔ zd Y ∧
     (zb Y).relIndex H ≤ 2^s:=by
 classical
 let _:=Fintype.ofFinite Y
 let Q:=Y ⧸ zd Y
 let π := QuotientGroup.mk' (zd Y)
 let sq (y:Y) : zb Q:=⟨π y*π y,Subgroup.subset_closure ⟨π y,rfl⟩⟩
 have h8 : Subgroup.closure (Set.range sq)=⊤ := by
   let D:=Subgroup.closure (Set.range sq)
   have h5 : zb Q ≤ D.map (zb Q).subtype:=by
     apply (Subgroup.closure_le _).mpr
     rintro _ ⟨w,rfl⟩
     obtain ⟨y,rfl⟩:=QS_ (zd Y) w
     exact ⟨sq y,Subgroup.subset_closure ⟨y,rfl⟩,rfl⟩
   apply top_unique
   intro z _
   obtain ⟨v,hv,h⟩:=h5 z.property
   exact (SE_ h : v=z) ▸ hv
 obtain ⟨T,h6,h3⟩:=y6 sq h8
 let p:=QuotientGroup.mk' (zb Y)
 let e:=(Fintype.equivFin T).symm
 let z (i : Fin (Fintype.card T)):=p (e i).val
 let R:=Subgroup.closure (Set.range z)
 let H:=R.comap p
 have h1 (y:Y) (hy:y∈T) : y∈H:=by
   apply Subgroup.subset_closure
   exact ⟨e.symm ⟨y,hy⟩,by simp [z]⟩
 have h0 : p.ker=zb Y:=QuotientGroup.ker_mk' _
 refine ⟨H,h0 ▸ Subgroup.ker_le_comap _ _,?_,?_⟩
 · let D:=(zb H).map H.subtype
   let L:=D.map π
   have h5 : (zb Q) ≤ L:=by
     have h7 : Subgroup.closure (sq '' (T:Set Y)) ≤ L.comap (zb Q).subtype:=by
       apply (Subgroup.closure_le _).mpr
       rintro _ ⟨y,hy,rfl⟩
       let w : H:=⟨y,h1 y hy⟩
       exact ⟨y*y,⟨w*w,Subgroup.subset_closure ⟨w,rfl⟩,rfl⟩,map_mul π y y⟩
     rw [h6] at h7
     exact fun x hx=>h7 (Subgroup.mem_top (⟨x,hx⟩:zb Q))
   have h4 : (zb Y).map π ≤ D.map π := (zi.zE π (QS_ _)).le.trans h5
   have h:=(Subgroup.map_le_iff_le_comap).mp h4
   rwa [Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at h
 · have h2 (i) : (z i)^2=1:=by
     rw [pow_two,←show p ((e i).val*(e i).val)=z i*z i from map_mul ..]
     exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨(e i).val,rfl⟩)
   have hc:=(XH.wt (by decide : 0 < 2) z h2
     (fun i j _=>Vj ..)).2
   rw [←h0,Subgroup.relIndex_ker,Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _]
   exact hc.trans ((Fintype.card_coe T) ▸ hs ▸ h3)
end QL
end
section
namespace qH
open zj (zd)
open zh.zn ze.zc
open zf zf.zr zf.zx
open zi
lemma XV {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
   [Module Bit X] [Module Bit Y] [Finite X] [Finite Y]
   (L : Submodule Bit X) (M : Submodule Bit Y) (f : X→ₗ[Bit]Y)
   (hf : M.comap f=L) : Module.finrank Bit (X ⧸ L) ≤ Module.finrank Bit (Y ⧸ M):=by
 let g:=L.mapQ M f hf.ge
 have h0 : LinearMap.ker g=⊥ := by
   apply eq_bot_iff.mpr
   intro t
   induction t using Submodule.Quotient.induction_on with
   | _ t =>
     intro ht
     change Submodule.Quotient.mk (p:=M) (f t)=0 at ht
     apply (Submodule.Quotient.mk_eq_zero L).mpr
     exact hf.le ((Submodule.Quotient.mk_eq_zero M).mp ht)
 exact LinearMap.finrank_le_finrank_of_injective (f:=g) (LinearMap.ker_eq_bot.mp h0)
def zan {G : Type} [Group G] {d : ℕ} (f : G→*zu d) :=
 ∀c : zr G,qg∈zd c.Twist ↔ qu c∉LinearMap.range (zp f)
lemma XM {G : Type} [Group G] [Finite G] {m d k : ℕ} (hc : Nat.card G=2^m)
   (H : Subgroup G) (hH : zb G ≤ H) (hΦ : (zb H).map H.subtype=zb G)
   (f : G→*zu d) (p : H→*zu k) (zdd : zan f) (zc0 : zan p) :
   Module.finrank Bit (qf G ⧸ LinearMap.range (zp f)) ≤
     Module.finrank Bit (qf H ⧸ LinearMap.range (zp p)):=by
 letI : Finite (qf G):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 letI : Finite (qf H):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 apply XV _ _ (zp H.subtype)
 ext x
 induction x using Submodule.Quotient.induction_on with
 | _ u =>
   let c:=va u
   change qu (vP c H)∈LinearMap.range (zp p) ↔
     qu c∈LinearMap.range (zp f)
   exact not_iff_not.mp (((zc0 _).symm.trans (Zu hc H hH hΦ c)).trans (zdd c))
lemma jW (G : Type) [Group G] :
   Nat.card (zb (G ⧸ zd G))=(zd G).relIndex (zb G):=by
 let q:=QuotientGroup.mk' (zd G)
 rw [←zE q (QuotientGroup.mk'_surjective _),←Subgroup.relIndex_ker,QuotientGroup.ker_mk']
lemma Zh {G : Type} [Group G] [Finite G] {k : ℕ}
   (hc : (zb G).index=2^k) : ∃p : G→*zu k,Function.Surjective p ∧ p.ker=zb G:=by
 let q:=QuotientGroup.mk' (zb G)
 have hq:=QS_ (zb G)
 have sq (z : G ⧸ zb G) : z*z=1:=by
   obtain ⟨x,rfl⟩:=hq z
   rw [←map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨x,rfl⟩)
 obtain ⟨i⟩:=zC sq hc
 refine ⟨i.toMonoidHom.comp q,i.surjective.comp hq,?_⟩
 rw [←MonoidHom.comap_ker,MonoidHom.ker_eq_bot _ i.injective,MonoidHom.comap_bot,QuotientGroup.ker_mk']
lemma Zl {G : Type} [Group G] [Finite G] {m d s j : ℕ}
   (hc : Nat.card G=2^m) (hs : Nat.card (zb (G ⧸ zd G))=2^s)
   (hj : Nat.card (zd G)=2^j) (f : G→*zu d) (hf : Function.Surjective f)
   (hker : f.ker=zb G)
   (detect : ∀ {A : Type} [Group A] [Finite A] {v : ℕ} (p : A→*zu v),
     Function.Surjective p → p.ker=zb A → zan p) :
   q4 G+s ≤ d*(d+1)/2+(s*(s+1)+s*j):=by
 classical
 obtain ⟨H,hH,h3,h2⟩:=QL.Zs G hs
 obtain ⟨sq,th⟩:=wm hc H hH h3
 have hb : Nat.card (zb (H ⧸ zd H))=2^s:=by
   rw [jW,←Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective,th,sq,←jW,hs]
 have cardΦ : Nat.card (zb G)=2^(s+j):=by
   rw [jW] at hs
   have eq : (zd G).relIndex (zb G)*Nat.card (zd G)=Nat.card (zb G):=by
     rw [←Nat.card_congr (Subgroup.subgroupOfEquivOfLe (qj G)).toEquiv]
     exact ((zd G).subgroupOf (zb G)).index_mul_card
   rw [←eq,hs,hj,pow_add]
 have hΦH : Nat.card (zb H)=2^(s+j):=by
   rw [←Subgroup.card_map_of_injective H.subtype_injective,sq,cardΦ]
 have h7 : (zb H).index ≤ 2^s:=by
   have e:=Subgroup.relIndex_map_map_of_injective (zb H) ⊤ H.subtype_injective
   rw [sq,←MonoidHom.range_eq_map,H.range_subtype,Subgroup.relIndex_top_right] at e
   exact e.ge.trans h2
 obtain ⟨k,hk⟩:=(((IsPGroup.of_card hc).to_subgroup H).to_quotient (zb H)).exists_card_eq
 change (zb H).index=2^k at hk
 have ha : k ≤ s:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk ▸ h7)
 obtain ⟨p,hp,h4⟩:=Zh hk
 have h1 : Nat.card H=2^(k+(s+j)):=by rw [←(zb H).index_mul_card,hk,hΦH,←pow_add]
 have h9:=XM hc H hH sq f p (detect f hf hker) (detect p hp h4)
 letI : Finite (qf G):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 letI : Finite (qf H):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
 have h5:=Submodule.finrank_quotient_add_finrank (LinearMap.range (zp f))
 have h6:=Submodule.finrank_quotient_add_finrank (LinearMap.range (zp p))
 have dG:=xU f hf hker hs
 have dH:=xU p hp h4 hb
 have h8 : p.ker ≤ frattini H:=h4.le.trans (qp h1)
 have h0:=(vh (xK k) (s+j) h1 p hp h8).1
 rw [qR,vg] at h0
 have eq : k*(k-1)/2+k=k*(k+1)/2:=by
   have h:=zk.jk k
   dsimp only [zk.zZ] at h
   have eq : k*(k+1)=k^2+k:=by ring
   rw [eq,←h];omega
 rw [eq] at h0
 change _=q4 G at h5
 change _=q4 H at h6
 have hl:=MLL_ (s+j) ha
 nlinarith only [h9,h5,h6,dG,dH,h0,hl]
end qH
end
section
namespace qH
open zj (zd)
open zh.zn ze.zc
open zf zf.zx
lemma Vg {G : Type} [Group G] [Finite G] {m d s j : ℕ}
   (hc : Nat.card G=2^m) (hs : Nat.card (zb (G ⧸ zd G))=2^s)
   (hj : Nat.card (zd G)=2^j) (f : G→*zu d) (hf : Function.Surjective f)
   (hk : f.ker=zb G) :
   q4 G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) :=
 Zl hc hs hj f hf hk (fun p hp hk=>wx p hp hk)
lemma Qs {G : Type} [Group G] [Finite G] {m d s j : ℕ}
   (hc : Nat.card G=2^m) (hs : Nat.card (zb (G ⧸ zd G))=2^s)
   (hj : Nat.card (zd G)=2^j) (f : G→*zu d) (hf : Function.Surjective f)
   (hk : f.ker=zb G) :
   q4 G - (d*(d+1)/2-s) ≤ (2*s+1)*s+2*s*j:=by
 have h:=Vg hc hs hj f hf hk
 have g:=xU f hf hk hs
 have h0 : s ≤ d*(d+1)/2:=by omega
 have hl : s*(s+1)+s*j≤(2*s+1)*s+2*s*j:=by nlinarith only [Nat.zero_le (s*s),Nat.zero_le (s*j)]
 omega
end qH
end
namespace zj
lemma jD (d : ℕ) : 2*(d*(d-1)/2)=d*(d-1):=by
 rw [mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self d)]
lemma za4 (n q : ℕ) : q*(q-1)/2+q*n+n*(n-1)/2=(n+q)*(n+q-1)/2:=by
 cases n with
 | zero=>simp
 | succ n =>
   cases q with
   | zero=>simp
   | succ q =>
     have ha:=jD (q+1)
     have hb:=jD (n+1)
     have hc:=jD (n+1+(q+1))
     have hs : n+1+(q+1)-1=n+q+1:=by omega
     simp only [Nat.add_sub_cancel,hs] at ha hb hc ⊢
     nlinarith only [ha,hb,hc]
lemma zag (q n s : ℕ) :
   Nat.card (jP q n s)=2^((q+s)*((n+q)*((n+q)-1)/2)):=by
 simp only [jP,Old,W,V,Nat.card_prod,Nat.card_fun,Nat.card_sum,Nat.card_fin,Nat.card_zmod,
   ze.vw.xC,← pow_add,← pow_mul,← Nat.mul_add,za4]
end zj

section
namespace ze.zc
open CategoryTheory
variable {d s : ℕ}
def zR (B : V d →+ V d →+ V s) : zk.Q d s :=
 LinearMap.BilinMap.toQuadraticMap
   (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)
def zb4 (g : zk.Xa d s) (B : V d →+ V d →+ V s) : V d →+ V d →+ V s where
 toFun x:=g.2.toAddMonoidHom.comp ((B (g.1.symm x)).comp g.1.symm.toAddMonoidHom)
 map_zero' := by ext; simp
 map_add' _ _:=by ext; simp
def zbX (g : zk.Xa d s) (B : V d →+ V d →+ V s) :
   za B ≃* za (zb4 g B) where
 toFun x:=⟨g.1 x.base,g.2 x.fiber⟩
 invFun x:=⟨g.1.symm x.base,g.2.symm x.fiber⟩
 left_inv _:=by apply za.ext <;> simp
 right_inv _:=by apply za.ext <;> simp
 map_mul' x y:=by
   apply za.ext
   · exact map_add _ _ _
   · change g.2 (x.fiber+y.fiber+B x.base y.base) =
       g.2 x.fiber+g.2 y.fiber+g.2 (B (g.1.symm (g.1 x.base)) (g.1.symm (g.1 y.base)))
     simp
lemma Xd {B C : V d →+ V d →+ V s} (h : ∀ x,B x x=C x x) :
   xf B+xd B=xf C+xd C:=by
 funext l
 rcases l with ⟨i,j⟩ | i
 · let k : Fin d:=⟨j.val,j.isLt.trans i.isLt⟩
   have hk : k < i:=j.isLt
   change B (bit i) (bit k)+(if i=k then 0 else B (bit k) (bit i)) =
     C (bit i) (bit k)+(if i=k then 0 else C (bit k) (bit i))
   simp only [if_neg (ne_of_gt hk)]
   have H:=h (bit i+bit k)
   simp only [map_add,AddMonoidHom.add_apply] at H
   rw [h (bit i),h (bit k)] at H
   apply add_left_cancel (a:=C (bit i) (bit i)+C (bit k) (bit k))
   convert H using 1 <;> abel
 · change B (bit i) (bit i)+(if i=i then 0 else _) =
     C (bit i) (bit i)+(if i=i then 0 else _)
   simpa using h (bit i)
noncomputable def WU {B C : V d →+ V d →+ V s} (h : ∀ x,B x x=C x x) :
   za B ≃* za C:=by
 have he:=Xd h
 let e:=jg B
 rw [he] at e
 exact e.trans (jg C).symm
end ze.zc
end
section
namespace zh.zn
open ze ze.zc zj
open scoped commutatorElement
lemma zaF (d : ℕ) : Fintype.card (yU d)=d*(d+1)/2:=by
 classical
 change Fintype.card (((i : Fin d) × Fin i.val) ⊕ Fin d)=_
 rw [Fintype.card_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d,Finset.sum_range_id]
 have h:=zj.jD d
 cases d with
 | zero=>decide
 | succ n =>
   simp only [Nat.add_sub_cancel] at h ⊢
   have h' := zj.jD (n+2)
   have : n+2-1=n+1:=by omega
   rw [this,Nat.mul_comm (n+2) (n+1)] at h'
   change (n+1)*n/2+(n+1)=(n+1)*(n+2)/2
   nlinarith only [h,h']
noncomputable def slots (d : ℕ) : yU d ≃ Fin (d*(d+1)/2) :=
 Fintype.equivFinOfCardEq (zaF d)
noncomputable def vD (d : ℕ) : P d (d*(d+1)/2):=fun l=>bit ((slots d) l)
abbrev xE (d : ℕ):=G (vD d)
variable (d : ℕ)
noncomputable def JO (i : Fin d) : xE d:=⟨bit i,0⟩
noncomputable def jA : FreeGroup (Fin d) →* xE d:=FreeGroup.lift (JO d)
def zw (w : zi.ko (d*(d+1)/2)) : xE d:=⟨0,w.toAdd⟩
noncomputable def w4 : zi.ko (d*(d+1)/2) →* xE d where
 toFun w:=zw d w
 map_one' := rfl
 map_mul' u v:=by apply za.ext <;> simp [zw]
lemma xsq (i : Fin d) : JO d i*JO d i=w4 d (zi.bit ((slots d) (.inr i))):=by
 apply za.ext
 · change bit i+bit i=0;exact qX _
 · change 0+0+form (vD d) (bit i) (bit i)=_
   rw [zero_add,zero_add]
   exact qO _ (.inr i)
lemma zcQ (p : (i : Fin d) × Fin i.val) :
   ⁅JO d p.1,JO d ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩⁆ =
     w4 d (zi.bit ((slots d) (.inl p))):=by
 rw [za.z9]
 apply za.ext
 · rfl
 · change form (vD d) (bit (row (.inl p))) (bit (col (.inl p))) -
       form (vD d) (bit (col (.inl p))) (bit (row (.inl p)))=_
   rw [qO,jU _ _ _ (show col (.inl p) < row (.inl p) from p.2.isLt),sub_zero]
   rfl
lemma KV : Function.Surjective (jA d):=by
 let H:=(jA d).range
 have hx (i : Fin d) : JO d i∈H:=⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩
 have hz (i : Fin (d*(d+1)/2)) : w4 d (zi.bit i)∈H:=by
   obtain ⟨l,rfl⟩:=(slots d).surjective i
   rcases l with p|j
   · rw [←zcQ]
     rw [commutatorElement_def]
     exact H.mul_mem (H.mul_mem (H.mul_mem (hx _) (hx _)) (H.inv_mem (hx _))) (H.inv_mem (hx _))
   · rw [←xsq]
     exact H.mul_mem (hx _) (hx _)
 have h2 (w : zi.ko (d*(d+1)/2)) : w4 d w∈H:=by
   obtain ⟨l,rfl⟩:=zi.Ql _ w
   rw [zi.zbd]
   exact zi.J7 H _ hz _
 let h0:=za.qP (form (vD d))
 have hb : Function.Surjective (h0.comp (jA d)):=by
   intro v
   obtain ⟨l,rfl⟩:=zi.Ql _ v
   change zi.K4 zi.bit l ∈ (h0.comp (jA d)).range
   apply zi.J7
   intro i
   exact ⟨FreeGroup.of i,by change h0 (FreeGroup.lift (JO d) (FreeGroup.of i))=_; rw [FreeGroup.lift_apply_of];rfl⟩
 intro v
 obtain ⟨u,hu⟩:=hb (h0 v)
 let h:=v*(jA d u)⁻¹
 have hh : h0 h=1:=by
   change h0 (v*(jA d u)⁻¹)=1
   rw [map_mul,map_inv,show h0 (jA d u)=h0 v from hu,mul_inv_cancel]
 have he : w4 d (.ofAdd h.fiber)=h:=za.ext (show 0=h.base from hh.symm) rfl
 have hm : h∈H:=he ▸ h2 (.ofAdd h.fiber)
 have h1:=H.mul_mem hm (show jA d u∈H from ⟨u,rfl⟩)
 change v∈H
 simpa [h] using h1
lemma wq : Nat.card (xE d)=2^(d+d*(d+1)/2):=by
 change Nat.card (za (form (vD d)))=_
 simp [za.card,zc.V,←pow_add]
lemma ZM : zd (xE d)=⊥ := by
 let h0:=za.qP (form (vD d))
 have hs : zb (xE d) ≤ h0.ker:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨v,rfl⟩
   change v.base+v.base=0
   exact qX _
 have hc : h0.ker ≤ Subgroup.center (xE d):=by
   rintro ⟨x,w⟩ h
   have hx : x=0:=h
   subst x
   exact za.wR _
 have hb (u : h0.ker) : u*u=1:=by
   obtain ⟨⟨x,w⟩,hx⟩:=u
   have he : x=0:=hx
   subst x
   apply SE_
   apply za.ext
   · simp
   · change w+w+form (vD d) 0 0=0
     rw [qX,map_zero];rfl
 apply k7 (wq d)
 · exact (xn.trans hs).trans hc
 · intro u
   exact SE_ (CA_ (fun z : h0.ker=>z.val) (hb ⟨u.val,hs (xn u.property)⟩))
end zh.zn
end
section
namespace zj
open scoped commutatorElement
lemma wL {G J ι : Type} [Group G] [Group J] (v : ι → G)
   (hgen : Subgroup.closure (Set.range v)=⊤) (π : G →* J) (hπ : Function.Surjective π) :
   Subgroup.closure (Set.range (π ∘ v))=⊤ := by
 rw [Set.range_comp,←MonoidHom.map_closure,hgen,Subgroup.map_top_of_surjective π hπ]
lemma jF {A ι : Type} [CommGroup A] [Finite A] [Fintype ι]
   (v : ι → A) (hgen : Subgroup.closure (Set.range v)=⊤) :
   Nat.card (powMonoidHom (α := A) 2).ker ≤ 2^(Fintype.card ι):=by
 classical
 let s:=powMonoidHom (α := A) 2
 let R:=s.range
 let π := QuotientGroup.mk' R
 have h3 : Nat.card s.ker=Nat.card (A ⧸ R):=by
   have h1:=s.ker.index_mul_card
   rw [Subgroup.index_ker] at h1
   have h2:=R.card_mul_index
   exact Nat.eq_of_mul_eq_mul_left (by exact Nat.card_pos : 0 < Nat.card R) (h1.trans h2.symm)
 let T:=Finset.univ.image (π ∘ v)
 have hc : Subgroup.closure (T:Set (A ⧸ R))=⊤ := by
   have h4 : (T : Set (A ⧸ R))=Set.range (π ∘ v):=by ext x; simp [T,Function.comp_def]
   rw [h4]; exact wL v hgen π (QuotientGroup.mk'_surjective R)
 have h0 : Group.rank (A ⧸ R) ≤ Fintype.card ι :=
   (Group.rank_le hc).trans (Finset.card_image_le.trans_eq (Finset.card_univ : (Finset.univ : Finset ι).card=_))
 have h5 (x : A ⧸ R) : x^2=1:=by
   obtain ⟨q,rfl⟩:=QS_ R x
   rw [←map_pow]
   exact (QuotientGroup.eq_one_iff _).mpr ⟨q,rfl⟩
 exact h3.le.trans ((Nat.le_of_dvd (Nat.two_pow_pos _) (card_dvd_exponent_pow_rank' _ h5)).trans
   (PLR_ (by decide) h0))
lemma xS {d : ℕ} {Y Q : Type} [Group Y] [Group Q] [Finite Y] [Finite Q]
   (f : Y →* Q) (hf : Function.Surjective f) (zav : ∀ x : f.ker,x*x=1)
   (hY : zy Y ≤ Subgroup.center Y) (g : FreeGroup (Fin d) →* Y) (hg : Function.Surjective g) :
   Nat.card Y ≤ Nat.card Q*2^(d*(d+1)/2):=by
 classical
 let u (i : Fin d):=g (FreeGroup.of i)
 have h5 : Subgroup.closure (Set.range u)=⊤ := wL _ (FreeGroup.closure_range_of _) g hg
 let T:=(i : Fin d) × Fin i.val
 let h0 (i : T) := ⁅u i.1,u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩ : Fin d)⁆
 let C:=Subgroup.closure (Set.range h0)
 have hc : C ≤ Subgroup.center Y:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨i,rfl⟩
   exact hY (zl (u i.1) (u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩ : Fin d))).property
 letI : C.Normal:=⟨fun x hx y=>by
   rw [Subgroup.mem_center_iff.mp (hc hx) y,mul_inv_cancel_right]; exact hx⟩
 let h9 : Group C:=inferInstance
 letI : CommGroup C:={ h9 with
   mul_comm:=fun a b=>SE_ (Subgroup.mem_center_iff.mp (hc b.property) a) }
 let w (i : T) : C:=⟨h0 i,Subgroup.subset_closure ⟨i,rfl⟩⟩
 have hb : Subgroup.closure (Set.range w)=⊤ := by
   apply Subgroup.map_injective C.subtype_injective
   rw [MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,C.range_subtype]
   rfl
 let π := QuotientGroup.mk' C
 let q := π ∘ u
 have hq:=wL u h5 π (QS_ C)
 have h1 (i j : Fin d) (h : j < i) : q i*q j=q j*q i:=by
   apply commutatorElement_eq_one_iff_mul_comm.mp
   change ⁅π (u i),π (u j)⁆=1
   rw [←map_commutatorElement]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨⟨i,⟨j.val,h⟩⟩,rfl⟩)
 have h2 : IsMulCommutative (Subgroup.closure (Set.range q)):=by
   apply Subgroup.isMulCommutative_closure
   rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
   rcases lt_trichotomy i j with h|h|h
   · exact (h1 _ _ h).symm
   · rw [h]
   · exact h1 _ _ h
 change Subgroup.closure (Set.range q)=⊤ at hq
 rw [hq] at h2
 let h3 : Group (Y ⧸ C):=inferInstance
 letI : CommGroup (Y ⧸ C):={ h3 with
   mul_comm:=fun a b=>CA_ Subtype.val (h2.is_comm.comm (⟨a,trivial⟩ : (⊤ : Subgroup (Y ⧸ C))) ⟨b,trivial⟩) }
 let ψ := π.comp f.ker.subtype
 let hd:=powMonoidHom (α := Y ⧸ C) 2
 let h7:=powMonoidHom (α := C) 2
 have h6 : ψ.range ≤ hd.ker:=by
   rintro _ ⟨x,rfl⟩
   change (ψ x)^2=1
   rw [←map_pow,pow_two,zav,map_one]
 let h4 (x : ψ.ker) : C:=⟨x.val.val,(QuotientGroup.eq_one_iff _).mp x.property⟩
 let κ (x : ψ.ker) : h7.ker:=⟨h4 x,by
   apply SE_
   change x.val.val^2=1
   rw [pow_two]
   exact CA_ Subtype.val (zav x.val)⟩
 have h8 : Function.Injective κ := fun x y h=>SE_ (SE_ (CA_ (fun z : h7.ker=>z.val.val) h))
 have hk:=(CI_ κ h8).trans (jF w hb)
 have hi:=(CI_ (Subgroup.inclusion h6) (Subgroup.inclusion_injective h6)).trans
   (jF q hq)
 have he : Nat.card f.ker=Nat.card ψ.range*Nat.card ψ.ker:=by
   rw [←Subgroup.index_ker,Subgroup.index_mul_card]
 have ha : d+Fintype.card T=d*(d+1)/2:=by
   change d+Fintype.card (Σ i : Fin d,Fin i.val)=_
   rw [Fintype.card_sigma]
   simp only [Fintype.card_fin]
   rw [Fin.sum_univ_eq_sum_range (fun i=>i),Nat.add_comm,←Finset.sum_range_succ,Finset.sum_range_id]
   simp only [Nat.add_sub_cancel,Nat.mul_comm]
 calc
   _=Nat.card Q*Nat.card f.ker:=by
     rw [←f.ker.index_mul_card,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf,Subgroup.card_top]
   _ ≤ Nat.card Q*(2^Fintype.card (Fin d)*2^Fintype.card T):=MLL_ _ (he.le.trans (Nat.mul_le_mul hi hk))
   _=_:=by rw [←pow_add,Fintype.card_fin,ha]
end zj
end
section
namespace zj
open scoped commutatorElement
lemma kn {d : ℕ} {Y Q : Type} [Group Y] [Group Q] [Finite Y] [Finite Q]
   (f : Y →* Q) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center Y)
   (zav : ∀ x : f.ker,x*x=1) (hY : zy Y ≤ Subgroup.center Y)
   (hQ : ∀ q : Q,q*q ∈ zy Q)
   (g : FreeGroup (Fin d) →* Y) (hg : Function.Surjective g) :
   Nat.card Y ≤ 2^(d+d*(d+1)/2):=by
 classical
 have h6:=q7 f hf 1
 change (zy Y).map f=zy Q at h6
 have h0 (y : Y) : ∃ w ∈ zy Y,∃ k ∈ f.ker,y*y=w*k:=by
   obtain ⟨w,hw,he⟩:=(show f (y*y)∈(zy Y).map f by rw [h6,map_mul]; exact hQ _)
   refine ⟨w,hw,w⁻¹*(y*y),?_,(mul_inv_cancel_left w _).symm⟩
   change f (w⁻¹*(y*y))=1
   rw [map_mul,map_inv,he,inv_mul_cancel]
 have h7 (y : Y) : y*y∈Subgroup.center Y:=by
   obtain ⟨w,hw,k,h9,e⟩:=h0 y
   rw [e]
   exact (Subgroup.center Y).mul_mem (hY hw) (hk h9)
 have hh:=yr.Q6 hY h7
 let Z : Subgroup Y:={
   carrier:={v | v∈Subgroup.center Y ∧ v*v=1}
   one_mem' := ⟨(Subgroup.center Y).one_mem,one_mul _⟩
   mul_mem' := by
     rintro u v ⟨hu,hs⟩ ⟨hv,ht⟩
     refine ⟨(Subgroup.center Y).mul_mem hu hv,?_⟩
     change (u*v)*(u*v)=1
     have hd:=(show Commute u v from (Subgroup.mem_center_iff.mp hv u)).mul_pow 2
     simpa only [pow_two,hs,ht,one_mul] using hd
   inv_mem' := by rintro u ⟨hu,hs⟩; exact ⟨(Subgroup.center Y).inv_mem hu,by rw [←mul_inv_rev,hs,inv_one]⟩ }
 have hc (y : Y) : y*y∈Z:=by
   obtain ⟨w,hw,k,h9,e⟩:=h0 y
   have h1 : w∈Z:=⟨hY hw,hh w hw⟩
   have h2 : k∈Z:=⟨hk h9,CA_ Subtype.val (zav ⟨k,h9⟩)⟩
   exact e ▸ Z.mul_mem h1 h2
 letI : Z.Normal:=⟨fun x hx y=>by
   rw [Subgroup.mem_center_iff.mp hx.1 y,mul_inv_cancel_right]; exact hx⟩
 let π := QuotientGroup.mk' Z
 have hπ := QS_ Z
 have h8 (q : Y ⧸ Z) : q^2=1:=by
   obtain ⟨y,rfl⟩:=hπ q
   rw [←map_pow]
   exact (QuotientGroup.eq_one_iff _).mpr (by rw [pow_two]; exact hc _)
 have h3 (q : Y ⧸ Z) : q⁻¹=q:=inv_eq_of_mul_eq_one_left (by have e:=h8 q; rwa [pow_two] at e)
 let h4 : Group (Y ⧸ Z):=inferInstance
 letI : CommGroup (Y ⧸ Z):={ h4 with
   mul_comm:=fun a b=>by rw [←h3 (a*b),mul_inv_rev,h3,h3] }
 let v (i : Fin d):=(π.comp g) (FreeGroup.of i)
 have hb : Subgroup.closure (Set.range v)=⊤ := by
   change Subgroup.closure (Set.range ((π.comp g) ∘ FreeGroup.of))=⊤
   rw [Set.range_comp,←MonoidHom.map_closure,FreeGroup.closure_range_of,
     Subgroup.map_top_of_surjective (π.comp g) (show Function.Surjective (π.comp g) from hπ.comp hg)]
 let T:=Finset.univ.image v
 have ht : (T : Set (Y ⧸ Z))=Set.range v:=by ext x; simp [T]
 have hr : Group.rank (Y ⧸ Z) ≤ d:=(Group.rank_le (show Subgroup.closure (T:Set (Y ⧸ Z))=⊤ by rw [ht,hb])).trans
   (Finset.card_image_le.trans_eq (by simp))
 have h5 : Nat.card (Y ⧸ Z) ≤ 2^d:=(Nat.le_of_dvd (Nat.two_pow_pos _)
   (card_dvd_exponent_pow_rank' _ h8)).trans (PLR_ (by decide) hr)
 have ha (k : π.ker) : k*k=1:=by
   apply SE_
   have hZ : k.val∈Z:=(QuotientGroup.eq_one_iff _).mp k.property
   exact hZ.2
 exact (xS π hπ ha hY g hg).trans
   ((MLR_ _ h5).trans_eq (pow_add _ _ _).symm)
end zj
end
section
namespace zh.zn
open zf
open zj (zX)
variable {d : ℕ} {Q : Type} [Group Q]
variable (π : FreeGroup (Fin d) →* Q)
def z8 (c : zr Q) : FreeGroup (Fin d) →* c.Twist :=
 FreeGroup.lift (fun i=>(π (FreeGroup.of i),0))
lemma wT (c : zr Q) (w : FreeGroup (Fin d)) : (z8 π c w).1=π w:=by
 have he : c.zK.comp (z8 π c)=π := FreeGroup.ext_hom _ _ (fun i=>by
   exact congrArg (fun z : c.Twist=>z.1) (FreeGroup.lift_apply_of (β := c.Twist) (f:=fun j : Fin d=>((π (FreeGroup.of j),0) : c.Twist)) (x:=i)))
 exact DFunLike.congr_fun he w
lemma jV (c : zr Q) (u v : FreeGroup (Fin d)) :
   (z8 π c (u*v)).2=(z8 π c u).2+(z8 π c v).2+c.val (π u) (π v):=by
 rw [map_mul]
 change _+_+c.val (z8 π c u).1 (z8 π c v).1=_
 rw [wT,wT]
def Yd (c : zr Q) : π.ker →* zj.zX where
 toFun w := .ofAdd (z8 π c w.val).2
 map_one' := CA_ (fun z : c.Twist=>Multiplicative.ofAdd z.2) (z8 π c).map_one
 map_mul' u v:=by
   change (z8 π c (u.val*v.val)).2=(z8 π c u.val).2+(z8 π c v.val).2
   rw [jV,show π u.val=1 from u.property,c.norm_left,add_zero]
def qo (c : zr Q) : zs π :=
 ⟨Yd π c,by
   intro g w
   have h : z8 π c w.val ∈ c.zK.ker:=(wT π c w.val).trans w.property
   have hc:=Subgroup.mem_center_iff.mp (c.vo h) (z8 π c g)
   change Multiplicative.ofAdd (z8 π c (g*w.val*g⁻¹)).2=Multiplicative.ofAdd (z8 π c w.val).2
   rw [map_mul,map_mul,map_inv,hc,mul_inv_cancel_right]⟩
def qI (s : Q → FreeGroup (Fin d)) (hs : ∀x,π (s x)=x) (x y : Q) : π.ker :=
 ⟨s x*s y*(s (x*y))⁻¹,by change π _=1;rw [map_mul,map_mul,map_inv,hs,hs,hs,mul_inv_cancel]⟩
lemma Qc (s : Q → FreeGroup (Fin d)) (hs : ∀x,π (s x)=x) (c : zr Q) (x y : Q) :
   (z8 π c (s x)).2+(z8 π c (s y)).2+c.val x y =
     ((qo π c).val (qI π s hs x y)).toAdd+(z8 π c (s (x*y))).2:=by
 have h : s x*s y=(qI π s hs x y).val*s (x*y):=by simp [qI]
 have he:=CA_ (fun z : FreeGroup (Fin d)=>(z8 π c z).2) h
 change _=(z8 π c (qI π s hs x y).val).2+(z8 π c (s (x*y))).2
 simpa only [jV,hs,show π (qI π s hs x y).val=1 from (qI π s hs x y).property,
   c.norm_left,add_zero] using he
lemma kT [Finite Q] (hπ : Function.Surjective π) : q4 Q ≤ j4 π := by
 classical
 let s (x : Q) : FreeGroup (Fin d):=if x=1 then 1 else (hπ x).choose
 have hs (x : Q) : π (s x)=x:=by
   dsimp only [s];split
   · rename_i h;rw [h,map_one]
   · exact (hπ x).choose_spec
 let h3 (x : qf Q):=((Submodule.Quotient.mk_surjective (LinearMap.range (zD Q))) x).choose
 let f (x : qf Q):=qo π (va (h3 x))
 have hf : Function.Injective f:=by
   intro x y he
   let c:=va (h3 x)
   let h:=va (h3 y)
   let t (z : Q):=(z8 π c (s z)).2 - (z8 π h (s z)).2
   have ht : t 1=0:=by simp only [t,s];exact sub_self (0:Bit)
   have h4 (u v : Q) : t v+t (u*v)+t u=c.val u v-h.val u v:=by
     have hc:=Qc π s hs c u v
     have hh:=Qc π s hs h u v
     have he' : (qo π c).val (qI π s hs u v)=
       (qo π h).val (qI π s hs u v) :=
       CA_ (fun a : zs π => a.val (qI π s hs u v)) he
     rw [he'] at hc
     dsimp only [t]
     linear_combination (norm:=(ring_nf; simp [show (2:Bit)=0 by decide])) hc-hh
   have hb : (Submodule.Quotient.mk (h3 x) : qf Q)=Submodule.Quotient.mk (h3 y):=by
     apply (Submodule.Quotient.eq _).mpr
     refine ⟨⟨t,ht⟩,?_⟩
     apply SE_
     apply SE_
     funext u v
     exact h4 u v
   exact ((Submodule.Quotient.mk_surjective (LinearMap.range (zD Q))) x).choose_spec.symm.trans
     (hb.trans ((Submodule.Quotient.mk_surjective (LinearMap.range (zD Q))) y).choose_spec)
 let _ : Finite (zB Q):=Finite.of_injective (fun a : zB Q=>a.val.val) (fun _ _ e=>SE_ (SE_ e))
 let _ : Finite (qf Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (LinearMap.range (zD Q)))
 let _:=Fintype.ofFinite (qf Q)
 let _:=Fintype.ofFinite (Additive (zs π))
 have h0:=CI_ (fun x=>Additive.ofMul (f x)) (Additive.ofMul.injective.comp hf)
 have h2 := Module.card_eq_pow_finrank (K:=Bit) (V:=qf Q)
 have h1 := Module.card_eq_pow_finrank (K:=Bit) (V:=Additive (zs π))
 rw [←Nat.card_eq_fintype_card,ZMod.card] at h2 h1
 rw [h2,h1] at h0
 exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h0
end zh.zn
end
section
namespace zh.zn
open zj ze.zc
variable {d s m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma kK (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) :
   Nat.card (xM π ⧸ zd (xM π)) ≤ 2^(d+d*(d+1)/2):=by
 have hp:=v8 π hπ
 rw [hQ,←pow_add] at hp
 let _ : Finite (xM π):=Nat.finite_of_card_ne_zero (hp ▸ Nat.ne_of_gt (Nat.two_pow_pos _))
 let Y:=xM π ⧸ zd (xM π)
 let p:=QuotientGroup.mk' (zd (xM π))
 let q:=QuotientGroup.mk' (zb Y)
 obtain ⟨hc,hb⟩:=qJ (xM π)
 have h0 : q.ker ≤ Subgroup.center Y:=(QuotientGroup.ker_mk' _).le.trans hc
 have h1 (u : q.ker) : u*u=1:=by
   apply SE_
   exact CA_ (fun v : zb Y=>v.val) (hb ⟨u.val,(QuotientGroup.ker_mk' _).le u.property⟩)
 have hx (u : Y ⧸ zb Y) : u*u ∈ zy (Y ⧸ zb Y):=by
   obtain ⟨w,rfl⟩:=QS_ (zb Y) u
   rw [←map_mul,show q (w*w)=1 from (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)]
   exact Subgroup.one_mem _
 let g:=p.comp (QuotientGroup.mk' (z7 π))
 exact kn q (QS_ _) h0 h1
   ((qw Y).trans hc) hx g ((QS_ _).comp (QS_ _))
end zh.zn
end
section
namespace zh.zn
open zj (zX)
variable {d r m : ℕ} {Q : Type} [Group Q] [Finite Q]
def kL (π : FreeGroup (Fin d) →* Q) (a : zs π) : Subgroup (FreeGroup (Fin d)) :=
 a.val.ker.map π.ker.subtype
instance (π : FreeGroup (Fin d) →* Q) (a : zs π) : (kL π a).Normal where
 conj_mem:=by
   rintro _ ⟨w,hw,rfl⟩ g
   exact ⟨zT π g w,(a.property g w).trans hw,rfl⟩
omit [Finite Q] in
lemma Ki (π : FreeGroup (Fin d) →* Q) (a : zs π) (hn : a≠1) :
   Function.Surjective a.val:=by
 classical
 have h : ∃ w,a.val w≠1:=by
   by_contra! he
   exact hn (SE_ (MonoidHom.ext he))
 obtain ⟨w,hw⟩:=h
 intro b
 rcases (show ∀b : zX,b=1 ∨ b=Multiplicative.ofAdd 1 by decide) b with rfl|rfl
 · exact ⟨1,a.val.map_one⟩
 · exact ⟨w,((show ∀b : zX,b=1 ∨ b=Multiplicative.ofAdd 1 by decide) _).resolve_left hw⟩
omit [Finite Q] in
lemma JI (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (a : zs π) (ha : a≠1) :
   Nat.card (FreeGroup (Fin d) ⧸ kL π a)=2*Nat.card Q:=by
 rw [←Subgroup.index_eq_card,kL,Subgroup.index_map_subtype,Subgroup.index_ker,Subgroup.index_ker,
   MonoidHom.range_eq_top.mpr (Ki π a ha),MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,
   Subgroup.card_top]
 exact CA_ (·*Nat.card Q) (Nat.card_zmod 2)
end zh.zn
end
section
namespace zh.zn
open zf
open zj (zX)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
def Kk (π : FreeGroup (Fin d) →* Q) (c : zr Q) (L : FreeGroup (Fin d) →* c.Twist)
   (hL : c.zK.comp L=π) : FreeGroup (Fin d) →* zj.zX where
 toFun u := .ofAdd ((z8 π c u).2-(L u).2)
 map_one' := by rw [map_one,map_one];exact sub_self (0 : Bit)
 map_mul' u v:=by
   have base (w : FreeGroup (Fin d)) : (L w).1=π w:=DFunLike.congr_fun hL w
   change (z8 π c (u*v)).2-(L (u*v)).2=(z8 π c u).2-(L u).2+((z8 π c v).2-(L v).2)
   rw [jV,map_mul]
   change _-((L u).2+(L v).2+c.val (L u).1 (L v).1)=_
   rw [base,base];abel
lemma Wi (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π) (hm : Nat.card Q=2^m)
   (hd : Nat.card (Q ⧸ frattini Q)=2^d) (c : zr Q) (L : FreeGroup (Fin d) →* c.Twist)
   (hL : c.zK.comp L=π) (w : π.ker) : ((qo π c).val w).toAdd=(L w.val).2 :=
 sub_eq_zero.mp (show (z8 π c w.val).2-(L w.val).2=0 from
   jC π hπ hm hd (Kk π c L hL) w.property)
def Vb (Q : Type) [Group Q] : zr Q :=
 ⟨0,fun _=>rfl,fun _=>rfl,fun _ _ _=>by simp [vl]⟩
def yS : Q →* (Vb Q).Twist where
 toFun x:=(x,0)
 map_one' := rfl
 map_mul' x y:=Prod.ext rfl (by change (0:Bit)=0+0+0;simp)
lemma v2 (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hm : Nat.card Q=2^m) (hd : Nat.card (Q ⧸ frattini Q)=2^d) :
   Function.Surjective (fun x : qf Q=>qo π (z0 x)):=by
 classical
 intro a
 by_cases he : a=1
 · subst a
   obtain ⟨x,e,he⟩:=wj (Vb Q)
   let L:=(e.toMonoidHom.comp yS).comp π
   have hL : (z0 x).zK.comp L=π :=
     MonoidHom.ext (fun u=>he (yS (π u)))
   refine ⟨x,SE_ (MonoidHom.ext (fun w => ?_))⟩
   change ((qo π (z0 x)).val w).toAdd=0
   rw [Wi π hπ hm hd _ L hL w]
   have h : L w.val=1:=by change (e.toMonoidHom.comp yS) (π w.val)=1;rw [show π w.val=1 from w.property,map_one]
   exact CA_ (fun z : (z0 x).Twist=>z.2) h
 · let N:=kL π a
   let E:=FreeGroup (Fin d) ⧸ N
   let p:=QuotientGroup.mk' N
   let k : E →* Q:=QuotientGroup.lift N π (fun _ ⟨w,_,h⟩=>h ▸ w.property)
   have hk : Function.Surjective k:=fun y=>by obtain ⟨w,rfl⟩:=hπ y;exact ⟨p w,rfl⟩
   have hE : Nat.card E=2^(m+1):=(JI π hπ a he).trans (by rw [hm,pow_succ,Nat.mul_comm])
   have hc : Nat.card k.ker=2:=by simpa using qy Nat.prime_two hE hm k hk
   obtain ⟨x,e,hx⟩:=w6 k hk (qD.vn k.ker hc) hc
   let L:=e.toMonoidHom.comp p
   have hL : (z0 x).zK.comp L=π := MonoidHom.ext (fun u=>hx (p u))
   refine ⟨x,SE_ (MonoidHom.ext (fun w => ?_))⟩
   change ((qo π (z0 x)).val w).toAdd=(a.val w).toAdd
   rw [Wi π hπ hm hd _ L hL w]
   have hz : (L w.val).2=0 ↔ (a.val w).toAdd=0:=by
     have hb : (L w.val).1=1:=(DFunLike.congr_fun hL w.val).trans w.property
     have hl : (L w.val).2=0 ↔ L w.val=1:=⟨fun h=>Prod.ext hb h,fun h=>CA_ (fun z : (z0 x).Twist=>z.2) h⟩
     rw [hl,show L w.val=1 ↔ p w.val=1 from ⟨fun h=>e.injective (h.trans e.map_one.symm),fun h=>by change e (p w.val)=1;rw [h,e.map_one]⟩]
     change (QuotientGroup.mk' N) w.val=1 ↔ _
     rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
     constructor
     · rintro ⟨v,hv,h⟩
       have h0 : v=w:=SE_ h
       exact h0 ▸ hv
     · exact fun h=>⟨w,h,rfl⟩
   rcases xb (L w.val).2 with h|h
   · exact h.trans (hz.mp h).symm
   · exact h.trans ((xb (a.val w).toAdd).resolve_left (fun z=>by have:=hz.mpr z;rw [h] at this;exact (by decide : (1:Bit)≠0) this)).symm
lemma vV (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hm : Nat.card Q=2^m) (hd : Nat.card (Q ⧸ frattini Q)=2^d) : q4 Q=j4 π := by
 apply le_antisymm (kT π hπ)
 let _ : Finite (zB Q):=Finite.of_injective (fun a : zB Q=>a.val.val) (fun _ _ e=>SE_ (SE_ e))
 let _ : Finite (qf Q):=Finite.of_surjective _ (Submodule.Quotient.mk_surjective (LinearMap.range (zD Q)))
 let _:=Fintype.ofFinite (qf Q)
 let _:=Fintype.ofFinite (Additive (zs π))
 have h0:=Nat.card_le_card_of_surjective _ (v2 π hπ hm hd)
 change Nat.card (Additive (zs π)) ≤ Nat.card (qf Q) at h0
 have h1 := Module.card_eq_pow_finrank (K:=Bit) (V:=qf Q)
 have h2 := Module.card_eq_pow_finrank (K:=Bit) (V:=Additive (zs π))
 rw [←Nat.card_eq_fintype_card,ZMod.card] at h1 h2
 rw [h1,h2] at h0
 exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h0
end zh.zn
end
section
namespace zh.zn
open ze ze.zc zj
def atBit {d : ℕ} (i : Fin d) : zi.ko d →* zX where
 toFun w := .ofAdd (w.toAdd i)
 map_one' := rfl
 map_mul' _ _:=rfl
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma VD (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π) (hm : Nat.card Q=2^m)
   (hd : Nat.card (Q ⧸ frattini Q)=2^d) :
   ∃ h : xM π →* xE d,Function.Surjective h:=by
 let F:=jA d
 let h2:=za.qP (form (vD d))
 have h1 (w : π.ker) : (F w.val).base=0:=by
   funext j
   exact jC π hπ hm hd ((atBit j).comp (h2.comp F)) w.property
 have h3 (w : π.ker) : F w.val ∈ Subgroup.center (xE d):=by
   have h : (⟨0,(F w.val).fiber⟩ : xE d)=F w.val:=za.ext (h1 w).symm rfl
   exact h ▸ za.wR _
 let h0 (j : Fin (d*(d+1)/2)) : π.ker →* zX:={
   toFun w := .ofAdd ((F w.val).fiber j)
   map_one' := CA_ (fun v : xE d=>Multiplicative.ofAdd (v.fiber j)) F.map_one
   map_mul' u v:=by
     change (F (u.val*v.val)).fiber j=(F u.val).fiber j+(F v.val).fiber j
     rw [map_mul,za.Vy,h1 u,map_zero];simp }
 have h4 (j : Fin (d*(d+1)/2)) (g : FreeGroup (Fin d)) (w : π.ker) :
     h0 j (zT π g w)=h0 j w:=by
   change Multiplicative.ofAdd ((F (g*w.val*g⁻¹)).fiber j)=_
   rw [map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (h3 w) (F g),mul_inv_cancel_right]
   rfl
 have hN : z7 π ≤ F.ker:=by
   rintro _ ⟨w,hw,rfl⟩
   apply za.ext (h1 w)
   funext j
   let a : zs π := ⟨h0 j,h4 j⟩
   exact CA_ (fun v : Multiplicative (Z6 π)=>v.toAdd (Additive.ofMul a)) (show vW π w=1 from hw)
 let h : xM π →* xE d:=QuotientGroup.lift _ F hN
 refine ⟨h,fun z => ?_⟩
 obtain ⟨w,rfl⟩:=KV d z
 exact ⟨QuotientGroup.mk' _ w,rfl⟩
lemma Zg (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hm : Nat.card Q=2^m) (hd : Nat.card (Q ⧸ frattini Q)=2^d) :
   Nonempty ((xM π ⧸ zd (xM π)) ≃* xE d):=by
 obtain ⟨h,hh⟩:=VD π hπ hm hd
 have hN : zd (xM π) ≤ h.ker:=(Subgroup.map_eq_bot_iff _).mp
   ((qx h hh).trans (ZM d))
 let g:=QuotientGroup.lift _ h hN
 have hg : Function.Surjective g:=fun z=>by obtain ⟨x,rfl⟩:=hh z;exact ⟨QuotientGroup.mk' _ x,rfl⟩
 have h0:=kK π hπ hm
 rw [←wq d] at h0
 have hc:=v8 π hπ
 rw [hm,←pow_add] at hc
 let _ : Finite (xM π):=Nat.finite_of_card_ne_zero (hc ▸ Nat.ne_of_gt (Nat.two_pow_pos _))
 exact ⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).2
   ⟨hg,le_antisymm h0 (Nat.card_le_card_of_surjective g hg)⟩)⟩
lemma Zr (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   {s : ℕ} (hQ : Nat.card Q=2^(d+s)) (hd : Nat.card (Q ⧸ frattini Q)=2^d) :
   zf.q4 Q+s=d*(d+1)/2+xq π := by
 obtain ⟨e⟩:=Zg π hπ hQ hd
 have h:=(zd (xM π)).card_eq_card_quotient_mul_card_subgroup
 rw [v8 π hπ,hQ,(Nat.card_congr e.toEquiv).trans (wq d),yw π hπ hQ,←pow_add,←pow_add] at h
 have h' := Nat.pow_right_injective (by decide : 2 ≤ 2) h
 rw [vV π hπ hQ hd]
 omega
end zh.zn
end
namespace zv
def qS (d s t : ℕ):=s+t-d/2
def zN (d s t : ℕ) :=
 let w:=t-(d/2-1000)
 let U:=2*qS d s t+12
 (2*s+1)*w*(s+w)+50*U*(U+1)
lemma Ww {d s t : ℕ} (hd : 2000 ≤ d) :
   let Δ := qS d s t
   zN d s t ≤ 3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=by
 dsimp only
 let Δ := qS d s t
 let w:=t-(d/2-1000)
 have hc : (2*s+1)*w*(s+w) ≤ 3*(Δ+1001)^3:=by
   by_cases h : w=0
   · simp [h]
   · have hh : s+w ≤ Δ+1001:=by dsimp [w,Δ,qS] at *; omega
     have h0 : 2*s+1 ≤ 3*(Δ+1001):=by omega
     have h1 := Nat.mul_le_mul (Nat.mul_le_mul h0 (show w≤Δ+1001 by omega)) hh
     nlinarith only [h1]
 change _+50*(2*Δ+12)*(2*Δ+12+1) ≤ _
 exact Nat.add_le_add_right hc _
end zv

section
namespace zv.vO
open zf zf.zr zf.zx CategoryTheory
open zj (zd ql)
open zh zh.zn ze.zc
variable {d s : ℕ} (R : Y6 d s)
lemma KE (i : ℕ) (x : kH R) : height (xz d s) i x ≤ (2*s+1)*s+2*s*i:=by
 by_cases hi : i=x.depth
 · subst i
   have hb : zd x.group ≤ x.xu.ker:=by
     intro u hu
     have h : x.xu u∈zd R.group:=ql x.xu x.onto ⟨u,hu,rfl⟩
     rwa [R.jz] at h
   have he : x.xu.ker=zd x.group:=le_antisymm x.deep hb
   have h0:=qy Nat.prime_two x.size R.size x.xu x.onto
   rw [he] at h0
   simpa only [height,if_true] using qH.Qs x.size (J9 x R.jz R.width)
     h0 (qK R.elementary x) (R.onto.comp x.onto) (vR R.elementary R.ker_eq x)
 · simp [height,hi]
lemma WZ (i : ℕ) (x : kH R) : (qA i x).card ≤ 2^(xz d s+height (xz d s) i x):=by
 by_cases hi : i=x.depth
 · subst i;rw [wa];exact Y2 _ _
 · classical
   simp [qA,hi]
lemma zaS (i : ℕ) {x y : kH R} (hy : y∈qA i x) :
   height (xz d s) (i+1) y ≤ height (xz d s) i x+y.gain ∧
   (y.exceptional=false → height (xz d s) (i+1) y+1 ≤ height (xz d s) i x) ∧
   0 < height (xz d s) i x:=by
 obtain ⟨hi,z,hz⟩:=jy.mp hy
 have hb:=Wv R x z
 have h:=Yb hy hb (fun a he=>kw R x a (he ▸ Submodule.zero_mem _))
 exact ⟨h.1,h.2,by simpa [height,hi] using Nat.sub_pos_of_lt hb⟩
lemma Qo : Nat.card (R.group ⧸ frattini R.group)=2^d:=by
 have he:=QuotientGroup.quotientKerEquivOfSurjective R.elementary R.onto
 have h:=(Nat.card_congr he.toEquiv).trans (xK d)
 rwa [R.ker_eq,←zA R.size] at h
lemma J0 (π : FreeGroup (Fin d) →* R.group) (hπ : Function.Surjective π) :
   height (xz d s) 0 (j6 R.size)=xq π := by
 have h:=Zr π hπ R.size (Qo R)
 have hs:=jI R.elementary R.onto R.ker_eq R.jz R.width (j6 R.size)
 rw [show height (xz d s) 0 (j6 R.size)=q4 R.group-(d*(d+1)/2-s) by simp [height,j6,xz];rfl]
 omega
lemma zam (π : FreeGroup (Fin d) →* R.group) (hπ : Function.Surjective π)
   {t Δ : ℕ} (hd : 10000 ≤ d) (hs : s ≤ d) (hΔ : 1000*Δ ≤ d+1000) (ht : 2*(s+t) ≤ d+2*Δ+1) :
   let w:=t-(d/2-1000)
   let U:=2*Δ+12
   (qn R.group (d+s) t).ncard ≤
     (d+3)^t*2^(t*(xz d s+xq π)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 dsimp only
 have h:=Zv qA (height (xz d s)) (fun _ _ y=>y.gain) (loss R)
   (b:=xz d s) hd hs hΔ ht (fun i _ x=>KE R i x) (fun i _ x=>WZ R i x)
   (fun i _ x y hy=>(zaS R i hy).1)
   (fun i _ x y hy=>zbJ i hy R.elementary R.onto R.ker_eq)
   (fun i _ x=>Y8 R i x) (fun i _ x=>zaK R x (by omega)) (fun i _ x r j=>JT R (r:=r) (j:=j) x)
   (j6 R.size)
 rw [J0 R π hπ] at h
 exact (Jf R.size t).trans h
lemma Xg (π : FreeGroup (Fin d) →* R.group) (hπ : Function.Surjective π)
   (hν : xq π=0) (j : ℕ) : qn R.group (d+s) (j+1)=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro _ ⟨G,hG,⟨f,hf,hk⟩,_⟩
 exact kN π hπ R.size hν j hG f hf hk
end zv.vO
end
section
namespace zv.vO
open zf zf.zr zf.zx CategoryTheory
open zj (zd)
open zh zh.zn ze.zc
open scoped commutatorElement
lemma Q5 (Q : Type) [Group Q] [Finite Q] {m : ℕ} (hQ : Nat.card Q=2^m) (t : ℕ) :
   (qn Q m t).Finite:=by
 classical
 let v:=j6 hQ
 apply (kV zay qA t 0 v).finite_toSet.subset
 rintro _ ⟨G,hG,⟨f,hf,hk⟩,rfl⟩
 exact JF t v hG f hf hk
end zv.vO
end
section
namespace vI
open zj (zd)
open zh.zn (qJ qj)
open ze.zc
variable {P : Type} [Group P] [Finite P]
lemma QH {m : ℕ} (hm : Nat.card P=2^m) :
   ∃ e : P ⧸ frattini P ≃* (P ⧸ zd P) ⧸ frattini (P ⧸ zd P),∀ x : P,
     e (QuotientGroup.mk' (frattini P) x) =
     QuotientGroup.mk' (frattini (P ⧸ zd P)) (QuotientGroup.mk' (zd P) x):=by
 let π := QuotientGroup.mk' (zd P)
 let φ := (QuotientGroup.mk' (frattini (P ⧸ zd P))).comp π
 have hπ := QS_ (zd P)
 obtain ⟨b,hb⟩:=((IsPGroup.of_card hm).to_quotient (zd P)).exists_card_eq
 have h0 : (frattini P).map π=frattini (P ⧸ zd P):=by
   rw [zA hm,zA hb]
   exact zi.zE π hπ
 have hk : π.ker ≤ frattini P:=by
   rw [QuotientGroup.ker_mk',zA hm]
   exact qj P
 have he : φ.ker=frattini P:=by
   change (((QuotientGroup.mk' (frattini (P ⧸ zd P))).comp π).ker)=_
   rw [←MonoidHom.comap_ker,QuotientGroup.ker_mk',←h0,Subgroup.comap_map_eq_self hk]
 let e:=(QuotientGroup.quotientMulEquivOfEq he.symm).trans
   (QuotientGroup.quotientKerEquivOfSurjective φ ((QS_ _).comp hπ))
 exact ⟨e,fun _=>rfl⟩
lemma kA {m d s : ℕ} (hm : Nat.card P=2^m)
   (hd : (frattini P).index=2^d) (hs : Nat.card (frattini (P ⧸ zd P))=2^s) :
   ∃ B : zk.V d →+ zk.V d →+ zk.V s,
     Nonempty (ze.za B ≃* (P ⧸ zd P)):=by
 classical
 obtain ⟨b,hb⟩:=((IsPGroup.of_card hm).to_quotient (zd P)).exists_card_eq
 have st:=qJ P
 dsimp only at st
 rw [←zA hb] at st
 obtain ⟨e,_⟩:=QH hm
 obtain ⟨w⟩:=zC st.2 hs
 have h0 : Nat.card ((P ⧸ zd P) ⧸ frattini (P ⧸ zd P))=2^d :=
   (Nat.card_congr e.toEquiv).symm.trans hd
 have hz (x : (P ⧸ zd P) ⧸ frattini (P ⧸ zd P)) : x*x=1:=by
   obtain ⟨y,rfl⟩:=QS_ (frattini (P ⧸ zd P)) x
   rw [←map_mul]
   apply (QuotientGroup.eq_one_iff _).mpr
   rw [zA hb]
   exact Subgroup.subset_closure ⟨y,rfl⟩
 obtain ⟨vQ⟩:=zC hz h0
 let S:=Kp (frattini (P ⧸ zd P)) st.1 w vQ
 obtain ⟨σ,B,hσ,h1⟩:=S.jm
 exact ⟨B,⟨S.Wy σ B hσ h1⟩⟩
end vI
end
section
namespace z6
open CategoryTheory
abbrev qm (n : ℕ):=JR.y5 n
noncomputable instance (n : ℕ) : Finite (qm n):=(JR.vN n).to_subtype
noncomputable def zI {n : ℕ} (c : qm n) : FG_:=c.property.choose
lemma jG {n : ℕ} (c : qm n) : Nat.card (zI c)=n:=c.property.choose_spec.1
end z6
end
section
namespace vI
open z6 zv zv.vO
open zj (zd)
open ze.zc
open scoped Classical
def zG (m d : ℕ) : Prop :=
 1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d
noncomputable def z2 {m : ℕ} (c : qm (2^m)) :=
 Nat.log 2 (frattini (zI c)).index
def zS (m d s : ℕ):={c : qm (2^m) //
 (frattini (zI c)).index=2^d ∧
 Nat.card (frattini (zI c ⧸ zd (zI c)))=2^s}
noncomputable instance (m d s : ℕ) : Fintype (zS m d s):=by
 unfold zS
 exact Fintype.ofFinite _
end vI
end
section
namespace zj
open zi
open scoped commutatorElement
variable {G : Type*} [Group G] {q n s : ℕ}
def z4 (i : Fin q) : Fin (n+q):=Fin.natAdd n i
def qC (i : Fin n) : Fin (n+q):=Fin.castAdd q i
end zj
end
section
namespace zk
open zj (W z4 qC)
open scoped Matrix
def zo {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (x : V d) (w : V t) : K :=
 x ⬝ᵥ M.mulVec w
def zz {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (F : Q d t) : Prop :=
 ∀ x y z : V d,zo M x (QuadraticMap.polar F y z) =
   zo M y (QuadraticMap.polar F x z) - zo M z (QuadraticMap.polar F x y)
lemma xY {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (i : Fin d) (w : V t) :
   zo M (qh i) w=M.mulVec w i:=by
 simp [zo,qh,dotProduct,Pi.single_apply]
def qT {q s : ℕ} (v : Equiv.Perm (Fin (q+s))) (w : V (q+s)) : W q s :=
 (fun i=>w (v (finSumFinEquiv (.inl i))),fun j=>w (v (finSumFinEquiv (.inr j))))
def vF {q s : ℕ} (v : Equiv.Perm (Fin (q+s))) : W q s →ₗ[K] V (q+s) where
 toFun p:=fun j=>Sum.elim p.1 p.2 (finSumFinEquiv.symm (v.symm j))
 map_add' x y:=by funext j; simp only [Pi.add_apply,Pi.smul_apply]; cases finSumFinEquiv.symm (v.symm j) <;> rfl
 map_smul' c x:=by funext j; simp only [Pi.add_apply,Pi.smul_apply]; cases finSumFinEquiv.symm (v.symm j) <;> rfl
lemma yT {q s : ℕ} (v : Equiv.Perm (Fin (q+s))) (w : V (q+s)) :
   vF v (qT v w)=w:=by
 funext j
 have he (z : Fin q ⊕ Fin s) :
     Sum.elim (qT v w).1 (qT v w).2 z=w (v (finSumFinEquiv z)):=by
   cases z <;> rfl
 change Sum.elim _ _ _=w j
 rw [he]
 simp
lemma zaV {q s : ℕ} (v : Equiv.Perm (Fin (q+s))) : Function.Injective (qT v) :=
 fun _ _ h=>(yT v _).symm.trans ((CA_ (vF v) h).trans (yT v _))
def Y1 {n k : ℕ} (r : Fin k → Fin n) : V n →ₗ[K] V k where
 toFun x:=x ∘ r
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def jf {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) : W q s →+ V q :=
 ((Y1 (u ∘ z4)).comp (M.mulVecLin.comp (vF v))).toAddMonoidHom
def vj {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) (i : Fin n) : W q s →+ K :=
 ((LinearMap.proj (u (qC i))).comp (M.mulVecLin.comp (vF v))).toAddMonoidHom
lemma YJ {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) (w : V (q+s)) (i : Fin q) :
   jf M u v (qT v w) i=zo M (qh (u (z4 i))) w:=by
 rw [xY]
 change M.mulVec (vF v (qT v w)) _=_
 rw [yT]
 rfl
lemma QO {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) (w : V (q+s)) (i : Fin n) :
   vj M u v i (qT v w)=zo M (qh (u (qC i))) w:=by
 rw [xY]
 change M.mulVec (vF v (qT v w)) _=_
 rw [yT]
lemma zae {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) (x : V q) :
   jf M u v (x,0)=(M.submatrix (u ∘ z4) (fun i : Fin q=>v (finSumFinEquiv (.inl i)))).mulVec x:=by
 funext i
 change ∑ j,M (u (z4 i)) j*vF v (x,0) j=_
 let f (j : Fin (q+s)):=M (u (z4 i)) j*vF v (x,0) j
 change ∑ j,f j=_
 rw [← Equiv.sum_comp v f,← Equiv.sum_comp finSumFinEquiv (fun j=>f (v j)),Fintype.sum_sum_type]
 simp [f,vF,Matrix.mulVec,dotProduct,Matrix.submatrix]
lemma Xi {n q s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K) (h : q ≤ M.rank) :
   ∃ u : Equiv.Perm (Fin (n+q)),∃ v : Equiv.Perm (Fin (q+s)),
     Function.Injective (fun x : V q=>jf M u v (x,0)):=by
 classical
 obtain ⟨h0,h1,h2⟩:=XD M h
 let h3 (i : Fin q) : Fin (q+s):=finSumFinEquiv (.inl i)
 have hi : Function.Injective (@z4 q n):=by
   intro i j h
   exact Fin.ext (Nat.add_left_cancel (show n+i.val=n+j.val from CA_ Fin.val h))
 obtain ⟨u,hu⟩:=Equiv.Perm.exists_extending_pair (@z4 q n) h0 hi h0.injective
 obtain ⟨v,hv⟩:=Equiv.Perm.exists_extending_pair h3 h1
   (finSumFinEquiv.injective.comp Sum.inl_injective) h1.injective
 have hr : u ∘ z4=h0:=funext hu
 have hc : (fun i : Fin q=>v (finSumFinEquiv (.inl i)))=h1:=funext hv
 refine ⟨u,v,fun x y e => ?_⟩
 simp only [zae,hr,hc] at e
 exact Matrix.mulVec_injective_iff_isUnit.mpr h2 e
end zk
end
section
namespace zk
open zj (W jP JV Old low z4 qC)
def vS {q n t : ℕ} (u : Equiv.Perm (Fin (n+q))) (F : Q (n+q) t) (i j : Fin (n+q)) :=
 QuadraticMap.polar F (qh (u i)) (qh (u j))
def yM {q n s t : ℕ} (u : Equiv.Perm (Fin (n+q))) (f : V t → W q s)
   (F : Q (n+q) t) : jP q n s :=
 (Sum.elim
   (fun z=>f (vS (q:=q) (n:=n) u F (z4 z.1) (z4 (low z))))
   (fun z=>f (vS (q:=q) (n:=n) u F (z4 z.1) (qC z.2))),
   fun z=>f (vS (q:=q) (n:=n) u F (qC z.1) (qC (low z))))
lemma Zb {X : Type} {k : ℕ} {f g : Fin k → Fin k → X}
   (sf : ∀ i j,f i j=f j i) (sg : ∀ i j,g i j=g j i) (hd : ∀ i,f i i=g i i)
   (lowers : ∀ a : JV k,f a.1 (low a)=g a.1 (low a)) :
   ∀ i j,f i j=g i j:=by
 have lo (i j : Fin k) (h : j < i) : f i j=g i j:=lowers ⟨i,⟨j.val,h⟩⟩
 intro i j
 rcases lt_trichotomy i j with h | rfl | h
 · exact (sf i j).trans ((lo j i h).trans (sg j i))
 · exact hd i
 · exact lo i j h
set_option maxHeartbeats 1400000 in
lemma Qg {q n s t : ℕ} (u : Equiv.Perm (Fin (n+q))) (f : V t → W q s)
   (hf : Function.Injective f) {F G : Q (n+q) t} (diag : ∀ i,F (qh i)=G (qh i))
   (h : yM (q:=q) (n:=n) (s:=s) u f F=yM (q:=q) (n:=n) (s:=s) u f G) : F=G:=by
 let P:=vS (q:=q) (n:=n) u F
 let T:=vS (q:=q) (n:=n) u G
 have hp (i j) : P i j=P j i:=QuadraticMap.polar_comm F _ _
 have ht (i j) : T i j=T j i:=QuadraticMap.polar_comm G _ _
 have hd (i) : P i i=T i i:=by simp only [P,T,vS,QuadraticMap.polar_self,diag]
 have cc (ij : JV q) : P (z4 ij.1) (z4 (low ij))=T (z4 ij.1) (z4 (low ij)) :=
   hf (CA_ (fun z : jP q n s=>z.1 (.inl ij)) h)
 have oo (ij : JV n) : P (qC ij.1) (qC (low ij))=T (qC ij.1) (qC (low ij)) :=
   hf (CA_ (fun z : jP q n s=>z.2 ij) h)
 have co (i : Fin q) (j : Fin n) : P (z4 i) (qC j)=T (z4 i) (qC j) :=
   hf (CA_ (fun z : jP q n s=>z.1 (.inr (i,j))) h)
 have h0 (i j : Fin q) : P (z4 i) (z4 j)=T (z4 i) (z4 j) :=
   Zb (f:=fun i j=>P (z4 i) (z4 j)) (g:=fun i j=>T (z4 i) (z4 j))
     (fun _ _=>hp _ _) (fun _ _=>ht _ _) (fun _=>hd _) cc i j
 have h1 (i j : Fin n) : P (qC i) (qC j)=T (qC i) (qC j) :=
   Zb (f:=fun i j=>P (qC i) (qC j)) (g:=fun i j=>T (qC i) (qC j))
     (fun _ _=>hp _ _) (fun _ _=>ht _ _) (fun _=>hd _) oo i j
 have h2 (i j : Fin (n+q)) : P i j=T i j:=by
   induction i using Fin.addCases with
   | left i =>
     induction j using Fin.addCases with
     | left j=>exact h1 i j
     | right j=>exact (hp _ _).trans ((co j i).trans (ht _ _))
   | right i =>
     induction j using Fin.addCases with
     | left j=>exact co i j
     | right j=>exact h0 i j
 apply xm
 funext z
 rcases z with i | z
 · exact diag i
 · change QuadraticMap.polar F (qh z.1) (qh (low z))=QuadraticMap.polar G (qh z.1) (qh (low z))
   obtain ⟨i,hi⟩:=u.surjective z.1
   obtain ⟨j,hj⟩:=u.surjective (low z)
   simpa only [P,T,vS,hi,hj] using h2 i j
end zk
end
section
namespace zk
open zj (W jP compatible z4 qC low)
lemma VJ {q n s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K)
   (u : Equiv.Perm (Fin (n+q))) (v : Equiv.Perm (Fin (q+s))) (F : Q (n+q) (q+s))
   (h : zz M F) : compatible (jf M u v) (vj M u v)
     (yM (q:=q) (n:=n) (s:=s) u (qT v) F):=by
 intro ij c
 change jf M u v (qT v (vS (q:=q) u F (qC ij.1) (qC (low ij)))) c =
   vj M u v ij.1 (qT v (vS (q:=q) u F (z4 c) (qC (low ij)))) -
   vj M u v (low ij) (qT v (vS (q:=q) u F (z4 c) (qC ij.1)))
 rw [YJ,QO,QO]
 exact h _ _ _
lemma W5 {q n s : ℕ} (M : Matrix (Fin (n+q)) (Fin (q+s)) K) (hr : q ≤ M.rank) :
   Nat.card {F : Q (n+q) (q+s) // zz M F}*2^(q*(n*(n-1)/2)) ≤
     2^((q+s)*zZ (n+q)):=by
 classical
 obtain ⟨u,v,h0⟩:=Xi M hr
 let D:=Fin (n+q) → V (q+s)
 let C:={z : jP q n s // compatible (jf M u v) (vj M u v) z}
 let f (x : {F : Q (n+q) (q+s) // zz M F}) : D × C :=
   (fun i=>x.val (qh i),⟨yM (q:=q) (n:=n) (s:=s) u (qT v) x.val,
     VJ M u v x.val x.property⟩)
 have hf : Function.Injective f:=by
   intro x y e
   apply SE_
   apply Qg u (qT v) (zaV v)
   · exact CF_ (CA_ Prod.fst e)
   · exact CA_ (fun z : D × C=>z.2.val) e
 have hc:=zj.Xb (jf M u v) (vj M u v) h0
 calc
   _ ≤ Nat.card (D × C)*2^(q*(n*(n-1)/2)):=MLR_ _ (CI_ f hf)
   _=Nat.card D*(Nat.card C*2^(q*(n*(n-1)/2))):=by rw [Nat.card_prod,Nat.mul_assoc]
   _ ≤ Nat.card D*Nat.card (jP q n s):=MLL_ _ hc
   _=_:=by
     simp only [D,V,Nat.card_fun,Nat.card_fin,Nat.card_zmod,zj.zag,
       ←pow_mul,← pow_add,zZ,Nat.mul_add]
lemma Xt {d t q : ℕ} (M : Matrix (Fin d) (Fin t) K) (hr : q ≤ M.rank) :
   Nat.card {F : Q d t // zz M F}*2^(q*((d-q)*(d-q-1)/2)) ≤ 2^(t*zZ d):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (hr.trans M.rank_le_height)
 obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (hr.trans M.rank_le_width)
 simpa using W5 M hr
end zk
end
namespace zk
abbrev w3 (d t : ℕ):=Matrix (Fin d) (Fin t) K
end zk

section
namespace zv
open zk MulAction
open scoped Classical
lemma Xo (d s r : ℕ) :
   Nat.card {F : Q d s // ∃ M : w3 d s,M.rank=r ∧ zz M F} *
      2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*zZ d+r*(d+s)):=by
 classical
 letI : Finite (Q d s):=Finite.of_injective _ (@xm d s)
 let E:={M : w3 d s // M.rank=r}
 letI:=Fintype.ofFinite E
 let P (a:E):={F : Q d s // zz a.val F}
 let T:={F : Q d s // ∃ M : w3 d s,M.rank=r ∧ zz M F}
 let f (x:T) : (a:E) × P a:=⟨⟨x.property.choose,x.property.choose_spec.1⟩,⟨x.val,x.property.choose_spec.2⟩⟩
 have hi : Function.Injective f:=fun _ _ e=>SE_ (CA_ (fun t : (a:E) × P a=>t.2.val) e)
 have ca:=(CI_
   (fun e : E=>(⟨e.val,e.property.le⟩:{M : w3 d s // M.rank ≤ r}))
   (fun _ _ h=>SE_ (CA_ (fun z : {M : w3 d s // M.rank ≤ r}=>z.val) h))).trans (vL d s r)
 have h:=MLR_ (2^(r*((d-r)*(d-r-1)/2))) (CI_ f hi)
 rw [Nat.card_sigma,Finset.sum_mul] at h
 have bp (a:E) : Nat.card (P a)*2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*zZ d):=Xt a.val a.property.ge
 apply (h.trans (Finset.sum_le_sum (fun a _=>bp a))).trans
 rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul,pow_add,Nat.mul_comm (2^(s*zZ d))]
 exact MLR_ _ ca
end zv
end
section
namespace zk
open scoped Matrix
noncomputable def q2 {d t : ℕ} (M : Matrix (Fin d) (Fin t) K)
   (a : L d) (b : L t) :=
 (LinearMap.toMatrix' a.symm.toLinearMap)ᵀ * (M*LinearMap.toMatrix' b.symm.toLinearMap)
lemma QD {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (a : L d) (b : L t)
   (x : V d) (w : V t) :
   zo (q2 M a b) x w=zo M (a.symm x) (b.symm w):=by
 simp only [zo,q2,←Matrix.mulVec_mulVec]
 rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
 rfl
lemma KJ {d t : ℕ} (a : L d) (b : L t) (F : Q d t) (x y : V d) :
   QuadraticMap.polar ((a,b) • F) x y=b (QuadraticMap.polar F (a.symm x) (a.symm y)):=by
 change b (F (a.symm (x+y))) - b (F (a.symm x)) - b (F (a.symm y))=_
 simp only [QuadraticMap.polar,map_add,map_sub]
lemma zz.change {d t : ℕ} {M : Matrix (Fin d) (Fin t) K} {F : Q d t}
   (h : zz M F) (a : L d) (b : L t) :
   zz (q2 M a b) ((a,b) • F):=by
 intro x y z
 simp only [KJ,QD,b.symm_apply_apply]
 exact h _ _ _
end zk
end
section
namespace zk
open scoped Matrix
open zj (zX)
variable {d t : ℕ}
lemma zbm {k : ℕ} (f g : V k → K) (h0 : f 0=g 0)
   (hadd : ∀u v,f (u+v)=f u+f v) (zdc : ∀u v,g (u+v)=g u+g v)
   (hb : ∀i,f (qh i)=g (qh i)) (x : V k) : f x=g x:=by
 induction x using Pi.single_induction with
 | zero=>exact h0
 | add u v hu hv=>rw [hadd,zdc,hu,hv]
 | single i b =>
   rcases (show ∀ b : K,b=0 ∨ b=1 by decide) b with rfl|rfl
   · simpa only [Pi.single_zero] using h0
   · exact hb i
def wP (b : Multiplicative (V t) →* (Multiplicative (V d) →* zX)) :
 Matrix (Fin d) (Fin t) K:=fun i j=>(b (.ofAdd (qh j)) (.ofAdd (qh i))).toAdd
lemma Qz (b : Multiplicative (V t) →* (Multiplicative (V d) →* zX)) (x : V d) (w : V t) :
   zo (wP b) x w=(b (.ofAdd w) (.ofAdd x)).toAdd:=by
 let M:=wP b
 apply zbm (fun x=>zo M x w) (fun x=>(b (.ofAdd w) (.ofAdd x)).toAdd) _ _ _ _ x
 · simp [zo]
 · intro u v
   exact add_dotProduct u v _
 · intro u v
   exact CA_ Multiplicative.toAdd ((b (.ofAdd w)).map_mul (.ofAdd u) (.ofAdd v))
 · intro i
   apply zbm (fun w=>zo M (qh i) w) (fun w=>(b (.ofAdd w) (.ofAdd (qh i))).toAdd) _ _ _ _ w
   · simp [zo]
   · intro u v
     simp only [xY,Matrix.mulVec_add,Pi.add_apply]
   · intro u v
     exact CA_ (fun h : Multiplicative (V d) →* zX=>(h (.ofAdd (qh i))).toAdd)
       (b.map_mul (.ofAdd u) (.ofAdd v))
   · intro j
     rw [xY]
     change (∑ k,M i k*(Pi.single j 1 : V t) k)=M i j
     simp [Pi.single_apply]
def qa (F : Q d t) : Submodule K (V t) :=
 Submodule.span K (Set.range (fun p : V d × V d=>QuadraticMap.polar F p.1 p.2))
end zk
end
section
namespace zk
open ze ze.zc
open zj
open scoped commutatorElement
variable {d t : ℕ} (B : V d →+ V d →+ V t)
def wb (w : V t) : za B:=⟨0,w⟩
def YE (x : V d) : za B:=⟨x,0⟩
lemma Wl (w v : V t) : wb B (w+v)=wb B w*wb B v:=by
 apply za.ext <;> simp [wb]
def zbk (H : Subgroup (za B)) : Submodule K (V t) where
 carrier:={w | wb B w ∈ H}
 zero_mem' := H.one_mem
 add_mem' hu hv:=by rw [Set.mem_ofPred_eq,Wl];exact H.mul_mem hu hv
 smul_mem' k w hw:=by
   rcases (show ∀ z : K,z=0 ∨ z=1 by decide) k with rfl|rfl
   · rw [zero_smul];exact H.one_mem
   · rwa [one_smul]
lemma K0 (x y : V d) :
   ⁅YE B x,YE B y⁆ = wb B (QuadraticMap.polar (zR B) x y):=by
 rw [za.z9]
 apply za.ext
 · rfl
 · change B x y - B y x=B (x+y) (x+y) - B x x - B y y
   simp only [map_add,AddMonoidHom.add_apply]
   have h (w : V t) : -w=w:=by funext i; exact (show ∀b : K,-b=b by decide) (w i)
   rw [sub_eq_add_neg,h]
   abel
lemma Vs : Function.Surjective (za.qP B) :=
 fun x=>⟨YE B x.toAdd,rfl⟩
end zk
end
section
namespace zk
open ze ze.zc zj
open scoped Matrix
def qE {d t : ℕ} (F : Q d t) : Submodule K (Matrix (Fin d) (Fin t) K) where
 carrier:={M | zz M F}
 zero_mem' := by intro x y z; simp [zo]
 add_mem' := by
   intro M N hM hN x y z
   have zaR (x : V d) (w : V t) : zo (M+N) x w=zo M x w+zo N x w:=by
     simp only [zo,Matrix.add_mulVec,dotProduct_add]
   rw [zaR,zaR,zaR,hM x y z,hN x y z]
   abel
 smul_mem' := by
   intro a M hM
   rcases (show ∀b:K,b=0 ∨ b=1 by decide) a with rfl|rfl
   · rw [zero_smul]; intro x y z; simp [zo]
   · rwa [one_smul]
end zk
end
section
namespace zk
open scoped Matrix
variable {d s : ℕ}
noncomputable def qi (F : Q d s) : ℕ := by
 classical
 exact Finset.univ.sup (fun M : qE F=>M.val.rank)
lemma zz.XF {M : Matrix (Fin d) (Fin s) K} {F : Q d s} (h : zz M F) :
   M.rank ≤ qi F:=by
 classical
 let x : qE F:=⟨M,h⟩
 let f (N : qE F):=N.val.rank
 have h0 : f x ≤ Finset.univ.sup f:=Finset.le_sup (s:=Finset.univ) (b:=x) (f:=f) (Finset.mem_univ x)
 exact h0
lemma yA (F : Q d s) :
   ∃M : Matrix (Fin d) (Fin s) K,zz M F ∧ M.rank=qi F:=by
 classical
 obtain ⟨M,_,h⟩:=Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α:=qE F))
   (fun M : qE F=>M.val.rank)
 exact ⟨M.val,M.property,h.symm⟩
lemma wn (M : Matrix (Fin d) (Fin s) K) (a : L d) (b : L s) :
   (q2 M a b).rank=M.rank:=by
 have vs {k : ℕ} (e : L k) : IsUnit (LinearMap.toMatrix' e.toLinearMap).det :=
   (Matrix.isUnit_iff_isUnit_det _).mp (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
 have tr:=vs a.symm
 rw [←Matrix.det_transpose] at tr
 rw [q2,Matrix.rank_mul_eq_right_of_isUnit_det _ _ tr,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (vs b.symm)]
lemma KM (g : Xa d s) (F : Q d s) : qi (g•F)=qi F:=by
 have h0 (v : Xa d s) (G : Q d s) : qi G ≤ qi (v•G):=by
   obtain ⟨M,hM,hr⟩:=yA G
   rw [←hr,←wn M v.1 v.2]
   exact (hM.change v.1 v.2).XF
 exact le_antisymm (by simpa using h0 g⁻¹ (g•F)) (h0 g F)
end zk
end
section
namespace vI
open z6 zv zv.vO CategoryTheory
open zj (zd)
open zh.zn (qx)
open ze ze.zc
open zk (Q yC qi)
open scoped Classical
abbrev zb3 (d s : ℕ):=zk.V d →+ zk.V d →+ zk.V s
structure Wd {m d s : ℕ} (x : zS m d s) where
 root : Y6 d s
 form : zb3 d s
 model : za form ≃* root.group
 Y3 : zI x.val →* root.group
 onto : Function.Surjective Y3
 deep : Y3.ker ≤ zd (zI x.val)
lemma XZ {m d s : ℕ} (x : zS m d s) : Nonempty (Wd x):=by
 classical
 let P:=zI x.val
 let K:=zd P
 let Y:=P ⧸ K
 let p:=QuotientGroup.mk' K
 have hp:=QS_ K
 have mP : Nat.card P=2^m:=jG x.val
 obtain ⟨B,⟨e⟩⟩:=kA mP x.property.1 x.property.2
 have h0 : Nat.card Y=2^(d+s):=by
   rw [←Nat.card_congr e.toEquiv,za.card,pow_add,Nat.card_fun,Nat.card_fin,
     Nat.card_fun,Nat.card_fin,Nat.card_zmod]
 have h1 : Nat.card (zb Y)=2^s:=by
   rw [←zA h0]
   exact x.property.2
 have h2 : Nat.card (Y ⧸ zb Y)=2^d:=by
   have h:=(zb Y).card_eq_card_quotient_mul_card_subgroup
   rw [h0,h1,pow_add] at h
   exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h.symm
 have h3 (z : Y ⧸ zb Y) : z*z=1:=by
   obtain ⟨y,rfl⟩:=QS_ (zb Y) z
   rw [←map_mul]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
 obtain ⟨j⟩:=zC h3 h2
 let f:=j.toMonoidHom.comp (QuotientGroup.mk' (zb Y))
 have ker : f.ker=zb Y:=by
   rw [←QuotientGroup.ker_mk' (zb Y)]
   ext y
   exact j.map_eq_one_iff
 have h4 : zd Y=⊥ :=
   (qx p hp).symm.trans ((Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).ge)
 let R : Y6 d s:=⟨FiniteGrp.of Y,h0,f,j.surjective.comp (QS_ (zb Y)),ker,h4,h1⟩
 exact ⟨⟨R,B,e,p,hp,(QuotientGroup.ker_mk' K).le⟩⟩
noncomputable def xc {m d s : ℕ} (x : zS m d s) : Wd x :=
 (XZ x).some
noncomputable def qL {m d s : ℕ} (x : zS m d s) : yC d s :=
 Quotient.mk'' (zR (xc x).form)
lemma YR {d s : ℕ} (B C : zb3 d s)
   (h : (Quotient.mk'' (zR B) : yC d s)=Quotient.mk'' (zR C)) :
   Nonempty (za B ≃* za C):=by
 obtain ⟨g,hg⟩:=MulAction.orbitRel_apply.mp (Quotient.exact h)
 have eq (v : zk.V d) : zb4 g C v v=B v v:=CA_ (fun q : Q d s=>q v) hg
 exact ⟨((zbX g C).trans (WU eq)).symm⟩
lemma kG {m d s : ℕ} (x : zS m d s) :
   qi (qL x).out=qi (zR (xc x).form):=by
 have h : (Quotient.mk'' (qL x).out : yC d s)=Quotient.mk'' (zR (xc x).form) :=
   Quotient.out_eq' (qL x)
 obtain ⟨g,hg⟩:=MulAction.orbitRel_apply.mp (Quotient.exact h)
 rw [←hg,zk.KM]
lemma QI {m d s t : ℕ} (hm : d+s+t=m) (x y : zS m d s)
   (h : qL y=qL x) :
   y.val.val ∈ qn (xc x).root.group (d+s) t:=by
 obtain ⟨j⟩:=YR _ _ h
 let a:=(xc y).model.symm.trans (j.trans (xc x).model)
 let f:=a.toMonoidHom.comp (xc y).Y3
 have deep : f.ker ≤ zd (zI y.val):=by
   intro z hz
   exact (xc y).deep (a.map_eq_one_iff.mp hz)
 exact ⟨zI y.val,hm ▸ jG y.val,⟨f,a.surjective.comp (xc y).onto,deep⟩,y.val.property.choose_spec.2⟩
lemma XN {m d s t : ℕ} (hm : d+s+t=m) (x : zS m d s) :
   (Finset.univ.filter (fun y : zS m d s=>qL y=qL x)).card ≤
      (qn (xc x).root.group (d+s) t).ncard:=by
 classical
 let T:=Finset.univ.filter (fun y : zS m d s=>qL y=qL x)
 let U:=qn (xc x).root.group (d+s) t
 letI:=(Q5 _ (xc x).root.size t).fintype
 let f : ↑T → U:=fun y=>⟨y.val.val.val,QI hm x y.val (Finset.mem_filter.mp y.property).2⟩
 have hi : Function.Injective f:=by
   intro a b eq
   apply SE_
   apply SE_
   apply SE_
   exact CA_ (fun z : U=>z.val) eq
 have:=CI_ f hi
 rwa [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe] at this
end vI
end
section
namespace zk.zH
open Polynomial
open scoped Polynomial
variable {E : Type} [Field E] [Algebra K E] [CharP E 2]
noncomputable def v4 {n : ℕ} (c : Fin n→E) : E[X] :=
 ∑i : Fin n,monomial (2^i.val) (c i)
lemma VH {n : ℕ} (c : Fin n→E) (i : Fin n) : (v4 c).coeff (2^i.val)=c i:=by
 classical
 simp only [v4,finsetSum_coeff,coeff_monomial]
 rw [Fintype.sum_eq_single i]
 · simp
 · intro j hj
   exact if_neg (fun eq=>hj (Fin.ext ((Nat.pow_right_injective (by decide : 1 < 2)) eq)))
lemma XU {n : ℕ} (c : Fin n→E) : (v4 c).natDegree ≤ 2^(n-1):=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_monomial_le _).trans (PLR_ (by decide) (by omega))
noncomputable def xv {n : ℕ} : (Fin n→E) →ₗ[K] E →ₗ[K] E where
 toFun c:=(show E→+E from {
   toFun:=fun x=>∑i,(c i)*(iterateFrobenius E 2 i.val x)
   map_zero' := by simp
   map_add' := by intro x y;simp [mul_add,Finset.sum_add_distrib] }).toZModLinearMap 2
 map_add' c w:=by ext x;change (∑i,(c i+w i)*_)=_;simp [add_mul,Finset.sum_add_distrib]
 map_smul' k c:=by
   rcases (show ∀x:K,x=0 ∨ x=1 by decide) k with rfl|rfl
   · simp only [map_zero,zero_smul];ext x;change (∑i,(0 : Fin n→E) i*_)=(0 : E);simp
   · simp
lemma Jt {n : ℕ} (c : Fin n→E) (x : E) :
   xv c x=(v4 c).eval x:=by
 simp only [v4,eval_finsetSum,eval_monomial]
 rfl
lemma Kj {U : Type} [AddCommGroup U] [Module K U] [Finite U] {n : ℕ}
   (f : U→ₗ[K] E) (hf : Function.Injective f) (c : Fin n→E) (hc : c≠0) :
   Module.finrank K (LinearMap.ker ((xv c).comp f)) ≤ n-1:=by
 classical
 have nz : v4 c≠0:=fun eq=>hc (funext fun i=>
   (VH c i).symm.trans (by rw [eq,coeff_zero];rfl))
 let h:=(xv c).comp f
 let roots:=(v4 c).roots.toFinset
 let g (x : LinearMap.ker h) : roots:=⟨f x.val,by
   rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
   exact (Jt c (f x.val)).symm.trans x.property⟩
 have bd:=CI_ g (fun x y he=>SE_ (hf (CA_ Subtype.val he)))
 rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod,Nat.card_eq_finsetCard] at bd
 exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
   (bd.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (XU c))))
end zk.zH
end
namespace zk.zH
lemma JB {U W : Type} [AddCommGroup U] [Module K U] [Finite U]
   [AddCommGroup W] [Module K W] [Finite W] (S : Submodule K (U→ₗ[K] W)) (R : ℕ)
   (sizes : Module.finrank K U ≤ Module.finrank K W) (ranks : ∀f:S,Module.finrank K (LinearMap.range f.val) ≤ R) :
   Module.finrank K S ≤ Module.finrank K W*R:=by
 classical
 let b:=Module.finrank K U
 let a:=Module.finrank K W
 have h0 : Module.finrank K (U→ₗ[K] W)=b*a:=Module.finrank_linearMap _ _ _ _
 by_cases large : b ≤ R
 · exact (Submodule.finrank_le S).trans (h0.le.trans (by change b*a ≤ a*R;simpa [Nat.mul_comm] using Nat.mul_le_mul_right a large))
 have h3 : a≠0:=by change b ≤ a at sizes;omega
 let E:=GaloisField 2 a
 have h2 : Module.finrank K E=a:=GaloisField.finrank 2 h3
 obtain ⟨f,hf⟩ : ∃f:U→ₗ[K] E,Function.Injective f:=(finrank_le_iff_exists_linearMap).mp (by rw [h2];exact sizes)
 let q : E≃ₗ[K] W:=Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h2)
 let n:=b-R
 let C : (Fin n→E) →ₗ[K] (U→ₗ[K] W):={
   toFun c:=q.toLinearMap.comp ((xv c).comp f)
   map_add' c z:=by ext x;change q (xv (c+z) (f x))=_;rw [map_add];simp
   map_smul' c z:=by ext x;change q (xv (c • z) (f x))=_;rw [map_smul];simp }
 have h1 (c : Fin n→E) (hc : c≠0) (hS : C c∈S) : False:=by
   have kr:=Kj f hf c hc
   have hr : Module.finrank K (LinearMap.range (C c)) ≤ R:=ranks ⟨_,hS⟩
   have nu:=LinearMap.finrank_range_add_finrank_ker (C c)
   have eq : LinearMap.ker (C c)=LinearMap.ker ((xv c).comp f):=by
     change LinearMap.ker (q.toLinearMap.comp _)=_
     rw [LinearMap.ker_comp,q.ker,Submodule.comap_bot]
   rw [eq] at nu
   change _+_=b at nu
   dsimp [n] at kr
   omega
 have h4 : Function.Injective (S.mkQ.comp C):=by
   apply LinearMap.ker_eq_bot.mp
   apply le_bot_iff.mp
   intro c hc
   by_contra nc
   exact h1 c nc ((Submodule.Quotient.mk_eq_zero S).mp (show S.mkQ (C c)=0 from hc))
 have bd:=LinearMap.finrank_le_finrank_of_injective h4
 have h6 : Module.finrank K (Fin n→E)=n*a:=by rw [Module.finrank_pi_fintype];simp [h2]
 rw [h6] at bd
 have h5:=Submodule.finrank_quotient_add_finrank S
 rw [h0] at h5
 have h:=Nat.sub_add_cancel (le_of_lt (lt_of_not_ge large))
 change Module.finrank K S ≤ a*R
 have e : n*a+R*a=b*a:=by rw [←Nat.add_mul,h]
 rw [Nat.mul_comm a R]
 omega
end zk.zH

namespace zk.zH
lemma Za {a b : ℕ} (h : b ≤ a) (S : Submodule K (Matrix (Fin a) (Fin b) K))
   (R : ℕ) (hR : ∀ A:S,A.val.rank ≤ R) : Module.finrank K S ≤ a*R:=by
 let e : Matrix (Fin a) (Fin b) K ≃ₗ[K] ((Fin b→K)→ₗ[K] Fin a→K):=Matrix.toLin'
 let P:=S.map e.toLinearMap
 have hr (f:P) : Module.finrank K (LinearMap.range f.val) ≤ R:=by
   obtain ⟨z,hz,eq⟩:=f.property
   rw [←eq]
   exact hR ⟨z,hz⟩
 have h0:=JB P R (by simpa only [Module.finrank_fin_fun] using h) hr
 rw [Module.finrank_fin_fun,←(e.submoduleMap S).finrank_eq] at h0
 exact h0
lemma Js {a b : ℕ} (S : Submodule K (Matrix (Fin a) (Fin b) K))
   (R : ℕ) (hR : ∀ A:S,A.val.rank ≤ R) : Module.finrank K S ≤ max a b*R:=by
 classical
 rcases le_total b a with h|h
 · rw [max_eq_left h];exact Za h S R hR
 · rw [max_eq_right h]
   let e:=Matrix.transposeLinearEquiv (Fin a) (Fin b) K K
   let P:=S.map e.toLinearMap
   have h0 (A:P) : A.val.rank ≤ R:=by
     obtain ⟨z,hz,eq⟩:=A.property
     rw [←eq]
     exact (Matrix.rank_transpose z).le.trans (hR ⟨z,hz⟩)
   exact (e.submoduleMap S).finrank_eq.le.trans (Za h P R h0)
end zk.zH

section
namespace zk.zH
variable {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
lemma Y7 (x : K) : x+x=0:=(show ∀x:K,x+x=0 by decide) x
lemma YT (A : U→ₗ[K] U→ₗ[K] K) (alt : ∀u,A u u=0) (x y : U) : A y x=A x y:=by
 have eq:=alt (x+y)
 simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at eq
 have h0 : ∀u v:K,u+v=0→u=v:=by decide
 exact h0 _ _ eq
lemma wk (A : U→ₗ[K] U→ₗ[K] K) (alt : ∀u,A u u=0) (l : U→ₗ[K] K) (hl : l≠0)
   (null : ∀x y : U,l x=0→l y=0→A x y=0) (u v : U) (huv : A u v=1) (x : U) :
   l x=l u*A x v+l v*A u x:=by
 have ex : ∃w,l w≠0:=by simpa only [ne_eq,LinearMap.ext_iff,LinearMap.zero_apply,not_forall] using hl
 obtain ⟨w,hw⟩:=ex
 have lw : l w=1:=by rcases (show ∀a:K,a=0 ∨ a=1 by decide) (l w) with h|h <;> tauto
 have h0 (y : U) : l (y+l y • w)=0:=by simp [map_add,map_smul,lw,Y7]
 have h1 (x y : U) : A x y=l x*A w y+l y*A x w:=by
   have h:=null _ _ (h0 x) (h0 y)
   simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt w,mul_zero,add_zero] at h
   have e : ∀a b c:K,a+b+c=0→a=b+c:=by decide
   exact e _ _ _ h
 calc l x=l x*A u v:=(mul_one _).symm.trans (CA_ (l x * ·) huv.symm)
      _=l u*A x v+l v*A u x:=by
        rw [h1 u v,h1 x v,h1 u x,YT A alt w x]
        ring_nf <;> simp [show (2:K)=0 by decide]
lemma yq (A : U→ₗ[K] U→ₗ[K] K) (alt : ∀u,A u u=0)
   (u v : U) (huv : A u v=1) :
   Nat.card {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}≤3:=by
 classical
 let T:={l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}
 let P:={p : K×K // p≠0}
 let c (l:T) : P:=⟨(l.val u,l.val v),fun zero=>by
   have h:=l.property.2 _ _ (CA_ Prod.fst zero) (CA_ Prod.snd zero)
   exact one_ne_zero (huv.symm.trans h)⟩
 have h0 : Function.Injective c:=by
   intro a b eq
   apply SE_;apply LinearMap.ext;intro x
   rw [wk A alt _ a.property.1 a.property.2 u v huv x,
       wk A alt _ b.property.1 b.property.2 u v huv x]
   rw [show a.val u=b.val u from congrArg (fun p:P=>p.val.1) eq,
       show a.val v=b.val v from CA_ (fun p:P=>p.val.2) eq]
 have h:=CI_ c h0
 exact h.trans (by rw [Nat.card_eq_fintype_card]; decide)
end zk.zH
end
section
namespace zk.zH
variable {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
def z3 (β : U→ₗ[K] U→ₗ[K] W) (S : Submodule K U) : Submodule K W :=
 Submodule.span K (Set.range (fun z : S×S=>β z.1.val z.2.val))
def WP (β : U→ₗ[K] U→ₗ[K] W) (S : Submodule K U) (z : W→ₗ[K] K) : S→ₗ[K] S→ₗ[K] K where
 toFun x:=z.comp ((β x.val).comp S.subtype)
 map_add' a b:=by ext y;change z (β (a.val+b.val) y.val)=_;simp
 map_smul' a b:=by ext y;change z (β (a • b.val) y.val)=_;simp
lemma XC (W : Type) [AddCommGroup W] [Module K W] [Finite W] :
   Nat.card {z : W→ₗ[K] K // z≠0}=2^Module.finrank K W-1:=by
 classical
 letI : Finite (W→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI:=Fintype.ofFinite (W→ₗ[K] K)
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
   ←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod,Subspace.dual_finrank_eq]
 simp
lemma x4 [Finite U] [Finite W] (β : U→ₗ[K] U→ₗ[K] W)
   (alt : ∀u,β u u=0) (spans : z3 β ⊤=⊤) :
   ∃S : Submodule K U,z3 β S=⊤ ∧ Module.finrank K S ≤ Module.finrank K W+1:=by
 classical
 let P (n : ℕ) := ∃ S : Submodule K U,z3 β S=⊤ ∧ Module.finrank K S=n
 have ex : ∃n,P n:=⟨_,⊤,spans,rfl⟩
 obtain ⟨S,hS,h8⟩:=Nat.find_spec ex
 refine ⟨S,hS,?_⟩
 letI : Finite (S→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI : Finite (W→ₗ[K] K):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 let A:={a : S→ₗ[K] K // a≠0}
 let B:={b : W→ₗ[K] K // b≠0}
 have h5 (l : A) : ∃z:B,∀x y:S,l.val x=0→l.val y=0→WP β S z.val x y=0:=by
   let H:=l.val.ker
   let D:=H.map S.subtype
   have sm : Module.finrank K D < Module.finrank K S:=by
     rw [←(Submodule.equivMapOfInjective S.subtype S.subtype_injective H).finrank_eq]
     have h1 : H<⊤ := lt_top_iff_ne_top.mpr (fun h=>l.property (LinearMap.ker_eq_top.mp h))
     exact (Submodule.finrank_lt_finrank_of_lt h1).trans_eq (finrank_top K S)
   have h4 : z3 β D ≠ ⊤ := fun e=>by
     have h6:=Nat.find_min' ex (show P (Module.finrank K D) from ⟨D,e,rfl⟩)
     omega
   obtain ⟨z,hz,h3⟩:=(z3 β D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h4)
   refine ⟨⟨z,hz⟩,fun x y hx hy=>?_⟩
   exact h3 (Submodule.subset_span ⟨(⟨x.val,⟨x,hx,rfl⟩⟩,⟨y.val,⟨y,hy,rfl⟩⟩),rfl⟩)
 choose select hselect using h5
 have h2 (z : B) : ∃u v:S,WP β S z.val u v=1:=by
   by_contra! hn
   have hv : ∀u v:S,z.val (β u.val v.val)=0:=fun u v=>by
     rcases (show ∀a:K,a=0 ∨ a=1 by decide) (z.val (β u.val v.val)) with h|h
     · exact h
     · exact False.elim (hn u v h)
   have hz : z3 β S ≤ z.val.ker:=Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩;exact hv x y)
   rw [hS] at hz
   exact z.property (LinearMap.ker_eq_top.mp (top_le_iff.mp hz))
 have h0:=xI.xk select 3 (by
   intro z
   obtain ⟨u,v,h7⟩:=h2 z
   let T:={l : S→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→WP β S z.val x y=0}
   let m (x : {l : A // select l=z}) : T:=⟨x.val.val,x.val.property,by have h:=hselect x.val;rw [x.property] at h;exact h⟩
   have h6:=CI_ m (fun x y eq=>SE_ (SE_ (CA_ (fun a:T=>a.val) eq)))
   exact h6.trans (yq (WP β S z.val) (fun x=>by change z.val (β x.val x.val)=0;rw [alt,map_zero]) u v h7))
 change Nat.card {l : S→ₗ[K] K // l≠0}≤Nat.card {z : W→ₗ[K] K // z≠0}*3 at h0
 rw [XC,XC] at h0
 by_contra! g
 have h9:=Nat.pow_le_pow_right (n:=2) (by decide) (show Module.finrank K W+2 ≤ Module.finrank K S by omega)
 rw [pow_add] at h9
 have:=Nat.two_pow_pos (Module.finrank K W)
 omega
end zk.zH
end
section
namespace zk
open scoped Matrix
def q5 {d s : ℕ} (F : Q d s) :
   Submodule K ((Matrix (Fin d) (Fin s) K) × Module.Dual K (V s)) where
 carrier:={p | zz p.1 F ∧
   ∀ x y,zo p.1 x (F y)=p.2 (QuadraticMap.polar F x y)+zo p.1 y (QuadraticMap.polar F x y)}
 zero_mem' := ⟨(qE F).zero_mem,by intro x y; simp [zo]⟩
 add_mem' := by
   rintro u v ⟨hu,h⟩ ⟨hv,k⟩
   refine ⟨(qE F).add_mem hu hv,?_⟩
   intro x y
   have zaR (x : V d) (w : V s) : zo (u.1+v.1) x w=zo u.1 x w+zo v.1 x w:=by
     simp only [zo,Matrix.add_mulVec,dotProduct_add]
   change zo (u.1+v.1) _ _=(u.2 _+v.2 _)+zo (u.1+v.1) _ _
   rw [zaR,zaR,h,k];abel
 smul_mem' := by
   rintro k ⟨u,v⟩ h
   rcases (show ∀x:K,x=0 ∨ x=1 by decide) k with rfl|rfl
   · rw [zero_smul]; exact ⟨(qE F).zero_mem,by intro x y; simp [zo]⟩
   · rwa [one_smul]
end zk
end
section
namespace zk
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
def w2 (M : Matrix (Fin d) (Fin s) K) (x : V d) : Module.Dual K (V s) :=
 (dotProductBilin K K x).comp M.mulVecLin
lemma kR (x y : V d) : QuadraticMap.polar F x y∈qa F :=
 Submodule.subset_span ⟨(x,y),rfl⟩
def q6 : q5 F →ₗ[K] (V d → qa F → K) where
 toFun p x y:=zo p.val.1 x y.val
 map_add' a b:=by funext x y;change zo (a.val.1+b.val.1) x y.val=_; simp only [zo,Matrix.add_mulVec,dotProduct_add];rfl
 map_smul' c a:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl
   · simp only [zero_smul,RingHom.id_apply];funext x y;simp [zo]
   · simp
def Ve : V d →ₗ[K] (V s ⧸ qa F) where
 toFun x:=(qa F).mkQ (F x)
 map_add' x y:=by
   rw [←map_add]
   apply (Submodule.Quotient.eq _).mpr
   have h : F (x+y)-(F x+F y)=QuadraticMap.polar F x y:=by dsimp only [QuadraticMap.polar];abel
   rw [h];exact kR F x y
 map_smul' c x:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl <;> simp
lemma QT (hs : Submodule.span K (Set.range (F : V d → V s))=⊤) :
   Function.Surjective (Ve F):=by
 apply LinearMap.range_eq_top.mp
 apply top_unique
 intro v _
 obtain ⟨w,rfl⟩:=(qa F).mkQ_surjective v
 have le : Submodule.span K (Set.range (F : V d → V s)) ≤ (Ve F).range.comap (qa F).mkQ:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨x,rfl⟩
   exact ⟨x,rfl⟩
 exact le (hs.symm ▸ (show w∈(⊤ : Submodule K (V s)) from trivial))
lemma v0 {W : Type} [AddCommGroup W] [Module K W] (B : Submodule K W)
   {k : ℕ} (b : Module.Basis (Fin k) K (W ⧸ B)) (w : Fin k→W) (hw : ∀ i,B.mkQ (w i)=b i)
   (h : W→ₗ[K]K) (hB : B ≤ h.ker) (hb : ∀i,h (w i)=0) : h=0:=by
 let L:=B.liftQ h hB
 have he : L=0:=by
   apply b.ext
   intro i
   rw [←hw]
   exact hb i
 apply LinearMap.ext
 intro y
 exact DFunLike.congr_fun he (B.mkQ y)
abbrev zaZ (k : ℕ):=(((i : Fin k) × Fin i.val) ⊕ Fin k)
private def Xv {k : ℕ} (x : Fin k → V d) : LinearMap.ker (q6 F) →ₗ[K] (zaZ k → K) where
 toFun a:=Sum.elim (fun z=>zo a.val.val.1 (x z.1) (F (x ⟨z.2.val,lt_trans z.2.isLt z.1.isLt⟩)))
   (fun i=>a.val.val.2 (F (x i)))
 map_add' u v:=by
   funext z;cases z with
   | inl i=>change zo (u.val.val.1+v.val.val.1) _ _=_; simp only [zo,Matrix.add_mulVec,dotProduct_add]; rfl
   | inr i=>rfl
 map_smul' c a:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl
   · simp only [zero_smul,RingHom.id_apply];funext z;cases z with
     | inl i=>simp [zo]
     | inr i=>rfl
   · simp
lemma wM (hs : Submodule.span K (Set.range (F : V d → V s))=⊤) :
   let k:=Module.finrank K (V s ⧸ qa F)
   Module.finrank K (LinearMap.ker (q6 F)) ≤ k*(k+1)/2:=by
 let B:=qa F
 let k:=Module.finrank K (V s ⧸ B)
 let b:=Module.finBasis K (V s ⧸ B)
 choose x hx using fun i : Fin k=>QT F hs (b i)
 let q (i : Fin k):=F (x i)
 have hq (i : Fin k) : B.mkQ (q i)=b i:=hx i
 have h3 : Function.Injective (Xv F x):=by
   apply (injective_iff_map_eq_zero _).mpr
   intro u hu
   let M:=u.val.val.1
   let δ := u.val.val.2
   have h4 (y : V d) (w : V s) (hw:w∈B) : zo M y w=0 :=
     CF_ (CF_ (show q6 F u.val=0 from u.property) y) ⟨w,hw⟩
   have h0 (y z : V d) : zo M y (F z)=δ (QuadraticMap.polar F y z):=by
     have h:=u.val.property.2 y z
     change zo M y (F z)=δ _+zo M z _ at h
     rw [h4 z _ (kR F y z),add_zero] at h
     exact h
   have h7 (y z : V d) : zo M y (F z)=zo M z (F y):=by
     rw [h0,h0,QuadraticMap.polar_comm F y z]
   have h5 (y : V d) : zo M y (F y)=0:=by
     rw [h0,F.polar_self]
     have h : 2 • F y=0:=by
       funext i;change 2 • F y i=0;rw [two_nsmul];exact (show ∀a:K,a+a=0 by decide) _
     rw [h,map_zero]
   have h8 (i j : Fin k) (hj : j < i) : zo M (x i) (q j)=0 :=
     CF_ hu (.inl ⟨i,⟨j.val,hj⟩⟩)
   have h2 (i j : Fin k) : zo M (x i) (q j)=0:=by
     rcases lt_trichotomy j i with l|rfl|l
     · exact h8 i j l
     · exact h5 (x j)
     · exact (h7 (x i) (x j)).trans (h8 j i l)
   have h9 (i : Fin k) : w2 M (x i)=0 :=
     v0 B b q hq _ (fun w hw=>h4 _ w hw) (h2 i)
   have h6 (y : V d) : w2 M y=0:=by
     apply v0 B b q hq (w2 M y) (fun w hw=>h4 y w hw)
     intro i
     exact (h7 y (x i)).trans (DFunLike.congr_fun (h9 i) (F y))
   have ha : M=0:=by
     ext i j
     have h:=DFunLike.congr_fun (h6 (qh i)) (qh j)
     change zo M (qh i) (qh j)=0 at h
     rw [xY] at h
     simpa [Matrix.mulVec,dotProduct,qh,Pi.single_apply,mul_ite] using h
   have le : B ≤ δ.ker:=by
     apply Submodule.span_le.mpr
     rintro _ ⟨⟨y,z⟩,rfl⟩
     exact (h0 y z).symm.trans (DFunLike.congr_fun (h6 y) (F z))
   have zeroδ := v0 B b q hq δ le (fun i=>CF_ hu (.inr i))
   exact SE_ (SE_ (Prod.ext ha zeroδ))
 have h1:=LinearMap.finrank_le_finrank_of_injective h3
 rw [Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card] at h1
 change _ ≤ Nat.card ((((i : Fin k) × Fin i.val) ⊕ Fin k)) at h1
 rw [Nat.card_sum,ze.vw.xC,Nat.card_fin] at h1
 have e:=jk k
 dsimp only [zZ] at e
 change _ ≤ k*(k+1)/2
 have he : k*(k+1)=k^2+k:=by ring
 rw [he,←e];omega
end zk
end
section
namespace zk
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
lemma yL {M : Matrix (Fin d) (Fin s) K}
   (h : qa F ≤ M.mulVecLin.ker) : zz M F:=by
 intro x y z
 have e (u v : V d) : M.mulVec (QuadraticMap.polar F u v)=0:=h (kR F u v)
 simp only [zo,e,dotProduct_zero,sub_zero]
lemma ZC (hs : Submodule.span K (Set.range (F : V d → V s))=⊤) :
   ∃ M : Matrix (Fin d) (Fin s) K,zz M F ∧ M.rank=Module.finrank K (V s ⧸ qa F):=by
 let B:=qa F
 obtain ⟨g,hg⟩:=(Ve F).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (QT F hs))
 have h0 : Function.Injective g:=(show Function.LeftInverse (Ve F) g from fun x=>DFunLike.congr_fun hg x).injective
 let h:=g.comp B.mkQ
 let M:=LinearMap.toMatrix' h
 have h1 : M.mulVecLin=h:=LinearMap.ext (fun w=>LinearMap.toMatrix'_mulVec h w)
 refine ⟨M,yL F (fun w hw=>?_),?_⟩
 · change M.mulVecLin w=0
   rw [h1]
   change g (B.mkQ w)=0
   rw [show B.mkQ w=0 from (Submodule.Quotient.mk_eq_zero B).mpr hw,map_zero]
 · change Module.finrank K M.mulVecLin.range=_
   rw [h1,LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr B.mkQ_surjective),LinearMap.finrank_range_of_inj h0]
end zk
end
section
namespace zk
open scoped Matrix
variable {d s : ℕ} (F : Q d s)
def vB : V d→ₗ[K] V d→ₗ[K] qa F where
 toFun x:=(F.polarBilin x).codRestrict _ (fun y=>kR F x y)
 map_add' x y:=LinearMap.ext (fun w=>SE_ (DFunLike.congr_fun (F.polarBilin.map_add x y) w))
 map_smul' c x:=LinearMap.ext (fun w=>SE_ (DFunLike.congr_fun (F.polarBilin.map_smul c x) w))
lemma Jl : zH.z3 (vB F) ⊤=⊤ := by
 classical
 let B:=qa F
 let U:=zH.z3 (vB F) ⊤
 have h0 : B ≤ U.map B.subtype:=Submodule.span_le.mpr (by
   rintro _ ⟨⟨x,y⟩,rfl⟩
   refine ⟨vB F x y,Submodule.subset_span ⟨(⟨x,Submodule.mem_top⟩,⟨y,Submodule.mem_top⟩),rfl⟩,rfl⟩)
 apply top_unique
 intro w _
 obtain ⟨v,hv,e⟩:=h0 w.property
 exact SE_ e ▸ hv
lemma VG {D : Submodule K (V d)} (zcv : zH.z3 (vB F) D=⊤)
   (M : Matrix (Fin d) (Fin s) K) (hJ : zz M F)
   (hz : ∀x:D,∀w:qa F,zo M x.val w.val=0) :
   ∀x : V d,∀w:qa F,zo M x w.val=0:=by
 intro x
 let L:=(w2 M x).comp (qa F).subtype
 have ke : zH.z3 (vB F) D ≤ L.ker:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨⟨y,z⟩,rfl⟩
   change zo M x (QuadraticMap.polar F y.val z.val)=0
   have hy : zo M y.val (QuadraticMap.polar F x z.val)=0:=hz y (vB F x z.val)
   have hz' : zo M z.val (QuadraticMap.polar F x y.val)=0:=hz z (vB F x y.val)
   rw [hJ x y.val z.val,hy,hz',sub_zero]
 rw [zcv] at ke
 exact fun w=>ke (Submodule.mem_top)
lemma Jr {D : Submodule K (V d)}
   (M : Matrix (Fin d) (Fin s) K) {ι κ : Type} (A : Module.Basis ι K D) (B : Module.Basis κ K (qa F))
   (hz : ∀i j,zo M (A i).val (B j).val=0) :
   ∀x:D,∀w:qa F,zo M x.val w.val=0:=by
 have on (i : ι) : (w2 M (A i).val).comp (qa F).subtype=0 :=
   B.ext (fun j=>hz i j)
 intro x w
 let L:=((dotProductBilin K K).flip (M.mulVec w.val)).comp D.subtype
 have e : L=0:=A.ext (fun i=>DFunLike.congr_fun (on i) w)
 exact DFunLike.congr_fun e x
lemma Vt (R : ℕ) (hr : ∀M : Matrix (Fin d) (Fin s) K,zz M F→M.rank ≤ R) :
   Module.finrank K (LinearMap.range (q6 F))≤(Module.finrank K (qa F)+1)*R:=by
 classical
 let B:=qa F
 obtain ⟨D,sp,h2⟩:=zH.x4 (vB F) (fun x=>by
   apply SE_;change QuadraticMap.polar F x x=0
   have hx : x+x=0:=by funext i;exact (show ∀t:K,t+t=0 by decide) _
   simp only [QuadraticMap.polar,hx,F.map_zero,zero_sub]
   ext i;change -(F x i)-F x i=0;exact (show ∀t:K,-t-t=0 by decide) _)
   (Jl F)
 let a:=Module.finrank K D
 let b:=Module.finrank K B
 let A:=Module.finBasis K D
 let Z:=Module.finBasis K B
 let h3 := LinearMap.range (q6 F)
 let h0 : h3→ₗ[K] Matrix (Fin a) (Fin b) K:={
   toFun:=fun f i j=>f.val (A i).val (Z j)
   map_add' _ _:=rfl,map_smul' _ _:=rfl }
 have h4 : Function.Injective h0:=by
   apply LinearMap.ker_eq_bot.mp
   apply le_bot_iff.mp
   rintro ⟨_,p,rfl⟩ hp
   apply SE_;funext x w
   exact VG F sp p.val.1 p.property.1 (Jr F _ A Z (fun i j=>
     CA_ (fun m:Matrix (Fin a) (Fin b) K=>m i j) (show h0 _=0 from hp))) x w
 let X : Matrix (Fin a) (Fin d) K:=fun i=>(A i).val
 let Z' : Matrix (Fin s) (Fin b) K:=fun i j=>(Z j).val i
 have rank (T : LinearMap.range h0) : T.val.rank ≤ R:=by
   obtain ⟨⟨_,p,rfl⟩,e⟩:=T.property
   have he : h0 ⟨q6 F p,⟨p,rfl⟩⟩=X*(p.val.1*Z'):=by
     ext i j
     change zo p.val.1 (A i).val (Z j).val=_
     rfl
   rw [←e,he]
   exact ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)).trans (hr _ p.property.1)
 have h1:=zH.Js (LinearMap.range h0) R rank
 rw [LinearMap.finrank_range_of_inj h4] at h1
 exact h1.trans (MLR_ R (max_le h2 (Nat.le_succ _)))
end zk
end
namespace zk
lemma VK {d s : ℕ} (F : Q d s)
   (hs : Submodule.span K (Set.range (F : V d→V s))=⊤)
   (R : ℕ) (hr : ∀M : Matrix (Fin d) (Fin s) K,zz M F→M.rank ≤ R) :
   Module.finrank K (q5 F)≤(s+1)*R:=by
 let b:=Module.finrank K (qa F)
 let k:=Module.finrank K (V s ⧸ qa F)
 have h2 : k+b=s:=(Submodule.finrank_quotient_add_finrank (qa F)).trans (Module.finrank_fin_fun K)
 have range:=Vt F R hr
 have h1:=wM F hs
 obtain ⟨M,hM,hk⟩:=ZC F hs
 have kr : k ≤ R:=hk.ge.trans (hr M hM)
 have eq:=LinearMap.finrank_range_add_finrank_ker (q6 F)
 change _≤(b+1)*R at range
 change _ ≤ k*(k+1)/2 at h1
 have h0 : k*(k+1)/2 ≤ k*R:=by
   by_cases z : k=0
   · simp [z]
   have a:=MLL_ k (show k+1 ≤ 2*R by omega)
   apply (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)).mpr
   nlinarith only [a]
 calc _=_:=eq.symm
      _ ≤ (b+1)*R+k*R:=Nat.add_le_add range (h1.trans h0)
      _=(s+1)*R:=by rw [←Nat.add_mul];congr 1;omega
end zk

section
namespace zh.zn
open zj ze.zc
open scoped commutatorElement
variable {E : Type*} [Group E]
def j7 (x : E) : zb E:=⟨x*x,Subgroup.subset_closure ⟨x,rfl⟩⟩
def qQ (x y : E) : zb E:=⟨⁅x,y⁆,qw E (zl x y).property⟩
def wF (w : zb E) : zd E:=⟨w.val*w.val,Subgroup.subset_closure (.inl ⟨w,rfl⟩)⟩
def zY (w : zb E) (x : E) : zd E:=⟨⁅w.val,x⁆,Subgroup.subset_closure (.inr ⟨(w,x),rfl⟩)⟩
variable (hc : zd E ≤ Subgroup.center E) (hb : ∀ z : zd E,z*z=1)
include hc in
lemma ZR (w : zb E) (x y : E) : zY w (x*y)=zY w x*zY w y:=by
 apply SE_
 change ⁅w.val,x*y⁆=⁅w.val,x⁆*⁅w.val,y⁆
 have hz:=Subgroup.mem_center_iff.mp (hc (zY w y).property) x
 rw [commutatorElement_mul_right_eq_mul_conj]
 change x*⁅w.val,y⁆=⁅w.val,y⁆*x at hz
 calc ⁅w.val,x⁆*x*⁅w.val,y⁆*x⁻¹ = ⁅w.val,x⁆*(x*⁅w.val,y⁆)*x⁻¹ := by group
      _=_:=by rw [hz];group
include hc in
lemma K1 (w v : zb E) (x : E) : zY (w*v) x=zY w x*zY v x:=by
 apply SE_
 change ⁅w.val*v.val,x⁆=⁅w.val,x⁆*⁅v.val,x⁆
 have hz:=Subgroup.mem_center_iff.mp (hc (zY v x).property) w.val
 have hz' := Subgroup.mem_center_iff.mp (hc (zY v x).property) ⁅w.val,x⁆
 change w.val*⁅v.val,x⁆=⁅v.val,x⁆*w.val at hz
 rw [commutatorElement_mul_left_eq_conj_mul,hz,mul_inv_cancel_right]
 exact hz'.symm
include hc hb in
lemma kJ (w v : zb E) : Commute w.val v.val:=by
 have h : zb E ≤ Subgroup.centralizer {w.val}:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨g,rfl⟩
   apply Subgroup.mem_centralizer_iff.mpr
   rintro z hz
   obtain rfl:=Set.mem_singleton_iff.mp hz
   apply commutatorElement_eq_one_iff_mul_comm.mp
   have e : zY w (g*g)=1:=(ZR hc w g g).trans (hb _)
   exact CA_ Subtype.val e
 exact Subgroup.mem_centralizer_iff.mp (h v.property) w.val (Set.mem_singleton _)
def YP (μ : zd E →* zX) : zb E →* zX where
 toFun w := μ (wF w)
 map_one' := by rw [show wF (1:zb E)=1 from Subtype.ext (one_mul _),map_one]
 map_mul' w v:=by
   rw [←map_mul]
   apply CA_ μ
   apply SE_
   exact (pow_two _).symm.trans (((kJ hc hb w v).mul_pow 2).trans (by rw [pow_two,pow_two];rfl))
def zaW (μ : zd E →* zX) : zb E →* (E →* zX) where
 toFun w:={
   toFun x := μ (zY w x)
   map_one' := by rw [show zY w 1=1 from Subtype.ext (by simp [zY]),map_one]
   map_mul' x y:=by rw [ZR hc,map_mul] }
 map_one' := by ext x;change μ (zY 1 x)=1;rw [show zY (1:zb E) x=1 from Subtype.ext (by simp [zY]),map_one]
 map_mul' w v:=by ext x;change μ (zY (w*v) x)=_;rw [K1 hc,map_mul];rfl
include hc hb in
lemma VS (μ : zd E →* zX) (x y : E) :
   μ (zY (j7 y) x)=μ (wF (qQ x y))*μ (zY (qQ x y) y):=by
 let c := ⁅x,y⁆
 let h := ⁅c,y⁆
 have hh : h∈Subgroup.center E:=hc (zY (qQ x y) y).property
 have h0 : h⁻¹=h:=inv_eq_of_mul_eq_one_left (CA_ Subtype.val (hb (zY (qQ x y) y)))
 have swap : y*c*y⁻¹=h*c:=by
   rw [←h0,commutatorElement_inv,commutatorElement_def];group
 have e : ⁅x,y*y⁆=(c*c)*h:=by
   rw [commutatorElement_mul_right_eq_mul_conj]
   change c*y*c*y⁻¹=(c*c)*h
   calc c*y*c*y⁻¹=c*(y*c*y⁻¹):=by group
        _=_:=by rw [swap,←Subgroup.mem_center_iff.mp hh c];group
 have ei : ⁅y*y,x⁆=⁅x,y*y⁆ := by
   exact ((inv_eq_of_mul_eq_one_left (CA_ Subtype.val (hb (zY (j7 y) x)))).symm).trans (commutatorElement_inv ..)
 rw [←map_mul]
 exact CA_ μ (SE_ (ei.trans e))
end zh.zn
end
section
namespace zk
open zj ze.zc zh.zn
open scoped Matrix commutatorElement
variable {E : Type*} [Group E] {d s : ℕ}
structure vE (E : Type*) [Group E] {d s : ℕ} (F : Q d s) where
 base : E →* Multiplicative (V d)
 fiber : zb E →* Multiplicative (V s)
 jl : Function.Surjective base
 Xl : Function.Surjective fiber
 central : zd E ≤ Subgroup.center E
 binary : ∀ z : zd E,z*z=1
 Wh : ∀ w : zb E,w ∈ fiber.ker → w.val∈Subgroup.center E ∧ w.val*w.val=1
 zbB : ∀ (w : zb E) (x : E),x∈base.ker → Commute w.val x
 diag : ∀ y,(fiber (j7 y)).toAdd=F (base y).toAdd
 polar : ∀ x y,(fiber (qQ x y)).toAdd=QuadraticMap.polar F (base x).toAdd (base y).toAdd
structure Qi {F : Q d s} (A : vE E F) (μ : zd E →* zX)
   (p : Matrix (Fin d) (Fin s) K × Module.Dual K (V s)) : Prop where
 bracket : ∀ w x,zo p.1 (A.base x).toAdd (A.fiber w).toAdd=(μ (zY w x)).toAdd
 square : ∀ w,p.2 (A.fiber w).toAdd=(μ (wF w)).toAdd
lemma Z1 {F : Q d s} (A : vE E F) (μ : zd E →* zX) :
   ∃ p : q5 F,Qi A μ p.val:=by
 let T:=zaW A.central μ
 let S:=YP A.central A.binary μ
 have hk (w : zb E) (hw : w∈A.fiber.ker) : wF w=1:=SE_ (A.Wh w hw).2
 have h1 : A.fiber.ker ≤ S.ker:=by
   intro w hw
   change μ (wF w)=1
   rw [hk w hw,map_one]
 let δ := A.fiber.liftOfSurjective A.Xl (⟨S,h1⟩ : {h : zb E→*zX // A.fiber.ker ≤ h.ker})
 let l : V s →ₗ[K] K:=(show V s →+ K from {
   toFun x:=(δ (.ofAdd x)).toAdd
   map_zero' := CA_ Multiplicative.toAdd δ.map_one
   map_add' x y:=CA_ Multiplicative.toAdd (δ.map_mul (.ofAdd x) (.ofAdd y)) }).toZModLinearMap 2
 have hl (w : zb E) : l (A.fiber w).toAdd=(μ (wF w)).toAdd :=
   CA_ (fun h : {h : zb E→*zX // A.fiber.ker ≤ h.ker}=>(h.val w).toAdd)
      ((A.fiber.liftOfSurjective A.Xl).left_inv ⟨S,h1⟩)
 have h4 : A.fiber.ker ≤ T.ker:=by
   intro w hw
   apply MonoidHom.ext
   intro x
   change μ (zY w x)=1
   rw [show zY w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
     (Subgroup.mem_center_iff.mp (A.Wh w hw).1 x).symm),map_one]
 have h3 (w : zb E) : A.base.ker≤(T w).ker:=by
   intro x hx
   change μ (zY w x)=1
   rw [show zY w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (A.zbB w x hx).eq),map_one]
 obtain ⟨t,ht⟩:=y1 A.fiber A.Xl A.base A.jl T h4 h3
 let M:=wP t
 have h0 (w : zb E) (x : E) : zo M (A.base x).toAdd (A.fiber w).toAdd=(μ (zY w x)).toAdd :=
   (Qz t ..).trans (CA_ Multiplicative.toAdd (ht w x))
 have hj : zz M F:=by
   intro x y z
   obtain ⟨u,hu⟩:=A.jl (.ofAdd x)
   obtain ⟨v,hv⟩:=A.jl (.ofAdd y)
   obtain ⟨w,hw⟩:=A.jl (.ofAdd z)
   change (A.base u).toAdd=x at hu;change (A.base v).toAdd=y at hv;change (A.base w).toAdd=z at hw
   rw [←hu,←hv,←hw,←A.polar,←A.polar,←A.polar,h0,h0,h0]
   have h2 (a b c : E) : ⁅⁅a,b⁆,c⁆∈Subgroup.center E:=A.central (zY (qQ a b) c).property
   have h : zY (qQ v w) u=zY (qQ u w) v*(zY (qQ u v) w)⁻¹ :=
     SE_ (wA h2 u v w)
   rw [h,map_mul,map_inv,sub_eq_add_neg];rfl
 refine ⟨⟨(M,l),hj,?_⟩,⟨h0,hl⟩⟩
 intro x y
 obtain ⟨u,hu⟩:=A.jl (.ofAdd x)
 obtain ⟨v,hv⟩:=A.jl (.ofAdd y)
 change (A.base u).toAdd=x at hu;change (A.base v).toAdd=y at hv
 change zo M x (F y)=l (QuadraticMap.polar F x y)+zo M y (QuadraticMap.polar F x y)
 rw [←hu,←hv,←A.polar,←A.diag,h0,h0,hl]
 exact CA_ Multiplicative.toAdd (VS A.central A.binary μ u v)
lemma Kf {F : Q d s} (A : vE E F) {μ η : zd E →* zX}
   {p : Matrix (Fin d) (Fin s) K × Module.Dual K (V s)}
   (hr : Qi A μ p) (hs : Qi A η p) : μ=η := by
 let L:=(μ.eqLocus η).map (zd E).subtype
 have h0 : zd E ≤ L:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
   · exact ⟨wF w,Multiplicative.toAdd.injective ((hr.square w).symm.trans (hs.square w)),rfl⟩
   · exact ⟨zY w x,Multiplicative.toAdd.injective ((hr.bracket w x).symm.trans (hs.bracket w x)),rfl⟩
 apply MonoidHom.ext
 intro z
 obtain ⟨w,hw,eq⟩:=h0 z.property
 exact (SE_ eq : w=z) ▸ hw
noncomputable def ZL {F : Q d s} (A : vE E F) (μ : zd E →* zX) : q5 F :=
 (Z1 A μ).choose
lemma Ji {F : Q d s} (A : vE E F) : Function.Injective (ZL A):=by
 intro μ η he
 have h : Qi A η (ZL A μ).val:=by
   rw [he]
   exact (Z1 A η).choose_spec
 exact Kf A ((Z1 A μ).choose_spec) h
end zk
end
section
namespace zk
open ze ze.zc zj
open zh.zn
open scoped Matrix commutatorElement
variable {d s : ℕ} (B : V d →+ V d →+ V s)
lemma ZH {j : ℕ} (x : V j) : x+x=0:=by
 funext i
 exact (show ∀ a : K,a+a=0 by decide) (x i)
lemma vY (x : za B) :
   x*x=wb B (zR B x.base):=by
 apply za.ext
 · exact ZH _
 · change x.fiber+x.fiber+B x.base x.base=B x.base x.base
   rw [ZH,zero_add]
lemma VA (x y : za B) :
   ⁅x,y⁆=wb B (QuadraticMap.polar (zR B) x.base y.base):=by
 rw [←K0,za.z9,za.z9]
 rfl
lemma vZ (hs : Submodule.span K (Set.range (zR B : V d → V s))=⊤) :
   zb (za B)=(za.qP B).ker:=by
 apply le_antisymm
 · apply (Subgroup.closure_le _).mpr
   rintro _ ⟨v,rfl⟩
   exact ZH _
 have h : Submodule.span K (Set.range (zR B : V d → V s)) ≤ zbk B (zb (za B)):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨x,rfl⟩
   change wb B (zR B x)∈zb (za B)
   exact (vY B (YE B x)) ▸ (j7 (YE B x)).property
 rw [hs] at h
 rintro ⟨x,w⟩ (hx:x=0)
 subst x
 exact h (Submodule.mem_top : w ∈ (⊤ : Submodule K (V s)))
variable {E : Type*} [Group E] (f : E →* za B) (hf : Function.Surjective f)
variable (hs : Submodule.span K (Set.range (zR B : V d → V s))=⊤)
include hf hs in
lemma vr (w : zb E) : (f w.val).base=0 :=
 (vZ B hs ▸ (zi.zE f hf).le ⟨w.val,w.property,rfl⟩ :
   f w.val ∈ (za.qP B).ker)
def w8 : zb E →* Multiplicative (V s) where
 toFun w := .ofAdd (f w.val).fiber
 map_one' := by change (f 1).fiber=0; rw [f.map_one];rfl
 map_mul' u v:=by
   change (f (u.val*v.val)).fiber=(f u.val).fiber+(f v.val).fiber
   rw [f.map_mul,za.Vy,vr B f hf hs u,B.map_zero]
   simp
lemma Zy : Function.Surjective (w8 B f hf hs):=by
 intro w
 have h : wb B w.toAdd∈(zb E).map f:=by
   rw [zi.zE f hf,vZ B hs]
   rfl
 obtain ⟨u,hu,eq⟩:=h
 exact ⟨⟨u,hu⟩,CA_ za.fiber eq⟩
noncomputable def Zt (hc : f.ker ≤ Subgroup.center E)
   (hb : ∀ z : f.ker,z*z=1) : vE E (zR B):=by
 let base:=(za.qP B).comp f
 let fiber:=w8 B f hf hs
 have kill : zd E ≤ f.ker:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
   · change f (w.val*w.val)=1
     rw [f.map_mul,vY,vr B f hf hs w]
     have h : zR B 0=0:=(zR B).map_zero
     rw [h];rfl
   · change f ⁅w.val,x⁆=1
     rw [map_commutatorElement]
     have c : f w.val∈Subgroup.center (za B):=by
       have e : f w.val=wb B (f w.val).fiber :=
         za.ext (vr B f hf hs w) rfl
       rw [e];exact za.wR _
     exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp c _).symm
 have binary (z : zd E) : z*z=1:=SE_ (CA_ (fun v : f.ker=>(v : E)) (hb ⟨z.val,kill z.property⟩))
 refine ⟨base,fiber,(Vs B).comp hf,Zy B f hf hs,kill.trans hc,binary,?_,?_,?_,?_⟩
 · intro w hw
   have eq : f w.val=1:=za.ext (vr B f hf hs w) (show (f w.val).fiber=0 from hw)
   exact ⟨hc eq,CA_ Subtype.val (hb ⟨w.val,eq⟩)⟩
 · intro w x hx
   have mem : wb B (f x).fiber∈(zb E).map f:=by
     rw [zi.zE f hf,vZ B hs];rfl
   obtain ⟨v,hv,eq⟩:=mem
   have eq' : f v=f x:=eq.trans (za.ext (show 0=(f x).base from Eq.symm hx) rfl)
   have cent : v⁻¹*x∈Subgroup.center E:=hc (show f (v⁻¹*x)=1 by rw [f.map_mul,f.map_inv,eq',inv_mul_cancel])
   have h1:=kJ (kill.trans hc) binary w ⟨v,hv⟩
   have h2 : Commute w.val (v⁻¹*x):=Subgroup.mem_center_iff.mp cent _
   simpa using h1.mul_right h2
 · intro x
   change (f (x*x)).fiber=zR B (f x).base
   rw [f.map_mul,vY];rfl
 · intro x y
   change (f ⁅x,y⁆).fiber=QuadraticMap.polar (zR B) (f x).base (f y).base
   rw [map_commutatorElement,VA];rfl
end zk
end
section
namespace zk
open ze ze.zc zj
open zh.zn
open scoped BigOperators
lemma yI {S : Type*} [Group S] [Finite S] {k : ℕ}
   (hs : ∀x:S,x*x=1) (hsize : Nat.card S=2^k) : 2^k ≤ Nat.card (S→*zX):=by
 obtain ⟨i⟩:=zC hs hsize
 let h2 (v : Fin k → ZMod 2) : Multiplicative (Fin k → ZMod 2) →* zX:={
   toFun:=fun x=>Multiplicative.ofAdd (∑j,v j*x.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' := fun x y=>by
     change (∑j,v j*(x.toAdd j+y.toAdd j))=(∑j,v j*x.toAdd j)+(∑j,v j*y.toAdd j)
     simp [mul_add,Finset.sum_add_distrib] }
 let h0 (v : Fin k → ZMod 2) : S →* zX:=(h2 v).comp i.toMonoidHom
 have ev (v : Fin k→ZMod 2) (j : Fin k) : h0 v (i.symm (Multiplicative.ofAdd (Pi.single j 1))) =
     Multiplicative.ofAdd (v j):=by
   change (∑l : Fin k,v l*((i (i.symm (Multiplicative.ofAdd (Pi.single j 1)))).toAdd l))=_
   rw [i.apply_symm_apply]
   simp [Pi.single_apply,mul_ite]
   rfl
 have h1 : Function.Injective h0:=by
   intro v w h
   funext j
   have h' := CA_ (fun g : S →* zX=>g (i.symm (Multiplicative.ofAdd (Pi.single j 1)))) h
   exact (ev v j).symm.trans (h'.trans (ev w j))
 let _ : Finite (S→*zX):=Finite.of_injective (fun g : S→*zX=>(g : S→zX)) DFunLike.coe_injective
 simpa only [Nat.card_fun,Nat.card_zmod,Nat.card_fin] using Nat.card_le_card_of_injective _ h1
lemma y0 {d s t : ℕ} (B : V d →+ V d →+ V s)
   (hs : Submodule.span K (Set.range (zR B : V d → V s))=⊤)
   (π : FreeGroup (Fin t) →* za B) (hπ : Function.Surjective π) :
   xq π ≤ Module.finrank K (q5 (zR B)):=by
 let _ : Finite (za B):=Finite.of_equiv _ (za.xA B).symm
 have h0 : Nat.card (za B)=2^(d+s):=by simp [za.card,V,←Nat.pow_add]
 have he:=v8 π hπ
 rw [h0,←pow_add] at he
 let _ : Finite (xM π):=Nat.finite_of_card_ne_zero (he ▸ Nat.ne_of_gt (Nat.two_pow_pos _))
 let A:=Zt B (xh π) (Kc π hπ) hs (j3 π) (yH π)
 let _ : Finite (Module.Dual K (V s)):=Finite.of_injective (fun l : Module.Dual K (V s)=>(l : V s→K)) DFunLike.coe_injective
 have h:=(yI A.binary (yw π hπ h0)).trans
   (CI_ (ZL A) (Ji A))
 let _ : Fintype (q5 (zR B)):=Fintype.ofFinite _
 have hd:=Module.card_eq_pow_finrank (K:=K) (V:=q5 (zR B))
 rw [←Nat.card_eq_fintype_card,ZMod.card] at hd
 apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
 exact h.trans_eq hd
end zk
end
section
namespace zk
open zh.zn ze ze.zc
lemma Ws {d s t : ℕ} (B : V d →+ V d →+ V s)
   (hs : Submodule.span K (Set.range (zR B : V d→V s))=⊤)
   (π : FreeGroup (Fin t)→* za B) (hπ : Function.Surjective π)
   (R : ℕ) (hr : ∀M : Matrix (Fin d) (Fin s) K,zz M (zR B)→M.rank ≤ R) :
   xq π≤(s+1)*R :=
 (y0 B hs π hπ).trans (VK (zR B) hs R hr)
end zk
end
section
namespace zh.zn
variable {d r s : ℕ} {Q V : Type} [Group Q] [Group V] [Finite Q] [Finite V]
noncomputable def vM {m : ℕ} (c : XT 2 m) : Fin (m*(m+1)/2) → FreeGroup (Fin m):=by
 classical
 let _:=Fintype.ofFinite (Gen m)
 let _:=Fintype.ofFinite (Rel m)
 let eg : Gen m ≃ Fin m:=Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card,J8])
 let er : Rel m ≃ Fin (m*(m+1)/2):=Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card,← ZS];simp)
 exact fun j=>FreeGroup.freeGroupCongr eg (vK c (er.symm j))
noncomputable def zao {m : ℕ} (c : XT 2 m) : ZF c ≃* Grp (vM c):=by
 classical
 let _:=Fintype.ofFinite (Gen m)
 let _:=Fintype.ofFinite (Rel m)
 let eg : Gen m ≃ Fin m:=Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card,J8])
 let er : Rel m ≃ Fin (m*(m+1)/2):=Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card,← ZS];simp)
 have he : Set.range (vM c)=(FreeGroup.freeGroupCongr eg) '' Set.range (vK c):=by
   ext x
   constructor
   · rintro ⟨j,rfl⟩
     exact ⟨_,⟨er.symm j,rfl⟩,rfl⟩
   · rintro ⟨_,⟨j,rfl⟩,rfl⟩
     exact ⟨er j,by change (FreeGroup.freeGroupCongr eg) (vK c (er.symm (er j)))=_; rw [er.symm_apply_apply]⟩
 change _ ≃* PresentedGroup (Set.range _)
 rw [he]
 exact PresentedGroup.equivPresentedGroup _ eg
lemma yn (hV : Nat.card V=2^d) (hQ : Nat.card Q=2^(d+s))
   (f : Q →* V) (hf : Function.Surjective f) (hΦ : f.ker ≤ frattini Q) :
   ∃ R : Fin (d*(d+1)/2+s*d) → FreeGroup (Fin d),Nonempty (Grp R ≃* Q):=by
 obtain ⟨c,g,hg⟩:=JF Nat.prime_two d V hV
 let _:=XS (p:=2) (by decide) d c
 let R:=vM c
 let h0:=zao c
 let _ : Finite (Grp R):=Finite.of_equiv (ZF c) h0.toEquiv
 have hc : Nat.card (ZF c)=2^d :=
   le_antisymm (YI (by decide) d c) (hV ▸ Nat.card_le_card_of_surjective g hg)
 have hR : Nat.card (Grp R)=2^d:=(Nat.card_congr h0.symm.toEquiv).trans hc
 obtain ⟨a,v,hv⟩:=Ko R hR (g.comp h0.symm.toMonoidHom) (hg.comp h0.symm.surjective) hV s hQ f hf hΦ
 let _:=Q2 R s a
 have H : Nat.card (Grp (run R a))=Nat.card Q:=by
   apply le_antisymm _ (Nat.card_le_card_of_surjective v hv)
   simpa only [hR,hQ,pow_add] using W8 R s a
 let h1:=MulEquiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).2 ⟨hv,H⟩)
 have h : ∃ R' : Fin (y2 d (d*(d+1)/2) s) → FreeGroup (Fin d),Nonempty (Grp R' ≃* Q):=⟨run R a,⟨h1⟩⟩
 rw [← zaC d (d*(d+1)/2) s]
 exact h
end zh.zn
end
section
namespace zv.vO
open zf.zx zk ze
open ze.zc (zb zR qp)
open zj (zd ql)
open zh zh.zn
variable {d s : ℕ} (R : Y6 d s) (B : V d →+ V d →+ V s)
lemma Yx (hw : Nat.card (zb (za B))=2^s) :
   Submodule.span K (Set.range (zR B : V d→V s))=⊤ := by
 let _ : Finite (za B):=Finite.of_equiv _ (za.xA B).symm
 let W:=Submodule.span K (Set.range (zR B : V d→V s))
 let h0 : Multiplicative (V s) →* za B :=
   { toFun:=fun u=>wb B u.toAdd,map_one' := rfl,map_mul' := fun u v=>Wl B _ _ }
 let H:=W.toAddSubgroup.toSubgroup.map h0
 have h1 : zb (za B) ≤ H:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨x,rfl⟩
   exact ⟨Multiplicative.ofAdd (zR B x.base),
     (Submodule.subset_span ⟨x.base,rfl⟩ : zR B x.base∈W),(vY B x).symm⟩
 let p:=za.qP B
 have hk : H ≤ p.ker:=by rintro _ ⟨w,hw,rfl⟩;rfl
 have hc : Nat.card (za B)=2^(d+s):=by simp [za.card,V,←Nat.pow_add]
 have hc' := qy Nat.prime_two hc (xK d) p (Vs B)
 have eq : zb (za B)=p.ker:=Subgroup.eq_of_le_of_card_ge (h1.trans hk) (by omega)
 apply eq_top_iff.mpr
 intro w _
 have hm : wb B w∈H:=h1 (eq.ge (show wb B w∈p.ker from rfl))
 obtain ⟨u,hu,he⟩:=hm
 have e : u.toAdd=w:=CA_ za.fiber he
 exact e ▸ hu
lemma X7 {P Q : Type} [Group P] [Group Q] (e : P≃*Q) (m t : ℕ) :
   qn P m t=qn Q m t:=by
 have h0 {A C : Type} [Group A] [Group C] (e : A≃*C) :
     qn A m t⊆qn C m t:=by
   rintro v ⟨G,h,⟨f,hf,hk⟩,he⟩
   refine ⟨G,h,⟨e.toMonoidHom.comp f,e.surjective.comp hf,?_⟩,he⟩
   exact fun x hx=>hk (e.injective ((show e (f x)=1 from hx).trans e.map_one.symm))
 exact Set.Subset.antisymm (h0 e) (h0 e.symm)
lemma zaL (R : Y6 d s) : ∃π : FreeGroup (Fin d)→*R.group,Function.Surjective π := by
 obtain ⟨S,⟨e⟩⟩:=yn (xK d) R.size R.elementary R.onto
   (R.ker_eq ▸ qp R.size)
 exact ⟨e.toMonoidHom.comp (PresentedGroup.mk (Set.range S)),e.surjective.comp (PresentedGroup.mk_surjective _)⟩
lemma jE (e : za B≃*R.group) :
   (∀t,0 < t→(qn R.group (d+s) t).Nonempty→0 < qi (zR B)) ∧
   ∀ {t Δ : ℕ},10000 ≤ d → s ≤ d → 1000*Δ ≤ d+1000 → 2*(s+t) ≤ d+2*Δ+1 →
     let w:=t-(d/2-1000)
     let U:=2*Δ+12
     (qn R.group (d+s) t).ncard ≤
       (d+3)^t*2^(t*(xz d s+(s+1)*qi (zR B))+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 let _ : Finite (za B):=Finite.of_equiv R.group e.symm.toEquiv
 have hc:=(Nat.card_congr e.toEquiv).trans R.size
 have hw:=Nat.card_congr (e.subgroupMap (zb _)).toEquiv
 change Nat.card (zb (za B))=Nat.card ((zb _).map e.toMonoidHom) at hw
 rw [zi.zE e.toMonoidHom e.surjective,R.width] at hw
 have h2:=Yx B hw
 have hz : zd (za B)=⊥ := by
   apply eq_bot_iff.mpr
   intro x hx
   have h:=ql e.toMonoidHom e.surjective ⟨x,hx,rfl⟩
   rw [R.jz] at h
   exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp h).trans e.map_one.symm))
 let M : Y6 d s:=⟨FiniteGrp.of (za B),hc,za.qP B,Vs B,
   (vZ B h2).symm,hz,hw⟩
 obtain ⟨π,hπ⟩:=zaL M
 have h1:=Ws B h2 π hπ (qi (zR B)) (fun _ h=>h.XF)
 have h3 (t : ℕ) : qn M.group (d+s) t=qn R.group (d+s) t:=X7 e _ _
 constructor
 · rintro (_|j) ht hn
   · omega
   · by_contra! h
     have h0 : xq π=0:=by rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at h1;exact Nat.eq_zero_of_le_zero h1
     rw [←h3,Xg M π hπ h0] at hn
     exact Set.not_nonempty_empty hn
 · intro t Δ hd hs hΔ ht
   dsimp only
   rw [←h3]
   apply (zam M π hπ hd hs hΔ ht).trans
   gcongr <;> first | exact h1 | decide
end zv.vO
end
section
namespace wG
open CategoryTheory Filter z6 zv
open zv.vO vI
open zj (zd)
open ze ze.zc
open zk
open scoped Classical
lemma Xm {n : ℕ} {a b : qm n}
   (e : zI a ≃* zI b) : a=b:=by
 apply SE_
 rw [← a.property.choose_spec.2,← b.property.choose_spec.2]
 exact Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp)
   (MulEquiv.toGrpIso (X:=(zI a).toGrp) (Y:=(zI b).toGrp) e)⟩
lemma zb8 (d s : ℕ) : Nat.card (zc.P d s)=2^(s*zZ d):=by
 have h0 : Nat.card (zc.yU d)=zZ d:=by
   rw [zc.yU,Nat.card_sum,vw.xC,Nat.card_fin]
   unfold zZ
   omega
 rw [zc.P,Nat.card_fun,h0,zc.V,Nat.card_fun,
   Nat.card_fin,Nat.card_zmod,← pow_mul]
lemma Jw (m d : ℕ) (hdm : d ≤ m) :
   ({c : qm (2^m) | zd (zI c) = ⊥ ∧
     (frattini (zI c)).index=2^d}).ncard ≤ 2^((m - d)*zZ d):=by
 classical
 let S : Set (qm (2^m)):={c | zd (zI c) = ⊥ ∧
   (frattini (zI c)).index=2^d}
 have h3 (c : S) : ∃ a : zc.P d (m - d),
     Nonempty (zc.G a ≃* zI c.val):=by
   let P:=zI c.val
   let K:=zd P
   have hP : Nat.card P=2^m:=jG c.val
   have hK : K = ⊥ := c.property.1
   have hd : (frattini P).index=2^d:=c.property.2
   let e0 : P ⧸ K ≃* P:=(QuotientGroup.quotientMulEquivOfEq hK).trans QuotientGroup.quotientBot
   have h6 : Nat.card (P ⧸ K)=2^m:=(Nat.card_congr e0.toEquiv).trans hP
   have h0 : Nat.card (frattini P)=2^(m - d):=by
     have h2:=(frattini P).index_mul_card
     rw [hd,hP,show m=d+(m - d) by omega,pow_add] at h2
     exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) h2
   have h1 : Function.Injective (QuotientGroup.mk' K):=by
     rw [← MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_mk',hK]
   have h5 : Nat.card (frattini (P ⧸ K))=2^(m - d):=by
     rw [zA h6,
       ← zi.zE (QuotientGroup.mk' K) (QS_ K),
       ← Nat.card_congr (Subgroup.equivMapOfInjective (zb P) (QuotientGroup.mk' K) h1).toEquiv,
       ← zA hP]
     exact h0
   obtain ⟨B,⟨e1⟩⟩:=kA hP hd h5
   exact ⟨xf B+xd B,⟨(jg B).symm.trans (e1.trans e0)⟩⟩
 let f (c : S) : zc.P d (m - d):=(h3 c).choose
 have hf : Function.Injective f:=by
   intro a b hab
   obtain ⟨ea⟩:=(h3 a).choose_spec
   obtain ⟨eb⟩:=(h3 b).choose_spec
   have h7 : zc.G (f a) ≃* zc.G (f b):=hab ▸ MulEquiv.refl _
   exact SE_ (Xm (ea.symm.trans (h7.trans eb)))
 have h4:=CI_ f hf
 rw [Nat.card_coe_set_eq,zb8] at h4
 exact h4
lemma Kl {m d : ℕ} (hdm : d ≤ m) :
   27*((m - d)*zZ d) ≤ 2*m^3+4*m^2:=by
 have h2:=zk.jk d
 have hZ : (27 : ℤ)*((m : ℤ) - d)*((d : ℤ)^2+d) ≤ 2*(2*(m : ℤ)^3+4*(m : ℤ)^2):=by
   have h6 : (0 : ℤ) ≤ d:=by positivity
   have h5 : (0 : ℤ) ≤ m:=by positivity
   have h7 : (d : ℤ) ≤ m:=by exact_mod_cast hdm
   have h1 : 4*(m : ℤ)^3 - 27*((m : ℤ) - d)*(d : ℤ)^2 =
       (3*(d : ℤ) - 2*m)^2*(3*d+m):=by ring
   have h3 : 4*(8*(m : ℤ)^2 - 27*((m : ℤ) - d)*(d : ℤ)) =
       5*(m : ℤ)^2+27*(2*(d : ℤ) - m)^2:=by ring
   have p1 : 0 ≤ (3*(d : ℤ) - 2*m)^2*(3*d+m):=by positivity
   have p2 : 0 ≤ 5*(m : ℤ)^2+27*(2*(d : ℤ) - m)^2:=by positivity
   nlinarith only [h1,h3,p1,p2]
 have hN : 27*(m - d)*(d^2+d) ≤ 2*(2*m^3+4*m^2):=by
   have h0 : ((m - d : ℕ) : ℤ)=(m : ℤ) - d:=Nat.cast_sub hdm
   have hZ' : ((27*(m - d)*(d^2+d) : ℕ) : ℤ) ≤ ((2*(2*m^3+4*m^2) : ℕ) : ℤ):=by
     push_cast; rw [h0]; exact hZ
   exact Nat.cast_le.mp hZ'
 have h4 : 2*(27*((m - d)*zZ d))=27*(m - d)*(d^2+d):=by
   rw [← h2]; ring
 omega
lemma VE (m : ℕ) :
   ({c : qm (2^m) | zd (zI c) = ⊥}).ncard^27 ≤
     2^(2*m^3+4*m^2+27*m):=by
 classical
 let C0 : Set (qm (2^m)):={c | zd (zI c) = ⊥}
 let S (d : Fin (m+1)) : Set (qm (2^m)) :=
   {c | zd (zI c) = ⊥ ∧ (frattini (zI c)).index=2^d.val}
 have h0 (c : C0) : ∃ d : Fin (m+1),c.val ∈ S d:=by
   obtain ⟨d,hd⟩:=((IsPGroup.of_card (jG c.val)).to_quotient (frattini (zI c.val))).exists_card_eq
   change (frattini (zI c.val)).index=2^d at hd
   have h2 : 2^d ≤ 2^m:=by
     have hm:=(frattini (zI c.val)).index_mul_card
     rw [hd,jG c.val] at hm
     exact Nat.le_of_dvd (Nat.two_pow_pos m) ⟨_,hm.symm⟩
   have h8 : d ≤ m:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
   exact ⟨⟨d,by omega⟩,c.property,hd⟩
 let g (c : C0) : (d : Fin (m+1)) × S d:=⟨(h0 c).choose,⟨c.val,(h0 c).choose_spec⟩⟩
 have hg : Function.Injective g:=fun a b hab =>
   SE_ (CA_ (fun z : (d : Fin (m+1)) × S d=>z.2.val) hab)
 have h2 : C0.ncard ≤ ∑ d : Fin (m+1),(S d).ncard:=by
   have h1:=CI_ g hg
   rw [Nat.card_coe_set_eq,Nat.card_sigma] at h1
   simpa only [Nat.card_coe_set_eq] using h1
 obtain ⟨d0,_,h6⟩:=Finset.exists_max_image (Finset.univ : Finset (Fin (m+1)))
   (fun d=>(S d).ncard) Finset.univ_nonempty
 have h3 : C0.ncard ≤ (m+1)*(S d0).ncard:=by
   have hs:=Finset.sum_le_card_nsmul Finset.univ (fun d=>(S d).ncard) ((S d0).ncard) h6
   simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h2.trans hs
 have h4 : d0.val ≤ m:=Nat.lt_succ_iff.mp d0.isLt
 have h5 : (S d0).ncard^27 ≤ 2^(2*m^3+4*m^2):=by
   calc (S d0).ncard^27 ≤ (2^((m - d0.val)*zZ d0.val))^27 :=
         PLL_ (Jw m d0.val h4) 27
     _=2^(27*((m - d0.val)*zZ d0.val)):=by rw [← pow_mul,Nat.mul_comm]
     _ ≤ 2^(2*m^3+4*m^2):=PLR_ (by decide) (Kl h4)
 have h7 : (m+1)^27 ≤ 2^(27*m):=by
   calc (m+1)^27 ≤ (2^m)^27:=PLL_ Nat.lt_two_pow_self 27
     _=2^(27*m):=by rw [← pow_mul,Nat.mul_comm]
 calc C0.ncard^27 ≤ ((m+1)*(S d0).ncard)^27:=PLL_ h3 27
   _=(m+1)^27*(S d0).ncard^27:=mul_pow ..
   _ ≤ 2^(27*m)*2^(2*m^3+4*m^2):=Nat.mul_le_mul h7 h5
   _=2^(2*m^3+4*m^2+27*m):=by rw [← pow_add,Nat.add_comm]
lemma VI {d s t r : ℕ} (hd : 10000 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s)
   (hst : 100*(s+t) ≤ 51*d) :
   s*zZ d+r*(d+s)+t*(xz d s+(s+1)*r) ≤
     (s+t)*zZ d+r*((d - r)*(d - r - 1) / 2):=by
 have h8 : s ≤ d:=by omega
 have hf : t ≤ d:=by omega
 have hi : xz d s ≤ zZ d:=by
   have hk:=ZD d
   unfold xz zZ at *
   omega
 have ha : 2*(d+s+t*(s+1)) ≤ (d - r)*(d - r - 1):=by
   have h4 : (d - s)*(d - s - 1) ≤ (d - r)*(d - r - 1) :=
     Nat.mul_le_mul (by omega) (by omega)
   suffices h : 2*(d+s+t*(s+1)) ≤ (d - s)*(d - s - 1) from h.trans h4
   have hZ : (2 : ℤ)*((d : ℤ)+s+t*(s+1)) ≤ ((d : ℤ) - s)*((d : ℤ) - s - 1):=by
     have hg : (10000 : ℤ) ≤ d:=by exact_mod_cast hd
     have hj : (0 : ℤ) ≤ s:=by positivity
     have hl : (0 : ℤ) ≤ t:=by positivity
     have h9 : (s : ℤ) ≤ d:=by exact_mod_cast h8
     have hb : (t : ℤ) ≤ d:=by exact_mod_cast hf
     have he : 100*((s : ℤ)+t) ≤ 51*d:=by exact_mod_cast hst
     have hc : 100*(((d : ℤ) - s)*(d - s - 1) - 2*(d+s+t*(s+1))) =
         3*(10*(s : ℤ) - 5*d)^2+((d : ℤ)*(25*d - 2*s - 600)) +
         2*s*(51*d - 100*(s+t))+100*(3*d - s - 2*t):=by ring
     have p1 : 0 ≤ 3*(10*(s : ℤ) - 5*d)^2:=by positivity
     have p2 : 0 ≤ (d : ℤ)*(25*d - 2*s - 600):=by nlinarith only [hg,h9]
     have p3 : 0 ≤ 2*(s : ℤ)*(51*d - 100*(s+t)):=by nlinarith only [hj,he]
     have p4 : 0 ≤ 100*(3*(d : ℤ) - s - 2*t):=by linarith only [h9,hb]
     linarith only [hc,p1,p2,p3,p4]
   have h2 : ((d - s : ℕ) : ℤ)=(d : ℤ) - s:=Nat.cast_sub h8
   have h5 : ((d - s - 1 : ℕ) : ℤ)=(d : ℤ) - s - 1:=by
     have h1 : 1 ≤ d - s:=by omega
     rw [Nat.cast_sub h1,h2]; norm_num
   have hZ' : ((2*(d+s+t*(s+1)) : ℕ) : ℤ) ≤ (((d - s)*(d - s - 1) : ℕ) : ℤ):=by
     push_cast; rw [h2,h5]; exact hZ
   exact Nat.cast_le.mp hZ'
 have h7 : d+s+t*(s+1) ≤ (d - r)*(d - r - 1) / 2 :=
   (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
 have h3:=MLL_ r h7
 have h6:=MLL_ t hi
 have h0 : (s+t)*zZ d=s*zZ d+t*zZ d:=Nat.add_mul ..
 have hh : t*(xz d s+(s+1)*r)=t*xz d s+r*(t*(s+1)):=by ring
 rw [h0,hh]
 nlinarith only [h3,h6]
lemma Q3 {d s t r : ℕ} (hd : 10000 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s)
   (hst : 100*(s+t) ≤ 51*d) (S : Finset (yC d s))
   (ranked : ∀ o ∈ S,qi o.out=r) :
   S.card*2^(t*(xz d s+(s+1)*r)) ≤ 2^((s+t)*zZ d):=by
 classical
 let h0:={F : Q d s // ∃ M : w3 d s,M.rank=r ∧ zz M F}
 let f (o : S) : h0 :=
   ⟨o.val.out,by
     obtain ⟨M,hM,h2⟩:=yA o.val.out
     exact ⟨M,h2.trans (ranked o.val o.property),hM⟩⟩
 have hf : Function.Injective f:=by
   intro a b hab
   have h : a.val.out=b.val.out:=CA_ Subtype.val hab
   apply SE_
   rw [← Quotient.out_eq' a.val,← Quotient.out_eq' b.val,h]
 have h1 : S.card ≤ Nat.card h0:=by
   have h:=CI_ f hf
   rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at h
 have h3:=(MLR_ _ h1).trans (Xo d s r)
 apply Nat.le_of_mul_le_mul_right (c:=2^(r*((d - r)*(d - r - 1) / 2))) _ (Nat.two_pow_pos _)
 calc S.card*2^(t*(xz d s+(s+1)*r))*2^(r*((d - r)*(d - r - 1) / 2))
     = (S.card*2^(r*((d - r)*(d - r - 1) / 2)))*2^(t*(xz d s+(s+1)*r)):=by ring
   _ ≤ 2^(s*zZ d+r*(d+s))*2^(t*(xz d s+(s+1)*r)) :=
       MLR_ _ h3
   _=2^(s*zZ d+r*(d+s)+t*(xz d s+(s+1)*r)):=(pow_add ..).symm
   _ ≤ 2^((s+t)*zZ d+r*((d - r)*(d - r - 1) / 2)) :=
       PLR_ (by decide) (VI hd hr hrs hst)
   _=2^((s+t)*zZ d)*2^(r*((d - r)*(d - r - 1) / 2)):=pow_add ..
lemma Zj {d s t : ℕ} (hd : 10000 ≤ d) (ht : 0 < t)
   (hh : zG (d+s+t) d) :
   Nat.card (zS (d+s+t) d s) ≤
     d*(d+3)^t*2^(zN d s t+(s+t)*zZ d):=by
 classical
 have ha : 1000*qS d s t ≤ d+1000:=by
   unfold zG at hh; unfold qS; omega
 have hb : 2*(s+t) ≤ d+2*qS d s t+1:=by
   unfold zG at hh; unfold qS; omega
 have h9 : s ≤ d:=by
   unfold zG at hh; omega
 have hc : 100*(s+t) ≤ 51*d:=by
   unfold zG at hh; omega
 let T:=(Finset.univ : Finset (zS (d+s+t) d s)).image qL
 have h3 : Nat.card (zS (d+s+t) d s) =
     ∑ o ∈ T,(Finset.univ.filter (fun y : zS (d+s+t) d s=>qL y=o)).card:=by
   rw [Nat.card_eq_fintype_card,← Finset.card_univ,Finset.card_eq_sum_ones]
   rw [← Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem qL hx)]
   apply Finset.sum_congr rfl
   intro o _
   rw [Finset.card_eq_sum_ones]
 have h4 (o : yC d s) (ho : o ∈ T) :
     (Finset.univ.filter (fun y : zS (d+s+t) d s=>qL y=o)).card ≤
       ((d+3)^t*2^zN d s t) *
         2^(t*(xz d s+(s+1)*qi o.out)):=by
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp ho
   let M:=xc x
   have h0:=(jE M.root M.form M.model).2 hd h9 ha hb
   dsimp only at h0
   have h8:=(XN (t:=t) rfl x).trans (by
     simpa only [zN,Nat.add_assoc,M] using h0)
   rw [← kG x] at h8
   calc _ ≤ (d+3)^t*2^(t*(xz d s+(s+1)*qi (qL x).out)+zN d s t):=h8
     _=((d+3)^t*2^zN d s t)*2^(t*(xz d s+(s+1)*qi (qL x).out)):=by
         rw [pow_add]; ring
 have h5 (o : yC d s) (ho : o ∈ T) : qi o.out ∈ Finset.Icc 1 s:=by
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp ho
   have h1 : 0 < qi (qL x).out:=by
     rw [kG x]
     let M:=xc x
     exact (jE M.root M.form M.model).1 t ht ⟨x.val.val,QI rfl x x rfl⟩
   obtain ⟨P,_,hP⟩:=yA (qL x).out
   exact Finset.mem_Icc.mpr ⟨h1,hP.ge.trans P.rank_le_width⟩
 have h6 : ∑ o ∈ T,2^(t*(xz d s+(s+1)*qi o.out)) ≤ d*2^((s+t)*zZ d):=by
   rw [← Finset.sum_fiberwise_of_maps_to h5]
   have h7 (r : ℕ) (hr : r ∈ Finset.Icc 1 s) :
       ∑ o ∈ T.filter (fun o=>qi o.out=r),
         2^(t*(xz d s+(s+1)*qi o.out)) ≤ 2^((s+t)*zZ d):=by
     have h2 : ∑ o ∈ T.filter (fun o=>qi o.out=r),
         2^(t*(xz d s+(s+1)*qi o.out)) =
         (T.filter (fun o=>qi o.out=r)).card*2^(t*(xz d s+(s+1)*r)):=by
       rw [Finset.sum_congr rfl (fun o ho=>by rw [(Finset.mem_filter.mp ho).2])]
       simp [smul_eq_mul]
     rw [h2]
     exact Q3 hd (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 hc _
       (fun o ho=>(Finset.mem_filter.mp ho).2)
   calc _ ≤ ∑ _r ∈ Finset.Icc 1 s,2^((s+t)*zZ d):=Finset.sum_le_sum h7
     _=(Finset.Icc 1 s).card*2^((s+t)*zZ d):=by simp
     _ ≤ d*2^((s+t)*zZ d):=Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
 rw [h3]
 calc _ ≤ ∑ o ∈ T,((d+3)^t*2^zN d s t) *
           2^(t*(xz d s+(s+1)*qi o.out)):=Finset.sum_le_sum h4
   _=((d+3)^t*2^zN d s t) *
         ∑ o ∈ T,2^(t*(xz d s+(s+1)*qi o.out)):=(Finset.mul_sum ..).symm
   _ ≤ ((d+3)^t*2^zN d s t)*(d*2^((s+t)*zZ d)) :=
       MLL_ _ h6
   _=d*(d+3)^t*2^(zN d s t+(s+t)*zZ d):=by rw [pow_add]; ring
lemma QE {k : ℕ} (hk : 3 ≤ k) : 2*(k+1) ≤ 2^k:=by
 induction k,hk using Nat.le_induction with
 | base=>decide
 | succ k hk ih =>
   rw [pow_succ]
   omega
lemma Vx (d : ℕ) (hd : 10 ≤ d) : Nat.log 2 (d+3)+1 ≤ d:=by
 set k:=Nat.log 2 (d+3)
 by_cases hk : 3 ≤ k
 · have hp : 2^k ≤ d+3:=Nat.pow_log_le_self 2 (by omega)
   have h2:=QE hk
   omega
 · omega
lemma y7 {d s t : ℕ} (hd : 10000000 ≤ d)
   (hh : zG (d+s+t) d) :
   (d*(d+3)^t*2^(zN d s t+(s+t)*zZ d))^27 ≤
     2^(2*(d+s+t)^3+100*(d+s+t)^2):=by
 have hm : t ≤ d:=by unfold zG at hh; omega
 have hr : s+t ≤ d:=by unfold zG at hh; omega
 have hn : d ≤ 2^d:=Nat.lt_two_pow_self.le
 have hf : Nat.log 2 (d+3)+1 ≤ d:=Vx d (by omega)
 have hq : (d+3)^t ≤ 2^(d^2):=by
   have h1 : d+3 ≤ 2^(Nat.log 2 (d+3)+1):=(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d+3)).le
   calc (d+3)^t ≤ (2^(Nat.log 2 (d+3)+1))^t:=PLL_ h1 t
     _=2^((Nat.log 2 (d+3)+1)*t):=(pow_mul ..).symm
     _ ≤ 2^(d^2):=Nat.pow_le_pow_right (by decide) (by rw [sq]; exact Nat.mul_le_mul hf hm)
 have he : 27*(d+d^2+zN d s t+(s+t)*zZ d) ≤
     2*(d+s+t)^3+100*(d+s+t)^2:=by
   have h4:=Ww (d:=d) (s:=s) (t:=t) (by omega)
   dsimp only at h4
   have hw:=zk.jk d
   set z:=s+t with hz_def
   set Δ := qS d s t with hΔ_def
   have hZ : 8*(54*((d : ℤ)+d^2) +
       54*(3*((Δ : ℤ)+1001)^3+50*(2 * Δ + 12)*(2 * Δ + 13)) +
       27*z*((d : ℤ)^2+d)) ≤
       8*(4*((d : ℤ)+z)^3+200*((d : ℤ)+z)^2):=by
     have h9 : (10000000 : ℤ) ≤ d:=by exact_mod_cast hd
     have hc : (0 : ℤ) ≤ z:=by positivity
     have hl : (z : ℤ) ≤ d:=by exact_mod_cast hr
     have hΔ0 : (0 : ℤ) ≤ Δ := by positivity
     have hi : 4*((d : ℤ)+z)^3 - 27*z*((d : ℤ)^2+d) =
         (2*(z : ℤ) - d)^2*(z+4*d) - 27*d*z:=by ring
     have h5 : 8*(54*((d : ℤ)+d^2)+27*d*z) ≤ 8*(100*((d : ℤ)+z)^2):=by
       nlinarith only [h9,hc,hl]
     by_cases hle : z ≤ d / 2
     · have hΔz : Δ = 0:=by dsimp [Δ,qS,z] at *; omega
       have hΔZ : (Δ : ℤ)=0:=by exact_mod_cast hΔz
       rw [hΔZ]
       have hu : 0 ≤ (2*(z : ℤ) - d)^2*(z+4*d):=by positivity
       nlinarith only [hi,h5,hu,h9,hc]
     · have hx : 500*(2*z - d) ≤ d:=by
         unfold zG at hh; omega
       have h2ΔN : 2 * Δ ≤ (2*z - d)+1:=by
         dsimp [Δ,qS,z] at *; omega
       have KA : d ≤ 2*z:=by omega
       set u : ℤ := 2*(z : ℤ) - d with hu_def
       have hg : 0 ≤ u:=by
         have : (d : ℤ) ≤ 2*z:=by exact_mod_cast KA
         linarith
       have Yg : 500*u ≤ (d : ℤ):=by
         have h6 : (500 : ℤ)*((2*z - d : ℕ) : ℤ) ≤ (d : ℤ):=by exact_mod_cast hx
         have ha : ((2*z - d : ℕ) : ℤ)=u:=by
           rw [Nat.cast_sub KA]; push_cast; rfl
         linarith only [h6,ha]
       have h2ΔZ : 2*(Δ : ℤ) ≤ u+1:=by
         have ha : ((2*z - d : ℕ) : ℤ)=u:=by
           rw [Nat.cast_sub KA]; push_cast; rfl
         have h6 : 2*(Δ : ℤ) ≤ ((2*z - d : ℕ) : ℤ)+1:=by exact_mod_cast h2ΔN
         linarith
       have ht : (2*(Δ : ℤ)+2002)^3 ≤ (u+2003)^3 :=
         pow_le_pow_left₀ (by linarith) (by linarith) 3
       have hy : (u+2003)^3 ≤ 4*u^3+4*(2003 : ℤ)^3:=by
         have h3 : 4*u^3+4*(2003 : ℤ)^3 - (u+2003)^3 =
             3*(u - 2003)^2*(u+2003):=by ring
         have hp : 0 ≤ 3*(u - 2003)^2*(u+2003):=by positivity
         linarith only [h3,hp]
       have Yj : 8*(54*(3*((Δ : ℤ)+1001)^3)) ≤
           648*u^3+648*(2003 : ℤ)^3:=by
         have ho : 8*(54*(3*((Δ : ℤ)+1001)^3))=162*(2*(Δ : ℤ)+2002)^3:=by ring
         linarith only [ho,ht,hy]
       have hs : 648*u^3 ≤ 8*u^2*(z+4*d):=by
         have h1 : 648*u^3 ≤ 2*d*u^2:=by
           have h2:=mul_le_mul_of_nonneg_right Yg (sq_nonneg u)
           nlinarith only [h2,hg,sq_nonneg u]
         nlinarith only [h1,hc,h9,sq_nonneg u]
       have hj : 8*(54*(50*(2*(Δ : ℤ)+12)*(2 * Δ + 13))) ≤ 2*(d : ℤ)^2:=by
         have hv : (2*(Δ : ℤ)+12)*(2 * Δ + 13) ≤ (u+13)*(u+14):=by
           nlinarith only [h2ΔZ,hΔ0,hg]
         have hk : 21600*((u+13)*(u+14)) ≤ 2*(d : ℤ)^2:=by
           nlinarith only [Yg,h9,hg]
         linarith only [hv,hk]
       have h7 : 648*(2003 : ℤ)^3 ≤ 8*(d : ℤ)^2:=by nlinarith only [h9]
       have h0 : (d : ℤ)^2 ≤ ((d : ℤ)+z)^2:=by nlinarith only [h9,hc]
       nlinarith only [hi,hu_def,h5,Yj,hs,hj,h7,h0]
   have hN : 54*(d+d^2)+54*(3*(Δ + 1001)^3+50*(2 * Δ + 12)*(2 * Δ + 13)) +
       27*z*(d^2+d) ≤ 4*(d+z)^3+200*(d+z)^2:=by
     have hZ' : 54*((d : ℤ)+d^2) +
         54*(3*((Δ : ℤ)+1001)^3+50*(2 * Δ + 12)*(2 * Δ + 13)) +
         27*z*((d : ℤ)^2+d) ≤ 4*((d : ℤ)+z)^3+200*((d : ℤ)+z)^2:=by
       linarith only [hZ]
     exact_mod_cast hZ'
   have hz : 2*(27*(d+d^2+zN d s t+z*zZ d)) ≤
       2*(2*(d+z)^3+100*(d+z)^2):=by
     have YZ : 2*(27*(z*zZ d))=27*z*(d^2+d):=by
       rw [← hw]; ring
     nlinarith only [hN,h4,YZ]
   have h8 : 27*(d+d^2+zN d s t+z*zZ d) ≤
       2*(d+z)^3+100*(d+z)^2:=by omega
   simpa only [hz_def,Nat.add_assoc] using h8
 have hb : d*(d+3)^t*2^(zN d s t+(s+t)*zZ d) ≤
     2^(d+d^2+zN d s t+(s+t)*zZ d):=by
   calc _ ≤ 2^d*2^(d^2)*2^(zN d s t+(s+t)*zZ d) :=
         MLR_ _ (Nat.mul_le_mul hn hq)
     _=_:=by rw [← pow_add,← pow_add]; congr 1; ring
 calc _ ≤ (2^(d+d^2+zN d s t+(s+t)*zZ d))^27 :=
       PLL_ hb 27
   _=2^(27*(d+d^2+zN d s t+(s+t)*zZ d)):=by
       rw [← pow_mul,Nat.mul_comm]
   _ ≤ _:=PLR_ (by decide) he
lemma VC {m : ℕ} (c : qm (2^m)) (pos : zd (zI c) ≠ ⊥) :
   ∃ d s t,d=z2 c ∧ 0 < t ∧ d+s+t=m ∧
     (frattini (zI c)).index=2^d ∧
     Nat.card (frattini (zI c ⧸ zd (zI c)))=2^s:=by
 let P:=zI c
 let K:=zd P
 let Y:=P ⧸ K
 have hp:=IsPGroup.of_card (jG c)
 obtain ⟨d,hd⟩:=(hp.to_quotient (frattini P)).exists_card_eq
 change (frattini P).index=2^d at hd
 obtain ⟨s,hs⟩:=((hp.to_quotient K).to_subgroup (frattini Y)).exists_card_eq
 obtain ⟨t,ht⟩:=(hp.to_subgroup K).exists_card_eq
 obtain ⟨B,⟨e⟩⟩:=kA (jG c) hd hs
 have h0 : Nat.card Y=2^(d+s):=by
   rw [← Nat.card_congr e.toEquiv,za.card,pow_add,Nat.card_fun,Nat.card_fin,
     Nat.card_fun,Nat.card_fin,Nat.card_zmod]
 change Nat.card K=2^t at ht
 have nK:=K.one_lt_card_iff_ne_bot.mpr pos
 have h1:=K.card_eq_card_quotient_mul_card_subgroup
 change Nat.card P=Nat.card Y*Nat.card K at h1
 rw [jG c,h0,ht,← pow_add] at h1
 exact ⟨d,s,t,by unfold z2; rw [hd,Nat.log_pow (by decide : 1 < 2)],
   Nat.pos_of_ne_zero (by rintro rfl; rw [ht] at nK; norm_num at nK),
   (Nat.pow_right_injective (by decide : 1 < 2) h1).symm,hd,hs⟩
lemma QG {m : ℕ} (hm : 20000000 ≤ m) :
   ({c : qm (2^m) | zG m (z2 c) ∧
     zd (zI c) ≠ ⊥}).ncard^27 ≤
     2^(2*m^3+100*m^2+54*m):=by
 classical
 let C1 : Set (qm (2^m)):={c | zG m (z2 c) ∧
   zd (zI c) ≠ ⊥}
 let h0 (i : Fin (m+1) × Fin (m+1)) :=
   {x : zS m i.1.val i.2.val // i.1.val+i.2.val < m ∧ zG m i.1.val}
 have h7 (c : C1) : ∃ i : Fin (m+1) × Fin (m+1),
     (i.1.val+i.2.val < m ∧ zG m i.1.val) ∧
     ((frattini (zI c.val)).index=2^i.1.val ∧
       Nat.card (frattini (zI c.val ⧸ zd (zI c.val)))=2^i.2.val):=by
   obtain ⟨d,s,t,h5,ht,h6,hd,hs⟩:=VC c.val c.property.2
   refine ⟨(⟨d,by omega⟩,⟨s,by omega⟩),⟨by dsimp only; omega,by dsimp only; exact h5 ▸ c.property.1⟩,hd,hs⟩
 let f (c : C1) : (i : Fin (m+1) × Fin (m+1)) × h0 i :=
   ⟨(h7 c).choose,⟨⟨c.val,(h7 c).choose_spec.2⟩,(h7 c).choose_spec.1⟩⟩
 have hf : Function.Injective f:=fun a b hab =>
   SE_ (CA_ (fun z : (i : Fin (m+1) × Fin (m+1)) × h0 i=>z.2.val.val) hab)
 have ha : C1.ncard ≤ ∑ i : Fin (m+1) × Fin (m+1),Nat.card (h0 i):=by
   have h:=CI_ f hf
   rwa [Nat.card_coe_set_eq,Nat.card_sigma] at h
 obtain ⟨i0,_,hb⟩:=Finset.exists_max_image (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))
   (fun i=>Nat.card (h0 i)) Finset.univ_nonempty
 have h6 : C1.ncard ≤ (m+1)^2*Nat.card (h0 i0):=by
   have hs:=Finset.sum_le_card_nsmul Finset.univ (fun i=>Nat.card (h0 i)) (Nat.card (h0 i0)) hb
   rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,← sq] at hs
   exact ha.trans hs
 have h3 : Nat.card (h0 i0)^27 ≤ 2^(2*m^3+100*m^2):=by
   by_cases hact : i0.1.val+i0.2.val < m ∧ zG m i0.1.val
   · let d:=i0.1.val
     let s:=i0.2.val
     let t:=m - (d+s)
     have h8 : d+s+t=m:=by dsimp [t]; omega
     have ht : 0 < t:=by dsimp [t]; omega
     have hc : 10000000 ≤ d:=by
       have he:=hact.2.1
       omega
     have h1 : Nat.card (h0 i0) ≤ Nat.card (zS (d+s+t) d s):=by
       rw [h8]
       exact CI_ Subtype.val Subtype.val_injective
     have hh' : zG (d+s+t) d:=by rw [h8]; exact hact.2
     have h2:=Zj (by omega : 10000 ≤ d) ht hh'
     have h4:=y7 hc hh'
     rw [h8] at h4
     exact (PLL_ (h1.trans h2) 27).trans h4
   · have : IsEmpty (h0 i0):=⟨fun z=>hact z.property⟩
     simp
 have h9 : ((m+1)^2)^27 ≤ 2^(54*m):=by
   calc ((m+1)^2)^27 ≤ ((2^m)^2)^27 :=
         PLL_ (PLL_ Nat.lt_two_pow_self 2) 27
     _=2^(54*m):=by rw [← pow_mul,← pow_mul]; congr 1; ring
 calc C1.ncard^27 ≤ ((m+1)^2*Nat.card (h0 i0))^27:=PLL_ h6 27
   _=((m+1)^2)^27*Nat.card (h0 i0)^27:=mul_pow ..
   _ ≤ 2^(54*m)*2^(2*m^3+100*m^2):=Nat.mul_le_mul h9 h3
   _=2^(2*m^3+100*m^2+54*m):=by rw [← pow_add,Nat.add_comm]
lemma Qw :
   ∀ᶠ m : ℕ in Filter.atTop,
     ({c : qm (2^m) | zG m (z2 c)} : Set (qm (2^m))).ncard^27 ≤
       2^(2*m^3+216*(m+1)^2):=by
 classical
 refine eventually_atTop.mpr ⟨20000000,fun m hm => ?_⟩
 let C : Set (qm (2^m)):={c | zG m (z2 c)}
 change C.ncard^27 ≤ 2^(2*m^3+216*(m+1)^2)
 let C0 : Set (qm (2^m)):={c | zd (zI c) = ⊥}
 let C1 : Set (qm (2^m)):={c | zG m (z2 c) ∧
   zd (zI c) ≠ ⊥}
 have h3 : C ⊆ C0 ∪ C1:=by
   intro c hc
   by_cases hK : zd (zI c) = ⊥
   · exact Or.inl hK
   · exact Or.inr ⟨hc,hK⟩
 have h2 : (C0 ∪ C1).Finite:=Set.toFinite (C0 ∪ C1)
 have h5 : C.ncard ≤ C0.ncard+C1.ncard :=
   (Set.ncard_le_ncard h3 h2).trans (Set.ncard_union_le C0 C1)
 have h0 : C0.ncard^27 ≤ 2^(2*m^3+100*m^2+54*m) :=
   (VE m).trans (PLR_ (by decide) (by nlinarith))
 have h1 : C1.ncard^27 ≤ 2^(2*m^3+100*m^2+54*m) :=
   QG hm
 let v:=max C0.ncard C1.ncard
 have hv : v^27 ≤ 2^(2*m^3+100*m^2+54*m):=by
   rcases le_total C0.ncard C1.ncard with h | h
   · simpa only [v,max_eq_right h] using h1
   · simpa only [v,max_eq_left h] using h0
 have h4 : C.ncard ≤ 2*v:=by
   have hl : C0.ncard ≤ v:=le_max_left _ _
   have hr : C1.ncard ≤ v:=le_max_right _ _
   omega
 calc C.ncard^27 ≤ (2*v)^27:=PLL_ h4 27
   _=2^27*v^27:=mul_pow ..
   _ ≤ 2^27*2^(2*m^3+100*m^2+54*m):=MLL_ _ hv
   _=2^(2*m^3+100*m^2+54*m+27):=by rw [← pow_add]; ring_nf
   _ ≤ 2^(2*m^3+216*(m+1)^2):=PLR_ (by decide) (by nlinarith)
end wG
end
namespace zh.zn
lemma kZ (r : ℕ) : Nat.card (Twist r)=2^r-1:=by
 classical
 change Nat.card {c : Fin r → Fin 2 // ¬ c=0}=_
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
 simp
end zh.zn

section
namespace zh.zn
open CategoryTheory
instance (d r j : ℕ) : Finite (q3 d r j):=by
 induction j with
 | zero=>exact inferInstanceAs (Finite Unit)
 | succ j ih=>exact inferInstanceAs (Finite (q3 d r j × Twist (y2 d r j)))
lemma Jj (d r j : ℕ) :
   Nat.card (q3 d r j) = ∏ i ∈ Finset.range j,(2^(r+i*d)-1):=by
 induction j with
 | zero=>simp [q3]
 | succ j ih =>
   change Nat.card (q3 d r j × Twist (y2 d r j))=_
   rw [Nat.card_prod,ih,kZ,zaC,Finset.prod_range_succ]
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
def vd (m j : ℕ) (Q : Type) [Group Q] : Set (Quotient (isIsomorphicSetoid FG_)) :=
 {x | ∃ G : FG_,Nat.card G=2^(m+j) ∧
   (∃ f : G →* Q,Function.Surjective f ∧ f.ker ≤ frattini G) ∧ Quotient.mk _ G=x}
end zh.zn
end
section
namespace zj
open scoped commutatorElement
variable {q n s : ℕ} {G : Type*} [Group G]
abbrev qY (G : Type*) [Group G]:=(⊤ : Subgroup G).lowerCentralSeries 2
def zap (x y z : G) : qY G :=
 ⟨⁅⁅x,y⁆,z⁆,Subgroup.commutator_mem_commutator
   (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)) (Subgroup.mem_top z)⟩
end zj
end
section
namespace zj
open scoped commutatorElement
variable {G : Type*} [Group G]
lemma Qy (N : Subgroup G) [N.Normal] (h : ∀ x y z : G,⁅⁅x,y⁆,z⁆ ∈ N) :
   qY G ≤ N:=by
 let f:=QuotientGroup.mk' N
 have hf : Function.Surjective f:=QS_ _
 have hd : ⁅(⊤ : Subgroup (G ⧸ N)),⊤⁆ ≤ Subgroup.center (G ⧸ N):=by
   refine Subgroup.commutator_le.mpr ?_
   intro x _ y _
   obtain ⟨a,rfl⟩:=hf x
   obtain ⟨b,rfl⟩:=hf y
   apply Subgroup.mem_center_iff.mpr
   intro z
   obtain ⟨c,rfl⟩:=hf z
   apply Eq.symm
   apply commutatorElement_eq_one_iff_mul_comm.mp
   rw [← map_commutatorElement f,← map_commutatorElement f]
   exact (QuotientGroup.eq_one_iff _).mpr (h _ _ _)
 have hz : qY (G ⧸ N) = ⊥ := Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hd
 have hm : (qY G).map f = ⊥ := (q7 f hf 2).trans hz
 exact (Subgroup.map_eq_bot_iff (qY G)).mp hm |>.trans (by rw [QuotientGroup.ker_mk'])
end zj
end
section
namespace zj
open scoped commutatorElement
variable {G : Type*} [Group G]
def zM (w : zy G) (x : G) : qY G :=
 ⟨⁅(w:G),x⁆,Subgroup.commutator_mem_commutator w.property (Subgroup.mem_top x)⟩
lemma wZ {w : G} (h : w ∈ Subgroup.center G) (x : G) :
 x*w*x⁻¹ = w:=by rw [Subgroup.mem_center_iff.mp h x,mul_inv_cancel_right]
lemma Xz (hc : qY G ≤ Subgroup.center G) (a b : zy G) (x : G) :
   zM (a*b) x=zM a x*zM b x:=by
 apply SE_
 change ⁅(a:G)*b,x⁆ = ⁅(a:G),x⁆ * ⁅(b:G),x⁆
 have hb : ⁅(b:G),x⁆ ∈ Subgroup.center G:=hc (zM b x).property
 rw [commutatorElement_mul_left_eq_conj_mul,wZ hb]
 exact Subgroup.mem_center_iff.mp (hc (zM a x).property) _
lemma Q1 (hc : qY G ≤ Subgroup.center G) (a : zy G) (x y : G) :
   zM a (x*y)=zM a x*zM a y:=by
 apply SE_
 change ⁅(a:G),x*y⁆ = ⁅(a:G),x⁆ * ⁅(a:G),y⁆
 have hy : ⁅(a:G),y⁆ ∈ Subgroup.center G:=hc (zM a y).property
 rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅(a:G),x⁆ x,mul_assoc ⁅(a:G),x⁆,wZ hy]
def YG (hc : qY G ≤ Subgroup.center G) (measure : qY G →* Multiplicative Bit) :
   zy G →* (G →* Multiplicative Bit) where
 toFun a :=
   { toFun x:=measure (zM a x)
     map_one' := by rw [show zM a 1=1 by apply Subtype.ext; exact commutatorElement_one_right _]; exact measure.map_one
     map_mul' x y:=by rw [Q1 hc,map_mul] }
 map_one' := by
   apply MonoidHom.ext
   intro x
   change measure (zM 1 x)=1
   rw [show zM 1 x=1 by apply Subtype.ext; exact commutatorElement_one_left _,map_one]
 map_mul' a b:=by
   apply MonoidHom.ext
   intro x
   change measure (zM (a*b) x)=measure (zM a x)*measure (zM b x)
   rw [Xz hc,map_mul]
end zj
end
section
namespace zj
open scoped commutatorElement
variable {E Q : Type*} [Group E] [Group Q]
def x2 (f : E →* Q) (hf : Function.Surjective f) : zy E →* zy Q :=
 (f.comp (zy E).subtype).codRestrict _ (fun w=>(q7 f hf 1).le (show f w.val ∈ (zy E).map f from ⟨w.val,w.property,rfl⟩))
lemma ZE (f : E →* Q) (hf : Function.Surjective f) :
   Function.Surjective (x2 f hf):=by
 intro w
 have h : w.val ∈ (zy E).map f:=(q7 f hf 1).symm ▸ w.property
 obtain ⟨v,hv,he⟩:=h
 exact ⟨⟨v,hv⟩,SE_ he⟩
lemma X4 (f : E →* Q) (hf : Function.Surjective f) (x y : E) :
   x2 f hf (zl x y)=zl (f x) (f y) :=
 SE_ (map_commutatorElement f x y)
end zj
end
namespace qD
abbrev Yo (G : Type*) [Group G]:=(⊤ : Subgroup G).lowerCentralSeries 2
lemma YF {G : Type*} [Group G] :
   Yo G = ⊥ ↔ commutator G ≤ Subgroup.center G:=by
 change ⁅commutator G,(⊤ : Subgroup G)⁆ = ⊥ ↔ _
 rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
 simp [Subgroup.centralizer_univ]
lemma yY (G : Type*) [Group G] :
   commutator (G ⧸ Yo G) ≤ Subgroup.center (G ⧸ Yo G):=by
 apply YF.mp
 let q:=QuotientGroup.mk' (Yo G)
 have h0 : (⊤ : Subgroup G).map q = ⊤ := by
   rw [←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
   exact QS_ _
 have he:=(⊤ : Subgroup G).map_lowerCentralSeries q 2
 rw [h0] at he
 change (⊤ : Subgroup (G ⧸ Yo G)).lowerCentralSeries 2 = ⊥
 rw [← he]
 exact (Subgroup.map_eq_bot_iff _).mpr (by rw [QuotientGroup.ker_mk'])
end qD

section
namespace zi
open scoped commutatorElement
def adjoin {G : Type*} [Group G] {d : ℕ} (N : Subgroup G) (x : Fin d → G) : Subgroup G :=
 N ⊔ Subgroup.closure (Set.range x)
lemma Xu {G : Type*} [Group G] [Finite G] {d : ℕ} (N : Subgroup G) [N.Normal]
   (x : Fin d → G) (n : Fin d → ℕ) (hn : ∀ i,0 < n i) (hsq : ∀ i,x i^n i ∈ N) (hcomm : ∀ i j,⁅x i,x j⁆ ∈ N) :
   Nat.card (adjoin N x) ≤ (∏ i,n i)*Nat.card N:=by
 classical
 let π := QuotientGroup.mk' N
 let S:=adjoin N x
 let f := π.comp S.subtype
 let H (i : Fin d):=Subgroup.zpowers (π (x i))
 have h2 {g : G} (h : g ∈ N) : π g=1:=(QuotientGroup.eq_one_iff _).mpr h
 have h0 : Pairwise fun i j => ∀ z w : G ⧸ N,z ∈ H i → w ∈ H j → Commute z w:=by
   intro i j _ z w hz hw
   obtain ⟨m,rfl⟩:=hz
   obtain ⟨n,rfl⟩:=hw
   have hc : Commute (π (x i)) (π (x j)) :=
     commutatorElement_eq_one_iff_mul_comm.mp <| (map_commutatorElement π _ _).symm.trans (h2 (hcomm i j))
   exact hc.zpow_zpow _ _
 let p:=Subgroup.noncommPiCoprod h0
 have h3 : S ≤ p.range.comap π := by
   apply sup_le
   · intro z hz
     change π z ∈ p.range
     rw [h2 hz]
     exact p.range.one_mem
   · rw [Subgroup.closure_le]
     rintro _ ⟨i,rfl⟩
     change π (x i) ∈ p.range
     rw [show p.range = ⨆ i,H i from Subgroup.noncommPiCoprod_range]
     exact (le_iSup H i) (Subgroup.mem_zpowers _)
 have h1 : f.range ≤ p.range:=by
   rintro z ⟨w,rfl⟩
   exact h3 w.property
 have hp : Nat.card p.range ≤ ∏ i,n i:=by
   apply (Nat.card_le_card_of_surjective _ p.rangeRestrict_surjective).trans
   rw [Nat.card_pi]
   apply Finset.prod_le_prod'
   intro i _
   change Nat.card (Subgroup.zpowers (π (x i))) ≤ n i
   rw [Nat.card_zpowers]
   apply Nat.le_of_dvd (hn i)
   exact orderOf_dvd_of_pow_eq_one <| (map_pow π _ _).symm.trans (h2 (hsq i))
 have hk : Nat.card f.ker ≤ Nat.card N:=by
   let m (z : f.ker) : N:=⟨z.val.val,(QuotientGroup.eq_one_iff _).mp z.property⟩
   apply CI_ m
   intro z w hw
   apply SE_
   exact SE_ (CA_ (fun q : N=>q.val) hw)
 change Nat.card S ≤ _
 rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
   Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
 apply Nat.mul_le_mul _ hk
 exact (CI_ _ (Subgroup.inclusion_injective h1)).trans hp
end zi
end
section
namespace zi
open scoped commutatorElement
lemma Q8 {G J : Type*} [Group G] [Group J] {d : ℕ}
   (N : Subgroup G) (x : Fin d → G) (f : G →* J) :
   (adjoin N x).map f=adjoin (N.map f) (fun i=>f (x i)):=by
 rw [adjoin,adjoin,Subgroup.map_sup,MonoidHom.map_closure,← Set.range_comp]
 rfl
end zi
end
section
namespace zi
open scoped commutatorElement
abbrev jw (d : ℕ):=(i : Fin d) × Fin i.val
def yy {d : ℕ} (p : jw d) : Fin d:=⟨p.2.val,p.2.isLt.trans p.1.isLt⟩
end zi
end
section
namespace zh.zn
def xG (P : Type) [Group P] (N : ℕ) := ∀ (Y : Type) [Group Y] [Finite Y],
 IsPGroup 2 Y → ∀ f : P →* Y,Function.Surjective f → Nat.card Y ≤ N
variable {d r m N : ℕ} {P : Type} [Group P]
lemma JC (R : Fin r → FreeGroup (Fin d)) (hR : xG (Grp R) N) (c : Twist r) :
   xG (Grp (x5 R c)) (N*2):=by
 intro Y _ _ hY h hh
 let f:=h.comp (QR R c)
 have hf : Function.Surjective f:=hh.comp (v6 R c)
 let u:=f (z R c.val)
 have hu : u ∈ Subgroup.center Y:=by
   apply Subgroup.mem_center_iff.mpr
   intro y
   obtain ⟨w,rfl⟩:=hf y
   exact (map_mul f _ _).symm.trans ((CA_ f (Subgroup.mem_center_iff.mp (Wk R c.val) w)).trans (map_mul f _ _))
 let Z:=Subgroup.zpowers u
 let _ : Z.Normal:=z5 u hu
 have hz : Nat.card Z ≤ 2:=by
   rw [show Nat.card Z=orderOf u by exact Nat.card_zpowers _]
   apply orderOf_le_of_pow_eq_one (by decide)
   exact (map_pow f _ _).symm.trans ((CA_ f (zbz R c.val)).trans f.map_one)
 let L:=Subgroup.zpowers (z R c.val)
 have hl : L ≤ Z.comap f:=Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _)
 let ψ := QuotientGroup.map L Z f hl
 have hp : Function.Surjective ψ := by
   intro w
   obtain ⟨y,rfl⟩:=QS_ Z w
   obtain ⟨x,rfl⟩:=hf y
   exact ⟨QuotientGroup.mk' L x,rfl⟩
 let π := ψ.comp (xJ R c.val)
 have hπ := hp.comp (x8 R c.val)
 have hQ:=hR (Y ⧸ Z) (hY.to_quotient Z) π hπ
 rw [Z.card_eq_card_quotient_mul_card_subgroup]
 exact Nat.mul_le_mul hQ hz
lemma zas (R : Fin r → FreeGroup (Fin d)) (hR : xG (Grp R) N)
   (j : ℕ) (c : q3 d r j) : xG (Grp (run R c)) (N*2^j):=by
 induction j with
 | zero=>change xG (Grp R) (N*2^0); rw [pow_zero,mul_one];exact hR
 | succ j ih =>
   rw [pow_succ,←Nat.mul_assoc]
   exact JC _ (ih c.1) c.2
lemma X9 {E F : Type} [Group E] [Group F] [Finite E] [Finite F]
   (cap : xG P (2^m)) (hE : Nat.card E=2^m) (hF : Nat.card F=2^m)
   (f : P →* E) (g : P →* F) (hf : Function.Surjective f) (hg : Function.Surjective g) :
   Nonempty (E ≃* F):=by
 let D:=(f.prod g).range
 have hp : IsPGroup 2 (E × F):=IsPGroup.of_card (show Nat.card (E × F)=2^(m+m) by
   rw [Nat.card_prod,hE,hF,pow_add])
 have hc : Nat.card D ≤ 2^m:=cap D (hp.to_subgroup _) _ (f.prod g).rangeRestrict_surjective
 let fst:=(MonoidHom.fst E F).comp D.subtype
 let snd:=(MonoidHom.snd E F).comp D.subtype
 have h0 : Function.Surjective fst:=by
   intro y;obtain ⟨x,rfl⟩:=hf y;exact ⟨(f.prod g).rangeRestrict x,rfl⟩
 have h3 : Function.Surjective snd:=by
   intro y;obtain ⟨x,rfl⟩:=hg y;exact ⟨(f.prod g).rangeRestrict x,rfl⟩
 have h1 : Nat.card D=Nat.card E:=le_antisymm (hc.trans_eq hE.symm) (Nat.card_le_card_of_surjective fst h0)
 have h2 : Nat.card D=Nat.card F:=h1.trans (hE.trans hF.symm)
 let a:=MulEquiv.ofBijective fst ((Nat.bijective_iff_surjective_and_card fst).2 ⟨h0,h1⟩)
 let b:=MulEquiv.ofBijective snd ((Nat.bijective_iff_surjective_and_card snd).2 ⟨h3,h2⟩)
 exact ⟨a.symm.trans b⟩
end zh.zn
end
section
namespace zh.zn
open zj (zX vi)
variable {F Q : Type} [Group F] [Group Q]
lemma yG {Y : Type} [Group Y] [Finite Y] (hp : IsPGroup 2 Y)
   (N : Subgroup Y) [N.Normal] (hn : N≠⊥) : ∃ (B : N →* zX),
     Function.Surjective B ∧ ∀ (g : Y) (r : N),B ⟨g*r.val*g⁻¹,(inferInstance : N.Normal).conj_mem _ r.property _⟩=B r:=by
 classical
 obtain ⟨m,hm⟩:=hp.exists_card_eq
 obtain ⟨k,hk⟩:=(hp.to_quotient N).exists_card_eq
 have h4 : k < m:=by
   have hq:=N.card_eq_card_quotient_mul_card_subgroup
   rw [hm,hk] at hq
   have h1 : 1 < Nat.card N:=by
     have : Nontrivial N:=N.nontrivial_iff_ne_bot.mpr hn
     exact Finite.one_lt_card
   exact lt_of_not_ge (fun hle=>by
     have H:=(PLR_ (by decide : 0 < 2) hle).trans_lt
       (show 2^k < 2^k*Nat.card N by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos k))
     exact H.ne hq)
 let j:=m-(k+1)
 have he : m=k+(j+1):=by dsimp [j];omega
 obtain ⟨U,q,b,hq,hb,eq,hU⟩:=vi hk j (hm.trans (CA_ (2^·) he))
   (QuotientGroup.mk' N) (QS_ N)
 have h3 : Nat.card b.ker=2:=by simpa using qy Nat.prime_two hU hk b hb
 have hz:=qD.vn b.ker h3
 have h0 (r : N) : q r.val ∈ b.ker:=by
   change (b.comp q) r.val=1
   rw [eq]
   exact (QuotientGroup.eq_one_iff _).mpr r.property
 let f:=(q.comp N.subtype).codRestrict b.ker h0
 have h2 : Function.Surjective f:=by
   intro r
   obtain ⟨g,hg⟩:=hq r.val
   have hg' : g ∈ N:=(QuotientGroup.eq_one_iff _).mp (by
     change QuotientGroup.mk' N g=1;rw [←eq,MonoidHom.comp_apply,hg];exact r.property)
   exact ⟨⟨g,hg'⟩,SE_ hg⟩
 let c : b.ker ≃* zX:=mulEquivOfPrimeCardEq h3 (Nat.card_zmod 2)
 refine ⟨c.toMonoidHom.comp f,c.surjective.comp h2,?_⟩
 intro g r
 apply CA_ c
 apply SE_
 change q (g*r.val*g⁻¹)=q r.val
 rw [map_mul,map_mul,map_inv,Subgroup.mem_center_iff.mp (hz (h0 r)) (q g),mul_inv_cancel_right]
lemma Qq (π : F →* Q) {Y : Type} [Group Y] [Finite Y] (hp : IsPGroup 2 Y)
   (f : F →* Y) (hf : Function.Surjective f) (bad : ¬π.ker ≤ f.ker) :
   ∃ a : zs π,a≠1 ∧ ∀r : π.ker,f r.val=1 → a.val r=1:=by
 let N := π.ker.map f
 let _ : N.Normal:=Subgroup.Normal.map (inferInstance : π.ker.Normal) f hf
 have hn : N≠⊥ := by
   intro he
   apply bad
   intro x hx
   exact Subgroup.mem_bot.mp (he ▸ (show f x∈N from ⟨x,hx,rfl⟩))
 obtain ⟨χ,hχ,h2χ⟩:=yG hp N hn
 let h0 := (f.comp π.ker.subtype).codRestrict N (fun r=>⟨r.val,r.property,rfl⟩)
 have h1 : Function.Surjective h0 := by
   rintro ⟨_,r,hr,rfl⟩
   exact ⟨⟨r,hr⟩,rfl⟩
 let a := χ.comp h0
 have h2 (g : F) (r : π.ker) : a (zT π g r)=a r:=by
   apply Eq.trans _ (h2χ (f g) (h0 r))
   apply CA_ χ
   apply SE_
   change f (g*r.val*g⁻¹)=f g*f r.val*(f g)⁻¹
   simp
 refine ⟨⟨a,h2⟩,?_,?_⟩
 · intro he
   obtain ⟨r,hr⟩:=(hχ.comp h1) (Multiplicative.ofAdd 1)
   have hz:=CA_ (fun u : zs π => (u.val r).toAdd) he
   change (a r).toAdd=0 at hz
   change a r=Multiplicative.ofAdd 1 at hr
   rw [hr] at hz
   exact (by decide : (1 : ZMod 2) ≠0) hz
 · intro r hr
   have h : h0 r=1:=SE_ hr
   change χ (h0 r)=1
   rw [h,χ.map_one]
end zh.zn
end
section
namespace zh.zn
open CategoryTheory
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
omit [Finite Q] in
lemma KI (R : Fin r → FreeGroup (Fin d)) (hR : xG (Grp R) (2^m))
   (q0 : Grp R →* Q) (hq0 : Function.Surjective q0) (hQ : Nat.card Q=2^m)
   (j : ℕ) (hG : Nat.card G=2^(m+j)) (f : G →* Q) (hf : Function.Surjective f)
   (hΦ : f.ker ≤ frattini G) :
   ∃ c : q3 d r j,∃ v : Grp (run R c) →* G,Function.Surjective v:=by
 induction j generalizing G with
 | zero =>
   let e:=MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf,hG.trans hQ.symm⟩)
   exact ⟨(),e.symm.toMonoidHom.comp q0,e.symm.surjective.comp hq0⟩
 | succ j ih =>
   have h0:=qy Nat.prime_two hG hQ f hf
   obtain ⟨u,hu,hz,ho⟩:=qN Nat.prime_two (IsPGroup.of_card hG) f.ker
     (h0 ▸ dvd_pow_self 2 (Nat.succ_ne_zero j))
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=z5 u hz
   let π := QuotientGroup.mk' N
   have hπ := QS_ N
   have hN : N ≤ f.ker:=Subgroup.zpowers_le.mpr hu
   let F:=QuotientGroup.lift N f hN
   have Yr : Function.Surjective F:=fun x=>by
     obtain ⟨a,rfl⟩:=hf x
     exact ⟨π a,rfl⟩
   have h3 : F.ker ≤ frattini (G ⧸ N):=by
     intro w hw
     obtain ⟨a,rfl⟩:=hπ w
     exact (frattini_le_comap_frattini_of_surjective hπ) (hΦ (show a∈f.ker from hw))
   have h1:=qV (by decide : 0 < 2) ho (k:=m+j) hG
   obtain ⟨c,g,hg⟩:=ih h1 F Yr h3
   have h2 (v : Grp (run R c) →* G) (hv : Function.Surjective v) : False:=by
     have h:=zas R hR j c G (IsPGroup.of_card hG) v hv
     rw [←pow_add,hG] at h
     exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show m+j < m+(j+1) by omega)).not_ge h
   have hk : π.ker ≤ frattini G:=(QuotientGroup.ker_mk' N).le.trans (hN.trans hΦ)
   obtain ⟨t,w,hw⟩:=jN (run R c) g hg h2 π hπ hk u ho hz (QuotientGroup.ker_mk' N)
   exact ⟨(c,t),w,hw⟩
omit [Finite Q] in
lemma yt (R : Fin r → FreeGroup (Fin d)) (cap : xG (Grp R) (2^m))
   (q : Grp R →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q=2^m) (j : ℕ) :
   (vd m j Q).ncard ≤ ∏ i ∈ Finset.range j,(2^(r+i*d)-1):=by
 classical
 let S:=vd m j Q
 have h1 (x : S) : ∃ (Y : FG_) (c : q3 d r j) (v : Grp (run R c) →* Y),
     Quotient.mk _ Y=x.val ∧ Nat.card Y=2^(m+j) ∧ Function.Surjective v:=by
   obtain ⟨Y,hY,⟨f,hf,hk⟩,eq⟩:=x.property
   obtain ⟨c,v,hv⟩:=KI R cap q hq hQ j hY f hf hk
   exact ⟨Y,c,v,eq,hY,hv⟩
 choose Y c v eq hc hv using h1
 have h0 : Function.Injective c:=by
   intro x y he
   have hy : ∃ f : Grp (run R (c x)) →* Y y,Function.Surjective f:=he ▸ ⟨v y,hv y⟩
   obtain ⟨f,hf⟩:=hy
   have b:=zas R cap j (c x)
   rw [←pow_add] at b
   obtain ⟨e⟩:=X9 b (hc x) (hc y) (v x) f (hv x) hf
   apply SE_
   rw [←eq x,←eq y]
   apply Quotient.sound
   exact ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩
 exact (CI_ c h0).trans (Jj d r j).le
end zh.zn
end
namespace zk
lemma kv {K A I : Type*} [Field K] [AddCommGroup A] [Module K A]
   [FiniteDimensional K A] (ev : I → Module.Dual K A)
   (separates : ∀ x : A,(∀ i,ev i x=0) → x=0) :
   ∃ select : Fin (Module.finrank K A) → I,
     Function.Injective (fun x : A=>fun j=>ev (select j) x):=by
 classical
 let W:=Submodule.span K (Set.range ev)
 have hz : W.dualCoannihilator = ⊥ := by
   apply le_bot_iff.mp
   intro x hx
   apply separates
   intro i
   exact (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
 have hr : Module.finrank K W=Module.finrank K A:=by
   have eq:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
   rw [hz] at eq
   simpa using eq
 obtain ⟨f,hf,hs,_⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
 choose j hj using hf
 let h0:=finCongr hr
 refine ⟨fun k=>j (h0.symm k),fun x y he => ?_⟩
 have hk : Submodule.span K (Set.range f) ≤ (Module.Dual.eval K A (x-y)).ker:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨k,rfl⟩
   change f k (x-y)=0
   rw [← hj k,map_sub,sub_eq_zero]
   have h:=CF_ he (h0 k)
   simpa only [h0.symm_apply_apply] using h
 apply sub_eq_zero.mp
 apply separates
 intro i
 apply hk
 rw [hs]
 exact Submodule.subset_span ⟨i,rfl⟩
end zk

section
namespace zh.zn
open zj (zX)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma wl (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π) :
   ∃ R : Fin (j4 π) → FreeGroup (Fin d),xG (Grp R) (Nat.card Q) ∧
     ∃ q : Grp R →* Q,Function.Surjective q:=by
 classical
 obtain ⟨S,hS⟩:=zk.kv (kP π) (wH π)
 let R : Fin (j4 π) → FreeGroup (Fin d):=fun j=>(S j).val
 have hR : Subgroup.normalClosure (Set.range R) ≤ π.ker:=by
   apply Subgroup.normalClosure_le_normal
   rintro _ ⟨j,rfl⟩
   exact (S j).property
 let q : Grp R →* Q:=QuotientGroup.lift _ π hR
 have hq : Function.Surjective q:=fun y=>by
   obtain ⟨x,rfl⟩:=hπ y
   exact ⟨PresentedGroup.mk _ x,rfl⟩
 refine ⟨R,?_,q,hq⟩
 intro Y _ _ hp f hf
 let F:=f.comp (PresentedGroup.mk (Set.range R))
 have hF : Function.Surjective F:=hf.comp (PresentedGroup.mk_surjective _)
 have h0 : π.ker ≤ F.ker:=by
   by_contra bad
   obtain ⟨a,ha,h1⟩:=Qq π hp F hF bad
   apply ha
   have H : (fun j=>kP π (S j) (Additive.ofMul a))=(fun j=>kP π (S j) 0):=by
     funext j
     apply CA_ Multiplicative.toAdd
     apply h1
     change f (PresentedGroup.mk (Set.range R) (R j))=1
     exact (CA_ f (w9 R j)).trans f.map_one
   exact hS H
 let ψ := π.liftOfSurjective hπ ⟨F,h0⟩
 have he:=(π.liftOfSurjective hπ).left_inv (⟨F,h0⟩ : {u : FreeGroup (Fin d) →* Y // π.ker ≤ u.ker})
 have hy : Function.Surjective ψ := by
   intro y
   obtain ⟨x,rfl⟩:=hF y
   exact ⟨π x,CA_ (fun u : {u : FreeGroup (Fin d) →* Y // π.ker ≤ u.ker}=>u.val x) he⟩
 exact Nat.card_le_card_of_surjective ψ hy
lemma kO (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (j : ℕ) :
   (vd m j Q).ncard ≤ ∏ i ∈ Finset.range j,(2^(j4 π+i*d)-1):=by
 obtain ⟨R,h0,q,hq⟩:=wl π hπ
 exact yt R (hQ ▸ h0) q hq hQ j
end zh.zn
end
section
namespace zj
open scoped commutatorElement
def qk (Q : Type*) [Group Q] : Subgroup (zy Q →* (Q →* zX)) where
 carrier:={t | ∀ x y z : Q,t (zl y z) x =
   t (zl x z) y*(t (zl x y) z)⁻¹}
 one_mem' := by intros _ _ _; change (1:zX)=1*1⁻¹; simp
 mul_mem' := by
   intro a b ha hb x y z
   change a _ _*b _ _=(a _ _*b _ _)*(a _ _*b _ _)⁻¹
   rw [ha x y z,hb x y z]
   simp only [mul_inv_rev,inv_inv]
   ac_rfl
 inv_mem' := by
   intro a ha x y z
   change (a _ _)⁻¹ = (a _ _)⁻¹*((a _ _)⁻¹)⁻¹
   rw [ha x y z]
   simp only [mul_inv_rev,inv_inv]
   ac_rfl
instance zaD (Q : Type*) [Group Q] [Finite Q] : Finite (qk Q) :=
 Finite.of_injective (fun t : qk Q=>fun (w : zy Q) (x : Q)=>t.val w x)
   (fun _ _ h=>SE_ (MonoidHom.ext fun w=>MonoidHom.ext fun x=>CF_ (CF_ h w) x))
variable {E Q : Type*} [Group E] [Group Q]
lemma xa (f : E →* Q) (hf : Function.Surjective f)
   (hker : f.ker ≤ Subgroup.center E) (hc : qY E ≤ Subgroup.center E)
   (mu : qY E →* zX) :
   ∃ t : qk Q,∀u v,t.val (x2 f hf u) (f v)=mu (zM u v):=by
 let a:=YG hc mu
 have h2 (w : zy E) : f.ker ≤ (a w).ker:=by
   intro x hx
   change mu (zM w x)=1
   rw [show zM w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
     (Subgroup.mem_center_iff.mp (hker hx) _)),map_one]
 have h0 : (x2 f hf).ker ≤ a.ker:=by
   intro w hw
   have hz : w.val ∈ Subgroup.center E:=hker (show w.val ∈ f.ker from CA_ Subtype.val hw)
   apply MonoidHom.ext
   intro x
   change mu (zM w x)=1
   rw [show zM w x=1 from Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
     (Subgroup.mem_center_iff.mp hz x).symm),map_one]
 obtain ⟨t,ht⟩:=y1 (x2 f hf) (ZE f hf) f hf a h0 h2
 have h1 (x y z : E) : t (zl (f x) (f y)) (f z)=mu (zap x y z):=by
   rw [←X4 f hf,ht];rfl
 refine ⟨⟨t,?_⟩,ht⟩
 intro x y z
 obtain ⟨x,rfl⟩:=hf x
 obtain ⟨y,rfl⟩:=hf y
 obtain ⟨z,rfl⟩:=hf z
 rw [h1,h1,h1,←map_inv,←map_mul]
 exact CA_ mu (SE_ (wA (fun a b c=>hc (zap a b c).property) x y z))
lemma Yw {t u : qk Q} (f : E→*Q) (hf : Function.Surjective f)
   (h : ∀w x,t.val (x2 f hf w) (f x)=u.val (x2 f hf w) (f x)) : t=u:=by
 apply SE_
 apply MonoidHom.ext
 intro w
 apply MonoidHom.ext
 intro x
 obtain ⟨w,rfl⟩:=ZE f hf w
 obtain ⟨x,rfl⟩:=hf x
 exact h w x
noncomputable def xN (f : E→*Q) (hf : Function.Surjective f)
   (hker : f.ker ≤ Subgroup.center E) (hc : qY E ≤ Subgroup.center E) :
   (qY E →* zX) →* qk Q where
 toFun mu:=(xa f hf hker hc mu).choose
 map_one' := by
   apply Yw f hf
   intro w x
   exact (xa f hf hker hc 1).choose_spec w x
 map_mul' a b:=by
   apply Yw f hf
   intro w x
   exact ((xa f hf hker hc (a*b)).choose_spec w x).trans (congrArg₂ (·*·)
     ((xa f hf hker hc a).choose_spec w x).symm
     ((xa f hf hker hc b).choose_spec w x).symm)
lemma kD (f : E→*Q) (hf : Function.Surjective f)
   (hker : f.ker ≤ Subgroup.center E) (hc : qY E ≤ Subgroup.center E)
   (mu : qY E →* zX) (w : zy E) (x : E) :
   (xN f hf hker hc mu).val (x2 f hf w) (f x)=mu (zM w x) :=
 (xa f hf hker hc mu).choose_spec _ _
lemma ym (f : E→*Q) (hf : Function.Surjective f)
   (hker : f.ker ≤ Subgroup.center E) (hc : qY E ≤ Subgroup.center E) :
   Function.Injective (xN f hf hker hc):=by
 intro a b h
 let K:=a.eqLocus b
 let N:=K.map (qY E).subtype
 have h0 : N ≤ Subgroup.center E:=by rintro _ ⟨w,_,rfl⟩;exact hc w.property
 let _ : N.Normal:=⟨fun x hx y=>by simpa [Subgroup.mem_center_iff.mp (h0 hx) y] using hx⟩
 have hg : qY E ≤ N:=Qy N (fun x y z=>by
   refine ⟨zap x y z,?_,rfl⟩
   change a (zM (zl x y) z)=b (zM (zl x y) z)
   rw [←kD f hf hker hc,←kD f hf hker hc,h])
 apply MonoidHom.ext
 intro w
 obtain ⟨u,hu,he⟩:=hg w.property
 have h1 : u=w:=SE_ he
 exact h1 ▸ (show a u=b u from hu)
lemma Qu [Finite Q] (f : E→*Q) (hf : Function.Surjective f)
   (hker : f.ker ≤ Subgroup.center E) (hc : qY E ≤ Subgroup.center E) :
   Nat.card (qY E→* zX) ≤ Nat.card (qk Q) :=
 CI_ _ (ym f hf hker hc)
end zj
end
section
namespace zj
lemma Wx (x : zX) : x*x=1:=by
 change x.toAdd+x.toAdd=0
 exact (show ∀x : ZMod 2,x+x=0 by decide) _
instance za2 (Q : Type*) [Group Q] : Module (ZMod 2) (Additive (qk Q)) :=
 AddCommGroup.zmodModule (fun u=>by
   rw [two_nsmul]
   apply SE_
   apply MonoidHom.ext
   intro w
   apply MonoidHom.ext
   intro x
   apply Wx)
variable {E Q : Type*} [Group E] [Group Q]
lemma wp [Finite E] [Finite Q]
   (f : E→*Q) (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center E)
   (hc : qY E ≤ Subgroup.center E) {k : ℕ}
   (hs : ∀ w : qY E,w*w=1) (hsize : Nat.card (qY E)=2^k) :
   k ≤ Module.finrank (ZMod 2) (Additive (qk Q)):=by
 obtain ⟨i⟩:=ze.zc.zC hs hsize
 let h3 (v : Fin k → ZMod 2) : Multiplicative (Fin k → ZMod 2) →* zX:={
   toFun:=fun x=>Multiplicative.ofAdd (∑j,v j*x.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' := fun x y=>by
     change (∑j,v j*(x.toAdd j+y.toAdd j))=(∑j,v j*x.toAdd j)+(∑j,v j*y.toAdd j)
     simp [mul_add,Finset.sum_add_distrib] }
 let h0 (v : Fin k → ZMod 2) : qY E →* zX:=(h3 v).comp i.toMonoidHom
 have ev (v : Fin k→ZMod 2) (j : Fin k) : h0 v (i.symm (Multiplicative.ofAdd (Pi.single j 1))) =
     Multiplicative.ofAdd (v j):=by
   change (∑l : Fin k,v l*((i (i.symm (Multiplicative.ofAdd (Pi.single j 1)))).toAdd l))=_
   rw [i.apply_symm_apply]
   simp [Pi.single_apply,mul_ite]
   rfl
 have h2 : Function.Injective h0:=by
   intro v w h
   funext j
   have h' := CA_ (fun g : qY E →* zX=>g (i.symm (Multiplicative.ofAdd (Pi.single j 1)))) h
   exact (ev v j).symm.trans (h'.trans (ev w j))
 let _ : Finite (qY E→*zX):=Finite.of_injective (fun g : qY E→*zX=>(g : qY E → zX)) DFunLike.coe_injective
 have h1 : Nat.card (Fin k→ZMod 2) ≤ Nat.card (qk Q):=(CI_ _ h2).trans (Qu f hf hker hc)
 let _ : Fintype (Additive (qk Q)):=Fintype.ofFinite _
 have hd:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Additive (qk Q))
 rw [←Nat.card_eq_fintype_card,ZMod.card] at hd
 apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
 rw [←hd]
 change 2^k ≤ Nat.card (qk Q)
 simpa only [Nat.card_fun,Nat.card_zmod,Nat.card_fin] using h1
end zj
end
section
namespace xj
open zj zh zh.zn
open ze.zc
open scoped commutatorElement
variable {G Q : Type*} [Group G] [Group Q]
def sq (D : Subgroup G) : Subgroup G :=
 Subgroup.closure (Set.range (fun x : D=>x.val*x.val))
lemma zcc (D : Subgroup G) (f : G→*Q) : (sq D).map f=sq (D.map f):=by
 rw [sq,MonoidHom.map_closure,sq]
 apply CA_ Subgroup.closure
 ext x
 constructor
 · rintro ⟨_,⟨v,rfl⟩,rfl⟩
   exact ⟨⟨f v.val,⟨v.val,v.property,rfl⟩⟩,(f.map_mul ..).symm⟩
 · rintro ⟨v,rfl⟩
   obtain ⟨y,hy,he⟩:=v.property
   exact ⟨y*y,⟨⟨y,hy⟩,rfl⟩,by rw [map_mul,he]⟩
lemma zcu (D : Subgroup G) : (zb D).map D.subtype=sq D:=by
 rw [zb,MonoidHom.map_closure,sq,←Set.range_comp]
 rfl
lemma Kg {x z y : G} (hz : z∈Subgroup.center G) : ⁅x*z,y⁆=⁅x,y⁆ := by
 rw [commutatorElement_mul_left_eq_conj_mul,commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _).symm]
 simp
lemma YV {x z y : G} (hz : z∈Subgroup.center G) : ⁅x,y*z⁆=⁅x,y⁆ := by
 rw [commutatorElement_mul_right_eq_mul_conj,commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _)]
 simp
lemma Wz (H N : Subgroup G) [N.Normal] (hz : N ≤ Subgroup.center G) :
   ⁅H⊔N,H⊔N⁆=⁅H,H⁆ := by
 refine le_antisymm (Subgroup.commutator_le.mpr ?_) (Subgroup.commutator_mono le_sup_left le_sup_left)
 intro x hx y hy
 obtain ⟨u,hu,v,hv,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hx
 obtain ⟨c,hc,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hy
 rw [Kg (hz hv),YV (hz hb)]
 exact Subgroup.commutator_mem_commutator hu hc
lemma WJ (H N : Subgroup G) [N.Normal] (hz : N ≤ Subgroup.center G)
   (htwo : ∀v∈N,v*v=1) (hD : commutator G≤ ⁅H,H⁆⊔N)
   (hgen : commutator G ≤ ⁅H,H⁆⊔ (⁅commutator G,⊤⁆ ⊔ sq (commutator G))) :
   commutator G≤⁅H,H⁆ := by
 let L:=H⊔N
 letI : L.Normal:=Subgroup.Normal.of_commutator_le G
   (hD.trans (sup_le_sup_right H.commutator_le_self N))
 letI : (⁅H,H⁆ : Subgroup G).Normal:=(Wz H N hz) ▸ (inferInstance : (⁅L,L⁆ : Subgroup G).Normal)
 have h1 : ⁅commutator G,(⊤ : Subgroup G)⁆ ≤ ⁅H,H⁆ := by
   apply Subgroup.commutator_le.mpr
   intro x hx y _
   obtain ⟨u,hu,v,hv,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp (hD hx)
   rw [Kg (hz hv)]
   exact Subgroup.commutator_top_right_le_iff.mpr inferInstance
     (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top y))
 have h0 : sq (commutator G)≤⁅H,H⁆ := by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨x,rfl⟩
   obtain ⟨u,hu,v,hv,he⟩:=Subgroup.mem_sup_of_normal_right.mp (hD x.property)
   change x.val*x.val∈⁅H,H⁆
   rw [←he,←pow_two,(show Commute u v from Subgroup.mem_center_iff.mp (hz hv) _).mul_pow,
     pow_two v,htwo v hv,mul_one]
   exact Subgroup.pow_mem _ hu _
 exact hgen.trans (sup_le le_rfl (sup_le h1 h0))
lemma YA {G : Type*} [Group G] [Finite G] {m : ℕ}
   (hc : Nat.card G=2^m) (H : Subgroup G)
   (hgen : commutator G ≤ ⁅H,H⁆⊔(⁅commutator G,⊤⁆⊔sq (commutator G))) :
   ⁅H,H⁆=commutator G:=by
 induction m generalizing G with
 | zero =>
   let _:=(Nat.card_eq_one_iff_unique.mp (show Nat.card G=1 from hc)).1
   exact Subsingleton.elim _ _
 | succ m ih =>
   obtain ⟨j,hj,h5⟩:=IsPGroup.card_center_eq_prime_pow hc (Nat.succ_pos m)
   obtain ⟨t,ht⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center G) 2
     (h5 ▸ dvd_pow_self _ (Nat.ne_of_gt hj))
   let u : G:=t.val
   have hz : u ∈ Subgroup.center G:=t.property
   have ho : orderOf u=2:=(Subgroup.orderOf_coe t).trans ht
   let N:=Subgroup.zpowers u
   let _ : N.Normal:=⟨fun n hn g=>by
     have h:=Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
     rwa [h,mul_inv_cancel_right]⟩
   let q:=QuotientGroup.mk' N
   have h3 : (⊤ : Subgroup G).map q=⊤ := by
     rw [←MonoidHom.range_eq_map,MonoidHom.range_eq_top];exact QuotientGroup.mk'_surjective _
   have h4 : (commutator G).map q=commutator (G⧸N):=by
     rw [commutator_def,Subgroup.map_commutator,h3];rfl
   have h1:=Subgroup.map_mono (f:=q) hgen
   simp only [Subgroup.map_sup,Subgroup.map_commutator,zcc,h4,h3] at h1
   have h2 : Nat.card (G ⧸ N)=2^m:=by
     have h:=N.card_mul_index
     rw [Subgroup.index_eq_card,show Nat.card N=2 from (Nat.card_zpowers u).trans ho,
       hc,pow_succ'] at h
     omega
   have eq:=ih h2 (H.map q) h1
   have le : (commutator G).map q ≤ (⁅H,H⁆ : Subgroup G).map q:=by rw [h4,Subgroup.map_commutator,eq]
   have hD:=Subgroup.map_le_iff_le_comap.mp le
   rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at hD
   apply le_antisymm (Subgroup.commutator_mono le_top le_top)
   refine WJ H N (Subgroup.zpowers_le.mpr hz) ?_ hD hgen
   intro v hv
   let a : N:=⟨v,hv⟩
   have h0 : Nat.card N=2:=(Nat.card_zpowers u).trans ho
   have hh:=pow_card_eq_one' (x:=a)
   rw [h0,pow_two] at hh
   exact CA_ (fun w:N=>w.val) hh
lemma Xc {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
   (H : Subgroup G) (hgen : commutator G ≤ (commutator H).map H.subtype ⊔
     (qY G ⊔ (zb (commutator G)).map (commutator G).subtype)) :
   (commutator H).map H.subtype=commutator G:=by
 obtain ⟨m,hm⟩:=hG.exists_card_eq
 rw [Subgroup.map_subtype_commutator,zcu] at *
 exact YA hm H hgen
end xj
end
section
namespace xj
open zj
lemma Vm {G : Type*} [Group G] (H : Subgroup G)
   (hh : (commutator H).map H.subtype=commutator G) :
   (qY H).map H.subtype=qY G:=by
 rw [Subgroup.map_subtype_commutator] at hh
 letI : H.Normal:=Subgroup.Normal.of_commutator_le G (hh ▸ H.commutator_le_self)
 let K : Subgroup G := ⁅⁅H,H⁆,H⁆
 change ((⊤ : Subgroup H).lowerCentralSeries 2).map H.subtype=_
 rw [Subgroup.map_lowerCentralSeries,←MonoidHom.range_eq_map,H.range_subtype]
 change K=⁅commutator G,⊤⁆
 refine le_antisymm (Subgroup.commutator_mono hh.le le_top) ?_
 let q:=QuotientGroup.mk' K
 let U:=H.map q
 have qt : (⊤ : Subgroup G).map q=⊤ := by
   rw [←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
   exact QS_ _
 have h0 : ⁅⁅U,U⁆,U⁆=⊥ := by
   change ⁅⁅H.map q,H.map q⁆,H.map q⁆=⊥
   rw [←Subgroup.map_commutator,←Subgroup.map_commutator]
   apply (Subgroup.map_eq_bot_iff _).mpr
   exact (QuotientGroup.ker_mk' K).ge
 have h1 : commutator (G⧸K)=⁅U,U⁆ := by
   have h:=CA_ (Subgroup.map q) hh
   rwa [commutator_def,Subgroup.map_commutator,Subgroup.map_commutator,qt,eq_comm] at h
 have left : ⁅U,⊤⁆ ≤ ⁅U,U⁆ := (Subgroup.commutator_mono le_top le_rfl :
   ⁅U,⊤⁆ ≤ commutator (G⧸K)).trans h1.le
 have right : ⁅⊤,U⁆≤⁅U,U⁆ := (Subgroup.commutator_comm ..).le.trans left
 have z : ⁅⁅U,U⁆,(⊤ : Subgroup (G⧸K))⁆=⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate
   (eq_bot_iff.mpr ((Subgroup.commutator_mono left le_rfl).trans h0.le))
   (eq_bot_iff.mpr ((Subgroup.commutator_mono right le_rfl).trans h0.le))
 apply (show ⁅commutator G,⊤⁆≤q.ker → ⁅commutator G,⊤⁆≤K from fun h=>h.trans (QuotientGroup.ker_mk' K).le)
 apply (Subgroup.map_eq_bot_iff _).mp
 rw [←hh,Subgroup.map_commutator,Subgroup.map_commutator,qt]
 exact z
end xj
end
section
namespace zk.q1
variable {d h k : ℕ}
abbrev xV (d h : ℕ):=Fin h→V d
noncomputable def v1 (A : V d→ₗ[K] Module.Dual K (V d)) (x : xV d h) : Submodule K (Module.Dual K (V d)) :=
 Submodule.span K (Set.range (fun i=>A (x i)))
lemma wB (d h : ℕ) : Nat.card (xV d h)=2^(d*h):=by
 simp only [xV,V,Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul]
lemma Xp (A : V d→ₗ[K] Module.Dual K (V d)) (x : xV d h) :
   Module.finrank K (Submodule.span K (Set.range (fun i=>A.rangeRestrict (x i))))=Module.finrank K (v1 A x):=by
 let T:=Submodule.span K (Set.range (fun i=>A.rangeRestrict (x i)))
 have eq : T.map A.range.subtype=v1 A x:=by
   simp only [T,Submodule.map_span,←Set.range_comp]
   rfl
 exact (Submodule.equivMapOfInjective A.range.subtype A.range.subtype_injective T).finrank_eq.trans (CA_ (fun S : Submodule K (Module.Dual K (V d))=>Module.finrank K S) eq)
lemma Yk (A : V d→ₗ[K] Module.Dual K (V d)) (h k : ℕ) :
   let r:=Module.finrank K A.range
   Nat.card {x : xV d h // Module.finrank K (v1 A x) ≤ k} ≤
     2^(k*(r+h)+(Module.finrank K A.ker)*h):=by
 classical
 let R:=A.range
 let X:={x : xV d h // Module.finrank K (v1 A x) ≤ k}
 let C:=(V k→ₗ[K] R) × xV k h × (Fin h→A.ker)
 let h0 : R→V d:=Function.surjInv A.surjective_rangeRestrict
 have h4 (w : R) : A (h0 w)=w.val:=CA_ Subtype.val (Function.rightInverse_surjInv A.surjective_rangeRestrict w)
 have h3 (x : X) : ∃p:C,∀i,x.val i=h0 (p.1 (p.2.1 i))+(p.2.2 i).val:=by
   let T:=Submodule.span K (Set.range (fun i=>A.rangeRestrict (x.val i)))
   have h5 : Module.finrank K T ≤ Module.finrank K (V k):=by
     rw [Module.finrank_fin_fun];exact (Xp A x.val).le.trans x.property
   obtain ⟨f,hf⟩:=finrank_le_iff_exists_linearMap.mp h5
   obtain ⟨g,hg⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
   let xi (i : Fin h) : T:=⟨A.rangeRestrict (x.val i),Submodule.subset_span ⟨i,rfl⟩⟩
   have ok (i) : T.subtype (g (f (xi i)))=A.rangeRestrict (x.val i):=CA_ Subtype.val (DFunLike.congr_fun hg (xi i))
   let z (i) : A.ker:=⟨x.val i-h0 (A.rangeRestrict (x.val i)),by rw [LinearMap.mem_ker,map_sub,h4,sub_eq_zero];rfl⟩
   exact ⟨(T.subtype.comp g,fun i=>f (xi i),z),fun i=>by simp only [LinearMap.comp_apply,ok,z];abel⟩
 choose c hc using h3
 have h2 : Function.Injective c:=by
   intro x y e
   exact SE_ (funext fun i=>(hc x i).trans ((CA_ (fun p:C=>h0 (p.1 (p.2.1 i))+(p.2.2 i).val) e).trans (hc y i).symm))
 letI : Finite (Module.Dual K (V d)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI : Finite (V k→ₗ[K] R):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 have bd:=CI_ c h2
 have h1 : Nat.card C=2^(k*(Module.finrank K R+h)+Module.finrank K A.ker*h):=by
   simp only [C,Nat.card_prod,wB,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=A.ker),Module.natCard_eq_pow_finrank (K:=K) (V:=V k→ₗ[K] R),Nat.card_zmod,
     Module.finrank_linearMap,Module.finrank_fin_fun,←pow_mul,←pow_add]
   congr 1;ring
 exact bd.trans h1.le
lemma YX (A : V d→ₗ[K] Module.Dual K (V d)) (x : xV d h) (high : k ≤ Module.finrank K (v1 A x)) :
   Nat.card {y:xV d h // ∀i j,A (x i) (y j)=0}≤2^((d-k)*h):=by
 classical
 let T:=v1 A x
 let C:=T.dualCoannihilator
 let X:={y:xV d h // ∀i j,A (x i) (y j)=0}
 let h0 (y:X) (j : Fin h) : C:=⟨y.val j,by
   rw [Submodule.mem_dualCoannihilator]
   intro l hl
   let g:=Module.Dual.eval K (V d) (y.val j)
   have le : T ≤ g.ker:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact y.property i j)
   exact le hl⟩
 have h2 : Function.Injective h0:=fun x y e=>SE_ (funext (fun j=>CA_ Subtype.val (CF_ e j)))
 have h1:=Subspace.finrank_add_finrank_dualCoannihilator_eq T
 rw [Module.finrank_fin_fun] at h1
 change Module.finrank K T+Module.finrank K C=d at h1
 change k ≤ Module.finrank K T at high
 have bd:=CI_ h0 h2
 rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=C),Nat.card_zmod,←pow_mul] at bd
 exact bd.trans (PLR_ (by decide) (MLR_ h (by omega)))
end zk.q1
end
section
namespace zk.q1
open scoped BigOperators
abbrev jc (d k : ℕ):=xV d (2*k) × xV d (2*k)
def yf {d k : ℕ} (A : V d→ₗ[K] Module.Dual K (V d)) (z : jc d k) : Prop := ∀i j,A (z.1 i) (z.2 j)=0
lemma W6 {X I : Type} [Finite X] [Fintype I] (p : I→X→Prop) :
   Nat.card {x:X // ∃i,p i x}≤∑i : I,Nat.card {x:X // p i x}:=by
 classical
 choose f hf using fun x:{x:X // ∃i,p i x}=>x.property
 let g (x : {x:X // ∃i,p i x}) : (i : I) × {x:X // p i x}:=⟨f x,x.val,hf x⟩
 have h0 : Function.Injective g:=fun x y e=>SE_ (CA_ (fun z : (i : I) × {x:X // p i x}=>z.2.val) e)
 exact (CI_ g h0).trans_eq Nat.card_sigma
lemma XB {d k : ℕ} (A : V d→ₗ[K] Module.Dual K (V d))
   (big : 4*k ≤ Module.finrank K A.range) :
   Nat.card {z:jc d k // yf A z}*2^(2*k*k) ≤ 2*Nat.card (jc d k):=by
 classical
 let h:=2*k
 let r:=Module.finrank K A.range
 let n:=Module.finrank K A.ker
 have h1 : r+n=d:=(LinearMap.finrank_range_add_finrank_ker A).trans (Module.finrank_fin_fun K)
 let h0 (x : xV d h):=Module.finrank K (v1 A x) ≤ k
 let L:={x : xV d h // h0 x}
 let H:={x : xV d h // ¬h0 x}
 let Z:={z : jc d k // yf A z}
 let Y (x : H):={y : xV d h // ∀i j,A (x.val i) (y j)=0}
 let C:=(L × xV d h) ⊕ ((x : H) × Y x)
 let h2 (z:Z) : C:=if m:h0 z.val.1 then .inl (⟨z.val.1,m⟩,z.val.2)
   else .inr ⟨⟨z.val.1,m⟩,⟨z.val.2,z.property⟩⟩
 let h4 : C→jc d k:=Sum.elim (fun x=>(x.1.val,x.2)) (fun x=>(x.1.val,x.2.val))
 have left (z : Z) : h4 (h2 z)=z.val:=by by_cases m:h0 z.val.1 <;> simp [h2,h4,m]
 have h5:=CI_ h2 (fun x y e=>SE_ ((left x).symm.trans ((CA_ h4 e).trans (left y))))
 have h3 : Nat.card L ≤ 2^(k*(r+h)+n*h):=Yk A h k
 letI:=Fintype.ofFinite H
 have hi : Nat.card ((x : H) × Y x) ≤ 2^(d*h)*2^((d-k)*h):=by
   rw [Nat.card_sigma]
   calc _ ≤ ∑_x : H,2^((d-k)*h):=Finset.sum_le_sum (fun x _=>YX A x.val (by have:=x.property;unfold h0 at this;omega))
        _=Nat.card H*2^((d-k)*h):=by simp [←Nat.card_eq_fintype_card]
        _ ≤ _:=MLR_ _ ((CI_ (fun x:H=>x.val) Subtype.val_injective).trans_eq (wB d h))
 change Nat.card Z*_≤_
 apply (MLR_ _ h5).trans
 change (Nat.card ((L × xV d h) ⊕ ((x:H)×Y x)))*_≤_
 rw [Nat.card_sum,Nat.card_prod,wB,Nat.add_mul]
 change _ ≤ 2*(Nat.card (xV d h × xV d h))
 rw [Nat.card_prod,wB]
 conv_rhs=>rw [two_mul]
 apply Nat.add_le_add
 · grw [h3]
   rw [←pow_add,←pow_add,←pow_add]
   apply PLR_ (by decide)
   change 4*k ≤ r at big
   dsimp [h];nlinarith only [Nat.mul_le_mul_right k big,congrArg (·*(2*k)) h1]
 · grw [hi]
   rw [←pow_add,←pow_add,←pow_add]
   apply PLR_ (by decide)
   have h6 : k ≤ d:=by change 4*k ≤ r at big;omega
   have e:=Nat.sub_add_cancel h6
   dsimp [h];nlinarith only [congrArg (·*(2*k)) e]
lemma yv {d k b : ℕ} {I : Type} [Fintype I]
   (A : I→V d→ₗ[K] Module.Dual K (V d)) (hI : Nat.card I ≤ 2^b) (budget : b+1 < 2*k*k) :
   ∃z : jc d k,∀i,4*k ≤ Module.finrank K (A i).range→¬yf (A i) z:=by
 classical
 let H:={i : I // 4*k ≤ Module.finrank K (A i).range}
 let X:=jc d k
 have h1:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>XB (A (i:H).val) i.property)
 rw [←Finset.sum_mul] at h1
 simp only [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at h1
 by_contra! fail
 have h3 (x:X) : ∃i:H,yf (A i.val) x:=by obtain ⟨i,hi,h⟩:=fail x;exact ⟨⟨i,hi⟩,h⟩
 have card:=W6 (X:=X) (fun i:H=>yf (k:=k) (A i.val))
 have h4 : Nat.card X ≤ Nat.card {x:X // ∃i:H,yf (A i.val) x} :=
   CI_ (fun x:X=>⟨x,h3 x⟩) (fun _ _ e=>CA_ Subtype.val e)
 have h2:=(MLR_ _ (h4.trans card)).trans h1
 change Nat.card X*2^(2*k*k) ≤ Nat.card H*(2*Nat.card X) at h2
 have hc : Nat.card H ≤ 2^b:=(CI_ (fun x:H=>x.val) Subtype.val_injective).trans hI
 have h0 : 2^b*2 < 2^(2*k*k):=by rw [←pow_succ];exact Nat.pow_lt_pow_right (by decide) budget
 have:=Nat.mul_lt_mul_of_pos_right ((MLR_ _ hc).trans_lt h0) (Nat.card_pos (α:=X))
 nlinarith only [h2,this]
end zk.q1
end
section
namespace zk.q1
open zH
abbrev jv (d b : ℕ):=V d→ₗ[K] V d→ₗ[K] V b
def zU (d b σ : ℕ):={β : jv d b //
 (∀x,β x x=0) ∧ z3 β ⊤=⊤ ∧ (∃S,z3 β S=⊤ ∧ Module.finrank K S=σ) ∧
 ∀S,z3 β S=⊤→σ ≤ Module.finrank K S}
def push {U W Z : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
   [AddCommGroup Z] [Module K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) : U→ₗ[K] U→ₗ[K] Z where
 toFun x:=f.comp (β x)
 map_add' x y:=LinearMap.ext (fun z=>by change f (β (x+y) z)=_;rw [map_add,LinearMap.add_apply,map_add];rfl)
 map_smul' c x:=LinearMap.ext (fun z=>by change f (β (c • x) z)=_;rw [map_smul,LinearMap.smul_apply,map_smul];rfl)
lemma V8 {U W Z : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
   [AddCommGroup Z] [Module K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) (S : Submodule K U) :
   z3 (push f β) S=(z3 β S).map f:=by
 simp only [z3,Submodule.map_span,←Set.range_comp];rfl
lemma V3 {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
   (β : U→ₗ[K] U→ₗ[K] W) {S T : Submodule K U} (h : S ≤ T) : z3 β S ≤ z3 β T:=by
 apply Submodule.span_mono
 rintro _ ⟨⟨x,y⟩,rfl⟩
 exact ⟨(⟨x.val,h x.property⟩,⟨y.val,h y.property⟩),rfl⟩
lemma Jm {d b σ : ℕ} (β : zU d b σ) (S : Submodule K (V d)) :
   σ ≤ Module.finrank K S+Module.finrank K (z3 β.val S).dualAnnihilator+1:=by
 classical
 let T:=z3 β.val S
 let q:=T.mkQ
 let A:=push q β.val
 have ha (x) : A x x=0:=by change q (β.val x x)=0;rw [β.property.1,map_zero]
 have h2 : z3 A ⊤=⊤ := by
   rw [V8,β.property.2.1,Submodule.map_top,LinearMap.range_eq_top]
   exact T.mkQ_surjective
 letI : Finite (V b ⧸ T):=Finite.of_surjective _ T.mkQ_surjective
 obtain ⟨U,hu,h3⟩:=x4 A ha h2
 let P:=z3 β.val (S⊔U)
 have h0 : P=⊤ := by
   have h1 : T ≤ P:=V3 _ le_sup_left
   have un : (z3 β.val U).map q=⊤ := (V8 q β.val U).symm.trans hu
   have im : P.map q=⊤ := top_unique (un.ge.trans (Submodule.map_mono (V3 _ le_sup_right)))
   have h5:=CA_ (Submodule.comap q) im
   rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr h1,Submodule.comap_top] at h5
 have h7 := β.property.2.2.2 _ h0
 have h6:=Submodule.finrank_sup_add_finrank_inf_eq S U
 have h4 : Module.finrank K (V b ⧸ T)=Module.finrank K T.dualAnnihilator:=(Subspace.quotEquivAnnihilator T).finrank_eq
 change Module.finrank K U ≤ Module.finrank K (V b ⧸ T)+1 at h3
 rw [h4] at h3
 change σ ≤ Module.finrank K S+Module.finrank K T.dualAnnihilator+1
 omega
lemma xO {d b σ k : ℕ} (β : zU d b σ)
   (budget : b+1 < 2*k*k) :
   ∃ T : Submodule K (Module.Dual K (V b)),
     σ ≤ 4*k+Module.finrank K T+1 ∧ ∀f∈T,Module.finrank K (push f β.val).range < 4*k:=by
 classical
 letI : Finite (Module.Dual K (V b)):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI:=Fintype.ofFinite (Module.Dual K (V b))
 have card : Nat.card (Module.Dual K (V b))=2^b:=by rw [Module.natCard_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,Module.finrank_fin_fun,Nat.card_zmod]
 obtain ⟨z,hz⟩:=yv (d:=d) (fun f:Module.Dual K (V b)=>push f β.val) card.le budget
 let h0 := Submodule.span K (Set.range z.1)
 let h2 := Submodule.span K (Set.range z.2)
 let S:=h0⊔h2
 let T:=z3 β.val S
 have h4 : Module.finrank K h0 ≤ 2*k:=(finrank_range_le_card _).trans_eq (Fintype.card_fin _)
 have h3 : Module.finrank K h2 ≤ 2*k:=(finrank_range_le_card _).trans_eq (Fintype.card_fin _)
 have hS : Module.finrank K S ≤ 4*k:=by have h:=Submodule.finrank_sup_add_finrank_inf_eq h0 h2;change Module.finrank K (h0⊔h2 : Submodule K (V d)) ≤ 4*k;omega
 have h1:=Jm β S
 change σ ≤ Module.finrank K S+Module.finrank K T.dualAnnihilator+1 at h1
 refine ⟨T.dualAnnihilator,by change σ ≤ 4*k+Module.finrank K T.dualAnnihilator+1;omega,fun f hf=>?_⟩
 by_contra! big
 apply hz f big
 intro i j
 change f (β.val (z.1 i) (z.2 j))=0
 apply (T.mem_dualAnnihilator f).mp hf
 exact Submodule.subset_span ⟨(⟨z.1 i,(show h0 ≤ S from le_sup_left) (Submodule.subset_span ⟨i,rfl⟩)⟩,
   ⟨z.2 j,(show h2 ≤ S from le_sup_right) (Submodule.subset_span ⟨j,rfl⟩)⟩),rfl⟩
end zk.q1
end
section
namespace xj
open zj ze.zc
open scoped commutatorElement
def zq (G : Type*) [Group G] : Subgroup G :=
 qY G ⊔ (zb (commutator G)).map (commutator G).subtype
variable {G J : Type*} [Group G] [Group J]
lemma xx (G : Type*) [Group G] : zq G ≤ commutator G:=by
 refine sup_le ?_ ?_
 · exact Subgroup.commutator_le_left (commutator G) ⊤
 · rintro _ ⟨w,_,rfl⟩;exact w.property
lemma vq (f : G→*J) (h₂ : (commutator G).map f=commutator J)
   (h₃ : (qY G).map f=qY J) : (zq G).map f=zq J:=by
 let a:=(f.comp (commutator G).subtype).codRestrict (commutator J) (fun w=>h₂ ▸
   (show f w.val∈(commutator G).map f from ⟨w.val,w.property,rfl⟩))
 have h0 : Function.Surjective a:=by
   intro w
   obtain ⟨v,hv,he⟩:=h₂.ge w.property
   exact ⟨⟨v,hv⟩,SE_ he⟩
 rw [zq,zq,Subgroup.map_sup,h₃,Subgroup.map_map,←zi.zE a h0,Subgroup.map_map]
 rfl
lemma kY (f : G→*J) (hf : Function.Surjective f) :
   (zq G).map f=zq J :=
 vq f (q7 f hf 1) (q7 f hf 2)
instance (G : Type*) [Group G] : (zq G).Characteristic :=
 Subgroup.characteristic_iff_map_le.mpr fun e=>(kY e.toMonoidHom e.surjective).le
lemma w0 (H : Subgroup G) (hh : (commutator H).map H.subtype=commutator G) :
   (zq H).map H.subtype=zq G :=
 vq _ hh (Vm H hh)
lemma vX (G : Type*) [Group G] :
   let Q:=G ⧸ zq G
   zy Q ≤ Subgroup.center Q ∧ ∀w:zy Q,w*w=1:=by
 let q:=QuotientGroup.mk' (zq G)
 have sq:=QS_ (zq G)
 have h0 : (zq G).map q=⊥ := (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge
 rw [kY q sq] at h0
 refine ⟨?_,?_⟩
 · intro w hw
   apply Subgroup.mem_center_iff.mpr
   intro x
   exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (h0 ▸
     ((show qY _ ≤ zq (G⧸zq G) from le_sup_left) (show ⁅w,x⁆∈qY (G⧸zq G) from Subgroup.commutator_mem_commutator hw (Subgroup.mem_top x)) :
       ⁅w,x⁆∈zq (G⧸zq G))))).symm
 · intro w
   apply SE_
   apply Subgroup.mem_bot.mp
   rw [←h0]
   apply (show (zb (zy (G⧸zq G))).map (zy _).subtype ≤ zq _ from le_sup_right)
   exact ⟨w*w,Subgroup.subset_closure ⟨w,rfl⟩,rfl⟩
end xj
end
section
namespace zi
open scoped commutatorElement
lemma JD {E F : Type*} [Group E] [Group F] [Finite E] [Finite F] {d : ℕ}
   (T : Subgroup (E×F)) (x : Fin d → E×F)
   (zc8 : adjoin (T.map (MonoidHom.fst E F)) (fun i=>(x i).1)=⊤)
   (zc4 : adjoin (T.map (MonoidHom.snd E F)) (fun i=>(x i).2)=⊤)
   (ce : Nat.card (adjoin T x) ≤ Nat.card E) (cf : Nat.card (adjoin T x) ≤ Nat.card F) :
   Nonempty (E ≃* F):=by
 let S:=adjoin T x
 let a:=(MonoidHom.fst E F).comp S.subtype
 let b:=(MonoidHom.snd E F).comp S.subtype
 have sa : Function.Surjective a:=by
   intro y
   change y∈a.range
   rw [MonoidHom.range_comp,Subgroup.range_subtype,Q8]
   exact zc8 ▸ (show y∈(⊤ : Subgroup E) from trivial)
 have sb : Function.Surjective b:=by
   intro y
   change y∈b.range
   rw [MonoidHom.range_comp,Subgroup.range_subtype,Q8]
   exact zc4 ▸ (show y∈(⊤ : Subgroup F) from trivial)
 exact ⟨(MulEquiv.ofBijective a (sa.bijective_of_nat_card_le ce)).symm.trans
   (MulEquiv.ofBijective b (sb.bijective_of_nat_card_le cf))⟩
end zi
end
section
namespace zi
open scoped commutatorElement
lemma kk {G : Type*} [Group G] [Finite G] {d : ℕ} (T : Subgroup G)
   (x : Fin d → G) (ord : Fin d→ℕ) (ho : ∀ i,0 < ord i) (hn : ∀ i,x i ∈ Subgroup.normalizer T)
   (hs : ∀ i,x i^ord i ∈ T) (hc : ∀ i j,⁅x i,x j⁆ ∈ T) :
   Nat.card (adjoin T x) ≤ (∏ i,ord i)*Nat.card T:=by
 let N:=Subgroup.normalizer (T : Set G)
 let U:=T.subgroupOf N
 let y (i : Fin d) : N:=⟨x i,hn i⟩
 have su (i : Fin d) : y i^ord i ∈ U:=hs i
 have cu (i j : Fin d) : ⁅y i,y j⁆ ∈ U:=hc i j
 have h2:=Xu U y ord ho su cu
 have h1 : U.map N.subtype=T:=Subgroup.map_subgroupOf_eq_of_le T.le_normalizer
 have h0 : (adjoin U y).map N.subtype=adjoin T x:=(Q8 ..).trans (by rw [h1];rfl)
 calc
   _=Nat.card (adjoin U y):=h0 ▸ Subgroup.card_map_of_injective N.subtype_injective
   _ ≤ (∏ i,ord i)*Nat.card U:=h2
   _=_:=CA_ ((∏ i,ord i) * ·) (Nat.card_congr (Subgroup.subgroupOfEquivOfLe T.le_normalizer).toEquiv)
end zi
end
section
namespace xj
open zi
open scoped commutatorElement
abbrev qU (n t : ℕ):=(Fin n × Fin t) ⊕ jw n
structure qF (H E : Type*) [Group H] [Group E] (n : ℕ) where
 incl : H →* E
 x : Fin n→E
 generate : adjoin incl.range x=⊤
def vk {H E : Type*} [Group H] [Group E] {n t : ℕ} (m : qF H E n)
   (base : Fin t→H) (ord : Fin n→ℕ) (power : Fin n→H) (comm : qU n t→H) : Prop :=
 (∀i,m.x i^ord i=m.incl (power i)) ∧
 (∀i j,⁅m.x i,m.incl (base j)⁆=m.incl (comm (.inl (i,j)))) ∧
 (∀z : jw n,⁅m.x z.1,m.x (yy z)⁆=m.incl (comm (.inr z)))
lemma jL {H E J : Type*} [Group H] [Group E] [Group J]
   [Finite H] [Finite E] [Finite J] {n t : ℕ} (m : qF H E n) (m' : qF H J n)
   (base : Fin t→H) (hbase : Subgroup.closure (Set.range base)=⊤)
   (ord : Fin n→ℕ) (ho : ∀i,0 < ord i) (power : Fin n→H) (comm : qU n t→H)
   (he : vk m base ord power comm) (hj : vk m' base ord power comm)
   (ce : (∏i,ord i)*Nat.card H ≤ Nat.card E) (cj : (∏i,ord i)*Nat.card H ≤ Nat.card J) :
   Nonempty (E≃*J):=by
 let f:=m.incl.prod m'.incl
 let T:=f.range
 let x (i : Fin n):=(m.x i,m'.x i)
 have h4 : Subgroup.closure (Set.range (f ∘ base))=T:=by
   rw [Set.range_comp,←MonoidHom.map_closure,hbase,←f.range_eq_map]
 have h1 (i : Fin n) : x i∈Subgroup.normalizer T:=by
   let c:=(MulAut.conj (x i)).toMonoidHom
   have le : T.map c ≤ T:=by
     calc
       T.map c=Subgroup.closure (c '' Set.range (f ∘ base)):=by rw [←MonoidHom.map_closure,h4]
       _ ≤ T := ?_
     apply (Subgroup.closure_le _).mpr
     rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
     change x i*f (base j)*(x i)⁻¹∈T
     have eq : x i*f (base j)*(x i)⁻¹=⁅x i,f (base j)⁆*f (base j):=by rw [commutatorElement_def];group
     rw [eq]
     exact T.mul_mem ⟨comm (.inl (i,j)),Prod.ext (he.2.1 i j).symm (hj.2.1 i j).symm⟩ ⟨base j,rfl⟩
   exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge le
     (Subgroup.card_map_of_injective (MulAut.conj (x i)).injective).ge)
 have pw (i : Fin n) : x i^ord i∈T:=⟨power i,Prod.ext (he.1 i).symm (hj.1 i).symm⟩
 have h3 (z : jw n) : ⁅x z.1,x (yy z)⁆∈T :=
   ⟨comm (.inr z),Prod.ext (he.2.2 z).symm (hj.2.2 z).symm⟩
 have h2 (i j : Fin n) : ⁅x i,x j⁆∈T:=by
   rcases lt_trichotomy i j with h|rfl|h
   · rw [←commutatorElement_inv];exact T.inv_mem (h3 ⟨j,⟨i.val,h⟩⟩)
   · simpa using T.one_mem
   · exact h3 ⟨i,⟨j.val,h⟩⟩
 have h0:=(kk T x ord ho h1 pw h2).trans
   (MLL_ _ (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective))
 apply JD T x _ _ (h0.trans ce) (h0.trans cj)
 · change adjoin (f.range.map _) m.x=⊤
   rw [←MonoidHom.range_comp];exact m.generate
 · change adjoin (f.range.map _) m'.x=⊤
   rw [←MonoidHom.range_comp];exact m'.generate
lemma Kt (n t : ℕ) : Nat.card (qU n t)=n*t+n*(n-1)/2:=by
 rw [qU,Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_fin]
 congr 1
 rw [jw,Nat.card_sigma]
 simp only [Nat.card_fin]
 exact (Fin.sum_univ_eq_sum_range (fun i : ℕ=>i) n).trans (Finset.sum_range_id n)
end xj
end
section
namespace xj
open zi
lemma KS {H V : Type*} [Group H] [Group V] [Finite H] (π : H→*V) (v : V) :
   Nat.card {w : H // π w=v}≤Nat.card π.ker:=by
 classical
 by_cases h : Nonempty {w : H // π w=v}
 · let z:=h.some
   let T (w : {w : H // π w=v}) : π.ker:=⟨w.val*z.val⁻¹,by
     change π (_*_)=1;rw [map_mul,map_inv,w.property,z.property,mul_inv_cancel]⟩
   exact CI_ T (fun a b e=>SE_ (mul_right_cancel (CA_ (fun k : π.ker=>k.val) e)))
 · let _ : IsEmpty {w : H // π w=v}:=not_nonempty_iff.mp h
   simp
lemma vA {I H V : Type} [Group H] [Finite H] [Group V] {n t : ℕ}
   (E : I→Type) [∀i,Group (E i)] [∀i,Finite (E i)] (mark : ∀i,qF H (E i) n)
   (base : Fin t→H) (hbase : Subgroup.closure (Set.range base)=⊤)
   (ord : Fin n→ℕ) (ho : ∀i,0 < ord i) (π : H→*V) (pattern : qU n t→V)
   (w : I→Fin n→H) (c : I→qU n t→H) (hc : ∀i z,π (c i z)=pattern z)
   (fits : ∀i,vk (mark i) base ord (w i) (c i))
   (size : ∀i,(∏j,ord j)*Nat.card H ≤ Nat.card (E i))
   (sep : ∀i j,Nonempty (E i≃*E j)→i=j) :
   Nat.card I ≤ Nat.card H^n*Nat.card π.ker^(n*t+n*(n-1)/2):=by
 classical
 let C (z : qU n t):={v : H // π v=pattern z}
 let h2 (i : I) : (Fin n→H) × ((z : qU n t)→C z) :=
   (w i,fun z=>⟨c i z,hc i z⟩)
 have hi : Function.Injective h2:=by
   intro i j h
   have h0 : w i=w j:=CA_ Prod.fst h
   have h1 : c i=c j:=funext (fun z=>CA_ (fun a : (Fin n→H) × ((z : qU n t)→C z)=>(a.2 z).val) h)
   apply sep i j
   exact jL (mark i) (mark j) base hbase ord ho (w i) (c i) (fits i)
     (h0 ▸ h1 ▸ fits j) (size i) (size j)
 calc
   _ ≤ Nat.card ((Fin n→H) × ((z : qU n t)→C z)):=CI_ _ hi
   _=Nat.card H^n*∏ z,Nat.card (C z):=by rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_pi]
   _ ≤ Nat.card H^n*∏ _z : qU n t,Nat.card π.ker :=
     MLL_ _ (Finset.prod_le_prod' (fun z _=>KS π (pattern z)))
   _=_:=by simp only [Finset.prod_const,Finset.card_univ,←Nat.card_eq_fintype_card,Kt]
end xj
end
section
namespace xj
open zj (zy zl q7)
open ze.zc
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] (H : Subgroup G)
abbrev x1 (G : Type) [Group G]:=G ⧸ zq G
abbrev kd (G : Type) [Group G] : G→*x1 G:=QuotientGroup.mk' (zq G)
abbrev q8:=(H.map (kd G))
def jp : H→*q8 H:=((kd G).comp H.subtype).codRestrict _ (fun x=>⟨x.val,x.property,rfl⟩)
lemma Z0 : Function.Surjective (jp H):=by
 rintro ⟨_,x,hx,rfl⟩
 exact ⟨⟨x,hx⟩,rfl⟩
lemma w1 (hh : (commutator H).map H.subtype=commutator G) :
   (jp H).ker=zq H:=by
 apply Subgroup.map_injective H.subtype_injective
 rw [w0 H hh]
 ext x
 constructor
 · rintro ⟨y,hy,rfl⟩
   exact (QuotientGroup.eq_one_iff _).mp (CA_ (fun v:q8 H=>v.val) hy)
 · intro hx
   have h0 : zq G ≤ H:=(xx G).trans
     (hh ▸ (Subgroup.map_subtype_le _))
   refine ⟨⟨x,h0 hx⟩,?_,rfl⟩
   exact SE_ ((QuotientGroup.eq_one_iff _).mpr hx)
lemma Xk (hh : (commutator H).map H.subtype=commutator G) :
   (zy (q8 H)).map (q8 H).subtype=zy (x1 G):=by
 have h0 : (zy H).map (jp H)=zy (q8 H):=q7 _ (Z0 H) 1
 rw [←h0,Subgroup.map_map,
   show (q8 H).subtype.comp (jp H)=(kd G).comp H.subtype from rfl,←Subgroup.map_map]
 change ((commutator H).map H.subtype).map _=_
 rw [hh];exact q7 _ (QuotientGroup.mk'_surjective _) 1
noncomputable def jX (hh : (commutator H).map H.subtype=commutator G) :
   zy (q8 H)≃*zy (x1 G) :=
 ((zy (q8 H)).equivMapOfInjective (q8 H).subtype (q8 H).subtype_injective).trans
   (MulEquiv.subgroupCongr (Xk H hh))
lemma wJ : zy (q8 H) ≤ Subgroup.center (q8 H):=by
 intro x hx
 have le : (commutator (q8 H)).map (q8 H).subtype ≤ commutator (x1 G):=by
   rw [Subgroup.map_subtype_commutator];exact Subgroup.commutator_mono le_top le_top
 have h0 : (x:x1 G)∈zy (x1 G):=le ⟨x,hx,rfl⟩
 apply Subgroup.mem_center_iff.mpr
 intro y
 exact SE_ (Subgroup.mem_center_iff.mp ((vX G).1 h0) y.val)
lemma yN (hh : (commutator H).map H.subtype=commutator G) :
   ∀w:zy (q8 H),w*w=1:=by
 intro w
 apply (jX H hh).injective
 rw [map_mul,map_one]
 exact (vX G).2 _
lemma yi {m : ℕ} (hH : Nat.card H=2^m)
   (hh : (commutator H).map H.subtype=commutator G) : (jp H).ker ≤ frattini H:=by
 rw [w1 H hh,zA hH]
 exact (xx H).trans (zh.zn.qw H)
end xj
end
section
namespace xj
open zj ze.zc
open zk zk.q1
open scoped commutatorElement
variable {G J W : Type*} [Group G] [Group J] [CommGroup W]
lemma Qd (hc : zy J ≤ Subgroup.center J) (x y z : J) :
   zl (x*y) z=zl x z*zl y z:=by
 apply SE_
 change ⁅x*y,z⁆=⁅x,z⁆*⁅y,z⁆
 have a:=Subgroup.mem_center_iff.mp (hc (zl y z).property) x
 have b:=Subgroup.mem_center_iff.mp (hc (zl x z).property) ⁅y,z⁆
 change x*⁅y,z⁆=⁅y,z⁆*x at a
 change ⁅y,z⁆*⁅x,z⁆=⁅x,z⁆*⁅y,z⁆ at b
 rw [commutatorElement_mul_left_eq_conj_mul,a,mul_inv_cancel_right,b]
lemma Zk (hc : zy J ≤ Subgroup.center J) (x y z : J) :
   zl x (y*z)=zl x y*zl x z:=by
 apply SE_
 change ⁅x,y*z⁆=⁅x,y⁆*⁅x,z⁆
 have a:=Subgroup.mem_center_iff.mp (hc (zl x z).property) y
 change y*⁅x,z⁆=⁅x,z⁆*y at a
 rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅x,y⁆ y,mul_assoc ⁅x,y⁆,a,mul_inv_cancel_right]
def za3 (q : G→*J) (hc : zy J ≤ Subgroup.center J) (a : zy J→*W) :
   G→*(G→*W) where
 toFun x:={
   toFun y:=a (zl (q x) (q y))
   map_one' := by rw [q.map_one,show zl (q x) 1=1 from Subtype.ext (commutatorElement_one_right _),a.map_one]
   map_mul' y z:=by rw [q.map_mul,Zk hc,a.map_mul] }
 map_one' := by
   apply MonoidHom.ext;intro y
   change a (zl (q 1) (q y))=1
   rw [q.map_one,show zl 1 (q y)=1 from Subtype.ext (commutatorElement_one_left _),a.map_one]
 map_mul' x y:=by
   apply MonoidHom.ext;intro z
   change a (zl (q (x*y)) (q z))=a (zl (q x) (q z))*a (zl (q y) (q z))
   rw [q.map_mul,Qd hc,a.map_mul]
lemma wD {E K : Type*} [Group E] [Group K] (v : E→*K) (hb : ∀x:K,x*x=1) :
   zb E ≤ v.ker:=by
 apply (Subgroup.closure_le _).mpr
 rintro _ ⟨x,rfl⟩
 change v (x*x)=1
 rw [v.map_mul,hb]
lemma Xe {d b : ℕ} (p : G→*Multiplicative (zk.V d)) (sp : Function.Surjective p)
   (kp : p.ker=zb G) (q : G→*J) (sq : Function.Surjective q) (hc : zy J ≤ Subgroup.center J)
   (a : zy J≃*Multiplicative (zk.V b)) :
   ∃ β : jv d b,(∀x,β x x=0) ∧ zH.z3 β ⊤=⊤ ∧
     ∀x y,β (p x).toAdd (p y).toAdd=(a (zl (q x) (q y))).toAdd:=by
 let A:=za3 q hc a.toMonoidHom
 have h1 (w : Multiplicative (zk.V b)) : w*w=1:=by
   apply Multiplicative.toAdd.injective
   funext i
   exact (show ∀z:zk.K,z+z=0 by decide) _
 obtain ⟨B,hB⟩:=y1 p sp p sp A (kp ▸ wD A (fun v=>MonoidHom.ext fun _=>h1 _))
   (fun x=>kp ▸ wD (A x) h1)
 let B' : zk.V d→+zk.V d→+zk.V b:={
   toFun x:=(B (.ofAdd x)).toAdditive
   map_zero' := by rw [show Multiplicative.ofAdd (0:zk.V d)=1 from rfl,B.map_one];rfl
   map_add' x y:=by rw [show Multiplicative.ofAdd (x+y)=Multiplicative.ofAdd x*Multiplicative.ofAdd y from rfl,B.map_mul];rfl }
 let β : jv d b:=(((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B').toZModLinearMap 2)
 have h0 (x y : G) : β (p x).toAdd (p y).toAdd=(a (zl (q x) (q y))).toAdd :=
   CA_ Multiplicative.toAdd (hB x y)
 refine ⟨β,?_,?_,h0⟩
 · intro x
   obtain ⟨u,hu⟩:=sp (.ofAdd x)
   have e : (p u).toAdd=x:=CA_ Multiplicative.toAdd hu
   rw [←e,h0,show zl (q u) (q u)=1 from Subtype.ext (commutatorElement_self _),a.map_one]
   rfl
 · let L:=zH.z3 β ⊤
   let T : Subgroup (zy J):={
                                    carrier:={w | (a w).toAdd∈L}
                                    one_mem' := by change (a 1).toAdd∈L; rw [a.map_one]; exact L.zero_mem
                                    mul_mem' := fun {x y} hx hy=>by change (a (x*y)).toAdd∈L;rw [map_mul];exact L.add_mem hx hy
                                    inv_mem' := fun {x} hx=>by change (a x⁻¹).toAdd∈L;rw [map_inv];exact L.neg_mem hx }
   have h2 : commutator J ≤ T.map (zy J).subtype:=by
     rw [commutator_eq_closure,Subgroup.closure_le]
     rintro _ ⟨u,v,rfl⟩
     obtain ⟨x,rfl⟩:=sq u
     obtain ⟨y,rfl⟩:=sq v
     refine ⟨zl _ _,?_,rfl⟩
     change (a (zl (q x) (q y))).toAdd∈L
     rw [←h0]
     exact Submodule.subset_span ⟨(⟨_,Submodule.mem_top⟩,⟨_,Submodule.mem_top⟩),rfl⟩
   apply top_unique
   intro u _
   let w:=a.symm (.ofAdd u)
   obtain ⟨v,hv,e⟩:=h2 w.property
   have h : v=w:=SE_ e
   change (a v).toAdd∈L at hv
   rw [h,show a w=.ofAdd u from a.apply_symm_apply _] at hv
   exact hv
end xj
end
section
namespace xj
open zj (zy x2 zl)
open zk zk.q1
open zk.zH
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {d b : ℕ}
def jo {d : ℕ} (H : Subgroup (Multiplicative (V d))) : Submodule K (V d) where
 carrier:={x | Multiplicative.ofAdd x∈H}
 zero_mem' := H.one_mem
 add_mem' := H.mul_mem
 smul_mem' k x hx:=by
   rcases (show ∀k:K,k=0 ∨ k=1 by decide) k with rfl|rfl
   · rw [zero_smul];exact H.one_mem
   · rwa [one_smul]
lemma ZJ (hG : IsPGroup 2 G) (p : G→*Multiplicative (V d))
   (a : zy (G⧸zq G)≃*Multiplicative (V b)) (β : jv d b)
   (spec : ∀x y,β (p x).toAdd (p y).toAdd=(a (zl
     ((QuotientGroup.mk' (zq G)) x) ((QuotientGroup.mk' (zq G)) y))).toAdd)
   (H : Subgroup G) (S : Submodule K (V d)) (hS : z3 β S=⊤)
   (covers : ∀u:S,∃x:H,(p x.val).toAdd=u.val) :
   (commutator H).map H.subtype=commutator G:=by
 let q:=QuotientGroup.mk' (zq G)
 have sq:=QS_ (zq G)
 let D:=(commutator H).map H.subtype
 have hD : D ≤ commutator G:=by
   rw [show D=⁅H,H⁆ from Subgroup.map_subtype_commutator H]
   exact Subgroup.commutator_mono le_top le_top
 let z:=(D.map q).comap (zy (G⧸zq G)).subtype
 let W:=jo (z.map a.toMonoidHom)
 have h0 : z3 β S ≤ W:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨⟨u,v⟩,rfl⟩
   obtain ⟨x,ex⟩:=covers u
   obtain ⟨y,ey⟩:=covers v
   change β u.val v.val∈W
   rw [←ex,←ey,spec]
   refine ⟨zl (q x.val) (q y.val),?_,rfl⟩
   exact ⟨⁅x.val,y.val⁆,⟨(zl x y).val,(zl x y).property,rfl⟩,map_commutatorElement q _ _⟩
 rw [hS] at h0
 have h2 : (commutator G).map q ≤ D.map q:=by
   rintro _ ⟨u,hu,rfl⟩
   let w:=x2 q sq ⟨u,hu⟩
   have h1:=h0 (Submodule.mem_top : (a w).toAdd∈⊤)
   obtain ⟨v,hv,ev⟩:=h1
   change v.val∈D.map q at hv
   rw [a.injective ev] at hv
   exact hv
 apply Xc hG H
 have hh:=Subgroup.map_le_iff_le_comap.mp h2
 rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at hh
 exact hh
omit [Finite G] in
lemma KF (p : G→*Multiplicative (V d)) (sp : Function.Surjective p)
   (S : Submodule K (V d)) :
   ∃ (H : Subgroup G) (x : Fin (Module.finrank K S)→H),
     Subgroup.closure (Set.range x)=⊤ ∧ jo (H.map p)=S:=by
 classical
 let B:=Module.finBasis K S
 choose y hy using fun i=>sp (Multiplicative.ofAdd (B i).val)
 let H:=Subgroup.closure (Set.range y)
 let x (i) : H:=⟨y i,Subgroup.subset_closure ⟨i,rfl⟩⟩
 have hx : Subgroup.closure (Set.range x)=⊤ := by
   apply Subgroup.map_injective H.subtype_injective
   rw [MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,H.range_subtype]
   rfl
 refine ⟨H,x,hx,le_antisymm ?_ ?_⟩
 · let T:=S.toAddSubgroup.toSubgroup
   have le : H.map p ≤ T:=by
     rw [show H=Subgroup.closure (Set.range y) from rfl,MonoidHom.map_closure,Subgroup.closure_le]
     rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
     rw [hy]
     exact (B i).property
   exact le
 · have bc : Submodule.span K (Set.range (fun i=>(B i).val))=S:=by
     rw [show (fun i=>(B i).val)=S.subtype ∘ B from rfl,Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]
   rw [←bc]
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact ⟨y i,(x i).property,hy i⟩
end xj
end
section
namespace xj
open zj (zy)
open ze.zc (zb)
open zh.zn (qw)
open zk
variable {G : Type} [Group G] [Finite G] {m d b : ℕ}
lemma wV (hG : Nat.card G=2^m) (p : G→*Multiplicative (V d)) (sp : Function.Surjective p)
   (kp : p.ker=zb G) (der : Nat.card (zy (x1 G))=2^b) {t : ℕ}
   (tail : Nat.card (zq G)=2^t) : d+b+t ≤ m:=by
 have h3 : zq G ≤ p.ker:=kp ▸ (xx G).trans (qw G)
 let f:=QuotientGroup.lift (zq G) p h3
 have sf : Function.Surjective f:=by
   intro w
   obtain ⟨u,rfl⟩:=sp w
   exact ⟨(kd G) u,rfl⟩
 have h1 : zy (x1 G) ≤ f.ker:=Abelianization.commutator_subset_ker f
 have h2 : 2^b ≤ Nat.card f.ker:=der ▸ CI_ (Subgroup.inclusion h1) (Subgroup.inclusion_injective h1)
 have ix : f.ker.index=2^d:=by
   rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f sf,Subgroup.card_top]
   change Nat.card (Fin d→ZMod 2)=_
   rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
 have h0:=f.ker.index_mul_card
 rw [ix] at h0
 have ch : 2^d*2^b ≤ Nat.card (x1 G):=(MLL_ _ h2).trans_eq h0
 have eq:=(zq G).card_eq_card_quotient_mul_card_subgroup
 rw [hG,tail] at eq
 apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
 rw [pow_add,pow_add]
 exact (MLR_ _ ch).trans_eq eq.symm
lemma yd (H : Subgroup G) (hh : (commutator H).map H.subtype=commutator G) :
   Nat.card (jp H).ker=Nat.card (zq G):=by
 rw [w1 H hh,←w0 H hh,Subgroup.card_map_of_injective H.subtype_injective]
lemma WD {A B : Type*} [Group A] [Group B] (f : A→*B) (sf : Function.Surjective f) :
   Nat.card A=Nat.card B*Nat.card f.ker:=by
 rw [←f.ker.index_mul_card,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f sf,Subgroup.card_top]
end xj
end
section
namespace zh.zn
open zj
open scoped commutatorElement
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
noncomputable def xP (Q : Type) [Group Q]:=Module.finrank (ZMod 2) (Additive (qk Q))
lemma ku (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (hclass : zy Q ≤ Subgroup.center Q) :
   ∃ (Y : FG_) (j : ℕ) (f : Y →* Q) (g : FreeGroup (Fin d) →* Y),
     Function.Surjective f ∧ Function.Surjective g ∧ IsPGroup 2 Y ∧ zy Y ≤ Subgroup.center Y ∧
     f.ker ≤ Subgroup.center Y ∧ (∀x:f.ker,x*x=1) ∧ j ≤ xP Q ∧
     Nat.card (xM π)=Nat.card Y*2^j:=by
 let φ := xh π
 have hφ := Kc π hπ
 have hc:=v8 π hπ
 rw [hQ,←pow_add] at hc
 let _ : Finite (xM π):=Nat.finite_of_card_ne_zero (hc ▸ Nat.ne_of_gt (Nat.two_pow_pos _))
 have hp:=IsPGroup.of_card hc
 let N:=qY (xM π)
 have hN : N≤φ.ker:=by
   apply Subgroup.commutator_le.mpr
   intro w hw x _
   rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
   exact (Subgroup.mem_center_iff.mp (hclass (x2 φ hφ ⟨w,hw⟩).property) _).symm
 let Y:=xM π ⧸ N
 let h:=QuotientGroup.mk' N
 have sh:=QS_ N
 let f:=QuotientGroup.lift N φ hN
 have sf : Function.Surjective f:=fun z=>by obtain ⟨u,rfl⟩:=hφ z;exact ⟨h u,rfl⟩
 let g:=h.comp (QuotientGroup.mk' (z7 π))
 have sg:=sh.comp (QS_ _)
 have h3 : f.ker ≤ Subgroup.center Y:=by
   intro u hu
   obtain ⟨w,rfl⟩:=sh u
   have hw : w∈φ.ker:=hu
   apply Subgroup.mem_center_iff.mpr
   intro z
   obtain ⟨v,rfl⟩:=sh z
   exact (map_mul h _ _).symm.trans ((CA_ h (Subgroup.mem_center_iff.mp (j3 π hw) v)).trans (map_mul h _ _))
 have h2 (u : f.ker) : u*u=1:=by
   apply SE_
   obtain ⟨w,hw⟩:=sh u.val
   have hφw : w∈φ.ker:=by change f (h w)=1;rw [hw];exact u.property
   change u.val*u.val=1
   rw [←hw,←map_mul,show w*w=1 from congrArg Subtype.val (yH π ⟨w,hφw⟩),map_one]
 obtain ⟨j,hj⟩:=(hp.to_subgroup N).exists_card_eq
 have h1 (u : N) : u*u=1:=SE_ (CA_ (fun v : (xh π).ker=>v.val) (yH π ⟨u.val,hN u.property⟩))
 have h0:=wp φ hφ (j3 π) (hN.trans (j3 π)) h1 hj
 exact ⟨FiniteGrp.of Y,j,f,g,sf,sg,hp.to_quotient N,qD.yY _,h3,h2,h0,
   N.card_eq_card_quotient_mul_card_subgroup.trans (CA_ (Nat.card Y * ·) hj)⟩
lemma jr (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (hclass : zy Q ≤ Subgroup.center Q) {D : ℕ}
   (h : ∀ (Y : FG_) (f : Y →* Q) (g : FreeGroup (Fin d) →* Y),
     Function.Surjective f → Function.Surjective g → IsPGroup 2 Y → zy Y ≤ Subgroup.center Y →
     f.ker ≤ Subgroup.center Y → (∀x:f.ker,x*x=1) → Nat.card Y ≤ Nat.card Q*2^D) :
   j4 π ≤ D+xP Q:=by
 obtain ⟨Y,j,f,g,hf,hg,hp,hc,hk,hb,hj,h0⟩:=ku π hπ hQ hclass
 have a:=Nat.mul_le_mul (h Y f g hf hg hp hc hk hb) (PLR_ (by decide : 0 < 2) hj)
 rw [←h0,v8 π hπ,Nat.mul_assoc,←pow_add,Nat.mul_comm (2^(j4 π)),hQ,←pow_add,←pow_add] at a
 have n:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
 omega
end zh.zn
end
section
namespace zh.zn
open zj
variable {d t m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma km (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (hclass : zy Q ≤ Subgroup.center Q) :
   j4 π ≤ d*(d+1)/2+xP Q :=
 jr π hπ hQ hclass
   (fun _ f g hf hg _ hc _ hb=>xS f hf hb hc g hg)
lemma kM (π : FreeGroup (Fin d) →* Q) (hπ : Function.Surjective π)
   (hQ : Nat.card Q=2^m) (hclass : zy Q ≤ Subgroup.center Q) (j : ℕ) :
   (vd m j Q).ncard ≤ ∏ i ∈ Finset.range j,(2^(d*(d+1)/2+xP Q+i*d)-1):=by
 apply (kO π hπ hQ j).trans
 apply Finset.prod_le_prod'
 intro i _
 apply Nat.sub_le_sub_right
 exact PLR_ (by decide) (Nat.add_le_add_right (km π hπ hQ hclass) _)
end zh.zn
end
section
namespace xj
open zi
open scoped commutatorElement
lemma Xf {I W : Type} [Group W] [Finite W] {r b : ℕ}
   (E : I→Type) [∀i,Group (E i)] [∀i,Finite (E i)] (mark : ∀i,qF W (E i) r)
   (base : Fin b→W) (hbase : Subgroup.closure (Set.range base)=⊤)
   (central : ∀i,(mark i).incl.range ≤ Subgroup.center (E i))
   (ord : Fin r→ℕ) (ho : ∀i,0 < ord i) (pattern : jw r→W)
   (pows : ∀i j,∃v,(mark i).x j^ord j=(mark i).incl v)
   (comm : ∀i (z : jw r),⁅(mark i).x z.1,(mark i).x (yy z)⁆=(mark i).incl (pattern z))
   (size : ∀i,(∏j,ord j)*Nat.card W ≤ Nat.card (E i))
   (sep : ∀i j,Nonempty (E i≃*E j)→i=j) : Nat.card I ≤ Nat.card W^r:=by
 classical
 choose w hw using pows
 let c : qU r b→W:=Sum.elim (fun _=>1) pattern
 have h0 (i : I) : vk (mark i) base ord (w i) c:=by
   refine ⟨hw i,?_,comm i⟩
   intro j k
   have h:=(Subgroup.mem_center_iff.mp (central i (show (mark i).incl (base k)∈(mark i).incl.range from ⟨_,rfl⟩))) ((mark i).x j)
   change ⁅_,_⁆=(mark i).incl 1
   rw [map_one,commutatorElement_eq_one_iff_mul_comm]
   exact h
 have h:=vA E mark base hbase ord ho (MonoidHom.id W) c w (fun _=>c)
   (fun _ _=>rfl) h0 size sep
 simpa using h
end xj
end
section
namespace zk.q1
open zH
variable {d b : ℕ}
abbrev W4 (d : ℕ):=V d→ₗ[K] Module.Dual K (V d)
abbrev zbP (d : ℕ):=(i : Fin d) × Fin i.val
noncomputable def Yu (d : ℕ):=(Pi.basisFun K (Fin d)).dualBasis.equivFun
noncomputable def vb (A : W4 d) : Matrix (Fin d) (Fin d) K :=
 LinearMap.toMatrix' ((Yu d).toLinearMap.comp A)
lemma XG (A : W4 d) : (vb A).rank=Module.finrank K A.range:=by
 have e : (vb A).mulVecLin=(Yu d).toLinearMap.comp A:=by
   apply LinearMap.ext;intro x;exact LinearMap.toMatrix'_mulVec ((Yu d).toLinearMap.comp A) x
 rw [Matrix.rank,e,LinearMap.range_comp]
 exact ((Yu d).submoduleMap A.range).finrank_eq.symm
lemma Vp : Function.Injective (@vb d):=by
 intro x y e
 have eq:=LinearMap.toMatrix'.injective e
 exact LinearMap.ext (fun i=>(Yu d).injective (DFunLike.congr_fun eq i))
def zbf (A : W4 d) (i : zbP d):=A (qh i.1) (qh ⟨i.2.val,lt_trans i.2.isLt i.1.isLt⟩)
lemma zaB (A : W4 d) (alt : ∀x,A x x=0) (u v : V d) : A u v=A v u:=by
 have e:=alt (u+v)
 simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at e
 exact (show ∀x y:K,x+y=0→y=x by decide) _ _ e
lemma zbb (A B : W4 d) (ha : ∀x,A x x=0) (hb : ∀x,B x x=0) (eq : zbf A=zbf B) : A=B:=by
 apply (Pi.basisFun K (Fin d)).ext;intro i;rw [Pi.basisFun_apply]
 apply (Pi.basisFun K (Fin d)).ext;intro j;rw [Pi.basisFun_apply]
 change A (qh i) (qh j)=B (qh i) (qh j)
 rcases lt_trichotomy j i with h|rfl|h
 · exact CF_ eq ⟨i,⟨j.val,h⟩⟩
 · rw [ha,hb]
 · rw [zaB A ha,zaB B hb];exact congrFun eq ⟨j,⟨i.val,h⟩⟩
structure Wn (b p : ℕ) where
 low : Fin p→Module.Dual K (V b)
 high : Fin (b-p)→Module.Dual K (V b)
 sep : ∀x y:V b,(∀i,low i x=low i y)→(∀i,high i x=high i y)→x=y
lemma Yz {p : ℕ} (T : Submodule K (Module.Dual K (V b))) (hp : p ≤ Module.finrank K T) :
   ∃a : Wn b p,∀i,a.low i∈T:=by
 classical
 obtain ⟨i,hi⟩:=finrank_le_iff_exists_linearMap.mp (show Module.finrank K (V p) ≤ Module.finrank K T from (Module.finrank_fin_fun _).le.trans hp)
 let f:=T.subtype.comp i
 have h4 : Function.Injective f:=T.subtype_injective.comp hi
 let L:=f.range
 have h0 : Module.finrank K L=p:=(LinearMap.finrank_range_of_inj h4).trans (Module.finrank_fin_fun K)
 obtain ⟨H,hH⟩:=Submodule.exists_isCompl L
 have h1:=Submodule.finrank_add_eq_of_isCompl hH
 rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun,h0] at h1
 let A:=(Module.finBasis K L).reindex (finCongr h0)
 let B:=(Module.finBasis K H).reindex (finCongr (show Module.finrank K H=b-p by omega))
 refine ⟨⟨fun j=>(A j).val,fun j=>(B j).val,?_⟩,fun j=>?_⟩
 · intro x y lo hi
   let g:=Module.Dual.eval K (V b) x - Module.Dual.eval K (V b) y
   have h3 {U : Submodule K (Module.Dual K (V b))} {ι : Type} (C : Module.Basis ι K U)
       (hz : ∀j,(C j).val x=(C j).val y) : U ≤ g.ker:=by
     have zg : g.comp U.subtype=0:=C.ext (fun j=>sub_eq_zero.mpr (hz j))
     intro jj h
     exact (show g jj=0 from DFunLike.congr_fun zg (⟨jj,h⟩ : U))
   have h2 : L⊔H ≤ g.ker:=sup_le (h3 A lo) (h3 B hi)
   rw [hH.sup_eq_top] at h2
   funext j
   exact sub_eq_zero.mp (h2 (x:=LinearMap.proj j) Submodule.mem_top)
 · obtain ⟨x,h⟩:=(A j).property
   change (A j).val∈T
   rw [←h]
   exact (i x).property
end zk.q1
end
section
namespace zk.q1
open zH
lemma Jg {d b σ k : ℕ} (budget : b+1 < 2*k*k) :
   let p := σ-1-4*k
   Nat.card (zU d b σ) ≤
     2^(b*b+8*k*d*p+(b-p)*d.choose 2):=by
 classical
 let p := σ-1-4*k
 let X:=zU d b σ
 let L:={M : Matrix (Fin d) (Fin d) K // M.rank ≤ 4*k}
 let D:=Module.Dual K (V b)
 letI : Finite D:=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 by_cases zaA : Nonempty X
 swap
 · haveI : IsEmpty X:=not_nonempty_iff.mp zaA
   change Nat.card X ≤ _
   simp
 have h1 (x:X) : ∃ a : Wn b p,
     ∀j,(vb (push (a.low j) x.val)).rank ≤ 4*k:=by
   obtain ⟨T,hσ,low⟩:=xO x budget
   obtain ⟨a,h5⟩:=Yz T (show p ≤ Module.finrank K T by dsimp [p];omega)
   exact ⟨a,fun j=>by rw [XG];exact (low _ (h5 j)).le⟩
 choose a hlow using h1
 let C:=(Fin p→D) × (Fin (b-p)→D) × (Fin p→L) × (Fin (b-p)→zbP d→K)
 let h3 (x:X) : C :=
   ((a x).low,(a x).high,fun j=>⟨vb (push ((a x).low j) x.val),hlow x j⟩,
     fun j=>zbf (push ((a x).high j) x.val))
 have h0 : Function.Injective h3:=by
   intro x y h
   have l:=CA_ (fun c:C=>c.1) h
   have h' := CA_ (fun c:C=>c.2.1) h
   have ml:=CA_ (fun c:C=>c.2.2.1) h
   have mh:=CA_ (fun c:C=>c.2.2.2) h
   change (a x).low=(a y).low at l
   change (a x).high=(a y).high at h'
   apply SE_
   apply LinearMap.ext; intro u
   apply LinearMap.ext; intro v
   apply (a x).sep
   · intro j
     have E:=CA_ Subtype.val (CF_ ml j)
     change vb (push ((a x).low j) x.val)=vb (push ((a y).low j) y.val) at E
     rw [←l] at E
     exact DFunLike.congr_fun (DFunLike.congr_fun (Vp E) u) v
   · intro j
     have E:=CF_ mh j
     change zbf (push ((a x).high j) x.val)=zbf (push ((a y).high j) y.val) at E
     rw [←h'] at E
     have h6 (z:X) (w:V d) : push ((a x).high j) z.val w w=0:=by
       change (a x).high j (z.val w w)=0
       rw [z.property.1 w,map_zero]
     exact DFunLike.congr_fun (DFunLike.congr_fun (zbb _ _ (h6 x) (h6 y) E) u) v
 have h2:=CI_ h3 h0
 have h8 : Nat.card D=2^b:=by
   rw [Module.natCard_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,Module.finrank_fin_fun,Nat.card_zmod]
 have h7 : Nat.card (zbP d)=d.choose 2:=by
   rw [Nat.choose_two_right];exact ze.vw.xC d
 have h4 : Nat.card L ≤ 2^(8*k*d):=by
   convert vL d d (4*k) using 2 <;> ring
 have pb : p ≤ b:=by
   obtain ⟨x⟩:=zaA
   obtain ⟨T,h,_⟩:=xO x budget
   have hb:=Submodule.finrank_le T
   rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun] at hb
   dsimp [p];omega
 change Nat.card X ≤ _
 refine h2.trans ?_
 change Nat.card ((Fin p→D) × (Fin (b-p)→D) × (Fin p→L) × (Fin (b-p)→zbP d→K))≤_
 simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,h8,h7,Nat.card_zmod]
 refine (MLL_ _ (MLL_ _ (MLR_ _ (PLL_ h4 p)))).trans ?_
 simp only [←pow_mul,←pow_add]
 apply PLR_ (by decide : 0 < 2)
 have ep : b*p+b*(b-p)=b*b:=by rw [←Nat.mul_add,Nat.add_sub_of_le pb]
 nlinarith only [ep]
end zk.q1
end
namespace zk.q1
lemma Jv {d b σ m : ℕ} (hd : d ≤ m) (hb : b ≤ m) :
   Nat.card (zU d b σ) ≤
     2^((b-(σ-1))*d.choose 2+13*(m.sqrt+1)*m^2):=by
 classical
 by_cases hx : Nonempty (zU d b σ)
 swap
 · haveI : IsEmpty (zU d b σ):=not_nonempty_iff.mp hx
   simp
 let k:=m.sqrt+1
 let p := σ-1-4*k
 have hk : 1 ≤ k:=by dsimp [k];omega
 have h0 : b+1 < 2*k*k:=by
   have H : m < k*k:=Nat.lt_succ_sqrt m
   have h : 0 < k*k:=Nat.mul_pos hk hk
   nlinarith
 have pb : p ≤ b:=by
   obtain ⟨β⟩:=hx
   obtain ⟨T,h,_⟩:=xO β h0
   have hh:=Submodule.finrank_le T
   rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun] at hh
   dsimp [p];omega
 have h2:=Jg (d:=d) (σ:=σ) h0
 change Nat.card _ ≤ 2^(b*b+8*k*d*p+(b-p)*d.choose 2) at h2
 refine h2.trans (PLR_ (by decide) ?_)
 have D : d.choose 2 ≤ m*m:=by
   rw [Nat.choose_two_right]
   exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd ((Nat.sub_le ..).trans hd))
 have h4 : b-p≤(b-(σ-1))+4*k:=by dsimp [p];omega
 have h1:=(MLR_ (d.choose 2) h4).trans_eq (Nat.add_mul ..)
 have B : b*b ≤ k*(m*m):=(Nat.mul_le_mul hb hb).trans (Nat.le_mul_of_pos_left _ hk)
 have h5 : 8*k*d*p ≤ 8*k*(m*m):=by
   rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (pb.trans hb))
 have h3:=MLL_ (4*k) D
 change b*b+8*k*d*p+(b-p)*d.choose 2 ≤ (b-(σ-1))*d.choose 2+13*k*m^2
 nlinarith only [B,h5,h3,h1]
end zk.q1

section
namespace zi
open CategoryTheory ze.zc
open scoped commutatorElement
noncomputable def WS {t : ℕ} (v : ko t) : List (Fin t) :=
 (Ql t v).choose
lemma ZN {t : ℕ} (v : ko t) : K4 bit (WS v)=v :=
 (Ql t v).choose_spec
end zi
end
section
namespace zk.yP
universe u
variable {J : Type u} [Fintype J] [LinearOrder J]
def W3 (w : J→K) (i : J) : Prop:=w i≠0 ∧ ∀j,i < j→w j=0
noncomputable def VX (F : Submodule K (J→K)) : Finset J:=by
 classical exact Finset.univ.filter (fun i=>∃w:F,W3 w.val i)
lemma Qj (F : Submodule K (J→K)) (i : J) : i∈VX F ↔ ∃w:F,W3 w.val i:=by
 classical simp [VX]
lemma VU (F : Submodule K (J→K)) : (VX F).card=Module.finrank K F:=by
 classical
 let L := ↥(VX F)
 have h1 (i : L) : ∃v:F,W3 v.val i.val:=(Qj F i.val).mp i.property
 choose w hw using h1
 have h4 : LinearIndependent K w:=by
   rw [linearIndependent_iff']
   intro s c zero i hi
   by_contra hn
   let p:=s.filter (fun j=>c j≠0)
   have h2 : p.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
   let k:=p.max' h2
   have hk:=Finset.mem_filter.mp (show k∈p from p.max'_mem h2)
   have z : (∑j∈s,c j*(w j).val k.val)=0:=by
     have h:=CA_ (fun v:F=>v.val k.val) zero
     simpa only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply] using h
   rw [Finset.sum_eq_single k] at z
   · exact (mul_ne_zero hk.2 (hw k).1) z
   · intro j hj ne
     by_cases cj : c j=0
     · simp [cj]
     have lt : j < k:=lt_of_le_of_ne (p.le_max' j (Finset.mem_filter.mpr ⟨hj,cj⟩)) ne
     rw [(hw j).2 k.val lt,mul_zero]
   · exact fun h=>False.elim (h hk.1)
 have le:=h4.fintype_card_le_finrank
 have ge : Module.finrank K F ≤ Fintype.card L:=by
   let qP : F→ₗ[K] (L→K):={toFun:=fun w i=>w.val i.val,map_add' _ _:=rfl,map_smul' _ _:=rfl}
   have h3 : Function.Injective qP:=by
     apply LinearMap.ker_eq_bot.mp
     apply le_bot_iff.mp
     intro w hz
     change w=0
     by_contra nz
     have n : ∃i,w.val i≠0:=by
       by_contra! h
       exact nz (SE_ (funext h))
     let h0:=Finset.univ.filter (fun i=>w.val i≠0)
     have hn : h0.Nonempty:=n.imp (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
     let i:=h0.max' hn
     have hi:=(Finset.mem_filter.mp (show i∈h0 from h0.max'_mem hn)).2
     have im : i∈VX F:=(Qj F i).mpr ⟨w,hi,fun j hj=>by
       by_contra hyp
       exact hj.not_ge (h0.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hyp⟩))⟩
     exact hi (CF_ (show qP w=0 from hz) ⟨i,im⟩)
   exact (LinearMap.finrank_le_finrank_of_injective h3).trans_eq (Module.finrank_fintype_fun_eq_card K)
 simpa only [L,Fintype.card_coe] using le_antisymm le ge
lemma WQ {P Q : Type*} [DecidableEq Q] (f : P→Finset Q)
   (overlap : ∀i j,i≠j→((f i)∩(f j)).card ≤ 1) (s : Finset P) :
   (∑i∈s,(f i).card)≤(s.biUnion f).card+s.card.choose 2:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | @insert i s hi ih =>
   have e:=Finset.card_union_add_card_inter (f i) (s.biUnion f)
   have h0 : ((f i)∩s.biUnion f).card ≤ s.card:=by
     rw [Finset.inter_biUnion]
     exact (Finset.card_biUnion_le_card_mul _ _ 1 (fun j hj=>overlap i j (fun h=>hi (h ▸ hj)))).trans_eq (Nat.mul_one _)
   simp only [Finset.sum_insert hi,Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Nat.choose_succ_succ,Nat.choose_one_right]
   change (f i).card+(∑j∈s,(f j).card)≤(f i∪s.biUnion f).card+(s.card+s.card.choose 2)
   omega
end zk.yP
end
section
namespace zk.yP
noncomputable section
variable {d n : ℕ}
noncomputable def jR (s : Multiset (Fin d)) :=
 (MonomialOrder.lex (σ:=Fin d)).toSyn (Multiset.toFinsupp s)
noncomputable def Yh (n : ℕ) : LinearOrder (Sym (Fin d) n) :=
 LinearOrder.lift' (fun s=>jR s.val) (fun x y eq=>SE_ (Multiset.toFinsupp.injective ((MonomialOrder.lex (σ:=Fin d)).toSyn.injective eq)))
local instance {n : ℕ} : LinearOrder (Sym (Fin d) n):=Yh n
lemma Wp (i : Fin d) (s t : Sym (Fin d) n) :
   Sym.cons i s < Sym.cons i t ↔ s < t:=by
 change jR (i ::ₘ s.val) < jR (i ::ₘ t.val) ↔ jR s.val < jR t.val
 simp only [jR,←Multiset.singleton_add,map_add,add_lt_add_iff_left]
def Vz (s : Sym (Fin d) n) : Finset (Sym (Fin d) (n+1)) :=
 Finset.univ.image (fun i=>Sym.cons i s)
lemma X5 {s t : Sym (Fin d) n} (h : s≠t) : ((Vz s)∩Vz t).card ≤ 1:=by
 rw [Finset.card_le_one]
 intro x hx y hy
 obtain ⟨h2,h1⟩:=Finset.mem_inter.mp hx
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h2
 obtain ⟨j,_,e⟩:=Finset.mem_image.mp h1
 obtain ⟨h3,h0⟩:=Finset.mem_inter.mp hy
 obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp h3
 obtain ⟨v,_,f⟩:=Finset.mem_image.mp h0
 have ij : i≠j:=fun he=>h ((Sym.cons_inj_right i s t).mp (he ▸ e.symm))
 have eq (p q : Fin d) (e : Sym.cons p s=Sym.cons q t) : ({p} : Multiset (Fin d))+s.val={q}+t.val:=by
   rw [Multiset.singleton_add,Multiset.singleton_add];exact congrArg (fun z : Sym (Fin d) (n+1)=>z.val) e
 have h5 := eq _ _ e.symm
 have h4 := eq _ _ f.symm
 have h6 : ({i}:Multiset (Fin d))+{v}={j}+{u}:=by
   apply add_right_cancel (b:=s.val)
   calc ({i}+{v})+s.val={v}+({i}+s.val):=by ac_rfl
        _={v}+({j}+t.val):=by rw [h5]
        _={j}+({v}+t.val):=by ac_rfl
        _={j}+({u}+s.val):=by rw [←h4]
        _=({j}+{u})+s.val:=by ac_rfl
 have hi : i∈({j}+{u}:Multiset (Fin d)):=h6 ▸ (show i∈({i}+{v}:Multiset (Fin d)) by simp)
 have iu : i=u:=by simpa [ij] using hi
 rw [iu]
end
end zk.yP
end
section
namespace zk.yP
noncomputable section
variable {d n : ℕ}
def xw (s : xT (Fin d) n) : Sym (Fin d) n:=⟨s.val.val,s.property⟩
lemma wd : Function.Injective (@xw d n):=fun x y eq=>SE_ (Finset.val_inj.mp (CA_ Subtype.val eq))
local instance {n : ℕ} : LinearOrder (Sym (Fin d) n):=Yh n
local instance {n : ℕ} : LinearOrder (xT (Fin d) n):=LinearOrder.lift' xw wd
def j0 (s : xT (Fin d) 2) (i : Fin d) (hi : i∉s.val) : xT (Fin d) 3 :=
 ⟨insert i s.val,by rw [Finset.card_insert_of_notMem hi,s.property]⟩
lemma vT (s : xT (Fin d) 2) (i : Fin d) (hi : i∉s.val) :
 xw (j0 s i hi)=Sym.cons i (xw s):=SE_ (Finset.insert_val_of_notMem hi)
lemma JK {w : xT (Fin d) 2→K} {s : xT (Fin d) 2} (hs : W3 w s) (i : Fin d) (hi : i∉s.val) :
   W3 (zV i w) (j0 s i hi):=by
 refine ⟨fun eq=>hs.1 ((qB i w s hi).symm.trans eq),?_⟩
 intro t ht
 by_cases h : i∈t.val
 · let u : xT (Fin d) 2:=⟨t.val.erase i,by rw [Finset.card_erase_of_mem h,t.property]⟩
   have h0 : i∉u.val:=by simp [u]
   have eq : j0 u i h0=t:=SE_ (Finset.insert_erase h)
   change xw (j0 s i hi) < xw t at ht
   rw [←eq,vT,vT] at ht
   have hu : xw s < xw u:=(Wp i _ _).mp ht
   exact ((CA_ ((zV i) w) eq.symm).trans (qB _ _ _ h0)).trans (hs.2 _ hu)
 · exact vH i w t h
def je (s : xT (Fin d) 2) : Finset (xT (Fin d) 3) :=
 Finset.univ.image (fun i : {i // i∉s.val}=>j0 s i.val i.property)
lemma Jy (s : xT (Fin d) 2) : (je s).card=d-2:=by
 have h0 : Function.Injective (fun i : {i // i∉s.val}=>j0 s i.val i.property):=by
   intro i j eq
   have im:=CA_ xw eq
   rw [vT,vT] at im
   exact SE_ ((Sym.cons_inj_left ..).mp im)
 rw [je,Finset.card_image_of_injective _ h0,Finset.card_univ,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,s.property]
lemma X1 {s t : xT (Fin d) 2} (hne : s≠t) :
   ((je s)∩je t).card ≤ 1:=by
 have h0 (s : xT (Fin d) 2) (x : xT (Fin d) 3) (h : x∈je s) : xw x∈Vz (xw s):=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
   exact Finset.mem_image.mpr ⟨i.val,Finset.mem_univ _,(vT ..).symm⟩
 apply Finset.card_le_one.mpr
 intro x hx y hy
 apply wd
 have h:=Finset.card_le_one.mp (X5 (fun eq=>hne (wd eq)))
 exact h _ (Finset.mem_inter.mpr ⟨h0 _ _ (Finset.mem_inter.mp hx).1,h0 _ _ (Finset.mem_inter.mp hx).2⟩)
   _ (Finset.mem_inter.mpr ⟨h0 _ _ (Finset.mem_inter.mp hy).1,h0 _ _ (Finset.mem_inter.mp hy).2⟩)
lemma Ze (d : ℕ) (F : Submodule K (xT (Fin d) 2 → K)) (W : Submodule K (xT (Fin d) 3 → K))
   (hs : ∀i,F.map (zV i) ≤ W) :
   (d-2)*Module.finrank K F ≤ Module.finrank K W+(Module.finrank K F).choose 2:=by
 classical
 have h0 : (VX F).biUnion je⊆VX W:=by
   intro x hx
   obtain ⟨s,h,hx⟩:=Finset.mem_biUnion.mp hx
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨w,hw⟩:=(Qj F s).mp h
   exact (Qj W _).mpr ⟨⟨_,hs i.val ⟨w.val,w.property,rfl⟩⟩,JK hw i.val i.property⟩
 have h:=WQ je (fun _ _ n=>X1 n) (VX F)
 simp only [Jy,Finset.sum_const,smul_eq_mul,VU] at h
 rw [Nat.mul_comm]
 exact h.trans (Nat.add_le_add_right ((Finset.card_le_card h0).trans_eq (VU W)) _)
end
end zk.yP
end
namespace zk.yP
noncomputable def vz {d : ℕ} (F : Submodule K (xT (Fin d) 2→K)) :
   (Fin d→F)→ₗ[K] (xT (Fin d) 3→K) :=
 ∑i : Fin d,((zV i).comp F.subtype).comp (LinearMap.proj i)
lemma ZY {d : ℕ} (F : Submodule K (xT (Fin d) 2→K)) (c : Fin d→F) (s : xT (Fin d) 3) :
   vz F c s=∑i : Fin d,zV i (c i).val s:=by
 simp only [vz,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,Finset.sum_apply]
end zk.yP

section
namespace xj
open zk zk.yP
open zf.zx (jB Vu kX)
variable {d b : ℕ}
lemma ky (P : Submodule K (xT (Fin d) 2→K)) {v : ℕ}
   (hv : v ≤ Module.finrank K P) :
   Module.finrank K (LinearMap.ker (vz P))+(d-2)*v ≤ d*Module.finrank K P+v.choose 2:=by
 classical
 obtain ⟨h,h2⟩:=finrank_le_iff_exists_linearMap.mp
   (show Module.finrank K (V v) ≤ Module.finrank K P from (Module.finrank_fin_fun _).le.trans hv)
 let f:=P.subtype.comp h
 have fi : Function.Injective f:=P.subtype_injective.comp h2
 let U:=f.range
 have h0 : Module.finrank K U=v :=
   (LinearMap.finrank_range_of_inj fi).trans (Module.finrank_fin_fun K)
 let W:=LinearMap.range (vz P)
 have h1 (i : Fin d) : U.map (zV i) ≤ W:=by
   rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
   refine ⟨Pi.single i (h x),?_⟩
   funext z
   rw [ZY,Fintype.sum_eq_single i]
   · simp [f]
   · intro j hj;rw [Pi.single_eq_of_ne hj];simp
 have sh:=Ze d U W h1
 rw [h0] at sh
 have rn:=LinearMap.finrank_range_add_finrank_ker (vz P)
 rw [Module.finrank_pi_fintype] at rn
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rn
 change Module.finrank K W+_=d*_ at rn
 omega
lemma KD (P : Submodule K (xT (Fin d) 2→K)) (c : Fin d→P) (z : xT (Fin d) 3)
   (t : Vu z) :
   vz P c z=(c t.i).val (jB t.j t.k t.hjk)+(c t.j).val (jB t.i t.k t.hik)+(c t.k).val (jB t.i t.j t.hij):=by
 classical
 have X3 (i j k : Fin d) (ne : j≠k) (hi : i≠j) (hk : i≠k) (eq : z.val=insert i (jB j k ne).val) :
     zV i (c i).val z=(c i).val (jB j k ne):=by
   have h0 : i∉(jB j k ne).val:=by simp [jB,hi,hk]
   exact (CA_ ((zV i) (c i).val) (show z=⟨insert i (jB j k ne).val,_⟩ from SE_ eq)).trans (qB _ _ _ h0)
 have hi:=X3 _ _ _ t.hjk t.hij t.hik t.support
 have hj:=X3 _ _ _ t.hik t.hij.symm t.hjk (t.support.trans (Finset.insert_comm ..))
 have hk:=X3 _ _ _ t.hij t.hik.symm t.hjk.symm (by rw [t.support];ext;simp [jB];tauto)
 rw [ZY,←Finset.sum_subset (Finset.subset_univ z.val) (fun i _ h=>vH _ _ _ h)]
 change (∑i∈z.val,zV i (c i).val z)=_
 conv_lhs=>arg 1;rw [t.support]
 simp [hi,hj,hk,t.hij,t.hik,t.hjk,add_assoc]
end xj
end
section
namespace xj
open zk zk.yP zf zf.zx zj
open zh.zn (xP)
open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q] {r : ℕ}
noncomputable def k8 (z : xT (Fin r) 2) :
   {v : Fin r × Fin r // v.1≠v.2 ∧ z.val={v.1,v.2}} :=
 Classical.choice (by
                      obtain ⟨i,j,hn,he⟩:=Finset.card_eq_two.mp z.property
                      exact ⟨⟨(i,j),hn,he⟩⟩)
noncomputable def xF (x : Fin r→Q) (z : xT (Fin r) 2) : zy Q :=
 zl (x (k8 z).val.1) (x (k8 z).val.2)
lemma kQ (x : Fin r→Q) (hb : ∀w:zy Q,w*w=1) (i j : Fin r) (ne : i≠j) :
   xF x (jB i j ne)=zl (x i) (x j):=by
 let z:=jB i j ne
 let u:=(k8 z).val.1
 let v:=(k8 z).val.2
 have he : ({i,j}:Finset (Fin r))={u,v}:=(k8 z).property.2
 have hs : ({i,j}:Set (Fin r))={u,v}:=by simpa using congrArg (fun s:Finset (Fin r)=>(s:Set (Fin r))) he
 change zl (x u) (x v)=zl (x i) (x j)
 obtain ⟨hu,hv⟩|⟨hu,hv⟩:=Set.pair_eq_pair_iff.mp hs
 · rw [←hu,←hv]
 · rw [←hu,←hv]
   let w:=zl (x i) (x j)
   have h0 : w⁻¹=w:=inv_eq_of_mul_eq_one_left (hb w)
   exact (show zl (x j) (x i)=w⁻¹ from SE_ (commutatorElement_inv ..).symm).trans h0
lemma Ya (x : Fin r→Q) (hx : Subgroup.closure (Set.range x)=⊤)
   (hc : zy Q ≤ Subgroup.center Q) (hb : ∀w:zy Q,w*w=1) :
   Subgroup.closure (Set.range (xF x))=⊤ := by
 let C:=Subgroup.closure (Set.range (fun z=>(xF x z).val))
 have h1 : C ≤ Subgroup.center Q:=by
   apply (Subgroup.closure_le _).mpr
   rintro _ ⟨z,rfl⟩;exact hc (xF x z).property
 letI : C.Normal:=⟨fun a ha b=>by rw [Subgroup.mem_center_iff.mp (h1 ha) b,mul_inv_cancel_right];exact ha⟩
 let f:=QuotientGroup.mk' C
 have h2 : Subgroup.closure (Set.range (f ∘ x))=⊤ := by
   rw [Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective _)]
 have comm : IsMulCommutative (Subgroup.closure (Set.range (f ∘ x))):=by
   apply Subgroup.isMulCommutative_closure
   rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
   rcases eq_or_ne i j with rfl|hne
   · rfl
   · apply commutatorElement_eq_one_iff_mul_comm.mp
     change ⁅f (x i),f (x j)⁆=1
     rw [←map_commutatorElement]
     exact (QuotientGroup.eq_one_iff _).mpr
       (Subgroup.subset_closure ⟨jB i j hne,CA_ Subtype.val (kQ x hb i j hne)⟩)
 rw [h2] at comm
 have h0 : zy Q ≤ C:=by
   apply Subgroup.commutator_le.mpr
   intro a _ b _
   apply (QuotientGroup.eq_one_iff _).mp
   change f ⁅a,b⁆=1
   rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
   exact CA_ Subtype.val (comm.is_comm.comm (⟨f a,trivial⟩:(⊤:Subgroup (Q⧸C))) ⟨f b,trivial⟩)
 apply Subgroup.map_injective (zy Q).subtype_injective
 rw [MonoidHom.map_closure,←Set.range_comp,←MonoidHom.range_eq_map,Subgroup.range_subtype]
 exact le_antisymm (by apply (Subgroup.closure_le _).mpr;rintro _ ⟨z,rfl⟩;exact (xF x z).property) h0
noncomputable def Ke (x : Fin r→Q) : zt (zy Q)→ₗ[K] QP r where
 toFun a z:=a.val (xF x z)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def zbY {A : Type} [Group A] (a : zt A) : A→*zX where
 toFun v := .ofAdd (a.val v)
 map_mul' u v:=CA_ Multiplicative.ofAdd (a.property u v)
 map_one' := by change a.val 1=0;simpa using a.property 1 1
lemma zaq (x : Fin r→Q) (hx : Subgroup.closure (Set.range x)=⊤)
   (hc : zy Q ≤ Subgroup.center Q) (hb : ∀w:zy Q,w*w=1) :
   Function.Injective (Ke x):=by
 intro a b he
 have h0 : zbY a=zbY b:=MonoidHom.eq_of_eqOn_dense (Ya x hx hc hb) (by
   rintro _ ⟨z,rfl⟩;exact CA_ Multiplicative.ofAdd (CF_ he z))
 exact SE_ (funext fun y=>CA_ (fun f : zy Q→*zX=>(f y).toAdd) h0)
def zaT (a : qk Q) (v : Q) : zt (zy Q) :=
 ⟨fun w=>(a.val w v).toAdd,fun w u=>CA_ (fun f : Q→*zX=>(f v).toAdd) (a.val.map_mul w u)⟩
noncomputable def rows (x : Fin r→Q) (a : qk Q) : Fin r→(Ke x).range :=
 fun i=>⟨Ke x (zaT a (x i)),⟨_,rfl⟩⟩
lemma Yn (x : Fin r→Q) (hb : ∀w:zy Q,w*w=1) (a : qk Q) :
   rows x a∈(vz (Ke x).range).ker:=by
 funext z
 let t:=kX z
 rw [KD _ _ _ t]
 change (a.val (xF x _) (x t.i)).toAdd+(a.val (xF x _) (x t.j)).toAdd+
   (a.val (xF x _) (x t.k)).toAdd=0
 rw [kQ x hb,kQ x hb,kQ x hb]
 exact (show ∀u v w : zX,u=v*w⁻¹→u.toAdd+v.toAdd+w.toAdd=0 by decide) _ _ _ (a.property ..)
lemma zbv (x : Fin r→Q) (hx : Subgroup.closure (Set.range x)=⊤)
   (hc : zy Q ≤ Subgroup.center Q) (hb : ∀w:zy Q,w*w=1) : Function.Injective (rows x):=by
 intro a b he
 apply SE_
 apply MonoidHom.ext
 intro w
 apply MonoidHom.eq_of_eqOn_dense hx
 rintro _ ⟨i,rfl⟩
 have h:=zaq x hx hc hb (CA_ Subtype.val (CF_ he i))
 exact CA_ (fun f : zt (zy Q)=>Multiplicative.ofAdd (f.val w)) h
lemma wO {b : ℕ} (x : Fin r→Q) (hx : Subgroup.closure (Set.range x)=⊤)
   (hc : zy Q ≤ Subgroup.center Q) (hb : ∀w:zy Q,w*w=1)
   (hw : Nat.card (zy Q)=2^b) (hr : r-1 ≤ b) :
   xP Q+(r-1).choose 2 ≤ r*b:=by
 obtain ⟨e⟩:=ze.zc.zC hb hw
 let P:=(Ke x).range
 have hP : Module.finrank K P=b :=
   (LinearMap.finrank_range_of_inj (zaq x hx hc hb)).trans
     ((ZK e).finrank_eq.symm.trans (qR b))
 let h1 (a : qk Q) : (vz P).ker:=⟨rows x a,Yn x hb a⟩
 have he : Function.Injective h1:=fun a b eq=>zbv x hx hc hb (CA_ Subtype.val eq)
 have h0:=CI_ h1 he
 change Nat.card (Additive (qk Q)) ≤ Nat.card (vz P).ker at h0
 rw [Module.natCard_eq_pow_finrank (K:=K) (V:=Additive (qk Q)),
   Module.natCard_eq_pow_finrank (K:=K) (V:=(vz P).ker),Nat.card_zmod] at h0
 have h3 : xP Q ≤ Module.finrank K (vz P).ker:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h0
 have sh:=ky P (v:=r-1) (hP ▸ hr)
 rw [hP] at sh
 have h2 : 2*((r-1).choose 2)=(r-2)*(r-1):=by
   rcases r with _|(_|r)
   · decide
   · decide
   · change 2*(r+1).choose 2=r*(r+1)
     simpa only [Nat.choose_one_right,Nat.mul_comm] using (Nat.add_one_mul_choose_eq r 1).symm
 omega
end xj
end
section
namespace xj
open zi zk zk.q1
open zj (zy)
open zh.zn
open scoped commutatorElement
abbrev W (b : ℕ):=Multiplicative (V b)
structure ji (m d σ : ℕ) where
 r : ℕ
 n : ℕ
 h : ℕ
 t : ℕ
 r_le : r≤σ
 n_le : n+σ ≤ d
 ht_le : h+t ≤ m
 Qm : Fin r→Fin (2^m)
 wW : Fin n→Fin (2^m)
 WC : Fin r→V d
 zaw : Fin σ→V d
 WG : Fin n→V d
def VV {m d b σ} (S : ji m d σ) (β : jv d b) (z : jw S.r) : W b :=
 .ofAdd (β (S.WC z.1) (S.WC (yy z)))
def yX {m d b σ} (S : ji m d σ) (β : jv d b) : qU S.n σ→W b :=
 Sum.elim (fun p=>.ofAdd (β (S.WG p.1) (S.zaw p.2)))
   (fun z=>.ofAdd (β (S.WG z.1) (S.WG (yy z))))
structure xX {m d b σ} (S : ji m d σ) (β : jv d b) (E : FG_) where
 Q : FG_
 H : FG_
 root : qF (W b) Q S.r
 central : root.incl.range ≤ Subgroup.center Q
 Y5 : ∀i,∃v,root.x i^((S.Qm i).val+1)=root.incl v
 zaH : ∀z:jw S.r,⁅root.x z.1,root.x (yy z)⁆=root.incl (VV S β z)
 rootSize : (∏i,((S.Qm i).val+1))*Nat.card (W b) ≤ Nat.card Q
 qsize : Nat.card Q=2^S.h
 hsize : Nat.card H=2^(S.h+S.t)
 π : H→*Q
 onto : Function.Surjective π
 Yy : π.ker ≤ frattini H
 Wr : Nat.card π.ker ≤ 2^S.t
 base : Fin σ→H
 gen : Subgroup.closure (Set.range base)=⊤
 classTwo : zy Q ≤ Subgroup.center Q
 elementary : ∀w:zy Q,w*w=1
 zak : Nat.card (zy Q)=2^b
 ext : qF H E S.n
 powers : Fin S.n→H
 K9 : qU S.n σ→H
 patterns : ∀z,π (K9 z)=root.incl (yX S β z)
 fits : vk ext base (fun i=>(S.wW i).val+1) powers K9
 size : (∏i,((S.wW i).val+1))*Nat.card H ≤ Nat.card E
 tail : S.t ≤ m-d-b
end xj
end
section
namespace xj
open zk zk.q1 zk.zH
open zj (zy zl)
open ze.zc (zb zC)
structure JQ (G : Type) [Group G] [Finite G] (d b σ : ℕ) where
 p : G→*W d
 onto : Function.Surjective p
 ker : p.ker=zb G
 a : zy (x1 G)≃*W b
 β : zU d b σ
 compatible : ∀x y,β.val (p x).toAdd (p y).toAdd=(a (zl (kd G x) (kd G y))).toAdd
 H : Subgroup G
 x : Fin σ→H
 generates : Subgroup.closure (Set.range x)=⊤
 derived : (commutator H).map H.subtype=commutator G
 zbR : Module.finrank K (jo (H.map p))=σ
lemma YC {G : Type} [Group G] [Finite G] {d m : ℕ} (size : Nat.card G=2^m)
   (rank : Nat.card (G⧸zb G)=2^d) : ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ Nonempty (JQ G d b σ):=by
 classical
 have pg:=IsPGroup.of_card size
 let π := QuotientGroup.mk' (zb G)
 have sq (v : G⧸zb G) : v*v=1:=by
   obtain ⟨w,rfl⟩:=QS_ (zb G) v
   rw [←map_mul];exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨w,rfl⟩)
 obtain ⟨i⟩:=zC sq rank
 let p:=i.toMonoidHom.comp π
 have sp:=i.surjective.comp (QS_ (zb G))
 have kp : p.ker=zb G:=by
   ext x
   change i (π x)=1 ↔ x∈_
   rw [←i.map_one,i.injective.eq_iff];exact QuotientGroup.eq_one_iff _
 obtain ⟨b,hb⟩:=((pg.to_quotient (zq G)).to_subgroup (zy (x1 G))).exists_card_eq
 obtain ⟨a⟩:=zC (vX G).2 hb
 obtain ⟨β,h5,h1,h3⟩:=Xe p sp kp (kd G) (QS_ _)
   (vX G).1 a
 let h4 (s : ℕ) := ∃S : Submodule K (V d),z3 β S=⊤ ∧Module.finrank K S=s
 have ex : ∃s,h4 s:=⟨_,⊤,h1,rfl⟩
 let σ := Nat.find ex
 obtain ⟨S,hS,hσ⟩:=Nat.find_spec ex
 have h0 (T : Submodule K (V d)) (hT : z3 β T=⊤) : σ ≤ Module.finrank K T :=
   Nat.find_min' ex ⟨T,hT,rfl⟩
 obtain ⟨H,x,hx,hs⟩:=KF p sp S
 have h7 (u : S) : ∃x:H,(p x.val).toAdd=u.val:=by
   obtain ⟨w,hw,eq⟩:=(show u.val∈jo (H.map p) from hs ▸ u.property)
   exact ⟨⟨w,hw⟩,CA_ Multiplicative.toAdd eq⟩
 have hh:=ZJ pg p a β h3 H S hS h7
 have sd:=h0 ⊤ h1
 rw [finrank_top,Module.finrank_fin_fun] at sd
 obtain ⟨T,hT,h2⟩:=x4 β h5 h1
 have ss:=(h0 T hT).trans h2
 rw [Module.finrank_fin_fun] at ss
 obtain ⟨t,ht⟩:=(pg.to_subgroup (zq G)).exists_card_eq
 have h6:=wV size p sp kp hb ht
 refine ⟨b,σ,by omega,sd,by omega,⟨?_,?_,?_,?_,?_,?_,H,?_,?_,hh,?_⟩⟩
 · exact p
 · exact sp
 · exact kp
 · exact a
 · exact ⟨β,h5,h1,⟨S,hS,hσ⟩,h0⟩
 · exact h3
 · exact x ∘ (finCongr hσ).symm
 · rw [Set.range_comp,(finCongr hσ).symm.surjective.range_eq,Set.image_univ];exact hx
 · rw [hs];exact hσ
end xj
end
section
namespace xj
open zi zk zk.q1
open zj (zy zl)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {d b σ : ℕ} (C : JQ G d b σ)
noncomputable def JQ.yc : zy (q8 C.H)≃*W b :=
 (jX C.H C.derived).trans C.a
noncomputable def JQ.ju : W b→*q8 C.H :=
 (zy (q8 C.H)).subtype.comp C.yc.symm.toMonoidHom
lemma JQ.k4 : C.ju.range=zy (q8 C.H):=by
 rw [JQ.ju,MonoidHom.range_comp,MonoidHom.range_eq_top_of_surjective _ C.yc.symm.surjective,
   ←MonoidHom.range_eq_map,Subgroup.range_subtype]
lemma JQ.Kd (v : W b) : (C.ju v).val=(C.a.symm v).val:=by
 have e:=C.yc.apply_symm_apply v
 change C.a (jX C.H C.derived (C.yc.symm v))=v at e
 exact CA_ (fun z:zy (x1 G)=>z.val) (C.a.injective (e.trans (C.a.apply_symm_apply v).symm))
lemma JQ.we (x y : G) (u : C.H) (e : u.val=⁅x,y⁆) :
   jp C.H u=C.ju (.ofAdd (C.β.val (C.p x).toAdd (C.p y).toAdd)):=by
 apply SE_
 rw [C.Kd,C.compatible]
 change _=(C.a.symm (C.a (zl _ _))).val
 rw [C.a.symm_apply_apply]
 change kd G u.val=⁅kd G x,kd G y⁆
 rw [e,map_commutatorElement]
lemma JQ.commutator_le : commutator G ≤ C.H :=
 C.derived ▸ Subgroup.map_subtype_le _
lemma JQ.Kn : Nat.card (zy (q8 C.H))=2^b:=by
 rw [Nat.card_congr C.yc.toEquiv]
 change Nat.card (Fin b→ZMod 2)=_
 rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
end xj
end
section
namespace qZ
open scoped commutatorElement
abbrev Cyc (n : ℕ):=Multiplicative (ZMod (2^n))
abbrev Qk {r : ℕ} (e : Fin r → ℕ):=(i : Fin r) → Cyc (e i)
def gen {r : ℕ} (e : Fin r → ℕ) (i : Fin r) : Qk e :=
 Pi.mulSingle i (Multiplicative.ofAdd 1)
lemma zbG {r : ℕ} (e : Fin r → ℕ) (i : Fin r) : gen e i^(2^(e i))=1:=by
 rw [gen,← Pi.mulSingle_pow]
 have h : (Multiplicative.ofAdd (1 : ZMod (2^(e i))))^(2^(e i))=1:=by
   change (2^(e i)) • (1 : ZMod (2^(e i)))=0
   simp [nsmul_eq_mul]
 rw [h,Pi.mulSingle_one]
lemma W9 {r : ℕ} (e : Fin r → ℕ) : Subgroup.closure (Set.range (gen e)) = ⊤ := by
 apply top_unique
 intro v hv
 clear hv
 induction v using Pi.mulSingle_induction with
 | one=>exact Subgroup.one_mem _
 | mul x y hx hy=>exact Subgroup.mul_mem _ hx hy
 | mulSingle i x =>
   let j:=x.toAdd.val
   have hx : x=(Multiplicative.ofAdd (1 : ZMod (2^(e i))))^j:=by
     change x.toAdd=j • (1 : ZMod (2^(e i)))
     simp [j,nsmul_eq_mul]
   rw [hx,Pi.mulSingle_pow]
   exact Subgroup.pow_mem _ (show gen e i ∈ Subgroup.closure (Set.range (gen e)) from Subgroup.subset_closure ⟨i,rfl⟩) _
lemma Va {r : ℕ} (e : Fin r → ℕ) : Nat.card (Qk e)=2^(∑ i,e i):=by
 rw [Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_congr rfl fun i _=>Nat.card_zmod _
namespace Data
abbrev Tor (k : ℕ) (b : Fin s→ℕ):={w : Qk b // w^(2^k)=1}
end Data
end qZ
end
section
namespace qZ
variable {d s : ℕ} (e : Fin d→ℕ) (b : Fin s→ℕ)
lemma zbC (k : ℕ) :
   Nat.card (Data.Tor k b)=2^(∑ i,min k (b i)):=by
 let f : Data.Tor k b ≃ ∀ i,(powMonoidHom (2^k) : Cyc (b i) →* Cyc (b i)).ker :=
   { toFun:=fun w i=>⟨w.1 i,CF_ w.2 i⟩
     invFun:=fun w=>⟨fun i=>w i,funext (fun i=>(w i).2)⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 rw [Nat.card_congr f,Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
 apply Finset.prod_congr rfl
 intro i _
 rw [IsCyclic.card_powMonoidHom_ker]
 change (Nat.card (ZMod (2^(b i)))).gcd (2^k)=_
 rw [Nat.card_zmod]
 rcases le_total k (b i) with h|h
 · rw [min_eq_left h,Nat.gcd_eq_right (pow_dvd_pow 2 h)]
 · rw [min_eq_right h,Nat.gcd_eq_left (pow_dvd_pow 2 h)]
end qZ
end
section
namespace qZ
open ze.zc
lemma Qx (A : Type*) [CommGroup A] : zb A=(powMonoidHom 2 : A→*A).range:=by
 apply le_antisymm
 · apply (Subgroup.closure_le _).mpr
   rintro _ ⟨a,rfl⟩
   exact ⟨a,sq a⟩
 · rintro _ ⟨u,rfl⟩
   exact Subgroup.subset_closure ⟨u,(sq u).symm⟩
lemma Ju {A : Type} [CommGroup A] {s : ℕ} {b : Fin s→ℕ}
   (f : A ≃* Qk b) (hb : ∀ i,0 < b i) :
   Nat.card (zb A)*2^s=2^(∑ i,b i):=by
 let g:=(powMonoidHom 2 : A→*A)
 let h0 : g.ker ≃ Data.Tor 1 b :=
   { toFun:=fun w=>⟨f w.val,by change (f w.val)^2=1; rw [←map_pow,show w.val^2=1 from w.2,map_one]⟩
     invFun:=fun w=>⟨f.symm w.val,by change (f.symm w.val)^2=1; rw [←map_pow,show w.val^2=1 from w.2,map_one]⟩
     left_inv:=by intro w; exact SE_ (f.symm_apply_apply _)
     right_inv:=by intro w; exact SE_ (f.apply_symm_apply _) }
 have hk : Nat.card g.ker=2^s:=by
   rw [Nat.card_congr h0,zbC]
   have he (i : Fin s) : min 1 (b i)=1:=min_eq_left (show 1 ≤ b i from hb i)
   simp [he]
 have h:=g.ker.index_mul_card
 rw [Subgroup.index_ker,hk,Nat.card_congr f.toEquiv,Va] at h
 rw [Qx]
 exact h
end qZ
end
namespace qZ
lemma ZU (A : Type) [CommGroup A] [Finite A] {m : ℕ}
   (hc : Nat.card A=2^m) :
   ∃ (d : ℕ) (e : Fin d → ℕ),(∀ i,0 < e i) ∧ (∑ i,e i)=m ∧ Nonempty (A ≃* Qk e):=by
 classical
 obtain ⟨ι,_,n,hn,⟨f⟩⟩:=CommGroup.equiv_prod_multiplicative_zmod_of_finite A
 have h4 : ∏ i,n i=2^m:=by
   rw [←hc,Nat.card_congr f.toEquiv,Nat.card_pi]
   exact Finset.prod_congr rfl fun i _=>(Nat.card_zmod _).symm
 have h1 (i : ι) : ∃ a ≤ m,n i=2^a:=by
   apply (Nat.dvd_prime_pow Nat.prime_two).mp
   rw [←h4]
   exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
 let e' (i : ι):=(h1 i).choose
 have hn' (i : ι) : n i=2^(e' i):=(h1 i).choose_spec.2
 let t:=Fintype.equivFin ι
 let e:=e' ∘ t.symm
 let h0 : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
     ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (t.symm j)))) :=
   { Equiv.piCongrLeft' _ t with map_mul' := by intros; rfl }
 let h3 : ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (t.symm j)))) ≃* Qk e :=
   MulEquiv.piCongrRight fun j=>by change Multiplicative (ZMod (n (t.symm j))) ≃* Multiplicative (ZMod (2^(e' (t.symm j)))); rw [hn']
 let h:=(f.trans h0).trans h3
 refine ⟨_,e,?_,?_,⟨h⟩⟩
 · intro i
   have h2:=hn (t.symm i)
   rw [hn'] at h2
   change 0 < e' _
   by_contra! he
   simp [Nat.eq_zero_of_le_zero he] at h2
 · apply Nat.pow_right_injective (by decide : 1 < 2)
   change 2^(∑ i,e i)=2^m
   rw [←hc,Nat.card_congr h.toEquiv,Va]
end qZ

section
namespace xj
open zi qZ zk
open ze.zc (zb)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]
structure yu (H : Subgroup G) [H.Normal] (n : ℕ) where
 ord : Fin n→ℕ
 positive : ∀i,0 < ord i
 bounded : ∀i,ord i ≤ Nat.card G
 y : Fin n→G
 powers : ∀i,y i^ord i∈H
 generates : adjoin H y=⊤
 size : (∏i,ord i)*Nat.card H=Nat.card G
 rank : (zb (G⧸H)).index=2^n
lemma kq (hG : IsPGroup 2 G) (H : Subgroup G) [H.Normal] (hc : commutator G ≤ H) :
   ∃n,Nonempty (yu H n):=by
 classical
 let q:=QuotientGroup.mk' H
 have sq:=QS_ H
 let h0 (a b : G⧸H) : a*b=b*a:=by
   obtain ⟨u,rfl⟩:=sq a
   obtain ⟨v,rfl⟩:=sq b
   apply commutatorElement_eq_one_iff_mul_comm.mp
   rw [←map_commutatorElement]
   exact (QuotientGroup.eq_one_iff _).mpr (hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
 letI : CommGroup (G⧸H):={ (inferInstance : Group (G⧸H)) with mul_comm:=h0 }
 letI : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
 obtain ⟨m,hm⟩:=IsPGroup.iff_card.mp (hG.to_quotient H)
 obtain ⟨n,e,he,hes,⟨f⟩⟩:=ZU (G⧸H) hm
 let π := f.toMonoidHom.comp q
 have hπ : Function.Surjective π := f.surjective.comp sq
 choose y hy using fun i=>hπ (gen e i)
 have hk : π.ker=H:=by
   rw [show π.ker=(f.toMonoidHom.ker).comap q from rfl,MonoidHom.ker_eq_bot _ f.injective,
     MonoidHom.comap_bot,QuotientGroup.ker_mk']
 have h2 : (∏i,2^(e i))=H.index:=by rw [Finset.prod_pow_eq_pow_sum,hes,←hm];rfl
 have h3 : adjoin H y=⊤ := by
   let A:=adjoin H y
   have im : A.map π=⊤ := by
     rw [←top_le_iff,←W9 e,Subgroup.closure_le]
     rintro _ ⟨i,rfl⟩
     refine ⟨y i,?_,hy i⟩
     exact le_sup_right (a:=H) (Subgroup.subset_closure ⟨i,rfl⟩)
   have h:=CA_ (Subgroup.comap π) im
   rw [Subgroup.comap_map_eq,Subgroup.comap_top,hk,sup_eq_left.mpr (show H ≤ A from le_sup_left)] at h
   exact h
 have h1 : (zb (G⧸H)).index=2^n:=by
   apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=zb (G⧸H)))
   rw [Subgroup.card_mul_index,hm,←hes]
   exact (Ju f he).symm
 refine ⟨n,⟨⟨(fun i=>2^(e i)),fun i=>Nat.two_pow_pos _,?_,y,?_,h3,h2 ▸ H.index_mul_card,h1⟩⟩⟩
 · intro i
   have hi : e i≤∑j,e j:=Finset.single_le_sum (f:=e) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
   exact (PLR_ (by decide : 0 < 2) hi).trans ((hes ▸ hm.symm.le).trans (Nat.card_le_card_of_surjective q sq))
 · intro i
   rw [←hk,MonoidHom.mem_ker,map_pow,hy,zbG]
lemma Qp {d : ℕ} (hG : IsPGroup 2 G) (p : G→*Multiplicative (V d))
   (hp : Function.Surjective p) (hk : p.ker=zb G)
   (H : Subgroup G) [H.Normal] (hc : commutator G ≤ H) :
   ∃ n,Nonempty (yu H n) ∧ n+Module.finrank K (jo (H.map p))=d:=by
 obtain ⟨n,⟨M⟩⟩:=kq hG H hc
 have h1 : (H.map p).index=2^n:=by
   let q:=QuotientGroup.mk' H
   have sq:=QS_ H
   rw [←M.rank,←zi.zE q sq,Subgroup.index_map,Subgroup.index_map,
     p.range_eq_top_of_surjective hp,q.range_eq_top_of_surjective sq]
   simp only [Subgroup.index_top,mul_one,q,QuotientGroup.ker_mk',hk,sup_comm]
 have h0 : Nat.card (H.map p)=2^(Module.finrank K (jo (H.map p))):=by
   change Nat.card (jo (H.map p))=_
   rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_zmod]
 refine ⟨n,⟨M⟩,Nat.pow_right_injective (by decide : 1 < 2) ?_⟩
 change 2^(n+Module.finrank K (jo (H.map p)))=2^d
 rw [pow_add,←h1,←h0,Subgroup.index_mul_card]
 change Nat.card (Fin d→ZMod 2)=_
 rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
lemma yW {A : Type} [Group A] [Finite A] {r : ℕ} (x : Fin r→A)
   (hx : Subgroup.closure (Set.range x)=⊤) : (zb A).index ≤ 2^r:=by
 classical
 let H:=zb A
 let π := QuotientGroup.mk' H
 have h0:=QS_ H
 have hb (v : A⧸H) : v^2=1:=by
   obtain ⟨u,rfl⟩:=h0 v
   rw [←map_pow,pow_two]
   exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨u,rfl⟩)
 have h2 (v : A⧸H) : v⁻¹=v:=inv_eq_of_mul_eq_one_left (by rw [←pow_two];exact hb _)
 letI : CommGroup (A⧸H):={ (inferInstance : Group (A⧸H)) with
   mul_comm:=fun a b=>by rw [←h2 (a*b),mul_inv_rev,h2,h2] }
 let y := π ∘ x
 let T:=Finset.univ.image y
 have hT : (T:Set (A⧸H))=Set.range y:=by ext;simp [T]
 have h1 : Subgroup.closure (T:Set (A⧸H))=⊤ := by
   rw [hT,Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective π h0]
 have rank : Group.rank (A⧸H) ≤ r:=(Group.rank_le h1).trans (Finset.card_image_le.trans_eq (by simp))
 exact (Nat.le_of_dvd (Nat.two_pow_pos _) (card_dvd_exponent_pow_rank' _ hb)).trans (PLR_ (by decide) rank)
lemma Qn {r : ℕ} (hG : IsPGroup 2 G) (x : Fin r→G)
   (hx : Subgroup.closure (Set.range x)=⊤) (H : Subgroup G) [H.Normal] (hc : commutator G ≤ H) :
   ∃ n,Nonempty (yu H n) ∧ n ≤ r:=by
 obtain ⟨n,⟨M⟩⟩:=kq hG H hc
 let q:=QuotientGroup.mk' H
 have sq:=QS_ H
 have h0 : Subgroup.closure (Set.range (q ∘ x))=⊤ := by
   rw [Set.range_comp,←MonoidHom.map_closure,hx,Subgroup.map_top_of_surjective q sq]
 refine ⟨n,⟨M⟩,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
 rw [←M.rank]
 exact yW _ h0
end xj
end
section
namespace xj
open zi zk zk.q1
open zj (zy zl)
open ze.zc (zb)
open scoped commutatorElement
lemma K3 {m d b σ : ℕ} (E : FG_) (size : Nat.card E=2^m)
   (C : JQ E d b σ) : ∃ S : ji m d σ,Nonempty (xX S C.β.val E):=by
 classical
 let H:=C.H
 let Q:=q8 H
 let π := jp H
 have sp:=Z0 H
 letI : H.Normal:=Subgroup.Normal.of_commutator_le E C.commutator_le
 have pg:=IsPGroup.of_card size
 have pH:=pg.to_subgroup H
 have pQ:=(pg.to_quotient (zq E)).to_subgroup Q
 have h4 : Subgroup.closure (Set.range (π ∘ C.x))=⊤ := by
   rw [Set.range_comp,←MonoidHom.map_closure,C.generates,Subgroup.map_top_of_surjective π sp]
 obtain ⟨n,⟨ext⟩,ns⟩:=Qp pg C.p C.onto C.ker H C.commutator_le
 rw [C.zbR] at ns
 obtain ⟨r,⟨root⟩,rs⟩:=Qn pQ (π ∘ C.x) h4 (commutator Q) le_rfl
 obtain ⟨h,hQ⟩:=pQ.exists_card_eq
 obtain ⟨t,ht⟩:=(pg.to_subgroup (zq E)).exists_card_eq
 have hs : Nat.card H=2^(h+t):=by
   rw [WD π sp,yd H C.derived,ht,hQ,pow_add]
 have h3 : h+t ≤ m:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs ▸ size ▸ Subgroup.card_le_card_group H)
 have h5 : Nat.card Q ≤ 2^m:=(Nat.card_le_card_of_surjective π sp).trans (size ▸ Subgroup.card_le_card_group H)
 have hW : Nat.card (W b)=2^b:=by change Nat.card (Fin b→ZMod 2)=_;rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
 have hb : Nat.card (zy (x1 E))=2^b:=(Nat.card_congr C.a.toEquiv).trans hW
 have mt:=wV size C.p C.onto C.ker hb ht
 choose lift hlift using fun j=>sp (root.y j)
 let ro (j : Fin r) : Fin (2^m):=⟨root.ord j-1,by have:=(root.bounded j).trans h5;have:=root.positive j;omega⟩
 let xo (j : Fin n) : Fin (2^m):=⟨ext.ord j-1,by have:=ext.bounded j;rw [size] at this;have:=ext.positive j;omega⟩
 have h2 (j : Fin r) : (ro j).val+1=root.ord j:=by change root.ord j-1+1=_;have:=root.positive j;omega
 have h1 (j : Fin n) : (xo j).val+1=ext.ord j:=by change ext.ord j-1+1=_;have:=ext.positive j;omega
 let S : ji m d σ := ⟨r,n,h,t,rs,ns.le,h3,ro,xo,fun i=>(C.p (lift i).val).toAdd,
   fun i=>(C.p (C.x i).val).toAdd,fun i=>(C.p (ext.y i)).toAdd⟩
 let R : qF (W b) Q r:=⟨C.ju,root.y,by rw [C.k4];exact root.generates⟩
 let X : qF H E n:=⟨H.subtype,ext.y,by rw [H.range_subtype];exact ext.generates⟩
 let h0 (x y : E) : H:=⟨⁅x,y⁆,C.commutator_le (zl x y).property⟩
 let c : qU n σ→H:=Sum.elim (fun z=>h0 (ext.y z.1) (C.x z.2).val)
   (fun z=>h0 (ext.y z.1) (ext.y (yy z)))
 let v (j : Fin n) : H:=⟨ext.y j^ext.ord j,ext.powers j⟩
 refine ⟨S,⟨⟨FiniteGrp.of Q,FiniteGrp.of H,R,?_,?_,?_,?_,hQ,hs,π,sp,?_,?_,C.x,C.generates,
   wJ H,yN H C.derived,C.Kn,X,v,c,?_,?_,?_,by change t ≤ m-d-b;omega⟩⟩⟩
 · change C.ju.range ≤ Subgroup.center Q
   rw [C.k4];exact wJ H
 · intro i
   change ∃ v,root.y i^((ro i).val+1)=C.ju v
   rw [h2]
   obtain ⟨v,hv⟩:=(C.k4 ▸ root.powers i : root.y i^root.ord i∈C.ju.range)
   exact ⟨v,hv.symm⟩
 · intro z
   change ⁅root.y z.1,root.y (yy z)⁆=C.ju (.ofAdd (C.β.val _ _))
   rw [←hlift,←hlift,←map_commutatorElement]
   exact C.we _ _ ⁅lift z.1,lift (yy z)⁆ rfl
 · change (∏i,((ro i).val+1))*Nat.card (W b) ≤ Nat.card Q
   simp only [h2,hW,←C.Kn]
   exact root.size.le
 · exact yi H hs C.derived
 · exact ((yd H C.derived).trans ht).le
 · intro z
   rcases z with z|z <;> exact C.we _ _ _ rfl
 · refine ⟨fun i=>?_,fun _ _=>rfl,fun _=>rfl⟩
   change ext.y i^((xo i).val+1)=ext.y i^ext.ord i
   rw [h1]
 · change (∏i,((xo i).val+1))*Nat.card H ≤ Nat.card E
   simpa only [h1] using ext.size.le
lemma W7 {m d : ℕ} (E : FG_) (size : Nat.card E=2^m)
   (rank : Nat.card (E⧸zb E)=2^d) :
   ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : zU d b σ)(S : ji m d σ),
     Nonempty (xX S β.val E):=by
 obtain ⟨b,σ,hd,hs,hb,⟨C⟩⟩:=YC size rank
 obtain ⟨S,h0⟩:=K3 E size C
 exact ⟨b,σ,hd,hs,hb,C.β,S,h0⟩
end xj
end
section
namespace z6
open CategoryTheory
open scoped BigOperators
noncomputable instance zbN (n : ℕ) : Fintype (qm n):=(JR.vN n).fintype
end z6
end
section
namespace xj
open z6 vI zk.q1
open ze.zc (zb zA)
lemma JS {m : ℕ} (c : qm (2^m)) :
   let d:=z2 c
   ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : zU d b σ)(S : ji m d σ),
     Nonempty (xX S β.val (zI c)):=by
 let G:=zI c
 have hG : Nat.card G=2^m:=jG c
 obtain ⟨d,hd⟩:=((IsPGroup.of_card hG).to_quotient (frattini G)).exists_card_eq
 change (frattini G).index=2^d at hd
 have hd' : z2 c=d:=by
   change Nat.log 2 (frattini G).index=d
   rw [hd,Nat.log_pow (by decide : 1 < 2)]
 dsimp only
 rw [hd']
 exact W7 G hG (by rw [←zA hG];exact hd)
end xj
end
section
namespace xj
open zi zk.q1
open scoped commutatorElement
lemma QJ (b : ℕ) : Subgroup.closure (Set.range (bit : Fin b→W b))=⊤ := by
 apply top_unique
 intro v _
 rw [←ZN v]
 exact J7 (Subgroup.closure (Set.range (bit : Fin b→W b))) bit (fun i=>Subgroup.subset_closure ⟨i,rfl⟩) _
lemma XL {H Q : Type} [Group H] [Group Q] [Finite Q] {s : ℕ}
   (a : Fin s→H) (ha : Subgroup.closure (Set.range a)=⊤) : Nat.card (H→*Q) ≤ Nat.card Q^s:=by
 let ev (f : H→*Q) (i : Fin s):=f (a i)
 have h0 : Function.Injective ev:=by
   intro f g eq
   apply MonoidHom.eq_of_eqOn_dense ha
   rintro _ ⟨i,rfl⟩
   exact CF_ eq i
 simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective ev h0
structure VN {m d b σ} (S : ji m d σ) (β : jv d b)
   (H Q E : FG_) where
 base : Fin σ→H
 gen : Subgroup.closure (Set.range base)=⊤
 π : H→*Q
 Wr : Nat.card π.ker ≤ 2^S.t
 incl : W b→*Q
 mark : qF H E S.n
 pw : Fin S.n→H
 co : qU S.n σ→H
 pat : ∀z,π (co z)=incl (yX S β z)
 fits : vk mark base (fun i=>(S.wW i).val+1) pw co
 size : (∏i,((S.wW i).val+1))*Nat.card H ≤ Nat.card E
def xX.zbu {m d b σ} {S : ji m d σ} {β : jv d b} {E H Q : FG_}
   (D : xX S β E) (e : D.H≃*H) (v : D.Q≃*Q) : VN S β H Q E:=by
 let π := v.toMonoidHom.comp (D.π.comp e.symm.toMonoidHom)
 have ke : D.π.ker.map e.toMonoidHom=π.ker:=by
   ext w
   constructor
   · rintro ⟨x,hx,rfl⟩
     change v (D.π (e.symm (e x)))=1
     rw [e.symm_apply_apply,show D.π x=1 from hx,v.map_one]
   · intro hw
     refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
     apply v.injective
     exact (show v (D.π (e.symm w))=1 from hw).trans v.map_one.symm
 let z : qF H E S.n:={
   incl:=D.ext.incl.comp e.symm.toMonoidHom
   x:=D.ext.x
   generate:=by
     change adjoin (D.ext.incl.comp e.symm.toMonoidHom).range D.ext.x=⊤
     rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.symm.surjective,←MonoidHom.range_eq_map];exact D.ext.generate }
 refine ⟨e ∘ D.base,?_,π,?_,v.toMonoidHom.comp D.root.incl,z,e ∘ D.powers,e ∘ D.K9,?_,?_,?_⟩
 · change Subgroup.closure (Set.range (e.toMonoidHom ∘ D.base))=⊤
   rw [Set.range_comp,←MonoidHom.map_closure (f:=e.toMonoidHom),D.gen,←MonoidHom.range_eq_map,
     MonoidHom.range_eq_top];exact e.surjective
 · rw [←ke,Subgroup.card_map_of_injective e.injective];exact D.Wr
 · intro j;change v (D.π (e.symm (e (D.K9 j))))=v (D.root.incl _)
   rw [e.symm_apply_apply,D.patterns]
 · refine ⟨fun i=>?_,fun i j=>?_,fun z=>?_⟩
   · change D.ext.x i^_=D.ext.incl (e.symm (e (D.powers i)))
     simpa only [e.symm_apply_apply] using D.fits.1 i
   · change ⁅D.ext.x i,D.ext.incl (e.symm (e (D.base j)))⁆=D.ext.incl (e.symm (e (D.K9 (.inl (i,j)))))
     simpa only [e.symm_apply_apply] using D.fits.2.1 i j
   · change ⁅_,_⁆=D.ext.incl (e.symm (e (D.K9 (.inr z))))
     simpa only [e.symm_apply_apply] using D.fits.2.2 z
 · rw [←Nat.card_congr e.toEquiv];exact D.size
lemma VM {I : Type} [Finite I] {m d b σ} {S : ji m d σ} {β : jv d b}
   {H Q : FG_} (E : I→FG_) (D : ∀i,VN S β H Q (E i))
   (sep : ∀i j,Nonempty (E i≃*E j)→i=j) :
   Nat.card I≤(Nat.card H^σ*(Nat.card Q^σ*Nat.card Q^b))*
     (Nat.card H^S.n*(2^S.t)^(S.n*σ+S.n*(S.n-1)/2)):=by
 classical
 cases isEmpty_or_nonempty I with
 | inl h=>simp
 | inr h =>
   let i0:=h.some
   let A:=(Fin σ→H) × (H→*Q) × (W b→*Q)
   let h2 (i:I) : A:=((D i).base,(D i).π,(D i).incl)
   haveI : Finite (H→*Q):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
   haveI : Finite (W b→*Q):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
   have h3 : Nat.card A ≤ Nat.card H^σ*(Nat.card Q^σ*Nat.card Q^b):=by
     dsimp only [A]
     rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin]
     exact MLL_ _ (Nat.mul_le_mul (XL (D i0).base (D i0).gen)
       (XL bit (QJ b)))
   refine (xI.xk h2 _ (fun a=>?_)).trans (MLR_ _ h3)
   let F:={i:I // h2 i=a}
   by_cases hf : Nonempty F
   swap
   · haveI : IsEmpty F:=not_nonempty_iff.mp hf
     change Nat.card F≤_;simp
   let j:=hf.some
   have h0 (i:F) : (D i.val).base=(D j.val).base ∧ (D i.val).π=(D j.val).π ∧ (D i.val).incl=(D j.val).incl:=by
     have h:=i.property.trans j.property.symm
     exact ⟨CA_ Prod.fst h,CA_ (fun z:A=>z.2.1) h,CA_ (fun z:A=>z.2.2) h⟩
   let pat:=(D j.val).incl ∘ yX S β
   have h1:=vA (fun i:F=>(E i.val : Type)) (fun i=>(D i.val).mark)
     (D j.val).base (D j.val).gen (fun i=>(S.wW i).val+1) (fun _=>Nat.succ_pos _)
     (D j.val).π pat (fun i=>(D i.val).pw) (fun i=>(D i.val).co)
     (fun i z=>by dsimp [pat];rw [←(h0 i).2.1,←(h0 i).2.2];exact (D i.val).pat z)
     (fun i=>by rw [←(h0 i).1];exact (D i.val).fits)
     (fun i=>(D i.val).size) (fun i j e=>SE_ (sep _ _ e))
   exact h1.trans (MLL_ _ (PLL_ (D j.val).Wr _))
end xj
end
section
namespace xj
open CategoryTheory zi zk.q1
open zh.zn
open zj (zy)
abbrev Z5:=Quotient (isIsomorphicSetoid FG_)
abbrev cls (G:FG_) : Z5:=Quotient.mk _ G
lemma Yq {G H:FG_} (h:Nonempty (G≃*H)) : cls G=cls H :=
 Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp)
   (MulEquiv.toGrpIso (X:=G.toGrp) (Y:=H.toGrp) h.some)⟩
noncomputable def VZ {G H:FG_} (h:cls G=cls H) : G≃*H :=
 ((inducedFunctor FiniteGrp.toGrp).mapIso (Quotient.exact h).some).groupIsoToMulEquiv
lemma Z4 {I:Type} [Finite I] (X:I→FG_) {B M:ℕ}
   (keys : ∀{P:Type} [Finite P] (f:P→I),(∀a b,Nonempty (X (f a)≃*X (f b))→a=b)→Nat.card P ≤ B)
   (fiber : ∀{P:Type} [Finite P] (f:P→I),Function.Injective f→∀ r:I,
     (∀a,Nonempty (X (f a)≃*X r))→Nat.card P ≤ M) : Nat.card I ≤ B*M:=by
 classical
 let R:=Setoid.ker (fun i=>cls (X i))
 let P:=Quotient R
 let h0 : I→P:=Quotient.mk _
 have h1 : Nat.card P ≤ B:=keys (fun c:P=>c.out) (fun a b h=>by
   have eq : h0 a.out=h0 b.out:=Quotient.sound (Yq h)
   simpa only [h0,Quotient.out_eq] using eq)
 apply (xI.xk h0 M (fun p=>?_)).trans (MLR_ M h1)
 apply fiber (fun a:{i:I // h0 i=p}=>a.val) Subtype.val_injective p.out
 intro a
 have e : h0 a.val=h0 p.out:=a.property.trans (Quotient.out_eq p).symm
 exact ⟨VZ (Quotient.exact e)⟩
lemma VB {I:Type} [Finite I] {m d b σ} {S : ji m d σ} {β : jv d b}
   (E : I→FG_) (D : ∀i,xX S β (E i))
   (sep : ∀i j,Nonempty ((D i).Q≃*(D j).Q)→i=j) : Nat.card I ≤ 2^(b*S.r):=by
 have h:=Xf (fun i=>(D i).Q) (fun i=>(D i).root) bit (QJ b)
   (fun i=>(D i).central) (fun i=>(S.Qm i).val+1) (fun _=>Nat.succ_pos _) (VV S β)
   (fun i=>(D i).Y5) (fun i=>(D i).zaH) (fun i=>(D i).rootSize) sep
 exact h.trans_eq (by change (Nat.card (Fin b→ZMod 2))^S.r=_;rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,←pow_mul])
lemma XP {I:Type} [Finite I] {m d b σ} {S : ji m d σ} {β : jv d b}
   (E : I→FG_) (D : ∀i,xX S β (E i)) {E₀:FG_} (A:xX S β E₀)
   (same : ∀i,Nonempty ((D i).Q≃*A.Q))
   (sep : ∀i j,Nonempty ((D i).H≃*(D j).H)→i=j) :
   Nat.card I ≤ 2^(S.t*(σ*(σ+1)/2+xP A.Q)+σ*S.t.choose 2):=by
 classical
 let Q:=A.Q
 let T:=vd S.h S.t Q
 have h2 : T.Finite:=(JR.vN (2^(S.h+S.t))).subset (by
   rintro _ ⟨G,sz,_,rfl⟩;exact ⟨G,sz,rfl⟩)
 haveI : Finite T:=h2.to_subtype
 let h3 (i:I) : T:=⟨cls (D i).H,(D i).H,(D i).hsize,⟨(same i).some.toMonoidHom.comp (D i).π,
   (same i).some.surjective.comp (D i).onto,by
     intro x hx
     apply (D i).Yy
     apply (same i).some.injective
     exact (show (same i).some ((D i).π x)=1 from hx).trans (same i).some.map_one.symm⟩,rfl⟩
 have h1 : Function.Injective h3:=fun i j h=>sep i j ⟨VZ (CA_ Subtype.val h)⟩
 have h0 : Nat.card I ≤ T.ncard:=(CI_ _ h1).trans_eq (Nat.card_coe_set_eq ..)
 let a : Fin σ→Q:=A.π ∘ A.base
 have gen : Subgroup.closure (Set.range a)=⊤ := by
   dsimp [a]
   rw [Set.range_comp,←MonoidHom.map_closure,A.gen,←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
   exact A.onto
 have hi:=kM (FreeGroup.lift a) (MonoidHom.range_eq_top.mp ((FreeGroup.range_lift_eq_closure).trans gen))
   A.qsize A.classTwo S.t
 refine h0.trans (hi.trans ?_)
 calc
   _ ≤ ∏i ∈ Finset.range S.t,2^(σ*(σ+1)/2+xP Q+i*σ) :=
     Finset.prod_le_prod' (fun _ _=>Nat.sub_le ..)
   _=_:=by
     rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
       ←Finset.sum_mul,Finset.sum_range_id,←Nat.choose_two_right,Nat.mul_comm (S.t.choose 2)]
     rfl
end xj
end
namespace zW
noncomputable def F (x : ℝ):=x^2*(1-x)/2
noncomputable def yb (x y z w : ℝ) :=
 x^2*(y+z-w)/2+x*y*w/2+(w*y-w^2/2)*z+w*z^2/2
noncomputable def q9 (x y z w : ℝ) :=
 x^2*(y+z-w)/2+(w*y-w^2/2)*z+w*z^2/2
lemma zbp (x : ℝ) : 2/27 - F x=(x-2/3)^2*(x+1/3)/2:=by unfold F; ring
lemma zaG {x y z w : ℝ} (hs : x+y+z=1) (hx : 3/5 ≤ x)
   (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : yb x y z w ≤ F x:=by
 have h0 : 0 ≤ x:=by linarith
 have h1 : x ≤ 1:=by linarith
 have h : x/2-x^2+(1-3*x/2)*z-z^2/2-w*z/2 ≤ 0:=by
   nlinarith only [hx,mul_nonneg h0 (sub_nonneg.mpr h1),
     sq_nonneg (z-(1-3*x/2)),mul_nonneg hw hz]
 have hy' : y=1-x-z:=by linarith
 unfold yb F
 rw [hy']
 nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw h]
lemma YN {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/3) : F x ≤ F y:=by
 have h2 : 0 ≤ y:=hx.trans hxy
 have h1 : x^2+x*y+y^2 ≤ 3*y*(x+y)/2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*x+y by linarith)]
 have h0 : x^2+x*y+y^2 ≤ x+y:=by nlinarith only [h1,mul_nonneg (show 0 ≤ 2-3*y by linarith) (add_nonneg hx h2)]
 unfold F
 nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h0)]
noncomputable def w5 (x w : ℝ):=F x+w*(1-2*x)/2-w^2*(1-x)/2
lemma JZ {x y z w : ℝ} (hs : x+y+z=1) (hw : 0 ≤ w)
   (hy : w ≤ y) : q9 x y z w ≤ w5 x w:=by
 have hz : z=1-x-y:=by linarith
 unfold q9 w5 F
 rw [hz]
 nlinarith only [mul_nonneg (mul_nonneg hw (hw.trans hy)) (sub_nonneg.mpr hy)]
lemma WN {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hwx : w ≤ x)
   (hx' : x ≤ 1/2) : w5 x w ≤ 1/16:=by
 by_cases hlow : x ≤ 2/7
 · have h2 : 0 ≤ 1-4*x+2*x^2:=by
     have h : 0 ≤ (2/7-x)*(4-2*(x+2/7)):=by
       apply mul_nonneg <;> linarith
     nlinarith only [h]
   have delta : 0 ≤ (1-2*x)-(1-x)*(w+x):=by
     nlinarith only [h2,mul_nonneg (sub_nonneg.mpr hwx) (show 0 ≤ 1-x by linarith)]
   unfold w5 F
   nlinarith only [mul_nonneg (sub_nonneg.mpr hwx) delta,sq_nonneg (x-1/4)]
 · have h3 : 2/7 ≤ x:=by linarith
   have b : 0 ≤ 4*((x-1/2)^2+(1/2-x)*(3/14)+(3/14)^2)+2:=by
     nlinarith only [sq_nonneg (x-1/2),hx']
   have h1 : 0 ≤ 4*x^3-6*x^2+5*x-1:=by
     nlinarith only [mul_nonneg (sub_nonneg.mpr h3) b]
   have h0 : 16*(1-x)*(w5 x w-1/16) ≤ 0:=by
     unfold w5 F
     nlinarith only [mul_nonneg (show 0 ≤ 1-2*x by linarith) h1,
       sq_nonneg (2*(1-x)*w-(1-2*x))]
   by_contra! h
   exact (not_lt_of_ge h0) (mul_pos (by linarith) (sub_pos.mpr h))
lemma zbg {x y z w : ℝ} (hs : x+y+z=1) (hx : 0 ≤ x) (hhi : x ≤ 3/5)
   (hw : 0 ≤ w) (hwy : w ≤ y) (hwx : w ≤ x) (hz : 0 ≤ z) : q9 x y z w ≤ 9/125:=by
 by_cases hm : x ≤ 1/2
 · exact ((JZ hs hw hwy).trans (WN hx hw hwx hm)).trans (by norm_num)
 · have ys : z=1-x-y:=by linarith
   have hb : q9 x y z w ≤ F x:=by
     have h0 : 0 ≤ w*(2*x-1+y^2)+w^2*z:=by
       apply add_nonneg
       · apply mul_nonneg hw; nlinarith only [hm,sq_nonneg y]
       · exact mul_nonneg (sq_nonneg w) hz
     rw [ys] at h0 ⊢
     unfold q9 F
     nlinarith only [h0]
   have hf:=YN hx hhi (by norm_num : (3:ℝ)/5 ≤ 2/3)
   exact hb.trans (hf.trans (by norm_num [F]))
lemma QC {x y z w ε : ℝ} (hs : x+y+z=1) (hx : 3/5 ≤ x)
   (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hε : ε^2 ≤ (x-2/3)^2) :
   yb x y z w ≤ 2/27-7*ε^2/15:=by
 have h0 : (14:ℝ)/15 ≤ x+1/3:=by linarith
 have h1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg (x-2/3))
 linarith only [zaG hs hx hy hz hw,zbp x,hε,h1]
end zW

namespace zW
def xg (d b u q : ℕ) : ℕ :=
 (b-q)*d.choose 2+(d.choose 2)*u+(q*b-q.choose 2)*u+q*u.choose 2
lemma zaM {m d : ℕ} (hm : 0 < m)
   (out : ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)) :
   (1/3000:ℝ)^2≤((d:ℝ)/m-2/3)^2:=by
 have h1 : (0:ℝ) < m:=by exact_mod_cast hm
 have h0 : 3000*d+m ≤ 2000*m ∨ 2000*m+m ≤ 3000*d:=by omega
 rcases h0 with h|h
 · have hR : 3000*(d:ℝ)+m ≤ 2000*m:=by exact_mod_cast h
   have h3 : (d:ℝ)/m ≤ 2/3-1/3000:=(div_le_iff₀ h1).mpr (by linarith)
   nlinarith only [mul_nonneg (show 0 ≤ 2/3-(d:ℝ)/m-1/3000 by linarith)
     (show 0 ≤ 2/3-(d:ℝ)/m+1/3000 by linarith)]
 · have hR : 2000*(m:ℝ)+m ≤ 3000*d:=by exact_mod_cast h
   have h2 : (2/3+1/3000:ℝ) ≤ d/m:=(le_div_iff₀ h1).mpr (by linarith)
   nlinarith only [mul_nonneg (show 0≤(d:ℝ)/m-2/3-1/3000 by linarith)
     (show 0≤(d:ℝ)/m-2/3+1/3000 by linarith)]
lemma yJ {m d b u q : ℕ} (hm : 0 < m) (sum : d+b+u=m)
   (hqb : q ≤ b) (hqd : q ≤ d)
   (out : ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)) :
   27*100000000*xg d b u q+27*m^3 ≤ 2*100000000*m^3:=by
 have h3 : (0:ℝ) < m:=by exact_mod_cast hm
 let x : ℝ := d/m
 let y : ℝ := b/m
 let z : ℝ := u/m
 let w : ℝ := q/m
 have hh : x+y+z=1:=by
   have H : (d:ℝ)+b+u=m:=by exact_mod_cast sum
   dsimp [x,y,z];rw [←add_div,←add_div,H,div_self h3.ne']
 have hx : 0 ≤ x:=by dsimp [x];positivity
 have hy : 0 ≤ y:=by dsimp [y];positivity
 have hz : 0 ≤ z:=by dsimp [z];positivity
 have hw : 0 ≤ w:=by dsimp [w];positivity
 have h5 : w ≤ x:=div_le_div_of_nonneg_right (by exact_mod_cast hqd) h3.le
 have h4 : w ≤ y:=div_le_div_of_nonneg_right (by exact_mod_cast hqb) h3.le
 have h2 : q9 x y z w ≤ 2/27-1/100000000:=by
   by_cases hi : 3/5 ≤ x
   · have h:=QC hh hi hy hz hw (zaM hm out)
     have h8 : q9 x y z w ≤ yb x y z w:=by
       unfold q9 yb
       nlinarith only [mul_nonneg (mul_nonneg hx hy) hw]
     linarith
   · have h:=zbg hh hx (le_of_not_ge hi) hw h4 h5 hz
     linarith
 have h0 : q9 x y z w*(m:ℝ)^3 =
     (d:ℝ)^2*(b+u-q)/2+((q:ℝ)*b-(q:ℝ)^2/2)*u+(q:ℝ)*u^2/2:=by
   dsimp [x,y,z,w,q9]
   field_simp [h3.ne']
 have h1 : (xg d b u q : ℝ) ≤ q9 x y z w*(m:ℝ)^3:=by
   have qq : q.choose 2 ≤ q*b:=by
     rw [Nat.choose_two_right]
     exact (Nat.div_le_self ..).trans (MLL_ _ ((Nat.sub_le ..).trans hqb))
   rw [h0,xg]
   push_cast [Nat.cast_sub hqb,Nat.cast_sub qq,Nat.cast_choose_two]
   nlinarith only [mul_nonneg (show 0≤(b:ℝ)-q by exact sub_nonneg.mpr (by exact_mod_cast hqb))
     (Nat.cast_nonneg d (α:=ℝ)),mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) (Nat.cast_nonneg u (α:=ℝ))]
 have h7:=mul_le_mul_of_nonneg_right h2 (show 0≤(m:ℝ)^3 by positivity)
 have h6 : 27*100000000*(xg d b u q : ℝ)+27*(m:ℝ)^3 ≤ 2*100000000*(m:ℝ)^3:=by
   linarith only [h1,h7]
 exact_mod_cast h6
end zW

namespace zW
lemma JU (a b : ℕ) :
   (a+b).choose 2=a.choose 2+a*b+b.choose 2:=by
 induction b with
 | zero=>simp
 | succ b ih =>
   rw [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_succ_succ b,
     Nat.choose_one_right,Nat.choose_one_right,ih]
   ring
lemma Z2 {m d b σ n q ν t u : ℕ} (hdb : d+b ≤ m)
   (hu : u=m-d-b) (ht : t ≤ u) (hn : n+σ ≤ d) (hq : q=σ-1) (hb : q ≤ b)
   (hν : ν+q.choose 2≤σ*b) :
   t*(σ*(σ+1)/2+ν)+σ*t.choose 2+t*(n*σ+n.choose 2) ≤
     d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+4*m^2:=by
 have Vf (a : ℕ) : a.choose 2 ≤ a*a:=by
   rw [Nat.choose_two_right]
   exact (Nat.div_le_self _ _).trans (MLL_ _ (Nat.sub_le ..))
 have h4 : q.choose 2 ≤ q*b:=(Vf q).trans (MLL_ q hb)
 have hσ : σ ≤ q+1:=by omega
 have hs : σ*b ≤ q*b+b:=by simpa [Nat.add_mul] using Nat.mul_le_mul_right b hσ
 have nu : ν ≤ q*b-q.choose 2+b:=by omega
 have tr : σ*(σ+1)/2=σ.choose 2+σ := by
   calc
     _=(σ+1).choose 2:=by rw [Nat.choose_two_right];simp [Nat.mul_comm]
     _=_:=by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
 have h3:=Nat.choose_le_choose 2 hn
 rw [JU] at h3
 have h0 : σ*(σ+1)/2+(n*σ+n.choose 2) ≤ d.choose 2+σ := by rw [tr];omega
 have uM : u ≤ m:=by omega
 have dM : σ ≤ m:=by omega
 have tM:=ht.trans uM
 have bM : b ≤ m:=by omega
 have tσ := Nat.mul_le_mul tM dM
 have tb:=Nat.mul_le_mul tM bM
 have tu:=Nat.choose_le_choose 2 ht
 have uu:=(Vf u).trans (Nat.mul_le_mul uM uM)
 have hw:=Nat.mul_le_mul hσ tu
 have h2 := MLL_ t h0
 have h1 := MLL_ t nu
 have dt:=MLL_ (d.choose 2) ht
 have qt:=MLL_ (q*b-q.choose 2) ht
 nlinarith only [h2,h1,tσ,tb,hw,uu,dt,qt]
end zW

section
namespace xj
open zi zk.q1 zh.zn
open zW
lemma Vl {I:Type} [Finite I] {m d b σ} {S : ji m d σ} {β : jv d b}
   (E : I→FG_) (D : ∀i,xX S β (E i)) (hdb : d+b ≤ m) (hq : σ-1 ≤ b)
   (sep : ∀i j,Nonempty (E i≃*E j)→i=j) :
   let t:=m-d-b
   Nat.card I ≤ 2^(d.choose 2*t+((σ-1)*b-(σ-1).choose 2)*t+(σ-1)*t.choose 2+9*m^2):=by
 classical
 cases isEmpty_or_nonempty I with
 | inl h=>simp
 | inr h =>
   let q := σ-1
   let u:=m-d-b
   let L := σ*b-q.choose 2
   let h2:=S.t*(σ*(σ+1)/2+L)+σ*S.t.choose 2
   let h0:=S.t*(S.n*σ+S.n.choose 2)
   have hl : L+q.choose 2≤σ*b:=by
     have ch : q.choose 2 ≤ q*b:=by
       rw [Nat.choose_two_right]
       exact (Nat.div_le_self ..).trans (MLL_ _ ((Nat.sub_le ..).trans hq))
     dsimp only [L];rw [Nat.sub_add_cancel (ch.trans (Nat.mul_le_mul_right b (Nat.sub_le σ 1)))]
   have hd : d ≤ m:=by omega
   have hb : b ≤ m:=by omega
   have hs : σ ≤ m:=by have:=S.n_le;omega
   have hn : S.n ≤ m:=by have:=S.n_le;omega
   have h6:=Z2 hdb (u:=u) rfl (D h.some).tail S.n_le (q:=q) rfl hq hl
   have h4 : Nat.card I ≤ 2^(m^2)*(2^h2*2^(4*m^2+h0)):=by
     apply Z4 (fun i=>(D i).Q)
     · intro P _ f separated
       exact (VB (fun i=>E (f i)) (fun i=>D (f i)) separated).trans
         (Nat.pow_le_pow_right (by decide) (by simpa only [pow_two] using Nat.mul_le_mul hb (S.r_le.trans hs)))
     · intro P _ f hf r same
       apply Z4 (fun i:P=>(D (f i)).H)
       · intro J _ g disj
         have h7:=XP (fun i:J=>E (f (g i))) (fun i=>D (f (g i))) (D r) (fun i=>same (g i)) disj
         have gen : Subgroup.closure (Set.range ((D r).π ∘ (D r).base))=⊤ := by
           rw [Set.range_comp,←MonoidHom.map_closure,(D r).gen,←MonoidHom.range_eq_map,MonoidHom.range_eq_top]
           exact (D r).onto
         have h8:=wO _ gen (D r).classTwo (D r).elementary (D r).zak hq
         have h3 : xP (D r).Q ≤ L:=by dsimp [L,q];omega
         exact h7.trans (PLR_ (by decide) (Nat.add_le_add_right
           (MLL_ _ (Nat.add_le_add_left h3 _)) _))
       · intro J _ g hg s zcL
         let H:=(D (f s)).H
         let Q:=(D r).Q
         let M (i:J) : VN S β H Q (E (f (g i))) :=
           (D (f (g i))).zbu (zcL i).some (same (g i)).some
         have ext:=VM (fun i=>E (f (g i))) M (fun i j e=>hg (hf (sep _ _ e)))
         have cH : Nat.card H ≤ 2^m:=(D (f s)).hsize.le.trans (PLR_ (by decide) S.ht_le)
         have cQ : Nat.card Q ≤ 2^m:=(D r).qsize.le.trans (PLR_ (by decide) ((Nat.le_add_right ..).trans S.ht_le))
         have h1 {X l : ℕ} (a : X ≤ 2^m) (c : l ≤ m) : X^l ≤ 2^(m^2):=by
           refine (Nat.pow_le_pow_left a _).trans ?_;rw [←pow_mul,pow_two];exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ c)
         have h5 : (2^S.t)^(S.n*σ+S.n*(S.n-1)/2)=2^h0:=by rw [←pow_mul,←Nat.choose_two_right]
         apply ext.trans
         rw [h5]
         refine (Nat.mul_le_mul (Nat.mul_le_mul (h1 cH hs) (Nat.mul_le_mul (h1 cQ hs) (h1 cQ hb)))
             (MLR_ _ (h1 cH hn))).trans_eq ?_
         simp only [←pow_add]
         congr 1;ring
   refine h4.trans ?_
   rw [←pow_add,←pow_add]
   apply PLR_ (by decide)
   change m^2+(h2+(4*m^2+h0))≤_
   dsimp only [h2,h0,u,q,L] at *
   omega
end xj
end
section
namespace xj
open zk
abbrev Yv (m d σ : ℕ):=Fin (σ+1) × Fin (d+1) × Fin (m+1) × Fin (m+1)
abbrev WH (m d σ : ℕ) (v : Yv m d σ) :=
 (Fin v.1.val → Fin (2^m)) × (Fin v.2.1.val → Fin (2^m)) ×
 (Fin v.1.val → V d) × (Fin σ → V d) × (Fin v.2.1.val → V d)
abbrev zbr (m d σ : ℕ):=(v : Yv m d σ) × WH m d σ v
private def Xv {m d σ : ℕ} (x : ji m d σ) : zbr m d σ :=
 ⟨(⟨x.r,by have:=x.r_le;omega⟩,⟨x.n,by have:=x.n_le;omega⟩,
   ⟨x.h,by have:=x.ht_le;omega⟩,⟨x.t,by have:=x.ht_le;omega⟩),
   x.Qm,x.wW,x.WC,x.zaw,x.WG⟩
def QZ {m d σ : ℕ} (v : zbr m d σ) : Option (ji m d σ) :=
 if hn : v.1.2.1.val+σ ≤ d then
   if ht : v.1.2.2.1.val+v.1.2.2.2.val ≤ m then
     some ⟨v.1.1.val,v.1.2.1.val,v.1.2.2.1.val,v.1.2.2.2.val,by have:=v.1.1.isLt;omega,hn,ht,
       v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
   else none
 else none
lemma V5 {m d σ : ℕ} (x : ji m d σ) : QZ (Xv x)=some x:=by
 cases x with
 | mk r n h t hr hn ht a b c e f=>simp [Xv,QZ,hn,ht]
lemma JH {m d σ : ℕ} : Function.Injective (@Xv m d σ):=by
 intro x y h
 exact Option.some.inj ((V5 x).symm.trans ((CA_ QZ h).trans (V5 y)))
instance (m d σ : ℕ) : Finite (ji m d σ):=Finite.of_injective Xv JH
lemma zaj {m d σ : ℕ} (hs : σ ≤ d) (hd : d ≤ m) :
   Nat.card (ji m d σ) ≤ 2^(10*m^2+10):=by
 classical
 have j6:=CI_ (@Xv m d σ) JH
 apply j6.trans
 rw [Nat.card_sigma]
 have h0 (v : Yv m d σ) : Nat.card (WH m d σ v) ≤ 2^(5*m^2):=by
   have r : v.1.val ≤ m:=by have:=v.1.isLt;omega
   have n : v.2.1.val ≤ m:=by have:=v.2.1.isLt;omega
   have s:=hs.trans hd
   simp only [WH,Nat.card_prod,Nat.card_fun,Nat.card_fin,V,K,Nat.card_zmod,
     ←pow_mul,←pow_add]
   apply PLR_ (by decide)
   nlinarith only [Nat.mul_le_mul (le_refl m) r,Nat.mul_le_mul (le_refl m) n,
     Nat.mul_le_mul hd r,Nat.mul_le_mul hd s,Nat.mul_le_mul hd n]
 apply (Finset.sum_le_sum (g:=fun _=>2^(5*m^2)) (fun v _=>h0 v)).trans
 rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,nsmul_eq_mul]
 have n : m+1 ≤ 2^m:=Nat.lt_two_pow_self
 have b : Nat.card (Yv m d σ) ≤ 2^(4*m):=by
   simp only [Yv,Nat.card_prod,Nat.card_fin]
   calc
     _ ≤ 2^m*(2^m*(2^m*2^m)):=Nat.mul_le_mul ((Nat.add_le_add_right (hs.trans hd) 1).trans n)
       (Nat.mul_le_mul ((Nat.add_le_add_right hd 1).trans n) (Nat.mul_le_mul n n))
     _=_:=by rw [←pow_add,←pow_add,←pow_add];congr 1;omega
 apply (MLR_ _ b).trans
 rw [←pow_add]
 apply PLR_ (by decide)
 nlinarith only [Nat.le_self_pow (by decide : 2≠0) m]
end xj
end
section
namespace xj
open zk.q1 zW
open zk (V K)
lemma Xw {I:Type} [Finite I] {m d b σ} (E : I→FG_)
   (frames : ∀i,∃(β:zU d b σ) (S:ji m d σ),Nonempty (xX S β.val (E i)))
   (hdb : d+b ≤ m) (hs : σ ≤ d) (hq : σ-1 ≤ b) (sep : ∀i j,Nonempty (E i≃*E j)→i=j) :
   Nat.card I ≤ 2^(xg d b (m-d-b) (σ-1)+13*(m.sqrt+1)*m^2+19*m^2+19):=by
 classical
 letI : Finite (V d→ₗ[K]V b):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI : Finite (jv d b):=Finite.of_injective DFunLike.coe DFunLike.coe_injective
 letI : Finite (zU d b σ):=inferInstanceAs (Finite (Subtype _))
 choose β S H using frames
 let h1 (i:I) : zU d b σ × ji m d σ := (β i,S i)
 let q := σ-1
 let u:=m-d-b
 let P:=d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+9*m^2
 have h0:=xI.xk h1 (2^P) (fun a=>by
   let F:={i:I // h1 i=a}
   have D (i:F) : xX a.2 a.1.val (E i.val):=by
     have eq:=i.property
     have eb : β i.val=a.1:=CA_ Prod.fst eq
     have es : S i.val=a.2:=CA_ Prod.snd eq
     rw [←eb,←es];exact (H i.val).some
   exact Vl (fun i:F=>E i.val) D hdb hq (fun i j e=>SE_ (sep _ _ e)))
 have hd : d ≤ m:=by omega
 have hb : b ≤ m:=by omega
 rw [Nat.card_prod] at h0
 refine h0.trans ((MLR_ _ (Nat.mul_le_mul (Jv hd hb) (zaj hs hd))).trans ?_)
 rw [←pow_add,←pow_add]
 apply PLR_ (by decide)
 dsimp [P,q,u,xg]
 omega
end xj
end
section
namespace zW
open Filter
lemma Vw (C J : ℕ) : ∀ᶠ m:ℕ in atTop,
   J*(13*(m.sqrt+1)*m^2+C*m^2+C+3*m) ≤ m^3:=by
 let B:=J*(29+2*C)
 filter_upwards [eventually_ge_atTop (max 1 (B*B))] with m hm
 have h1 : 1 ≤ m:=(le_max_left _ _).trans hm
 have hs : 1 ≤ m.sqrt:=Nat.le_sqrt.mpr h1
 have h4 : B ≤ m.sqrt:=Nat.le_sqrt.mpr ((le_max_right _ _).trans hm)
 have h2:=(MLR_ m.sqrt h4).trans (Nat.sqrt_le m)
 have h3:=MLR_ (m^2) h2
 have mq : 1 ≤ m^2:=Nat.one_le_pow _ _ h1
 have mq' : m ≤ m^2:=by nlinarith only [MLR_ m h1]
 have h0 : 13*(m.sqrt+1)*m^2+C*m^2+C+3*m ≤ (29+2*C)*m.sqrt*m^2:=by
   have h:=MLR_ (m^2) (MLL_ (16+2*C) hs)
   have c:=MLL_ C mq
   nlinarith only [h,c,mq']
 have h:=MLL_ J h0
 dsimp [B] at h3
 nlinarith only [h3,h]
lemma Z9 (C : ℕ) :
   ∀ᶠ m:ℕ in atTop,
   ∀ {I : Type} [Fintype I] (f : I→ℕ),
     Fintype.card I≤(m+1)^3 →
     (∀i,f i=0 ∨ ∃d b u q,d+b+u=m ∧ q ≤ b ∧ q ≤ d ∧
       ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d) ∧
       f i ≤ 2^(xg d b u q+13*(m.sqrt+1)*m^2+C*m^2+C)) →
     (∑i,f i)^(27*100000000)*2^(m^3) ≤ 2^(2*100000000*m^3):=by
 filter_upwards [Vw C (27*100000000),eventually_ge_atTop 1] with m hm h1
 classical
 intro I _ f card price
 cases isEmpty_or_nonempty I with
 | inl h=>simp
 | inr h =>
   obtain ⟨i,_,h4⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
   have h2 : ∑i,f i ≤ 2^(3*m)*f i:=by
     have h5:=Finset.sum_le_card_nsmul Finset.univ f (f i) h4
     rw [Finset.card_univ,nsmul_eq_mul] at h5
     have h0:=PLL_ (show m+1 ≤ 2^m from Nat.lt_two_pow_self) 3
     rw [←pow_mul,Nat.mul_comm m] at h0
     exact h5.trans (MLR_ _ (card.trans h0))
   rcases price i with zero|⟨d,b,u,q,total,qb,qd,out,pr⟩
   · rw [zero,Nat.mul_zero] at h2
     simp [Nat.le_zero.mp h2]
   · have h3:=yJ h1 total qb qd out
     have h6:=h2.trans (MLL_ _ pr)
     rw [←pow_add] at h6
     apply (MLR_ _ (PLL_ h6 _)).trans
     rw [←pow_mul,←pow_add]
     apply PLR_ (by decide)
     nlinarith only [h3,hm]
end zW
end
section
namespace xj
open z6 vI zW Filter
lemma KL {m : ℕ} (a b : qm (2^m)) (e : Nonempty (zI a ≃* zI b)) : a=b:=by
 apply SE_
 rw [←a.property.choose_spec.2,←b.property.choose_spec.2]
 apply Quotient.sound
 exact ⟨CategoryTheory.InducedCategory.isoMk (F:=FiniteGrp.toGrp)
   (MulEquiv.toGrpIso (X:=(zI a).toGrp) (Y:=(zI b).toGrp) e.some)⟩
lemma YL : ∀ᶠ m:ℕ in atTop,
   (Nat.card {c:qm (2^m) // ¬zG m (z2 c)})^(27*100000000) *
     2^(m^3) ≤ 2^(2*100000000*m^3):=by
 classical
 filter_upwards [Z9 19] with m bound
 let I:={c:qm (2^m) // ¬zG m (z2 c)}
 let J:=Fin (m+1) × Fin (m+1) × Fin (m+1)
 let d (i:I):=z2 i.val
 choose b σ db sd qb frames using fun i:I=>JS i.val
 let h2 (i:I) : J:=(⟨d i,by have:=db i;change d i+b i ≤ m at this;omega⟩,
   ⟨b i,by have:=db i;omega⟩,⟨σ i,by have:=sd i;have:=db i;omega⟩)
 let C (j:J):={i:I // h2 i=j}
 let f (j:J):=Nat.card (C j)
 have h0 : Nat.card I=∑j:J,f j:=by
   rw [←Nat.card_sigma]
   exact (Nat.card_congr (Equiv.sigmaFiberEquiv h2)).symm
 change (Nat.card I)^_*_≤_
 rw [h0]
 apply bound f (by dsimp [J];simp [pow_succ,Nat.mul_assoc])
 intro j
 by_cases hj : Nonempty (C j)
 swap
 · left
   haveI : IsEmpty (C j):=not_nonempty_iff.mp hj
   exact Nat.card_of_isEmpty
 right
 let r:=hj.some.val
 have h1 (i:C j) : d i.val=d r ∧ b i.val=b r ∧ σ i.val=σ r:=by
   have eq:=i.property.trans hj.some.property.symm
   exact ⟨CA_ (fun k:J=>k.1.val) eq,CA_ (fun k:J=>k.2.1.val) eq,CA_ (fun k:J=>k.2.2.val) eq⟩
 have s : σ r ≤ d r:=sd r
 have h3 : d r+b r ≤ m:=db r
 refine ⟨d r,b r,m-d r-b r,σ r-1,by omega,qb r,by omega,r.property,?_⟩
 let e:=(Fintype.equivFin (C j)).symm
 change Nat.card (C j)≤_
 rw [←Nat.card_congr e]
 refine Xw (fun i=>zI (e i).val.val) ?_ h3 s (qb r) ?_
 · intro i
   rw [←(h1 (e i)).1,←(h1 (e i)).2.1,←(h1 (e i)).2.2]
   exact frames (e i).val
 · intro i k h
   exact e.injective (SE_ (SE_ (KL _ _ h)))
end xj
end
namespace xj
open Filter z6 vI
lemma ww : ∀ᶠ m:ℕ in atTop,∀ C : Set (qm (2^m)),
   (∀c∈C,¬zG m (z2 c)) →
   (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3):=by
 classical
 filter_upwards [YL,eventually_ge_atTop (100*100000000)] with m cap hm
 intro C hc
 let X:={c:qm (2^m) // ¬zG m (z2 c)}
 let h2 : C→X:=fun c=>⟨c.val,hc c.val c.property⟩
 have h4 : C.ncard ≤ Nat.card X:=by
   rw [←Nat.card_coe_set_eq]
   exact CI_ h2 (fun _ _ e=>SE_ (CA_ (fun v:X=>v.val) e))
 have h0 : (54+9*m^2)*100000000 ≤ m^3:=by
   have h1 : 1 ≤ m^2:=Nat.one_le_pow _ _ (by omega)
   have h3:=MLR_ (m^2) hm
   nlinarith only [h1,h3]
 apply (Nat.pow_le_pow_iff_left (by decide : 100000000≠0)).mp
 calc
   _=C.ncard^(27*100000000)*2^((54+9*m^2)*100000000):=by
     have z : (4*C.ncard)^27*2^(9*m^2)=C.ncard^27*2^(54+9*m^2):=by
       rw [mul_pow,pow_add]
       rw [Nat.mul_comm (4^27),Nat.mul_assoc]
       rfl
     rw [z,mul_pow,←pow_mul,←pow_mul]
   _ ≤ (Nat.card X)^(27*100000000)*2^(m^3) :=
     Nat.mul_le_mul (PLL_ h4 _) (PLR_ (by decide) h0)
   _ ≤ 2^(2*100000000*m^3):=cap
   _=_:=by rw [←pow_mul];congr 1;ring
end xj
namespace wX
open CategoryTheory Erdos1160
abbrev k3 (d : ℕ):={p : Fin d × Fin d // p.1 ≤ p.2}
lemma JA (d : ℕ) : Fintype.card (k3 d)=d*(d+1) / 2:=by
 classical
 have h1 : Fintype.card (k3 d) =
     (Finset.univ.filter (fun p : Fin d × Fin d=>p.1 ≤ p.2)).card:=by
   rw [Fintype.card_subtype]
 rw [h1]
 have h0 : (Finset.univ.filter (fun p : Fin d × Fin d=>p.1 ≤ p.2)).card =
     ∑ j : Fin d,((Finset.univ.filter (fun p : Fin d × Fin d=>p.1 ≤ p.2)).filter
       (fun p=>p.2=j)).card:=by
   rw [← Finset.card_biUnion]
   · congr 1
     ext p
     simp
   · intro j₁ _ j₂ _ hne
     dsimp only [Function.onFun]
     rw [Finset.disjoint_left]
     intro p hp₁ hp₂
     simp only [Finset.mem_filter] at hp₁ hp₂
     exact hne (hp₁.2.symm.trans hp₂.2)
 rw [h0]
 have h2 : ∀ j : Fin d,
     ((Finset.univ.filter (fun p : Fin d × Fin d=>p.1 ≤ p.2)).filter
       (fun p=>p.2=j)).card=j.val+1:=by
   intro j
   have h5 : (Finset.univ.filter (fun p : Fin d × Fin d=>p.1 ≤ p.2)).filter
       (fun p=>p.2=j)=(Finset.Iic j).image (fun i : Fin d=>(i,j)):=by
     ext ⟨i,j'⟩
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
       Finset.mem_Iic,Prod.mk.injEq]
     constructor
     · rintro ⟨hij,rfl⟩
       exact ⟨i,hij,rfl,rfl⟩
     · rintro ⟨i',hi',rfl,rfl⟩
       exact ⟨hi',rfl⟩
   rw [h5,Finset.card_image_of_injective _ (fun a b h=>(Prod.mk.inj h).1)]
   have h4 : (Finset.Iic j).card=(Finset.range (j.val+1)).card:=by
     refine Finset.card_bij (fun i _=>i.val) ?_ ?_ ?_
     · intro i hi
       simp only [Finset.mem_Iic] at hi
       simp only [Finset.mem_range]
       exact Nat.lt_succ_of_le hi
     · intro i₁ _ i₂ _ h
       exact Fin.ext h
     · intro a ha
       simp only [Finset.mem_range] at ha
       exact ⟨⟨a,Nat.lt_of_lt_of_le ha j.isLt⟩,
         by simp [Finset.mem_Iic,Fin.le_def,Nat.le_of_lt_succ ha],rfl⟩
   rw [h4,Finset.card_range]
 simp_rw [h2]
 have h3 : ∑ j : Fin d,(j.val+1) = ∑ i ∈ Finset.range (d+1),i:=by
   rw [Finset.sum_range_succ']
   simp only [add_zero]
   rw [Fin.sum_univ_eq_sum_range (fun x=>x+1) d]
 rw [h3,Finset.sum_range_id]
 simp [Nat.mul_comm]
abbrev xH (d k : ℕ):=k3 d → (Fin k → ZMod 2)
lemma zad (d k : ℕ) : Fintype.card (xH d k)=2^(k*(d*(d+1) / 2)):=by
 rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,JA,← pow_mul]
lemma JP (a : ZMod 2) : a+a=0:=by
 fin_cases a <;> rfl
lemma jH {n : ℕ} (u : Fin n → ZMod 2) : u+u=0 :=
 funext fun i=>JP (u i)
def ve {d k : ℕ} (B : xH d k) (v₁ v₂ : Fin d → ZMod 2) : Fin k → ZMod 2 :=
 fun r => ∑ p : k3 d,v₁ p.1.1*v₂ p.1.2*B p r
lemma wo {d k : ℕ} (B : xH d k) (v : Fin d → ZMod 2) :
   ve B 0 v=0:=by
 funext r
 simp [ve]
lemma kC {d k : ℕ} (B : xH d k) (v : Fin d → ZMod 2) :
   ve B v 0=0:=by
 funext r
 simp [ve]
lemma KO {d k : ℕ} (B : xH d k) (v₁ v₂ v₃ : Fin d → ZMod 2) :
   ve B (v₁ + v₂) v₃ = ve B v₁ v₃ + ve B v₂ v₃ := by
 funext r
 simp only [ve,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma J6 {d k : ℕ} (B : xH d k) (v₁ v₂ v₃ : Fin d → ZMod 2) :
   ve B v₁ (v₂ + v₃)=ve B v₁ v₂ + ve B v₁ v₃ := by
 funext r
 simp only [ve,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
structure kS {d k : ℕ} (B : xH d k) where
 v : Fin d → ZMod 2
 w : Fin k → ZMod 2
private lemma kS.ext_iff {d k : ℕ} {B : xH d k} {x y : kS B} :
   x=y ↔ x.v=y.v ∧ x.w=y.w:=by
 cases x; cases y; simp
private def kS.equivProd {d k : ℕ} (B : xH d k) :
   kS B ≃ (Fin d → ZMod 2) × (Fin k → ZMod 2) where
 toFun x:=(x.v,x.w)
 invFun p:=⟨p.1,p.2⟩
 left_inv x:=by cases x; rfl
 right_inv p:=by cases p; rfl
private instance za7 {d k : ℕ} (B : xH d k) : Fintype (kS B) :=
 Fintype.ofEquiv _ (kS.equivProd B).symm
lemma zbj {d k : ℕ} (B : xH d k) : Nat.card (kS B)=2^(d+k):=by
 rw [Nat.card_eq_fintype_card,Fintype.card_congr (kS.equivProd B),Fintype.card_prod,
   Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin,pow_add]
private instance zbH {d k : ℕ} (B : xH d k) : Group (kS B) where
 one:=⟨0,0⟩
 mul x y:=⟨x.v+y.v,x.w+y.w+ve B x.v y.v⟩
 inv x:=⟨x.v,x.w+ve B x.v x.v⟩
 mul_assoc x y z:=by
   change (⟨(x.v+y.v)+z.v,
     (x.w+y.w+ve B x.v y.v)+z.w+ve B (x.v+y.v) z.v⟩ : kS B) =
     ⟨x.v+(y.v+z.v),
       x.w+(y.w+z.w+ve B y.v z.v)+ve B x.v (y.v+z.v)⟩
   rw [kS.ext_iff]
   refine ⟨add_assoc _ _ _,?_⟩
   simp only [KO,J6]
   abel
 one_mul x:=by
   change (⟨0+x.v,0+x.w+ve B 0 x.v⟩ : kS B)=x
   rw [kS.ext_iff]
   simp [wo]
 mul_one x:=by
   change (⟨x.v+0,x.w+0+ve B x.v 0⟩ : kS B)=x
   rw [kS.ext_iff]
   simp [kC]
 inv_mul_cancel x:=by
   change (⟨x.v+x.v,(x.w+ve B x.v x.v)+x.w+ve B x.v x.v⟩ : kS B)=⟨0,0⟩
   rw [kS.ext_iff]
   refine ⟨jH x.v,?_⟩
   dsimp only
   have h1 : x.w+ve B x.v x.v+x.w+ve B x.v x.v =
       (x.w+x.w)+(ve B x.v x.v+ve B x.v x.v):=by abel
   rw [h1,jH x.w,jH (ve B x.v x.v),add_zero]
def qr (d : ℕ) (i : Fin d) : Fin d → ZMod 2 :=
 fun t=>if t=i then 1 else 0
def Vq (k : ℕ) (r : Fin k) : Fin k → ZMod 2 :=
 fun s=>if s=r then 1 else 0
lemma wI {d k : ℕ} (B : xH d k) {i j : Fin d} (hij : i ≤ j) :
   ve B (qr d i) (qr d j)=B ⟨(i,j),hij⟩:=by
 funext r
 unfold ve
 rw [Finset.sum_eq_single (⟨(i,j),hij⟩ : k3 d)]
 · simp [qr]
 · intro p _ hp
   have h0 : p.1.1 ≠ i ∨ p.1.2 ≠ j:=by
     by_contra h
     push Not at h
     apply hp
     exact SE_ (Prod.ext h.1 h.2)
   rcases h0 with h1 | h2
   · simp [qr,h1]
   · simp [qr,h2]
 · intro h
   exact absurd (Finset.mem_univ _) h
lemma Zo {d k : ℕ} (B : xH d k) {i j : Fin d} (hij : i < j) :
   ve B (qr d j) (qr d i)=0:=by
 funext r
 unfold ve
 apply Finset.sum_eq_zero
 intro p _
 by_cases h1 : p.1.1=j
 · by_cases h2 : p.1.2=i
   · have h0 : j ≤ i:=h1 ▸ h2 ▸ p.2
     exact absurd (lt_of_lt_of_le hij h0) (lt_irrefl _)
   · simp [qr,h2]
 · simp [qr,h1]
lemma Wg {d k : ℕ} (B : xH d k) (i : Fin d) :
   (⟨qr d i,0⟩ : kS B)*⟨qr d i,0⟩=⟨0,B ⟨(i,i),le_rfl⟩⟩:=by
 change (⟨qr d i+qr d i,0+0+ve B (qr d i) (qr d i)⟩ : kS B)=_
 rw [kS.ext_iff]
 exact ⟨jH _,by simp [wI]⟩
lemma VY {d k : ℕ} (B : xH d k) {i j : Fin d} (hij : i < j) :
   ((⟨qr d j,0⟩ : kS B)*⟨qr d i,0⟩)⁻¹ *
     ((⟨qr d i,0⟩ : kS B)*⟨qr d j,0⟩)=⟨0,B ⟨(i,j),hij.le⟩⟩:=by
 rw [inv_mul_eq_iff_eq_mul]
 change (⟨qr d i+qr d j,0+0+ve B (qr d i) (qr d j)⟩ : kS B) =
   ⟨qr d j+qr d i+0,
     0+0+ve B (qr d j) (qr d i)+B ⟨(i,j),hij.le⟩ +
       ve B (qr d j+qr d i) 0⟩
 rw [kS.ext_iff]
 refine ⟨by dsimp only; rw [add_zero,add_comm],?_⟩
 dsimp only
 rw [wI B hij.le,Zo B hij,kC]
 simp
lemma Ka {d k : ℕ} (B : xH d k) (w₁ w₂ : Fin k → ZMod 2) :
   (⟨0,w₁⟩ : kS B)*⟨0,w₂⟩=⟨0,w₁ + w₂⟩:=by
 change (⟨0+0,w₁ + w₂ + ve B 0 0⟩ : kS B)=_
 rw [kS.ext_iff]
 simp [wo]
lemma kE {d k : ℕ} (B : xH d k) (w : Fin k → ZMod 2) :
   (⟨0,w⟩ : kS B) =
     ((List.finRange k).map fun r =>
       if w r=1 then (⟨0,Vq k r⟩ : kS B) else 1).prod:=by
 have h0 : ∀ l : List (Fin k),l.Nodup →
     (l.map fun r=>if w r=1 then (⟨0,Vq k r⟩ : kS B) else 1).prod =
       ⟨0,fun t=>if t ∈ l then w t else 0⟩:=by
   intro l hl
   induction l with
   | nil =>
     simp only [List.map_nil,List.prod_nil,List.not_mem_nil,↓reduceIte]
     rfl
   | cons a l ih =>
     rw [List.nodup_cons] at hl
     rw [List.map_cons,List.prod_cons,ih hl.2]
     by_cases hwa : w a=1
     · rw [if_pos hwa,Ka,kS.ext_iff]
       refine ⟨rfl,funext fun t => ?_⟩
       simp only [Pi.add_apply,Vq,List.mem_cons]
       by_cases hta : t=a
       · subst hta
         simp [hl.1,hwa]
       · simp [hta]
     · rw [if_neg hwa,one_mul,kS.ext_iff]
       refine ⟨rfl,funext fun t => ?_⟩
       simp only [List.mem_cons]
       by_cases hta : t=a
       · subst hta
         have h1 : w t=0:=by
           generalize hz : w t=z at hwa ⊢
           fin_cases z
           · rfl
           · exact absurd rfl hwa
         simp [hl.1,h1]
       · simp [hta]
 rw [h0 (List.finRange k) (List.nodup_finRange k),kS.ext_iff]
 exact ⟨rfl,funext fun t=>by simp [List.mem_finRange]⟩
def xD (H : Type*) [Group H] : Subgroup H where
 carrier:={c : H | c ∈ Subgroup.center H ∧ c*c=1}
 one_mem' := ⟨Subgroup.one_mem _,mul_one 1⟩
 mul_mem' {a b} ha hb:=by
   refine ⟨Subgroup.mul_mem _ ha.1 hb.1,?_⟩
   have hba : b*a=a*b:=Subgroup.mem_center_iff.mp ha.1 b
   calc
     a*b*(a*b)=a*(b*a)*b:=by group
     _=a*(a*b)*b:=by rw [hba]
     _=(a*a)*(b*b):=by group
     _=1:=by rw [ha.2,hb.2,mul_one]
 inv_mem' {a} ha:=by
   have hinv : a⁻¹ = a:=inv_eq_of_mul_eq_one_right ha.2
   rw [hinv]
   exact ha
private instance YH (H : Type*) [Group H] : (xD H).Normal where
 conj_mem n hn g:=by
   have hgn : g*n=n*g:=Subgroup.mem_center_iff.mp hn.1 g
   have hconj : g*n*g⁻¹ = n:=by rw [hgn,mul_inv_cancel_right]
   rw [hconj]
   exact hn
lemma jh {d k : ℕ} (B : xH d k) (w : Fin k → ZMod 2) :
   (⟨0,w⟩ : kS B) ∈ xD (kS B):=by
 refine ⟨Subgroup.mem_center_iff.mpr fun x => ?_,?_⟩
 · change (⟨x.v+0,x.w+w+ve B x.v 0⟩ : kS B)=⟨0+x.v,w+x.w+ve B 0 x.v⟩
   rw [kS.ext_iff]
   simp [wo,kC,add_comm]
 · rw [Ka,jH]
   rfl
lemma kg {G H : Type*} [Group G] [Group H] (φ : G ≃* H)
   {x : G} (hx : x ∈ xD G) : φ x ∈ xD H:=by
 refine ⟨Subgroup.mem_center_iff.mpr fun y => ?_,?_⟩
 · have h:=Subgroup.mem_center_iff.mp hx.1 (φ.symm y)
   have h' := CA_ φ h
   simp only [map_mul,MulEquiv.apply_symm_apply] at h'
   exact h'
 · rw [← map_mul,hx.2,map_one]
lemma Zp {H : Type*} [Group H] (x : H) {c : H}
   (hc : c ∈ xD H) : (x*c)*(x*c)=x*x:=by
 have h0 : x*c=c*x:=Subgroup.mem_center_iff.mp hc.1 x
 calc
   x*c*(x*c)=x*(c*x)*c:=by group
   _=x*(x*c)*c:=by rw [← h0]
   _=x*x*(c*c):=by group
   _=x*x:=by rw [hc.2,mul_one]
lemma ya {H : Type*} [Group H] (x y : H) {c₁ c₂ : H}
   (hc₁ : c₁ ∈ xD H) (hc₂ : c₂ ∈ xD H) :
   ((y*c₂)*(x*c₁))⁻¹ * ((x*c₁)*(y*c₂))=(y*x)⁻¹ * (x*y):=by
 rw [inv_mul_eq_iff_eq_mul]
 have h1 : ∀ z : H,z*c₁ = c₁ * z:=fun z=>Subgroup.mem_center_iff.mp hc₁.1 z
 have h2 : ∀ z : H,z*c₂ = c₂ * z:=fun z=>Subgroup.mem_center_iff.mp hc₂.1 z
 have h0 : (y*c₂)*(x*c₁)=(c₂ * c₁)*(y*x):=by
   calc
     (y*c₂)*(x*c₁)=(c₂ * y)*(c₁ * x):=by rw [h2 y,h1 x]
     _=c₂ * (y*c₁)*x:=by group
     _=c₂ * (c₁ * y)*x:=by rw [h1 y]
     _=(c₂ * c₁)*(y*x):=by group
 have h3 : (x*c₁)*(y*c₂)=(c₂ * c₁)*(x*y):=by
   calc
     (x*c₁)*(y*c₂)=(c₁ * x)*(c₂ * y):=by rw [h1 x,h2 y]
     _=c₁ * (x*c₂)*y:=by group
     _=c₁ * (c₂ * x)*y:=by rw [h2 x]
     _=(c₁ * c₂)*(x*y):=by group
     _=(c₂ * c₁)*(x*y):=by rw [← h2 c₁]
 rw [h0,h3]
 group
open scoped Classical in
lemma KU {d k : ℕ} (hkd : k ≤ d) (H : FG_)
   (hHcard : Nat.card H=2^(d+k)) :
   (Finset.univ.filter fun B : xH d k=>Nonempty (kS B ≃* H)).card ≤
     2^(d^2+k^2):=by
 set F : Finset (xH d k):=Finset.univ.filter fun B : xH d k=>Nonempty (kS B ≃* H)
 by_cases hne : F.Nonempty
 · obtain ⟨he,h6⟩:=hne
   simp only [F,Finset.mem_filter,Finset.mem_univ,true_and] at h6
   obtain ⟨φ₀⟩:=h6
   let A : Subgroup H:=xD H
   have h7 : Function.Injective (fun w : Fin k → ZMod 2 =>
       (⟨φ₀ ⟨0,w⟩,kg φ₀ (jh he w)⟩ : A)):=by
     intro w₁ w₂ h
     have h' : φ₀ ⟨0,w₁⟩ = φ₀ ⟨0,w₂⟩:=CA_ Subtype.val h
     have h'' := φ₀.injective h'
     exact (kS.ext_iff.mp h'').2
   have hj : 2^k ≤ Nat.card A:=by
     have hc:=CI_ _ h7
     have hw : Nat.card (Fin k → ZMod 2)=2^k:=by
       rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
     rwa [hw] at hc
   have Wb : Nat.card (H ⧸ A)*Nat.card A=2^(d+k):=by
     rw [← hHcard]
     have ha:=Subgroup.card_mul_index A
     rw [Subgroup.index_eq_card] at ha
     rw [mul_comm]
     exact ha
   have hb : Nat.card (H ⧸ A) ≤ 2^d:=by
     have hf : Nat.card (H ⧸ A)*2^k ≤ 2^d*2^k:=by
       calc
         Nat.card (H ⧸ A)*2^k ≤ Nat.card (H ⧸ A)*Nat.card A :=
           MLL_ _ hj
         _=2^(d+k):=Wb
         _=2^d*2^k:=pow_add 2 d k
     exact Nat.le_of_mul_le_mul_right hf (by positivity)
   let _ : Fintype H:=Fintype.ofFinite H
   let _ : Fintype A:=Fintype.ofFinite A
   let _ : Fintype (H ⧸ A):=Fintype.ofFinite (H ⧸ A)
   let hg (x : F) : (Fin d → H ⧸ A) × (Fin k → A) :=
     let φ : kS x.1 ≃* H:=(Finset.mem_filter.mp x.2).2.some
     (fun i=>QuotientGroup.mk (φ ⟨qr d i,0⟩),
      fun r=>⟨φ ⟨0,Vq k r⟩,kg φ (jh x.1 _)⟩)
   have h1 : Function.Injective hg:=by
     intro x₁ x₂ heq
     apply SE_
     set φ₁ : kS x₁.1 ≃* H:=(Finset.mem_filter.mp x₁.2).2.some
     set φ₂ : kS x₂.1 ≃* H:=(Finset.mem_filter.mp x₂.2).2.some
     have h9 : ∀ i : Fin d,
         (QuotientGroup.mk (φ₁ ⟨qr d i,0⟩) : H ⧸ A) =
           QuotientGroup.mk (φ₂ ⟨qr d i,0⟩) :=
       fun i=>CF_ (CA_ Prod.fst heq) i
     have hn : ∀ r : Fin k,φ₁ ⟨0,Vq k r⟩ = φ₂ ⟨0,Vq k r⟩ :=
       fun r=>CA_ Subtype.val (CF_ (CA_ Prod.snd heq) r)
     have hi : ∀ w : Fin k → ZMod 2,φ₁ ⟨0,w⟩ = φ₂ ⟨0,w⟩:=by
       intro w
       rw [kE x₁.1 w,kE x₂.1 w,map_list_prod,map_list_prod]
       congr 1
       simp only [List.map_map]
       refine List.map_congr_left fun r _ => ?_
       dsimp only [Function.comp_apply]
       by_cases hwr : w r=1
       · rw [if_pos hwr,if_pos hwr,hn r]
       · rw [if_neg hwr,if_neg hwr,map_one,map_one]
     have h0 : ∀ i : Fin d,∃ c ∈ A,φ₂ ⟨qr d i,0⟩ = φ₁ ⟨qr d i,0⟩*c:=by
       intro i
       have hq:=QuotientGroup.eq.mp (h9 i)
       refine ⟨(φ₁ ⟨qr d i,0⟩)⁻¹ * φ₂ ⟨qr d i,0⟩,hq,?_⟩
       group
     funext p
     rcases p with ⟨⟨i,j⟩,hij⟩
     dsimp only at hij
     have h4 : φ₁ ⟨0,x₁.1 ⟨(i,j),hij⟩⟩ = φ₁ ⟨0,x₂.1 ⟨(i,j),hij⟩⟩:=by
       rw [hi (x₂.1 ⟨(i,j),hij⟩)]
       rcases eq_or_lt_of_le hij with rfl | hlt
       · obtain ⟨c,hc,hm⟩:=h0 i
         rw [← Wg x₁.1 i,← Wg x₂.1 i,map_mul,map_mul,hm,
           Zp _ hc]
       · obtain ⟨hl,hd,ho⟩:=h0 i
         obtain ⟨hh,h8,hk⟩:=h0 j
         rw [← VY x₁.1 hlt,← VY x₂.1 hlt,
           map_mul,map_inv,map_mul,map_mul,
           map_mul,map_inv,map_mul,map_mul,
           ho,hk,ya _ _ hd h8]
     exact (kS.ext_iff.mp (φ₁.injective h4)).2
   have h2 : F.card ≤ Nat.card ((Fin d → H ⧸ A) × (Fin k → A)):=by
     have h:=CI_ hg h1
     rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at h
   have h3 : Nat.card ((Fin d → H ⧸ A) × (Fin k → A)) ≤ 2^(d^2+k^2):=by
     rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
     set q:=Nat.card (H ⧸ A)
     set a:=Nat.card A
     have h5 : q^d*a^k=q^(d - k)*(q*a)^k:=by
       rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hkd]
     rw [h5,Wb]
     calc
       q^(d - k)*(2^(d+k))^k
           ≤ (2^d)^(d - k)*(2^(d+k))^k :=
         MLR_ _ (PLL_ hb _)
       _=2^(d*(d - k)+(d+k)*k):=by
         rw [← pow_mul,← pow_mul,← pow_add]
       _=2^(d^2+k^2):=by
         congr 1
         zify [hkd]
         ring
   exact h2.trans h3
 · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
   exact Nat.zero_le _
lemma zbe (m : ℕ) (hm : 3 ≤ m) :
   let k:=(m+2) / 3
   let d:=m - k
   2*m^3+27*(d^2+k^2) ≤ 27*(k*(d*(d+1) / 2))+12*m^2:=by
 intro k d
 set q:=m / 3
 set r:=m % 3
 have h0 : m=3*q+r:=(Nat.div_add_mod m 3).symm
 have hr : r < 3:=Nat.mod_lt m (by decide)
 have hq : 1 ≤ q:=by omega
 interval_cases r
 · have hk : k=q:=by dsimp [k]; omega
   have hd : d=2*q:=by dsimp [d]; omega
   have h1 : d*(d+1) / 2=q*(2*q+1):=by
     rw [hd]
     have : 2*q*(2*q+1)=2*(q*(2*q+1)):=by ring
     omega
   rw [h1,h0,hk,hd]
   nlinarith
 · have hk : k=q+1:=by dsimp [k]; omega
   have hd : d=2*q:=by dsimp [d]; omega
   have h1 : d*(d+1) / 2=q*(2*q+1):=by
     rw [hd]
     have : 2*q*(2*q+1)=2*(q*(2*q+1)):=by ring
     omega
   rw [h1,h0,hk,hd]
   nlinarith
 · have hk : k=q+1:=by dsimp [k]; omega
   have hd : d=2*q+1:=by dsimp [d]; omega
   have h1 : d*(d+1) / 2=(2*q+1)*(q+1):=by
     rw [hd]
     have : (2*q+1)*(2*q+1+1)=2*((2*q+1)*(q+1)):=by ring
     omega
   rw [h1,h0,hk,hd]
   nlinarith
lemma zbA : ∀ m : ℕ,3 ≤ m → 2^(2*m^3) ≤ Erdos1160.g (2^m)^27*2^(12*m^2):=by
 classical
 intro m hm
 let k:=(m+2) / 3
 let d:=m - k
 have hd : d+k=m:=by dsimp [k,d]; omega
 have he : k ≤ d:=by dsimp [k,d]; omega
 let S : Set (Quotient (isIsomorphicSetoid FG_)) :=
   Quotient.mk (isIsomorphicSetoid FG_) '' {G : FG_ | Nat.card G=2^m}
 let h0 := ↥S
 let h3 (i : h0) : FG_:=i.property.choose
 have h1 (i : h0) :
     Nat.card (h3 i)=2^m ∧
       Quotient.mk (isIsomorphicSetoid FG_) (h3 i)=i.val :=
   i.property.choose_spec
 have h5 : S.Finite:=by
   change Finite h0
   let _ (i : h0) : Fintype (h3 i):=Fintype.ofFinite _
   let e (i : h0) : h3 i ≃ Fin (2^m) :=
     Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,(h1 i).1])
   let hc (i : h0) (a b : Fin (2^m)):=e i ((e i).symm a*(e i).symm b)
   apply Finite.of_injective hc
   intro i j h
   let u:=(e i).trans (e j).symm
   have h4 : h3 i ≃* h3 j :=
     { toEquiv:=u
       map_mul' := fun x y=>by
         apply (e j).injective
         have hh:=CF_ (CF_ h (e i x)) (e i y)
         simpa [hc,u] using hh }
   apply SE_
   rw [← (h1 i).2,← (h1 j).2]
   exact Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp)
     (MulEquiv.toGrpIso (X:=(h3 i).toGrp) (Y:=(h3 j).toGrp) h4)⟩
 let _ : Fintype h0:=h5.fintype
 have h6 : g (2^m)=Fintype.card h0:=by
   change S.ncard=Fintype.card ↥S
   rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
 let ha (B : xH d k) : h0 :=
   ⟨Quotient.mk (isIsomorphicSetoid FG_) (FiniteGrp.of (kS B)),
     FiniteGrp.of (kS B),by change Nat.card (kS B)=2^m; rw [zbj,hd],rfl⟩
 have h2 : Fintype.card (xH d k) ≤ Fintype.card h0*2^(d^2+k^2):=by
   calc
     Fintype.card (xH d k)
         = (Finset.univ : Finset (xH d k)).card:=rfl
     _ = ∑ i : h0,(Finset.univ.filter fun B : xH d k=>ha B=i).card:=by
         rw [Finset.card_eq_sum_card_fiberwise (f:=ha) (t:=Finset.univ)
           (fun _ _=>Finset.mem_univ _)]
     _ ≤ ∑ i : h0,2^(d^2+k^2):=by
         refine Finset.sum_le_sum fun i _ => ?_
         have h9 : (Finset.univ.filter fun B : xH d k=>ha B=i) ⊆
             (Finset.univ.filter fun B : xH d k=>Nonempty (kS B ≃* h3 i)):=by
           intro B hB
           simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hB ⊢
           have hq : Quotient.mk (isIsomorphicSetoid FG_) (FiniteGrp.of (kS B)) =
               Quotient.mk (isIsomorphicSetoid FG_) (h3 i):=by
             have hb:=CA_ Subtype.val hB
             exact hb.trans (h1 i).2.symm
           obtain ⟨v⟩:=Quotient.exact hq
           exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso v)⟩
         exact (Finset.card_le_card h9).trans
           (KU he (h3 i) (by rw [(h1 i).1,hd]))
     _=Fintype.card h0*2^(d^2+k^2):=by
         simp
 rw [zad,← h6] at h2
 have hf : 2^(27*(k*(d*(d+1) / 2))) ≤
     g (2^m)^27*2^(27*(d^2+k^2)):=by
   calc
     2^(27*(k*(d*(d+1) / 2)))
         = (2^(k*(d*(d+1) / 2)))^27:=by rw [← pow_mul,mul_comm]
     _ ≤ (g (2^m)*2^(d^2+k^2))^27:=PLL_ h2 27
     _=g (2^m)^27*2^(27*(d^2+k^2)):=by
         rw [mul_pow,← pow_mul,mul_comm (d^2+k^2) 27]
 have h8:=zbe m hm
 have h7 : 2^(2*m^3)*2^(27*(d^2+k^2)) ≤
     (g (2^m)^27*2^(12*m^2))*2^(27*(d^2+k^2)):=by
   calc
     2^(2*m^3)*2^(27*(d^2+k^2))
         = 2^(2*m^3+27*(d^2+k^2)):=(pow_add _ _ _).symm
     _ ≤ 2^(27*(k*(d*(d+1) / 2))+12*m^2) :=
         PLR_ (by decide) h8
     _=2^(27*(k*(d*(d+1) / 2)))*2^(12*m^2):=pow_add _ _ _
     _ ≤ (g (2^m)^27*2^(27*(d^2+k^2)))*2^(12*m^2) :=
         MLR_ _ hf
     _=(g (2^m)^27*2^(12*m^2))*2^(27*(d^2+k^2)):=by ring
 exact Nat.le_of_mul_le_mul_right h7 (by positivity)
end wX
lemma Z3 :
   ∀ᶠ m : ℕ in Filter.atTop,
     ({c : z6.qm (2^m) |
         vI.zG m (vI.z2 c)}ᶜ :
       Set (z6.qm (2^m))).ncard^27 ≤
       2^(2*m^3+216*(m+1)^2):=by
 classical
 filter_upwards [xj.ww] with m bound
 let C : Set (z6.qm (2^m)) :=
   {c | ¬ vI.zG m (vI.z2 c)}
 change C.ncard^27 ≤ 2^(2*m^3+216*(m+1)^2)
 have hs:=bound C (fun _ h=>h)
 have h1 : C.ncard ≤ 4*C.ncard:=by omega
 have h0 : 0 < (2 : ℕ)^(9*m^2):=Nat.two_pow_pos _
 calc C.ncard^27 ≤ (4*C.ncard)^27:=PLL_ h1 _
   _ ≤ (4*C.ncard)^27*2^(9*m^2):=Nat.le_mul_of_pos_right _ h0
   _ ≤ 2^(2*m^3):=hs
   _ ≤ _:=PLR_ (by decide) (Nat.le_add_right ..)
lemma WY {X : Type*} (C : Set X) {E : ℕ}
   (hc : C.ncard^27 ≤ 2^E) (hx : Cᶜ.ncard^27 ≤ 2^E) : (Nat.card X)^27 ≤ 2^(E+27):=by
 classical
 have h0 : Nat.card X ≤ C.ncard+Cᶜ.ncard:=by
   simpa only [Set.union_compl_self,Set.ncard_univ] using Set.ncard_union_le C Cᶜ
 let v:=max C.ncard Cᶜ.ncard
 have hv : v^27 ≤ 2^E:=by
   rcases le_total C.ncard Cᶜ.ncard with h | h
   · simpa only [v,max_eq_right h] using hx
   · simpa only [v,max_eq_left h] using hc
 have h1 : Nat.card X ≤ 2*v:=by
   have hl : C.ncard ≤ v:=le_max_left _ _
   have hr : Cᶜ.ncard ≤ v:=le_max_right _ _
   omega
 calc _ ≤ (2*v)^27:=PLL_ h1 _
   _=2^27*v^27:=mul_pow ..
   _ ≤ 2^27*2^E:=MLL_ _ hv
   _=_:=by rw [← pow_add,Nat.add_comm]
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  have ev : ∀ᶠ m : ℕ in Filter.atTop,Erdos1160.g (2 ^ m) ^ 27 ≤ 2 ^ (2 * m ^ 3 + 243 * (m + 1) ^ 2) := by
    filter_upwards [wG.Qw,Z3] with m hc hx
    have hsum := WY _ hc hx
    change Nat.card (z6.qm (2 ^ m)) ^ 27 ≤ _
    exact hsum.trans (Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le m]))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ev
  let K := ∑ j ∈ Finset.range N,Erdos1160.g (2 ^ j) ^ 27
  let B := 243 + K
  have upper (a : ℕ) : Erdos1160.g (2 ^ a) ^ 27 ≤ 2 ^ (2 * a ^ 3 + B * (a + 1) ^ 2) := by
    by_cases ha : N ≤ a
    · exact (hN a ha).trans (Nat.pow_le_pow_right (by decide) (by dsimp [B]; nlinarith))
    · have hsmall : Erdos1160.g (2 ^ a) ^ 27 ≤ K := Finset.single_le_sum (f := fun j => Erdos1160.g (2 ^ j) ^ 27)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpositive : 1 ≤ (a + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
      have cost : K ≤ B * (a + 1) ^ 2 := (by dsimp [B]; omega : K ≤ B).trans
        (by simpa using Nat.mul_le_mul_left B hpositive)
      have hg : Erdos1160.g (2 ^ a) ^ 27 ≤ 2 ^ (Erdos1160.g (2 ^ a) ^ 27) := Nat.le_of_lt Nat.lt_two_pow_self
      exact hg.trans (Nat.pow_le_pow_right (by decide) (hsmall.trans (cost.trans (Nat.le_add_left ..))))
  refine ⟨B + 12,fun a m hm ham => ?_⟩
  have ha := Nat.pow_le_pow_left (show a + 1 ≤ m + 1 by omega) 2
  have hm' := Nat.pow_le_pow_left (show m ≤ m + 1 by omega) 2
  calc 2 ^ (2 * m ^ 3) * Erdos1160.g (2 ^ a) ^ 27
      ≤ (Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) * 2 ^ (2 * a ^ 3 + B * (a + 1) ^ 2) :=
        Nat.mul_le_mul (wX.zbA m hm) (upper a)
    _ = Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2 + (2 * a ^ 3 + B * (a + 1) ^ 2)) := by simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (by nlinarith only [Nat.mul_le_mul_left B ha,Nat.mul_le_mul_left 12 hm']))
