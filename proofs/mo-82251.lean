import OMAStatements.S_mo_82251
import Mathlib

open CategoryTheory Opposite Simplicial

namespace MO82251
universe v' u'

structure A : Type u' where
  down : Fin 4

instance : Category.{v'} A.{u'} where
  Hom i j := ULift.{v'} (PLift (i.down.val / 2 = j.down.val / 2))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

instance : Groupoid.{v'} A.{u'} where
  inv f := ⟨⟨f.down.down.symm⟩⟩

structure B : Type u' where
  down : Fin 3

instance : Category.{v'} B.{u'} where
  Hom _ _ := ULift.{v'} PUnit
  id _ := ⟨PUnit.unit⟩
  comp _ _ := ⟨PUnit.unit⟩

instance : Groupoid.{v'} B.{u'} where
  inv _ := ⟨PUnit.unit⟩

def g : Fin 4 → Fin 3 := ![0, 1, 1, 2]

def F : A.{u'} ⥤ B.{u'} where
  obj i := ⟨g i.down⟩
  map _ := ⟨PUnit.unit⟩

def a (i j : Fin 4) (h : i.val / 2 = j.val / 2) : (⟨i⟩ : A.{u'}) ⟶ ⟨j⟩ := ⟨⟨h⟩⟩

theorem comp2 {E : Type*} [Category E] (G H : B.{u'} ⥤ E)
    {x y z : B.{u'}} (f₁ : x ⟶ y) (f₂ : y ⟶ z) (f : x ⟶ z)
    (hx : G.obj x = H.obj x) (hy : G.obj y = H.obj y) (hz : G.obj z = H.obj z)
    (h1 : G.map f₁ = eqToHom hx ≫ H.map f₁ ≫ eqToHom hy.symm)
    (h2 : G.map f₂ = eqToHom hy ≫ H.map f₂ ≫ eqToHom hz.symm) :
    G.map f = eqToHom hx ≫ H.map f ≫ eqToHom hz.symm := by
  have e : f = f₁ ≫ f₂ := rfl
  rw [e, G.map_comp, H.map_comp, h1, h2]
  simp

theorem key {E : Type*} [Category E] (G H : B.{u'} ⥤ E) (h : (F : A.{u'} ⥤ B.{u'}) ⋙ G = F ⋙ H) : G = H := by
  have c := fun (i j : Fin 4) (hij : i.val / 2 = j.val / 2) => Functor.congr_hom h (a i j hij)
  have o := fun (i : Fin 4) => Functor.congr_obj h ⟨i⟩
  have m01 : ∀ f : (⟨0⟩ : B.{u'}) ⟶ ⟨1⟩, G.map f = eqToHom (o 0) ≫ H.map f ≫ eqToHom (o 1).symm :=
    fun _ => c 0 1 rfl
  have m10 : ∀ f : (⟨1⟩ : B.{u'}) ⟶ ⟨0⟩, G.map f = eqToHom (o 1) ≫ H.map f ≫ eqToHom (o 0).symm :=
    fun _ => c 1 0 rfl
  have m12 : ∀ f : (⟨1⟩ : B.{u'}) ⟶ ⟨2⟩, G.map f = eqToHom (o 2) ≫ H.map f ≫ eqToHom (o 3).symm :=
    fun _ => c 2 3 rfl
  have m21 : ∀ f : (⟨2⟩ : B.{u'}) ⟶ ⟨1⟩, G.map f = eqToHom (o 3) ≫ H.map f ≫ eqToHom (o 2).symm :=
    fun _ => c 3 2 rfl
  fapply CategoryTheory.Functor.ext
  · rintro ⟨x⟩
    obtain ⟨_ | _ | _ | _, hx⟩ := x
    · exact o 0
    · exact o 1
    · exact o 3
    · omega
  · rintro ⟨x⟩ ⟨y⟩ f
    obtain ⟨_ | _ | _ | _, hx⟩ := x <;> obtain ⟨_ | _ | _ | _, hy⟩ := y <;> try omega
    · exact c 0 0 rfl
    · exact c 0 1 rfl
    · exact comp2 G H (y := ⟨1⟩) ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ f (o 0) (o 1) (o 3) (m01 _) (m12 _)
    · exact c 1 0 rfl
    · exact c 1 1 rfl
    · exact c 2 3 rfl
    · exact comp2 G H (y := ⟨1⟩) ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ f (o 3) (o 1) (o 0) (m21 _) (m10 _)
    · exact c 3 2 rfl
    · exact c 3 3 rfl

theorem epiGrpd : Epi (C := Grpd.{v', u'}) (X := Grpd.of A.{u'}) (Y := Grpd.of B.{u'}) F :=
  ⟨fun G H h => key G H h⟩

theorem epiCat : Epi (C := Cat.{v', u'}) (X := Cat.of A.{u'}) (Y := Cat.of B.{u'}) F.toCatHom :=
  ⟨fun G H h => Cat.Hom.ext (key G.toFunctor H.toFunctor (congrArg Cat.Hom.toFunctor h))⟩

theorem not_surj : ¬ Function.Surjective ((nerveMap (F : A.{u'} ⥤ B.{u'})).app (op ⦋1⦌)) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (ComposableArrows.mk₁ (X₀ := (⟨0⟩ : B.{u'})) (X₁ := ⟨2⟩) ⟨PUnit.unit⟩)
  have h0 := congrArg (fun y : ComposableArrows B.{u'} 1 => (y.obj 0).down) hx
  have h1 := congrArg (fun y : ComposableArrows B.{u'} 1 => (y.obj 1).down) hx
  have hm := (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).down.down
  change g (x.obj 0).down = 0 at h0
  change g (x.obj 1).down = 2 at h1
  revert h0 h1 hm
  generalize x.obj 0 = p
  generalize x.obj 1 = q
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  revert p q
  decide

theorem grpd_part : ¬ (Grpd.forgetToCat.{v', u'} ⋙ nerveFunctor.{v', u'}).IsLeftAdjoint := by
  intro h
  have hE : Epi ((Grpd.forgetToCat.{v', u'} ⋙ nerveFunctor.{v', u'}).map
      (X := Grpd.of A.{u'}) (Y := Grpd.of B.{u'}) F) := by
    have : Epi (C := Grpd.{v', u'}) (X := Grpd.of A.{u'}) (Y := Grpd.of B.{u'}) F := epiGrpd
    have := Functor.preservesEpimorphisms_of_isLeftAdjoint
      (Grpd.forgetToCat.{v', u'} ⋙ nerveFunctor.{v', u'})
    exact Functor.map_epi _ _
  rw [NatTrans.epi_iff_epi_app] at hE
  have h1 := hE (op ⦋1⦌)
  rw [epi_iff_surjective] at h1
  exact not_surj h1

theorem cat_part : ¬ (nerveFunctor.{v', u'}).IsLeftAdjoint := by
  intro h
  have hE : Epi (nerveFunctor.{v', u'}.map
      (X := Cat.of A.{u'}) (Y := Cat.of B.{u'}) F.toCatHom) := by
    have : Epi (C := Cat.{v', u'}) (X := Cat.of A.{u'}) (Y := Cat.of B.{u'}) F.toCatHom := epiCat
    have := Functor.preservesEpimorphisms_of_isLeftAdjoint nerveFunctor.{v', u'}
    exact Functor.map_epi _ _
  rw [NatTrans.epi_iff_epi_app] at hE
  have h1 := hE (op ⦋1⦌)
  rw [epi_iff_surjective] at h1
  exact not_surj h1

end MO82251

theorem OMA.solution : type_of% @OMA.S_mo_82251.main :=
  ⟨MO82251.grpd_part, MO82251.cat_part⟩

