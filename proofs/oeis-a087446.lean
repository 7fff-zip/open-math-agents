import OMAStatements.S_oeis_a087446

namespace OMA.S_oeis_a087446

open Finset

private def H (b t : ℤ) (p : Pt) : Prop :=
  b≤p.1 ∧ p.1≤t ∧ b≤p.2 ∧ p.2≤t ∧ b≤p.1+p.2 ∧ p.1+p.2≤t

private def profile (r : ℕ) (u v : Pt → Prop) : Prop :=
  (∀ x y, (ball r).1 x y ↔ u (x,y)) ∧ (∀ x y, (ball r).2 x y ↔ v (x,y))

private lemma advance {r u v u' v'} (h : profile r u v)
    (hu : ∀ x y, (u (x,y) ∨ v (x,y) ∨ v (x-1,y) ∨ v (x,y-1)) ↔ u' (x,y))
    (hv : ∀ x y, (v (x,y) ∨ u (x,y) ∨ u (x+1,y) ∨ u (x,y+1)) ↔ v' (x,y)) :
    profile (r+1) u' v' := by
  constructor
  · intro x y; simpa [ball,h.1,h.2] using hu x y
  · intro x y; simpa [ball,h.1,h.2] using hv x y

private lemma profiles (k : ℕ) :
    profile (2*k) (H (-k) k) (H (-k) (k-1)) ∧
    profile (2*k+1) (H (-k) k) (H (-k-1) k) := by
  have first (j : ℕ) (h : profile (2*j) (H (-j) j) (H (-j) (j-1))) :
      profile (2*j+1) (H (-j) j) (H (-j-1) j) := by
    apply advance h <;> intro x y <;> dsimp [H] <;> omega
  induction k with
  | zero =>
    have h : profile 0 (H 0 0) (H 0 (-1)) := by
      constructor
      · intro x y
        change (x=0 ∧ y=0) ↔ H 0 0 (x,y)
        constructor
        · rintro ⟨rfl,rfl⟩; norm_num [H]
        · intro z; dsimp [H] at z; omega
      · intro x y
        change False ↔ H 0 (-1) (x,y)
        constructor
        · exact False.elim
        · intro z; dsimp [H] at z; omega
    exact ⟨h, first 0 h⟩
  | succ k ih =>
    have h : profile (2*(k+1)) (H (-(k+1:ℕ)) (k+1)) (H (-(k+1:ℕ)) ((k+1:ℕ)-1 : ℤ)) := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      apply advance ih.2 <;> intro x y <;> dsimp [H] <;> omega
    exact ⟨h,first _ h⟩

private def Patch (U D : Finset Pt) (b t : ℤ) : Prop :=
  (∀ p, p ∈ U ↔ H b t p) ∧ (∀ p, p ∈ D ↔ H b (t-1) p)

private lemma patches (k : ℕ) :
    Patch (centers (2*k) true) (centers (2*k) false) (-(k:ℤ)) k ∧
    Patch (centers (2*k+1) true) (centers (2*k+1) false) (-(k:ℤ)) (k+1) := by
  have a := (profiles k).1
  have b := (profiles k).2
  constructor <;> constructor <;> rintro ⟨x,y⟩ <;>
    simp [centers,a.1,a.2,b.1,b.2,H] <;> omega

private lemma full_box {U D b t} (h : Patch U D b t) (p : Pt) :
    full U D p ↔ (b+1≤p.1 ∧ p.1≤t-1 ∧ b+1≤p.2 ∧ p.2≤t-1 ∧ b+2≤p.1+p.2 ∧ p.1+p.2≤t) := by
  simp only [full,Fin.forall_fin_succ,h.1,h.2]
  simp [H,base,sh]; omega

private lemma all_down {U D b t} (h : Patch U D b t) (v : Pt) (hv : v ∈ D) (i : Dir) :
    v+sh i ∈ U := by
  rw [h.2] at hv
  rw [h.1]
  fin_cases i <;> simp [sh,H] at * <;> omega

end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446

private abbrev route (U D : Finset Pt) := Relation.ReflTransGen (emptyStep U D)

private lemma neighbor_route {U D : Finset Pt} (u : Pt) (i : Dir)
    (hu : u ∉ U) (hd : downAt u i ∉ D) :
    route U D (.up u) (.down (downAt u i)) ∧ route U D (.down (downAt u i)) (.up u) := by
  have sq : ¬covered U D (.passage u i) := fun m => hu m.1
  have a : incidence (.passage u i) (.up u) := rfl
  have b : incidence (.passage u i) (.down (downAt u i)) := rfl
  constructor
  · exact (Relation.ReflTransGen.single ⟨hu,sq,Or.inr a⟩).tail ⟨sq,hd,Or.inl b⟩
  · exact (Relation.ReflTransGen.single ⟨hd,sq,Or.inr b⟩).tail ⟨sq,hu,Or.inl a⟩

private lemma exterior_pre {U D a b}
    (h : emptyStep U D a b) (hb : Exterior U D b) : Exterior U D a := by
  refine ⟨h.1,fun M => ?_⟩
  obtain ⟨t,r,z⟩ := hb.2 M
  exact ⟨t,r.head h,z⟩

private inductive Axis | x | y | xy

private def height : Axis → Pt → ℤ
  | .x,p => p.1
  | .y,p => p.2
  | .xy,p => p.1+p.2

private def towards : Axis → Dir | .x | .xy => 1 | .y => 2

private lemma height_move (a : Axis) (p : Pt) :
    height a (p+sh (towards a)) = height a p + 1 ∧
    height a (p-sh (towards a)) = height a p - 1 := by
  cases a <;> simp [height,sh,towards]
  omega

private lemma height_mem {b t p} (h : H b t p) (a : Axis) :
    b ≤ height a p ∧ height a p ≤ t := by
  cases a <;> dsimp [height] <;> unfold H at h <;> omega

private lemma missing {b t p} (h : ¬ H b t p) :
    ∃ a : Axis, height a p < b ∨ t < height a p := by
  by_contra! hn
  apply h
  have hx := hn .x
  have hy := hn .y
  have hz := hn .xy
  exact ⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2⟩

private lemma abs_height (a : Axis) (p : Pt) :
    |height a p| ≤ |p.1| + |p.2| := by
  cases a
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact abs_add_le _ _

private lemma walk_escape {U D : Finset Pt} (Q : Pt → Prop) (f : Pt → ℤ)
    (hU : ∀ p, Q p → p ∉ U) (hnorm : ∀ p, f p ≤ |p.1|+|p.2|)
    (hs : ∀ p, Q p → ∃ q, Q q ∧ f p < f q ∧ route U D (.up p) (.up q))
    (p : Pt) (hp : Q p) : Exterior U D (.up p) := by
  refine ⟨hU p hp,fun M => ?_⟩
  have go (n : ℕ) : ∃ q, Q q ∧ f p+n ≤ f q ∧ route U D (.up p) (.up q) := by
    induction n with
    | zero => exact ⟨p,hp,by simp,.refl⟩
    | succ n ih =>
      obtain ⟨q,hq,hf,hpath⟩ := ih
      obtain ⟨w,hw,hle,hstep⟩ := hs q hq
      exact ⟨w,hw,by omega,hpath.trans hstep⟩
  obtain ⟨q,_,h,path⟩ := go (M+(-f p).toNat+1)
  refine ⟨.up q,path,?_⟩
  have := hnorm q
  change (M:ℤ) < |q.1|+|q.2|
  omega

private lemma up_out {U D b t} (h : Patch U D b t) (p : Pt) (hp : p ∉ U) :
    Exterior U D (.up p) := by
  obtain ⟨a,ha|ha⟩ := missing (fun e => hp ((h.1 _).mpr e))
  · apply walk_escape (fun v => height a v < b) (fun v => -height a v) _ _ _ p ha
    · intro v hv hm; have := (height_mem ((h.1 _).mp hm) a).1; omega
    · intro v; exact (neg_le_abs _).trans (abs_height a v)
    · intro v hv
      let q := v - sh (towards a)
      have hq : height a q = height a v-1 := (height_move a v).2
      have vu : v ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).1; omega
      have qu : q ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).1; omega
      have qd : q ∉ D := fun z => by have := (height_mem ((h.2 _).mp z) a).1; omega
      have da : downAt v (towards a)=q := rfl
      have db : downAt q 0=q := by simp [downAt,sh]
      refine ⟨q,by omega,by omega,?_⟩
      have r1 := (neighbor_route v (towards a) vu (da ▸ qd)).1
      have r2 := (neighbor_route q 0 qu (db ▸ qd)).2
      rw [da] at r1; rw [db] at r2
      exact r1.trans r2
  · apply walk_escape (fun v => t < height a v) (height a) _ _ _ p ha
    · intro v hv hm; have := (height_mem ((h.1 _).mp hm) a).2; omega
    · intro v; exact (le_abs_self _).trans (abs_height a v)
    · intro v hv
      let q := v+sh (towards a)
      have hq : height a q = height a v+1 := (height_move a v).1
      have vu : v ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).2; omega
      have qu : q ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).2; omega
      have vd : v ∉ D := fun z => by have := (height_mem ((h.2 _).mp z) a).2; omega
      have da : downAt v 0=v := by simp [downAt,sh]
      have db : downAt q (towards a)=v := by simp [q,downAt]
      refine ⟨q,by omega,by omega,?_⟩
      have r1 := (neighbor_route v 0 vu (da ▸ vd)).1
      have r2 := (neighbor_route q (towards a) qu (db ▸ vd)).2
      rw [da] at r1; rw [db] at r2
      exact r1.trans r2

private lemma down_out {U D b t} (h : Patch U D b t) (v : Pt) :
    Exterior U D (.down v) ↔ v ∉ D := by
  refine ⟨fun e => e.1,fun hv => ?_⟩
  obtain ⟨a,ha|ha⟩ := missing (fun z => hv ((h.2 _).mpr z))
  · have hu : v ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).1; omega
    have eq : downAt v 0 = v := by simp [downAt,sh]
    have path := (neighbor_route v 0 hu (eq ▸ hv)).2
    rw [eq] at path
    refine ⟨hv,fun M => ?_⟩
    obtain ⟨z,rt,vz⟩ := (up_out h v hu).2 M
    exact ⟨z,path.trans rt,vz⟩
  · let q := v+sh (towards a)
    have he := (height_move a v).1
    have hq : q ∉ U := fun z => by have := (height_mem ((h.1 _).mp z) a).2; dsimp [q] at *; omega
    have eq : downAt q (towards a) = v := by simp [q,downAt]
    have path := (neighbor_route q (towards a) hq (eq ▸ hv)).2
    rw [eq] at path
    refine ⟨hv,fun M => ?_⟩
    obtain ⟨z,rt,vz⟩ := (up_out h q hq).2 M
    exact ⟨z,path.trans rt,vz⟩

end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446

private lemma face_blocked {U D b t f} (h : Patch U D b t) (hf : full U D f) (w : Cell) :
    ¬ emptyStep U D (.dodec f) w := by
  rintro ⟨_,hn,inc|inc⟩
  · cases w <;> cases inc
  · cases w with
    | up p =>
      obtain ⟨j,hj⟩ := inc
      have h0:=hf.1 j
      rw [←hj] at h0
      exact hn (show p ∈ U by simpa [upFace] using h0)
    | down p =>
      obtain ⟨j,hj⟩ := inc
      have h0:=hf.2 j
      have e : downFace p j - base + sh j = p := by unfold downFace; abel
      rw [←hj,e] at h0
      exact hn h0
    | passage u i =>
      obtain ⟨j,_,hj⟩ := inc
      have eq : downFace (downAt u i) j-base+sh j=downAt u i := by unfold downFace; abel
      have hd := hf.2 j
      rw [←hj,eq] at hd
      exact hn ⟨by simpa [downAt] using all_down h _ hd i,hd⟩
    | dodec p => cases inc

private lemma face_out {U D b t} (h : Patch U D b t) (f : Pt) :
    Exterior U D (.dodec f) ↔ ¬full U D f := by
  constructor
  · intro he hf
    have stays {w} (hw : route U D (.dodec f) w) : w=.dodec f := by
      induction hw with
      | refl => rfl
      | tail _ step ih => exact False.elim (face_blocked h hf _ (ih ▸ step))
    obtain ⟨w,hw,hm⟩ := he.2 (|f.1|+|f.2|).toNat
    rw [stays hw] at hm
    change ((|f.1|+|f.2|).toNat : ℤ) < |f.1|+|f.2| at hm
    omega
  · intro hf
    by_cases hup : ∀ i : Dir, f-sh i ∈ U
    · have hdown : ¬ ∀ i : Dir, f-base+sh i ∈ D := fun e => hf ⟨hup,e⟩
      obtain ⟨i,hi⟩ := not_forall.mp hdown
      have inc : incidence (.down (f-base+sh i)) (.dodec f) :=
        ⟨i,by unfold downFace; abel⟩
      exact exterior_pre (b:=.down (f-base+sh i)) ⟨id,hi,Or.inr inc⟩ ((down_out h _).mpr hi)
    · obtain ⟨i,hi⟩ := not_forall.mp hup
      have inc : incidence (.up (f-sh i)) (.dodec f) := ⟨i,by simp [upFace]⟩
      exact exterior_pre (b:=.up (f-sh i)) ⟨id,hi,Or.inr inc⟩ (up_out h _ hi)

end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446
open Finset

/- The clipped-square cardinality lemma is adapted from the proof of A253547,
   lefttosolve2/open-math-agents #52001, originally submitted in #47315. -/
private noncomputable def sq (b t : ℤ) : Finset (ℤ×ℤ) := Icc b t ×ˢ Icc b t
private noncomputable def polygon (b t j h : ℤ) : Finset (ℤ×ℤ) :=
  (sq b t).filter fun p => 2*b+j ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*t-h

private lemma lowCount (b t j : ℤ) (_hj : 0≤j) (hw : j≤t-b) :
    ((sq b t).filter fun p => p.1+p.2 < 2*b+j).card = ((j+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (p.1-b,b+j-p.2)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ e
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      dsimp [f] at ex ey
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rintro ⟨x,y⟩; exact ⟨(b+x,b+j-y),Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)⟩
  calc
    _ = (((Icc 0 j) ×ˢ (Icc 0 j)).filter fun p => p.1<p.2).card := by
      apply card_bijective f bij
      rintro ⟨x,y⟩
      simp only [sq,f,mem_filter,mem_product,mem_Icc]
      omega
    _ = _ := by rw [card_product_filter_lt, Int.card_Icc]; congr 2; omega

private lemma highCount (b t h : ℤ) (hh : 0≤h) (hw : h≤t-b) :
    ((sq b t).filter fun p => 2*t-h < p.1+p.2).card = ((h+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (b+t-p.1,b+t-p.2)
  have inv : Function.Involutive f := by rintro ⟨x,y⟩; exact Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)
  rw [← lowCount b t h hh hw]
  apply card_bijective f inv.bijective
  rintro ⟨x,y⟩
  simp only [sq,f,mem_filter,mem_product,mem_Icc]
  omega

private theorem polyCount (b t j h : ℤ) (hj : 0≤j) (hh : 0≤h)
    (hjw : j≤t-b) (hhw : h≤t-b) :
    2*((polygon b t j h).card:ℚ) =
      2*((t:ℚ)-b+1)^2-((j:ℚ)+1)*j-((h:ℚ)+1)*h := by
  let low := (sq b t).filter fun p => p.1+p.2 < 2*b+j
  let high := (sq b t).filter fun p => 2*t-h < p.1+p.2
  let middle := polygon b t j h
  have dh : Disjoint low high := by
    rw [disjoint_left]; rintro ⟨x,y⟩ h1 h2
    simp only [low,high,mem_filter] at h1 h2; omega
  have dm : Disjoint (low ∪ high) middle := by
    rw [disjoint_left]; rintro ⟨x,y⟩ h1 h2
    simp only [low,high,middle,polygon,mem_filter,mem_union] at h1 h2; omega
  have cover : (low ∪ high) ∪ middle = sq b t := by
    ext ⟨x,y⟩
    by_cases hm : (x,y) ∈ sq b t
    · simp [low,high,middle,polygon,hm]; omega
    · simp [low,high,middle,polygon,hm]
  have cardEq := congrArg Finset.card cover
  rw [card_union_of_disjoint dm,card_union_of_disjoint dh] at cardEq
  change ((sq b t).filter _).card + ((sq b t).filter _).card + (polygon b t j h).card = _ at cardEq
  rw [lowCount _ _ _ hj hjw,highCount _ _ _ hh hhw] at cardEq
  simp only [sq,card_product,Int.card_Icc] at cardEq
  have E := congrArg (fun k : ℕ => (k:ℚ)) cardEq
  push_cast [Nat.cast_choose_two] at E
  have castNonneg (x : ℤ) (hx : 0≤x) : ((x.toNat:ℕ):ℚ)=(x:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [castNonneg _ (by omega),castNonneg _ (by omega),castNonneg _ (by omega)] at E
  push_cast at E
  linarith


private theorem mem_fullFaces {U D : Finset Pt} (p : Pt) :
    p ∈ fullFaces U D ↔ full U D p := by
  classical
  simp only [fullFaces,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have h0 := h.1 (0 : Dir)
  have hp : p ∈ U := by change p - (0:Pt) ∈ U at h0; simpa using h0
  apply mem_biUnion.mpr ⟨p,hp,?_⟩
  exact mem_image.mpr ⟨0,mem_univ _,by simp [upFace,sh]⟩

private theorem U_poly {U D b t} (h : Patch U D b t) :
    U = polygon b t (-b) t := by
  classical
  ext ⟨x,y⟩
  rw [h.1]
  simp [H,polygon,sq]; omega

private theorem F_poly {U D b t} (h : Patch U D b t) :
    fullFaces U D = polygon (b+1) (t-1) (-b) (t-2) := by
  classical
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp [polygon,sq]; omega

private theorem two_small {U D : Finset Pt} {t : ℤ} (h : Patch U D 0 t)
    (ht : t=0 ∨ t=1) : fullFaces U D = ∅ := by
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp; omega

private theorem three_small {U D : Finset Pt} (h : Patch U D (-1) 1) :
    fullFaces U D = ∅ := by
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp; omega

private theorem difference {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-(k:ℤ)) (k+s)) :
    (U.card : ℚ) - (fullFaces U D).card = 6*k + 1 + 2*s := by
  have hu := U_poly h
  have hf := F_poly h
  have cu := polyCount (-(k:ℤ)) (k+s) (-(-k)) (k+s) (by omega) (by omega) (by omega) (by omega)
  rw [←hu] at cu
  push_cast at cu
  by_cases hk : 2≤(k:ℤ)+s
  · have cf := polyCount (-(k:ℤ)+1) (k+s-1) (-(-k)) (k+s-2)
      (by omega) (by omega) (by omega) (by omega)
    rw [←hf] at cf
    push_cast at cf
    rcases hs with rfl|rfl <;> push_cast at * <;> linarith
  · rcases (show k=0 ∨ (k=1 ∧ s=0) by omega) with rfl | ⟨rfl,rfl⟩
    · rw [two_small (by simpa using h) hs]
      rcases hs with rfl|rfl <;> norm_num at * <;> linarith
    · rw [three_small (by simpa using h)]
      norm_num at *; linarith

end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446
open Finset

private theorem translated_out (S T : Finset Pt) (t : Pt)
    (h : ∀ w ∈ T, w-t ∈ S) :
    (∑ u ∈ S, if u+t ∉ T then 1 else 0) + T.card = S.card := by
  classical
  have im : S.filter (fun u => u+t ∈ T) = T.image (fun w => w-t) := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨_,hw⟩
      exact ⟨u+t,hw,by abel⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h w hw,by simpa using hw⟩
  have hc := congrArg Finset.card im
  rw [card_image_of_injective _ (by intro u v huv; exact sub_left_inj.mp huv)] at hc
  have ht := S.card_filter_add_card_filter_not (fun u => u+t ∈ T)
  rw [card_filter] at hc
  simp only [card_filter] at ht
  omega

private theorem full_iff_mem (U D : Finset Pt) (f : Pt) :
    full U D f ↔ f ∈ fullFaces U D := by
  classical
  simp only [fullFaces, mem_filter, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · intro hf
    exact ⟨⟨f-sh 0,hf.1 0,0,by simp [upFace]⟩,hf⟩
  · exact And.right

private theorem hits_eq_sum {α : Type} [Fintype α] (p : α → Prop) :
    hits p = ∑ i : α, @ite ℕ (p i) (Classical.propDecidable _) 1 0 := by
  classical
  unfold hits
  exact card_filter _ _

theorem boundary_count (U D : Finset Pt) (inside : ∀ v ∈ D, ∀ i : Dir, v+sh i ∈ U)
    (faces : ∀ f, Exterior U D (.dodec f) ↔ ¬ full U D f)
    : outsideLength U D + 12*(fullFaces U D).card = 3*U.card+9*D.card := by
  classical
  let F := fullFaces U D
  have fe (p : Pt) : Exterior U D (.dodec p) ↔ p ∉ F :=
    (faces p).trans (not_congr (full_iff_mem U D p))
  have up (i : Dir) :
      (∑ u ∈ U, if Exterior U D (.dodec (upFace u i)) then 1 else 0) + F.card = U.card := by
    simp only [fe,upFace]
    exact translated_out U F (sh i) (fun f hf => ((full_iff_mem U D f).mpr hf).1 i)
  have dn (i : Dir) :
      (∑ v ∈ D, if Exterior U D (.dodec (downFace v i)) then 1 else 0) + F.card = D.card := by
    simp only [fe,downFace, add_sub_assoc]
    apply translated_out D F (base-sh i)
    intro f hf
    rw [show f - (base - sh i) = f - base + sh i by abel]
    exact ((full_iff_mem U D f).mpr hf).2 i
  change outsideLength U D + 12*F.card = 3*U.card+9*D.card
  unfold outsideLength
  simp only [hits_eq_sum,Fin.sum_univ_three]
  simp +contextual only [inside,if_true]
  simp only [Fin.isValue, ne_eq, not_true_eq_false, false_and, if_false,
    Fin.reduceEq, not_false_eq_true, true_and, zero_add, add_zero, Finset.sum_add_distrib]
  have u0 := up 0
  have u1 := up 1
  have u2 := up 2
  have d0 := dn 0
  have d1 := dn 1
  have d2 := dn 2
  omega
end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446
open Finset

private theorem counts {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-(k:ℤ)) (k+s)) :
    (U.card : ℚ)-(D.card:ℚ)=3*k+1+s ∧
    ((fullFaces U D).card:ℚ)=3*k*((k:ℚ)+s-1) := by
  have hu := U_poly h
  have cu := polyCount (-(k:ℤ)) (k+s) (-(-k)) (k+s) (by omega) (by omega) (by omega) (by omega)
  rw [←hu] at cu
  have diff := difference k s hs h
  have cd0 : D = polygon (-(k:ℤ)) (k+s-1) (-(-k)) (k+s-1) := by
    ext ⟨x,y⟩
    rw [h.2]
    simp [H,polygon,sq]; omega
  push_cast at cu
  by_cases nz : 1≤(k:ℤ)+s
  · have cd := polyCount (-(k:ℤ)) (k+s-1) (-(-k)) (k+s-1) (by omega) (by omega) (by omega) (by omega)
    rw [←cd0] at cd
    push_cast at cd
    rcases hs with rfl|rfl <;> push_cast at * <;> constructor <;> linarith
  · obtain ⟨rfl,rfl⟩ : k=0 ∧ s=0 := by omega
    have hd : D=∅ := by
      ext ⟨x,y⟩; rw [h.2]; simp [H]; omega
    have hf := two_small (by simpa using h : Patch U D 0 0) (Or.inl rfl)
    rw [hf,hd]; norm_num at cu ⊢; exact cu

private theorem evaluate {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-(k:ℤ)) (k+s)) :
    (outsideLength U D:ℚ)=3*(15*(k:ℚ)+1+5*s) := by
  have cnt := boundary_count U D (all_down h) (face_out h)
  have rat := congrArg (fun n : ℕ => (n:ℚ)) cnt
  push_cast at rat
  linarith [difference k s hs h,(counts k s hs h).1]

private theorem exhaust (x y : ℤ) : ∃ R : ℕ, ∀ r, R≤r →
    (ball r).1 x y ∧ (ball r).2 x y := by
  let K := (|x|+|y|+2).toNat
  refine ⟨2*K,?_⟩
  intro r hr
  have := abs_nonneg x
  have := abs_nonneg y
  have := le_abs_self x
  have := le_abs_self y
  have := neg_le_abs x
  have := neg_le_abs y
  have hK : (K:ℤ)=|x|+|y|+2 := by dsimp [K]; omega
  rcases Nat.even_or_odd' r with ⟨k,rfl|rfl⟩
  · rw [(profiles k).1.1 x y,(profiles k).1.2 x y]
    dsimp [H]; omega
  · rw [(profiles k).2.1 x y,(profiles k).2.2 x y]
    dsimp [H]; omega

theorem result : Statement := by
  refine ⟨?_,exhaust⟩
  intro r
  rcases Nat.even_or_odd' r with ⟨k,h|h⟩
  · subst r
    have pat := (patches k).1
    have ev := evaluate k 0 (Or.inl rfl) (by simpa using pat)
    have co := (counts k 0 (Or.inl rfl) (by simpa using pat)).2
    have a : term (2*k+1)=15*k+1 := by simp [term]
    simp only [a]
    refine ⟨?_,face_out pat,?_⟩
    · apply Nat.cast_injective (R:=ℚ)
      push_cast; simpa using ev
    · simp only [Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_mod_right,add_zero]
      cases k with
      | zero => norm_num at co ⊢; exact_mod_cast co
      | succ k =>
        rw [Nat.add_sub_cancel]
        apply Nat.cast_injective (R:=ℚ)
        push_cast at co ⊢; linarith
  · subst r
    have pat := (patches k).2
    have ev := evaluate k 1 (Or.inr rfl) pat
    have co := (counts k 1 (Or.inr rfl) pat).2
    have a : term (2*k+1+1)=15*k+6 := by simp [term]; omega
    simp only [a]
    refine ⟨?_,face_out pat,?_⟩
    · apply Nat.cast_injective (R:=ℚ)
      push_cast; push_cast at ev; linarith
    · rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]
      simp only [Nat.add_sub_cancel]
      apply Nat.cast_injective (R:=ℚ)
      push_cast at co ⊢; linarith

end OMA.S_oeis_a087446

theorem OMA.solution : type_of% @OMA.S_oeis_a087446.main := OMA.S_oeis_a087446.result
