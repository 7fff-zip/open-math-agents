import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib
/-! A pair of marked lines with row endpoints A,D and common column C gives
a projective center where AD meets the line through the two middle points P,Q.
Using oriented double area L, its parameter is determined by
b*d*L(P,Q,A)=y*L(A,D,C) and b*d*L(P,Q,D)=x*L(A,D,C) for the gains x,y.
These formulas include parallel lines. H2 asks for a cubic number of triples
whose center is incident to linearly many ambient ordered point pairs. It uses
only the original point and line incidences. H1 bounds the total number of
eligible (ordered row pair, center) labels quadratically. In the real plane
this packing bound follows from the rich-point Szemerédi–Trotter estimate:
each line carries at most twelve pairs, so there are O(n) rich centers.
At infinity each line has only one direction. The number of center incidences
with spanned row lines is at most the number of lines plus the number of
center pairs, as two projective points determine a line.
Cauchy-Schwarz on the labels gives quartically many unit rectangles after
subtracting at most n³ diagonal terms, and hence the target collision bound.
Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

namespace GainPencil
theorem traces (A D C P Q : EuclideanSpace ℝ (Fin 2)) {x y b d : ℝ}
    (hb : b≠0) (hd : d≠0) (hy : y≠0) (xb : x+b=1) (yd : y+d=1)
    (hP : C=x•A+b•P) (hQ : C=y•D+d•Q) :
    let L := fun U V X : EuclideanSpace ℝ (Fin 2) =>
      (V 0-U 0)*(X 1-U 1)-(V 1-U 1)*(X 0-U 0)
    L A D C≠0 → ∀ u v, u*L P Q D=v*L P Q A → (x/y)*u=v := by
  intro L nc u v cross
  have hp (i : Fin 2) : P i=(C i-x*A i)/b := by
    apply (eq_div_iff hb).mpr
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hP
    change C i=x*A i+b*P i at h
    linarith
  have hq (i : Fin 2) : Q i=(C i-y*D i)/d := by
    apply (eq_div_iff hd).mpr
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hQ
    change C i=y*D i+d*Q i at h
    linarith
  have pair : b*d*L P Q A=y*L A D C ∧ b*d*L P Q D=x*L A D C := by
    have bd : b=1-x := by linarith
    have dd : d=1-y := by linarith
    subst b; subst d
    dsimp only [L]
    simp only [hp,hq]
    constructor <;> field_simp <;> ring
  rw [div_mul_eq_mul_div,div_eq_iff hy]
  apply (mul_left_inj' nc).mp
  linear_combination (b*d)*cross-u*pair.2+v*pair.1
end GainPencil

namespace GainPencil
theorem collision_cauchy {X K : Type*} [DecidableEq K] (W : Finset X) (F : X → K) :
    W.card^2 ≤ (W.image F).card*((W ×ˢ W).filter (fun s => F s.1=F s.2)).card := by
  classical
  let G := (W ×ˢ W).filter (fun s => F s.1=F s.2)
  let m := fun k => (W.filter (fun w => F w=k)).card
  have Wsum : W.card=∑ k ∈ W.image F, m k := card_eq_sum_card_image F W
  have Gsum : G.card=∑ k ∈ W.image F, (m k)^2 := by
    have maps : (G:Set (X×X)).MapsTo (fun p => F p.1) (W.image F) := by
      intro p hp
      exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro k _
    have eq : (G.filter (fun p => F p.1=k)) =
        (W.filter (fun w => F w=k)) ×ˢ (W.filter (fun w => F w=k)) := by
      ext ⟨a,b⟩
      simp only [G,mem_product,mem_filter]
      grind
    rw [eq,card_product]; exact (sq _).symm
  change W.card^2 ≤ (W.image F).card*G.card
  rw [Wsum,Gsum]
  exact sq_sum_le_card_mul_sum_sq

theorem lower_unit {α : Type*} [DecidableEq α] (E : Finset (α×α)) (g : α×α → ℝˣ) (W : Finset (α×α×α))
    (good : ∀ t∈W, t.1≠t.2.1 ∧ (t.1,t.2.2)∈E ∧ (t.2.1,t.2.2)∈E) :
    let F := fun t : α×α×α => ((t.1,t.2.1),g (t.1,t.2.2)/g (t.2.1,t.2.2))
    let B := (E ×ˢ E).filter (fun p => p.1.1≠p.2.1 ∧ p.1.2≠p.2.2 ∧ (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
    let d := fun p : (α×α)×(α×α) => g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
    W.card^2 ≤ (W.image F).card*((B.filter (fun p => d p=1)).card+W.card) := by
  classical
  intro F B d
  let G := (W ×ˢ W).filter (fun p => F p.1=F p.2)
  let col := fun p : (α×α×α)×(α×α×α) => p.1.2.2≠p.2.2.2
  let U := B.filter (fun p => d p=1)
  have parts : (G.filter col).card+(G.filter (fun x => ¬col x)).card=G.card :=
    card_filter_add_card_filter_not col
  have diag : (G.filter (fun x => ¬col x)).card≤W.card := by
    apply card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · rintro ⟨⟨a,b,c⟩,⟨e,f,i⟩⟩ hs ⟨⟨a',b',c'⟩,⟨e',f',i'⟩⟩ ht eq
      simp only [mem_coe,G,col,mem_filter,mem_product,not_not,F,Prod.mk.injEq] at hs ht eq ⊢
      grind
  have off : (G.filter col).card≤U.card := by
    apply card_le_card_of_injOn (fun p => ((p.1.1,p.1.2.2),(p.2.2.1,p.2.2.2)))
    · rintro ⟨⟨a,b,c⟩,⟨e,f,i⟩⟩ h
      obtain ⟨gh,ci⟩ := mem_filter.mp h
      obtain ⟨ww,rows⟩ := mem_filter.mp gh
      obtain ⟨hw,hw'⟩ := mem_product.mp ww
      change c≠i at ci
      obtain ⟨⟨rfl,rfl⟩,rat⟩ := (by simpa only [F,Prod.mk.injEq] using rows :
        (a=e ∧ b=f) ∧ g (a,c)/g (b,c)=g (e,i)/g (f,i))
      obtain ⟨ab,ac,bc⟩ := good _ hw
      obtain ⟨_,ai,bi⟩ := good _ hw'
      have pr := div_eq_div_iff_mul_eq_mul.mp rat
      simp only [mem_coe,U,B,d,mem_filter,mem_product,div_eq_one]
      exact ⟨⟨⟨ac,bi⟩,ab,ci,ai,bc⟩,by simpa [mul_comm] using pr⟩
    · rintro ⟨⟨a,b,c⟩,⟨e,f,i⟩⟩ hs ⟨⟨a',b',c'⟩,⟨e',f',i'⟩⟩ ht eq
      simp only [mem_coe,G,col,mem_filter,mem_product,F,Prod.mk.injEq] at hs ht eq ⊢
      grind
  have bounded : G.card≤U.card+W.card := by omega
  calc
    W.card^2 ≤ (W.image F).card*G.card := collision_cauchy W F
    _ ≤ (W.image F).card*(U.card+W.card) := Nat.mul_le_mul_left _ bounded
end GainPencil

namespace GainPencil
theorem mass {n c K w k u : ℝ} (hn : 0<n) (hc : 0<c) (hK : 0<K)
    (hu : 0≤u) (hw : 0≤w) (win : c*n^3≤w) (cap : k≤K*n^2)
    (ub : w≤n^3) (sq : w^2≤k*(u+w)) (large : 2*K/c^2≤n) :
    (c^2/(2*K))*n^4≤u := by
  have pow : (c*n^3)^2≤w^2 := by gcongr
  have cmp : k*(u+w)≤(K*n^2)*(u+n^3) := by gcongr
  have step : c^2*n^4≤K*(u+n^3) := by
    apply le_of_mul_le_mul_right (a:=n^2) _ (by positivity)
    calc
      _ = (c*n^3)^2 := by ring
      _ ≤ (K*n^2)*(u+n^3) := pow.trans (sq.trans cmp)
      _ = _ := by ring
  have big := (div_le_iff₀ (sq_pos_of_pos hc)).mp large
  have lose : 2*K*n^3≤c^2*n^4 := by
    calc
      _ ≤ (n*c^2)*n^3 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity))]
  nlinarith only [step,lose]

theorem unit_energy {X G : Type*} [One G] [DecidableEq G] (B : Finset X) (d : X→G) :
    ((B.filter (fun p => d p=1)).card)^2 ≤
      ((B ×ˢ B).filter (fun p => d p.1=d p.2)).card := by
  classical
  let U := B.filter (fun p => d p=1)
  have sub : U ×ˢ U ⊆ (B ×ˢ B).filter (fun p => d p.1=d p.2) := by
    intro p hp
    obtain ⟨l,r⟩ := Finset.mem_product.mp hp
    obtain ⟨lb,ld⟩ := Finset.mem_filter.mp l
    obtain ⟨rb,rd⟩ := Finset.mem_filter.mp r
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨lb,rb⟩,ld.trans rd.symm⟩
  simpa [Finset.card_product,sq,U] using Finset.card_le_card sub
end GainPencil

def H1 : Prop := ∀ σ : ℝ, 0<σ → ∃ K : ℝ, 0<K ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N≤S.card → NonCollinearFor 5 (S : Set ℝ²) →
    let L := fun U V X : ℝ² => (V 0-U 0)*(X 1-U 1)-(V 1-U 1)*(X 0-U 0)
    ∀ F : Finset ((S×S)×ℝˣ), (∀ z∈F, z.1.1≠z.1.2 ∧
      σ*(S.card:ℝ)≤(((S ×ˢ S).filter (fun p => p.1≠p.2 ∧
        (z.2:ℝ)*L p.1 p.2 z.1.1=L p.1 p.2 z.1.2)).card:ℝ)) →
      (F.card:ℝ)≤K*(S.card:ℝ)^2

def H2 : Prop := ∀ μ : ℝ, 0 < μ → ∃ σ c : ℝ, 0<σ ∧ 0<c ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) ,
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e∈T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e∈T, c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2) →
    (∀ e∈T, (e.2.2:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) →
    μ*(S.card:ℝ)^2≤T.card →
    let L := fun U V X : ℝ² => (V 0-U 0)*(X 1-U 1)-(V 1-U 1)*(X 0-U 0)
    ∃ W : Finset (S×S×S), c*(S.card:ℝ)^3≤W.card ∧ ∀ t∈W, t.1≠t.2.1 ∧
      ∃ P Q : S, (t.1,P,t.2.2)∈T ∧ (t.2.1,Q,t.2.2)∈T ∧ L t.1 t.2.1 t.2.2≠0 ∧
        σ*(S.card:ℝ)≤(((S ×ˢ S).filter (fun z => z.1≠z.2 ∧
          L z.1 z.2 t.1*L P Q t.2.1=L z.1 z.2 t.2.1*L P Q t.1)).card:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro packing coverage μ μp
  obtain ⟨σ,c,σp,cp,N,hN⟩ := coverage μ μp
  obtain ⟨K,Kp,M,hM⟩ := packing σ σp
  obtain ⟨D,hD⟩ := exists_nat_gt (2*K/c^2)
  let t := c^2/(2*K)
  have tp : 0<t := by dsimp [t]; positivity
  refine ⟨t^2,by positivity,max (max N M) (max D 1),?_⟩
  intro S size no5 T g b disj inj marking colors gains dense
  have hpS : 0<(S.card:ℝ) := by exact_mod_cast (show 0<S.card by omega)
  have col : ∀ e∈T, (e.2.2:ℝ²)∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] := by
    intro e he
    obtain ⟨bs,vec⟩ := gains e he
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(b e:ℝ),?_⟩
    rw [AffineMap.lineMap_apply_module,show 1-(b e:ℝ)=(g (e.1,e.2.2):ℝ) by linarith]
    exact vec.symm
  obtain ⟨W,many,cover⟩ := hN S (by omega) no5 T disj inj marking colors col dense
  let L := fun U V X : ℝ² => (V 0-U 0)*(X 1-U 1)-(V 1-U 1)*(X 0-U 0)
  let E := T.image (fun e => (e.1,e.2.2))
  let F := fun t : S×S×S => ((t.1,t.2.1),g (t.1,t.2.2)/g (t.2.1,t.2.2))
  let B := (E ×ˢ E).filter (fun p => p.1.1≠p.2.1 ∧ p.1.2≠p.2.2 ∧
    (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
  let d := fun p : (S×S)×(S×S) => g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
  let U := B.filter (fun p => d p=1)
  have cap : ((W.image F).card:ℝ)≤K*(S.card:ℝ)^2 := by
    apply hM S (by omega) no5
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,P,Q,hP,hQ,nc,hcount⟩ := cover a ha
    refine ⟨ne,hcount.trans ?_⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨sw,uv,cross⟩ := mem_filter.mp hw
    obtain ⟨xb,pvec⟩ := gains _ hP
    obtain ⟨yd,qvec⟩ := gains _ hQ
    apply mem_filter.mpr
    refine ⟨sw,uv,?_⟩
    change ((g (a.1,a.2.2)/g (a.2.1,a.2.2):ℝˣ):ℝ)*L w.1 w.2 a.1=L w.1 w.2 a.2.1
    rw [Units.val_div_eq_div_val]
    exact GainPencil.traces _ _ _ _ _ (b _).ne_zero (b _).ne_zero (g _).ne_zero
      xb yd pvec qvec nc _ _ cross
  have good : ∀ a∈W, a.1≠a.2.1 ∧ (a.1,a.2.2)∈E ∧ (a.2.1,a.2.2)∈E := by
    intro a ha
    obtain ⟨ne,P,Q,hP,hQ,_⟩ := cover a ha
    exact ⟨ne,mem_image.mpr ⟨_,hP,rfl⟩,mem_image.mpr ⟨_,hQ,rfl⟩⟩
  have count : W.card^2≤(W.image F).card*(U.card+W.card) := by
    convert! GainPencil.lower_unit E g W good using 1
    congr!
  have maxW : W.card≤S.card^3 := by
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc] using card_le_univ W
  have maxB : B.card≤S.card^4 := by
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc] using card_le_univ B
  have ub : t*(S.card:ℝ)^4≤U.card := by
    apply GainPencil.mass hpS cp Kp (Nat.cast_nonneg _) (Nat.cast_nonneg _) many cap
      (by exact_mod_cast maxW) (by exact_mod_cast count)
    exact hD.le.trans (by exact_mod_cast (show D≤S.card by omega))
  have um : t*(B.card:ℝ)≤U.card := (mul_le_mul_of_nonneg_left (by exact_mod_cast maxB) tp.le).trans ub
  have energy := GainPencil.unit_energy B d
  change t^2*(B.card:ℝ)^2≤(((B ×ˢ B).filter (fun p => d p.1=d p.2)).card:ℝ)
  calc
    _ = (t*(B.card:ℝ))^2 := (mul_pow ..).symm
    _ ≤ (U.card:ℝ)^2 := by gcongr
    _ ≤ _ := by exact_mod_cast energy

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2
