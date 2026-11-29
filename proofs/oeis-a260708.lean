import OMAStatements.S_oeis_a260708
/- Formalization of the A260708 recurrence and the A264041 packing maximum.
   Mathematics: A. V. Novozhilov (2026); P. Boyland et al., JIS 20 (2017), 17.2.4;
   D. C. Fisher and S. L. Fitzpatrick (2001), The Isometric Path Number of a Graph.
   We use strict-chain ranks and an endpoint charging argument for the odd upper bound. -/
namespace OMA.S_oeis_a260708
private theorem oddArithmetic (k : ℕ) : a (2*k+1) = (2*k+1)*(k+1)+(k+1)/3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> (rw [a]; decide)
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
      have h := ih j (by omega)
      rw [a]
      simp only [show 2*(j+3)+1 ≠ 1 by omega, show 2*(j+3)+1 ≠ 3 by omega,
        show 2*(j+3)+1 ≠ 5 by omega, show (2*(j+3)+1)%2 ≠ 0 by omega, dite_false,
        show 2*(j+3)+1-6 = 2*j+1 by omega, show 2*(j+3)+1-7 = 2*j by omega, h]
      have hdiv : (j+3+1)/3 = (j+1)/3+1 := by omega
      rw [hdiv]; ring
private theorem evenArithmetic (k : ℕ) : a (2*k) = k*(2*k+1) := by
  rw [a]; simp
private def rowMark (d : ℕ × ℕ × Bool) : ℕ × ℕ :=
  if d.1 % 2 = 1 then (d.1, d.2.1 + (if d.2.2 then 1 else 0))
  else (d.1+1, d.2.1 + (if d.2.2 then 0 else 1))
private theorem mark_mem (d : ℕ × ℕ × Bool) : rowMark d ∈ ends d := by
  rcases d with ⟨x,y,b⟩; cases b <;> simp [rowMark, ends] <;> omega
private theorem evenUpper {m : ℕ} {S} (hs : Valid (2*m) S) : S.card ≤ m*(2*m+1) := by
  let f := fun d => ((rowMark d).1/2, (rowMark d).2)
  have hr (d : ℕ × ℕ × Bool) : (rowMark d).1 % 2 = 1 := by
    simp only [rowMark]; split <;> simp_all <;> omega
  have hi : Set.InjOn f S := by
    intro d hd e he hde
    have hx := congrArg Prod.fst hde
    have hy := congrArg Prod.snd hde
    change (rowMark d).1/2 = (rowMark e).1/2 at hx
    change (rowMark d).2 = (rowMark e).2 at hy
    have eq : rowMark d = rowMark e := Prod.ext (by have := hr d; have := hr e; omega) hy
    by_contra h
    exact Finset.disjoint_left.mp (hs.2 d hd e he h).2 (mark_mem d) (eq ▸ mark_mem e)
  have hb : S.image f ⊆ (Finset.range m) ×ˢ (Finset.range (2*m+1)) := by
    intro z hz; obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := hs.1 d hd
    rcases d with ⟨x,y,b⟩; cases b <;> simp_all only [f, rowMark, Finset.mem_product, Finset.mem_range, Bool.false_eq_true, if_false, if_true, Nat.add_zero] <;> split <;> simp_all <;> omega
  have := Finset.card_le_card hb
  simpa [Finset.card_image_of_injOn hi] using this
private def diagAt (p : ℕ × ℕ) : ℕ × ℕ × Bool :=
  let r := 2*p.1+1
  if min r p.2 % 2 = 1 then (r-1,p.2-1,false) else (r,p.2,false)
private theorem atProps (p : ℕ × ℕ) : (2*p.1+1,p.2) ∈ ends (diagAt p) ∧ min (diagAt p).1 (diagAt p).2.1 % 2 = 0 ∧ (diagAt p).2.2 = false := by
  simp only [diagAt]; split <;> simp [ends] <;> omega
private theorem pairSimple {x y a b : ℕ} (h : min x y % 2 = 0) (k : min a b % 2 = 0)
    (ne : (x,y) ≠ (a,b)) : Disjoint (ends (x,y,false)) (ends (a,b,false)) := by
  simp [ends, Finset.disjoint_left, Prod.mk.injEq] at *
  grind +splitImp <;> omega
private theorem evenLower (m : ℕ) : ∃ S, Valid (2*m) S ∧ S.card = m*(2*m+1) := by
  let P := Finset.range m ×ˢ Finset.range (2*m+1)
  refine ⟨P.image diagAt, ⟨?_,?_⟩, ?_⟩
  · intro d hd; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    simp only [P, Finset.mem_product, Finset.mem_range] at hp
    simp only [diagAt]; split <;> simp <;> omega
  · intro d hd e he hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,hp1,hp2⟩ := atProps p
    obtain ⟨_,hq1,hq2⟩ := atProps q
    generalize diagAt p = d at *; generalize diagAt q = e at *
    rcases d with ⟨x,y,b⟩; rcases e with ⟨u,v,c⟩; simp only at *; subst b; subst c
    have ne : (x,y) ≠ (u,v) := by grind
    exact ⟨ne,pairSimple hp1 hq1 ne⟩
  · rw [Finset.card_image_of_injOn]; · simp [P]
    intro p hp q hq he
    have h1 := (atProps p).1; have h2 := (atProps q).1
    rw [he] at h1
    generalize diagAt q = d at *; rcases d with ⟨x,y,b⟩; cases b <;> simp [ends] at h1 h2 <;> apply Prod.ext <;> grind
theorem mainEven (m : ℕ) : a (2*m) = maxDiag (2*m) := by
  rw [evenArithmetic, maxDiag]
  obtain ⟨S,hs,hcard⟩ := evenLower m
  have hb : ∀ k ∈ {k | ∃ T, Valid (2*m) T ∧ T.card = k}, k ≤ m*(2*m+1) := by
    rintro k ⟨T,hT,rfl⟩; exact evenUpper hT
  have hm : m*(2*m+1) ∈ {k | ∃ T, Valid (2*m) T ∧ T.card = k} := ⟨S,hs,hcard⟩
  exact le_antisymm (le_csSup ⟨_,hb⟩ hm) (csSup_le ⟨_,hm⟩ hb)
end OMA.S_oeis_a260708
open OMA.S_oeis_a260708
namespace PackingCert
private def lens (m z j : ℕ) : ℕ := if z=0 then m+1 else if z=1 then m+2 else if z<6 then 2*j+1 else 2*m+2+2*j
private def rows (m z : ℕ) : ℕ := if z=0 then m+2 else m+1
private def pars (m : ℕ) := (Finset.range 10).sigma (fun z => (Finset.range (rows m z)).sigma (fun j => Finset.range (lens m z j)))
private theorem lenA (k : ℕ) : ∑ j ∈ Finset.range k, (2*j+1) = k*k := by induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; ring
private theorem lenB (m k : ℕ) : ∑ j ∈ Finset.range k, (2*m+2+2*j) = k*(2*m+1+k) := by induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; ring
private theorem pars_size (m : ℕ) : (pars m).card = 18*m*m+34*m+16 := by
  simp only [pars, Finset.card_sigma, Finset.card_range]
  simp only [show 10=9+1 by decide, Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd] -- outer sum
  simp [lens,rows,lenA,lenB]; ring
private abbrev Param := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def loc (m : ℕ) (p : Param) : ℕ × ℕ × Bool :=
  let j : ℤ := p.2.1
  let i : ℤ := p.2.2
  let m : ℤ := m
  match p.1 with
  | 0 => ((2*m+1+2*j).toNat,(2*m+2+2*i).toNat,true)
  | 1 => ((2*m+2+2*j).toNat,(2*m+1+2*i).toNat,false)
  | 2 => ((2*m-2*j+i).toNat,(2*m+2+2*j).toNat,true)
  | 3 => ((2*m+2+2*j).toNat,(6*m+4-(2*m-2*j+i)).toNat,false)
  | 4 => ((6*m+4-(2*m-2*j+i)).toNat,(6*m+4-(2*m+2+2*j)).toNat,true)
  | 5 => ((6*m+4-(2*m+2+2*j)).toNat,(6*m+4-(6*m+4-(2*m-2*j+i))).toNat,false)
  | 6 => ((2*m-2*j).toNat,(i).toNat,true)
  | 7 => ((i).toNat,(6*m+4-(2*m-2*j)).toNat,false)
  | 8 => ((6*m+4-(2*m-2*j)).toNat,(6*m+4-(i)).toNat,true)
  | 9 => ((6*m+4-(i)).toNat,(6*m+4-(6*m+4-(2*m-2*j))).toNat,false)
  | _ => (0,0,false)
private theorem inside {m p} (hp : p ∈ pars m) : (loc m p).1 < 6*m+5 ∧ (loc m p).2.1 < 6*m+5 := by
  rcases p with ⟨z,j,i⟩; simp only [pars,Finset.mem_sigma, Finset.mem_range] at hp
  obtain ⟨hz,hj,hi⟩ := hp
  interval_cases z <;> simp [rows,lens,loc] at * <;> omega
private theorem collide0_0 {m j i k l : ℕ} (hp : (⟨0,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨0,j,i⟩).1,(loc m ⟨0,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨0,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨0,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide1_0 {m j i k l : ℕ} (hp : (⟨1,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨1,j,i⟩).1,(loc m ⟨1,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨1,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨1,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide1_1 {m j i k l : ℕ} (hp : (⟨1,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨1,j,i⟩).1,(loc m ⟨1,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨1,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨1,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide2_0 {m j i k l : ℕ} (hp : (⟨2,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨2,j,i⟩).1,(loc m ⟨2,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨2,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨2,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide2_1 {m j i k l : ℕ} (hp : (⟨2,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨2,j,i⟩).1,(loc m ⟨2,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨2,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨2,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide2_2 {m j i k l : ℕ} (hp : (⟨2,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨2,j,i⟩).1,(loc m ⟨2,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨2,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨2,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide3_0 {m j i k l : ℕ} (hp : (⟨3,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨3,j,i⟩).1,(loc m ⟨3,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨3,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨3,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide3_1 {m j i k l : ℕ} (hp : (⟨3,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨3,j,i⟩).1,(loc m ⟨3,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨3,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨3,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide3_2 {m j i k l : ℕ} (hp : (⟨3,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨3,j,i⟩).1,(loc m ⟨3,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨3,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨3,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide3_3 {m j i k l : ℕ} (hp : (⟨3,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨3,j,i⟩).1,(loc m ⟨3,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨3,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨3,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide4_0 {m j i k l : ℕ} (hp : (⟨4,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨4,j,i⟩).1,(loc m ⟨4,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨4,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨4,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide4_1 {m j i k l : ℕ} (hp : (⟨4,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨4,j,i⟩).1,(loc m ⟨4,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨4,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨4,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide4_2 {m j i k l : ℕ} (hp : (⟨4,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨4,j,i⟩).1,(loc m ⟨4,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨4,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨4,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide4_3 {m j i k l : ℕ} (hp : (⟨4,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨4,j,i⟩).1,(loc m ⟨4,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨4,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨4,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide4_4 {m j i k l : ℕ} (hp : (⟨4,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨4,j,i⟩).1,(loc m ⟨4,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨4,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨4,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide5_0 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide5_1 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide5_2 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide5_3 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide5_4 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide5_5 {m j i k l : ℕ} (hp : (⟨5,j,i⟩ : Param) ∈ pars m) (hq : (⟨5,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨5,j,i⟩).1,(loc m ⟨5,j,i⟩).2.1) = ((loc m ⟨5,k,l⟩).1,(loc m ⟨5,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨5,j,i⟩)) (ends (loc m ⟨5,k,l⟩))) : (⟨5,j,i⟩ : Param) = ⟨5,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide6_0 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_1 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_2 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_3 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_4 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_5 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨5,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨5,k,l⟩).1,(loc m ⟨5,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨5,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨5,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide6_6 {m j i k l : ℕ} (hp : (⟨6,j,i⟩ : Param) ∈ pars m) (hq : (⟨6,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨6,j,i⟩).1,(loc m ⟨6,j,i⟩).2.1) = ((loc m ⟨6,k,l⟩).1,(loc m ⟨6,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨6,j,i⟩)) (ends (loc m ⟨6,k,l⟩))) : (⟨6,j,i⟩ : Param) = ⟨6,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide7_0 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_1 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_2 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_3 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_4 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_5 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨5,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨5,k,l⟩).1,(loc m ⟨5,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨5,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨5,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_6 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨6,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨6,k,l⟩).1,(loc m ⟨6,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨6,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨6,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide7_7 {m j i k l : ℕ} (hp : (⟨7,j,i⟩ : Param) ∈ pars m) (hq : (⟨7,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨7,j,i⟩).1,(loc m ⟨7,j,i⟩).2.1) = ((loc m ⟨7,k,l⟩).1,(loc m ⟨7,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨7,j,i⟩)) (ends (loc m ⟨7,k,l⟩))) : (⟨7,j,i⟩ : Param) = ⟨7,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide8_0 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_1 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_2 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_3 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_4 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_5 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨5,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨5,k,l⟩).1,(loc m ⟨5,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨5,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨5,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_6 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨6,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨6,k,l⟩).1,(loc m ⟨6,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨6,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨6,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_7 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨7,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨7,k,l⟩).1,(loc m ⟨7,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨7,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨7,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide8_8 {m j i k l : ℕ} (hp : (⟨8,j,i⟩ : Param) ∈ pars m) (hq : (⟨8,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨8,j,i⟩).1,(loc m ⟨8,j,i⟩).2.1) = ((loc m ⟨8,k,l⟩).1,(loc m ⟨8,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨8,j,i⟩)) (ends (loc m ⟨8,k,l⟩))) : (⟨8,j,i⟩ : Param) = ⟨8,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private theorem collide9_0 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨0,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨0,k,l⟩).1,(loc m ⟨0,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨0,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨0,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_1 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨1,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨1,k,l⟩).1,(loc m ⟨1,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨1,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨1,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_2 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨2,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨2,k,l⟩).1,(loc m ⟨2,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨2,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨2,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_3 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨3,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨3,k,l⟩).1,(loc m ⟨3,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨3,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨3,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_4 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨4,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨4,k,l⟩).1,(loc m ⟨4,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨4,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨4,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_5 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨5,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨5,k,l⟩).1,(loc m ⟨5,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨5,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨5,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_6 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨6,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨6,k,l⟩).1,(loc m ⟨6,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨6,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨6,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_7 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨7,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨7,k,l⟩).1,(loc m ⟨7,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨7,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨7,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_8 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨8,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨8,k,l⟩).1,(loc m ⟨8,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨8,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨8,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  exfalso; omega
private theorem collide9_9 {m j i k l : ℕ} (hp : (⟨9,j,i⟩ : Param) ∈ pars m) (hq : (⟨9,k,l⟩ : Param) ∈ pars m)
    (hh : ((loc m ⟨9,j,i⟩).1,(loc m ⟨9,j,i⟩).2.1) = ((loc m ⟨9,k,l⟩).1,(loc m ⟨9,k,l⟩).2.1) ∨ ¬Disjoint (ends (loc m ⟨9,j,i⟩)) (ends (loc m ⟨9,k,l⟩))) : (⟨9,j,i⟩ : Param) = ⟨9,k,l⟩ := by
  simp [pars,lens,rows,loc,ends,Finset.disjoint_left] at *
  congr 1 <;> congr 1 <;> omega
private def hits (m : ℕ) (p q : Param) := ((loc m p).1,(loc m p).2.1) = ((loc m q).1,(loc m q).2.1) ∨ ¬Disjoint (ends (loc m p)) (ends (loc m q))
private theorem hitSym {m p q} (h : hits m p q) : hits m q p := by
  rcases h with h|h; exact Or.inl h.symm; exact Or.inr (fun hn => h hn.symm)
set_option maxHeartbeats 4000000 in
private theorem hitEq {m p q} (hp : p ∈ pars m) (hq : q ∈ pars m) (hh : hits m p q) : p=q := by
  rcases p with ⟨z,j,i⟩; rcases q with ⟨w,k,l⟩
  have hz : z < 10 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
  have hw : w < 10 := Finset.mem_range.mp (Finset.mem_sigma.mp hq).1
  interval_cases z <;> interval_cases w
  · exact collide0_0 hp hq hh
  · exact (collide1_0 hq hp (hitSym hh)).symm
  · exact (collide2_0 hq hp (hitSym hh)).symm
  · exact (collide3_0 hq hp (hitSym hh)).symm
  · exact (collide4_0 hq hp (hitSym hh)).symm
  · exact (collide5_0 hq hp (hitSym hh)).symm
  · exact (collide6_0 hq hp (hitSym hh)).symm
  · exact (collide7_0 hq hp (hitSym hh)).symm
  · exact (collide8_0 hq hp (hitSym hh)).symm
  · exact (collide9_0 hq hp (hitSym hh)).symm
  · exact collide1_0 hp hq hh
  · exact collide1_1 hp hq hh
  · exact (collide2_1 hq hp (hitSym hh)).symm
  · exact (collide3_1 hq hp (hitSym hh)).symm
  · exact (collide4_1 hq hp (hitSym hh)).symm
  · exact (collide5_1 hq hp (hitSym hh)).symm
  · exact (collide6_1 hq hp (hitSym hh)).symm
  · exact (collide7_1 hq hp (hitSym hh)).symm
  · exact (collide8_1 hq hp (hitSym hh)).symm
  · exact (collide9_1 hq hp (hitSym hh)).symm
  · exact collide2_0 hp hq hh
  · exact collide2_1 hp hq hh
  · exact collide2_2 hp hq hh
  · exact (collide3_2 hq hp (hitSym hh)).symm
  · exact (collide4_2 hq hp (hitSym hh)).symm
  · exact (collide5_2 hq hp (hitSym hh)).symm
  · exact (collide6_2 hq hp (hitSym hh)).symm
  · exact (collide7_2 hq hp (hitSym hh)).symm
  · exact (collide8_2 hq hp (hitSym hh)).symm
  · exact (collide9_2 hq hp (hitSym hh)).symm
  · exact collide3_0 hp hq hh
  · exact collide3_1 hp hq hh
  · exact collide3_2 hp hq hh
  · exact collide3_3 hp hq hh
  · exact (collide4_3 hq hp (hitSym hh)).symm
  · exact (collide5_3 hq hp (hitSym hh)).symm
  · exact (collide6_3 hq hp (hitSym hh)).symm
  · exact (collide7_3 hq hp (hitSym hh)).symm
  · exact (collide8_3 hq hp (hitSym hh)).symm
  · exact (collide9_3 hq hp (hitSym hh)).symm
  · exact collide4_0 hp hq hh
  · exact collide4_1 hp hq hh
  · exact collide4_2 hp hq hh
  · exact collide4_3 hp hq hh
  · exact collide4_4 hp hq hh
  · exact (collide5_4 hq hp (hitSym hh)).symm
  · exact (collide6_4 hq hp (hitSym hh)).symm
  · exact (collide7_4 hq hp (hitSym hh)).symm
  · exact (collide8_4 hq hp (hitSym hh)).symm
  · exact (collide9_4 hq hp (hitSym hh)).symm
  · exact collide5_0 hp hq hh
  · exact collide5_1 hp hq hh
  · exact collide5_2 hp hq hh
  · exact collide5_3 hp hq hh
  · exact collide5_4 hp hq hh
  · exact collide5_5 hp hq hh
  · exact (collide6_5 hq hp (hitSym hh)).symm
  · exact (collide7_5 hq hp (hitSym hh)).symm
  · exact (collide8_5 hq hp (hitSym hh)).symm
  · exact (collide9_5 hq hp (hitSym hh)).symm
  · exact collide6_0 hp hq hh
  · exact collide6_1 hp hq hh
  · exact collide6_2 hp hq hh
  · exact collide6_3 hp hq hh
  · exact collide6_4 hp hq hh
  · exact collide6_5 hp hq hh
  · exact collide6_6 hp hq hh
  · exact (collide7_6 hq hp (hitSym hh)).symm
  · exact (collide8_6 hq hp (hitSym hh)).symm
  · exact (collide9_6 hq hp (hitSym hh)).symm
  · exact collide7_0 hp hq hh
  · exact collide7_1 hp hq hh
  · exact collide7_2 hp hq hh
  · exact collide7_3 hp hq hh
  · exact collide7_4 hp hq hh
  · exact collide7_5 hp hq hh
  · exact collide7_6 hp hq hh
  · exact collide7_7 hp hq hh
  · exact (collide8_7 hq hp (hitSym hh)).symm
  · exact (collide9_7 hq hp (hitSym hh)).symm
  · exact collide8_0 hp hq hh
  · exact collide8_1 hp hq hh
  · exact collide8_2 hp hq hh
  · exact collide8_3 hp hq hh
  · exact collide8_4 hp hq hh
  · exact collide8_5 hp hq hh
  · exact collide8_6 hp hq hh
  · exact collide8_7 hp hq hh
  · exact collide8_8 hp hq hh
  · exact (collide9_8 hq hp (hitSym hh)).symm
  · exact collide9_0 hp hq hh
  · exact collide9_1 hp hq hh
  · exact collide9_2 hp hq hh
  · exact collide9_3 hp hq hh
  · exact collide9_4 hp hq hh
  · exact collide9_5 hp hq hh
  · exact collide9_6 hp hq hh
  · exact collide9_7 hp hq hh
  · exact collide9_8 hp hq hh
  · exact collide9_9 hp hq hh
theorem oddSeed (m : ℕ) : ∃ S, Valid (6*m+5) S ∧ S.card = 18*m*m+34*m+16 := by
  refine ⟨(pars m).image (loc m), ⟨?_,?_⟩, ?_⟩
  · intro d hd; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd; exact inside hp
  · intro d hd e he hn; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    by_contra h; push_neg at h
    apply hn; apply congrArg; apply hitEq hp hq; unfold hits; tauto
  · rw [Finset.card_image_of_injOn,pars_size]; intro p hp q hq he
    apply hitEq hp hq; exact Or.inl (congrArg (fun d : ℕ × ℕ × Bool => (d.1,d.2.1)) he)
end PackingCert
namespace OMA.S_oeis_a260708
private def translateD (d : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := (d.1+2,d.2.1+2,d.2.2)
private def frame (n : ℕ) := ((Finset.range (n+2)).image (fun i => (i,0,false))) ∪
  ((Finset.range (n+1)).image (fun j => (0,j+1,false)))
private theorem frame_mem {n} {d : ℕ × ℕ × Bool} : d ∈ frame n ↔
    (d.1 < n+2 ∧ d.2.1 = 0 ∧ d.2.2 = false) ∨ (d.1 = 0 ∧ d.2.1 < n+2 ∧ d.2.2 = false) := by
  rcases d with ⟨x,y,b⟩; cases y with
  | zero => simp [frame]; grind
  | succ y => simp [frame]; grind
private theorem frame_size (n : ℕ) : (frame n).card = 2*n+3 := by
  unfold frame; rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective] <;> simp [Function.Injective,Finset.disjoint_left] <;> omega
private def compat (d e : ℕ × ℕ × Bool) : Prop := (d.1,d.2.1) ≠ (e.1,e.2.1) ∧ Disjoint (ends d) (ends e)
private theorem transCompat {d e} (h : compat d e) : compat (translateD d) (translateD e) := by
  rcases d with ⟨x,y,b⟩; rcases e with ⟨u,v,c⟩; cases b <;> cases c <;> simp [compat,translateD,ends, Finset.disjoint_left] at * <;> grind
private theorem frCompat {n d e} (h : d ∈ frame n) (k : e ∈ frame n) (ne : d ≠ e) : compat d e := by
  rcases d with ⟨x,y,b⟩; rcases e with ⟨u,v,c⟩; rw [frame_mem] at h k
  cases b <;> cases c <;> simp [compat,ends,Finset.disjoint_left] at * <;> grind
private theorem mixedCompat {n d e} (h : d ∈ frame n) : compat d (translateD e) := by
  rcases d with ⟨x,y,b⟩; rcases e with ⟨u,v,c⟩; rw [frame_mem] at h
  cases b <;> cases c <;> simp [compat,translateD,ends,Finset.disjoint_left] at * <;> grind
private theorem extendBoard {n S} (hv : Valid n S) : ∃ T, Valid (n+2) T ∧ T.card = S.card + 2*n + 3 := by
  let A := S.image translateD
  refine ⟨A ∪ frame n, ⟨?_,?_⟩,?_⟩
  · intro d hd; rcases Finset.mem_union.mp hd with h|h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h; obtain ⟨hx,hy⟩ := hv.1 e he; simp [translateD]; omega
    · have := frame_mem.mp h; omega
  · intro d hd e he ne; rcases Finset.mem_union.mp hd with h|h <;> rcases Finset.mem_union.mp he with k|k
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h; obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp k
      exact transCompat (hv.2 u hu v hv' (fun eq => ne (congrArg _ eq)))
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h; obtain ⟨h1,h2⟩ := mixedCompat (e:=u) k; exact ⟨Ne.symm h1,h2.symm⟩
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp k; exact mixedCompat h
    · exact frCompat h k ne
  · have hd : Disjoint A (frame n) := by
      rw [Finset.disjoint_left]; intro d h k; obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
      have := (mixedCompat (e:=e) k).1; exact this rfl
    have hi : Function.Injective translateD := by rintro ⟨x,y,b⟩ ⟨z,w,c⟩; simp [translateD]
    rw [Finset.card_union_of_disjoint hd,frame_size,show A.card = S.card from Finset.card_image_of_injective _ hi]; omega
private theorem small : ∃ S, Valid 1 S ∧ S.card = 1 := by
  refine ⟨{(0,0,false)}, ?_, by simp⟩
  simp [Valid]
theorem oddLowerAll (k : ℕ) : ∃ S, Valid (2*k+1) S ∧ S.card = (2*k+1)*(k+1)+(k+1)/3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k; exact small
    by_cases hres : k%3=2
    · let m := k/3
      have he : k = 3*m+2 := by dsimp [m]; omega
      obtain ⟨S,hS,hc⟩ := PackingCert.oddSeed m
      refine ⟨S, (by convert hS using 1 <;> omega), ?_⟩
      have hf : (k+1)/3=m+1 := by omega
      rw [hc,hf,he]; ring
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      obtain ⟨T,hT,hc⟩ := ih j (by omega)
      obtain ⟨S,hS,hs⟩ := extendBoard hT
      refine ⟨S, (by convert hS using 1 <;> omega), ?_⟩
      have hf : (j+1+1)/3 = (j+1)/3 := by omega
      rw [hs,hc,hf]; ring
end OMA.S_oeis_a260708
namespace PackingRank
structure Surface (m r : ℕ) where
  f : ℕ → ℕ → ℕ
  up : ∀ x, Monotone (f x)
  right : ∀ y, Monotone (fun x => f x y)
  near : ∀ x y, f (x+1) (y+1) ≤ f x y + 1
  leftEdge : ∀ y, y ≤ m → f 0 y = y+r-m
  bottom : ∀ x, x ≤ m → f x 0 = x+r-m
  top : ∀ x, x ≤ m → f x m = r
  lastRow : ∀ y, y ≤ m → f m y = r
namespace Surface
variable {m r s : ℕ}
private noncomputable def cut (A : Surface m r) (t x : ℕ) : ℕ := sInf {y | t ≤ A.f x y}
private theorem cut_spec (A : Surface m r) {t x} (ht : t ≤ r) (hx : x ≤ m) : t ≤ A.f x (cut A t x) :=
  Nat.sInf_mem (s := {y | t ≤ A.f x y}) ⟨m, by simpa [A.top x hx] using ht⟩
private theorem cut_le (A : Surface m r) {t x y} (h : t ≤ A.f x y) : cut A t x ≤ y := Nat.sInf_le h
theorem crosses (A : Surface m r) (B : Surface m s) (hr : r+s < m) {t u} (ht : 0 < t) (htr : t ≤ r) (hu : 0 < u) (hus : u ≤ s) :
    ∃ x < m, ∃ y < m, A.f x y < t ∧ t ≤ A.f (x+1) (y+1) ∧ B.f x (m-1-y) < u ∧ u ≤ B.f (x+1) (m-y) := by
  let P := fun x => cut A t x + cut B u x ≤ m
  have hm : P m := by
    have ha := cut_le A (t:=t) (x:=m) (y:=0) (by rw [A.lastRow] <;> omega)
    have hb := cut_le B (t:=u) (x:=m) (y:=0) (by rw [B.lastRow] <;> omega)
    dsimp [P]; omega
  have hn : ¬ P 0 := by
    have ha := cut_spec A htr (x:=0) (by omega)
    have hb := cut_spec B hus (x:=0) (by omega)
    have hA := cut_le A (t:=t) (x:=0) (y:=m) (by rw [A.top] <;> omega)
    have hB := cut_le B (t:=u) (x:=0) (y:=m) (by rw [B.top] <;> omega)
    rw [A.leftEdge _ hA] at ha; rw [B.leftEdge _ hB] at hb; dsimp [P]; omega
  classical
  let hx : ∃ x, P x := ⟨m, hm⟩
  have h1 := Nat.find_spec hx
  have h2 := Nat.find_min' hx hm
  generalize hz : Nat.find hx = z at *
  cases z with
  | zero => contradiction
  | succ x =>
    have h0 : ¬ P x := Nat.find_min hx (by omega)
    have hA := cut_le A (t:=t) (x:=x) (y:=m) (by rw [A.top] <;> omega)
    have hB := cut_le B (t:=u) (x:=x) (y:=m) (by rw [B.top] <;> omega)
    have ha := cut_spec A htr (x:=x+1) (by omega)
    have hb := cut_spec B hus (x:=x+1) (by omega)
    have hA' := cut_le A ((cut_spec A htr (x:=x) (by omega)).trans (A.right _ (Nat.le_succ x)))
    have hB' := cut_le B ((cut_spec B hus (x:=x) (by omega)).trans (B.right _ (Nat.le_succ x)))
    have hnxt : P (x+1) := by rw [← hz]; exact Nat.find_spec hx
    change cut A t (x+1) + cut B u (x+1) ≤ m at hnxt
    change ¬ cut A t x + cut B u x ≤ m at h0
    let y := max (cut A t (x+1)-1) (m-cut B u x)
    have coord {a b c d : ℕ} (h1 : a+b ≤ m) (h2 : m < c+d) (h3 : a ≤ c) (h4 : b ≤ d) (h5 : c ≤ m) (h6 : d ≤ m) :
        let v := max (a-1) (m-d); v < m ∧ v < c ∧ a ≤ v+1 ∧ m-1-v < d ∧ b ≤ m-v := by dsimp only; omega
    obtain ⟨hy,hc,ha1,hd,hb1⟩ := coord hnxt (by omega : m < cut A t x + cut B u x) hA' hB' hA hB
    refine ⟨x, by omega, y, hy, ?_, ha.trans (A.up _ ha1), ?_, hb.trans (B.up _ hb1)⟩
    · by_contra! h; exact (not_le_of_gt hc) (cut_le A h)
    · by_contra! h; exact (not_le_of_gt hd) (cut_le B h)
end Surface
end PackingRank
open Finset
namespace PackingRank.Surface
variable {m r : ℕ}
abbrev Grid (m : ℕ) := Fin m × Fin m
abbrev rises (A : Surface m r) (p : Grid m) : Prop := A.f p.1 p.2 < A.f (p.1+1 : ℕ) (p.2+1 : ℕ)
private theorem mono2 (A : Surface m r) {x y X Y} (hx : x ≤ X) (hy : y ≤ Y) : A.f x y ≤ A.f X Y := (A.right _ hx).trans (A.up _ hy)
private theorem levelBox (A : Surface m r) (p : Grid m) (h : A.rises p) :
    let t := A.f p.1 p.2; t < r ∧ (p.1:ℕ) ≤ m-r+t ∧ (p.2:ℕ) ≤ m-r+t := by
  dsimp only; unfold rises at h
  have hb := A.bottom p.1 p.1.isLt.le
  have hl := A.leftEdge p.2 p.2.isLt.le
  have hx := A.up p.1 (Nat.zero_le (p.2:ℕ)); have hy := A.right p.2 (Nat.zero_le (p.1:ℕ))
  have ht := A.top ((p.1:ℕ)+1) p.1.isLt
  have hh := A.up ((p.1:ℕ)+1) (show (p.2:ℕ)+1 ≤ m from p.2.isLt)
  dsimp at hy; omega
private theorem diagUnique (A : Surface m r) (p q : Grid m) (hp : A.rises p) (hq : A.rises q)
    (ht : A.f p.1 p.2 = A.f q.1 q.2) (hd : (p.1:ℕ) + q.2 = (q.1:ℕ) + p.2) : p = q := by
  unfold rises at hp hq
  by_cases h : (p.1:ℕ) < q.1
  · have := mono2 A (show (p.1:ℕ)+1 ≤ q.1 by omega) (show (p.2:ℕ)+1 ≤ q.2 by omega); omega
  by_cases h' : (q.1:ℕ) < p.1
  · have := mono2 A (show (q.1:ℕ)+1 ≤ p.1 by omega) (show (q.2:ℕ)+1 ≤ p.2 by omega); omega
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem capacity (A : Surface m r) (hr : r ≤ m) : Fintype.card {p : Grid m // A.rises p} + r*r ≤ 2*m*r := by
  classical
  let code (p : {p : Grid m // A.rises p}) : Σ t : Fin r, Fin (2*(m-r+t.val)+1) := by
    let t := A.f p.1.1 p.1.2
    have H := levelBox A p.val p.property
    refine ⟨⟨t,H.1⟩, ⟨(p.1.1:ℕ)+(m-r+t)-(p.1.2:ℕ), ?_⟩⟩
    have := H.2.1; have := H.2.2; dsimp [t]; omega
  have inj : Function.Injective code := by
    intro p q hh
    have h1 := congrArg (fun z : Σ t : Fin r, Fin (2*(m-r+t.val)+1) => z.1.val) hh
    have h2 := congrArg (fun z : Σ t : Fin r, Fin (2*(m-r+t.val)+1) => z.2.val) hh
    dsimp [code] at h1 h2
    obtain ⟨_,_,hp⟩ := levelBox A p.val p.property
    obtain ⟨_,_,hq⟩ := levelBox A q.val q.property
    exact Subtype.ext (diagUnique A _ _ p.property q.property h1 (by omega))
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  rw [Fin.sum_univ_eq_sum_range (fun t => 2*(m-r+t)+1)] at h
  have sumCap (d k : ℕ) : (∑ t ∈ range k, (2*(d+t)+1)) = 2*d*k+k*k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [sumCap] at h
  have hd : m-r+r=m := by omega
  nlinarith [congrArg (fun a : ℕ => 2*a*r) hd]
end PackingRank.Surface
open Finset
namespace PackingRank.Surface
variable {m r s : ℕ}
def flip (p : Grid m) : Grid m := (p.1,p.2.rev)
private theorem mirror (p : Grid m) : flip (flip p) = p := by simp [flip]
theorem gridBound (A : Surface m r) (B : Surface m s) (cover : ∀ p : Grid m, A.rises p ∨ B.rises (flip p)) : 2*m ≤ 3*(r+s) := by
  classical
  by_contra! h
  have hr : r+s < m := by omega
  let X := univ.filter A.rises
  let Y := univ.filter (fun p => B.rises (flip p))
  have hX := A.capacity (by omega)
  have hY := B.capacity (by omega)
  have cx : X.card = Fintype.card {p // A.rises p} := by simp [X,Fintype.card_subtype]
  have cy : Y.card ≤ Fintype.card {p // B.rises p} := by
    rw [Fintype.card_subtype]; apply card_le_card_of_injOn flip
    · intro p hp; simpa [Y] using hp
    · intro p hp q hq he; simpa [mirror] using congrArg flip he
  have full : X ∪ Y = univ := by ext p; simpa [X,Y] using cover p
  have iden := card_union_add_card_inter X Y
  rw [full] at iden; simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at iden
  have witnesses (i : Fin r × Fin s) : ∃ p : Grid m, p ∈ X ∩ Y ∧ A.f p.1 p.2 = i.1.val ∧ B.f (flip p).1 (flip p).2 = i.2.val := by
    obtain ⟨x,hx,y,hy,at0,at1,bt0,bt1⟩ := crosses A B hr (t:=i.1.val+1) (u:=i.2.val+1) (by omega) i.1.isLt (by omega) i.2.isLt
    have a1 := A.near x y
    have b1 := B.near x (m-1-y)
    have be : m-1-y+1=m-y := by omega
    rw [be] at b1
    let p : Grid m := (⟨x,hx⟩,⟨y,hy⟩)
    have rev : ((flip p).2 : ℕ) = m-1-y := by change m - (y+1) = _; omega
    refine ⟨p, ?_, (by change A.f x y = _; omega), ?_⟩
    · simp only [X,Y,mem_inter,mem_filter,mem_univ,true_and,rises]; rw [rev,be]; change A.f x y < A.f (x+1) (y+1) ∧ B.f x _ < B.f (x+1) _; omega
    · rw [rev]; change B.f x _ = _; omega
  choose f hf hv hw using witnesses
  have inj : Function.Injective f := by
    intro i j he; apply Prod.ext <;> apply Fin.ext
    · rw [← hv, ← hv, he]
    · rw [← hw, ← hw, he]
  have cnt := card_le_card_of_injOn f (s:=univ) (t:=X ∩ Y) (fun i _ => hf i) inj.injOn
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at cnt
  rw [← cx] at hX
  have sq : r*r+s*s ≥ 2*r*s := by nlinarith [sq_nonneg ((r:ℤ)-s)]
  have bad : 0 < (2*m-3*(r+s))*(2*m-(r+s)) := Nat.mul_pos (by omega) (by omega)
  zify at *; push_cast [Nat.cast_sub (by omega : 3*(r+s) ≤ 2*m), Nat.cast_sub (by omega : r+s ≤ 2*m)] at bad; nlinarith
end PackingRank.Surface
namespace PackingRank
/-- Maximum size of a strict increasing chain, in a prefix of a colored grid. -/
private def rank (R : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
| 0, _ => 0
| _, 0 => 0
| x+1, y+1 => max (max (rank R x (y+1)) (rank R (x+1) y)) (rank R x y + if R x y then 1 else 0)
private theorem rightZero (R x) : rank R x 0 = 0 := by cases x <;> simp [rank]
private theorem stepX (R x y) : rank R x y ≤ rank R (x+1) y := by
  cases y with
  | zero => simp [rightZero]
  | succ y => rw [rank.eq_3]; omega
private theorem stepY (R x y) : rank R x y ≤ rank R x (y+1) := by
  cases x with
  | zero => simp [rank]
  | succ x => conv_rhs => rw [rank.eq_3]
              omega
private theorem near (R x y) : rank R (x+1) (y+1) ≤ rank R x y+1 := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => simp [rank]; split <;> omega
    | succ y ih => rw [rank.eq_3]; simp only [rank.eq_1] at *; split <;> omega
  | succ x hx =>
    induction y with
    | zero => rw [rank.eq_3]; specialize hx 0; simp only [rightZero] at *; split <;> omega
    | succ y hy =>
      have h1 := hx (y+1); have h2 := stepX R x (y+1); have h3 := stepY R (x+1) y
      rw [rank.eq_3]; split <;> omega

private def pad (R : ℕ → ℕ → Bool) (m r x y : ℕ) := max (rank R x y) (max (x+r-m) (y+r-m))
private def surf (R : ℕ → ℕ → Bool) (m r : ℕ) (hr : r ≤ m) (h : rank R m m ≤ r) : Surface m r where
  f := pad R m r
  up x := monotone_nat_of_le_succ fun y => by have := stepY R x y; unfold pad; omega
  right y := monotone_nat_of_le_succ fun x => by have := stepX R x y; dsimp [pad]; omega
  near x y := by have := near R x y; unfold pad; omega
  leftEdge y _ := by simp [pad,rank, Nat.sub_eq_zero_of_le hr]
  bottom x _ := by simp [pad,rightZero, Nat.sub_eq_zero_of_le hr]
  top x hx := by
    have hh := (monotone_nat_of_le_succ (f:=fun z => rank R z m) (fun z => stepX R z m)) hx
    dsimp at hh; unfold pad; omega
  lastRow y hy := by
    have hh := (monotone_nat_of_le_succ (f:=rank R m) (stepY R m)) hy
    unfold pad; omega
private theorem marked (R : ℕ → ℕ → Bool) (m r x y : ℕ) (hm : R x y = true) :
    pad R m r x y < pad R m r (x+1) (y+1) := by
  have h : rank R x y < rank R (x+1) (y+1) := by rw [rank.eq_3,hm]; simp only [if_true]; omega
  unfold pad; omega

abbrev Cell := ℕ × ℕ
def Chain (C : Finset Cell) : Prop := ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
  (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)
private theorem extractC (R : ℕ → ℕ → Bool) (x y : ℕ) : ∃ C : Finset Cell, Chain C ∧
    (∀ p ∈ C, p.1 < x ∧ p.2 < y ∧ R p.1 p.2 = true) ∧ C.card = rank R x y := by
  induction x generalizing y with
  | zero => exact ⟨∅, by simp [Chain], by simp, by simp [rank]⟩
  | succ x ih =>
    induction y with
    | zero => exact ⟨∅, by simp [Chain], by simp, by simp [rightZero]⟩
    | succ y jh =>
      rw [rank.eq_3]; rcases ih (y+1) with ⟨I,hI,bI,cI⟩; rcases jh with ⟨J,hJ,bJ,cJ⟩
      rcases ih y with ⟨D,hD,bD,cD⟩
      by_cases h : max (rank R x (y+1)) (rank R (x+1) y) ≥ rank R x y + (if R x y then 1 else 0)
      · rw [max_eq_left h]; rcases le_total (rank R x (y+1)) (rank R (x+1) y) with hh|hh
        · exact ⟨J,hJ,fun p hp => ⟨(bJ p hp).1,(bJ p hp).2.1.trans (Nat.lt_succ_self _),(bJ p hp).2.2⟩,by rwa [max_eq_right hh]⟩
        · exact ⟨I,hI,fun p hp => ⟨(bI p hp).1.trans (Nat.lt_succ_self _),(bI p hp).2⟩,by rwa [max_eq_left hh]⟩
      · have hxy : R x y = true := by have := stepY R x y; cases e : R x y <;> simp [e] at * <;> omega
        rw [max_eq_right (le_of_not_ge h), if_pos hxy]
        have notmem : (x,y) ∉ D := by intro he; exact (Nat.lt_irrefl _) (bD _ he).1
        refine ⟨insert (x,y) D, ?_, ?_, by simp [notmem,cD]⟩
        · intro p hp q hq hn; rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
          · contradiction
          · exact Or.inr ⟨(bD _ hq).1,(bD _ hq).2.1⟩
          · exact Or.inl ⟨(bD _ hp).1,(bD _ hp).2.1⟩
          · exact hD _ hp _ hq hn
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl|hp
          · exact ⟨by simp, by simp,hxy⟩
          · exact ⟨(bD p hp).1.trans (Nat.lt_succ_self _),(bD p hp).2.1.trans (Nat.lt_succ_self _),(bD p hp).2.2⟩

private theorem rankSide (R) (m : ℕ) : rank R m m ≤ m := by
  induction m with
  | zero => simp [rank]
  | succ m ih => have := near R m m; omega

theorem chainsCert (m : ℕ) (R B : ℕ → ℕ → Bool) (cover : ∀ x < m, ∀ y < m, R x y = true ∨ B x (m-1-y) = true) :
    ∃ I J : Finset Cell, Chain I ∧ Chain J ∧ (∀ p ∈ I, p.1 < m ∧ p.2 < m ∧ R p.1 p.2 = true) ∧
    (∀ p ∈ J, p.1 < m ∧ p.2 < m ∧ B p.1 p.2 = true) ∧ 2*m ≤ 3*(I.card+J.card) := by
  obtain ⟨I,hi,bi,ci⟩ := extractC R m m
  obtain ⟨J,hj,bj,cj⟩ := extractC B m m
  refine ⟨I,J,hi,hj,bi,bj,?_⟩; rw [ci,cj]
  let A := surf R m _ (rankSide R m) le_rfl
  let D := surf B m _ (rankSide B m) le_rfl
  apply Surface.gridBound A D
  intro p; rcases cover p.1 p.1.isLt p.2 p.2.isLt with hr|hb
  · exact Or.inl (marked _ _ _ _ _ hr)
  · right; have hy : ((Surface.flip p).2:ℕ) = m-1-p.2 := by change m - (_+1) = _; omega
    apply marked; rw [hy]; exact hb
end PackingRank
namespace PackingBridge
open OMA.S_oeis_a260708 PackingRank
abbrev Di := ℕ × ℕ × Bool
abbrev Node := Bool × Cell
def endAt (d : Di) (odd : Bool) : Cell :=
  let i := d.1; let j := d.2.1
  if decide (i%2=1) = odd then (i, if d.2.2 then j+1 else j) else (i+1, if d.2.2 then j else j+1)
def label (m : ℕ) (p : Cell) : Node :=
  let b := decide (p.1%2 ≠ p.2%2)
  (b, p.1/2, if b then p.2/2 else m-1-p.2/2)
def node (m : ℕ) (d : Di) (b : Bool) := label m (endAt d b)
def Before (u v : Node) : Prop := u.1=v.1 ∧ u.2.1 ≤ v.2.1 ∧ v.2.2 ≤ u.2.2
theorem flow (m : ℕ) (d : Di) : Before (node m d true) (node m d false) := by
  rcases d with ⟨i,j,b⟩
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi|hi <;> rcases (show j%2=0 ∨ j%2=1 by omega) with hj|hj <;> cases b <;>
    simp [Before,node,label,endAt,hi,hj,Nat.add_mod] <;> omega
theorem atMem (d : Di) (b : Bool) : endAt d b ∈ ends d := by
  rcases d with ⟨i,j,t⟩; cases t <;> simp [ends,endAt] <;> tauto
theorem parity (d : Di) (b : Bool) : decide ((endAt d b).1%2=1) = b := by
  rcases d with ⟨i,j,t⟩; cases b <;> simp [endAt] <;> split_ifs <;> simp_all <;> omega
theorem atBound {m : ℕ} {d : Di} (h : d.1 < 2*m-1 ∧ d.2.1 < 2*m-1) (b : Bool) :
   (endAt d b).1 < 2*m ∧ (endAt d b).2 < 2*m := by
  rcases d with ⟨i,j,t⟩; dsimp at h; simp only [endAt]; split_ifs <;> simp <;> omega
theorem recover {m} {p q : Cell} (hp : p.2 < 2*m) (hq : q.2 < 2*m)
    (he : label m p = label m q) (hx : p.1%2=q.1%2) : p=q := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩; dsimp at *
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi|hi <;> rcases (show j%2=0 ∨ j%2=1 by omega) with hj|hj <;> rcases (show l%2=0 ∨ l%2=1 by omega) with hl|hl <;>
    simp [label,← hx,hi,hj,hl] at he <;> obtain ⟨h1,h2⟩ := he <;> exact Prod.ext (by dsimp;omega) (by dsimp;omega)

def diagOf (m : ℕ) (v : Node) : Di := (2*v.2.1, 2*(if v.1 then v.2.2 else m-1-v.2.2), v.1)
theorem loopCoord (m : ℕ) (d : Di) (bd : d.2.1 < 2*m-1) (h : node m d true = node m d false) : d = diagOf m (node m d true) := by
  rcases d with ⟨i,j,b⟩; dsimp at bd
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi|hi <;> rcases (show j%2=0 ∨ j%2=1 by omega) with hj|hj <;> cases b <;>
    simp [diagOf,node,label,endAt,hi,hj,Nat.add_mod] at h ⊢ <;> omega
end PackingBridge
namespace PackingBridge
open Finset OMA.S_oeis_a260708 PackingRank
private theorem anti {K : Finset Node} (h : ∀ b, Chain ((K.filter (fun p => p.1=b)).image Prod.snd))
    {p q : Node} (hp : p ∈ K) (hq : q ∈ K) (he : Before p q) : p=q := by
  obtain ⟨hc,hx,hy⟩ := he
  have mp : p.2 ∈ (K.filter (fun a => a.1=q.1)).image Prod.snd := mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hc⟩,rfl⟩
  have mq : q.2 ∈ (K.filter (fun a => a.1=q.1)).image Prod.snd := mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,rfl⟩
  apply Prod.ext hc; by_contra hn; rcases h _ _ mp _ mq hn with hh|hh <;> omega
private theorem boolIff {a b : Bool} (h : a=true ↔ b=true) : a=b := by cases a <;> cases b <;> simp_all
private theorem modIff {x y : ℕ} (h : decide (x%2=1) = decide (y%2=1)) : x%2=y%2 := by by_cases e : x%2=1 <;> simp [e] at h <;> omega
theorem chargeBound (m : ℕ) (S : Finset Di) (hs : Valid (2*m-1) S) (K : Finset Node)
    (hk : ∀ v ∈ K, v.2.1 < m ∧ v.2.2 < m ∧ diagOf m v ∉ S)
    (ha : ∀ p ∈ K, ∀ q ∈ K, Before p q → p=q) : S.card + K.card ≤ 2*m*m := by
  classical
  let down := fun p => ∃ q ∈ K, Before p q
  have trans {p q r} (h : Before p q) (g : Before q r) : Before p r := ⟨h.1.trans g.1,h.2.1.trans g.2.1,g.2.2.trans h.2.2⟩
  have kd {p} (h : p ∈ K) : down p := ⟨_,h,rfl,le_rfl,le_rfl⟩
  let side := fun d => decide (down (node m d false))
  let f := fun d => node m d (side d)
  have dd (d) : down (f d) ↔ side d = true := by
    by_cases h : down (node m d false)
    · simp [f,side,h]; obtain ⟨q,hq,hb⟩ := h; exact ⟨q,hq,trans (flow _ _) hb⟩
    · simp [f,side,h]
  have notK {d} (hd : d ∈ S) : f d ∉ K := by
    intro hh; have e := (dd d).mp (kd hh); have dst : down (node m d false) := of_decide_eq_true e
    obtain ⟨q,hq,hle⟩ := dst
    have hsrc : node m d true ∈ K := by simpa [f,e] using hh
    have eq := ha _ hsrc _ hq (trans (flow m d) hle)
    have back : Before (node m d false) (node m d true) := eq ▸ hle
    have fore := flow m d
    have same : node m d true = node m d false := Prod.ext fore.1 (Prod.ext (le_antisymm fore.2.1 back.2.1) (le_antisymm back.2.2 fore.2.2))
    exact (hk _ hsrc).2.2 (loopCoord m d (hs.1 d hd).2 same ▸ hd)
  have inj : Set.InjOn f S := by
    intro d hd e he eq
    have hb := boolIff ((dd d).symm.trans (eq ▸ dd e))
    have px := modIff (((parity d (side d)).trans hb).trans (parity e (side e)).symm)
    have same := recover (atBound (hs.1 _ hd) (side d)).2 (atBound (hs.1 _ he) (side e)).2 eq px
    by_contra hn; exact Finset.disjoint_left.mp (hs.2 _ hd _ he hn).2 (atMem d _) (same ▸ atMem e _)
  let U : Finset Node := univ ×ˢ (range m ×ˢ range m)
  have subK : K ⊆ U := fun p hp => mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (hk p hp).1,mem_range.mpr (hk p hp).2.1⟩⟩
  have subF : S.image f ⊆ U \ K := by
    intro p hp; obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    apply mem_sdiff.mpr; refine ⟨?_,notK hd⟩
    have b := atBound (hs.1 _ hd) (side d); simp [U,f,node,label]; split_ifs <;> omega
  have hh := card_le_card subF; rw [card_image_of_injOn inj,card_sdiff_of_subset subK] at hh
  have hc := card_le_card subK; simp [U] at hh hc; rw [mul_assoc]; omega
end PackingBridge
namespace PackingBridge
open Finset OMA.S_oeis_a260708 PackingRank
theorem upper (k : ℕ) (S : Finset Di) (hS : Valid (2*k+1) S) : S.card ≤ (2*k+1)*(k+1)+(k+1)/3 := by
  classical
  let m := k+1
  let R := fun x y => decide (diagOf m (true,x,y) ∉ S)
  let B := fun x y => decide (diagOf m (false,x,y) ∉ S)
  have cv : ∀ x < m, ∀ y < m, R x y = true ∨ B x (m-1-y) = true := by
    intro x hx y hy; simp only [R,B,diagOf,if_true,Bool.false_eq_true,if_false,decide_eq_true_eq]
    rw [show m-1-(m-1-y)=y by omega]; by_contra! hh
    exact (hS.2 _ hh.1 _ hh.2 (by simp)).1 rfl
  obtain ⟨I,J,hi,hj,bi,bj,hc⟩ := chainsCert m R B cv
  let X : Finset Node := {true} ×ˢ I
  let Y : Finset Node := {false} ×ˢ J
  have mem (v : Node) : v ∈ X ∪ Y ↔ (v.1=true ∧ v.2∈I) ∨ (v.1=false ∧ v.2∈J) := by simp only [X,Y,mem_union,mem_product,mem_singleton]
  have h := chargeBound m S (by simpa [m,show 2*(k+1)-1=2*k+1 by omega] using hS) (X∪Y) (by
    intro p hp; rcases p with ⟨b,w⟩; rcases (mem _).mp hp with ⟨rfl,h⟩|⟨rfl,h⟩
    · simpa [R] using bi w h
    · simpa [B] using bj w h) (by
    intro p hp q hq he; rcases (mem _).mp hp with ⟨hp',hp⟩|⟨hp',hp⟩ <;> rcases (mem _).mp hq with ⟨hq',hq⟩|⟨hq',hq⟩
    all_goals obtain ⟨hb,hx,hy⟩ := he; apply Prod.ext hb; by_contra hn
    all_goals first | exact Bool.noConfusion (hp'.symm.trans (hb.trans hq')) | rcases hi _ hp _ hq hn with H|H <;> omega | rcases hj _ hp _ hq hn with H|H <;> omega)
  have dis : Disjoint X Y := by simp [X,Y,disjoint_left]
  rw [card_union_of_disjoint dis] at h; simp [X,Y] at h
  dsimp [m] at h hc; ring_nf at h ⊢; omega
end PackingBridge
namespace OMA.S_oeis_a260708
private theorem rootProof : a 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → a n = maxDiag n := by
  refine ⟨by rw [a]; decide, fun n _ => ?_⟩
  by_cases h : n%2=0
  · simpa [show 2*(n/2)=n by omega] using mainEven (n/2)
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
  rw [oddArithmetic,maxDiag]
  obtain ⟨S,hs,hc⟩ := oddLowerAll k
  have hb : ∀ j ∈ {j | ∃ T, Valid (2*k+1) T ∧ T.card = j}, j ≤ (2*k+1)*(k+1)+(k+1)/3 := by
    rintro j ⟨T,ht,rfl⟩; exact PackingBridge.upper _ _ ht
  have hm : (2*k+1)*(k+1)+(k+1)/3 ∈ {j | ∃ T, Valid (2*k+1) T ∧ T.card = j} := ⟨S,hs,hc⟩
  exact le_antisymm (le_csSup ⟨_,hb⟩ hm) (csSup_le ⟨_,hm⟩ hb)
end OMA.S_oeis_a260708

open OMA.S_oeis_a260708 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260708.main := OMA.S_oeis_a260708.rootProof
