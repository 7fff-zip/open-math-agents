import OMAStatements.S_mo_348211
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
The cardinality is the one-dimensional result of Jie Wang, *Weighted Geometric
Mean, Minimum Mediated Set, and Optimal Simple Second-Order Cone Representation*,
SIAM J. Optim. 34 (2024), Theorem 20 in arXiv:2206.05924v2. The upper bound uses
three integer weights that are halved after averaging two labels. For the
lower bound, row multilinearity expands the determinant by successor choices.
-/


namespace OMA.Mediated

open Finset Matrix

/-- Subtract the effect of one successor when that successor lies in the interior. -/
def arrow {n : ℕ} (f : Fin n → Option (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) - (if f i = some j then 1 else 0)

theorem arrow_det {n : ℕ} (f : Fin n → Option (Fin n)) :
    (arrow f).det = 0 ∨ (arrow f).det = 1 := by
  classical
  induction n with
  | zero => exact Or.inr det_isEmpty
  | succ n ih =>
    by_cases hp : ∃ i, f i = none
    · obtain ⟨i,hi⟩ := hp
      let g (u : Fin n) : Option (Fin n) :=
        if h : ∃ v, f (i.succAbove u) = some (i.succAbove v) then some h.choose else none
      have hg (u v : Fin n) :
          g u = some v ↔ f (i.succAbove u) = some (i.succAbove v) := by
        unfold g
        split_ifs with h
        · constructor
          · intro he
            have hv : h.choose = v := Option.some.inj he
            simpa only [hv] using h.choose_spec
          · intro he
            have h' : some (i.succAbove h.choose) = some (i.succAbove v) :=
              h.choose_spec.symm.trans he
            exact congrArg some (Fin.succAbove_right_injective (Option.some.inj h'))
        · exact ⟨fun he => by simp at he,fun he => (h ⟨v,he⟩).elim⟩
      have hm : (arrow f).submatrix i.succAbove i.succAbove = arrow g := by
        ext u v
        simp only [Matrix.submatrix_apply,arrow,hg,Fin.succAbove_right_injective.eq_iff]
      have he : (arrow f).det = (arrow g).det := by
        rw [det_succ_row _ i, sum_eq_single i, hm]
        · have hs : (-1 : ℤ)^(i.val+i.val) = 1 := by
            rw [← two_mul i.val,pow_mul]
            norm_num
          simp [arrow,hi,hs]
        · intro j _ hn
          simp [arrow,hi,Ne.symm hn]
        · simp
      rw [he]
      exact ih g
    · left
      have hf (i : Fin (n+1)) : ∃ j, f i = some j := by
        cases h : f i with
        | none => exact (hp ⟨i,h⟩).elim
        | some j => exact ⟨j,rfl⟩
      have hv : arrow f *ᵥ (fun _ => (1 : ℤ)) = 0 := by
        ext i
        obtain ⟨j,hj⟩ := hf i
        simp [mulVec,dotProduct,arrow,hj,sum_sub_distrib]
      exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
        (i := 0) (one_mem _)

theorem arrow_pair_det {n : ℕ} (f g : Fin n → Option (Fin n)) :
    0 ≤ (arrow f + arrow g).det ∧ (arrow f + arrow g).det ≤ (2 : ℤ)^n := by
  classical
  let M : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ := Matrix.detRowAlternating
  let pick (i : Fin n) (b : Bool) : Fin n → ℤ := fun j => if b then arrow g i j else arrow f i j
  have hsum := M.toMultilinearMap.map_sum (α := fun _ => Bool) pick
  change (Matrix.of (fun i => ∑ b : Bool, pick i b)).det =
    ∑ b : Fin n → Bool, (Matrix.of (fun i => pick i (b i))).det at hsum
  have hp : Matrix.of (fun i => ∑ b : Bool, pick i b) = arrow f + arrow g := by
    ext i j
    simp [pick,Pi.add_apply, add_comm]
  have hr (b : Fin n → Bool) : (Matrix.of (fun i => pick i (b i))).det =
      (arrow (fun i => if b i then g i else f i)).det := by
    congr 1
    ext i j
    cases e : b i <;> simp [pick,arrow,e]
  rw [hp] at hsum
  simp_rw [hr] at hsum
  rw [hsum]
  constructor
  · apply sum_nonneg
    intro b _
    rcases arrow_det (fun i => if b i then g i else f i) with h | h <;> simp [h]
  · calc
      _ ≤ ∑ _b : Fin n → Bool, (1 : ℤ) := by
        apply sum_le_sum
        intro b _
        rcases arrow_det (fun i => if b i then g i else f i) with h | h <;> simp [h]
      _ = _ := by simp

end OMA.Mediated

namespace OMA.Mediated

open Matrix Finset

theorem det_ne_zero_of_positive_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hneg : ∀ i j, i ≠ j → M i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j, M i j) : M.det ≠ 0 := by
  classical
  intro hd
  obtain ⟨v,hv,hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have existsPositive : ∃ u : ι → ℤ, M *ᵥ u = 0 ∧ ∃ j, 0 < u j := by
    by_cases h : 0 < v i
    · exact ⟨v,hMv,i,h⟩
    · refine ⟨-v,by simp [mulVec_neg,hMv],i,?_⟩
      change 0 < -v i
      change v i ≠ 0 at hi
      omega
  obtain ⟨u,hu,j,hpos⟩ := existsPositive
  have hn : (univ : Finset ι).Nonempty := ⟨j, mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' hn u
  have hm (l : ι) : u l ≤ u k := by
    rw [← hk]
    exact le_sup' u (mem_univ l)
  have hpk : 0 < u k := hpos.trans_le (hm j)
  have hz : (∑ l, M k l * u l) = 0 := congrFun hu k
  have hsmall : (∑ l, M k l * u k) ≤ ∑ l, M k l * u l := by
    apply sum_le_sum
    intro l _
    by_cases hl : k = l
    · simp [hl]
    · exact mul_le_mul_of_nonpos_left (hm l) (hneg k l hl)
  rw [←sum_mul,hz] at hsmall
  exact (not_lt_of_ge hsmall) (mul_pos (hrow k) hpk)

def optionValue {ι : Type*} (x : ι → ℤ) (j : Option ι) : ℤ :=
  (j.map x).getD 0

theorem arrow_mulVec {n : ℕ} (f : Fin n → Option (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    (arrow f *ᵥ x) i = x i - optionValue x (f i) := by
  classical
  cases h : f i with
  | none =>
    simp [mulVec,dotProduct,arrow,optionValue,h]
  | some j =>
    simp [mulVec,dotProduct,arrow,optionValue,h,sub_mul,sum_sub_distrib]

theorem det_dvd_by_vector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (x : ι → ℤ) (i : ι) (p : ℤ)
    (hp : ∀ j, p ∣ (M *ᵥ x) j) (hcop : p.gcd (x i) = 1) :
    p ∣ M.det := by
  have hrow : p ∣ (M.adjugate *ᵥ (M *ᵥ x)) i := by
    change p ∣ ∑ j, M.adjugate i j * (M *ᵥ x) j
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_right (hp j) _)
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at hrow
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hrow hcop

end OMA.Mediated

namespace OMA.Mediated

open Matrix Finset OMA.S_mo_348211

theorem lower_card {p q : ℕ} {A : Finset ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime q p) (hA : Mediated (p : ℤ) A) (hqA : (q : ℤ) ∈ A) :
    Nat.clog 2 p + 2 ≤ A.card := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have q0 : (q : ℤ) ≠ 0 := by omega
  have qp : (q : ℤ) ≠ (p : ℤ) := by omega
  let C := (A.erase 0).erase (p : ℤ)
  let n := C.card
  let e : Fin n ≃ C := (Fintype.equivFinOfCardEq (by simp [n] : Fintype.card C = n)).symm
  let x (i : Fin n) : ℤ := (e i).val
  have xmem (i : Fin n) : x i ∈ A := (mem_erase.mp (mem_erase.mp (e i).property).2).2
  have xn0 (i : Fin n) : x i ≠ 0 := (mem_erase.mp (mem_erase.mp (e i).property).2).1
  have xnp (i : Fin n) : x i ≠ (p : ℤ) := (mem_erase.mp (e i).property).1
  have hmid (i : Fin n) :
      ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ y+z=2*x i := hA.2.2.2 _ (xmem i) (xn0 i) (xnp i)
  choose y hy z hz hyz hsum using hmid
  let parent (u : ℤ) : Option (Fin n) :=
    if h : u ∈ C then some (e.symm ⟨u,h⟩) else none
  have outside {u : ℤ} (hu : u ∈ A) (hn : u ∉ C) : u = 0 ∨ u = (p : ℤ) := by
    by_cases h0 : u = 0
    · exact .inl h0
    · by_cases hp : u = (p : ℤ)
      · exact .inr hp
      · exact (hn (mem_erase.mpr ⟨hp,mem_erase.mpr ⟨h0,hu⟩⟩)).elim
  have parent_inside {u : ℤ} (hu : u ∈ C) (F : ℤ → ℤ) :
      optionValue (F ∘ x) (parent u) = F u := by
    simp [parent,hu,optionValue,x,Function.comp_def]
  let f (i : Fin n) := parent (y i)
  let g (i : Fin n) := parent (z i)
  let M := arrow f + arrow g
  let W (u : ℤ) := u*((p : ℤ)-u)
  let w := W ∘ x
  have hw (i : Fin n) : 0 ≤ w i := by
    exact mul_nonneg (hA.2.2.1 _ (xmem i)).1 (sub_nonneg.mpr (hA.2.2.1 _ (xmem i)).2)
  have parent_weight {u : ℤ} (hu : u ∈ A) : optionValue w (parent u) = W u := by
    by_cases h : u ∈ C
    · exact parent_inside h W
    · rcases outside hu h with rfl | rfl <;> simp [parent,h,optionValue,W]
  have hOff (i j : Fin n) (he : i ≠ j) : (M * diagonal w) i j ≤ 0 := by
    rw [Matrix.mul_diagonal]
    apply mul_nonpos_of_nonpos_of_nonneg _ (hw j)
    simp only [M,Matrix.add_apply,arrow,he,if_false]
    split_ifs <;> omega
  have hRow (i : Fin n) : 0 < ∑ j, (M * diagonal w) i j := by
    have he : (∑ j, (M * diagonal w) i j) =
        (W (x i) - W (y i)) + (W (x i) - W (z i)) := by
      calc
        _ = (M *ᵥ w) i := by simp only [Matrix.mul_diagonal,Matrix.mulVec,dotProduct]
        _ = _ := by
          simp only [M,add_mulVec,Pi.add_apply,arrow_mulVec,f,g,
            parent_weight (hy i),parent_weight (hz i)]; rfl
    rw [he]
    have hidentity :
        2*((W (x i)-W (y i))+(W (x i)-W (z i))) = (y i-z i)^2 := by
      unfold W
      linear_combination (y i+z i+2*x i-2*(p:ℤ)) * hsum i
    have hpq := sq_pos_of_ne_zero (sub_ne_zero.mpr (hyz i))
    omega
  have hdMul := det_ne_zero_of_positive_rows (M * diagonal w) hOff hRow
  rw [det_mul] at hdMul
  have hdn : M.det ≠ 0 := fun hz => hdMul (by simp [hz])
  have parent_mod {u : ℤ} (hu : u ∈ A) :
      (p : ℤ) ∣ u - optionValue x (parent u) := by
    by_cases h : u ∈ C
    · have he := parent_inside h id
      change optionValue x (parent u) = u at he
      simp [he]
    · rcases outside hu h with rfl | rfl <;> simp [parent,h,optionValue]
  have huv (i : Fin n) : (p : ℤ) ∣ (M *ᵥ x) i := by
    rw [show (M *ᵥ x) i =
        (y i - optionValue x (parent (y i))) +
          (z i - optionValue x (parent (z i))) by
      simp only [M,add_mulVec,Pi.add_apply,arrow_mulVec,f,g]
      have h := hsum i
      omega]
    exact dvd_add (parent_mod (hy i)) (parent_mod (hz i))
  have hqC : (q : ℤ) ∈ C := mem_erase.mpr ⟨qp,mem_erase.mpr ⟨q0,hqA⟩⟩
  let i := e.symm ⟨(q : ℤ),hqC⟩
  have hi : x i = (q : ℤ) := by simp [x,i]
  have hcg : Int.gcd (p : ℤ) (x i) = 1 := by
    rw [hi]
    change Nat.gcd p q = 1
    exact hcop.symm
  have hdvd := det_dvd_by_vector M x i (p : ℤ) huv hcg
  have bounds : 0 ≤ M.det ∧ M.det ≤ (2 : ℤ)^n := arrow_pair_det f g
  have above : 0 < M.det := lt_of_le_of_ne bounds.1 (Ne.symm hdn)
  have hb : p ≤ 2^n := by exact_mod_cast (Int.le_of_dvd above hdvd).trans bounds.2
  have hc : n+2 = A.card := by
    have hpA : (p : ℤ) ∈ A.erase 0 := mem_erase.mpr ⟨hp0,hA.2.1⟩
    have hb := card_erase_add_one hpA
    have he := card_erase_add_one hA.1
    change C.card+2=A.card
    change C.card+1=(A.erase 0).card at hb
    omega
  rw [← hc]
  exact Nat.add_le_add_right (Nat.clog_le_of_le_pow hb) 2

end OMA.Mediated

namespace OMA.Mediated

open Finset OMA.S_mo_348211

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def Triple.weight (t : Triple) : ℕ := t.a+t.b+t.c
def Triple.moment (t : Triple) : ℕ := t.a*t.x+t.b*t.y+t.c*t.z
def Triple.weightAt (t : Triple) (q : ℕ) : ℕ :=
  (if t.x=q then t.a else 0)+(if t.y=q then t.b else 0)+(if t.z=q then t.c else 0)

def Triple.rotate (t : Triple) : Triple := ⟨t.y,t.z,t.x,t.b,t.c,t.a⟩
def Triple.swap (t : Triple) : Triple := ⟨t.y,t.x,t.z,t.b,t.a,t.c⟩

def known (p q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert 0 (insert p (insert q S))

theorem known_mono {p q : ℕ} {S T : Finset ℕ} (h : S ⊆ T) : known p q S ⊆ known p q T := by
  intro a ha
  simp only [known,mem_insert] at ha ⊢
  exact ha.imp_right (Or.imp_right (Or.imp_right (h ·)))

def Trace (p q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, s ≤ p ∧ ∃ x ∈ known p q S, ∃ y ∈ known p q S, x ≠ y ∧ x+y=2*s

theorem known_le {p q : ℕ} {S : Finset ℕ} (hqp : q ≤ p) (hS : Trace p q S)
    {x : ℕ} (hx : x ∈ known p q S) : x ≤ p := by
  simp only [known,mem_insert] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact Nat.zero_le _
  · exact le_rfl
  · exact hqp
  · exact (hS _ hx).1

structure Good (p q d : ℕ) (S : Finset ℕ) (t : Triple) : Prop where
  weight : t.weight = 2^d
  moment : t.moment = 2^d*q
  hx : t.x ∈ known p q S
  hy : t.y ∈ known p q S
  hz : t.z ∈ known p q S
  trace : Trace p q S
  unresolved : q ∉ S → t.weightAt q < 2^d

theorem Good.rotate {p q d : ℕ} {S : Finset ℕ} {t : Triple} (h : Good p q d S t) :
    Good p q d S t.rotate := by
  refine ⟨?_,?_,h.hy,h.hz,h.hx,h.trace,?_⟩
  · simpa [Triple.rotate,Triple.weight,add_assoc,add_comm,add_left_comm] using h.weight
  · simpa [Triple.rotate,Triple.moment,add_assoc,add_comm,add_left_comm] using h.moment
  · intro hq
    have hu := h.unresolved hq
    change (if t.x=q then t.a else 0)+(if t.y=q then t.b else 0)+
      (if t.z=q then t.c else 0) < 2^d at hu
    change (if t.y=q then t.b else 0)+(if t.z=q then t.c else 0)+
      (if t.x=q then t.a else 0) < 2^d
    omega

theorem Good.swap {p q d : ℕ} {S : Finset ℕ} {t : Triple} (h : Good p q d S t) :
    Good p q d S t.swap := by
  refine ⟨?_,?_,h.hy,h.hx,h.hz,h.trace,?_⟩
  · simpa [Triple.swap,Triple.weight,add_comm] using h.weight
  · simpa [Triple.swap,Triple.moment,add_comm] using h.moment
  · intro hq
    have hu := h.unresolved hq
    change (if t.x=q then t.a else 0)+(if t.y=q then t.b else 0)+
      (if t.z=q then t.c else 0) < 2^d at hu
    change (if t.y=q then t.b else 0)+(if t.x=q then t.a else 0)+
      (if t.z=q then t.c else 0) < 2^d
    omega

theorem all_even_step {p q d : ℕ} {S : Finset ℕ} {t : Triple} (h : Good p q (d+1) S t)
    (ha : t.a%2 = 0) (hb : t.b%2 = 0) (hc : t.c%2 = 0) :
    ∃ s, Good p q d S s := by
  let s : Triple := ⟨t.x,t.y,t.z,t.a/2,t.b/2,t.c/2⟩
  have ha' : 2*(t.a/2)=t.a := by omega
  have hb' : 2*(t.b/2)=t.b := by omega
  have hc' : 2*(t.c/2)=t.c := by omega
  refine ⟨s,⟨?_,?_,h.hx,h.hy,h.hz,h.trace,?_⟩⟩
  · have hweight := h.weight
    change t.a+t.b+t.c=2^(d+1) at hweight
    rw [pow_succ' 2 d] at hweight
    change t.a/2+t.b/2+t.c/2=2^d
    omega
  · have he : 2*s.moment = t.moment := by
      change 2*((t.a/2)*t.x+(t.b/2)*t.y+(t.c/2)*t.z) = _
      rw [show 2*((t.a/2)*t.x+(t.b/2)*t.y+(t.c/2)*t.z) =
        (2*(t.a/2))*t.x+(2*(t.b/2))*t.y+(2*(t.c/2))*t.z by ring,ha',hb',hc']
      rfl
    rw [h.moment,pow_succ' 2 d, mul_assoc] at he
    omega
  · intro hq
    have he := h.unresolved hq
    rw [pow_succ' 2 d] at he
    simp only [Triple.weightAt,s] at he ⊢
    split_ifs at he ⊢ <;> omega

private theorem even_midpoint {x y z a b c : ℕ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (hm : (a*x+b*y+c*z)%2=0) : 2*((x+y)/2)=x+y := by
  obtain ⟨a',rfl⟩ : ∃ a', a=2*a'+1 := ⟨a/2,by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b=2*b'+1 := ⟨b/2,by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c=2*c' := ⟨c/2,by omega⟩
  rw [show (2*a'+1)*x+(2*b'+1)*y+(2*c')*z =
    (x+y)+2*(a'*x+b'*y+c'*z) by ring] at hm
  omega

theorem odd_pair_step {p q d : ℕ} {S : Finset ℕ} {t : Triple}
    (hqp : q ≤ p) (h : Good p q (d+1) S t)
    (ha : t.a%2=1) (hb : t.b%2=1) (hc : t.c%2=0) (hab : t.a≤t.b) :
    ∃ T s, S ⊆ T ∧ T.card ≤ S.card+1 ∧ Good p q d T s := by
  classical
  let m := (t.x+t.y)/2
  let T := if t.x=t.y then S else insert m S
  let s : Triple := ⟨m,t.y,t.z,t.a,(t.b-t.a)/2,t.c/2⟩
  have hmid : 2*m=t.x+t.y := by
    apply even_midpoint ha hb hc
    have hm := h.moment
    rw [pow_succ' 2 d, mul_assoc] at hm
    change (t.a*t.x+t.b*t.y+t.c*t.z)%2=0
    rw [← Triple.moment,hm]
    omega
  have hST : S ⊆ T := by
    by_cases hxy : t.x=t.y
    · simp [T,hxy]
    · simp [T,hxy,subset_insert]
  have hcard : T.card ≤ S.card+1 := by
    by_cases hxy : t.x=t.y
    · simp [T,hxy]
    · simpa [T,hxy] using card_insert_le m S
  have hk := known_mono (p := p) (q := q) hST
  have hmx : m ≤ p := by
    have hx := known_le hqp h.trace h.hx
    have hy := known_le hqp h.trace h.hy
    omega
  have hx : m ∈ known p q T := by
    by_cases hxy : t.x=t.y
    · have he : m=t.x := by omega
      rw [he]
      exact hk h.hx
    · have hmem : m ∈ T := by simp [T,hxy]
      simp [known,hmem]
  have htrace : Trace p q T := by
    intro u hu
    by_cases hmem : u∈S
    · obtain ⟨hb,x,hx,y,hy,hxy,he⟩ := h.trace u hmem
      exact ⟨hb,x,hk hx,y,hk hy,hxy,he⟩
    · have hxy : t.x ≠ t.y := by
        intro he
        exact hmem (by simpa [T,he] using hu)
      have hu' : u=m := by simpa [T,hxy,hmem] using hu
      subst u
      exact ⟨hmx,t.x,hk h.hx,t.y,hk h.hy,hxy,hmid.symm⟩
  have hd : 2*((t.b-t.a)/2) = t.b-t.a := by omega
  have hc' : 2*(t.c/2) = t.c := by omega
  refine ⟨T,s,hST,hcard,⟨?_,?_,hx,hk h.hy,hk h.hz,htrace,?_⟩⟩
  · have hw := h.weight
    simp only [Triple.weight,pow_succ',s] at hw ⊢
    omega
  · have he : 2*s.moment = t.moment := by
      calc
        _ = t.a*(2*m)+(2*((t.b-t.a)/2))*t.y+(2*(t.c/2))*t.z := by
          change 2*(t.a*m+((t.b-t.a)/2)*t.y+(t.c/2)*t.z) = _
          ring
        _ = t.moment := by
          rw [hmid,hd,hc']
          calc
            _ = t.a*t.x+(t.a+(t.b-t.a))*t.y+t.c*t.z := by ring
            _ = _ := by rw [Nat.add_sub_of_le hab]; rfl
    rw [h.moment,pow_succ' 2 d,mul_assoc] at he
    omega
  · intro hq
    have hh := h.unresolved (fun e => hq (hST e))
    rw [pow_succ' 2 d] at hh
    change (if m=q then t.a else 0)+(if t.y=q then (t.b-t.a)/2 else 0)+
      (if t.z=q then t.c/2 else 0) < 2^d
    unfold Triple.weightAt at hh
    by_cases hxy : t.x=t.y
    · have he : m=t.y := by omega
      rw [he]
      rw [hxy] at hh
      split_ifs at hh ⊢ <;> omega
    · have hm : m ≠ q := by
        intro e
        apply hq
        simp [T,hxy,e]
      rw [if_neg hm]
      split_ifs at hh ⊢ <;> omega

theorem step_pair {p q d : ℕ} {S : Finset ℕ} {t : Triple}
    (hqp : q ≤ p) (h : Good p q (d+1) S t) (ha : t.a%2=1) (hb : t.b%2=1) (hc : t.c%2=0) :
    ∃ T s, S ⊆ T ∧ T.card ≤ S.card+1 ∧ Good p q d T s := by
  by_cases hab : t.a≤t.b
  · exact odd_pair_step hqp h ha hb hc hab
  · exact odd_pair_step hqp h.swap hb ha hc (le_of_not_ge hab)

theorem next_layer {p q d : ℕ} {S : Finset ℕ} {t : Triple}
    (hqp : q ≤ p) (h : Good p q (d+1) S t) :
    ∃ T s, S ⊆ T ∧ T.card ≤ S.card+1 ∧ Good p q d T s := by
  have hw := h.weight
  rw [pow_succ' 2 d] at hw
  change t.a+t.b+t.c=2*(2^d) at hw
  by_cases ha : t.a%2=0 <;> by_cases hb : t.b%2=0
  · obtain ⟨s,hs⟩ := all_even_step h ha hb (by omega)
    exact ⟨S,s,Subset.rfl,Nat.le_succ _,hs⟩
  · have hc : t.c%2=1 := by omega
    exact step_pair hqp h.rotate (show t.b%2=1 by omega) hc ha
  · have hc : t.c%2=1 := by omega
    exact step_pair hqp h.rotate.rotate hc (show t.a%2=1 by omega) hb
  · exact step_pair hqp h (by omega) (by omega) (by omega)

end OMA.Mediated

namespace OMA.Mediated

open Finset OMA.S_mo_348211

theorem reach_target {p q : ℕ} (hqp : q ≤ p) (d : ℕ) (S : Finset ℕ) (t : Triple)
    (h : Good p q d S t) :
    ∃ T, q ∈ T ∧ Trace p q T ∧ T.card ≤ S.card+d := by
  induction d generalizing S t with
  | zero =>
    refine ⟨S,?_,h.trace,by simp⟩
    by_contra hn
    have ha := h.weight
    have hv := h.moment
    have hx := h.unresolved hn
    simp only [Triple.weight,pow_zero] at ha
    simp only [Triple.moment,pow_zero,one_mul] at hv
    simp only [Triple.weightAt,pow_zero] at hx
    have hcases : (t.a=1 ∧ t.b=0 ∧ t.c=0) ∨ (t.a=0 ∧ t.b=1 ∧ t.c=0) ∨
        (t.a=0 ∧ t.b=0 ∧ t.c=1) := by omega
    rcases hcases with hc | hc | hc
    · have he : t.x=q := by simpa [hc.1,hc.2.1,hc.2.2] using hv
      simp [hc.1,he] at hx
    · have he : t.y=q := by simpa [hc.1,hc.2.1,hc.2.2] using hv
      simp [hc.2.1,he] at hx
    · have he : t.z=q := by simpa [hc.1,hc.2.1,hc.2.2] using hv
      simp [hc.2.2,he] at hx
  | succ d ih =>
    obtain ⟨T,s,_,hc,hs⟩ := next_layer hqp h
    obtain ⟨U,hq,hU,hb⟩ := ih T s hs
    exact ⟨U,hq,hU,by omega⟩

theorem upper_card {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    ∃ A : Finset ℤ, Mediated (p : ℤ) A ∧ (q : ℤ) ∈ A ∧ A.card ≤ Nat.clog 2 p+2 := by
  classical
  let d := Nat.clog 2 p
  let t : Triple := ⟨0,p,q,p-q,q,2^d-p⟩
  have hp : p ≤ 2^d := Nat.le_pow_clog (by decide) p
  have hg : Good p q d ∅ t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · change (p-q)+q+(2^d-p)=2^d
      omega
    · change (p-q)*0+q*p+(2^d-p)*q=2^d*q
      rw [mul_zero,zero_add,mul_comm q p,← Nat.add_mul,Nat.add_sub_of_le hp]
    · simp [known,t]
    · simp [known,t]
    · simp [known,t]
    · simp [Trace]
    · intro _
      simp [Triple.weightAt,t,ne_of_lt hq,ne_of_gt hqp]
      omega
  obtain ⟨T,hqT,hTrace,hCard⟩ := reach_target hqp.le d ∅ t hg
  let N := insert 0 (insert p T)
  let inj : ℕ ↪ ℤ := ⟨Int.ofNat,by intro a b h; exact Int.ofNat.inj h⟩
  let A := N.map inj
  have hknown : known p q T = N := by unfold known N; rw [insert_eq_of_mem hqT]
  have hmem (x : ℕ) : (x : ℤ) ∈ A ↔ x ∈ N := by
    change inj x ∈ N.map inj ↔ x ∈ N
    exact Finset.mem_map' inj
  have hbound {x : ℕ} (hx : x ∈ N) : x ≤ p :=
    known_le hqp.le hTrace (by rwa [hknown])
  refine ⟨A,⟨(hmem 0).2 (by simp [N]),(hmem p).2 (by simp [N]),?_,?_⟩,
    (hmem q).2 (by simp [N,hqT]),?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change (0 : ℤ) ≤ (y : ℤ) ∧ (y : ℤ) ≤ (p : ℤ)
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast hbound hy⟩
  · intro x hx h0 hxp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hyT : y ∈ T := by
      simp only [N,Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact (h0 rfl).elim
      · exact (hxp rfl).elim
      · exact hy
    obtain ⟨_,l,hl,r,hr,hne,he⟩ := hTrace y hyT
    rw [hknown] at hl hr
    refine ⟨(l : ℤ),(hmem l).2 hl,(r : ℤ),(hmem r).2 hr,?_,?_⟩
    · exact_mod_cast hne
    · change (l : ℤ)+(r : ℤ)=2*(y : ℤ)
      exact_mod_cast he
  · change (N.map inj).card ≤ d+2
    rw [Finset.card_map]
    have h0 := card_insert_le (0:ℕ) (insert p T)
    have hp := card_insert_le p T
    simp only [card_empty,zero_add] at hCard
    change (insert 0 (insert p T)).card ≤ d+2
    omega

end OMA.Mediated

theorem OMA.solution : type_of% @OMA.S_mo_348211.main := by
  intro p q hq hqp hcop
  obtain ⟨A,hA,hqA,hu⟩ := OMA.Mediated.upper_card hq hqp
  have hl := OMA.Mediated.lower_card hq hqp hcop hA hqA
  refine ⟨⟨A,hA,hqA,le_antisymm hu hl⟩,?_⟩
  intro c hc
  obtain ⟨C,hC,hqC,rfl⟩ := hc
  exact OMA.Mediated.lower_card hq hqp hcop hC hqC
