import OMAStatements.S_oeis_a332710

/-!
Proof that the minimum of row n of the menage triangle A332709 is its first entry T(n,3), and that
T(n,3) is the Shevelev-Moses formula for A258664(n).

The first sections (rook placements, inclusion-exclusion on a board whose forbidden cells form two
paths, the two-path formula for a fixed image, reflection and monotonicity of the rows) are the lemma
chain of the merged proof of oeis-a332709 in this repository, reused unchanged. The last section is
new: the row minimum is the entry at k = 3, and the two-path formula at k = 3 is rewritten into the
double sum that defines A258664.
-/

/-! # Completing a partial permutation

Nonattacking rooks specify a bijection between their occupied rows and
columns. On the complementary sets the permutation is completely free.
-/

namespace Conjectures.Rook
noncomputable section
open Finset Equiv
variable {ι α : Type*}

abbrev Free (r : ι ↪ α) := {x : α // x ∉ Set.range r}
abbrev Ext (r c : ι ↪ α) := {π : Equiv.Perm α // ∀ i, π (r i)=c i}

def split (r : ι ↪ α) : ι ⊕ Free r ≃ α := by
  classical
  exact ((Equiv.ofInjective r r.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x∈Set.range r))

theorem split_used (r : ι ↪ α) (i : ι) : split r (.inl i)=r i := rfl
theorem split_free (r : ι ↪ α) (o : Free r) : split r (.inr o)=o.val := rfl

def assemble (r c : ι ↪ α) (e : Free r ≃ Free c) : Equiv.Perm α :=
  ((split r).symm.trans ((Equiv.refl ι).sumCongr e)).trans (split c)

theorem assemble_used (r c : ι ↪ α) (e : Free r ≃ Free c) (i : ι) :
    assemble r c e (r i)=c i := by
  have hi : (split r).symm (r i)=.inl i := (split r).symm_apply_eq.mpr (split_used r i).symm
  simp [assemble,hi,split_used]

theorem assemble_free (r c : ι ↪ α) (e : Free r ≃ Free c) (o : Free r) :
    assemble r c e o.val=(e o).val := by
  have hi : (split r).symm o.val=.inr o := (split r).symm_apply_eq.mpr (split_free r o).symm
  simp [assemble,hi,split_free]

def completion (r c : ι ↪ α) : (Free r ≃ Free c) ≃ Ext r c := by
  let φ (e : Free r ≃ Free c) : Ext r c := ⟨assemble r c e,assemble_used _ _ _⟩
  apply Equiv.ofBijective φ
  constructor
  · intro e e' h
    ext o
    have he := congrArg (fun π : Ext r c => π.val o.val) h
    simpa only [φ,assemble_free] using he
  · intro π
    have hf (x : α) : x∉Set.range r ↔ π.1 x∉Set.range c := by
      constructor
      · rintro hx ⟨i,hi⟩
        exact hx ⟨i,π.1.injective ((π.2 i).trans hi)⟩
      · rintro hx ⟨i,rfl⟩
        exact hx ⟨i,(π.2 i).symm⟩
    let e : Free r ≃ Free c := π.1.subtypeEquiv hf
    refine ⟨e,Subtype.ext (Equiv.ext fun x => ?_)⟩
    by_cases h : x∈Set.range r
    · obtain ⟨i,rfl⟩ := h
      exact (assemble_used r c e i).trans (π.2 i).symm
    · exact assemble_free r c e ⟨x,h⟩

theorem free_card [Fintype α] [Fintype ι] (r : ι ↪ α) :
    Nat.card (Free r)=Fintype.card α-Fintype.card ι := by
  classical
  change Nat.card ↥((Set.range r)ᶜ)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_range]

theorem extensions_card [Fintype α] [Fintype ι] (r c : ι ↪ α) :
    Nat.card (Ext r c)=(Fintype.card α-Fintype.card ι).factorial := by
  classical
  let : Fintype (Free r) := Fintype.ofFinite _
  let : Fintype (Free c) := Fintype.ofFinite _
  have h : Fintype.card (Free r)=Fintype.card (Free c) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,free_card,free_card]
  let e := Fintype.equivOfCardEq h
  rw [← Nat.card_congr (completion r c),Nat.card_eq_fintype_card,Fintype.card_equiv e,
    ← Nat.card_eq_fintype_card,free_card]

end
end Conjectures.Rook

/-! # Inclusion–exclusion for a forbidden board -/

namespace Conjectures.Rook
open Finset Equiv
noncomputable section

variable {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]

def compatible (r c : ι → α) (s : Finset ι) : Prop :=
  Set.InjOn r s ∧ Set.InjOn c s

def avoiding (s : Finset ι) (r c : ι → α) :=
  (Finset.univ : Finset (Equiv.Perm α)).filter fun π => ∀ i∈s, π (r i)≠c i

def event (r c : ι → α) (i : ι) :=
  (Finset.univ : Finset (Equiv.Perm α)).filter fun π => π (r i)=c i

private theorem all_events (s : Finset ι) (r c : ι → α) (π : Equiv.Perm α) :
    π∈s.inf (event r c) ↔ ∀ i∈s, π (r i)=c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [event,ih]

private theorem all_avoided (s : Finset ι) (r c : ι → α) :
    avoiding s r c=s.inf (fun i => (event r c i)ᶜ) := by
  ext π
  simp only [avoiding,mem_filter,mem_univ,true_and]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [ih,event]

private def restricted {s : Finset ι} {r : ι → α} (hr : Set.InjOn r s) : ↥s ↪ α :=
  ⟨fun i => r i,fun i j h => Subtype.ext (hr i.2 j.2 h)⟩

theorem matching_card (s : Finset ι) (r c : ι → α) (h : compatible r c s) :
    (s.inf (event r c)).card=(Fintype.card α-s.card).factorial := by
  let e : ↥(s.inf (event r c)) ≃ Ext (restricted h.1) (restricted h.2) :=
    Equiv.subtypeEquivProp (funext fun π => propext <| (all_events _ _ _ _).trans <| by
      constructor
      · exact fun h i => h i i.2
      · exact fun h i hi => h ⟨i,hi⟩)
  have hcard := (Nat.card_congr e).trans (extensions_card (restricted h.1) (restricted h.2))
  simpa using hcard

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem compatible_of_hit {s : Finset ι} {r c : ι → α}
    (hinj : Set.InjOn (fun i => (r i,c i)) s) {π : Equiv.Perm α}
    (h : ∀ i∈s, π (r i)=c i) : compatible r c s := by
  constructor
  · intro i hi j hj he
    apply hinj hi hj
    exact Prod.ext he ((h i hi).symm.trans ((congrArg π he).trans (h j hj)))
  · intro i hi j hj he
    apply hinj hi hj
    exact Prod.ext (π.injective ((h i hi).trans (he.trans (h j hj).symm))) he

open scoped Classical in
theorem inclusion (s : Finset ι) (r c : ι → α) (hi : Set.InjOn (fun i => (r i,c i)) s) :
    ((avoiding s r c).card:ℤ)=
      ∑ t ∈ s.powerset.filter (compatible r c),
        (-1:ℤ)^t.card*((Fintype.card α-t.card).factorial:ℤ) := by
  classical
  rw [all_avoided,Finset.inclusion_exclusion_card_inf_compl,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : compatible r c t
  · simp [h,matching_card t r c h]
  · have he : t.inf (event r c)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro π hp
      exact h (compatible_of_hit (hi.mono (Finset.mem_powerset.mp ht)) ((all_events _ _ _ _).mp hp))
    simp [h,he]

end
end Conjectures.Rook

/-! # Matchings of one path and two disjoint paths

The edges selected in a linear path have nonconsecutive indices.
Deleting the last vertex gives the two terms of a Fibonacci recurrence.
-/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def Sparse (s : Finset ℕ) := ∀ i∈s, i+1∉s

def family (l : ℕ) : Finset (Finset ℕ) :=
  ((range (l-1)).powerset).filter (fun s => ∀ i∈s, i+1∉s)

theorem family_iff {l : ℕ} {s : Finset ℕ} :
    s∈family l ↔ (∀ i∈s, i<l-1) ∧ Sparse s := by
  simp only [family,mem_filter,mem_powerset,Sparse,Finset.subset_iff,mem_range]

theorem smaller {l : ℕ} {s : Finset ℕ} (hs : s∈family l) : l∉s := by
  intro h
  have := (family_iff.mp hs).1 l h
  omega

theorem last_cases (n : ℕ) : family (n+2)=family (n+1) ∪ (family n).image (insert n) := by
  ext s
  rw [mem_union,mem_image]
  constructor
  · intro hs
    obtain ⟨hb,hd⟩ := family_iff.mp hs
    by_cases h : n∈s
    · right
      refine ⟨s.erase n,family_iff.mpr ⟨?_,?_⟩,Finset.insert_erase h⟩
      · intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have hle := hb i hi
        have hprev : i+1≠n := by intro e; exact hd i hi (e ▸ h)
        omega
      · intro i hi he
        exact hd i (mem_of_mem_erase hi) (mem_of_mem_erase he)
    · left
      exact family_iff.mpr ⟨fun i hi => by
        have := hb i hi
        have hne : i≠n := fun e => h (e ▸ hi)
        omega,hd⟩
  · rintro (hs|⟨t,ht,rfl⟩)
    · obtain ⟨hb,hd⟩ := family_iff.mp hs
      exact family_iff.mpr ⟨fun i hi => by have := hb i hi; omega,hd⟩
    · obtain ⟨hb,hd⟩ := family_iff.mp ht
      refine family_iff.mpr ⟨?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · omega
        · have := hb i hi; omega
      · intro i hi hi'
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hi' with he|he
        · omega
        · have := hb _ he; omega
        · have := hb _ hi; omega
        · exact hd i hi he

def eval (l : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ family l, f s.card
def shift (f : ℕ → ℤ) (j : ℕ) := f (j+1)

theorem eval_zero (f : ℕ → ℤ) : eval 0 f=f 0 := by simp [eval,family,Finset.filter_singleton]
theorem eval_one (f : ℕ → ℤ) : eval 1 f=f 0 := by simp [eval,family,Finset.filter_singleton]

theorem eval_rec (n : ℕ) (f : ℕ → ℤ) : eval (n+2) f=eval (n+1) f+eval n (shift f) := by
  simp only [eval,last_cases]
  rw [sum_union]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro s hs
      rw [card_insert_of_notMem (smaller hs)]
      rfl
    · intro s hs t ht e
      simpa [smaller hs,smaller ht] using congrArg (fun u : Finset ℕ => u.erase n) e
  · apply disjoint_left.mpr
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    have he := (family_iff.mp hs).1 n (mem_insert_self ..)
    omega

def pair (a b : ℕ) (f : ℕ → ℤ) : ℤ := eval a (fun i => eval b (fun j => f (i+j)))

theorem pair_swap (a b : ℕ) (f : ℕ → ℤ) : pair a b f=pair b a f := by
  unfold pair eval
  rw [sum_comm]
  simp only [Nat.add_comm]

theorem pair_left (a b : ℕ) (f : ℕ → ℤ) :
    pair (a+2) b f=pair (a+1) b f+pair a b (shift f) := by
  unfold pair
  rw [eval_rec]
  congr 1
  apply congrArg (eval a)
  funext i
  change eval b (fun j => f (i+1+j))=eval b (fun j => f (i+j+1))
  simp [Nat.add_right_comm]

theorem pair_right (a b : ℕ) (f : ℕ → ℤ) :
    pair a (b+2) f=pair a (b+1) f+pair a b (shift f) := by
  rw [pair_swap,pair_left,pair_swap (b+1),pair_swap b]

theorem pair_zero (b : ℕ) (f : ℕ → ℤ) : pair 0 b f=eval b f := by simp [pair,eval_zero]
theorem pair_one (b : ℕ) (f : ℕ → ℤ) : pair 1 b f=eval b f := by simp [pair,eval_one]

theorem cassini (a d : ℕ) (f : ℕ → ℤ) :
    pair (a+1) (a+d+1) f-pair a (a+d+2) f=
      (-1:ℤ)^(a+1)*eval d (fun j => f (j+(a+1))) := by
  induction a generalizing f with
  | zero =>
    simp [pair_one,pair_zero,eval_rec]
    rfl
  | succ a ih =>
    have h := ih (shift f)
    change pair (a+2) (a+1+d+1) f-pair (a+1) (a+1+d+2) f=_
    rw [show a+1+d+1=a+d+2 by omega,show a+1+d+2=(a+d+1)+2 by omega,
      pair_left,pair_right (a+1) (a+d+1) f]
    have hs : (fun j => shift f (j+(a+1)))=(fun j => f (j+(a+1+1))) := by
      funext j
      simp [shift,Nat.add_assoc]
    rw [hs] at h
    rw [pow_succ]
    linarith

end
end Conjectures.Rook.Path

/-! # The number of matchings of each size in a path -/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def delta (j i : ℕ) : ℤ := if i=j then 1 else 0

theorem path_multiplicity (l j : ℕ) : eval l (delta j)=(Nat.choose (l-j) j:ℤ) := by
  induction l using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [eval_zero]
    cases j <;> simp [delta]
  | one =>
    rw [eval_one]
    cases j with
    | zero => simp [delta]
    | succ j => cases j <;> simp [delta]
  | more l h₀ h₁ =>
    rw [eval_rec,h₁]
    cases j with
    | zero =>
      have h : shift (delta 0)=(fun _ => 0) := by funext i; simp [shift,delta]
      simp [h,eval]
    | succ j =>
      have h : shift (delta (j+1))=delta j := by funext i; simp [shift,delta]
      rw [h,h₀]
      by_cases hle : j≤l
      · rw [show l+2-(j+1)=(l-j)+1 by omega,Nat.choose_succ_succ,
          show l+1-(j+1)=l-j by omega,Nat.cast_add]
        ring
      · have hj : l+2-(j+1)<j+1 := by omega
        rw [Nat.choose_eq_zero_of_lt hj,
          Nat.choose_eq_zero_of_lt (show l-j<j by omega),
          Nat.choose_eq_zero_of_lt (show l+1-(j+1)<j+1 by omega)]
        simp

theorem eval_formula (l : ℕ) (f : ℕ → ℤ) :
    eval l f=∑ j ∈ range (l+1), (Nat.choose (l-j) j:ℤ)*f j := by
  simp_rw [← path_multiplicity]
  unfold eval
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have hb : s.card<l+1 := by
    have e := Finset.card_le_card (show s⊆range (l-1) from
      fun _ hi => mem_range.mpr ((family_iff.mp hs).1 _ hi))
    rw [Finset.card_range] at e
    omega
  simp [delta,ite_mul,mem_range,hb]

theorem odd_formula (d : ℕ) (f : ℕ → ℤ) :
    eval (2*d+1) f=∑ j ∈ range (d+1), (Nat.choose (2*d+1-j) j:ℤ)*f j := by
  rw [eval_formula]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj h
  have hi : d+1≤j := by simpa using h
  simp [Nat.choose_eq_zero_of_lt (show 2*d+1-j<j by omega)]

end
end Conjectures.Rook.Path

/-! # Evaluating boards whose forbidden cells form two paths

The indexing of the forbidden cells is faithful. Within each component,
two cells attack each other precisely when their edge indices differ by
one. The signed factorial sum therefore factors into two path sums.
-/

namespace Conjectures.Rook.Path
open Finset
open scoped Classical
noncomputable section

abbrev Idx := ℕ ⊕ ℕ
def successor : Idx → Idx := Sum.map Nat.succ Nat.succ
def edges (a b : ℕ) : Finset Idx := (range (a-1)).disjSum (range (b-1))

theorem succ_ne (x : Idx) : successor x≠x := by cases x <;> simp [successor]

theorem sparse_sides (s : Finset Idx) :
    (∀ i∈s, successor i∉s) ↔ Sparse s.toLeft ∧ Sparse s.toRight := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [successor] using h (.inl i) (mem_toLeft.mp hi),
      fun i hi => by simpa [successor] using h (.inr i) (mem_toRight.mp hi)⟩
  · rintro ⟨hl,hr⟩ (i|i) hi
    · simpa only [successor,Sum.map_inl,← mem_toLeft] using hl i (mem_toLeft.mpr hi)
    · simpa only [successor,Sum.map_inr,← mem_toRight] using hr i (mem_toRight.mpr hi)

def Neighbors {α : Type*} (e : Finset Idx) (r c : Idx → α) : Prop :=
  ∀ i∈e, ∀ j∈e, i≠j →
    (r i=r j ∨ c i=c j ↔ successor i=j ∨ successor j=i)

theorem compatible_iff {α : Type*} {e s : Finset Idx} {r c : Idx → α}
    (hn : Neighbors e r c) (hs : s⊆e) :
    compatible r c s ↔ Sparse s.toLeft ∧ Sparse s.toRight := by
  rw [← sparse_sides]
  constructor
  · rintro ⟨hr,hc⟩ i hi hj
    have hh := (hn i (hs hi) _ (hs hj) (succ_ne i).symm).mpr (Or.inl rfl)
    rcases hh with h|h
    · exact (succ_ne i) (hr hi hj h).symm
    · exact (succ_ne i) (hc hi hj h).symm
  · intro h
    have inj (i j : Idx) (hi : i∈s) (hj : j∈s) :
        r i=r j ∨ c i=c j → i=j := by
      intro hh
      by_contra he
      rcases (hn i (hs hi) j (hs hj) he).mp hh with e'|e'
      · exact h i hi (e' ▸ hj)
      · exact h j hj (e' ▸ hi)
    exact ⟨fun _ hi _ hj e => inj _ _ hi hj (Or.inl e),
      fun _ hi _ hj e => inj _ _ hi hj (Or.inr e)⟩

theorem matching_family {α : Type*} (a b : ℕ) {r c : Idx → α}
    (hn : Neighbors (edges a b) r c) :
    (edges a b).powerset.filter (compatible r c)=
      ((family a) ×ˢ (family b)).image (fun p => p.1.disjSum p.2) := by
  ext s
  simp only [mem_filter,mem_powerset,mem_image,mem_product]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨hl,hr⟩ := (compatible_iff hn hs).mp hc
    have hsub := Finset.subset_disjSum.mp hs
    refine ⟨(s.toLeft,s.toRight),⟨family_iff.mpr ⟨?_,hl⟩,family_iff.mpr ⟨?_,hr⟩⟩,
      toLeft_disjSum_toRight⟩
    · exact fun _ hi => mem_range.mp (hsub.1 hi)
    · exact fun _ hi => mem_range.mp (hsub.2 hi)
  · rintro ⟨⟨l,t⟩,⟨hl,ht⟩,rfl⟩
    obtain ⟨h₁,h₂⟩ := family_iff.mp hl
    obtain ⟨h₃,h₄⟩ := family_iff.mp ht
    have hs : l.disjSum t ⊆ edges a b := by
      apply Finset.subset_disjSum.mpr
      simpa only [toLeft_disjSum,toRight_disjSum] using
        And.intro (show l⊆range (a-1) from fun _ h => mem_range.mpr (h₁ _ h))
          (show t⊆range (b-1) from fun _ h => mem_range.mpr (h₃ _ h))
    exact ⟨hs,(compatible_iff hn hs).mpr (by simpa using And.intro h₂ h₄)⟩

def signedFact (N j : ℕ) : ℤ := (-1:ℤ)^j*(N-j).factorial

theorem board_eval {α : Type*} [Fintype α] [DecidableEq α]
    (a b : ℕ) (r c : Idx → α)
    (hi : Set.InjOn (fun i => (r i,c i)) (edges a b))
    (hn : Neighbors (edges a b) r c) :
    ((avoiding (edges a b) r c).card:ℤ)=pair a b (signedFact (Fintype.card α)) := by
  rw [inclusion _ _ _ hi,matching_family a b hn,sum_image]
  · rw [Finset.sum_product]
    simp [pair,eval,signedFact,card_disjSum]
  · intro x _ y _ h
    exact Prod.ext (Finset.disjSum_inj.mp h).1 (Finset.disjSum_inj.mp h).2

end
end Conjectures.Rook.Path

/-! # The two path components of the reduced ménage board

Left-component edges alternate from column to row, right-component edges
from row to column. The formulas also allow an odd-length path with
an extra isolated vertex in the square board.
-/

namespace Conjectures.Menage
open Finset Conjectures.Rook Conjectures.Rook.Path
noncomputable section

def rowNat (p : ℕ) : Idx → ℕ
  | .inl h => h/2
  | .inr h => p+(h+1)/2

def colNat (p : ℕ) : Idx → ℕ
  | .inl h => (h+1)/2
  | .inr h => p+h/2

def coordinate {N : ℕ} (hN : 0<N) (z : ℕ) : Fin N :=
  if hz : z<N then ⟨z,hz⟩ else ⟨0,hN⟩

theorem coord_val {N z : ℕ} (hN : 0<N) (hz : z<N) :
    (coordinate hN z).val=z := by simp [coordinate,hz]

def rowAt (p q : ℕ) (hN : 0<p+q) (e : Idx) := coordinate hN (rowNat p e)
def colAt (p q : ℕ) (hN : 0<p+q) (e : Idx) := coordinate hN (colNat p e)

theorem coord_bounds {a b p q : ℕ} (ha : a≤2*p) (hb : b≤2*q) (i : Idx) (hi : i∈edges a b) :
    rowNat p i<p+q ∧ colNat p i<p+q := by
  cases i with
  | inl i => simp [edges] at hi; simp only [rowNat,colNat]; omega
  | inr i => simp [edges] at hi; simp only [rowNat,colNat]; omega

theorem coordinates {a b p q : ℕ} (ha : a≤2*p) (hb : b≤2*q) (hN : 0<p+q)
    (i : Idx) (hi : i∈edges a b) :
    (rowAt p q hN i).val=rowNat p i ∧ (colAt p q hN i).val=colNat p i :=
  ⟨coord_val _ (coord_bounds ha hb i hi).1,coord_val _ (coord_bounds ha hb i hi).2⟩

theorem faithful {a b p q : ℕ} (ha : a≤2*p) (hb : b≤2*q) (hN : 0<p+q) :
    Set.InjOn (fun e => (rowAt p q hN e,colAt p q hN e)) (edges a b) := by
  intro i hi j hj h
  have hr := congrArg (fun z : Fin (p+q) × Fin (p+q) => z.1.val) h
  have hc := congrArg (fun z : Fin (p+q) × Fin (p+q) => z.2.val) h
  change (rowAt _ _ _ i).val=(rowAt _ _ _ j).val at hr
  change (colAt _ _ _ i).val=(colAt _ _ _ j).val at hc
  rw [(coordinates ha hb hN _ hi).1,(coordinates ha hb hN _ hj).1] at hr
  rw [(coordinates ha hb hN _ hi).2,(coordinates ha hb hN _ hj).2] at hc
  cases i <;> cases j <;> simp_all [edges,rowNat,colNat] <;> omega

theorem neighbors {a b p q : ℕ} (ha : a≤2*p) (hb : b≤2*q) (hN : 0<p+q) :
    Neighbors (edges a b) (rowAt p q hN) (colAt p q hN) := by
  intro i hi j hj hij
  rw [Fin.ext_iff,Fin.ext_iff,(coordinates ha hb hN _ hi).1,(coordinates ha hb hN _ hj).1,
    (coordinates ha hb hN _ hi).2,(coordinates ha hb hN _ hj).2]
  cases i <;> cases j <;> simp_all [successor,edges,rowNat,colNat] <;> omega

def originalCol (p N j : ℕ) := if j<p then j+1 else if j+1=N then 0 else j+2

def forbidden (p N i j : ℕ) : Prop :=
  originalCol p N j=i+1 ∨ originalCol p N j=(if i+1=N then 0 else i+2)

theorem forbidden_iff {p q i j : ℕ} (_hp : 0<p) (hq : 0<q) (hi : i<p+q) (hj : j<p+q) :
    forbidden p (p+q) i j ↔
      (i<p ∧ j<p ∧ (i=j ∨ j=i+1)) ∨
      (p ≤ i ∧ p ≤ j ∧ (i=j ∨ i=j+1)) := by
  unfold forbidden originalCol
  split_ifs <;> constructor <;> intro hx <;> try omega
  all_goals simp_all <;> omega

theorem occurs {p q i j : ℕ} (hp : 0<p) (hq : 0<q) (hi : i<p+q) (hj : j<p+q) :
    forbidden p (p+q) i j ↔ ∃ e∈edges (2*p) (2*q), rowNat p e=i ∧ colNat p e=j := by
  rw [forbidden_iff hp hq hi hj]
  constructor
  · rintro (⟨h₁,h₂,h|h⟩|⟨h₁,h₂,h|h⟩)
    · exact ⟨.inl (2*i),by simp [edges]; omega,by simp [rowNat,colNat]; omega⟩
    · exact ⟨.inl (2*i+1),by simp [edges]; omega,by simp [rowNat,colNat]; omega⟩
    · exact ⟨.inr (2*(i-p)),by simp [edges]; omega,by simp [rowNat,colNat]; omega⟩
    · exact ⟨.inr (2*(j-p)+1),by simp [edges]; omega,by simp [rowNat,colNat]; omega⟩
  · rintro ⟨e,he,rfl,rfl⟩
    cases e <;> simp_all [edges,rowNat,colNat] <;> omega

end
end Conjectures.Menage

/-! # From ménage permutations to the two forbidden paths

We fix the image of the first row. The remaining row labels start at one.
The remaining column labels run from one up to the removed column, skip
it, and wrap around to zero. In those coordinates, the forbidden cells
are exactly the alternating edges of the two path components.
-/

namespace Conjectures.Menage
open Finset Equiv Conjectures.Rook Conjectures.Rook.Path
noncomputable section

def isMenage {N : ℕ} (π : Equiv.Perm (Fin (N+1))) :=
  ∀ i, π i≠i ∧ π i≠finRotate (N+1) i

def fiber (N k : ℕ) := {π : Equiv.Perm (Fin (N+1)) // (π 0).val=k ∧ isMenage π}

def lifted {α β : Type*} (r c : Option α ≃ β) (π : Equiv.Perm α) : Equiv.Perm β :=
  (r.symm.trans π.optionCongr).trans c

theorem lift_none {α β : Type*} (r c : Option α ≃ β) (π : Equiv.Perm α) :
    lifted r c π (r none)=c none := by simp [lifted]

theorem lift_some {α β : Type*} (r c : Option α ≃ β) (π : Equiv.Perm α) (i : α) :
    lifted r c π (r (some i))=c (some (π i)) := by simp [lifted]

theorem lift_injective {α β : Type*} (r c : Option α ≃ β) : Function.Injective (lifted r c) := by
  intro π τ h
  ext i
  have e := congrArg (fun g : Equiv.Perm β => g (r (some i))) h
  rw [lift_some,lift_some] at e
  exact Option.some.inj (c.injective e)

theorem lift_surjective {α β : Type*} (r c : Option α ≃ β) (τ : Equiv.Perm β)
    (h : τ (r none)=c none) : ∃ π : Equiv.Perm α, lifted r c π=τ := by
  let e := (r.trans τ).trans c.symm
  have h₀ : e none=none := by simp [e,h]
  refine ⟨e.removeNone,Equiv.ext fun j => ?_⟩
  obtain ⟨i,rfl⟩ := r.surjective j
  cases i with
  | none => exact (lift_none ..).trans h.symm
  | some i =>
    rw [lift_some]
    have hsome : ∃ t, e (some i)=some t := by
      cases v : e (some i) with
      | none => exact False.elim (Option.some_ne_none i (e.injective (v.trans h₀.symm)))
      | some t => exact ⟨t,rfl⟩
    rw [Equiv.removeNone_some _ hsome]
    simp [e]

def rows (N : ℕ) : Option (Fin N) ≃ Fin (N+1) := (finSuccEquiv N).symm

def cols (p q : ℕ) : Option (Fin (p+q)) ≃ Fin (p+q+1) :=
  (finSuccEquiv' (⟨p,by omega⟩ : Fin (p+q+1))).symm.trans (finRotate _)

theorem cols_none (p q : ℕ) (hq : 0<q) : ((cols p q) none).val=p+1 := by
  simp only [cols,Equiv.trans_apply,finSuccEquiv'_symm_none]
  exact coe_finRotate_of_ne_last (by intro h; have := congrArg Fin.val h; simp at this; omega)

theorem cols_some (p q : ℕ) (j : Fin (p+q)) :
    ((cols p q) (some j)).val=originalCol p (p+q) j.val := by
  let hole : Fin (p+q+1) := ⟨p,by omega⟩
  change ((finRotate _) (hole.succAbove j)).val=_
  by_cases h : j.val<p
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc<hole from h),coe_finRotate_of_ne_last
      (Fin.castSucc_ne_last j)]
    simp [originalCol,h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show hole≤j.castSucc from le_of_not_gt h),coe_finRotate]
    simp [originalCol,h,Fin.ext_iff]

def extend (p q : ℕ) := lifted (rows (p+q)) (cols p q)

theorem extend_zero {p q : ℕ} (hq : 0<q) (π : Equiv.Perm (Fin (p+q))) :
    ((extend p q π) 0).val=p+1 := by
  have h := lift_none (rows (p+q)) (cols p q) π
  simpa only [extend,rows,finSuccEquiv_symm_none] using
    (congrArg Fin.val h).trans (cols_none p q hq)

theorem extend_succ (p q : ℕ) (π : Equiv.Perm (Fin (p+q))) (i : Fin (p+q)) :
    ((extend p q π) i.succ).val=originalCol p (p+q) (π i).val := by
  have h := lift_some (rows (p+q)) (cols p q) π i
  simpa only [extend,rows,finSuccEquiv_symm_some] using
    (congrArg Fin.val h).trans (cols_some p q (π i))

theorem extend_iff {p q : ℕ} (hp : 0<p) (hq : 0<q) (π : Equiv.Perm (Fin (p+q))) :
    isMenage (extend p q π) ↔ ∀ i : Fin (p+q), ¬forbidden p (p+q) i.val (π i).val := by
  have htest (i : Fin (p+q)) :
      ((extend p q π) i.succ≠i.succ ∧ (extend p q π) i.succ≠finRotate _ i.succ) ↔
        ¬forbidden p (p+q) i.val (π i).val := by
    simp only [Ne,Fin.ext_iff,extend_succ,Fin.val_succ,coe_finRotate,Fin.val_last,
      forbidden,not_or]
  constructor
  · exact fun h i => (htest i).mp (h i.succ)
  · intro h i
    refine Fin.cases ?_ (fun j => (htest j).mpr (h j)) i
    have hz := extend_zero hq π
    constructor
    · intro e
      have := congrArg Fin.val e
      simp only [Fin.val_zero] at this
      omega
    · intro e
      have hh := congrArg Fin.val e
      rw [coe_finRotate_of_ne_last] at hh
      · simp only [Fin.val_zero] at hh
        omega
      · intro he
        have := congrArg Fin.val he
        simp only [Fin.val_last,Fin.val_zero] at this
        omega

end
end Conjectures.Menage

/-! # The exact two-path formula for a fixed image -/

namespace Conjectures.Menage
open Finset Conjectures.Rook Conjectures.Rook.Path
noncomputable section

theorem hits_iff {p q : ℕ} (hp : 0<p) (hq : 0<q) (hN : 0<p+q)
    (i j : Fin (p+q)) : forbidden p (p+q) i.val j.val ↔
      ∃ e∈edges (2*p) (2*q), rowAt p q hN e=i ∧ colAt p q hN e=j := by
  rw [occurs hp hq i.isLt j.isLt]
  apply exists_congr
  intro e
  constructor
  · rintro ⟨he,hr,hc⟩
    have h := coordinates (le_refl (2*p)) (le_refl (2*q)) hN e he
    exact ⟨he,Fin.ext (h.1.trans hr),Fin.ext (h.2.trans hc)⟩
  · rintro ⟨he,rfl,rfl⟩
    have h := coordinates (le_refl (2*p)) (le_refl (2*q)) hN e he
    exact ⟨he,h.1.symm,h.2.symm⟩

theorem avoided_iff {p q : ℕ} (hp : 0<p) (hq : 0<q) (hN : 0<p+q)
    (π : Equiv.Perm (Fin (p+q))) :
    π∈avoiding (edges (2*p) (2*q)) (rowAt p q hN) (colAt p q hN) ↔ isMenage (extend p q π) := by
  rw [extend_iff hp hq]
  simp only [avoiding,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    obtain ⟨e,he,hr,hc⟩ := (hits_iff hp hq hN i (π i)).mp hi
    exact h e he ((congrArg π hr).trans hc.symm)
  · intro h e he hc
    exact h _ ((hits_iff hp hq hN _ _).mpr ⟨e,he,rfl,hc.symm⟩)

def reducedEquiv {p q : ℕ} (hp : 0<p) (hq : 0<q) (hN : 0<p+q) :
    ↥(avoiding (edges (2*p) (2*q)) (rowAt p q hN) (colAt p q hN)) ≃ fiber (p+q) (p+1) := by
  let φ (π : ↥(avoiding (edges (2*p) (2*q)) (rowAt p q hN) (colAt p q hN))) :
      fiber (p+q) (p+1) := ⟨extend p q π.1,extend_zero hq _,(avoided_iff hp hq hN π.1).mp π.2⟩
  apply Equiv.ofBijective φ
  constructor
  · intro π τ h
    exact Subtype.ext (lift_injective _ _ (congrArg Subtype.val h))
  · intro τ
    have hfix : τ.1 (rows (p+q) none)=cols p q none := by
      apply Fin.ext
      exact τ.2.1.trans (cols_none p q hq).symm
    obtain ⟨π,hπ⟩ := lift_surjective _ _ _ hfix
    change extend p q π=τ.1 at hπ
    have hm : isMenage (extend p q π) := by rw [hπ]; exact τ.2.2
    exact ⟨⟨π,(avoided_iff hp hq hN _).mpr hm⟩,Subtype.ext hπ⟩

theorem fiber_eval (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    (Nat.card (fiber (p+q) (p+1)):ℤ)=pair (2*p) (2*q) (signedFact (p+q)) := by
  have hN : 0<p+q := by omega
  rw [← Nat.card_congr (reducedEquiv hp hq hN),Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa using board_eval (2*p) (2*q) (rowAt p q hN) (colAt p q hN)
    (faithful le_rfl le_rfl hN) (neighbors le_rfl le_rfl hN)

theorem odd_path_nonneg (d : ℕ) :
    0≤eval (2*d+1) (signedFact (d+1)) := by
  let p := d+1
  have hN : 0<p+0 := by dsimp [p]; omega
  have ha : 2*d+1≤2*p := by dsimp [p]; omega
  have h := board_eval (2*d+1) 0 (rowAt p 0 hN) (colAt p 0 hN)
    (faithful ha (show 0≤2*0 by decide) hN) (neighbors ha (show 0≤2*0 by decide) hN)
  rw [pair_swap,pair_zero,Fintype.card_fin] at h
  exact h ▸ Int.natCast_nonneg _

end
end Conjectures.Menage

/-! # Adjacent differences and unimodality of the ménage rows -/

namespace Conjectures.Menage
open Conjectures.Rook.Path
noncomputable section

/-- One-based indexing, as in OEIS A332709. -/
def entry : ℕ → ℕ → ℕ
  | N+1,k+1 => Nat.card (fiber N k)
  | _,_ => 0

theorem entry_eval (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    (entry (p+q+1) (p+2):ℤ)=pair (2*p) (2*q) (signedFact (p+q)) :=
  fiber_eval _ _ hp hq

theorem reflection {n k : ℕ} (hk : 3≤k) (hn : k≤n) :
    entry n k=entry n (n+3-k) := by
  let p := k-2
  let q := n-k+1
  have hp : 0<p := by dsimp [p]; omega
  have hq : 0<q := by dsimp [q]; omega
  have hl := entry_eval p q hp hq
  have hr := entry_eval q p hq hp
  have e₁ : p+q+1=n := by dsimp [p,q]; omega
  have e₂ : p+2=k := by dsimp [p]; omega
  have e₃ : q+2=n+3-k := by dsimp [q]; omega
  rw [e₁,e₂,pair_swap] at hl
  rw [Nat.add_comm q p,e₁,e₃] at hr
  exact_mod_cast hl.trans hr.symm

theorem transfer (a d : ℕ) (f : ℕ → ℤ) :
    pair (a+2) (a+d+1) f-pair a (a+d+3) f=
      (-1:ℤ)^(a+1)*eval d (fun j => f (j+(a+1))) := by
  rw [pair_left,show a+d+3=(a+d+1)+2 by omega,pair_right a (a+d+1)]
  linear_combination cassini a d f

def auxiliary (d : ℕ) := eval (2*d+1) (signedFact (d+1))

theorem difference_param (t d : ℕ) :
    (entry (2*t+5+d) (t+4):ℤ)-entry (2*t+5+d) (t+3)=auxiliary d := by
  let a := 2*t+2
  let b := 2*d+1
  let N := 2*t+4+d
  have h := transfer a b (signedFact N)
  have odd : (-1:ℤ)^(a+1) = -1 := by
    change (-1:ℤ)^(2*t+2+1)=_
    rw [pow_succ,pow_add,pow_mul]
    norm_num
  have shiftEq (j : ℕ) : signedFact N (j+(a+1))= -signedFact (d+1) j := by
    simp only [signedFact,pow_add,odd]
    rw [show N-(j+(a+1))=d+1-j by dsimp [N,a]; omega]
    ring
  rw [odd] at h
  simp only [shiftEq,eval,Finset.sum_neg_distrib,neg_mul,one_mul,neg_neg] at h
  have h₁ := entry_eval (t+2) (t+2+d) (by omega) (by omega)
  have h₂ := entry_eval (t+1) (t+3+d) (by omega) (by omega)
  rw [show (t+2)+(t+2+d)=N by dsimp [N]; omega,
    show 2*(t+2)=a+2 by dsimp [a]; omega,
    show 2*(t+2+d)=a+b+1 by dsimp [a,b]; omega] at h₁
  rw [show (t+1)+(t+3+d)=N by dsimp [N]; omega,
    show 2*(t+1)=a by dsimp [a]; omega,
    show 2*(t+3+d)=a+b+3 by dsimp [a,b]; omega] at h₂
  rw [show N+1=2*t+5+d by dsimp [N]; omega] at h₁ h₂
  rw [h₁,h₂]
  exact h

theorem difference {n k : ℕ} (hk : 4≤k) (hn : 2*k-3≤n) :
    (entry n k:ℤ)-entry n (k-1)=auxiliary (n-(2*k-3)) := by
  have h := difference_param (k-4) (n-(2*k-3))
  rw [show 2*(k-4)+5+(n-(2*k-3))=n by omega,
    show k-4+4=k by omega,show k-4+3=k-1 by omega] at h
  exact h

theorem increasing {n i : ℕ} (hi : 3 ≤ i) (h : i < (n+3)/2) :
    entry n i ≤ entry n (i+1) := by
  have e := difference (k := i+1) (by omega) (n := n) (by omega)
  have hpos := odd_path_nonneg (n-(2*(i+1)-3))
  change 0 ≤ auxiliary _ at hpos
  simp only [Nat.add_sub_cancel] at e
  omega

theorem unimodal (n : ℕ) (hn : 3 ≤ n) :
    ∃ p : ℕ, 3 ≤ p ∧ p ≤ n ∧ (∀ i : ℕ, 3 ≤ i → i < p → entry n i ≤ entry n (i+1)) ∧
      (∀ i : ℕ, p ≤ i → i < n → entry n (i+1) ≤ entry n i) := by
  refine ⟨(n+3)/2,by omega,by omega,fun _ => increasing,?_⟩
  intro i hi hin
  have h₁ := reflection (k := i+1) (n := n) (by omega) (by omega)
  have h₂ := reflection (k := i) (n := n) (by omega) (by omega)
  by_cases he : n+3-(i+1) = i
  · rw [h₁,he]
  · rw [h₁,h₂]
    have h := increasing (n := n) (i := n+3-(i+1)) (by omega) (by omega)
    rwa [show n+3-(i+1)+1 = n+3-i by omega] at h

end
end Conjectures.Menage

/-! # The minimum of a row is its first entry, and the first entry is A258664 -/

namespace Conjectures.Menage
open Finset Conjectures.Rook.Path
noncomputable section

theorem three_le_entry {n : ℕ} : ∀ k : ℕ, 3 ≤ k → k ≤ n → entry n 3 ≤ entry n k := by
  have up : ∀ d : ℕ, 3 + d ≤ (n + 3) / 2 → entry n 3 ≤ entry n (3 + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      have h1 := increasing (n := n) (i := 3 + d) (by omega) (by omega)
      exact (ih (by omega)).trans h1
  intro k hk hn
  by_cases h : k ≤ (n + 3) / 2
  · have := up (k - 3) (by omega)
    rwa [show 3 + (k - 3) = k by omega] at this
  · rw [reflection hk hn]
    have := up (n + 3 - k - 3) (by omega)
    rwa [show 3 + (n + 3 - k - 3) = n + 3 - k by omega] at this

theorem inner_sum (m k : ℕ) (hk : k < m + 3) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc (k + 2 - (m + 3)) (min k 1), g j
      = (if k ≤ m + 1 then g 0 else 0) + (if 1 ≤ k then g 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | h1
  · simp
  · by_cases h2 : k ≤ m + 1
    · rw [show k + 2 - (m + 3) = 0 by omega, Nat.min_eq_right h1,
        show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
      simp [h2, (show k ≠ 0 by omega)]
    · rw [show k + 2 - (m + 3) = 1 by omega, Nat.min_eq_right h1]
      simp [h2, (show k ≠ 0 by omega)]

theorem entry_three (m : ℕ) : (entry (m + 3) 3 : ℤ) = OMA.S_oeis_a332710.b (m + 3) := by
  have h : (entry (m + 3) 3 : ℤ) = pair 2 (2 * (m + 1)) (signedFact (m + 2)) := by
    have h0 := entry_eval 1 (m + 1) (by norm_num) (by omega)
    rw [show 1 + (m + 1) = m + 2 by omega] at h0
    exact h0
  have cut : ∀ i : ℕ, eval (2 * (m + 1)) (fun j => signedFact (m + 2) (i + j))
      = ∑ t ∈ range (m + 2), ((2 * (m + 1) - t).choose t : ℤ) * signedFact (m + 2) (i + t) := by
    intro i
    rw [eval_formula]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    rw [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have L : pair 2 (2 * (m + 1)) (signedFact (m + 2))
      = (∑ t ∈ range (m + 2), ((2 * (m + 1) - t).choose t : ℤ) * signedFact (m + 2) (0 + t))
        + ∑ t ∈ range (m + 2), ((2 * (m + 1) - t).choose t : ℤ) * signedFact (m + 2) (1 + t) := by
    unfold pair
    rw [eval_formula]
    simp only [cut]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]
  have R : OMA.S_oeis_a332710.b (m + 3)
      = (∑ t ∈ range (m + 2), ((2 * (m + 1) - t).choose t : ℤ) * signedFact (m + 2) (0 + t))
        + ∑ t ∈ range (m + 2), ((2 * (m + 1) - t).choose t : ℤ) * signedFact (m + 2) (1 + t) := by
    unfold OMA.S_oeis_a332710.b
    trans ∑ k ∈ range (m + 3),
      ((-1 : ℤ) ^ k * ((m + 3 - k - 1).factorial : ℤ) *
          (if k ≤ m + 1 then ((Nat.choose (2 - 0) 0 : ℤ) *
            (Nat.choose (2 * (m + 3) + 0 - (k + 4)) (k - 0) : ℤ)) else 0)
        + (-1 : ℤ) ^ k * ((m + 3 - k - 1).factorial : ℤ) *
          (if 1 ≤ k then ((Nat.choose (2 - 1) 1 : ℤ) *
            (Nat.choose (2 * (m + 3) + 1 - (k + 4)) (k - 1) : ℤ)) else 0))
    · apply Finset.sum_congr rfl
      intro k hk
      rw [inner_sum m k (Finset.mem_range.mp hk), mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ, if_neg (show ¬ (m + 2 ≤ m + 1) by omega), mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [if_pos (show t ≤ m + 1 by omega), show m + 3 - t - 1 = m + 2 - t by omega,
        show 2 * (m + 3) + 0 - (t + 4) = 2 * (m + 1) - t by omega]
      simp only [signedFact, Nat.sub_zero, Nat.choose_zero_right, zero_add, Nat.cast_one, one_mul]
      ring
    · rw [Finset.sum_range_succ', if_neg (show ¬ (1 ≤ 0) by omega), mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [if_pos (show 1 ≤ t + 1 by omega), show m + 3 - (t + 1) - 1 = m + 2 - (1 + t) by omega,
        show 2 * (m + 3) + 1 - (t + 1 + 4) = 2 * (m + 1) - t by omega,
        show t + 1 - 1 = t by omega, show t + 1 = 1 + t by omega]
      simp only [signedFact, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_self, Nat.cast_one, one_mul]
      ring
  rw [h, L, R]

end
end Conjectures.Menage

open Conjectures.Menage in
theorem OMA.solution : type_of% @OMA.S_oeis_a332710.main := by
  intro n hn
  have he (n k : ℕ) : OMA.S_oeis_a332710.T n k = entry n k := by
    cases n <;> cases k <;> rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  constructor
  · exact ⟨3, le_rfl, by omega, by rw [he, entry_three]⟩
  · rintro v ⟨k, hk, hkn, rfl⟩
    rw [← entry_three, he]
    exact_mod_cast three_le_entry k hk hkn
