import OMAStatements.S_oeis_a369778
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.RelClasses
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

/-!
# The asymptotic ratio of reflexivity-separated transitive relations to strict orders

Count by the reflexive subset; reflexive transitive relations are preorders.
Canonical representatives of their equivalence classes bound the nontrivial quotient terms.
Almost all strict orders have a linear-size antichain by a disjoint-chain encoding.
These antichains grow orders and encode independent cross-edges, making all mixed
terms negligible. The two endpoint terms each tend to one.
-/

namespace PosetModel

abbrev Rel (α : Type*) := α → α → Bool

def TransitiveR {α : Type*} (r : Rel α) : Prop :=
  ∀ x y z, r x y = true → r y z = true → r x z = true

def StrictR {α : Type*} (r : Rel α) : Prop :=
  (∀ x, r x x = false) ∧ TransitiveR r

def PreR {α : Type*} (r : Rel α) : Prop :=
  (∀ x, r x x = true) ∧ TransitiveR r

def MixedR {α : Type*} (r : Rel α) : Prop :=
  TransitiveR r ∧ (∀ x y, r x y = true → (r x x = true ↔ r y y = true))

abbrev StrictRel (α : Type*) := {r : Rel α // StrictR r}
abbrev PreRel (α : Type*) := {r : Rel α // PreR r}

abbrev PO (n : ℕ) := StrictRel (Fin n)
abbrev Pre (n : ℕ) := PreRel (Fin n)

def Anti {α : Type*} (r : Rel α) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, r x y = false

def Good (n : ℕ) (r : PO n) : Prop :=
  ∃ S : Finset (Fin n), n/512 ≤ S.card ∧ Anti r.val S

abbrev GoodRel (n : ℕ) := {r : PO n // Good n r}
abbrev BadRel (n : ℕ) := {r : PO n // ¬ Good n r}

noncomputable def P (n : ℕ) : ℕ := Nat.card (PO n)
noncomputable def G (n : ℕ) : ℕ := Nat.card (GoodRel n)
noncomputable def Bad (n : ℕ) : ℕ := Nat.card (BadRel n)
noncomputable def Q (n : ℕ) : ℕ := Nat.card (Pre n)
noncomputable def A (n : ℕ) : ℕ := Nat.card {r : Rel (Fin n) // MixedR r}

theorem P_eq_G_add_Bad (n : ℕ) : P n = G n + Bad n := by
  classical
  rw [P,G,Bad,←Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (Good n)).symm

end PosetModel

section


namespace PosetLowWidth
open OMA.S_oeis_a369778

abbrev Rel (n : ℕ) := Fin n → Fin n → Bool
def strict {n : ℕ} (r : Rel n) : Prop :=
  (∀ x, r x x = false) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true)

private def bipart {n : ℕ} (a : ℕ) (labels : Fin a → Fin (n-a) → Bool) : Rel n :=
  fun x y => if hx : x.val < a then
    if hy : a ≤ y.val then labels ⟨x.val,hx⟩ ⟨y.val-a,by omega⟩ else false
    else false

private theorem bipart_range {n a : ℕ} (labels : Fin a → Fin (n-a) → Bool) :
    strict (bipart a labels) := by
  constructor
  · intro x
    by_cases h : x.val < a
    · simp [bipart,h,show ¬ a ≤ x.val by omega]
    · simp [bipart,h]
  · intro x y z hxy hyz
    by_cases h : y.val < a
    · simp [bipart, show ¬ a ≤ y.val by omega] at hxy
    · simp [bipart,h] at hyz

private theorem bipart_inj {n a : ℕ} (ha : a ≤ n) :
    Function.Injective (@bipart n a) := by
  intro u v h
  funext i j
  let x : Fin n := ⟨i.val,by have := i.isLt; omega⟩
  let y : Fin n := ⟨a+j.val,by have := j.isLt; omega⟩
  have he := congrFun (congrFun h x) y
  change (if hi : i.val < a then if hj : a ≤ a+j.val then u ⟨i.val,hi⟩ ⟨a+j.val-a,_⟩ else false
    else false) = (if hi : i.val < a then if hj : a ≤ a+j.val then v ⟨i.val,hi⟩ ⟨a+j.val-a,_⟩ else false
    else false) at he
  simpa [i.isLt, Nat.le_add_right, Nat.add_sub_cancel_left] using he

theorem b_lower_aux (n a : ℕ) (ha : a ≤ n) : 2 ^ (a * (n-a)) ≤ b n := by
  classical
  let G : Finset (Rel n) := Finset.univ.filter strict
  have hG : G.card = b n := by
    unfold b
    congr 1
    ext x
    simp [G, strict]
  let f (labels : Fin a → Fin (n-a) → Bool) : ↥G :=
    ⟨bipart a labels, Finset.mem_filter.mpr ⟨Finset.mem_univ _,bipart_range labels⟩⟩
  have inj : Function.Injective f := fun _ _ h =>
    bipart_inj ha (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,hG] at h
  simpa [Fintype.card_fun,← pow_mul, Nat.mul_comm] using h

theorem split_product (n : ℕ) : (n/2)*(n-n/2) = n^2/4 := by
  have h := Nat.mod_add_div n 2
  have hm := Nat.mod_lt n (by decide : 0 < 2)
  have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hn with hn|hn
  · have hf : n-n/2 = n/2 := by omega
    rw [hf]
    let j := n/2
    change n = 2*j at hn
    change j*j = n^2/4
    have e : n^2 = 4*(j*j) := by
      rw [hn]
      ring
    omega
  · have hf : n-n/2 = n/2+1 := by omega
    rw [hf]
    let j := n/2
    change n = 2*j+1 at hn
    change j*(j+1) = n^2/4
    have e : n^2 = 4*(j*(j+1))+1 := by
      rw [hn]
      ring
    omega

theorem b_lower (n : ℕ) : 2 ^ (n^2/4) ≤ b n := by
  rw [← split_product]
  exact b_lower_aux n _ (Nat.div_le_self ..)


def chain {n} (r : Rel n) (s : Finset (Fin n)) : Prop :=
  ∀ x∈s, ∀ y∈s, x≠y → r x y = true ∨ r y x = true

def anti {n} (r : Rel n) (s : Finset (Fin n)) : Prop :=
  ∀ x∈s, ∀ y∈s, x≠y → r x y = false ∧ r y x = false

private theorem anti_symm {n} {r : Rel n} (hr : strict r)
    {a b : Fin n} (h : r a b = true) : r b a = false := by
  cases e : r b a with
  | false => rfl
  | true =>
    have := hr.2 a b a h e
    rw [hr.1 a] at this
    contradiction

/-- A chain ending at x: x is included, and every other element is below x. -/
private def ending {n} (r : Rel n) (x : Fin n) (t : Finset (Fin n)) : Prop :=
  chain r t ∧ x ∈ t ∧ ∀ y ∈ t, y ≠ x → r y x = true

private noncomputable def pieces {n} (r : Rel n) (s : Finset (Fin n)) (x : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact s.powerset.filter (ending r x)

private noncomputable def height {n} (r : Rel n) (s : Finset (Fin n)) (x : Fin n) :=
  (pieces r s x).sup Finset.card

private theorem mem_pieces {n} {r : Rel n} {s t : Finset (Fin n)} {x : Fin n} :
    t ∈ pieces r s x ↔ t ⊆ s ∧ ending r x t := by
  classical
  simp [pieces]

private theorem height_pos {n} (r : Rel n) {s : Finset (Fin n)} {x : Fin n} (h : x ∈ s) :
    0 < height r s x := by
  have hm : {x} ∈ pieces r s x := by
    apply mem_pieces.mpr
    refine ⟨by simpa, ?_⟩
    simp [ending,chain]
  have hle := Finset.le_sup (f := fun t : Finset (Fin n) => t.card) hm
  simpa [height] using hle

private theorem height_strict {n} {r : Rel n} (hr : strict r) {s : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s) (hxy : r x y = true) :
    height r s x < height r s y := by
  classical
  have hn : (pieces r s x).Nonempty := by
    refine ⟨{x}, mem_pieces.mpr ⟨by simpa, ?_⟩⟩
    simp [ending,chain]
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hn (fun t : Finset (Fin n) => t.card)
  have hp := mem_pieces.mp ht
  have hyx : y ≠ x := by
    intro eq; subst y; rw [hr.1] at hxy; contradiction
  have hy_not : y ∉ t := by
    intro h
    have bad := hp.2.2.2 y h hyx
    rw [anti_symm hr hxy] at bad
    contradiction
  have htop (z : Fin n) (hz : z ∈ t) : r z y = true := by
    by_cases eq : z=x
    · simpa [eq] using hxy
    · exact hr.2 z x y (hp.2.2.2 z hz eq) hxy
  have hnew : insert y t ∈ pieces r s y := by
    apply mem_pieces.mpr
    refine ⟨Finset.insert_subset hy hp.1,?_,by simp,?_⟩
    · intro z hz w hw ne
      rw [Finset.mem_insert] at hz hw
      rcases hz with rfl|hz <;> rcases hw with rfl|hw
      · contradiction
      · exact Or.inr (htop _ hw)
      · exact Or.inl (htop _ hz)
      · exact hp.2.1 z hz w hw ne
    · intro z hz ne
      exact htop z ((Finset.mem_insert.mp hz).resolve_left ne)
  have hle := Finset.le_sup (f := fun t : Finset (Fin n) => t.card) hnew
  rw [Finset.card_insert_of_notMem hy_not] at hle
  change height r s x = t.card at he
  change t.card+1 ≤ height r s y at hle
  omega

private theorem height_lt63 {n} {r : Rel n} {s : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ s) (h : ¬ ∃ t ⊆ s, chain r t ∧ t.card = 63) :
    height r s x < 63 := by
  classical
  have hn : (pieces r s x).Nonempty := by
    refine ⟨{x}, mem_pieces.mpr ⟨by simpa, ?_⟩⟩
    simp [ending,chain]
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hn (fun t : Finset (Fin n) => t.card)
  have hp := mem_pieces.mp ht
  by_contra! q
  change height r s x = t.card at he
  obtain ⟨a,ha,hcard⟩ := Finset.exists_subset_card_eq (n := 63) (s := t) (by omega)
  exact h ⟨a,ha.trans hp.1,fun x hx y hy ne => hp.2.1 x (ha hx) y (ha hy) ne,hcard⟩

private theorem residual_count {n} {r : Rel n} (hr : strict r) (s : Finset (Fin n)) {w : ℕ}
    (low : ∀ a, anti r a → a.card ≤ w) (small : ¬ ∃ t ⊆ s, chain r t ∧ t.card = 63) :
    s.card ≤ 62*w := by
  classical
  let k : Fin n → ℕ := height r s
  let I := Finset.Icc 1 62
  have supply (x : Fin n) (hx : x ∈ s) : k x ∈ I :=
    Finset.mem_Icc.mpr ⟨height_pos r hx, Nat.le_of_lt_succ (height_lt63 hx small)⟩
  have fibers (i : ℕ) : anti r (s.filter fun x => k x = i) := by
    intro x hx y hy hne
    obtain ⟨hx,hxx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyy⟩ := Finset.mem_filter.mp hy
    constructor
    · cases q : r x y with
      | false => rfl
      | true =>
        have hh := height_strict hr hx hy q
        change k x < k y at hh
        omega
    · cases q : r y x with
      | false => rfl
      | true =>
        have hh := height_strict hr hy hx q
        change k y < k x at hh
        omega
  calc
    s.card = ∑ i ∈ I, (s.filter fun x => k x = i).card := by
      exact Finset.card_eq_sum_card_fiberwise supply
    _ ≤ ∑ _i ∈ I, w := Finset.sum_le_sum (fun i _ => low _ (fibers i))
    _ = 62*w := by simp [I, Nat.card_Icc]


theorem greedy_aux {n} {r : Rel n} (hr : strict r) {w : ℕ}
    (low : ∀ a, anti r a → a.card ≤ w) (s : Finset (Fin n)) :
    ∃ (f : Finset (Finset (Fin n))) (u : Finset (Fin n)),
      (∀ t∈f, t ⊆ s ∧ t.card=63 ∧ chain r t) ∧
      Set.PairwiseDisjoint (↑f : Set (Finset (Fin n))) id ∧
      (∀ t∈f, Disjoint t u) ∧
      (∀ x∈s, x∈u ∨ ∃ t∈f, x∈t) ∧
      u ⊆ s ∧ 63*f.card+u.card=s.card ∧ u.card≤62*w := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h c ih =>
    by_cases found : ∃ t ⊆ s, chain r t ∧ t.card = 63
    · obtain ⟨t,ht,hch,hcard⟩ := found
      have hn : t.Nonempty := Finset.card_pos.mp (by omega)
      have dcard : (s \ t).card = s.card-63 := by rw [Finset.card_sdiff_of_subset ht,hcard]
      have ht' := Finset.card_le_card ht
      have lt : (s \ t).card < c := by omega
      obtain ⟨f,u,hf,dp,du,hu,us,hfc,huc⟩ := ih _ lt (s \ t) rfl
      have hnot : t ∉ f := by
        intro h
        obtain ⟨x,hx⟩ := hn
        exact (Finset.mem_sdiff.mp ((hf t h).1 hx)).2 hx
      refine ⟨insert t f,u,?_,?_,?_,?_,us.trans Finset.sdiff_subset,?_,huc⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact ⟨ht,hcard,hch⟩
        · exact ⟨(hf q hq).1.trans Finset.sdiff_subset,(hf q hq).2⟩
      · have disj (q) (hq : q∈f) : Disjoint t q :=
          Finset.disjoint_left.mpr (fun x hxt hxq => (Finset.mem_sdiff.mp ((hf q hq).1 hxq)).2 hxt)
        intro p hp q hq ne
        change p ∈ insert t f at hp
        change q ∈ insert t f at hq
        change Disjoint p q
        rcases Finset.mem_insert.mp hp with he|hp
        · subst p
          rcases Finset.mem_insert.mp hq with he|hq
          · subst q; contradiction
          · exact disj _ hq
        · rcases Finset.mem_insert.mp hq with he|hq
          · subst q; exact (disj _ hp).symm
          · exact dp hp hq ne
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact Finset.disjoint_left.mpr (fun x hxt hxu => (Finset.mem_sdiff.mp (us hxu)).2 hxt)
        · exact du q hq
      · intro x hx
        by_cases hp : x∈t
        · exact Or.inr ⟨t,Finset.mem_insert_self ..,hp⟩
        · rcases hu x (Finset.mem_sdiff.mpr ⟨hx,hp⟩) with h | ⟨q,hq,hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨q,Finset.mem_insert_of_mem hq,hx⟩
      · rw [Finset.card_insert_of_notMem hnot]
        omega
    · exact ⟨∅,s,by simp,by simp,by simp,by simp,Finset.Subset.refl _,by simpa using hs,
        residual_count hr s low found⟩

theorem greedy63 {n} {r : Rel n} (hr : strict r)
    (low : ∀ a, anti r a → a.card ≤ n/512) :
    ∃ (f : Finset (Finset (Fin n))) (s : Finset (Fin n)),
      (∀ t∈f, t.card=63 ∧ chain r t) ∧
      Set.PairwiseDisjoint (↑f : Set (Finset (Fin n))) id ∧
      (∀ t∈f, Disjoint t s) ∧
      (∀ x, x∈s ∨ ∃ t∈f, x∈t) ∧
      63*f.card+s.card=n ∧ s.card≤62*(n/512) := by
  obtain ⟨f,s,hf,hd,hu,hc,_,hs,hr⟩ := greedy_aux hr low Finset.univ
  exact ⟨f,s,fun t ht => (hf t ht).2,hd,hu,fun x => hc x (Finset.mem_univ x),by simpa using hs,hr⟩

end PosetLowWidth

end

namespace PosetLowWidth

private theorem ordered63 {n : ℕ} {r : Rel n} (hr : strict r)
    (t : Finset (Fin n)) (hc : t.card=63) (ht : chain r t) :
    ∃ e : Fin 63 ≃ ↥t, ∀ i j, i<j → r (e i).val (e j).val=true := by
  classical
  let lt (x y : ↥t) := r x.val y.val = true
  letI : IsStrictTotalOrder ↥t lt :=
    { irrefl := fun x h => by have h' := hr.1 x.val; exact Bool.false_ne_true (h'.symm.trans h)
      trans := fun x y z a b => hr.2 x.val y.val z.val a b
      trichotomous := fun x y hxy hyx => by
        apply Subtype.ext
        by_contra h
        exact (ht x.val x.prop y.val y.prop h).elim hxy hyx }
  letI : DecidableRel lt := Classical.decRel _
  let lo : LinearOrder ↥t := linearOrderOfSTO lt
  let e := @Fintype.orderIsoFinOfCardEq ↥t lo _ 63 (by rw [Fintype.card_coe,hc])
  refine ⟨e.toEquiv,?_⟩
  intro i j h
  have hh := (@OrderIso.lt_iff_lt (Fin 63) ↥t inferInstance lo.toPartialOrder.toPreorder e i j).2 h
  change r (e i).val (e j).val = true at hh
  exact hh

theorem permutation63 {n} {r : Rel n} (hr : strict r)
    (low : ∀ a, anti r a → a.card ≤ n/512) :
    ∃ q : ℕ, q ≤ n/63 ∧ n-63*q ≤ 62*(n/512) ∧
      ∃ e : ((Fin q × Fin 63) ⊕ Fin (n-63*q)) ≃ Fin n,
        ∀ (j : Fin q) (k l : Fin 63), k<l →
          r (e (.inl (j,k))) (e (.inl (j,l)))=true := by
  classical
  obtain ⟨f,s,hf,hd,hs,hcover,hcard,hsmall⟩ := greedy63 hr low
  let q := f.card
  let a : Fin q ≃ ↥f := (Fintype.equivFinOfCardEq (Fintype.card_coe f)).symm
  let b : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have ord (i : Fin q) := ordered63 hr (a i).val (hf _ (a i).prop).1 (hf _ (a i).prop).2
  choose c hc using ord
  let mapLabel : ((Fin q × Fin 63) ⊕ Fin s.card) → Fin n
    | .inl ij => (c ij.1 ij.2).val
    | .inr j => (b j).val
  have inj : Function.Injective mapLabel := by
    intro u v eq
    rcases u with ⟨i,j⟩ | u <;> rcases v with ⟨k,l⟩ | v
    · change (c i j).val = (c k l).val at eq
      have same : i=k := by
        by_contra ne
        have hv : (a i).val ≠ (a k).val := fun e => ne (a.injective (Subtype.ext e))
        have dis : Disjoint (a i).val (a k).val := hd (a i).prop (a k).prop hv
        exact Finset.disjoint_left.mp dis (c i j).prop (by
          rw [eq]; exact (c k l).prop)
      subst k
      have hj : j=l := (c i).injective (Subtype.ext eq)
      subst l
      rfl
    · change (c i j).val = (b v).val at eq
      have hb : (c i j).val ∈ s := by rw [eq]; exact (b v).prop
      exact (Finset.disjoint_left.mp (hs _ (a i).prop) (c i j).prop hb).elim
    · change (b u).val = (c k l).val at eq
      have hb : (c k l).val ∈ s := by rw [← eq]; exact (b u).prop
      exact (Finset.disjoint_left.mp (hs _ (a k).prop) (c k l).prop hb).elim
    · exact congrArg Sum.inr (b.injective (Subtype.ext eq))
  have surj : Function.Surjective mapLabel := by
    intro x
    rcases hcover x with hh | ⟨t,ht,hxt⟩
    · obtain ⟨j,e⟩ := b.surjective ⟨x,hh⟩
      exact ⟨.inr j,congrArg Subtype.val e⟩
    · obtain ⟨i,ei⟩ := a.surjective ⟨t,ht⟩
      have hi : x∈(a i).val := by rw [ei]; exact hxt
      obtain ⟨j,ej⟩ := (c i).surjective ⟨x,hi⟩
      exact ⟨.inl (i,j),congrArg Subtype.val ej⟩
  have hcard' : n-63*q=s.card := by dsimp [q]; omega
  let shift : ((Fin q × Fin 63) ⊕ Fin (n-63*q)) ≃ ((Fin q × Fin 63) ⊕ Fin s.card) :=
    Equiv.sumCongr (Equiv.refl _) (finCongr hcard')
  let e := shift.trans (Equiv.ofBijective mapLabel ⟨inj,surj⟩)
  refine ⟨q,by omega,by omega,e,?_⟩
  intro j k l hkl
  change r (c j k).val (c j l).val=true
  exact hc j k l hkl

end PosetLowWidth

namespace PosetCode

abbrev Rel (n : ℕ) := Fin n → Fin n → Bool

/-- Position k in the j-th fully available 63-element block. -/
def slot {n : ℕ} (j : Fin (n/63)) (k : Fin 63) : Fin n :=
  ⟨63 * j.val + k.val, by
    have hj := j.isLt
    have hk := k.isLt
    have hd := Nat.div_mul_le_self n 63
    omega⟩

/-- A relation admitted to the encoder has a packing of initial increasing blocks. -/
def Packable {n : ℕ} (r : Rel n) (L : ℕ) : Prop :=
  ∃ (e : Equiv.Perm (Fin n)) (q : ℕ), q ≤ n/63 ∧ n-63*q ≤ L ∧
    ∀ (x : Fin n) (j : Fin (n/63)), j.val < q →
      ∀ k l : Fin 63, k ≤ l →
        r x (e (slot j k)) = true → r x (e (slot j l)) = true

theorem packable_of_sum {n L : ℕ} {r : Rel n}
    (htrans : ∀ x y z, r x y = true → r y z = true → r x z = true)
    (q : ℕ) (hq : q ≤ n/63) (hL : n-63*q ≤ L)
    (e : ((Fin q × Fin 63) ⊕ Fin (n-63*q)) ≃ Fin n)
    (hchain : ∀ (j : Fin q) (i k : Fin 63), i < k →
      r (e (.inl (j,i))) (e (.inl (j,k))) = true) : Packable r L := by
  have hsum : q*63+(n-63*q)=n := by
    have hdiv := Nat.div_mul_le_self n 63
    omega
  let z : ((Fin q × Fin 63) ⊕ Fin (n-63*q)) ≃ Fin n :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hsum))
  let f : Equiv.Perm (Fin n) := z.symm.trans e
  refine ⟨f,q,hq,hL,?_⟩
  intro x j hj k l hkl hx
  have hjk (k : Fin 63) : z (.inl (⟨j.val,hj⟩,k)) = slot j k := by
    apply Fin.ext
    change k.val + 63*j.val = 63*j.val + k.val
    omega
  have hf (k : Fin 63) : f (slot j k) = e (.inl (⟨j.val,hj⟩,k)) := by
    rw [← hjk k]
    exact congrArg e (z.symm_apply_apply _)
  rcases lt_or_eq_of_le hkl with h|h
  · rw [hf] at hx ⊢
    exact htrans _ _ _ hx (hchain ⟨j.val,hj⟩ k l h)
  · rwa [← h]

private def hit (s : Fin 63 → Bool) (t : ℕ) : Prop :=
  ∃ h : t < 63, s ⟨t,h⟩ = true

private noncomputable def cut (s : Fin 63 → Bool) : Fin 64 := by
  classical
  exact if hs : ∃ t, hit s t then
    ⟨Nat.find hs, by obtain ⟨h,_⟩ := Nat.find_spec hs; omega⟩
  else ⟨63,by decide⟩

private theorem cut_iff (s : Fin 63 → Bool)
    (hs : ∀ k l, k ≤ l → s k = true → s l = true) (k : Fin 63) :
    s k = true ↔ (cut s).val ≤ k.val := by
  classical
  unfold cut
  split
  · rename_i h
    change s k = true ↔ Nat.find h ≤ k.val
    constructor
    · intro hk
      exact Nat.find_min' h ⟨k.isLt,hk⟩
    · intro hk
      obtain ⟨j,hj⟩ := Nat.find_spec h
      exact hs ⟨Nat.find h,j⟩ k hk hj
  · rename_i h
    change s k = true ↔ 63 ≤ k.val
    exact ⟨fun hk => (h ⟨k.val,k.isLt,hk⟩).elim, fun hk => (Nat.not_lt_of_ge hk k.isLt).elim⟩

abbrev Encoding (n L : ℕ) :=
  (Fin n → Fin n) × Fin (n+1) × (Fin n → Fin (n/63) → Fin 64) × (Fin n → Fin L → Bool)

private noncomputable def pack {n L : ℕ} (r : Rel n) (e : Equiv.Perm (Fin n)) (q : ℕ)
    (hq : q ≤ n/63) : Encoding n L :=
  (e, ⟨q, by have h := Nat.div_le_self n 63; omega⟩,
    fun x j => cut (fun k => r x (e (slot j k))),
    fun x k => if h : 63*q+k.val < n then r x (e ⟨63*q+k.val,h⟩) else false)

private theorem pack_inj {n L : ℕ} {r s : Rel n}
    (e f : Equiv.Perm (Fin n)) (q t : ℕ) (hq : q ≤ n/63) (ht : t ≤ n/63)
    (hL : n-63*q ≤ L)
    (hr : ∀ (x : Fin n) (j : Fin (n/63)), j.val < q →
      ∀ k l : Fin 63, k ≤ l → r x (e (slot j k)) = true → r x (e (slot j l)) = true)
    (hs : ∀ (x : Fin n) (j : Fin (n/63)), j.val < t →
      ∀ k l : Fin 63, k ≤ l → s x (f (slot j k)) = true → s x (f (slot j l)) = true)
    (he : pack (L:=L) r e q hq = pack (L:=L) s f t ht) : r = s := by
  have hef : e = f := by
    exact Equiv.ext fun x => congrFun (congrArg Prod.fst he) x
  subst f
  have hqt : q = t := congrArg (fun E : Encoding n L => E.2.1.val) he
  subst t
  funext x y
  let z := e.symm y
  have hy : y = e z := (e.apply_symm_apply _).symm
  rw [hy]
  by_cases hz : z.val < 63*q
  · have hdiv : z.val/63 < q := by omega
    let j : Fin (n/63) := ⟨z.val/63, hdiv.trans_le hq⟩
    let k : Fin 63 := ⟨z.val%63, Nat.mod_lt _ (by decide)⟩
    have hzslot : slot j k = z := by
      apply Fin.ext
      change 63*(z.val/63)+z.val%63 = z.val
      omega
    rw [← hzslot]
    have hc : cut (fun k => r x (e (slot j k))) = cut (fun k => s x (e (slot j k))) :=
      congrArg (fun E : Encoding n L => E.2.2.1 x j) he
    have hiff := (cut_iff _ (hr x j hdiv) k).trans (by rw [hc, ← cut_iff _ (hs x j hdiv) k])
    cases hR : r x (e (slot j k)) <;> cases hS : s x (e (slot j k)) <;>
      simp [hR,hS] at hiff ⊢
  · have hzlo : 63*q ≤ z.val := Nat.le_of_not_gt hz
    have hzlt := z.isLt
    let k : Fin L := ⟨z.val-63*q, by omega⟩
    have hidx : 63*q+k.val = z.val := by dsimp [k]; omega
    have hp : 63*q+k.val < n := by rwa [hidx]
    have hcd := congrArg (fun E : Encoding n L => E.2.2.2 x k) he
    change (if h : 63*q+k.val < n then r x (e ⟨63*q+k.val,h⟩) else false) =
      (if h : 63*q+k.val < n then s x (e ⟨63*q+k.val,h⟩) else false) at hcd
    rw [dif_pos hp,dif_pos hp] at hcd
    have hh : (⟨63*q+k.val,hp⟩ : Fin n) = z := Fin.ext hidx
    simpa only [hh] using hcd

theorem code_bound (n L : ℕ) (H : Rel n → Prop)
    (h : ∀ r, H r → Packable r L) :
    Nat.card {r : Rel n // H r} ≤ (n+1)*n^n * 2^(6*n*(n/63)+n*L) := by
  classical
  choose e q hq hL hm using fun r : {r : Rel n // H r} => h r.val r.property
  let enc : {r : Rel n // H r} → Encoding n L := fun r => pack r.val (e r) (q r) (hq r)
  have henc : Function.Injective enc :=
    fun r s he => Subtype.ext <| pack_inj (e r) (e s) (q r) (q s) (hq r) (hq s) (hL r) (hm r) (hm s) he
  have hcard := Nat.card_le_card_of_injective enc henc
  exact hcard.trans_eq (by
    simp only [Encoding, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    rw [show (64 : ℕ) = 2^6 by decide]
    simp only [← pow_mul, ← pow_add]
    ac_rfl)

end PosetCode

section


namespace PosetLowWidth
open PosetModel
open OMA.S_oeis_a369778

theorem exact_b (n : ℕ) : b n = P n := by
  classical
  let I : Finset (Rel n) := Finset.univ.filter strict
  have hi : b n = I.card := by
    unfold b
    congr 1
    ext r
    simp [I, strict]
  let e : ↥I ≃ PO n :=
    { toFun := fun x => ⟨x.val,(Finset.mem_filter.mp x.prop).2⟩
      invFun := fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.prop⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [hi,P,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem P_lower (n : ℕ) : 2^(n^2/4) ≤ P n := by rw [← exact_b]; exact b_lower n

def BadPred (n : ℕ) (r : Rel n) : Prop := strict r ∧
    ∀ a, Anti r a → a.card < n/512

private noncomputable def badPredEquiv (n : ℕ) : BadRel n ≃ {r : Rel n // BadPred n r} where
  toFun x := ⟨x.val.val,x.val.prop,fun a ha => by
    by_contra! hn
    exact x.prop ⟨a,hn,ha⟩⟩
  invFun x := ⟨⟨x.val,x.prop.1⟩,fun ⟨a,hn,ha⟩ => by
    have h := x.prop.2 a ha
    omega⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem bad_bound (n : ℕ) :
    Bad n ≤ (n+1)*n^n * 2^(6*n*(n/63)+n*(62*(n/512))) := by
  have h : ∀ r, BadPred n r → PosetCode.Packable r (62*(n/512)) := by
    intro r h
    obtain ⟨q,hq,hs,e,hc⟩ := permutation63 h.1 (fun a ha => by
      have hp : Anti r a := by
        intro x hx y hy
        by_cases he : x=y
        · simpa [he] using h.1.1 y
        · exact (ha x hx y hy he).1
      exact (h.2 a hp).le)
    exact PosetCode.packable_of_sum h.1.2 q hq hs e hc
  unfold Bad
  rw [Nat.card_congr (badPredEquiv n)]
  exact PosetCode.code_bound n _ (BadPred n) h

end PosetLowWidth

end

section


namespace PosetLowWidth
open PosetModel

private theorem powDom : ∀ q : ℕ, 12 ≤ q → 100*(q+1) ≤ 2^q := by
  intro q
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq
    by_cases eq : q=11
    · subst q; decide
    · have hh := ih (by omega)
      rw [pow_succ]
      omega

theorem half_good (n : ℕ) (hn : 1200 ≤ n) : P n ≤ 2*G n := by
  have hpow : n+1 ≤ 2^(n/100) := by
    have h := powDom (n/100) (by omega)
    omega
  have hnpow : n^n ≤ 2^(n/100*n) := by
    rw [pow_mul]
    gcongr
    omega
  have hs : 2*Bad n ≤ 2 ^ (1+n/100+n/100*n+(6*n*(n/63)+n*(62*(n/512)))) := by
    have hbc := bad_bound n
    calc
      _ ≤ 2 * ((n+1)*n^n*2^(6*n*(n/63)+n*(62*(n/512)))) := Nat.mul_le_mul_left 2 hbc
      _ ≤ 2 * ((2^(n/100))*2^(n/100*n)*2^(6*n*(n/63)+n*(62*(n/512)))) := by
        gcongr
      _ = _ := by simp only [pow_add,pow_one]; ac_rfl
  have hexp : 1+n/100+n/100*n+(6*n*(n/63)+n*(62*(n/512))) ≤ n^2/4 := by
    have inner : 100*(n/100+6*(n/63)+62*(n/512)) ≤ 23*n := by omega
    have scaled := Nat.mul_le_mul_left n inner
    have hh : 100*(n/100*n+(6*n*(n/63)+n*(62*(n/512)))) ≤ 23*(n^2) := by
      calc
        _ = n*(100*(n/100+6*(n/63)+62*(n/512))) := by ring
        _ ≤ _ := by
          convert scaled using 1
          ring
    have hnn : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    have hag : n+100 ≤ 2*(n^2) := by omega
    omega
  have hb : 2*Bad n ≤ P n := (hs.trans (Nat.pow_le_pow_right (by decide) hexp)).trans (P_lower n)
  have he := P_eq_G_add_Bad n
  omega

end PosetLowWidth

end

namespace PosetMix

variable {α β : Type*}

abbrev Strict (r : α → α → Bool) : Prop :=
  (∀ x, r x x = false) ∧
    ∀ x y z, r x y = true → r y z = true → r x z = true

abbrev Order (α : Type*) := {r : α → α → Bool // Strict r}

def IsAnti (r : Order α) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r.val x y = false

def HasWidth (d : ℕ) (r : Order α) : Prop := ∃ A : Finset α, d ≤ A.card ∧ IsAnti r A

abbrev High (α : Type*) (d : ℕ) := {r : Order α // HasWidth d r}

lemma exists_anti_embedding {d : ℕ} (r : High α d) :
    ∃ f : Fin d ↪ α, ∀ i j, r.val.val (f i) (f j) = false := by
  classical
  obtain ⟨A, hAd, hA⟩ := r.property
  obtain ⟨B, hBA, hBd⟩ := Finset.exists_subset_card_eq hAd
  let e : ↥B ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hBd)
  exact ⟨
    { toFun := fun i => (e.symm i).val
      inj' := fun i j h => e.symm.injective (Subtype.ext h) },
    fun i j => hA _ (hBA (e.symm i).property) _ (hBA (e.symm j).property)⟩

noncomputable def anti {d : ℕ} (r : High α d) : Fin d ↪ α :=
  Classical.choose (exists_anti_embedding r)

lemma anti_false {d : ℕ} (r : High α d) (i j : Fin d) :
    r.val.val (anti r i) (anti r j) = false :=
  Classical.choose_spec (exists_anti_embedding r) i j

def Below (r : Order α) (x y : α) : Prop := x = y ∨ r.val x y = true

lemma below_of_true (r : Order α) {x y : α} (h : r.val x y = true) :
    Below r x y := Or.inr h

lemma below_pre (r : Order α) {x y z : α} (hxy : r.val x y = true)
    (hyz : Below r y z) : Below r x z := by
  rcases hyz with rfl | hyz
  · exact Or.inr hxy
  · exact Or.inr (r.property.2 x y z hxy hyz)

lemma below_post (r : Order α) {x y z : α} (hxy : Below r x y)
    (hyz : r.val y z = true) : Below r x z := by
  rcases hxy with rfl | hxy
  · exact Or.inr hyz
  · exact Or.inr (r.property.2 x y z hxy hyz)

lemma below_anti {d : ℕ} (r : High α d) {i j : Fin d}
    (h : Below r.val (anti r i) (anti r j)) : i = j := by
  rcases h with h | h
  · exact (anti r).injective h
  · rw [anti_false r i j] at h
    contradiction

noncomputable def cross {d e : ℕ} (r : High α d) (s : High β e)
    (c : Fin d → Fin e → Bool) (x : α) (y : β) : Bool := by
  classical
  exact if ∃ i j, c i j = true ∧ Below r.val x (anti r i) ∧ Below s.val (anti s j) y then true else false

lemma cross_true {d e : ℕ} (r : High α d) (s : High β e)
    (c : Fin d → Fin e → Bool) (x : α) (y : β) :
    cross r s c x y = true ↔
      ∃ i j, c i j = true ∧ Below r.val x (anti r i) ∧ Below s.val (anti s j) y := by
  classical
  unfold cross
  split <;> simp_all <;> assumption

noncomputable def mixRel {d e : ℕ} (r : High α d) (s : High β e)
    (c : Fin d → Fin e → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl x, .inl y => r.val.val x y
  | .inr x, .inr y => s.val.val x y
  | .inl x, .inr y => cross r s c x y
  | .inr _, .inl _ => false

noncomputable def mix {d e : ℕ} (r : High α d) (s : High β e)
    (c : Fin d → Fin e → Bool) : Order (α ⊕ β) :=
  ⟨mixRel r s c, by
    constructor
    · intro x
      cases x with
      | inl x => exact r.val.property.1 x
      | inr x => exact s.val.property.1 x
    · intro x y z hxy hyz
      cases x <;> cases y <;> cases z <;> simp only [mixRel] at hxy hyz ⊢
      · exact r.val.property.2 _ _ _ hxy hyz
      · rw [cross_true] at hyz ⊢
        obtain ⟨i,j,hc,hi,hj⟩ := hyz
        exact ⟨i,j,hc,below_pre r.val hxy hi,hj⟩
      · contradiction
      · rw [cross_true] at hxy ⊢
        obtain ⟨i,j,hc,hi,hj⟩ := hxy
        exact ⟨i,j,hc,hi,below_post s.val hj hyz⟩
      · contradiction
      · contradiction
      · contradiction
      · exact s.val.property.2 _ _ _ hxy hyz⟩

lemma mix_anti {d e : ℕ} (r : High α d) (s : High β e)
    (c : Fin d → Fin e → Bool) (i : Fin d) (j : Fin e) :
    (mix r s c).val (.inl (anti r i)) (.inr (anti s j)) = c i j := by
  change cross r s c (anti r i) (anti s j) = c i j
  have h : cross r s c (anti r i) (anti s j) = true ↔ c i j = true := by
    rw [cross_true]
    constructor
    · rintro ⟨k,l,hh,hi,hj⟩
      have eik := below_anti r hi
      have elj := below_anti s hj
      rwa [← eik, elj] at hh
    · intro hh
      exact ⟨i,j,hh,Or.inl rfl,Or.inl rfl⟩
  cases hx : cross r s c (anti r i) (anti s j) <;> cases hy : c i j <;> simp_all

noncomputable def mixEmbedding (α β : Type*) (d e : ℕ) :
    (High α d × High β e × (Fin d → Fin e → Bool)) ↪ Order (α ⊕ β) where
  toFun p := mix p.1 p.2.1 p.2.2
  inj' p q h := by
    rcases p with ⟨r,s,c⟩
    rcases q with ⟨r',s',c'⟩
    have hr : r = r' := by
      apply Subtype.ext
      apply Subtype.ext
      funext x y
      exact congrArg (fun o : Order (α ⊕ β) => o.val (.inl x) (.inl y)) h
    have hs : s = s' := by
      apply Subtype.ext
      apply Subtype.ext
      funext x y
      exact congrArg (fun o : Order (α ⊕ β) => o.val (.inr x) (.inr y)) h
    subst r'
    subst s'
    have hc : c = c' := by
      funext i j
      rw [← mix_anti r s c i j, ← mix_anti r s c' i j]
      exact congrArg (fun o : Order (α ⊕ β) => o.val (.inl (anti r i)) (.inr (anti s j))) h
    subst c'
    rfl

def sing (β : Type*) : Order β :=
  ⟨fun _ _ => false, ⟨fun _ => rfl, fun _ _ _ h _ => by contradiction⟩⟩

lemma singAnti {r : Order Unit} : HasWidth 1 r :=
  ⟨{()}, by simp, by
    intro x _ y _
    cases x
    cases y
    exact r.property.1 ()⟩

def topHigh : High Unit 1 := ⟨sing Unit, singAnti⟩

noncomputable def extendEmbedding (α : Type*) (d : ℕ) :
    (High α d × (Fin d → Bool)) ↪ Order (α ⊕ Unit) where
  toFun p := mix p.1 topHigh (fun i _ => p.2 i)
  inj' p q h := by
    have hp := (mixEmbedding α Unit d 1).injective
      (show mixEmbedding α Unit d 1 (p.1, topHigh, fun i _ => p.2 i) =
          mixEmbedding α Unit d 1 (q.1, topHigh, fun i _ => q.2 i) from h)
    exact Prod.ext (congrArg (fun z : High α d × High Unit 1 × (Fin d → Fin 1 → Bool) => z.1) hp)
      (congrArg (fun z : High α d × High Unit 1 × (Fin d → Fin 1 → Bool) =>
        fun i => z.2.2 i 0) hp)

def relabel (e : α ≃ β) : Order α ≃ Order β where
  toFun r := ⟨fun x y => r.val (e.symm x) (e.symm y),
    ⟨fun x => r.property.1 _, fun _ _ _ h₁ h₂ => r.property.2 _ _ _ h₁ h₂⟩⟩
  invFun r := ⟨fun x y => r.val (e x) (e y),
    ⟨fun x => r.property.1 _, fun _ _ _ h₁ h₂ => r.property.2 _ _ _ h₁ h₂⟩⟩
  left_inv r := by ext x y; simp
  right_inv r := by ext x y; simp

noncomputable instance orderFintype (α : Type*) [Fintype α] : Fintype (Order α) := by classical infer_instance

noncomputable instance highFintype (α : Type*) [Fintype α] (d : ℕ) : Fintype (High α d) := by classical infer_instance

noncomputable def count (α : Type*) [Fintype α] : ℕ := Fintype.card (Order α)

noncomputable def large (α : Type*) [Fintype α] (d : ℕ) : ℕ := Fintype.card (High α d)

theorem growth_type (α : Type*) [Fintype α] (d : ℕ) :
    large α d * 2^d ≤ count (α ⊕ Unit) := by
  classical
  simpa [count, large, Fintype.card_fun] using Fintype.card_le_of_injective _ (extendEmbedding α d).injective

theorem separation_type (α β : Type*) [Fintype α] [Fintype β] (d e : ℕ) :
    large α d * large β e * 2^(d*e) ≤ count (α ⊕ β) := by
  classical
  simpa [count, large, Fintype.card_fun, ← pow_mul, Nat.mul_assoc, Nat.mul_comm d e] using
    Fintype.card_le_of_injective _ (mixEmbedding α β d e).injective

theorem count_congr (e : α ≃ β) [Fintype α] [Fintype β] : count α = count β :=
  Fintype.card_congr (relabel e)

theorem growth_fin (n d : ℕ) :
    large (Fin n) d * 2^d ≤ count (Fin (n+1)) := by
  let one : Fin 1 ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [← count_congr (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1))]
  rw [count_congr (Equiv.sumCongr (Equiv.refl (Fin n)) one)]
  exact growth_type _ _

theorem separation_fin (n m d e : ℕ) :
    large (Fin n) d * large (Fin m) e * 2^(d*e) ≤ count (Fin (n+m)) := by
  rw [← count_congr (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m))]
  exact separation_type _ _ _ _

theorem count_pos (α : Type*) [Fintype α] : 0 < count α := by
  letI : Nonempty (Order α) := ⟨sing α⟩
  exact Fintype.card_pos

theorem large_eq_count_zero (α : Type*) [Fintype α] : large α 0 = count α :=
  Fintype.card_congr {
    toFun := Subtype.val
    invFun := fun r => ⟨r, ⟨∅, by simp, by simp [IsAnti]⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem count_monotone_succ (n : ℕ) : count (Fin n) ≤ count (Fin (n+1)) := by
  simpa [large_eq_count_zero] using growth_fin n 0

theorem count_monotone : Monotone (fun n : ℕ => count (Fin n)) :=
  monotone_nat_of_le_succ count_monotone_succ

noncomputable def discreteHigh (n : ℕ) : High (Fin n) n :=
  ⟨sing (Fin n), ⟨Finset.univ, by simp, by intro x _ y _; rfl⟩⟩

theorem count_lower_split (n m : ℕ) : 2^(n*m) ≤ count (Fin (n+m)) := by
  have H := separation_fin n m n m
  letI : Nonempty (High (Fin n) n) := ⟨discreteHigh n⟩
  letI : Nonempty (High (Fin m) m) := ⟨discreteHigh m⟩
  have hn : 1 ≤ large (Fin n) n := Fintype.card_pos
  have hm : 1 ≤ large (Fin m) m := Fintype.card_pos
  exact le_trans (by simpa using Nat.mul_le_mul_right (2^(n*m)) (Nat.mul_le_mul hn hm)) H

theorem count_lower_balanced (n : ℕ) : 2^((n/2)*(n-n/2)) ≤ count (Fin n) := by
  have h := count_lower_split (n/2) (n-n/2)
  rw [count_congr (finCongr (show n/2 + (n-n/2) = n by omega))] at h
  exact h


end PosetMix

namespace PosetModel

theorem P_eq_count (n : ℕ) : P n = PosetMix.count (Fin n) := by
  unfold P PosetMix.count
  change Nat.card (PosetMix.Order (Fin n)) = _
  exact Nat.card_eq_fintype_card

theorem G_eq_large (n : ℕ) : G n = PosetMix.large (Fin n) (n/512) := by
  unfold G PosetMix.large
  change Nat.card (PosetMix.High (Fin n) (n/512)) = _
  exact Nat.card_eq_fintype_card

theorem P_growth (n : ℕ) : G n * 2^(n/512) ≤ P (n+1) := by
  rw [P_eq_count, G_eq_large]
  exact PosetMix.growth_fin n (n/512)

theorem P_mix (n m : ℕ) :
    G n * G m * 2^((n/512)*(m/512)) ≤ P (n+m) := by
  rw [P_eq_count, G_eq_large n, G_eq_large m]
  exact PosetMix.separation_fin n m _ _

theorem P_pos (n : ℕ) : 0 < P n := by
  rw [P_eq_count]
  exact PosetMix.count_pos _

theorem P_monotone : Monotone P := by
  intro a b h
  simp only [P_eq_count]
  exact PosetMix.count_monotone h

theorem P_lower_balanced (n : ℕ) : 2^((n/2)*(n-n/2)) ≤ P n := by
  rw [P_eq_count]
  exact PosetMix.count_lower_balanced n

end PosetModel

section


open scoped BigOperators
namespace Poset369778

variable {n : ℕ}

private def mutualRel (r : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  r x y = true ∧ r y x = true

private theorem mut_trans (r : Fin n → Fin n → Bool)
    (ht : ∀ x y z, r x y = true → r y z = true → r x z = true)
    {x y z : Fin n} (hxy : mutualRel r x y) (hyz : mutualRel r y z) : mutualRel r x z :=
  ⟨ht x y z hxy.1 hyz.1, ht z y x hyz.2 hxy.2⟩

private noncomputable def classOf (r : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (mutualRel r x)

private theorem mem_classOf (r : Fin n → Fin n → Bool) (x y : Fin n) :
    y ∈ classOf r x ↔ mutualRel r x y := by
  classical
  simp [classOf]

private noncomputable def reprOf (r : Fin n → Fin n → Bool)
    (hr : ∀ x, r x x = true) (x : Fin n) : Fin n :=
  (classOf r x).min' ⟨x, (mem_classOf r x x).2 ⟨hr x, hr x⟩⟩

private theorem mut_reprOf (r : Fin n → Fin n → Bool)
    (hr : ∀ x, r x x = true) (x : Fin n) : mutualRel r x (reprOf r hr x) := by
  exact (mem_classOf r x _).1 (Finset.min'_mem _ _)

private theorem reprOf_eq (r : Fin n → Fin n → Bool)
    (hr : ∀ x, r x x = true)
    (ht : ∀ x y z, r x y = true → r y z = true → r x z = true)
    {x y : Fin n} : reprOf r hr x = reprOf r hr y ↔ mutualRel r x y := by
  constructor
  · intro h
    have hx := mut_reprOf r hr x
    have hy := mut_reprOf r hr y
    rw [h] at hx
    exact mut_trans r ht hx ⟨hy.2, hy.1⟩
  · intro h
    have hc : classOf r x = classOf r y := by
      ext z
      simp only [mem_classOf]
      exact ⟨mut_trans r ht ⟨h.2, h.1⟩, mut_trans r ht h⟩
    unfold reprOf
    congr

private theorem reprOf_idem (r : Fin n → Fin n → Bool)
    (hr : ∀ x, r x x = true)
    (ht : ∀ x y z, r x y = true → r y z = true → r x z = true)
    (x : Fin n) : reprOf r hr (reprOf r hr x) = reprOf r hr x :=
  (reprOf_eq r hr ht).2 ⟨(mut_reprOf r hr x).2, (mut_reprOf r hr x).1⟩

private theorem restrict_reprOf (r : Fin n → Fin n → Bool)
    (hr : ∀ x, r x x = true)
    (ht : ∀ x y z, r x y = true → r y z = true → r x z = true)
    (x y : Fin n) : r x y = r (reprOf r hr x) (reprOf r hr y) := by
  have hx := mut_reprOf r hr x
  have hy := mut_reprOf r hr y
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => ht _ _ _ (ht _ _ _ hx.2 h) hy.1,
    fun h => ht _ _ _ (ht _ _ _ hx.1 h) hy.2⟩


def IsPre {X : Type} (r : X → X → Bool) : Prop :=
  (∀ x, r x x = true) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true)

abbrev Pre (X : Type) := {r : X → X → Bool // IsPre r}

noncomputable local instance {X : Type} [Fintype X] : Fintype (Pre X) :=
  Fintype.ofFinite _

private noncomputable def reps (r : Pre (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => reprOf r.val r.prop.1 x = x

private theorem mem_reps (r : Pre (Fin n)) (x : Fin n) :
    x ∈ reps r ↔ reprOf r.val r.prop.1 x = x := by
  classical
  simp [reps]

private def strictify {X : Type} [DecidableEq X] (r : X → X → Bool) (x y : X) : Bool :=
  if x = y then false else r x y

private theorem repr_rel (r : Pre (Fin n)) {x y : Fin n} (hx : x ∈ reps r) (hy : y ∈ reps r) :
    mutualRel r.val x y ↔ x = y := by
  rw [← reprOf_eq r.val r.prop.1 r.prop.2, (mem_reps r x).1 hx, (mem_reps r y).1 hy]

private theorem repr_strict_trans (r : Pre (Fin n)) (x y z : reps r)
    (hxy : strictify (fun x y : reps r => r.val x y) x y = true)
    (hyz : strictify (fun x y : reps r => r.val x y) y z = true) :
    strictify (fun x y : reps r => r.val x y) x z = true := by
  have hxy' : x ≠ y ∧ r.val x y = true := by
    by_cases h : x = y <;> simp_all [strictify]
  have hyz' : y ≠ z ∧ r.val y z = true := by
    by_cases h : y = z <;> simp_all [strictify]
  have hxz : x ≠ z := by
    intro he
    subst z
    exact hxy'.1 (Subtype.ext ((repr_rel r x.prop y.prop).1 ⟨hxy'.2, hyz'.2⟩))
  simp [strictify, hxz, r.prop.2 _ _ _ hxy'.2 hyz'.2]

private theorem recover_repr (r : Pre (Fin n)) (x : Fin n) :
    reprOf r.val r.prop.1 x ∈ reps r :=
  (mem_reps r _).2 (reprOf_idem r.val r.prop.1 r.prop.2 x)


abbrev QuotStrict (X : Type) := {r : X → X → Bool //
  (∀ x, r x x = false) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true)}

noncomputable local instance {X : Type} [Fintype X] : Fintype (QuotStrict X) :=
  Fintype.ofFinite _

private abbrev QuotCode (n : ℕ) :=
  Σ S : Finset (Fin n), ({x // x ∉ S} → (↥S)) × QuotStrict (↥S)

private noncomputable def encQ (r : Pre (Fin n)) : QuotCode n :=
  ⟨reps r, fun x => ⟨reprOf r.val r.prop.1 x, recover_repr r x⟩,
    ⟨strictify (fun x y : reps r => r.val x y), by
      refine ⟨?_, repr_strict_trans r⟩
      intro x
      simp [strictify]⟩⟩

private noncomputable def decRepr {S : Finset (Fin n)} (f : {x // x ∉ S} → ↥S)
    (x : Fin n) : S := if h : x ∈ S then ⟨x, h⟩ else f ⟨x, h⟩

private noncomputable def decQ : QuotCode n → Fin n → Fin n → Bool
  | ⟨_, f, ord⟩, x, y =>
    if decRepr f x = decRepr f y then true else ord.val (decRepr f x) (decRepr f y)

private theorem decRepr_encQ (r : Pre (Fin n)) (x : Fin n) :
    (decRepr (encQ r).2.1 x).val = reprOf r.val r.prop.1 x := by
  change (if h : x ∈ reps r then (⟨x,h⟩ : reps r)
    else ⟨reprOf r.val r.prop.1 x, recover_repr r x⟩).val = reprOf r.val r.prop.1 x
  split
  · rename_i h
    exact ((mem_reps r x).1 h).symm
  · rfl

private theorem decQ_encQ (r : Pre (Fin n)) : decQ (encQ r) = r.val := by
  funext x y
  rw [restrict_reprOf r.val r.prop.1 r.prop.2 x y,
    ← decRepr_encQ r x, ← decRepr_encQ r y]
  change (if decRepr (encQ r).2.1 x = decRepr (encQ r).2.1 y then true
    else strictify (fun a b : reps r => r.val a b) _ _) = r.val _ _
  split <;> rename_i h
  · rw [h]
    exact (r.prop.1 _).symm
  · simp only [encQ] at h ⊢
    rw [strictify, if_neg h]

private theorem encQ_injective : Function.Injective (@encQ n) := by
  intro r s h
  apply Subtype.ext
  rw [← decQ_encQ r, ← decQ_encQ s, h]


private def quotStrictEquiv {X Y : Type} (e : X ≃ Y) : QuotStrict X ≃ QuotStrict Y where
  toFun r := ⟨fun x y => r.val (e.symm x) (e.symm y),
    ⟨fun x => r.prop.1 _, fun _ _ _ => r.prop.2 _ _ _⟩⟩
  invFun r := ⟨fun x y => r.val (e x) (e y),
    ⟨fun x => r.prop.1 _, fun _ _ _ => r.prop.2 _ _ _⟩⟩
  left_inv r := by apply Subtype.ext; funext x y; simp
  right_inv r := by apply Subtype.ext; funext x y; simp

noncomputable def preCount (n : ℕ) : ℕ := Fintype.card (Pre (Fin n))
noncomputable def strictCount (n : ℕ) : ℕ := Fintype.card (QuotStrict (Fin n))

private theorem code_card (S : Finset (Fin n)) :
    Fintype.card (({x // x ∉ S} → ↥S) × QuotStrict (↥S)) =
      S.card ^ (n-S.card) * strictCount S.card := by
  classical
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe]
  congr 1
  exact Fintype.card_congr (quotStrictEquiv (Finset.equivFinOfCardEq rfl))

private def cardFibEquiv (n : ℕ) :
    Finset (Fin n) ≃ Σ j : Fin (n+1), {S : Finset (Fin n) // S.card = j.val} where
  toFun S := ⟨⟨S.card, by
    have h : S.card ≤ n := by simpa using Finset.card_le_univ S
    exact Nat.lt_succ_of_le h⟩, ⟨S, rfl⟩⟩
  invFun h := h.2.val
  left_inv S := rfl
  right_inv h := by obtain ⟨⟨j, hj⟩, ⟨S, hS⟩⟩ := h; simp at hS; subst j; rfl

theorem preCount_bound (n : ℕ) :
    preCount n ≤ ∑ j : Fin (n+1), n ^ (2*(n-j.val)) * strictCount j.val := by
  classical
  calc
    preCount n ≤ Fintype.card (QuotCode n) :=
      Fintype.card_le_of_injective _ encQ_injective
    _ = ∑ S : Finset (Fin n), S.card ^ (n-S.card) * strictCount S.card := by
      rw [Fintype.card_sigma]
      simp only [code_card]
    _ = ∑ j : Fin (n+1), n.choose j.val * (j.val ^ (n-j.val) * strictCount j.val) := by
      calc
        _ = ∑ z : (Σ j : Fin (n+1), {S : Finset (Fin n) // S.card = j.val}),
            z.1.val ^ (n-z.1.val) * strictCount z.1.val :=
          (cardFibEquiv n).sum_comp _
        _ = _ := by
          rw [Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_finset_len, Fintype.card_fin, Nat.cast_id]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have h1 : n.choose j.val ≤ n ^ (n-j.val) := by
        rw [← Nat.choose_symm hj]
        exact Nat.choose_le_pow _ _
      have h2 : j.val ^ (n-j.val) ≤ n ^ (n-j.val) :=
        Nat.pow_le_pow_left hj _
      rw [← mul_assoc, two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)


theorem strictCount_eq_P (n : ℕ) : strictCount n = PosetModel.P n := by
  change Fintype.card (QuotStrict (Fin n)) = Nat.card (QuotStrict (Fin n))
  exact Nat.card_eq_fintype_card.symm

theorem preCount_eq_Q (n : ℕ) : preCount n = PosetModel.Q n := by
  change Fintype.card (Pre (Fin n)) = Nat.card (Pre (Fin n))
  exact Nat.card_eq_fintype_card.symm

theorem Q_bound (n : ℕ) :
    PosetModel.Q n ≤ ∑ j : Fin (n+1), n ^ (2*(n-j.val)) * PosetModel.P j.val := by
  simpa only [preCount_eq_Q, strictCount_eq_P] using preCount_bound n


private def preEquiv {X Y : Type} (e : X ≃ Y) : Pre X ≃ Pre Y where
  toFun r := ⟨fun x y => r.val (e.symm x) (e.symm y),
    ⟨fun x => r.prop.1 _, fun _ _ _ => r.prop.2 _ _ _⟩⟩
  invFun r := ⟨fun x y => r.val (e x) (e y),
    ⟨fun x => r.prop.1 _, fun _ _ _ => r.prop.2 _ _ _⟩⟩
  left_inv r := by apply Subtype.ext; funext x y; simp
  right_inv r := by apply Subtype.ext; funext x y; simp

private abbrev Mixed (n : ℕ) := {r : PosetModel.Rel (Fin n) // PosetModel.MixedR r}
private abbrev MixedCode (n : ℕ) := Σ S : Finset (Fin n), Pre (↥S) × QuotStrict {x // x ∉ S}

noncomputable local instance : Fintype (Mixed n) := Fintype.ofFinite _

private noncomputable def diag (r : Mixed n) : Finset (Fin n) :=
  Finset.univ.filter fun x => r.val x x = true

private theorem mem_diag (r : Mixed n) (x : Fin n) :
    x ∈ diag r ↔ r.val x x = true := by simp [diag]

private def pieces (r : Mixed n) (S : Finset (Fin n))
    (h : ∀ x, x ∈ S ↔ r.val x x = true) : Pre (↥S) × QuotStrict {x // x ∉ S} :=
  ⟨⟨fun x y => r.val x y, ⟨fun x => (h x).1 x.prop, fun _ _ _ => r.prop.1 _ _ _⟩⟩,
    ⟨fun x y => r.val x y, ⟨fun x => Bool.eq_false_iff.mpr
      (fun e => x.prop ((h x).2 e)), fun _ _ _ => r.prop.1 _ _ _⟩⟩⟩

private theorem pieces_heq (r : Mixed n) {S T : Finset (Fin n)}
    (hS : ∀ x, x ∈ S ↔ r.val x x = true) (hT : ∀ x, x ∈ T ↔ r.val x x = true)
    (e : S = T) : HEq (pieces r S hS) (pieces r T hT) := by
  subst T
  rfl

private noncomputable def encM (r : Mixed n) : MixedCode n :=
  ⟨diag r, pieces r (diag r) (mem_diag r)⟩

private def joinR (S : Finset (Fin n)) (p : Pre (↥S)) (q : QuotStrict {x // x ∉ S})
    (x y : Fin n) : Bool :=
  if hx : x ∈ S then
    if hy : y ∈ S then p.val ⟨x,hx⟩ ⟨y,hy⟩ else false
  else
    if hy : y ∈ S then false else q.val ⟨x,hx⟩ ⟨y,hy⟩

private theorem joinR_diag (S : Finset (Fin n)) (p : Pre (↥S))
    (q : QuotStrict {x // x ∉ S}) (x : Fin n) :
    joinR S p q x x = true ↔ x ∈ S := by
  by_cases h : x ∈ S
  · simp [joinR, h, p.prop.1]
  · simp [joinR, h, q.prop.1]

private theorem joinR_mixed (S : Finset (Fin n)) (p : Pre (↥S))
    (q : QuotStrict {x // x ∉ S}) : PosetModel.MixedR (joinR S p q) := by
  constructor
  · intro x y z hxy hyz
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
      simp [joinR, hx, hy, hz] at hxy hyz ⊢
    · exact p.prop.2 _ _ _ hxy hyz
    · exact q.prop.2 _ _ _ hxy hyz
  · intro x y hxy
    rw [joinR_diag, joinR_diag]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [joinR, hx, hy] at hxy ⊢

private def decM : MixedCode n → Mixed n
  | ⟨S, p, q⟩ => ⟨joinR S p q, joinR_mixed S p q⟩

private theorem decM_encM (r : Mixed n) : decM (encM r) = r := by
  apply Subtype.ext
  funext x y
  change joinR (diag r) (encM r).2.1 (encM r).2.2 x y = r.val x y
  by_cases hx : x ∈ diag r <;> by_cases hy : y ∈ diag r <;>
    simp [joinR,encM,pieces,hx,hy]
  · exact Bool.eq_false_iff.mpr (fun h => hy ((mem_diag r y).2 ((r.prop.2 _ _ h).mp ((mem_diag r x).mp hx))))
  · exact Bool.eq_false_iff.mpr (fun h => hx ((mem_diag r x).2 ((r.prop.2 _ _ h).mpr ((mem_diag r y).mp hy))))

private theorem encM_decM (c : MixedCode n) : encM (decM c) = c := by
  rcases c with ⟨S, p, q⟩
  have hS : diag (decM ⟨S,p,q⟩) = S := by
    ext x
    rw [mem_diag]
    exact joinR_diag S p q x
  apply Sigma.ext hS
  refine (pieces_heq _ (mem_diag _) (fun x => (joinR_diag S p q x).symm) hS).trans ?_
  apply heq_of_eq
  apply Prod.ext
  · apply Subtype.ext
    funext x y
    simp [pieces, decM, joinR]
  · apply Subtype.ext
    funext x y
    simp [pieces, decM, joinR, x.prop, y.prop]


private noncomputable def mixEquiv (n : ℕ) : Mixed n ≃ MixedCode n :=
  ⟨encM,decM,decM_encM,encM_decM⟩

private theorem mix_code_card (S : Finset (Fin n)) :
    Fintype.card (Pre (↥S) × QuotStrict {x // x ∉ S}) =
      PosetModel.Q S.card * PosetModel.P (n-S.card) := by
  classical
  have hc : Fintype.card {x // x ∉ S} = n-S.card := by
    simp [Fintype.card_subtype_compl (· ∈ S)]
  rw [Fintype.card_prod, ← preCount_eq_Q, ← strictCount_eq_P]
  have hp : Fintype.card (Pre (↥S)) = preCount S.card :=
    Fintype.card_congr (preEquiv (Finset.equivFinOfCardEq rfl))
  have hq : Fintype.card (QuotStrict {x // x ∉ S}) = strictCount (n-S.card) :=
    Fintype.card_congr (quotStrictEquiv (Fintype.equivFinOfCardEq hc))
  rw [hp,hq]

theorem A_conv (n : ℕ) : PosetModel.A n =
    ∑ j : Fin (n+1), n.choose j.val * (PosetModel.Q j.val * PosetModel.P (n-j.val)) := by
  classical
  calc
    PosetModel.A n = Fintype.card (Mixed n) := Nat.card_eq_fintype_card
    _ = Fintype.card (MixedCode n) := Fintype.card_congr (mixEquiv n)
    _ = ∑ S : Finset (Fin n), PosetModel.Q S.card * PosetModel.P (n-S.card) := by
      rw [Fintype.card_sigma]
      simp only [mix_code_card]
    _ = ∑ z : (Σ j : Fin (n+1), {S : Finset (Fin n) // S.card = j.val}),
        PosetModel.Q z.1.val * PosetModel.P (n-z.1.val) :=
      (cardFibEquiv n).sum_comp
        (fun (z : Σ j : Fin (n+1), {S : Finset (Fin n) // S.card = j.val}) =>
          PosetModel.Q z.1.val * PosetModel.P (n-z.1.val))
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_finset_len, Fintype.card_fin, Nat.cast_id]

private def reflexify (r : QuotStrict (Fin n)) : Pre (Fin n) :=
  ⟨fun x y => if x = y then true else r.val x y, by
    refine ⟨fun x => by simp, ?_⟩
    intro x y z hxy hyz
    by_cases e : x = z
    · simp [e]
    · by_cases f : x = y
      · subst y; exact hyz
      · by_cases g : y = z
        · subst z; exact hxy
        · simp only [if_neg f] at hxy
          simp only [if_neg g] at hyz
          simpa only [if_neg e] using r.prop.2 _ _ _ hxy hyz⟩

private theorem reflexify_inj : Function.Injective (@reflexify n) := by
  intro r s h
  apply Subtype.ext
  funext x y
  by_cases e : x = y
  · subst y; rw [r.prop.1,s.prop.1]
  · have ha := congrArg (fun r : Pre (Fin n) => r.val x y) h
    simpa [reflexify,e] using ha

theorem P_le_Q (n : ℕ) : PosetModel.P n ≤ PosetModel.Q n := by
  rw [←strictCount_eq_P, ←preCount_eq_Q]
  exact Fintype.card_le_of_injective _ reflexify_inj


theorem P_zero : PosetModel.P 0 = 1 := by
  let _ : Unique (QuotStrict (Fin 0)) :=
    ⟨⟨⟨fun x => Fin.elim0 x, ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩⟩⟩,
      fun r => Subtype.ext (funext fun x => Fin.elim0 x)⟩
  rw [←strictCount_eq_P, strictCount, Fintype.card_unique]

theorem Q_zero : PosetModel.Q 0 = 1 := by
  let _ : Unique (Pre (Fin 0)) :=
    ⟨⟨⟨fun x => Fin.elim0 x, ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩⟩⟩,
      fun r => Subtype.ext (funext fun x => Fin.elim0 x)⟩
  rw [←preCount_eq_Q, preCount, Fintype.card_unique]

end Poset369778

end

section


open Filter Finset
open scoped Topology BigOperators

namespace PosetAsymptotics

def rho (n : ℕ) : ℝ := 2^(n/2097152 : ℕ)

lemma rho_pos (n : ℕ) : 0 < rho n := by unfold rho; positivity

lemma poly_exp_zero {C : ℕ} (hC : 0 < C) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k / (2:ℝ)^(n/C : ℕ)) atTop (𝓝 0) := by
  let x (n : ℕ) : ℝ := ((n/C : ℕ) : ℝ) * Real.log 2
  let K : ℝ := 2*(C:ℝ) / Real.log 2
  have hlog := Real.log_pos (x := (2:ℝ)) (by norm_num)
  have hx : Tendsto x atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (Nat.tendsto_div_const_atTop hC.ne')).atTop_mul_const hlog
  have H := (Real.tendsto_div_pow_mul_exp_add_atTop 1 0 k (by norm_num)).comp hx
  have H' : Tendsto (fun n => K^k * (x n)^k / Real.exp (x n)) atTop (𝓝 0) := by
    convert H.const_mul (K^k) using 1
    · funext n
      simp only [Function.comp_apply, one_mul, add_zero, mul_div_assoc]
    · simp
  have hK : 0 ≤ K := by positivity
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ H'
  filter_upwards [eventually_ge_atTop C] with n hn
  have hm : 1 ≤ n/C := (Nat.le_div_iff_mul_le hC).mpr (by simpa using hn)
  have hnum : (n:ℝ) ≤ 2*(C:ℝ)*((n/C:ℕ):ℝ) := by
    have h0 := Nat.mod_add_div n C
    have h1 := Nat.mod_lt n hC
    have h2 : n ≤ 2*C*(n/C) := by
      calc
        n = n%C + C*(n/C) := h0.symm
        _ ≤ C*(n/C) + C*(n/C) := Nat.add_le_add_right
          (h1.le.trans (by simpa using Nat.mul_le_mul_left C hm)) _
        _ = 2*C*(n/C) := by ring
    exact_mod_cast h2
  have hnum' : (n:ℝ) ≤ K*x n := by
    have he : K*x n = 2*(C:ℝ)*((n/C:ℕ):ℝ) := by
      dsimp [K,x]
      field_simp
    rw [he]
    exact hnum
  have he : Real.exp (x n) = (2:ℝ)^(n/C : ℕ) := by
    dsimp [x]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
  rw [he, ← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hnum' _) (by positivity)

lemma rho_tends (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k / rho n) atTop (𝓝 0) :=
  poly_exp_zero (by decide : 0 < 2097152) k

lemma rho_base_le_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^k / rho n ≤ 1 :=
  (rho_tends k).eventually_le_const (by norm_num)

private lemma pow_le_base {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {s : ℕ} (hs : 1 ≤ s) :
    x^s ≤ x := by
  cases s with
  | zero => omega
  | succ s =>
    rw [pow_succ]
    exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)

variable (P : ℕ → ℝ) (hP : ∀ n, 0 < P n) (hmono : Monotone P)

def Grows (P : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ((2:ℝ)^(n/512 : ℕ)/2) * P n ≤ P (n+1)

def Mixes (P : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k l, N ≤ k → N ≤ l →
    ((2:ℝ)^((k/512)*(l/512) : ℕ)/4) * P k * P l ≤ P (k+l)

include hP hmono in
lemma uniform_ratio {N : ℕ} (hg : Grows P N) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, P j / P n ≤ (1/rho n)^(n-j) := by
  filter_upwards [eventually_ge_atTop (max (2*N) 4096)] with n hn
  intro j hj
  let i := max j (n/2)
  have hi : i ≤ n := max_le hj (Nat.div_le_self _ _)
  have hNi : N ≤ i := by dsimp [i]; omega
  have hs : n-j ≤ 2*(n-i) := by
    rcases le_total j (n/2) with h|h
    · dsimp [i]; rw [max_eq_right h]; omega
    · dsimp [i]; rw [max_eq_left h]; omega
  have hstep (t : ℕ) : rho n^2 * P (i+t) ≤ P (i+t+1) := by
    have he : 2*(n/2097152) + 1 ≤ (i+t)/512 := by
      have hni : n/2 ≤ i := le_max_right _ _
      omega
    have hp : rho n^2 ≤ (2:ℝ)^((i+t)/512 : ℕ)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      rw [rho, ← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_right hp (hP _).le).trans (hg _ (by omega))
  have hiter (u : ℕ) : rho n^(2*u) * P i ≤ P (i+u) := by
    induction u with
    | zero => simp
    | succ u hu =>
      calc
        _ = rho n^2*(rho n^(2*u)*P i) := by
          rw [Nat.mul_succ,pow_add]; ring
        _ ≤ rho n^2*P (i+u) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ _ := hstep u
  have hR : 1 ≤ rho n := one_le_pow₀ (by norm_num)
  have ht := hiter (n-i)
  rw [Nat.add_sub_of_le hi] at ht
  have hu : rho n^(n-j) * P j ≤ P n :=
    (mul_le_mul (pow_le_pow_right₀ hR hs) (hmono (le_max_left _ _))
      (hP j).le (by positivity)).trans ht
  rw [one_div, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (hP _) (pow_pos (rho_pos n) _)).mpr
  simpa [mul_comm] using hu


def PartitionBound (S : ℕ → ℕ → ℝ) : Prop :=
  (∀ n j, j ≤ n → 0 ≤ S n j ∧ S n j ≤ (n:ℝ)^(2*(n-j))) ∧
  (∀ n, S n n = 1)

include hP hmono in
lemma preorder_ratio {N : ℕ} (hg : Grows P N) (Q : ℕ → ℝ) (S : ℕ → ℕ → ℝ)
    (hS : PartitionBound S) (hQ : ∀ n, Q n = ∑ j ∈ range (n+1), S n j * P j) :
    Tendsto (fun n => Q n / P n) atTop (𝓝 1) := by
  let errs (n : ℕ) : ℝ := ∑ j ∈ range n, S n j * (P j / P n)
  have hsplit (n : ℕ) : Q n / P n = 1 + errs n := by
    rw [hQ, sum_range_succ, hS.2, one_mul, add_div, div_self (hP n).ne',
      add_comm]
    simp only [errs, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hE : Tendsto errs atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => Finset.sum_nonneg (fun j hj =>
      mul_nonneg (hS.1 n j (le_of_lt (mem_range.mp hj))).1 (div_nonneg (hP j).le (hP n).le)))) _ (rho_tends 3)
    filter_upwards [uniform_ratio P hP hmono hg, rho_base_le_eventually 2] with n hn hbase
    calc
      errs n ≤ ∑ j ∈ range n, (n:ℝ)^2 / rho n := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hb0 : 0 ≤ (n:ℝ)^2 / rho n := div_nonneg (by positivity) (rho_pos _).le
        calc
          _ ≤ (n:ℝ)^(2*(n-j)) * (1/rho n)^(n-j) :=
            mul_le_mul (hS.1 n j hj'.le).2 (hn j hj'.le)
              (div_nonneg (hP j).le (hP n).le) (by positivity)
          _ = ((n:ℝ)^2 / rho n)^(n-j) := by
            rw [pow_mul, ← mul_pow, mul_one_div]
          _ ≤ _ := by
            exact pow_le_base hb0 hbase (show 1 ≤ n-j by omega)
      _ = _ := by simp; ring
  have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := hconst.add hE
  simpa using hh.congr (fun n => (hsplit n).symm)

lemma uniform_nonnegative_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (ht : Tendsto f atTop (𝓝 1)) : ∃ K : ℝ, 0 < K ∧ ∀ n, f n ≤ K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_le_const (by norm_num : (1:ℝ) < 2))
  refine ⟨2 + ∑ j ∈ range N, f j, add_pos_of_pos_of_nonneg (by norm_num)
    (sum_nonneg (fun i _ => hf i)), ?_⟩
  intro n
  by_cases h : N ≤ n
  · exact (hN n h).trans (le_add_of_nonneg_right (sum_nonneg (fun i _ => hf i)))
  · exact (single_le_sum (fun i _ => hf i) (mem_range.mpr (lt_of_not_ge h))).trans
      (le_add_of_nonneg_left (by norm_num))


private lemma mixed_exponent {k l : ℕ} (hk : 1024 ≤ k) (hl : 1024 ≤ l) :
    ((k+l)/2097152)*min k l ≤ (k/512)*(l/512) := by
  have hk' : k ≤ 1024 * (k/512) := by omega
  have hl' : l ≤ 1024 * (l/512) := by omega
  have hkl : k*l ≤ (1024*(k/512))*(1024*(l/512)) := Nat.mul_le_mul hk' hl'
  have hm : (k+l)*min k l ≤ 2*k*l := by
    rcases le_total k l with h|h
    · have h' : k+l ≤ 2*l := by omega
      rw [min_eq_left h]
      calc
        _ ≤ (2*l)*k := Nat.mul_le_mul_right k h'
        _ = _ := by ring
    · have h' : k+l ≤ 2*k := by omega
      rw [min_eq_right h]
      calc
        _ ≤ (2*k)*l := Nat.mul_le_mul_right l h'
        _ = _ := rfl
  have hscale : ((k+l)/2097152)*2097152 ≤ k+l := Nat.div_mul_le_self _ _
  have he : 2097152 * (((k+l)/2097152)*min k l) ≤ 2097152 * ((k/512)*(l/512)) := by
    calc
      _ = (((k+l)/2097152)*2097152)*min k l := by ring
      _ ≤ (k+l)*min k l := Nat.mul_le_mul_right _ hscale
      _ ≤ 2*k*l := hm
      _ = 2*(k*l) := by ring
      _ ≤ 2*((1024*(k/512))*(1024*(l/512))) := Nat.mul_le_mul_left 2 hkl
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left he (by decide)

include hP hmono in
lemma mixed_ratio {N : ℕ} (hg : Grows P N) (hmix : Mixes P N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      P k * P (n-k) / P n ≤ C * (1/rho n)^(min k (n-k)) := by
  let T := max N 1024
  let C := max 4 (P T)
  have hC : 0 < C := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [uniform_ratio P hP hmono hg] with n hn
  intro k hk
  let l := n-k
  have hkl : k+l = n := Nat.add_sub_of_le hk
  by_cases hb : T ≤ min k l
  · have hTk : T ≤ k := hb.trans (min_le_left _ _)
    have hTl : T ≤ l := hb.trans (min_le_right _ _)
    have hp : rho n^(min k l) ≤ (2:ℝ)^((k/512)*(l/512) : ℕ) := by
      rw [rho, ← pow_mul, ← hkl]
      exact pow_le_pow_right₀ (by norm_num) (mixed_exponent
        ((le_max_right _ _).trans hTk) ((le_max_right _ _).trans hTl))
    have hm := hmix k l ((le_max_left _ _).trans hTk) ((le_max_left _ _).trans hTl)
    rw [hkl] at hm
    have h1 : rho n^(min k l) * (P k * P l) ≤ 4*P n := by
      calc
        _ ≤ (2:ℝ)^((k/512)*(l/512) : ℕ) * (P k*P l) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (hP _).le (hP _).le)
        _ = 4 * (((2:ℝ)^((k/512)*(l/512) : ℕ)/4) * P k * P l) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
    change P k * P l / P n ≤ C * (1/rho n)^(min k l)
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_div_iff₀ (hP _) (pow_pos (rho_pos n) _)).mpr
    calc
      _ = rho n^(min k l) * (P k*P l) := by ring
      _ ≤ 4*P n := h1
      _ ≤ C*P n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hP n).le
  · rcases le_total k l with h|h
    · have hsmall : k ≤ T := by
        rw [min_eq_left h] at hb
        omega
      have hl : l ≤ n := Nat.sub_le _ _
      have hnk : n-l = k := by omega
      change P k * P l / P n ≤ C * (1/rho n)^(min k l)
      rw [min_eq_left h, mul_div_assoc]
      have hlrat := hn l hl
      rw [hnk] at hlrat
      exact mul_le_mul ((hmono hsmall).trans (le_max_right _ _)) hlrat
        (div_nonneg (hP l).le (hP n).le) hC.le
    · have hsmall : l ≤ T := by
        rw [min_eq_right h] at hb
        omega
      change P k * P l / P n ≤ C * (1/rho n)^(min k l)
      rw [min_eq_right h, mul_comm (P k), mul_div_assoc]
      exact mul_le_mul ((hmono hsmall).trans (le_max_right _ _)) (hn k hk)
        (div_nonneg (hP k).le (hP n).le) hC.le

private lemma choose_min_le (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (n:ℝ)^(min k (n-k)) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    exact_mod_cast Nat.choose_le_pow n k
  · rw [min_eq_right h, ← Nat.choose_symm hk]
    exact_mod_cast Nat.choose_le_pow n (n-k)

include hP hmono in
lemma mixed_sum_zero {N : ℕ} (hg : Grows P N) (hmix : Mixes P N)
    (Q : ℕ → ℝ) (hQ0 : ∀ n, 0 ≤ Q n)
    (hQ : Tendsto (fun n => Q n / P n) atTop (𝓝 1)) :
    Tendsto (fun n => ∑ k ∈ Ico 1 n, (n.choose k : ℝ) * Q k * P (n-k) / P n)
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hKb⟩ := uniform_nonnegative_bound (fun n => Q n / P n)
    (fun n => div_nonneg (hQ0 _) (hP _).le) hQ
  obtain ⟨C,hC,hCb⟩ := mixed_ratio P hP hmono hg hmix
  have lim := (rho_tends 2).const_mul (K*C)
  apply squeeze_zero' (Eventually.of_forall (fun n => Finset.sum_nonneg (fun k _ =>
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ0 _)) (hP _).le) (hP _).le))) _
    (by simpa only [mul_zero] using lim)
  filter_upwards [hCb, rho_base_le_eventually 1] with n hn hb
  have hb' : (n:ℝ)/rho n ≤ 1 := by simpa using hb
  calc
    _ ≤ ∑ k ∈ Ico 1 n, K*C*((n:ℝ) / rho n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := mem_Ico.mp hk
      have ht : 1 ≤ min k (n-k) := by omega
      have hv : Q k ≤ K * P k := (div_le_iff₀ (hP _)).mp (hKb k)
      calc
        _ ≤ (n.choose k : ℝ) * (K * P k) * P (n-k) / P n := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) (hP _).le) (hP _).le
        _ = K * ((n.choose k : ℝ) * (P k*P (n-k)/P n)) := by ring
        _ ≤ K * ((n:ℝ)^(min k (n-k)) * (C * (1/rho n)^(min k (n-k)))) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          exact mul_le_mul (choose_min_le n k hk'.2.le) (hn k hk'.2.le)
            (div_nonneg (mul_nonneg (hP _).le (hP _).le) (hP _).le) (by positivity)
        _ = K*C*((n:ℝ)/rho n)^(min k (n-k)) := by rw [div_pow, one_pow]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_base (div_nonneg (Nat.cast_nonneg _) (rho_pos _).le) hb' ht
    _ = ((Ico 1 n).card : ℝ) * (K*C*((n:ℝ)/rho n)) := by simp
    _ ≤ (n:ℝ) * (K*C*((n:ℝ)/rho n)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hK.le hC.le)
        (div_nonneg (Nat.cast_nonneg _) (rho_pos _).le))
      exact_mod_cast (show (Ico 1 n).card ≤ n by rw [Nat.card_Ico]; omega)
    _ = _ := by ring


include hP hmono in
lemma preorder_ratio_of_bounds {N : ℕ} (hg : Grows P N) (Q : ℕ → ℝ)
    (hQl : ∀ n, P n ≤ Q n)
    (hQu : ∀ n, Q n ≤ ∑ j ∈ range (n+1), (n:ℝ)^(2*(n-j)) * P j) :
    Tendsto (fun n => Q n/P n) atTop (𝓝 1) := by
  let S (n j : ℕ) : ℝ := (n:ℝ)^(2*(n-j))
  let V (n : ℕ) : ℝ := ∑ j ∈ range (n+1), S n j * P j
  have hS : PartitionBound S := by
    constructor
    · intro n j _
      exact ⟨by dsimp [S]; positivity,le_rfl⟩
    · intro n
      simp [S]
  have hv := preorder_ratio P hP hmono hg V S hS (fun _ => rfl)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (1:ℝ))
    tendsto_const_nhds hv
  · intro n
    apply (le_div_iff₀ (hP _)).mpr
    simpa using hQl n
  · intro n
    exact div_le_div_of_nonneg_right (hQu n) (hP n).le


include hP hmono in
lemma ratio_tends_two {N : ℕ} (hg : Grows P N) (hmix : Mixes P N)
    (Q A : ℕ → ℝ) (hP0 : P 0 = 1) (hQ0 : Q 0 = 1) (hQl : ∀ n, P n ≤ Q n)
    (hQu : ∀ n, Q n ≤ ∑ j ∈ range (n+1), (n:ℝ)^(2*(n-j)) * P j)
    (hA : ∀ n, A n = ∑ k ∈ range (n+1), (n.choose k : ℝ) * Q k * P (n-k)) :
    Tendsto (fun n => A n/P n) atTop (𝓝 2) := by
  have hq := preorder_ratio_of_bounds P hP hmono hg Q hQl hQu
  have hm := mixed_sum_zero P hP hmono hg hmix Q
    (fun n => (hP n).le.trans (hQl n)) hq
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh : Tendsto (fun n => (1 + (∑ k ∈ Ico 1 n, (n.choose k : ℝ) * Q k * P (n-k) / P n)) +
      Q n/P n) atTop (𝓝 2) := by
    convert (hc.add hm).add hq using 1; norm_num
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let f (k : ℕ) : ℝ := (n.choose k : ℝ) * Q k * P (n-k) / P n
  have hd : A n/P n = ∑ k ∈ range (n+1), f k := by
    rw [hA]
    simp [f, div_eq_mul_inv, Finset.sum_mul]
  rw [hd, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico f hn]
  simp [f, hQ0, hP0, div_self (hP n).ne']

end PosetAsymptotics


end

namespace PosetModel

noncomputable abbrev PReal (n : ℕ) : ℝ := P n

theorem PReal_pos (n : ℕ) : 0 < PReal n := Nat.cast_pos.mpr (P_pos n)

theorem PReal_mono : Monotone PReal :=
  fun _ _ h => Nat.cast_le.mpr (P_monotone h)

theorem PReal_grows : PosetAsymptotics.Grows PReal 1200 := by
  intro n hn
  have hhalf : PReal n ≤ 2 * (G n : ℝ) := by
    unfold PReal
    exact_mod_cast PosetLowWidth.half_good n hn
  have hg : (G n : ℝ) * (2:ℝ)^(n/512) ≤ PReal (n+1) := by
    unfold PReal
    exact_mod_cast P_growth n
  calc
    (2:ℝ)^(n/512) / 2 * PReal n ≤ (2:ℝ)^(n/512) / 2 * (2*(G n : ℝ)) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = (G n : ℝ) * (2:ℝ)^(n/512) := by ring
    _ ≤ _ := hg

theorem PReal_mixes : PosetAsymptotics.Mixes PReal 1200 := by
  intro k l hk hl
  have hhalf (n : ℕ) (hn : 1200 ≤ n) : PReal n ≤ 2 * (G n : ℝ) := by
    unfold PReal
    exact_mod_cast PosetLowWidth.half_good n hn
  let d := (k/512)*(l/512)
  have hprod : PReal k * PReal l ≤ (2*(G k : ℝ))*(2*(G l : ℝ)) :=
    mul_le_mul (hhalf k hk) (hhalf l hl) (PReal_pos l).le (by positivity)
  have hg : (G k : ℝ) * (G l : ℝ) * (2:ℝ)^d ≤ PReal (k+l) := by
    unfold PReal d
    exact_mod_cast P_mix k l
  calc
    (2:ℝ)^d / 4 * PReal k * PReal l = ((2:ℝ)^d / 4) * (PReal k * PReal l) :=
      mul_assoc _ _ _
    _ ≤ ((2:ℝ)^d / 4) * ((2*(G k : ℝ))*(2*(G l : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (G k : ℝ) * (G l : ℝ) * (2:ℝ)^d := by ring
    _ ≤ _ := hg

end PosetModel

section

namespace PosetModel
open scoped BigOperators

theorem exact_a (n : ℕ) : OMA.S_oeis_a369778.a n = A n := by
  classical
  let I := (Finset.univ : Finset (Rel (Fin n))).filter MixedR
  have hi : OMA.S_oeis_a369778.a n = I.card := by
    unfold OMA.S_oeis_a369778.a
    congr 1
    ext r
    simp [I, MixedR, TransitiveR]
  let e : ↥I ≃ {r : Rel (Fin n) // MixedR r} :=
    { toFun := fun x => ⟨x.val,(Finset.mem_filter.mp x.prop).2⟩
      invFun := fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.prop⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [hi,A,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem realConv (n : ℕ) :
    (A n : ℝ) = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * Q k * P (n-k) := by
  rw [Poset369778.A_conv, Fin.sum_univ_eq_sum_range (fun k => n.choose k * (Q k * P (n-k)))]
  push_cast
  simp only [mul_assoc]

theorem realQBound (n : ℕ) :
    (Q n : ℝ) ≤ ∑ k ∈ Finset.range (n+1), (n : ℝ)^(2*(n-k)) * P k := by
  have h := Poset369778.Q_bound n
  rw [Fin.sum_univ_eq_sum_range (fun k => n^(2*(n-k))*P k)] at h
  exact_mod_cast h

end PosetModel

end

section

open OMA.S_oeis_a369778 PosetModel in
theorem OMA.solution : type_of% @OMA.S_oeis_a369778.main := by
  have hP0 : PReal 0 = 1 := by
    unfold PReal
    exact_mod_cast Poset369778.P_zero
  have hQ0 : (Q 0 : ℝ) = 1 := by exact_mod_cast Poset369778.Q_zero
  have hQl (n : ℕ) : PReal n ≤ (Q n : ℝ) := by
    unfold PReal
    exact_mod_cast Poset369778.P_le_Q n
  have h := PosetAsymptotics.ratio_tends_two PReal PReal_pos PReal_mono
    PReal_grows PReal_mixes (fun n => (Q n : ℝ)) (fun n => (A n : ℝ))
    hP0 hQ0 hQl realQBound realConv
  simpa only [exact_a, PosetLowWidth.exact_b] using h

end
