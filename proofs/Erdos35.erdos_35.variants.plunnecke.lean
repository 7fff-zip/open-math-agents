import FormalConjectures.ErdosProblems.«35»
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 35

Let `B ⊆ ℕ` be an additive basis of order `k`, with `0 ∈ B`.  Plünnecke's
Schnirelmann-density inequality gives `σ(A + B) ≥ σ(A) ^ (1 - 1 / k)`.
The finite argument uses Plünnecke's magnification inequality in the truncated
addition graph, with expansion factor `p ^ (-(k : ℝ)⁻¹)` for a block of density `p`.

The graph and prefix-block lemmas adapt the Apache 2.0 formalization by
Codex and GPT-5.6 Sol, mirrored in plby/lean-proofs at revision 8822f7ddef30.
This version replaces the polynomial gain there with the full exponent.
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos35.lean
https://www.apache.org/licenses/LICENSE-2.0

Mathematical sources:

* H. Plünnecke, *Eine zahlentheoretische Anwendung der Graphentheorie*,
  J. Reine Angew. Math. 243 (1970), 171–183.
* R. Jin, *Density Versions of Plünnecke Inequality—Epsilon-Delta Approach*,
  in CANT 2011 and 2012, Springer Proc. Math. Stat. 101 (2014), 99–113,
  especially Theorem 3 and Section 4.
* https://www.erdosproblems.com/35
-/

open scoped BigOperators Pointwise
open Finset Set Real

open scoped Classical

noncomputable section

namespace OMA.SchnirelmannExpansion

/-- The exact order-`k` additive-basis predicate used in Problem 35.  Pointwise
natural scalar multiplication is the `k`-fold sumset, with `0 • B = {0}`. -/
def bo (B : Set ℕ) (k : ℕ) : Prop :=
  k • B = Set.univ

/-- The number of elements of `A` in the closed natural interval `[a,b]`. -/
def ek (A : Set ℕ) (a b : ℕ) : ℕ :=
  #{x ∈ Icc a b | x ∈ A}

/-- The number of elements of `A` in `{1, ..., n}`. -/
def ej (A : Set ℕ) (n : ℕ) : ℕ :=
  #{x ∈ Ioc 0 n | x ∈ A}

lemma bp (A : Set ℕ) (n : ℕ) :
    ej A n = ek A 1 n := by
  have hinterval : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨hx0, hxn⟩
      exact ⟨Nat.succ_le_iff.2 hx0, hxn⟩
    · rintro ⟨hx1, hxn⟩
      exact ⟨Nat.succ_le_iff.1 hx1, hxn⟩
  simp only [ej, ek, hinterval]

lemma cs (A : Set ℕ) (n : ℕ) :
    schnirelmannDensity A * n ≤ ej A n := by
  exact schnirelmannDensity_mul_le_card_filter

lemma dy (A : Set ℕ) (n : ℕ) : ej A n ≤ n := by
  calc
    ej A n ≤ #(Ioc 0 n) := card_filter_le _ _
    _ = n := by simp

lemma cm (A : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    ek A a b ≤ b - a + 1 := by
  calc
    ek A a b ≤ #(Icc a b) := card_filter_le _ _
    _ = b - a + 1 := by
      rw [Nat.card_Icc]
      simpa [Nat.add_comm] using Nat.add_sub_assoc hab 1

/-- Truncated pointwise addition of two finite sets of naturals. -/
def eg (n : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A + B).filter (· ≤ n)

@[simp] lemma dq {n x : ℕ} {A B : Finset ℕ} :
    x ∈ eg n A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x ∧ x ≤ n := by
  simp only [eg, Finset.mem_filter, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab⟩, hxn⟩
    exact ⟨a, ha, b, hb, hab, hxn⟩
  · rintro ⟨a, ha, b, hb, hab, hxn⟩
    exact ⟨⟨a, ha, b, hb, hab⟩, hxn⟩

lemma dj (n : ℕ) (A B : Finset ℕ) :
    eg n A B = eg n B A := by
  simp [eg, add_comm]

@[simp] lemma cf (n : ℕ) (B : Finset ℕ) :
    eg n ∅ B = ∅ := by simp [eg]

@[simp] lemma cc (n : ℕ) (A : Finset ℕ) :
    eg n A ∅ = ∅ := by simp [eg]

lemma cl {n : ℕ} {A A' B : Finset ℕ} (h : A ⊆ A') :
    eg n A B ⊆ eg n A' B := by
  intro x hx
  rw [dq] at hx ⊢
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := hx
  exact ⟨a, h ha, b, hb, rfl, hab⟩

lemma cg {n : ℕ} {A B B' : Finset ℕ} (h : B ⊆ B') :
    eg n A B ⊆ eg n A B' := by
  simpa only [dj n A B, dj n A B'] using
    cl (n := n) (B := A) h

lemma ch (n : ℕ) (A A' B : Finset ℕ) :
    eg n (A ∪ A') B = eg n A B ∪ eg n A' B := by
  ext x
  simp only [dq, Finset.mem_union]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hxn⟩
    rcases ha with ha | ha
    · exact Or.inl ⟨a, ha, b, hb, hab, hxn⟩
    · exact Or.inr ⟨a, ha, b, hb, hab, hxn⟩
  · rintro (⟨a, ha, b, hb, hab, hxn⟩ | ⟨a, ha, b, hb, hab, hxn⟩)
    · exact ⟨a, Or.inl ha, b, hb, hab, hxn⟩
    · exact ⟨a, Or.inr ha, b, hb, hab, hxn⟩

lemma cd (n : ℕ) (A B B' : Finset ℕ) :
    eg n A (B ∪ B') = eg n A B ∪ eg n A B' := by
  simpa only [dj n A (B ∪ B'), dj n A B,
    dj n A B'] using ch n B B' A

/-- Iterated truncated addition.  `ec n A B j` is
`(A + j • B) ∩ [0,n]`. -/
def ec (n : ℕ) (A B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => A.filter (· ≤ n)
  | j + 1 => eg n (ec n A B j) B

@[simp] lemma dd (n : ℕ) (A B : Finset ℕ) :
    ec n A B 0 = A.filter (· ≤ n) := rfl

@[simp] lemma dc (n : ℕ) (A B : Finset ℕ) (j : ℕ) :
    ec n A B (j + 1) = eg n (ec n A B j) B := rfl

lemma bv (n : ℕ) (A B : Finset ℕ) (j : ℕ) :
    ec n A B j ⊆ range (n + 1) := by
  induction j with
  | zero => simp [subset_iff]
  | succ j ih =>
      intro x hx
      obtain ⟨a, ha, b, hb, hab, hxn⟩ := dq.1 hx
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hxn)

/- ## Finite relation counting

The finite commutative-graph argument is most conveniently expressed in
terms of images, inverse images, and degrees of bipartite relations. -/

section RelationCounting

variable {ι : Type*} [DecidableEq ι]

/-- Image of a finite set through a relation, restricted to a prescribed
finite codomain. -/
def ef (r : ι → ι → Prop) [DecidableRel r] (S T : Finset ι) : Finset ι :=
  T.filter fun y => ∃ x ∈ S, r x y

/-- Inverse image of a finite set through a relation, restricted to a
prescribed finite domain. -/
def dx (r : ι → ι → Prop) [DecidableRel r] (S T : Finset ι) : Finset ι :=
  S.filter fun x => ∃ y ∈ T, r x y

omit [DecidableEq ι] in
@[simp] lemma dp {r : ι → ι → Prop} [DecidableRel r] {S T : Finset ι} {y : ι} :
    y ∈ ef r S T ↔ y ∈ T ∧ ∃ x ∈ S, r x y := by
  classical
  simp [ef]

omit [DecidableEq ι] in
@[simp] lemma cv {r : ι → ι → Prop} [DecidableRel r]
    {S T : Finset ι} {x : ι} :
    x ∈ dx r S T ↔ x ∈ S ∧ ∃ y ∈ T, r x y := by
  classical
  simp [dx]

omit [DecidableEq ι] in
lemma ck {r : ι → ι → Prop} [DecidableRel r]
    {S S' T : Finset ι} (h : S ⊆ S') : ef r S T ⊆ ef r S' T := by
  classical
  intro y hy
  obtain ⟨hyT, x, hx, hxy⟩ := dp.1 hy
  exact dp.2 ⟨hyT, x, h hx, hxy⟩

omit [DecidableEq ι] in
lemma bs {r : ι → ι → Prop} [DecidableRel r]
    {S T T' : Finset ι} (h : T ⊆ T') : dx r S T ⊆ dx r S T' := by
  classical
  intro x hx
  obtain ⟨hxS, y, hy, hxy⟩ := cv.1 hx
  exact cv.2 ⟨hxS, y, h hy, hxy⟩

omit [DecidableEq ι] in
/-- The layer-cake identity for a bounded natural-valued function on a
finset: the sum of its values is the sum of the cardinalities of its strict
superlevel sets. -/
lemma bg (S : Finset ι) (d : ι → ℕ) (M : ℕ)
    (hd : ∀ x ∈ S, d x ≤ M) :
    (∑ j ∈ range M, #{x ∈ S | j < d x}) = ∑ x ∈ S, d x := by
  classical
  change (∑ j ∈ range M, #(S.bipartiteAbove (fun j x => j < d x) j)) = _
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_congr rfl
  intro x hx
  have hfilter :
      (range M).bipartiteBelow (fun j x => j < d x) x = range (d x) := by
    ext j
    simp only [bipartiteBelow, mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.trans_le (hd x hx), h⟩
  rw [hfilter, card_range]

omit [DecidableEq ι] in
/-- The level-two counting lemma in Petridis's weighted-separator proof.
The two expansion assumptions come from minimality of a middle-layer
separator.  The two degree assumptions are the numerical consequences of
the upward and downward commuting-square matchings. -/
lemma bk
    (U₀ U₁ U₂ : Finset ι) (r₀₁ r₁₂ : ι → ι → Prop)
    [DecidableRel r₀₁] [DecidableRel r₁₂] (C : ℝ) (hC : 0 < C)
    (hforward : ∀ S ⊆ U₁, C * (#S : ℝ) ≤ #(ef r₁₂ S U₂))
    (hbackward : ∀ S ⊆ U₁, (#S : ℝ) ≤ C * #(dx r₀₁ U₀ S))
    (hdown : ∀ u ∈ U₁, ∀ v ∈ U₂, r₁₂ u v →
      #(U₀.bipartiteBelow r₀₁ u) ≤ #(U₁.bipartiteBelow r₁₂ v))
    (hup : ∀ v ∈ U₀, ∀ u ∈ U₁, r₀₁ v u →
      #(U₂.bipartiteAbove r₁₂ u) ≤ #(U₁.bipartiteAbove r₀₁ v))
    (hU₀ : ∀ v ∈ U₀, (U₁.bipartiteAbove r₀₁ v).Nonempty)
    (hU₁ : ∀ u ∈ U₁, (U₂.bipartiteAbove r₁₂ u).Nonempty) :
    C * (#U₀ : ℝ) = #U₁ := by
  classical
  let M := #U₀ + #U₁ + #U₂ + 1
  let din₁ : ι → ℕ := fun u => #(U₀.bipartiteBelow r₀₁ u)
  let din₂ : ι → ℕ := fun v => #(U₁.bipartiteBelow r₁₂ v)
  let dout₀ : ι → ℕ := fun v => #(U₁.bipartiteAbove r₀₁ v)
  let dout₁ : ι → ℕ := fun u => #(U₂.bipartiteAbove r₁₂ u)
  have hM0 : ∀ v ∈ U₀, dout₀ v ≤ M := by
    intro v hv
    calc
      dout₀ v ≤ #U₁ := Finset.card_le_card (filter_subset _ _)
      _ ≤ #U₀ + #U₁ := Nat.le_add_left _ _
      _ ≤ M := by
        dsimp [M]
        simp [Nat.add_assoc]
  have hM1out : ∀ u ∈ U₁, dout₁ u ≤ M := by
    intro u hu
    calc
      dout₁ u ≤ #U₂ := Finset.card_le_card (filter_subset _ _)
      _ ≤ #U₀ + #U₁ + #U₂ := Nat.le_add_left _ _
      _ ≤ M := by exact Nat.le_add_right _ 1
  have hM1in : ∀ u ∈ U₁, din₁ u ≤ M := by
    intro u hu
    calc
      din₁ u ≤ #U₀ := Finset.card_le_card (filter_subset _ _)
      _ ≤ M := by
        dsimp [M]
        simp [Nat.add_assoc]
  have hM2 : ∀ v ∈ U₂, din₂ v ≤ M := by
    intro v hv
    calc
      din₂ v ≤ #U₁ := Finset.card_le_card (filter_subset _ _)
      _ ≤ #U₀ + #U₁ := Nat.le_add_left _ _
      _ ≤ M := by
        dsimp [M]
        simp [Nat.add_assoc]
  have hforward_threshold : ∀ j < M,
      C * (#{u ∈ U₁ | j < din₁ u} : ℝ) ≤ #{v ∈ U₂ | j < din₂ v} := by
    intro j hj
    let S := U₁.filter fun u => j < din₁ u
    let T := U₂.filter fun v => j < din₂ v
    have himage : ef r₁₂ S U₂ ⊆ T := by
      intro v hv
      obtain ⟨hvU₂, u, huS, huv⟩ := dp.1 hv
      have hu := mem_filter.1 huS
      exact mem_filter.2 ⟨hvU₂, hu.2.trans_le (hdown u hu.1 v hvU₂ huv)⟩
    exact (hforward S (filter_subset _ _)).trans
      (by exact_mod_cast Finset.card_le_card himage)
  have hbackward_threshold : ∀ j < M,
      (#{u ∈ U₁ | j < dout₁ u} : ℝ) ≤
        C * #{v ∈ U₀ | j < dout₀ v} := by
    intro j hj
    let S := U₁.filter fun u => j < dout₁ u
    let T := U₀.filter fun v => j < dout₀ v
    have hpreimage : dx r₀₁ U₀ S ⊆ T := by
      intro v hv
      obtain ⟨hvU₀, u, huS, hvu⟩ := cv.1 hv
      have hu := mem_filter.1 huS
      exact mem_filter.2 ⟨hvU₀, hu.2.trans_le (hup v hvU₀ u hu.1 hvu)⟩
    calc
      (#S : ℝ) ≤ C * #(dx r₀₁ U₀ S) :=
        hbackward S (filter_subset _ _)
      _ ≤ C * #T := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card hpreimage) hC.le
  have hedge_forward :
      C * (∑ u ∈ U₁, (din₁ u : ℝ)) ≤ ∑ v ∈ U₂, (din₂ v : ℝ) := by
    have hsum₁ :
        (∑ j ∈ range M, (#{u ∈ U₁ | j < din₁ u} : ℝ)) =
          ∑ u ∈ U₁, (din₁ u : ℝ) := by
      exact_mod_cast bg U₁ din₁ M hM1in
    have hsum₂ :
        (∑ j ∈ range M, (#{v ∈ U₂ | j < din₂ v} : ℝ)) =
          ∑ v ∈ U₂, (din₂ v : ℝ) := by
      exact_mod_cast bg U₂ din₂ M hM2
    rw [← hsum₁, ← hsum₂, mul_sum]
    exact sum_le_sum fun j hj => hforward_threshold j (mem_range.1 hj)
  have hedge_backward :
      (∑ u ∈ U₁, (dout₁ u : ℝ)) ≤ C * ∑ v ∈ U₀, (dout₀ v : ℝ) := by
    have hsum₁ :
        (∑ j ∈ range M, (#{u ∈ U₁ | j < dout₁ u} : ℝ)) =
          ∑ u ∈ U₁, (dout₁ u : ℝ) := by
      exact_mod_cast bg U₁ dout₁ M hM1out
    have hsum₀ :
        (∑ j ∈ range M, (#{v ∈ U₀ | j < dout₀ v} : ℝ)) =
          ∑ v ∈ U₀, (dout₀ v : ℝ) := by
      exact_mod_cast bg U₀ dout₀ M hM0
    rw [← hsum₁, ← hsum₀, mul_sum]
    exact sum_le_sum fun j hj => hbackward_threshold j (mem_range.1 hj)
  have hedges₀₁ : (∑ u ∈ U₁, (din₁ u : ℝ)) = ∑ v ∈ U₀, (dout₀ v : ℝ) := by
    exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U₀) (t := U₁) (r := r₀₁)).symm
  have hedges₁₂ : (∑ v ∈ U₂, (din₂ v : ℝ)) = ∑ u ∈ U₁, (dout₁ u : ℝ) := by
    exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U₁) (t := U₂) (r := r₁₂)).symm
  have hedge_eq : (∑ u ∈ U₁, (dout₁ u : ℝ)) =
      C * ∑ v ∈ U₀, (dout₀ v : ℝ) := by
    apply le_antisymm hedge_backward
    calc
      C * ∑ v ∈ U₀, (dout₀ v : ℝ) = C * ∑ u ∈ U₁, (din₁ u : ℝ) := by rw [hedges₀₁]
      _ ≤ ∑ v ∈ U₂, (din₂ v : ℝ) := hedge_forward
      _ = ∑ u ∈ U₁, (dout₁ u : ℝ) := hedges₁₂
  let S₀ := U₁.filter fun u => 0 < dout₁ u
  let T₀ := U₀.filter fun v => 0 < dout₀ v
  have hS₀ : S₀ = U₁ := filter_eq_self.2 fun u hu => (hU₁ u hu).card_pos
  have hT₀ : T₀ = U₀ := filter_eq_self.2 fun v hv => (hU₀ v hv).card_pos
  have hzero : (#S₀ : ℝ) ≤ C * #T₀ := hbackward_threshold 0 (by simp [M])
  have hrest :
      (∑ j ∈ (range M).erase 0, (#{u ∈ U₁ | j < dout₁ u} : ℝ)) ≤
        C * ∑ j ∈ (range M).erase 0, (#{v ∈ U₀ | j < dout₀ v} : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun j hj =>
      hbackward_threshold j (mem_range.1 (mem_of_mem_erase hj))
  have hsumU₁ :
      (∑ j ∈ range M, (#{u ∈ U₁ | j < dout₁ u} : ℝ)) =
        ∑ u ∈ U₁, dout₁ u := by
    exact_mod_cast bg U₁ dout₁ M hM1out
  have hsumU₀ :
      (∑ j ∈ range M, (#{v ∈ U₀ | j < dout₀ v} : ℝ)) =
        ∑ v ∈ U₀, dout₀ v := by
    exact_mod_cast bg U₀ dout₀ M hM0
  have hzero_eq : (#S₀ : ℝ) = C * #T₀ := by
    have h0M : 0 ∈ range M := by simp [M]
    rw [← insert_erase h0M, sum_insert (by simp)] at hsumU₁ hsumU₀
    push_cast at hsumU₁ hsumU₀
    have hraw : (#{u ∈ U₁ | 0 < dout₁ u} : ℝ) =
        C * #{v ∈ U₀ | 0 < dout₀ v} := by
      nlinarith
    simpa only [S₀, T₀] using hraw
  rw [hS₀, hT₀] at hzero_eq
  exact hzero_eq.symm

end RelationCounting

/- ## Truncated addition paths and separators -/

/-- A single edge in the addition graph, with the endpoint retained by the
cutoff. -/
def eh (n : ℕ) (B : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ b ∈ B, x + b = y ∧ y ≤ n

@[simp] lemma dt {n : ℕ} {B : Finset ℕ} {x y : ℕ} :
    eh n B x y ↔ ∃ b ∈ B, x + b = y ∧ y ≤ n := Iff.rfl

/-- A length-`h` path in the truncated addition graph generated from `X`.
The function is intentionally defined on all naturals; only its first
`h + 1` values are constrained.  This makes path splicing arithmetically
transparent. -/
def ds (n h : ℕ) (X B : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  p 0 ∈ X ∧
    (∀ i ≤ h, p i ≤ n) ∧
    ∀ i < h, eh n B (p i) (p (i + 1))

/-- Membership in an iterated truncated sumset is equivalent to being the
endpoint of a path in the truncated addition graph. -/
lemma au {n i x : ℕ} {X B : Finset ℕ} :
    x ∈ ec n X B i ↔
      ∃ p : ℕ → ℕ, ds n i X B p ∧ p i = x := by
  induction i generalizing x with
  | zero =>
      constructor
      · intro hx
        obtain ⟨hxX, hxn⟩ := mem_filter.1 hx
        exact ⟨fun _ => x, ⟨hxX, (by intro j hj; simpa using hxn),
          (by intro j hj; omega)⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact mem_filter.2 ⟨hp.1, hp.2.1 0 (by omega)⟩
  | succ i ih =>
      rw [dc, dq]
      constructor
      · rintro ⟨y, hy, b, hb, hybx, hxn⟩
        obtain ⟨p, hp, hpi⟩ := ih.1 hy
        let q : ℕ → ℕ := fun t => if t ≤ i then p t else x
        refine ⟨q, ?_, by simp [q]⟩
        refine ⟨by simpa [q] using hp.1, ?_, ?_⟩
        · intro t ht
          by_cases hti : t ≤ i
          · simpa [q, hti] using hp.2.1 t hti
          · simp [q, hti, hxn]
        · intro t ht
          by_cases hti : t < i
          · have hti' : t ≤ i := hti.le
            have hsucc : t + 1 ≤ i := by omega
            simpa [q, hti', hsucc] using hp.2.2 t hti
          · have htiEq : t = i := by omega
            subst t
            simpa [q, hpi] using (show eh n B y x from
              ⟨b, hb, hybx, hxn⟩)
      · rintro ⟨p, hp, hplast⟩
        have hp' : ds n i X B p :=
          ⟨hp.1, (fun t ht => hp.2.1 t (by omega)),
            fun t ht => hp.2.2 t (by omega)⟩
        have hprev : p i ∈ ec n X B i := ih.2 ⟨p, hp', rfl⟩
        obtain ⟨b, hb, hib, hxn⟩ := hp.2.2 i (by omega)
        exact ⟨p i, hprev, b, hb, hib.trans hplast, hplast ▸ hxn⟩

/-- A finite set of level-tagged vertices separates the bottom from level
`h` when it meets every truncated path. -/
def dr (n h : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p, ds n h X B p → ∃ i ≤ h, (i, p i) ∈ S

/-- The vertices of a tagged set lying in one prescribed level. -/
def ee (n : ℕ) (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun x => (i, x) ∈ S

/-- Tag all vertices of a finite set with a prescribed level. -/
def ei (i : ℕ) (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  T.map ⟨fun x => (i, x), fun _ _ h => Prod.mk.inj h |>.2⟩

@[simp] lemma dn {n i : ℕ} {S : Finset (ℕ × ℕ)} {x : ℕ} :
    x ∈ ee n S i ↔ x ≤ n ∧ (i, x) ∈ S := by
  simp [ee]

@[simp] lemma dw {i : ℕ} {T : Finset ℕ} {q : ℕ × ℕ} :
    q ∈ ei i T ↔ ∃ x ∈ T, (i, x) = q := by
  simp only [ei, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

@[simp] lemma cr {i x : ℕ} {T : Finset ℕ} :
    (i, x) ∈ ei i T ↔ x ∈ T := by
  constructor
  · intro h
    obtain ⟨y, hy, heq⟩ := dw.1 h
    have hyx : y = x := congrArg Prod.snd heq
    simpa [hyx] using hy
  · exact fun h => dw.2 ⟨x, h, rfl⟩

lemma ci {i : ℕ} {T : Finset ℕ} {S : Finset (ℕ × ℕ)} :
    ei i T ⊆ S ↔ ∀ x ∈ T, (i, x) ∈ S := by
  constructor
  · intro h x hx
    exact h (cr.2 hx)
  · rintro h q hq
    obtain ⟨x, hx, rfl⟩ := dw.1 hq
    exact h x hx

/-- Splicing a prefix and suffix across a commuting square produces another
valid path.  Hence a separator avoided by the prefix and suffix must contain
the square's middle vertex. -/
lemma cn {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hj₀ : 0 < j) (hsep : dr n h X B S)
    {p₀ p₂ : ℕ → ℕ} (hp₀ : ds n h X B p₀)
    (hp₂ : ds n h X B p₂)
    {x x' v : ℕ} (hp₀x : p₀ (j - 1) = x) (hp₂v : p₂ (j + 1) = v)
    (hprefix : ∀ i < j, (i, p₀ i) ∉ S)
    (hsuffix : ∀ i, j < i → i ≤ h → (i, p₂ i) ∉ S)
    (hxx' : eh n B x x') (hx'v : eh n B x' v) :
    (j, x') ∈ S := by
  obtain ⟨b₀, hb₀, hxb₀, hx'n⟩ := hxx'
  have hxx' : eh n B x x' := ⟨b₀, hb₀, hxb₀, hx'n⟩
  let p : ℕ → ℕ := fun i => if i < j then p₀ i else if i = j then x' else p₂ i
  have hp : ds n h X B p := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [p, if_pos hj₀] using hp₀.1
    · intro i hi
      by_cases hij : i < j
      · simpa [p, hij] using hp₀.2.1 i hi
      by_cases hij' : i = j
      · subst i
        simpa [p] using hx'n
      · have hji : j < i := by omega
        simpa [p, hij, hij'] using hp₂.2.1 i hi
    · intro i hi
      by_cases hsucc : i + 1 < j
      · have hi' : i < j := by omega
        simpa [p, hi', hsucc, show i + 1 ≠ j by omega] using hp₀.2.2 i hi
      by_cases heq : i + 1 = j
      · have hi' : i < j := by omega
        have hip : p i = x := by
          simp only [p, if_pos hi']
          simpa [show i = j - 1 by omega] using hp₀x
        have his : p (i + 1) = x' := by simp [p, heq]
        simpa [hip, his] using hxx'
      by_cases hij : i = j
      · have hi_not : ¬i < j := by omega
        have hip : p i = x' := by simp [p, hij]
        have his : p (i + 1) = v := by simp [p, hp₂v, hij]
        simpa [hip, his] using hx'v
      · have hji : j < i := by omega
        have hi_not : ¬i < j := by omega
        have his_not : ¬i + 1 < j := by omega
        have his_ne : i + 1 ≠ j := by omega
        simpa [p, hi_not, hij, his_not, his_ne] using hp₂.2.2 i hi
  obtain ⟨i, hi, hiS⟩ := hsep p hp
  by_cases hij : i < j
  · exact False.elim (hprefix i hij (by simpa [p, hij] using hiS))
  by_cases hji : j < i
  · have hi_not : ¬i < j := by omega
    have hi_ne : i ≠ j := by omega
    exact False.elim (hsuffix i hji hi (by simpa [p, hi_not, hi_ne] using hiS))
  · have hij' : i = j := by omega
    subst i
    simpa [p] using hiS

/-- Vertices which occur at level `i` on a full path avoiding the cut up to
and including level `i`. -/
def ea (n h : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun x =>
    ∃ p, ds n h X B p ∧ p i = x ∧ ∀ t ≤ i, (t, p t) ∉ S

/-- Vertices which occur at level `i` on a full path avoiding the cut from
level `i` through the top. -/
def eb (n h : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun x =>
    ∃ p, ds n h X B p ∧ p i = x ∧
      ∀ t, i ≤ t → t ≤ h → (t, p t) ∉ S

@[simp] lemma dg {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {i x : ℕ} :
    x ∈ ea n h X B S i ↔
      x ≤ n ∧ ∃ p, ds n h X B p ∧ p i = x ∧
        ∀ t ≤ i, (t, p t) ∉ S := by
  simp [ea]

@[simp] lemma dh {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {i x : ℕ} :
    x ∈ eb n h X B S i ↔
      x ≤ n ∧ ∃ p, ds n h X B p ∧ p i = x ∧
        ∀ t, i ≤ t → t ≤ h → (t, p t) ∉ S := by
  simp [eb]

/-- Inclusion-minimality of a separator makes every one of its vertices
essential: after deleting that vertex there is a path which meets the old
separator exactly there. -/
lemma ab
    {n h j u : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hsep : dr n h X B S)
    (hnot : ¬dr n h X B (S.erase (j, u))) :
    ∃ p, ds n h X B p ∧ p j = u ∧
      ∀ i ≤ h, i ≠ j → (i, p i) ∉ S := by
  rw [dr] at hnot
  push Not at hnot
  obtain ⟨p, hp, havoid⟩ := hnot
  obtain ⟨i, hi, hiS⟩ := hsep p hp
  have hiEq : (i, p i) = (j, u) := by
    by_contra hne
    exact havoid i hi (mem_erase.2 ⟨hne, hiS⟩)
  have hij : i = j := congrArg Prod.fst hiEq
  have hpu : p i = u := congrArg Prod.snd hiEq
  refine ⟨p, hp, ?_, ?_⟩
  · simpa [← hij] using hpu
  · intro t ht htj htS
    apply havoid t ht
    exact mem_erase.2 ⟨by
      intro heq
      exact htj (congrArg Prod.fst heq), htS⟩

/-- The middle layer, reachable predecessor channel, and co-reachable
successor channel associated to an interior cut layer. -/
def cx (n j : ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  ee n S j

def da (n h j : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  dx (eh n B) (ea n h X B S (j - 1)) (cx n j S)

def db (n h j : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  ef (eh n B) (cx n j S) (eb n h X B S (j + 1))

/-- Replace part of an interior separator layer by its forward image in the
co-reachable successor channel. -/
def cj (n h j : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ))
    (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S \ ei j Q) ∪
    ei (j + 1) (ef (eh n B) Q (db n h j X B S))

/-- Replace part of an interior separator layer by its inverse image in the
reachable predecessor channel. -/
def ce (n h j : ℕ) (X B : Finset ℕ) (S : Finset (ℕ × ℕ))
    (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S \ ei j Q) ∪
    ei (j - 1) (dx (eh n B) (da n h j X B S) Q)

lemma ap
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hjh : j < h) (hsep : dr n h X B S)
    {Q : Finset ℕ} (hQ : Q ⊆ cx n j S) :
    dr n h X B (cj n h j X B S Q) := by
  intro p hp
  by_contra hhit
  push Not at hhit
  obtain ⟨i, hi, hiS⟩ := hsep p hp
  have hij : i = j := by
    by_contra hij
    have hnotlayer : (i, p i) ∉ ei j Q := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := dw.1 hmem
      exact hij (congrArg Prod.fst heq).symm
    exact hhit i hi (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨hiS, hnotlayer⟩)
  subst i
  have hpjQ : p j ∈ Q := by
    by_contra hpjQ
    exact hhit j hi (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨hiS, fun h => hpjQ (cr.1 h)⟩)
  have hstep : eh n B (p j) (p (j + 1)) := hp.2.2 j hjh
  have hsuccSuffix : p (j + 1) ∈ eb n h X B S (j + 1) := by
    refine dh.2 ⟨hp.2.1 (j + 1) (by omega), p, hp, rfl, ?_⟩
    intro t ht hth htS
    have htj : t ≠ j := by omega
    have hnotlayer : (t, p t) ∉ ei j Q := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := dw.1 hmem
      exact htj (congrArg Prod.fst heq).symm
    exact hhit t hth (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨htS, hnotlayer⟩)
  have hsuccUpper : p (j + 1) ∈ db n h j X B S := by
    rw [db]
    exact dp.2 ⟨hsuccSuffix, p j, hQ hpjQ, hstep⟩
  have hsuccImage : p (j + 1) ∈
      ef (eh n B) Q (db n h j X B S) :=
    dp.2 ⟨hsuccUpper, p j, hpjQ, hstep⟩
  exact hhit (j + 1) (by omega) (by
    apply Finset.mem_union_right
    exact cr.2 hsuccImage)

lemma al
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hj₀ : 0 < j) (hsep : dr n h X B S)
    {Q : Finset ℕ} (hQ : Q ⊆ cx n j S) :
    dr n h X B (ce n h j X B S Q) := by
  intro p hp
  by_contra hhit
  push Not at hhit
  obtain ⟨i, hi, hiS⟩ := hsep p hp
  have hij : i = j := by
    by_contra hij
    have hnotlayer : (i, p i) ∉ ei j Q := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := dw.1 hmem
      exact hij (congrArg Prod.fst heq).symm
    exact hhit i hi (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨hiS, hnotlayer⟩)
  subst i
  have hpjQ : p j ∈ Q := by
    by_contra hpjQ
    exact hhit j hi (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨hiS, fun h => hpjQ (cr.1 h)⟩)
  have hpredPrefix : p (j - 1) ∈ ea n h X B S (j - 1) := by
    refine dg.2 ⟨hp.2.1 (j - 1) (by omega), p, hp, rfl, ?_⟩
    intro t ht htS
    have htj : t ≠ j := by omega
    have hnotlayer : (t, p t) ∉ ei j Q := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := dw.1 hmem
      exact htj (congrArg Prod.fst heq).symm
    exact hhit t (ht.trans (by omega)) (by
      apply Finset.mem_union_left
      exact mem_sdiff.2 ⟨htS, hnotlayer⟩)
  have hstep : eh n B (p (j - 1)) (p j) := by
    simpa [show j - 1 + 1 = j by omega] using hp.2.2 (j - 1) (by omega)
  have hpredLower : p (j - 1) ∈ da n h j X B S := by
    rw [da]
    exact cv.2 ⟨hpredPrefix, p j, hQ hpjQ, hstep⟩
  have hpredImage : p (j - 1) ∈
      dx (eh n B) (da n h j X B S) Q :=
    cv.2 ⟨hpredLower, p j, hpjQ, hstep⟩
  exact hhit (j - 1) (by omega) (by
    apply Finset.mem_union_right
    exact cr.2 hpredImage)

/- ### Weighted separators -/

/-- All possible tagged vertices of a height-`h`, cutoff-`n` graph. -/
def dz (n h : ℕ) : Finset (ℕ × ℕ) :=
  (range (h + 1)).product (range (n + 1))

/-- Integer-power version of Petridis's separator weight.  Multiplying the
usual level-`i` weight `C⁻ⁱ` by `Cʰ` gives `C^(h-i)`, avoiding negative
real powers. -/
def cy (C : ℝ) (h : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ q ∈ S, C ^ (h - q.1)

/-- A secondary natural-valued rank used to choose, among minimum-weight
separators, one with no interior vertices. -/
def di (S : Finset (ℕ × ℕ)) : ℕ :=
  ∑ q ∈ S, q.1

@[simp] lemma dl (i : ℕ) (T : Finset ℕ) : #(ei i T) = #T := by
  simp [ei]

lemma bu {C : ℝ} (hC : 0 ≤ C) (h : ℕ) (S : Finset (ℕ × ℕ)) :
    0 ≤ cy C h S := by
  exact Finset.sum_nonneg fun _ _ => pow_nonneg hC _

@[simp] lemma bm (C : ℝ) (h i : ℕ) (T : Finset ℕ) :
    cy C h (ei i T) = (#T : ℝ) * C ^ (h - i) := by
  rw [cy, ei, sum_map]
  change (∑ _x ∈ T, C ^ (h - i)) = (#T : ℝ) * C ^ (h - i)
  simp

@[simp] lemma bx (i : ℕ) (T : Finset ℕ) :
    di (ei i T) = #T * i := by
  rw [di, ei, sum_map]
  change (∑ _x ∈ T, i) = #T * i
  simp [mul_comm]

lemma cb {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (A D : Finset α) :
    ∑ x ∈ A ∪ D, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ D, f x := by
  have hun : A ∪ D = A ∪ (D \ A) := by
    exact (union_sdiff_self_eq_union (s := A) (t := D)).symm
  have hdis : Disjoint A (D \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxD
    exact (mem_sdiff.1 hxD).2 hxA
  rw [hun, sum_union hdis]
  exact add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
      (s := D \ A) (t := D) sdiff_subset (fun _ _ _ => hf _)) _

lemma bj {C : ℝ} (hC : 0 ≤ C) (h : ℕ)
    (A D : Finset (ℕ × ℕ)) :
    cy C h (A ∪ D) ≤ cy C h A + cy C h D := by
  exact cb (fun q => C ^ (h - q.1)) (fun _ => pow_nonneg hC _) A D

lemma bt (A D : Finset (ℕ × ℕ)) :
    di (A ∪ D) ≤ di A + di D := by
  exact_mod_cast cb (fun q => (q.1 : ℝ))
    (fun _ => Nat.cast_nonneg _) A D

lemma bf {C : ℝ} (h : ℕ)
    {A S : Finset (ℕ × ℕ)} (hAS : A ⊆ S) :
    cy C h (S \ A) + cy C h A = cy C h S := by
  exact Finset.sum_sdiff hAS

lemma bl {A S : Finset (ℕ × ℕ)} (hAS : A ⊆ S) :
    di (S \ A) + di A = di S := by
  exact Finset.sum_sdiff hAS

lemma ae {C : ℝ} (hC : 0 ≤ C) (h : ℕ)
    {A S D : Finset (ℕ × ℕ)} (hAS : A ⊆ S) :
    cy C h ((S \ A) ∪ D) + cy C h A ≤
      cy C h S + cy C h D := by
  have hu := bj hC h (S \ A) D
  have hs := bf (C := C) h hAS
  linarith

lemma ak {A S D : Finset (ℕ × ℕ)} (hAS : A ⊆ S) :
    di ((S \ A) ∪ D) + di A ≤
      di S + di D := by
  have hu := bt (S \ A) D
  have hs := bl hAS
  omega

lemma aq
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hjh : j < h) (hS : S ⊆ dz n h)
    {Q : Finset ℕ} :
    cj n h j X B S Q ⊆ dz n h := by
  intro q hq
  rcases mem_union.1 hq with hq | hq
  · exact hS (mem_sdiff.1 hq).1
  · obtain ⟨x, hx, rfl⟩ := dw.1 hq
    obtain ⟨hxUpper, y, hyQ, hyx⟩ := dp.1 hx
    obtain ⟨_, _, _, hxn⟩ := hyx
    simp [dz, hjh, hxn]

lemma am
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hjh : j ≤ h) (hS : S ⊆ dz n h)
    {Q : Finset ℕ} :
    ce n h j X B S Q ⊆ dz n h := by
  intro q hq
  rcases mem_union.1 hq with hq | hq
  · exact hS (mem_sdiff.1 hq).1
  · obtain ⟨x, hx, rfl⟩ := dw.1 hq
    obtain ⟨hxLower, y, hyQ, hxy⟩ := cv.1 hx
    obtain ⟨hxPrefix, z, hz, hxz⟩ := cv.1 hxLower
    have hxn : x ≤ n := by
      exact (dg (n := n) (h := h) (X := X) (B := B)
        (S := S) (i := j - 1) (x := x)).1 hxPrefix |>.1
    simp [dz, hxn]
    omega

lemma aw
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hj₀ : 0 < j) (hsep : dr n h X B S)
    {u v : ℕ} (hv : v ∈ db n h j X B S)
    (huv : eh n B u v) :
    #((da n h j X B S).bipartiteBelow (eh n B) u) ≤
      #((cx n j S).bipartiteBelow (eh n B) v) := by
  obtain ⟨b, hbB, hub, hvn⟩ := huv
  let f : ℕ → ℕ := fun x => x + b
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hxLower, hxu⟩ := (mem_bipartiteBelow (eh n B)).1 hx
    obtain ⟨hxPrefix, _, _, _⟩ := cv.1 hxLower
    obtain ⟨hxn, p₀, hp₀, hp₀x, hp₀avoid⟩ := dg.1 hxPrefix
    obtain ⟨hvSuffix, _, _, _⟩ := dp.1 hv
    obtain ⟨_, p₂, hp₂, hp₂v, hp₂avoid⟩ := dh.1 hvSuffix
    obtain ⟨c, hcB, hxc, hun⟩ := hxu
    have hfxv : f x + c = v := by
      dsimp [f]
      omega
    have hfxn : f x ≤ n := by omega
    have hxff : eh n B x (f x) := ⟨b, hbB, rfl, hfxn⟩
    have hfxvEdge : eh n B (f x) v := ⟨c, hcB, hfxv, hvn⟩
    have hfxS : (j, f x) ∈ S := cn hj₀ hsep hp₀ hp₂
      hp₀x hp₂v (fun i hi => hp₀avoid i (by omega))
      (fun i hji hih => hp₂avoid i (by omega) hih) hxff hfxvEdge
    exact (mem_bipartiteBelow (eh n B)).2
      ⟨dn.2 ⟨hfxn, hfxS⟩, hfxvEdge⟩
  · intro x₁ hx₁ x₂ hx₂ hfx
    exact Nat.add_right_cancel hfx

lemma az
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hj₀ : 0 < j) (hsep : dr n h X B S)
    {v u : ℕ} (hv : v ∈ da n h j X B S)
    (hvu : eh n B v u) :
    #((db n h j X B S).bipartiteAbove (eh n B) u) ≤
      #((cx n j S).bipartiteAbove (eh n B) v) := by
  obtain ⟨c, hcB, hvc, hun⟩ := hvu
  let f : ℕ → ℕ := fun w => v + (w - u)
  apply card_le_card_of_injOn f
  · intro w hw
    obtain ⟨hwUpper, huw⟩ := (mem_bipartiteAbove (eh n B)).1 hw
    obtain ⟨hvPrefix, _, _, _⟩ := cv.1 hv
    obtain ⟨_, p₀, hp₀, hp₀v, hp₀avoid⟩ := dg.1 hvPrefix
    obtain ⟨hwSuffix, _, _, _⟩ := dp.1 hwUpper
    obtain ⟨_, p₂, hp₂, hp₂w, hp₂avoid⟩ := dh.1 hwSuffix
    obtain ⟨b, hbB, hub, hwn⟩ := huw
    have huble : u ≤ w := by omega
    have hwsub : w - u = b := by omega
    have hfv : eh n B v (f w) := by
      refine ⟨b, hbB, ?_, ?_⟩
      · simp [f, hwsub]
      · dsimp [f]
        omega
    have hfwn : f w ≤ n := by
      dsimp [f]
      omega
    have hfww : eh n B (f w) w := by
      refine ⟨c, hcB, ?_, hwn⟩
      dsimp [f]
      omega
    have hfwS : (j, f w) ∈ S := cn hj₀ hsep hp₀ hp₂
      hp₀v hp₂w (fun i hi => hp₀avoid i (by omega))
      (fun i hji hih => hp₂avoid i (by omega) hih) hfv hfww
    exact (mem_bipartiteAbove (eh n B)).2
      ⟨dn.2 ⟨hfwn, hfwS⟩, hfv⟩
  · intro w₁ hw₁ w₂ hw₂ hfw
    obtain ⟨_, hw₁edge⟩ := (mem_bipartiteAbove (eh n B)).1 hw₁
    obtain ⟨_, hw₂edge⟩ := (mem_bipartiteAbove (eh n B)).1 hw₂
    obtain ⟨b₁, hb₁, hub₁, _⟩ := hw₁edge
    obtain ⟨b₂, hb₂, hub₂, _⟩ := hw₂edge
    have hw₁le : u ≤ w₁ := by omega
    have hw₂le : u ≤ w₂ := by omega
    dsimp [f] at hfw
    have hsub : w₁ - u = w₂ - u := Nat.add_left_cancel hfw
    omega

lemma ah
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {v : ℕ} (hv : v ∈ da n h j X B S) :
    ((cx n j S).bipartiteAbove (eh n B) v).Nonempty := by
  obtain ⟨_, u, hu, hvu⟩ := cv.1 hv
  exact ⟨u, (mem_bipartiteAbove (eh n B)).2 ⟨hu, hvu⟩⟩

lemma ai
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hjh : j < h) (hsep : dr n h X B S)
    (herase : ∀ u ∈ cx n j S,
      ¬dr n h X B (S.erase (j, u)))
    {u : ℕ} (hu : u ∈ cx n j S) :
    ((db n h j X B S).bipartiteAbove (eh n B) u).Nonempty := by
  have hju : (j, u) ∈ S := (dn.1 hu).2
  obtain ⟨p, hp, hpju, havoid⟩ :=
    ab hsep (herase u hu)
  have hstep : eh n B u (p (j + 1)) := by
    simpa [hpju] using hp.2.2 j hjh
  have hsucc : p (j + 1) ∈ eb n h X B S (j + 1) := by
    refine dh.2 ⟨hp.2.1 (j + 1) (by omega), p, hp, rfl, ?_⟩
    intro t ht hth
    exact havoid t hth (by omega)
  have hupper : p (j + 1) ∈ db n h j X B S := by
    rw [db]
    exact dp.2 ⟨hsucc, u, hu, hstep⟩
  exact ⟨p (j + 1), (mem_bipartiteAbove (eh n B)).2 ⟨hupper, hstep⟩⟩

lemma af
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {C : ℝ} (hC : 0 < C) (hjh : j < h) (hS : S ⊆ dz n h)
    (hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T)
    (hsep : dr n h X B S) :
    ∀ Q ⊆ cx n j S,
      C * (#Q : ℝ) ≤
        #(ef (eh n B) Q (db n h j X B S)) := by
  intro Q hQ
  let I := ef (eh n B) Q (db n h j X B S)
  let T := cj n h j X B S Q
  have hA : ei j Q ⊆ S := ci.2 fun x hx =>
    (dn.1 (hQ hx)).2
  have hTgrid : T ⊆ dz n h := aq hjh hS
  have hTsep : dr n h X B T := ap hjh hsep hQ
  have hbal := ae hC.le h
    (A := ei j Q) (S := S) (D := ei (j + 1) I) hA
  have hminT := hmin T hTgrid hTsep
  have hminT' : cy C h S ≤
      cy C h ((S \ ei j Q) ∪ ei (j + 1) I) := by
    simpa [T, cj] using hminT
  have hw : cy C h (ei j Q) ≤
      cy C h (ei (j + 1) I) := by
    linarith
  rw [bm, bm] at hw
  have hexp : h - j = (h - (j + 1)) + 1 := by omega
  rw [hexp, pow_succ] at hw
  have hp : 0 < C ^ (h - (j + 1)) := pow_pos hC _
  dsimp [I] at hw ⊢
  nlinarith

lemma ac
    {n h j : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {C : ℝ} (hC : 0 < C) (hj₀ : 0 < j) (hjh : j ≤ h)
    (hS : S ⊆ dz n h)
    (hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T)
    (hsep : dr n h X B S) :
    ∀ Q ⊆ cx n j S,
      (#Q : ℝ) ≤ C *
        #(dx (eh n B) (da n h j X B S) Q) := by
  intro Q hQ
  let P := dx (eh n B) (da n h j X B S) Q
  let T := ce n h j X B S Q
  have hA : ei j Q ⊆ S := ci.2 fun x hx =>
    (dn.1 (hQ hx)).2
  have hTgrid : T ⊆ dz n h := am hjh hS
  have hTsep : dr n h X B T := al hj₀ hsep hQ
  have hbal := ae hC.le h
    (A := ei j Q) (S := S) (D := ei (j - 1) P) hA
  have hminT := hmin T hTgrid hTsep
  have hminT' : cy C h S ≤
      cy C h ((S \ ei j Q) ∪ ei (j - 1) P) := by
    simpa [T, ce] using hminT
  have hw : cy C h (ei j Q) ≤
      cy C h (ei (j - 1) P) := by
    linarith
  rw [bm, bm] at hw
  have hexp : h - (j - 1) = (h - j) + 1 := by omega
  rw [hexp, pow_succ] at hw
  have hp : 0 < C ^ (h - j) := pow_pos hC _
  dsimp [P] at hw ⊢
  nlinarith

lemma aa
    {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)} {C : ℝ}
    (hC : 0 < C) (hS : S ⊆ dz n h)
    (hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T)
    {q : ℕ × ℕ} (hq : q ∈ S) :
    ¬dr n h X B (S.erase q) := by
  intro hsep
  have heraseGrid : S.erase q ⊆ dz n h := (erase_subset _ _).trans hS
  have hle := hmin (S.erase q) heraseGrid hsep
  have hsingle : ({q} : Finset (ℕ × ℕ)) ⊆ S := singleton_subset_iff.2 hq
  have hsumRaw := bf (C := C) h hsingle
  rw [sdiff_singleton_eq_erase] at hsumRaw
  have hsum : cy C h (S.erase q) + C ^ (h - q.1) =
      cy C h S := by
    simpa [cy] using hsumRaw
  have hpos : 0 < C ^ (h - q.1) := pow_pos hC _
  linarith

/-- A separator chosen first by minimum weight and then by minimum level rank
has no vertices in an interior layer.  This is Petridis's weighted
"pull-down" lemma specialized to the truncated addition graph. -/
lemma aj
    {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)} {C : ℝ}
    (hC : 0 < C) (hC₁ : 1 ≤ C) (hS : S ⊆ dz n h)
    (hsep : dr n h X B S)
    (hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T)
    (hminRank : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h T = cy C h S →
      di S ≤ di T) :
    ∀ j, 0 < j → j < h → cx n j S = ∅ := by
  intro j hj₀ hjh
  by_contra hmiddle
  have hU₁ne : (cx n j S).Nonempty := nonempty_iff_ne_empty.2 hmiddle
  have herase : ∀ u ∈ cx n j S,
      ¬dr n h X B (S.erase (j, u)) := by
    intro u hu
    exact aa hC hS hmin (dn.1 hu).2
  have hforward := af hC hjh hS hmin hsep
  have hbackward := ac hC hj₀ hjh.le hS hmin hsep
  have hcard : C * (#(da n h j X B S) : ℝ) =
      #(cx n j S) := by
    apply bk
      (da n h j X B S) (cx n j S)
      (db n h j X B S) (eh n B) (eh n B) C hC
    · exact hforward
    · exact hbackward
    · intro u hu v hv huv
      exact aw hj₀ hsep hv huv
    · intro v hv u hu hvu
      exact az hj₀ hsep hv hvu
    · intro v hv
      exact ah hv
    · intro u hu
      exact ai hjh hsep herase hu
  let U₀ := da n h j X B S
  let U₁ := cx n j S
  let T := ce n h j X B S U₁
  have hU₁sub : U₁ ⊆ cx n j S := by simp [U₁]
  have hTgrid : T ⊆ dz n h :=
    am hjh.le hS
  have hTsep : dr n h X B T :=
    al hj₀ hsep hU₁sub
  have hA : ei j U₁ ⊆ S := ci.2 fun x hx =>
    (dn.1 hx).2
  have hpre : dx (eh n B) U₀ U₁ = U₀ := by
    apply Finset.Subset.antisymm
    · exact filter_subset _ _
    · intro v hv
      obtain ⟨u, hu⟩ := ah
        (S := S) (X := X) (B := B) (j := j) (v := v) (by simpa [U₀] using hv)
      obtain ⟨huU₁, hvu⟩ := (mem_bipartiteAbove (eh n B)).1 hu
      exact cv.2 ⟨hv, u, (by simpa [U₁] using huU₁), hvu⟩
  have hTdef : T = (S \ ei j U₁) ∪ ei (j - 1) U₀ := by
    dsimp [T, ce]
    rw [hpre]
  have hweights : cy C h (ei (j - 1) U₀) =
      cy C h (ei j U₁) := by
    rw [bm, bm]
    have hexp : h - (j - 1) = (h - j) + 1 := by omega
    rw [hexp, pow_succ]
    dsimp [U₀, U₁]
    nlinarith [pow_pos hC (h - j)]
  have hbal := ae hC.le h
    (A := ei j U₁) (S := S) (D := ei (j - 1) U₀) hA
  have hTle : cy C h T ≤ cy C h S := by
    rw [hTdef]
    rw [hweights] at hbal
    linarith
  have hwEq : cy C h T = cy C h S :=
    le_antisymm hTle (hmin T hTgrid hTsep)
  have hcardleR : (#U₀ : ℝ) ≤ #U₁ := by
    dsimp [U₀, U₁]
    rw [← hcard]
    have hnonneg : (0 : ℝ) ≤ (#U₀ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcardle : #U₀ ≤ #U₁ := by exact_mod_cast hcardleR
  have hU₁pos : 0 < #U₁ := by simpa [U₁] using hU₁ne.card_pos
  have hrankBal := ak
    (A := ei j U₁) (S := S) (D := ei (j - 1) U₀) hA
  have hmulLt : #U₀ * (j - 1) < #U₁ * j := by
    have h₁ : #U₀ * (j - 1) ≤ #U₁ * (j - 1) :=
      Nat.mul_le_mul_right (j - 1) hcardle
    have h₂ : #U₁ * (j - 1) < #U₁ * j := by
      exact (Nat.mul_lt_mul_left hU₁pos).2 (by omega)
    exact h₁.trans_lt h₂
  have hrankLt : di T < di S := by
    rw [hTdef]
    simp only [bx] at hrankBal
    omega
  exact (not_lt_of_ge (hminRank T hTgrid hTsep hwEq)) hrankLt

lemma bw (n h : ℕ) (X B : Finset ℕ) :
    dr n h X B (dz n h) := by
  intro p hp
  refine ⟨0, Nat.zero_le h, ?_⟩
  have hp0n : p 0 ≤ n := hp.2.1 0 (Nat.zero_le h)
  simp [dz, hp0n]

lemma bq {n h : ℕ} {X B : Finset ℕ} (hh : 0 < h) :
    dr n h X B (ei 1 (eg n X B)) := by
  intro p hp
  obtain ⟨b, hb, hsum, hp1n⟩ := hp.2.2 0 hh
  refine ⟨1, hh, cr.2 ?_⟩
  exact dq.2 ⟨p 0, hp.1, b, hb, hsum, hp1n⟩

lemma bc
    {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)} {C : ℝ}
    (hC : 0 < C) (hS : S ⊆ dz n h)
    (hsep : dr n h X B S)
    (hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T) :
    ee n S 0 ⊆ X := by
  intro x hx
  obtain ⟨hxn, hxS⟩ := dn.1 hx
  by_contra hxX
  apply aa hC hS hmin hxS
  intro p hp
  obtain ⟨i, hi, hiS⟩ := hsep p hp
  refine ⟨i, hi, mem_erase.2 ⟨?_, hiS⟩⟩
  intro heq
  have hi0 : i = 0 := congrArg Prod.fst heq
  have hpix : p i = x := congrArg Prod.snd heq
  subst i
  exact hxX (hpix ▸ hp.1)

lemma ad
    {n h : ℕ} {X B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hsep : dr n h X B S)
    (hinterior : ∀ j, 0 < j → j < h → cx n j S = ∅) :
    ec n (X \ ee n S 0) B h ⊆ ee n S h := by
  intro x hx
  obtain ⟨p, hp, hph⟩ := au.1 hx
  obtain ⟨i, hi, hiS⟩ := hsep p
    ⟨(mem_sdiff.1 hp.1).1, hp.2⟩
  by_cases hi0 : i = 0
  · subst i
    have hp0bottom : p 0 ∈ ee n S 0 :=
      dn.2 ⟨hp.2.1 0 (Nat.zero_le h), hiS⟩
    exact ((mem_sdiff.1 hp.1).2 hp0bottom).elim
  by_cases hih : i = h
  · subst i
    exact dn.2 ⟨hph ▸ hp.2.1 h le_rfl, hph ▸ hiS⟩
  · have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
    have hiLt : i < h := lt_of_le_of_ne hi hih
    have himid : p i ∈ cx n i S :=
      dn.2 ⟨hp.2.1 i hi, hiS⟩
    rw [hinterior i hiPos hiLt] at himid
    simp at himid

lemma bn
    {n h : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ dz n h)
    (hinterior : ∀ j, 0 < j → j < h → cx n j S = ∅) :
    S = ei 0 (ee n S 0) ∪ ei h (ee n S h) := by
  apply Finset.Subset.antisymm
  · rintro ⟨i, x⟩ hiS
    have hgrid := hS hiS
    have hgrid' : i ≤ h ∧ x ≤ n := by simpa [dz] using hgrid
    have hi : i ≤ h := hgrid'.1
    have hxn : x ≤ n := hgrid'.2
    by_cases hi0 : i = 0
    · subst i
      exact mem_union_left _ (cr.2 (dn.2 ⟨hxn, hiS⟩))
    by_cases hih : i = h
    · subst i
      exact mem_union_right _ (cr.2 (dn.2 ⟨hxn, hiS⟩))
    · have himid : x ∈ cx n i S := dn.2 ⟨hxn, hiS⟩
      rw [hinterior i (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hi hih)] at himid
      simp at himid
  · intro q hq
    rcases mem_union.1 hq with hq | hq
    · obtain ⟨x, hx, rfl⟩ := dw.1 hq
      exact (dn.1 hx).2
    · obtain ⟨x, hx, rfl⟩ := dw.1 hq
      exact (dn.1 hx).2

lemma av
    {C : ℝ} {n h : ℕ} {S : Finset (ℕ × ℕ)} (hh : 0 < h)
    (hS : S ⊆ dz n h)
    (hinterior : ∀ j, 0 < j → j < h → cx n j S = ∅) :
    cy C h S =
      (#(ee n S 0) : ℝ) * C ^ h + #(ee n S h) := by
  conv_lhs => rw [bn hS hinterior]
  have hdis : Disjoint (ei 0 (ee n S 0))
      (ei h (ee n S h)) := by
    rw [Finset.disjoint_left]
    intro q hq0 hqh
    obtain ⟨x, hx, heq0⟩ := dw.1 hq0
    obtain ⟨y, hy, heqh⟩ := dw.1 hqh
    have : (0 : ℕ) = h := congrArg Prod.fst (heq0.trans heqh.symm)
    omega
  have hwunion : cy C h
      (ei 0 (ee n S 0) ∪ ei h (ee n S h)) =
      cy C h (ei 0 (ee n S 0)) +
        cy C h (ei h (ee n S h)) := by
    exact Finset.sum_union hdis
  rw [hwunion, bm, bm]
  simp

/-- Truncated first-step form of Plünnecke's magnification inequality.  If
every subset of the bottom expands by at least `C^h` at the top, then the
whole bottom expands by at least `C` in the first layer. -/
theorem ao
    {C : ℝ} {n h : ℕ} {X B : Finset ℕ} (hC : 1 ≤ C) (hh : 0 < h)
    (htop : ∀ Z ⊆ X,
      C ^ h * (#Z : ℝ) ≤ #(ec n Z B h)) :
    C * (#X : ℝ) ≤ #(eg n X B) := by
  let cuts := (dz n h).powerset.filter (dr n h X B)
  have hgridCut : dz n h ∈ cuts := by
    simp [cuts, bw]
  obtain ⟨S₀, hS₀, hS₀min⟩ :=
    exists_min_image cuts (cy C h) ⟨dz n h, hgridCut⟩
  have hS₀data : S₀ ⊆ dz n h ∧ dr n h X B S₀ := by
    simpa [cuts] using hS₀
  let best := cuts.filter fun T => cy C h T = cy C h S₀
  have hS₀best : S₀ ∈ best := by simp [best, hS₀]
  obtain ⟨S, hSbest, hSrank⟩ :=
    exists_min_image best di ⟨S₀, hS₀best⟩
  have hSdata : S ⊆ dz n h ∧ dr n h X B S := by
    have : S ∈ cuts := (mem_filter.1 hSbest).1
    simpa [cuts] using this
  have hSeq : cy C h S = cy C h S₀ :=
    (mem_filter.1 hSbest).2
  have hmin : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h S ≤ cy C h T := by
    intro T hTgrid hTsep
    rw [hSeq]
    exact hS₀min T (by simp [cuts, hTgrid, hTsep])
  have hminRank : ∀ T ⊆ dz n h, dr n h X B T →
      cy C h T = cy C h S →
      di S ≤ di T := by
    intro T hTgrid hTsep hTeq
    apply hSrank T
    simp only [best, mem_filter]
    constructor
    · simp [cuts, hTgrid, hTsep]
    · exact hTeq.trans hSeq
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hinterior : ∀ j, 0 < j → j < h → cx n j S = ∅ :=
    aj hCpos hC hSdata.1 hSdata.2 hmin hminRank
  let Sbot := ee n S 0
  let Stop := ee n S h
  have hSbotX : Sbot ⊆ X :=
    bc hCpos hSdata.1 hSdata.2 hmin
  have htopSub : ec n (X \ Sbot) B h ⊆ Stop := by
    exact ad hSdata.2 hinterior
  have htopCard : C ^ h * (#(X \ Sbot) : ℝ) ≤ (#Stop : ℝ) :=
    (htop (X \ Sbot) sdiff_subset).trans (by
      exact_mod_cast Finset.card_le_card htopSub)
  have hcardSplit : #(X \ Sbot) + #Sbot = #X :=
    card_sdiff_add_card_eq_card hSbotX
  have hwLower : C ^ h * (#X : ℝ) ≤ cy C h S := by
    rw [av hh hSdata.1 hinterior]
    have hcardSplitR : (#(X \ Sbot) : ℝ) + #Sbot = #X := by
      exact_mod_cast hcardSplit
    change C ^ h * (#X : ℝ) ≤ (#Sbot : ℝ) * C ^ h + (#Stop : ℝ)
    calc
      C ^ h * (#X : ℝ) =
          (#Sbot : ℝ) * C ^ h + C ^ h * (#(X \ Sbot) : ℝ) := by
        rw [← hcardSplitR]
        ring
      _ ≤ (#Sbot : ℝ) * C ^ h + (#Stop : ℝ) :=
        by simpa [add_comm] using
          add_le_add_right htopCard ((#Sbot : ℝ) * C ^ h)
  have hfirstGrid : ei 1 (eg n X B) ⊆ dz n h := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := dw.1 hq
    obtain ⟨a, ha, b, hb, hab, hxn⟩ := dq.1 hx
    simp [dz, hh, hxn]
  have hwUpper : cy C h S ≤
      cy C h (ei 1 (eg n X B)) :=
    hmin _ hfirstGrid (bq hh)
  rw [bm] at hwUpper
  have hmain : C ^ h * (#X : ℝ) ≤
      (#(eg n X B) : ℝ) * C ^ (h - 1) := hwLower.trans hwUpper
  have hexp : h = (h - 1) + 1 := by omega
  have hpow : C ^ h = C ^ (h - 1) * C := by
    calc
      C ^ h = C ^ ((h - 1) + 1) := congrArg (fun e : ℕ => C ^ e) hexp
      _ = C ^ (h - 1) * C := pow_succ _ _
  rw [hpow] at hmain
  have hp : 0 < C ^ (h - 1) := pow_pos hCpos _
  nlinarith

/- ## From an additive basis to block expansion -/

/-- The part of a (possibly infinite) basis which can occur below the
cutoff `n`. -/
def du (B : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter (· ∈ B)

@[simp] lemma cu {B : Set ℕ} {n b : ℕ} :
    b ∈ du B n ↔ b ∈ B ∧ b ≤ n := by
  simp [du, and_comm]

/-- A representation of `d` as a sum of `k` basis elements gives a
truncated path from `x` to `x+d`, provided the endpoint is below the
cutoff. -/
lemma bb {B : Set ℕ} {k n x d : ℕ}
    (hd : d ∈ k • B) (hxd : x + d ≤ n) :
    x + d ∈ ec n {x} (du B n) k := by
  induction k generalizing d with
  | zero =>
      simp only [zero_nsmul] at hd
      subst d
      exact mem_filter.2 ⟨by simp, by omega⟩
  | succ k ih =>
      rw [succ_nsmul] at hd
      obtain ⟨d', hd', b, hb, hsum⟩ := Set.mem_add.1 hd
      subst d
      have hprefix : x + d' ≤ n := by omega
      have hdIter := ih hd' hprefix
      rw [dc]
      exact dq.2 ⟨x + d', hdIter, b,
        cu.2 ⟨hb, by omega⟩, by omega, hxd⟩

lemma bz {n k : ℕ} {X Y B : Finset ℕ} (hXY : X ⊆ Y) :
    ec n X B k ⊆ ec n Y B k := by
  induction k with
  | zero =>
      intro x hx
      exact mem_filter.2 ⟨hXY (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  | succ k ih =>
      exact cl ih

lemma ag
    {B : Set ℕ} {k n : ℕ} (hBasis : bo B k)
    {Z : Finset ℕ} (hZ : Z.Nonempty) :
    Finset.Icc (Z.min' hZ) n ⊆ ec n Z (du B n) k := by
  intro y hy
  have hmy : Z.min' hZ ≤ y := (mem_Icc.1 hy).1
  have hyn : y ≤ n := (mem_Icc.1 hy).2
  have hd : y - Z.min' hZ ∈ k • B := by
    rw [hBasis]
    simp
  have hone : Z.min' hZ + (y - Z.min' hZ) ∈
      ec n {Z.min' hZ} (du B n) k :=
    bb hd (by simpa [Nat.add_sub_of_le hmy] using hyn)
  have hmono := bz (n := n) (k := k)
    (B := du B n) (singleton_subset_iff.2 (min'_mem Z hZ))
  simpa [Nat.add_sub_of_le hmy] using hmono hone

def ed (A : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter (· ∈ A)

@[simp] lemma dm {A : Set ℕ} {a b x : ℕ} :
    x ∈ ed A a b ↔ a ≤ x ∧ x ≤ b ∧ x ∈ A := by
  simp [ed, and_assoc]

@[simp] lemma de (A : Set ℕ) (a b : ℕ) :
    #(ed A a b) = ek A a b := rfl

/-- The block ending at `b` has minimum prefix density among all prefixes
starting at `a`, expressed without division. -/
def cp (A : Set ℕ) (a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ c, a ≤ c → c ≤ b →
    ek A a b * (c - a + 1) ≤ ek A a c * (b - a + 1)

def ca (A : Set ℕ) (a b c : ℕ) : Prop :=
  a ≤ c ∧ c ≤ b ∧ ∀ d, a ≤ d → d ≤ b →
    ek A a c * (d - a + 1) ≤ ek A a d * (c - a + 1)

lemma ax {A : Set ℕ} {a b : ℕ}
    (hblock : cp A a b) {m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    ek A m b * (b - a + 1) ≤
      ek A a b * (b - m + 1) := by
  rcases eq_or_lt_of_le ham with rfl | ham
  · simp
  have hsets : ed A a b =
      ed A a (m - 1) ∪ ed A m b := by
    ext x
    constructor
    · rintro hx
      obtain ⟨hax, hxb, hxA⟩ := dm.1 hx
      by_cases hxm : x < m
      · exact Finset.mem_union_left _ (dm.2 ⟨hax, by omega, hxA⟩)
      · exact Finset.mem_union_right _ (dm.2 ⟨by omega, hxb, hxA⟩)
    · intro hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hax, hxm, hxA⟩ := dm.1 hx
        exact dm.2 ⟨hax, by omega, hxA⟩
      · obtain ⟨hmx, hxb, hxA⟩ := dm.1 hx
        exact dm.2 ⟨ham.le.trans hmx, hxb, hxA⟩
  have hdis : Disjoint (ed A a (m - 1)) (ed A m b) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' := (dm.1 hx₁).2.1
    have hx₂' := (dm.1 hx₂).1
    omega
  have hcard : ek A a b = ek A a (m - 1) + ek A m b := by
    change #(ed A a b) =
      #(ed A a (m - 1)) + #(ed A m b)
    rw [hsets, card_union_of_disjoint hdis]
  have hprefix := hblock.2 (m - 1) (by omega) (by omega)
  have hlen : b - a + 1 = (m - a) + (b - m + 1) := by omega
  have hprefix' : ek A a b * (m - a) ≤
      ek A a (m - 1) * (b - a + 1) := by
    simpa [show m - 1 - a + 1 = m - a by omega] using hprefix
  have hsuffixPrefix : ek A m b * (m - a) ≤
      ek A a (m - 1) * (b - m + 1) := by
    rw [hcard, hlen, add_mul, mul_add] at hprefix'
    omega
  rw [hlen, hcard, mul_add, add_mul]
  omega


lemma bd (A : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∃ c, ca A a b c := by
  let density : ℕ → ℚ := fun c =>
    (ek A a c : ℚ) / ((c - a + 1 : ℕ) : ℚ)
  have hnonempty : (Finset.Icc a b).Nonempty := ⟨a, by simp [hab]⟩
  obtain ⟨c, hc, hcmin⟩ := exists_min_image (Finset.Icc a b) density hnonempty
  refine ⟨c, (mem_Icc.1 hc).1, (mem_Icc.1 hc).2, ?_⟩
  intro d had hdb
  have hrat := hcmin d (mem_Icc.2 ⟨had, hdb⟩)
  have hcden : (0 : ℚ) < ((c - a + 1 : ℕ) : ℚ) := by positivity
  have hdden : (0 : ℚ) < ((d - a + 1 : ℕ) : ℚ) := by positivity
  dsimp [density] at hrat
  rw [div_le_div_iff₀ hcden hdden] at hrat
  exact_mod_cast hrat

lemma df {A : Set ℕ} {a c d : ℕ} (hac : a ≤ c) (hcd : c < d) :
    ek A a d = ek A a c + ek A (c + 1) d := by
  have hsets : ed A a d = ed A a c ∪ ed A (c + 1) d := by
    ext x
    constructor
    · rintro hx
      obtain ⟨hax, hxd, hxA⟩ := dm.1 hx
      by_cases hxc : x ≤ c
      · exact Finset.mem_union_left _ (dm.2 ⟨hax, hxc, hxA⟩)
      · exact Finset.mem_union_right _ (dm.2 ⟨by omega, hxd, hxA⟩)
    · intro hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hax, hxc, hxA⟩ := dm.1 hx
        exact dm.2 ⟨hax, hxc.trans hcd.le, hxA⟩
      · obtain ⟨hcx, hxd, hxA⟩ := dm.1 hx
        exact dm.2 ⟨hac.trans (by omega), hxd, hxA⟩
  have hdis : Disjoint (ed A a c) (ed A (c + 1) d) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' := (dm.1 hx₁).2.1
    have hx₂' := (dm.1 hx₂).1
    omega
  change #(ed A a d) = #(ed A a c) + #(ed A (c + 1) d)
  rw [hsets, card_union_of_disjoint hdis]

lemma bh {A : Set ℕ} {a b c : ℕ}
    (hleast : ca A a b c) {d : ℕ}
    (hcd : c < d) (hdb : d ≤ b) :
    ek A a c * (d - c) ≤ ek A (c + 1) d * (c - a + 1) := by
  have hmin := hleast.2.2 d (hleast.1.trans hcd.le) hdb
  have hsplit := df (A := A) hleast.1 hcd
  have hac : a ≤ c := hleast.1
  have hlen : d - a + 1 = (c - a + 1) + (d - c) := by omega
  rw [hlen, hsplit, mul_add, add_mul] at hmin
  exact Nat.le_of_add_le_add_left hmin

lemma br {A : Set ℕ} {a b c : ℕ}
    (hleast : ca A a b c) : cp A a c := by
  refine ⟨hleast.1, ?_⟩
  intro d had hdc
  exact hleast.2.2 d had (hdc.trans hleast.2.1)

lemma ay {A B : Set ℕ} {a b : ℕ} :
    eg b (ed A a b) (du B b) ⊆ ed (A + B) a b := by
  intro y hy
  obtain ⟨x, hx, z, hz, hxyz, hyb⟩ := dq.1 hy
  obtain ⟨hax, hxb, hxA⟩ := dm.1 hx
  have hza := cu.1 hz
  exact dm.2 ⟨hax.trans (by omega), hyb,
    Set.mem_add.2 ⟨x, hxA, z, hza.1, hxyz⟩⟩

def dk (A : Set ℕ) (a b : ℕ) : ℝ :=
  (ek A a b : ℝ) / ((b - a + 1 : ℕ) : ℝ)

def ct (p : ℝ) (k : ℕ) : ℝ :=
  p ^ (-(k : ℝ)⁻¹)

def dv (p : ℝ) (k : ℕ) : ℝ :=
  p ^ (1 - (k : ℝ)⁻¹)

lemma cq {p q : ℝ} {k : ℕ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hk : 0 < k) :
    dv p k ≤ dv q k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hki : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 hk1
  exact Real.rpow_le_rpow hp hpq (sub_nonneg.mpr hki)

lemma cz {p : ℝ} {k : ℕ} (hp : 0 < p) :
    dv p k = p * ct p k := by
  unfold dv ct
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]

/-- Plünnecke's finite theorem applied to a minimum-prefix-density block. -/
theorem bi {A B : Set ℕ} {k a b : ℕ}
    (hBasis : bo B k) (hk : 0 < k)
    (hblock : cp A a b) (hpPos : 0 < dk A a b) :
    ct (dk A a b) k * (#(ed A a b) : ℝ) ≤
      ek (A + B) a b := by
  let X := ed A a b
  let p := dk A a b
  let C := ct p k
  have hlenNat : 0 < b - a + 1 := by omega
  have hlen : (0 : ℝ) < ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast hlenNat
  have hp1 : p ≤ 1 := by
    dsimp [p, dk]
    rw [div_le_one (by positivity)]
    exact_mod_cast cm A hblock.1
  have hC : 1 ≤ C := by
    dsimp [C, ct]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpPos hp1
      (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg k)))
  have htop : ∀ Z ⊆ X, C ^ k * (#Z : ℝ) ≤
      #(ec b Z (du B b) k) := by
    intro Z hZX
    obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp
    let m := Z.min' hZ
    have hmX : m ∈ X := hZX (by exact min'_mem Z hZ)
    have hmA : a ≤ m ∧ m ≤ b ∧ m ∈ A := by
      have hmX' : m ∈ ed A a b := by simpa [X] using hmX
      exact dm.1 hmX'
    have hZsuffix : Z ⊆ ed A m b := by
      intro z hz
      have hzX' : z ∈ ed A a b := by simpa [X] using hZX hz
      obtain ⟨haz, hzb, hzA⟩ := dm.1 hzX'
      exact dm.2 ⟨min'_le Z z hz, hzb, hzA⟩
    have hZmulNat : #Z * (b - a + 1) ≤
        ek A a b * (b - m + 1) :=
      (Nat.mul_le_mul_right (b - a + 1) (Finset.card_le_card hZsuffix)).trans
        (ax hblock hmA.1 hmA.2.1)
    have hZmul : (#Z : ℝ) * ((b - a + 1 : ℕ) : ℝ) ≤
        (ek A a b : ℝ) * ((b - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hZmulNat
    have hpLen : p * ((b - a + 1 : ℕ) : ℝ) = ek A a b := by
      dsimp [p, dk]
      field_simp
    have hZratio : (#Z : ℝ) ≤ p * ((b - m + 1 : ℕ) : ℝ) := by
      apply le_of_mul_le_mul_right _ hlen
      calc
        (#Z : ℝ) * ((b - a + 1 : ℕ) : ℝ) ≤
            (ek A a b : ℝ) * ((b - m + 1 : ℕ) : ℝ) := hZmul
        _ = (p * ((b - m + 1 : ℕ) : ℝ)) * ((b - a + 1 : ℕ) : ℝ) := by
          rw [← hpLen]
          ring
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpower : C ^ k = p⁻¹ := by
      dsimp [C, ct]
      rw [← Real.rpow_mul_natCast hpPos.le, neg_mul, inv_mul_cancel₀ hkR,
        Real.rpow_neg_one]
    have hpC : p * C ^ k ≤ 1 := by
      rw [hpower, mul_inv_cancel₀ hpPos.ne']
    have hinterval : Finset.Icc m b ⊆
        ec b Z (du B b) k :=
      ag hBasis hZ
    have hintervalCard : (b - m + 1 : ℕ) ≤
        #(ec b Z (du B b) k) := by
      have hc := Finset.card_le_card hinterval
      rw [Nat.card_Icc] at hc
      omega
    calc
      C ^ k * (#Z : ℝ) ≤ C ^ k * (p * ((b - m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hZratio (pow_nonneg (zero_le_one.trans hC) _)
      _ = (p * C ^ k) * ((b - m + 1 : ℕ) : ℝ) := by ring
      _ ≤ (1 : ℝ) * ((b - m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hpC (by positivity)
      _ ≤ #(ec b Z (du B b) k) := by
        norm_num
        exact_mod_cast hintervalCard
  have hpl := ao hC hk htop
  have hsub := ay (A := A) (B := B) (a := a) (b := b)
  have hcard : #(eg b X (du B b)) ≤ ek (A + B) a b := by
    exact Finset.card_le_card hsub
  have hcardR : (#(eg b X (du B b)) : ℝ) ≤
      ek (A + B) a b := by exact_mod_cast hcard
  have hpl' : ct (dk A a b) k *
      (#(ed A a b) : ℝ) ≤ #(eg b X (du B b)) := by
    simpa [X, p, C] using hpl
  exact hpl'.trans hcardR

lemma ar {A B : Set ℕ} {k : ℕ}
    (hBasis : bo B k) (hk : 0 < k) :
    ∀ N a b (p : ℝ), b - a + 1 ≤ N → a ≤ b → 0 < p → p ≤ 1 →
      (∀ d, a ≤ d → d ≤ b →
        p * ((d - a + 1 : ℕ) : ℝ) ≤ ek A a d) →
      dv p k * ((b - a + 1 : ℕ) : ℝ) ≤ ek (A + B) a b := by
  intro N
  induction N with
  | zero =>
      intro a b p hlen hab hp0 hp1 hlower
      omega
  | succ N ih =>
      intro a b p hlen hab hp0 hp1 hlower
      obtain ⟨c, hleast⟩ := bd A hab
      let q := dk A a c
      have hclenNat : 0 < c - a + 1 := by omega
      have hclen : (0 : ℝ) < ((c - a + 1 : ℕ) : ℝ) := by exact_mod_cast hclenNat
      have hqLen : q * ((c - a + 1 : ℕ) : ℝ) = ek A a c := by
        dsimp [q, dk]
        field_simp
      have hpq : p ≤ q := by
        apply le_of_mul_le_mul_right _ hclen
        rw [hqLen]
        exact hlower c hleast.1 hleast.2.1
      have hq0 : 0 < q := hp0.trans_le hpq
      have hq1 : q ≤ 1 := by
        dsimp [q, dk]
        rw [div_le_one (by positivity)]
        exact_mod_cast cm A hleast.1
      have hgain : dv p k ≤ dv q k :=
        cq hp0.le hpq hk
      have hblockRaw := bi hBasis hk
        (br hleast) hq0
      have hblock : dv q k * ((c - a + 1 : ℕ) : ℝ) ≤
          ek (A + B) a c := by
        calc
          dv q k * ((c - a + 1 : ℕ) : ℝ) =
              ct q k * ek A a c := by
            rw [cz hq0, ← hqLen]
            ring
          _ ≤ ek (A + B) a c := by
            simpa [q] using hblockRaw
      by_cases hcb : c = b
      · subst c
        exact (mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg _)).trans hblock
      · have hcb' : c < b := lt_of_le_of_ne hleast.2.1 hcb
        have hsuffixLen : b - (c + 1) + 1 = b - c := by omega
        have hsuffixMeasure : b - (c + 1) + 1 ≤ N := by
          rw [hsuffixLen]
          have hba : b - a ≤ N := by omega
          exact (Nat.sub_le_sub_left hleast.1 b).trans hba
        have hsuffixLower : ∀ d, c + 1 ≤ d → d ≤ b →
            q * ((d - (c + 1) + 1 : ℕ) : ℝ) ≤ ek A (c + 1) d := by
          intro d hcd hdb
          have hcross := bh hleast (show c < d by omega) hdb
          dsimp [q, dk]
          rw [show d - (c + 1) + 1 = d - c by omega]
          rw [div_mul_eq_mul_div, div_le_iff₀ hclen]
          exact_mod_cast hcross
        have hsuffix := ih (c + 1) b q hsuffixMeasure (by omega) hq0 hq1 hsuffixLower
        have hcountSplit := df (A := A + B) hleast.1 hcb'
        calc
          dv p k * ((b - a + 1 : ℕ) : ℝ) ≤
              dv q k * ((b - a + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg _)
          _ = dv q k * ((c - a + 1 : ℕ) : ℝ) +
                dv q k * ((b - (c + 1) + 1 : ℕ) : ℝ) := by
            rw [hsuffixLen]
            have hac : a ≤ c := hleast.1
            have : b - a + 1 = (c - a + 1) + (b - c) := by omega
            rw [this, Nat.cast_add, mul_add]
          _ ≤ ek (A + B) a c + ek (A + B) (c + 1) b :=
            add_le_add hblock hsuffix
          _ = ek (A + B) a b := by exact_mod_cast hcountSplit.symm

theorem ba {A B : Set ℕ} {k a b : ℕ}
    (hBasis : bo B k) (hk : 0 < k) (hab : a ≤ b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlower : ∀ d, a ≤ d → d ≤ b →
      p * ((d - a + 1 : ℕ) : ℝ) ≤ ek A a d) :
    dv p k * ((b - a + 1 : ℕ) : ℝ) ≤ ek (A + B) a b := by
  exact ar hBasis hk (b - a + 1) a b p le_rfl
    hab hp0 hp1 hlower

/-- The interval inequality gives the Schnirelmann density bound. -/
theorem cw (A B : Set ℕ) (k : ℕ) (hBasis : bo B k)
    (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    subst k
    have htwo : 2 ∈ (0 • B : Set ℕ) := by rw [hBasis]; simp
    simp at htwo
  rw [le_schnirelmannDensity_iff]
  intro n hn
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  have hinterval := ba hBasis hk
    (a := 1) (b := n) (p := schnirelmannDensity A) (by omega) hA
    schnirelmannDensity_le_one (by
      intro d hd1 hdn
      have hdensity := cs A d
      rw [bp] at hdensity
      simpa [show d - 1 + 1 = d by omega] using hdensity)
  change dv (schnirelmannDensity A) k * (n : ℝ) ≤ ej (A + B) n
  rw [bp]
  simpa [show n - 1 + 1 = n by omega] using hinterval

end OMA.SchnirelmannExpansion

theorem OMA.solution : type_of% @Erdos35.erdos_35.variants.plunnecke := by
  intro B k _h0 hB A hA
  have hBasis : k • B = Set.univ := Set.eq_univ_of_forall hB
  exact OMA.SchnirelmannExpansion.cw A B k hBasis hA
