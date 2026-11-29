import OMAStatements.S_arxiv_2107_12741

/-
The cyclic Tucker lemma below is adapted from the formalization of Erdős Problem 780
by Codex and GPT-5.6 Sol (plby/lean-proofs, commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
src/latest/ErdosProblems/Erdos780/External).
The hypergraph argument follows Azarpendar and Jafari, arXiv:2002.01748,
and the product reduction of Aslam, Chen, Coldren, Frick and Setiabrata, arXiv:1712.03456.
-/

namespace Proof_S_arxiv_2107_12741

section

open scoped BigOperators

namespace ZpTuckerScratch

abbrev SignedVector (p n : ℕ) := Fin n → Option (ZMod p)

def SignedVector.Nonzero {p n : ℕ} (x : SignedVector p n) : Prop :=
  ∃ i, x i ≠ none

def SignedVector.LE {p n : ℕ} (x y : SignedVector p n) : Prop :=
  ∀ i g, x i = some g → y i = some g

instance {p n : ℕ} : LE (SignedVector p n) := ⟨SignedVector.LE⟩

@[simp] theorem SignedVector.le_def {p n : ℕ} {x y : SignedVector p n} :
    x ≤ y ↔ ∀ i g, x i = some g → y i = some g := Iff.rfl

theorem SignedVector.le_refl {p n : ℕ} (x : SignedVector p n) : x ≤ x := by
  intro i g h
  exact h

theorem SignedVector.le_trans {p n : ℕ} {x y z : SignedVector p n}
    (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  intro i g h
  exact hyz i g (hxy i g h)

theorem SignedVector.le_antisymm {p n : ℕ} {x y : SignedVector p n}
    (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  funext i
  cases hxi : x i with
  | none =>
      cases hyi : y i with
      | none => rfl
      | some g =>
          have h := hyx i g hyi
          rw [hxi] at h
          contradiction
  | some g =>
      cases hyi : y i with
      | none =>
          have h := hxy i g hxi
          rw [hyi] at h
          contradiction
      | some g' =>
          have h := hxy i g hxi
          rw [hyi] at h
          cases h
          rfl

instance {p n : ℕ} : PartialOrder (SignedVector p n) where
  le_refl := SignedVector.le_refl
  le_trans _ _ _ := SignedVector.le_trans
  le_antisymm _ _ := SignedVector.le_antisymm

def SignedVector.shift {p n : ℕ} (a : ZMod p) (x : SignedVector p n) :
    SignedVector p n := fun i => (x i).map (a + ·)

@[simp] theorem SignedVector.shift_apply {p n : ℕ} (a : ZMod p)
    (x : SignedVector p n) (i : Fin n) :
    x.shift a i = (x i).map (a + ·) := rfl

@[simp] theorem SignedVector.shift_zero {p n : ℕ} (x : SignedVector p n) :
    x.shift 0 = x := by
  funext i
  cases h : x i <;> simp [SignedVector.shift, h]

@[simp] theorem SignedVector.shift_add {p n : ℕ} (a b : ZMod p)
    (x : SignedVector p n) :
    (x.shift b).shift a = x.shift (a + b) := by
  funext i
  cases x i <;> simp [SignedVector.shift, add_assoc]

theorem SignedVector.Nonzero.shift {p n : ℕ} {x : SignedVector p n}
    (hx : x.Nonzero) (a : ZMod p) : (x.shift a).Nonzero := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rcases h : x i with _ | g
  · exact (hi h).elim
  · simp [SignedVector.shift, h]

theorem SignedVector.shift_mono {p n : ℕ} {x y : SignedVector p n}
    (hxy : x ≤ y) (a : ZMod p) : x.shift a ≤ y.shift a := by
  intro i g hi
  rcases hxi : x i with _ | b
  · simp [SignedVector.shift, hxi] at hi
  · simp only [SignedVector.shift, hxi, Option.map_some] at hi
    have hab : a + b = g := Option.some.inj hi
    change (y i).map (a + ·) = some g
    rw [hxy i _ hxi, ← hab]
    rfl

abbrev NonzeroSignedVector (p n : ℕ) :=
  {x : SignedVector p n // x.Nonzero}

def NonzeroSignedVector.shift {p n : ℕ} (a : ZMod p)
    (x : NonzeroSignedVector p n) : NonzeroSignedVector p n :=
  ⟨x.1.shift a, x.2.shift a⟩

instance {p n : ℕ} : LE (NonzeroSignedVector p n) :=
  ⟨fun x y => x.1 ≤ y.1⟩

instance {p n : ℕ} : PartialOrder (NonzeroSignedVector p n) :=
  PartialOrder.lift Subtype.val Subtype.val_injective

@[simp] theorem NonzeroSignedVector.coe_shift {p n : ℕ} (a : ZMod p)
    (x : NonzeroSignedVector p n) :
    (x.shift a : SignedVector p n) = x.1.shift a := rfl

theorem NonzeroSignedVector.shift_mono {p n : ℕ} {x y : NonzeroSignedVector p n}
    (hxy : x ≤ y) (a : ZMod p) : x.shift a ≤ y.shift a :=
  SignedVector.shift_mono hxy a

/-- Equivariance for the cyclic shift action. -/
def IsEquivariant {p n m : ℕ}
    (lab : NonzeroSignedVector p n → ZMod p × Fin m) : Prop :=
  ∀ a x, lab (x.shift a) = (a + (lab x).1, (lab x).2)

/-- The two hypotheses of the alpha-split Z_p-Tucker lemma. Indices below
`alpha` have only one sign along a chain; indices at least `alpha` never see
all p signs on a p-chain. -/
def IsAlphaAdmissible {p n m : ℕ} (alpha : ℕ)
    (lab : NonzeroSignedVector p n → ZMod p × Fin m) : Prop :=
  (∀ ⦃x y⦄, x ≤ y → (lab x).2 = (lab y).2 →
      (lab x).2.val < alpha → (lab x).1 = (lab y).1) ∧
  (∀ (x : Fin p → NonzeroSignedVector p n), Monotone x →
      (∃ j : Fin m, alpha ≤ j.val ∧ ∀ i, (lab (x i)).2 = j) →
      ¬ Function.Surjective (fun i => (lab (x i)).1))

end ZpTuckerScratch

end

section

/-!
A small, self-contained chain model for order-complex flags.

The empty list is the augmented (-1)-simplex.  A nonempty list has the
usual alternating deletion boundary.  We deliberately work first in the
free module on all lists: strict flags form a boundary-stable submodule,
while the algebraic cone/prism identities are simplest in the ambient
module.
-/

namespace SourceFlags

open scoped BigOperators

noncomputable section

variable {α β γ : Type*}

abbrev Chain (α : Type*) := List α →₀ ℤ

def basis (l : List α) : Chain α := Finsupp.single l 1

def linearOfBasis (f : List α → Chain β) : Chain α →ₗ[ℤ] Chain β :=
  (Finsupp.lift (Chain β) ℤ (List α)) f

@[simp] theorem linearOfBasis_basis (f : List α → Chain β) (l : List α) :
    linearOfBasis f (basis l) = f l := by
  simp [linearOfBasis, basis]

def mapLists (f : List α → List β) : Chain α →ₗ[ℤ] Chain β :=
  linearOfBasis fun l => basis (f l)

@[simp] theorem mapLists_basis (f : List α → List β) (l : List α) :
    mapLists f (basis l) = basis (f l) := by
  simp [mapLists]

def mapVertices (f : α → β) : Chain α →ₗ[ℤ] Chain β :=
  mapLists (List.map f)

@[simp] theorem mapVertices_basis (f : α → β) (l : List α) :
    mapVertices f (basis l) = basis (l.map f) := by
  simp [mapVertices]

@[simp] theorem mapVertices_id_apply (c : Chain α) :
    mapVertices id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • basis l by simp [basis]]
      simp

def prepend (x : α) : Chain α →ₗ[ℤ] Chain α :=
  mapLists (List.cons x)

@[simp] theorem prepend_basis (x : α) (l : List α) :
    prepend x (basis l) = basis (x :: l) := by
  simp [prepend]

/- The recursive formula is exactly
   d[x0,...,xq] = [x1,...,xq] - x0 * d[x1,...,xq]. -/
def boundaryBasis : List α → Chain α
  | [] => 0
  | x :: xs => basis xs - prepend x (boundaryBasis xs)

def boundary : Chain α →ₗ[ℤ] Chain α :=
  linearOfBasis boundaryBasis

@[simp] theorem boundary_basis (l : List α) :
    boundary (basis l) = boundaryBasis l := by
  simp [boundary]

@[simp] theorem boundaryBasis_nil : boundaryBasis ([] : List α) = 0 := rfl

@[simp] theorem boundaryBasis_cons (x : α) (xs : List α) :
    boundaryBasis (x :: xs) = basis xs - prepend x (boundaryBasis xs) := rfl

theorem boundary_prepend (x : α) (c : Chain α) :
    boundary (prepend x c) = c - prepend x (boundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      simp only [map_add]
      rw [hc, hd]
      module
  | single l z =>
    rw [show Finsupp.single l z = z • basis l by simp [basis]]
    simp [boundaryBasis_cons, smul_sub]

theorem mapVertices_prepend (f : α → β) (x : α) (c : Chain α) :
    mapVertices f (prepend x c) = prepend (f x) (mapVertices f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
    rw [show Finsupp.single l z = z • basis l by simp [basis]]
    simp

theorem boundary_mapVertices_basis (f : α → β) (l : List α) :
    boundary (mapVertices f (basis l)) = mapVertices f (boundary (basis l)) := by
  induction l with
  | nil => simp [boundaryBasis]
  | cons x xs ih =>
      simp only [mapVertices_basis, List.map_cons, boundary_basis, boundaryBasis_cons,
        map_sub, mapVertices_basis, mapVertices_prepend]
      rw [show boundaryBasis (List.map f xs) = boundary (basis (List.map f xs)) by simp]
      rw [show mapVertices f (boundaryBasis xs) =
          mapVertices f (boundary (basis xs)) by simp]
      have ih' : boundary (basis (List.map f xs)) =
          mapVertices f (boundary (basis xs)) := by simpa using ih
      rw [ih']

theorem boundary_mapVertices (f : α → β) (c : Chain α) :
    boundary (mapVertices f c) = mapVertices f (boundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • basis l by simp [basis]]
      simp only [map_smul]
      rw [boundary_mapVertices_basis]

theorem boundary_boundary_basis (l : List α) : boundary (boundary (basis l)) = 0 := by
  induction l with
  | nil => simp [boundaryBasis]
  | cons x xs ih =>
      simp only [boundary_basis, boundaryBasis_cons, map_sub, boundary_prepend]
      rw [show boundaryBasis xs = boundary (basis xs) by simp]
      rw [ih]
      simp

theorem boundary_boundary (c : Chain α) : boundary (boundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, hc, hd]
  | single l z =>
    rw [show Finsupp.single l z = z • basis l by simp [basis]]
    simp only [map_smul]
    rw [boundary_boundary_basis]
    simp

/- Cone on the image of a vertex map. -/
def cone (v : β) (J : α → β) : Chain α →ₗ[ℤ] Chain β :=
  (prepend v).comp (mapVertices J)

theorem boundary_cone (v : β) (J : α → β) (c : Chain α) :
    boundary (cone v J c) + cone v J (boundary c) = mapVertices J c := by
  simp [cone, boundary_prepend, boundary_mapVertices]

/- The usual prism for the pointwise-comparable maps f and g.  The order
assumptions are needed only to know that its terms are flags; the chain
identity itself is purely algebraic. -/
def prismBasis (f g : α → β) : List α → Chain β
  | [] => 0
  | x :: xs =>
      basis (f x :: g x :: xs.map g) - prepend (f x) (prismBasis f g xs)

def prism (f g : α → β) : Chain α →ₗ[ℤ] Chain β :=
  linearOfBasis (prismBasis f g)

@[simp] theorem prism_basis (f g : α → β) (l : List α) :
    prism f g (basis l) = prismBasis f g l := by
  simp [prism]

@[simp] theorem prismBasis_nil (f g : α → β) :
    prismBasis f g [] = 0 := rfl

@[simp] theorem prismBasis_cons (f g : α → β) (x : α) (xs : List α) :
    prismBasis f g (x :: xs) =
      basis (f x :: g x :: xs.map g) - prepend (f x) (prismBasis f g xs) := rfl

theorem prism_prepend (f g : α → β) (x : α) (c : Chain α) :
    prism f g (prepend x c) =
      prepend (f x) (prepend (g x) (mapVertices g c)) -
        prepend (f x) (prism f g c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      simp only [map_add]
      rw [hc, hd]
      module
  | single l z =>
    rw [show Finsupp.single l z = z • basis l by simp [basis]]
    simp [prism, prismBasis_cons, sub_eq_add_neg]

theorem boundary_prism_add_prism_boundary_basis
    (f g : α → β) (l : List α) :
    boundary (prism f g (basis l)) + prism f g (boundary (basis l)) =
      mapVertices g (basis l) - mapVertices f (basis l) := by
  induction l with
  | nil => simp [prismBasis, boundaryBasis]
  | cons x xs ih =>
      simp only [prism_basis, prismBasis_cons, map_sub, boundary_prepend,
        boundary_basis, boundaryBasis_cons, prism_prepend, mapVertices_basis,
        List.map_cons]
      have hmap := boundary_mapVertices_basis g xs
      simp only [mapVertices_basis, boundary_basis] at hmap
      have ih' := ih
      simp only [prism_basis, boundary_basis, mapVertices_basis] at ih'
      rw [hmap]
      have ih'' := congrArg (prepend (f x)) ih'
      simp only [map_add, map_sub] at ih''
      rw [show basis (f x :: List.map f xs) =
        prepend (f x) (basis (List.map f xs)) by simp]
      calc
        basis (g x :: List.map g xs) -
              (prepend (f x) (basis (List.map g xs)) -
                prepend (f x) (prepend (g x) (mapVertices g (boundaryBasis xs)))) -
              (prismBasis f g xs - prepend (f x) (boundary (prismBasis f g xs))) +
              (prismBasis f g xs -
                (prepend (f x) (prepend (g x) (mapVertices g (boundaryBasis xs))) -
                  prepend (f x) (prism f g (boundaryBasis xs)))) =
            basis (g x :: List.map g xs) - prepend (f x) (basis (List.map g xs)) +
              (prepend (f x) (boundary (prismBasis f g xs)) +
                prepend (f x) (prism f g (boundaryBasis xs))) := by module
        _ = basis (g x :: List.map g xs) - prepend (f x) (basis (List.map g xs)) +
              (prepend (f x) (basis (List.map g xs)) -
                prepend (f x) (basis (List.map f xs))) := by rw [ih'']
        _ = basis (g x :: List.map g xs) - prepend (f x) (basis (List.map f xs)) := by
          module

theorem boundary_prism_add_prism_boundary (f g : α → β) (c : Chain α) :
    boundary (prism f g c) + prism f g (boundary c) =
      mapVertices g c - mapVertices f c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      simp only [map_add]
      calc
        boundary (prism f g c) + boundary (prism f g d) +
              (prism f g (boundary c) + prism f g (boundary d)) =
            (boundary (prism f g c) + prism f g (boundary c)) +
              (boundary (prism f g d) + prism f g (boundary d)) := by module
        _ = (mapVertices g c - mapVertices f c) +
              (mapVertices g d - mapVertices f d) := by rw [hc, hd]
        _ = mapVertices g c + mapVertices g d -
              (mapVertices f c + mapVertices f d) := by module
  | single l z =>
    rw [show Finsupp.single l z = z • basis l by simp [basis]]
    simp only [map_smul]
    have h := boundary_prism_add_prism_boundary_basis f g l
    calc
      z • boundary (prism f g (basis l)) +
          z • prism f g (boundary (basis l)) =
        z • (boundary (prism f g (basis l)) +
          prism f g (boundary (basis l))) := by module
      _ = z • (mapVertices g (basis l) - mapVertices f (basis l)) := by rw [h]
      _ = z • mapVertices g (basis l) - z • mapVertices f (basis l) := by module

/- Fresh-join contraction: J is the operation A |-> A union {fresh}; v is
the fresh singleton. -/
def freshFill (v : α) (J : α → α) : Chain α →ₗ[ℤ] Chain α :=
  cone v J - prism id J

theorem boundary_freshFill_add_freshFill_boundary
    (v : α) (J : α → α) (c : Chain α) :
    boundary (freshFill v J c) + freshFill v J (boundary c) = c := by
  rw [show freshFill v J c = cone v J c - prism id J c by rfl]
  rw [show freshFill v J (boundary c) =
      cone v J (boundary c) - prism id J (boundary c) by rfl]
  have hc := boundary_cone v J c
  have hp := boundary_prism_add_prism_boundary id J c
  simp only [map_sub]
  simp only [mapVertices_id_apply] at hp
  calc
    boundary (cone v J c) - boundary (prism id J c) +
        (cone v J (boundary c) - prism id J (boundary c)) =
      (boundary (cone v J c) + cone v J (boundary c)) -
        (boundary (prism id J c) + prism id J (boundary c)) := by module
    _ = mapVertices J c - (mapVertices J c - c) := by rw [hc, hp]
    _ = c := by module

theorem boundary_freshFill_of_cycle
    (v : α) (J : α → α) (c : Chain α) (hc : boundary c = 0) :
    boundary (freshFill v J c) = c := by
  have h := boundary_freshFill_add_freshFill_boundary v J c
  simpa [hc] using h

/- Strict order-complex flags. -/

/- The group action on chains is just pointwise action on flag vertices. -/
section Action

variable (G : Type*) [Group G] [MulAction G α]

def act (g : G) : Chain α →ₗ[ℤ] Chain α :=
  mapVertices (g • ·)

@[simp] theorem act_basis (g : G) (l : List α) :
    act G g (basis l) = basis (l.map (g • ·)) := by
  simp [act]

end Action

/- Abstract recursion underlying the generalized-sphere chains.  It is
stated for arbitrary alternating operators; the concrete operators are
tau and norm on cyclic group chains. -/
section Recursion

variable (A B F : Chain α →ₗ[ℤ] Chain α)

end Recursion

end

end SourceFlags

end

section

/-!
A concrete finite-chain model of the free `ZMod p`-sphere carried by the
order complex of nonzero signed vectors.  The chains constructed below are
the standard chains for the periodic cyclic resolution: their boundaries
alternate between `tau = sigma - 1` and the group norm.
-/

namespace SignedSphere

open scoped BigOperators
open SourceFlags ZpTuckerScratch

noncomputable section

variable {α β : Type*}

/-- A chain is supported on `P` when every basis list with nonzero
coefficient satisfies `P`. -/
def Supported (P : List α → Prop) (c : Chain α) : Prop :=
  ∀ l, c l ≠ 0 → P l

theorem Supported.mono {P Q : List α → Prop} {c : Chain α}
    (hc : Supported P c) (hPQ : ∀ l, P l → Q l) : Supported Q c := by
  intro l hl
  exact hPQ l (hc l hl)

theorem supported_zero (P : List α → Prop) : Supported P (0 : Chain α) := by
  intro l hl
  simp at hl

theorem supported_basis {P : List α → Prop} {l : List α} (hl : P l) :
    Supported P (basis l) := by
  intro k hk
  by_cases hkl : k = l
  · simpa [hkl] using hl
  · simp [basis, hkl] at hk

theorem supported_add {P : List α → Prop} {c d : Chain α}
    (hc : Supported P c) (hd : Supported P d) : Supported P (c + d) := by
  intro l hl
  by_cases hcl : c l = 0
  · apply hd l
    intro hdl
    apply hl
    simp [hcl, hdl]
  · exact hc l hcl

theorem supported_neg {P : List α → Prop} {c : Chain α}
    (hc : Supported P c) : Supported P (-c) := by
  intro l hl
  apply hc l
  intro h
  apply hl
  simp [h]

theorem supported_sub {P : List α → Prop} {c d : Chain α}
    (hc : Supported P c) (hd : Supported P d) : Supported P (c - d) := by
  exact supported_add hc (supported_neg hd)

theorem supported_sum {ι : Type*} {P : List α → Prop} {s : Finset ι}
    {c : ι → Chain α} (hc : ∀ i ∈ s, Supported P (c i)) :
    Supported P (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_zero P
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact supported_add (hc a (by simp)) (ih (fun i hi => hc i (by simp [hi])))

/-- Support propagation through a linear map specified on the list basis. -/
theorem supported_linearOfBasis {P : List α → Prop} {Q : List β → Prop}
    (f : List α → Chain β)
    (hf : ∀ l, P l → Supported Q (f l)) {c : Chain α}
    (hc : Supported P c) : Supported Q (linearOfBasis f c) := by
  classical
  intro k hk
  have hkmem : k ∈ (linearOfBasis f c).support := Finsupp.mem_support_iff.mpr hk
  rw [linearOfBasis, Finsupp.lift_apply] at hkmem
  have hsub := Finsupp.support_sum (f := c)
      (g := fun l z => z • f l)
  have hkU := hsub hkmem
  simp only [Finset.mem_biUnion] at hkU
  obtain ⟨l, hlc, hkl⟩ := hkU
  have hlP : P l := hc l (Finsupp.mem_support_iff.mp hlc)
  apply hf l hlP k
  have hz : c l • f l k ≠ 0 := Finsupp.mem_support_iff.mp hkl
  intro hzero
  apply hz
  simp [hzero]

theorem supported_mapVertices {P : List α → Prop} {Q : List β → Prop}
    (f : α → β) (hf : ∀ l, P l → Q (l.map f)) {c : Chain α}
    (hc : Supported P c) : Supported Q (mapVertices f c) := by
  simpa [mapVertices, mapLists] using
    (supported_linearOfBasis (fun l => basis (l.map f))
      (fun l hl => supported_basis (hf l hl)) hc)

theorem supported_prepend {P Q : List α → Prop} (x : α)
    (hx : ∀ l, P l → Q (x :: l)) {c : Chain α} (hc : Supported P c) :
    Supported Q (prepend x c) := by
  simpa [prepend, mapLists] using
    (supported_linearOfBasis (fun l => basis (x :: l))
      (fun l hl => supported_basis (hx l hl)) hc)

/-! ## Signed vertices and a fresh-coordinate join -/

abbrev Vertex (p n : ℕ) := NonzeroSignedVector p n
abbrev SChain (p n : ℕ) := Chain (Vertex p n)

def rawUnit {p n : ℕ} (q : Fin n) (a : ZMod p) : SignedVector p n :=
  fun j => if j = q then some a else none

@[simp] theorem rawUnit_same {p n : ℕ} (q : Fin n) (a : ZMod p) :
    rawUnit q a q = some a := by simp [rawUnit]

@[simp] theorem rawUnit_ne {p n : ℕ} {q j : Fin n} (h : j ≠ q) (a : ZMod p) :
    rawUnit q a j = none := by simp [rawUnit, h]

def unit {p n : ℕ} (q : Fin n) (a : ZMod p) : Vertex p n :=
  ⟨rawUnit q a, ⟨q, by simp⟩⟩

def rawAdjoin {p n : ℕ} (q : Fin n) (a : ZMod p)
    (x : SignedVector p n) : SignedVector p n :=
  fun j => if j = q then some a else x j

@[simp] theorem rawAdjoin_same {p n : ℕ} (q : Fin n) (a : ZMod p)
    (x : SignedVector p n) : rawAdjoin q a x q = some a := by
  simp [rawAdjoin]

@[simp] theorem rawAdjoin_ne {p n : ℕ} {q j : Fin n} (h : j ≠ q)
    (a : ZMod p) (x : SignedVector p n) : rawAdjoin q a x j = x j := by
  simp [rawAdjoin, h]

def adjoin {p n : ℕ} (q : Fin n) (a : ZMod p) (x : Vertex p n) : Vertex p n :=
  ⟨rawAdjoin q a x.1, ⟨q, by simp⟩⟩

def FreshAt {p n : ℕ} (q : Fin n) (x : Vertex p n) : Prop := x.1 q = none

theorem le_adjoin_of_fresh {p n : ℕ} {q : Fin n} {a : ZMod p} {x : Vertex p n}
    (hx : FreshAt q x) : x ≤ adjoin q a x := by
  intro j g hj
  by_cases h : j = q
  · subst j
    rw [hx] at hj
    contradiction
  · simpa [adjoin, rawAdjoin, h] using hj

theorem lt_adjoin_of_fresh {p n : ℕ} {q : Fin n} {a : ZMod p} {x : Vertex p n}
    (hx : FreshAt q x) : x < adjoin q a x := by
  refine lt_of_le_of_ne (le_adjoin_of_fresh hx) ?_
  intro heq
  have hq := congrArg (fun z : Vertex p n => z.1 q) heq
  simp only [adjoin, rawAdjoin_same] at hq
  rw [hx] at hq
  contradiction

theorem unit_le_adjoin {p n : ℕ} (q : Fin n) (a : ZMod p) (x : Vertex p n) :
    unit q a ≤ adjoin q a x := by
  intro j g hj
  by_cases h : j = q
  · subst j
    simpa [unit, adjoin] using hj
  · simp [unit, rawUnit, h] at hj

theorem unit_lt_adjoin_of_fresh {p n : ℕ} {q : Fin n} {a : ZMod p}
    {x : Vertex p n} (hx : FreshAt q x) : unit q a < adjoin q a x := by
  refine lt_of_le_of_ne (unit_le_adjoin q a x) ?_
  intro heq
  obtain ⟨j, hj⟩ := x.2
  have hjq : j ≠ q := by
    intro h
    subst j
    exact hj hx
  have hval := congrArg (fun z : Vertex p n => z.1 j) heq
  simp [unit, adjoin, rawUnit, rawAdjoin, hjq] at hval
  exact hj hval.symm

theorem adjoin_mono {p n : ℕ} (q : Fin n) (a : ZMod p)
    {x y : Vertex p n} (hxy : x ≤ y) : adjoin q a x ≤ adjoin q a y := by
  intro j g hj
  by_cases h : j = q
  · subst j
    simpa [adjoin] using hj
  · simpa [adjoin, rawAdjoin, h] using hxy j g (by simpa [adjoin, rawAdjoin, h] using hj)

theorem adjoin_injective_on_fresh {p n : ℕ} (q : Fin n) (a : ZMod p)
    {x y : Vertex p n} (hx : FreshAt q x) (hy : FreshAt q y)
    (h : adjoin q a x = adjoin q a y) : x = y := by
  apply Subtype.ext
  funext j
  by_cases hj : j = q
  · subst j
    exact hx.trans hy.symm
  · have hv := congrArg (fun z : Vertex p n => z.1 j) h
    simpa [adjoin, rawAdjoin, hj] using hv

theorem adjoin_lt_adjoin {p n : ℕ} (q : Fin n) (a : ZMod p)
    {x y : Vertex p n} (hx : FreshAt q x) (hy : FreshAt q y) (hxy : x < y) :
    adjoin q a x < adjoin q a y := by
  refine lt_of_le_of_ne (adjoin_mono q a hxy.le) ?_
  exact fun h => hxy.ne (adjoin_injective_on_fresh q a hx hy h)

theorem lt_adjoin_of_lt {p n : ℕ} (q : Fin n) (a : ZMod p)
    {x y : Vertex p n} (hy : FreshAt q y) (hxy : x < y) :
    x < adjoin q a y :=
  lt_of_lt_of_le hxy (le_adjoin_of_fresh hy)

def IsStrictFlag {p n : ℕ} (l : List (Vertex p n)) : Prop :=
  l.Pairwise (· < ·)

def AllFresh {p n : ℕ} (q : Fin n) (l : List (Vertex p n)) : Prop :=
  ∀ x ∈ l, FreshAt q x

def RaisedFrom {p n : ℕ} (q : Fin n) (a : ZMod p)
    (l : List (Vertex p n)) (z : Vertex p n) : Prop :=
  z ∈ l ∨ ∃ x ∈ l, z = adjoin q a x

def MixedFlag {p n : ℕ} (q : Fin n) (a : ZMod p)
    (source out : List (Vertex p n)) : Prop :=
  IsStrictFlag out ∧ ∀ z ∈ out, RaisedFrom q a source z

theorem pairwise_adjoin {p n : ℕ} (q : Fin n) (a : ZMod p)
    {l : List (Vertex p n)} (hflag : IsStrictFlag l) (hfresh : AllFresh q l) :
    IsStrictFlag (l.map (adjoin q a)) := by
  rw [IsStrictFlag, List.pairwise_map]
  apply hflag.imp_of_mem
  intro x y hx hy hxy
  exact adjoin_lt_adjoin q a (hfresh x hx) (hfresh y hy) hxy

/-- The actual descriptor for filler terms also admits the new cone vertex. -/
def FillVertex {p n : ℕ} (q : Fin n) (a : ZMod p)
    (l : List (Vertex p n)) (z : Vertex p n) : Prop :=
  z = unit q a ∨ RaisedFrom q a l z

def FilledFlag {p n : ℕ} (q : Fin n) (a : ZMod p)
    (source out : List (Vertex p n)) : Prop :=
  IsStrictFlag out ∧ ∀ z ∈ out, FillVertex q a source z

theorem coneList_filled {p n : ℕ} (q : Fin n) (a : ZMod p)
    {l : List (Vertex p n)} (hflag : IsStrictFlag l) (hfresh : AllFresh q l) :
    FilledFlag q a l (unit q a :: l.map (adjoin q a)) := by
  constructor
  · rw [IsStrictFlag, List.pairwise_cons]
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact unit_lt_adjoin_of_fresh (hfresh x hx)
    · exact pairwise_adjoin q a hflag hfresh
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

theorem prismBasis_filled {p n : ℕ} (q : Fin n) (a : ZMod p)
    {l : List (Vertex p n)} (hflag : IsStrictFlag l) (hfresh : AllFresh q l) :
    Supported (MixedFlag q a l) (prism id (adjoin q a) (basis l)) := by
  induction l with
  | nil =>
      simp [prismBasis, supported_zero]
  | cons x xs ih =>
      have hpair := List.pairwise_cons.mp hflag
      have hxxs : ∀ z ∈ xs, x < z := hpair.1
      have hxsflag : IsStrictFlag xs := hpair.2
      have hxfresh : FreshAt q x := hfresh x (by simp)
      have hxsfresh : AllFresh q xs := by
        intro z hz
        exact hfresh z (by simp [hz])
      rw [prism_basis, prismBasis_cons]
      apply supported_sub
      · apply supported_basis
        constructor
        · rw [IsStrictFlag, List.pairwise_cons]
          constructor
          · intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact lt_adjoin_of_fresh hxfresh
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              exact lt_adjoin_of_lt q a (hxsfresh w hw) (hxxs w hw)
          · rw [List.pairwise_cons]
            constructor
            · intro z hz
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              exact adjoin_lt_adjoin q a hxfresh (hxsfresh w hw) (hxxs w hw)
            · exact pairwise_adjoin q a hxsflag hxsfresh
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Or.inl (by simp)
          · rcases hz with rfl | hz
            · exact Or.inr ⟨x, by simp, rfl⟩
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              exact Or.inr ⟨w, by simp [hw], rfl⟩
      · have hrec := ih hxsflag hxsfresh
        rw [show prismBasis id (adjoin q a) xs =
          prism id (adjoin q a) (basis xs) by simp]
        simp only [id_eq]
        apply supported_prepend
          (P := MixedFlag q a xs) (Q := MixedFlag q a (x :: xs)) x _ hrec
        intro out hout
        constructor
        · rw [IsStrictFlag, List.pairwise_cons]
          constructor
          · intro z hz
            rcases hout.2 z hz with hzorig | ⟨w, hw, rfl⟩
            · exact hxxs z hzorig
            · exact lt_adjoin_of_lt q a (hxsfresh w hw) (hxxs w hw)
          · exact hout.1
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Or.inl (by simp)
          · rcases hout.2 z hz with hzorig | ⟨w, hw, rfl⟩
            · exact Or.inl (by simp [hzorig])
            · exact Or.inr ⟨w, by simp [hw], rfl⟩

theorem freshFill_basis_filled {p n : ℕ} (q : Fin n) (a : ZMod p)
    {l : List (Vertex p n)} (hflag : IsStrictFlag l) (hfresh : AllFresh q l) :
    Supported (FilledFlag q a l)
      (freshFill (unit q a) (adjoin q a) (basis l)) := by
  rw [show freshFill (unit q a) (adjoin q a) (basis l) =
      cone (unit q a) (adjoin q a) (basis l) -
        prism id (adjoin q a) (basis l) by rfl]
  apply supported_sub
  · simpa [cone] using supported_basis (coneList_filled q a hflag hfresh)
  · exact (prismBasis_filled q a hflag hfresh).mono
      (fun out hout => ⟨hout.1, fun z hz => Or.inr (hout.2 z hz)⟩)

theorem supported_linearMap {P : List α → Prop} {Q : List β → Prop}
    (L : Chain α →ₗ[ℤ] Chain β)
    (hL : ∀ l, P l → Supported Q (L (basis l))) {c : Chain α}
    (hc : Supported P c) : Supported Q (L c) := by
  have heq_all : ∀ d : Chain α, linearOfBasis (fun l => L (basis l)) d = L d := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single l z =>
        rw [show Finsupp.single l z = z • basis l by simp [basis]]
        simp
  rw [← heq_all c]
  exact supported_linearOfBasis (fun l => L (basis l)) hL hc

theorem freshFill_supported {p n : ℕ} (q : Fin n) (a : ZMod p)
    {P : List (Vertex p n) → Prop} {c : SChain p n}
    (hc : Supported P c)
    (hgood : ∀ l, P l → IsStrictFlag l ∧ AllFresh q l) :
    Supported (fun out => IsStrictFlag out ∧
      ∃ source, P source ∧ ∀ z ∈ out, FillVertex q a source z)
      (freshFill (unit q a) (adjoin q a) c) := by
  apply supported_linearMap (P := P)
    (Q := fun out => IsStrictFlag out ∧
      ∃ source, P source ∧ ∀ z ∈ out, FillVertex q a source z)
    (freshFill (unit q a) (adjoin q a)) _ hc
  intro l hl
  have hfill := freshFill_basis_filled q a (hgood l hl).1 (hgood l hl).2
  exact hfill.mono (fun out hout => ⟨hout.1, l, hl, hout.2⟩)

/-! ## The cyclic operators -/

@[simp] theorem vertex_shift_zero {p n : ℕ} (x : Vertex p n) : x.shift 0 = x := by
  apply Subtype.ext
  exact SignedVector.shift_zero x.1

@[simp] theorem vertex_shift_add {p n : ℕ} (a b : ZMod p) (x : Vertex p n) :
    (x.shift b).shift a = x.shift (a + b) := by
  apply Subtype.ext
  exact SignedVector.shift_add a b x.1

theorem vertex_shift_lt {p n : ℕ} (a : ZMod p) {x y : Vertex p n} (hxy : x < y) :
    x.shift a < y.shift a := by
  refine lt_of_le_of_ne (NonzeroSignedVector.shift_mono hxy.le a) ?_
  intro heq
  have hback := congrArg (fun z : Vertex p n => z.shift (-a)) heq
  simp only [vertex_shift_add, neg_add_cancel, vertex_shift_zero] at hback
  exact hxy.ne hback

def shiftChain {p n : ℕ} (a : ZMod p) : SChain p n →ₗ[ℤ] SChain p n :=
  mapVertices (NonzeroSignedVector.shift a)

@[simp] theorem shiftChain_zero {p n : ℕ} (c : SChain p n) : shiftChain 0 c = c := by
  have hshift : (NonzeroSignedVector.shift (0 : ZMod p) : Vertex p n → Vertex p n) = id := by
    funext x
    exact vertex_shift_zero x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • basis l by simp [basis]]
      simp [shiftChain, hshift]

theorem shiftChain_add {p n : ℕ} (a b : ZMod p) (c : SChain p n) :
    shiftChain a (shiftChain b c) = shiftChain (a + b) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • basis l by simp [basis]]
      simp [shiftChain, List.map_map, Function.comp_def, vertex_shift_add]

def tau {p n : ℕ} : SChain p n →ₗ[ℤ] SChain p n :=
  shiftChain 1 - LinearMap.id

def norm {p n : ℕ} [NeZero p] : SChain p n →ₗ[ℤ] SChain p n :=
  ∑ a : ZMod p, shiftChain a

theorem boundary_shiftChain {p n : ℕ} (a : ZMod p) (c : SChain p n) :
    boundary (shiftChain a c) = shiftChain a (boundary c) :=
  boundary_mapVertices _ _

theorem boundary_tau {p n : ℕ} (c : SChain p n) :
    boundary (tau c) = tau (boundary c) := by
  simp [tau, boundary_shiftChain]

theorem boundary_norm {p n : ℕ} [NeZero p] (c : SChain p n) :
    boundary (norm c) = norm (boundary c) := by
  simp [norm, boundary_shiftChain]

theorem sum_shiftChain_add_left {p n : ℕ} [NeZero p]
    (b : ZMod p) (c : SChain p n) :
    (∑ a : ZMod p, shiftChain (b + a) c) = ∑ a : ZMod p, shiftChain a c := by
  exact Fintype.sum_equiv (Equiv.addLeft b)
    (fun a => shiftChain (b + a) c) (fun a => shiftChain a c) (fun _ => rfl)

theorem sum_shiftChain_add_right {p n : ℕ} [NeZero p]
    (b : ZMod p) (c : SChain p n) :
    (∑ a : ZMod p, shiftChain (a + b) c) = ∑ a : ZMod p, shiftChain a c := by
  exact Fintype.sum_equiv (Equiv.addRight b)
    (fun a => shiftChain (a + b) c) (fun a => shiftChain a c) (fun _ => rfl)

theorem tau_norm {p n : ℕ} [NeZero p] (c : SChain p n) : tau (norm c) = 0 := by
  rw [tau, norm]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply]
  rw [map_sum]
  simp_rw [shiftChain_add]
  rw [sum_shiftChain_add_left]
  simp

theorem norm_tau {p n : ℕ} [NeZero p] (c : SChain p n) : norm (tau c) = 0 := by
  rw [norm, tau]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    shiftChain_add]
  rw [sum_shiftChain_add_right]
  simp

theorem shiftChain_supported {p n : ℕ} (a : ZMod p)
    {P : Vertex p n → Prop} {c : SChain p n}
    (hc : Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) c)
    (hP : ∀ x, P x → P (x.shift a)) :
    Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) (shiftChain a c) := by
  apply supported_mapVertices
    (P := fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x)
    (Q := fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x)
    (NonzeroSignedVector.shift a) _ hc
  intro l hl
  constructor
  · rw [IsStrictFlag, List.pairwise_map]
    exact hl.1.imp (vertex_shift_lt a)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hP x (hl.2 x hx)

theorem tau_supported {p n : ℕ} {P : Vertex p n → Prop} {c : SChain p n}
    (hc : Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) c)
    (hP : ∀ x, P x → P (x.shift (1 : ZMod p))) :
    Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) (tau c) := by
  exact supported_sub (shiftChain_supported 1 hc hP) hc

theorem norm_supported {p n : ℕ} [NeZero p] {P : Vertex p n → Prop} {c : SChain p n}
    (hc : Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) c)
    (hP : ∀ a x, P x → P (x.shift a)) :
    Supported (fun l => IsStrictFlag l ∧ ∀ x ∈ l, P x) (norm c) := by
  rw [norm]
  simp only [LinearMap.sum_apply]
  exact supported_sum (s := Finset.univ) (c := fun a => shiftChain a c)
    (fun a _ => shiftChain_supported a hc (hP a))

/-! ## Recursive sphere chains -/

/-- A signed vector is supported in the first `d` coordinates. -/
def Below {p n : ℕ} (d : ℕ) (x : Vertex p n) : Prop :=
  ∀ q : Fin n, d ≤ q.val → x.1 q = none

def GoodFlag {p n : ℕ} (d : ℕ) (l : List (Vertex p n)) : Prop :=
  IsStrictFlag l ∧ ∀ x ∈ l, Below d x

theorem below_mono {p n d e : ℕ} {x : Vertex p n} (hde : d ≤ e)
    (hx : Below d x) : Below e x := by
  intro q hq
  exact hx q (hde.trans hq)

theorem below_shift {p n d : ℕ} {x : Vertex p n} (hx : Below d x) (a : ZMod p) :
    Below d (x.shift a) := by
  intro q hq
  rw [NonzeroSignedVector.coe_shift, SignedVector.shift_apply, hx q hq]
  rfl

theorem unit_below_succ {p n d : ℕ} (q : Fin n) (hq : q.val = d) (a : ZMod p) :
    Below (d + 1) (unit q a) := by
  intro r hr
  have hrq : r ≠ q := by
    intro h
    subst r
    omega
  simp [unit, rawUnit, hrq]

theorem adjoin_below_succ {p n d : ℕ} (q : Fin n) (hq : q.val = d) (a : ZMod p)
    {x : Vertex p n} (hx : Below d x) : Below (d + 1) (adjoin q a x) := by
  intro r hr
  have hrq : r ≠ q := by
    intro h
    subst r
    omega
  rw [show (adjoin q a x : SignedVector p n) r = x.1 r by
    simp [adjoin, rawAdjoin, hrq]]
  exact hx r (by omega)

theorem fill_below_supported {p n d : ℕ} (q : Fin n) (hq : q.val = d)
    (a : ZMod p) {c : SChain p n} (hc : Supported (GoodFlag d) c) :
    Supported (GoodFlag (d + 1)) (freshFill (unit q a) (adjoin q a) c) := by
  have hf := freshFill_supported q a hc (fun l hl => by
    refine ⟨hl.1, ?_⟩
    intro x hx
    exact hl.2 x hx q (by omega))
  apply Supported.mono
    (P := fun out => IsStrictFlag out ∧
      ∃ source, GoodFlag d source ∧ ∀ z ∈ out, FillVertex q a source z)
    (Q := GoodFlag (d + 1)) hf
  intro out hout
  constructor
  · exact hout.1
  · obtain ⟨source, hsource, hverts⟩ := hout.2
    intro z hz
    rcases hverts z hz with rfl | hzraised
    · exact unit_below_succ q hq a
    · rcases hzraised with hzorig | ⟨x, hx, rfl⟩
      · exact below_mono (by omega) (hsource.2 z hzorig)
      · exact adjoin_below_succ q hq a (hsource.2 x hx)

/-- The differential used at positive degree in the periodic cyclic
resolution: `tau` in odd degree and the norm in even degree. -/
def periodicOp {p n : ℕ} [NeZero p] (i : ℕ) : SChain p n →ₗ[ℤ] SChain p n :=
  if i % 2 = 1 then tau else norm

theorem periodicOp_supported {p n d : ℕ} [NeZero p] (i : ℕ) {c : SChain p n}
    (hc : Supported (GoodFlag d) c) : Supported (GoodFlag d) (periodicOp i c) := by
  have hshift : ∀ (a : ZMod p) (x : Vertex p n), Below d x → Below d (x.shift a) :=
    fun a x hx => below_shift hx a
  by_cases hi : i % 2 = 1
  · rw [periodicOp, if_pos hi]
    exact tau_supported hc (hshift 1)
  · rw [periodicOp, if_neg hi]
    exact norm_supported hc hshift

theorem periodicOp_next_cycle {p n : ℕ} [NeZero p] (i : ℕ)
    {x y : SChain p n} (hy : boundary y = periodicOp i x) :
    boundary (periodicOp (i + 1) y) = 0 := by
  have hi01 : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
  rcases hi01 with hi | hi
  · have hnext : (i + 1) % 2 = 1 := by omega
    rw [periodicOp, if_pos hnext, boundary_tau, hy, periodicOp, if_neg (by omega)]
    exact tau_norm x
  · have hnext : (i + 1) % 2 ≠ 1 := by omega
    rw [periodicOp, if_neg hnext, boundary_norm, hy, periodicOp, if_pos hi]
    exact norm_tau x

@[simp] theorem shiftChain_empty {p n : ℕ} (a : ZMod p) :
    shiftChain a (basis ([] : List (Vertex p n))) = basis [] := by
  simp [shiftChain]

@[simp] theorem tau_empty {p n : ℕ} :
    tau (basis ([] : List (Vertex p n))) = 0 := by
  simp [tau]

/-- The chain `y i`, defined for all naturals but equal to zero beyond the
ambient dimension.  At a valid successor degree it fills the alternating
cyclic boundary using coordinate `i+1`. -/
def y (p n : ℕ) [NeZero p] : ℕ → SChain p n
  | 0 => if h : 0 < n then basis [unit ⟨0, h⟩ 0] else 0
  | i + 1 => if h : i + 1 < n then
      freshFill (unit ⟨i + 1, h⟩ 0) (adjoin ⟨i + 1, h⟩ 0)
        (periodicOp (i + 1) (y p n i))
    else 0

theorem y_zero {p n : ℕ} [NeZero p] (hn : 0 < n) :
    y p n 0 = basis [unit ⟨0, hn⟩ 0] := by
  simp [y, hn]

theorem y_succ {p n : ℕ} [NeZero p] {i : ℕ} (hi : i + 1 < n) :
    y p n (i + 1) =
      freshFill (unit ⟨i + 1, hi⟩ 0) (adjoin ⟨i + 1, hi⟩ 0)
        (periodicOp (i + 1) (y p n i)) := by
  simp [y, hi]

/-- The degree-zero chain has augmentation one.  In the augmented complex
this is exactly the assertion that its boundary is the empty simplex. -/
theorem boundary_y_zero {p n : ℕ} [NeZero p] (hn : 0 < n) :
    boundary (y p n 0) = basis ([] : List (Vertex p n)) := by
  rw [y_zero hn]
  simp [boundaryBasis]

/-- Boundary recurrence for all valid positive degrees. -/
theorem boundary_y_succ {p n : ℕ} [NeZero p] {i : ℕ} (hi : i + 1 < n) :
    boundary (y p n (i + 1)) = periodicOp (i + 1) (y p n i) := by
  induction i with
  | zero =>
      rw [y_succ hi]
      apply boundary_freshFill_of_cycle
      rw [periodicOp, if_pos (by decide), boundary_tau, boundary_y_zero (by omega)]
      exact tau_empty
  | succ i ih =>
      rw [y_succ hi]
      apply boundary_freshFill_of_cycle
      apply periodicOp_next_cycle (i + 1)
      exact ih (by omega)

/-- Every basis list occurring in `y i` is a strict flag and is supported
in the first `i+1` coordinates. -/
theorem y_supported_good {p n : ℕ} [NeZero p] {i : ℕ} (hi : i < n) :
    Supported (GoodFlag (i + 1)) (y p n i) := by
  induction i with
  | zero =>
      rw [y_zero hi]
      apply supported_basis
      constructor
      · simp [IsStrictFlag]
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst x
        exact unit_below_succ ⟨0, hi⟩ rfl 0
  | succ i ih =>
      rw [y_succ hi]
      apply fill_below_supported ⟨i + 1, hi⟩ rfl 0
      exact periodicOp_supported (i + 1) (ih (by omega))

end

end SignedSphere

end

section

namespace SignedSphere

open SourceFlags ZpTuckerScratch

noncomputable section

variable {α β : Type*}

def BoundaryTerm (l q : List α) : Prop :=
  q.Sublist l ∧ q.length + 1 = l.length

theorem boundaryBasis_supported_terms (l : List α) :
    Supported (BoundaryTerm l) (boundaryBasis l) := by
  induction l with
  | nil => exact supported_zero _
  | cons x xs ih =>
      apply supported_sub
      · exact supported_basis
          ⟨List.Sublist.cons _ (List.Sublist.refl xs), by simp⟩
      · apply supported_linearOfBasis
          (P := BoundaryTerm xs) (Q := BoundaryTerm (x :: xs))
          (fun q => basis (x :: q))
        · intro q hq
          exact supported_basis
            ⟨hq.1.cons_cons x, by simp [hq.2]⟩
        · exact ih

def ExactStrictFlag {p n : ℕ} (k : ℕ) (l : List (Vertex p n)) : Prop :=
  IsStrictFlag l ∧ l.length = k

theorem prismBasis_supported_length (f : α → β) (g : α → β) (l : List α) :
    Supported (fun q : List β => q.length = l.length + 1)
      (prism f g (basis l)) := by
  induction l with
  | nil => simp [prismBasis, supported_zero]
  | cons x xs ih =>
      rw [prism_basis, prismBasis_cons]
      apply supported_sub
      · exact supported_basis (by simp)
      · rw [show prismBasis f g xs = prism f g (basis xs) by simp]
        apply supported_prepend
            (P := fun q : List β => q.length = xs.length + 1)
            (Q := fun q : List β => q.length = (x :: xs).length + 1) (f x)
        · intro q hq
          simp [hq]
        · exact ih

theorem freshFill_basis_supported_length (v : α) (J : α → α) (l : List α) :
    Supported (fun q : List α => q.length = l.length + 1)
      (freshFill v J (basis l)) := by
  rw [show freshFill v J (basis l) =
      cone v J (basis l) - prism id J (basis l) by rfl]
  apply supported_sub
  · simpa [cone] using
      (supported_basis (P := fun q : List α => q.length = l.length + 1) (by simp))
  · exact prismBasis_supported_length id J l

def FreshExactFlag {p n : ℕ} (q : Fin n) (k : ℕ)
    (l : List (Vertex p n)) : Prop :=
  ExactStrictFlag k l ∧ AllFresh q l

theorem freshFill_supported_exact {p n k : ℕ} (q : Fin n) (a : ZMod p)
    {c : SChain p n} (hc : Supported (FreshExactFlag q k) c) :
    Supported (ExactStrictFlag (k + 1))
      (freshFill (unit q a) (adjoin q a) c) := by
  apply supported_linearMap
    (P := FreshExactFlag q k) (Q := ExactStrictFlag (k + 1))
    (freshFill (unit q a) (adjoin q a)) _ hc
  intro l hl out hout
  have hfill := freshFill_basis_filled q a hl.1.1 hl.2 out hout
  have hlength := freshFill_basis_supported_length
    (unit q a) (adjoin q a) l out hout
  have hlk : l.length = k := hl.1.2
  exact ⟨hfill.1, by omega⟩

theorem shiftChain_supported_exact {p n k : ℕ} (a : ZMod p) {c : SChain p n}
    (hc : Supported (ExactStrictFlag k) c) :
    Supported (ExactStrictFlag k) (shiftChain a c) := by
  apply supported_mapVertices
    (P := ExactStrictFlag k) (Q := ExactStrictFlag k)
    (NonzeroSignedVector.shift a) _ hc
  intro l hl
  constructor
  · rw [IsStrictFlag, List.pairwise_map]
    exact hl.1.imp (vertex_shift_lt a)
  · simp [hl.2]

theorem tau_supported_exact {p n k : ℕ} {c : SChain p n}
    (hc : Supported (ExactStrictFlag k) c) :
    Supported (ExactStrictFlag k) (tau c) := by
  exact supported_sub (shiftChain_supported_exact 1 hc) hc

theorem norm_supported_exact {p n k : ℕ} [NeZero p] {c : SChain p n}
    (hc : Supported (ExactStrictFlag k) c) :
    Supported (ExactStrictFlag k) (norm c) := by
  rw [norm]
  simp only [LinearMap.sum_apply]
  exact supported_sum (s := Finset.univ) (c := fun a => shiftChain a c)
    (fun a _ => shiftChain_supported_exact a hc)

theorem periodicOp_supported_exact {p n k : ℕ} [NeZero p] (i : ℕ)
    {c : SChain p n} (hc : Supported (ExactStrictFlag k) c) :
    Supported (ExactStrictFlag k) (periodicOp i c) := by
  by_cases hi : i % 2 = 1
  · rw [periodicOp, if_pos hi]
    exact tau_supported_exact hc
  · rw [periodicOp, if_neg hi]
    exact norm_supported_exact hc

/-- The concrete recursive generalized-sphere chain in degree `i` consists
only of strict flags with exactly `i+1` vertices. -/
theorem y_supported_exact {p n : ℕ} [NeZero p] {i : ℕ} (hi : i < n) :
    Supported (ExactStrictFlag (i + 1)) (y p n i) := by
  induction i with
  | zero =>
      rw [y_zero hi]
      exact supported_basis ⟨by simp [IsStrictFlag], by simp⟩
  | succ i ih =>
      rw [y_succ hi]
      apply freshFill_supported_exact ⟨i + 1, hi⟩ 0
      have hexact := periodicOp_supported_exact (i + 1) (ih (by omega))
      have hbase : Supported (GoodFlag (i + 1)) (y p n i) :=
        y_supported_good (p := p) (n := n) (i := i) (by omega)
      have hgood := periodicOp_supported (p := p) (n := n) (d := i + 1)
        (i + 1) hbase
      intro l hl
      constructor
      · exact hexact l hl
      · intro x hx
        exact (hgood l hl).2 x hx ⟨i + 1, hi⟩ (by simp)

end

end SignedSphere

end

section

/-!
Finite oriented simplex chains, implemented as the exterior algebra of the
free module on the vertices.  The exterior-algebra basis is indexed by
`Finset V`; its coordinate module is literally `Finset V →₀ R`.
-/

namespace TargetChains

open scoped BigOperators

universe u v

section Contraction

variable {R M N : Type*} [CommRing R]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

theorem contraction_natural (εM : M →ₗ[R] R) (εN : N →ₗ[R] R)
    (f : M →ₗ[R] N) (hε : εN.comp f = εM) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft εN (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (CliffordAlgebra.contractLeft εM x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp [hx, hy]
  | ι_mul x m hx =>
      rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hx]
      have hm := LinearMap.congr_fun hε m
      simp only [LinearMap.comp_apply] at hm
      rw [hm]
      simp

end Contraction

section FiniteVertices

variable (R : Type*) [CommRing R]
variable (V : Type u) [LinearOrder V]

abbrev OrientedSimplex (q : ℕ) := Set.powersetCard V (q + 1)
abbrev Chain (q : ℕ) := OrientedSimplex V q →₀ R
abbrev FullChain := Finset V →₀ R

noncomputable def vertexBasis : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne

noncomputable def exteriorBasis :
    Module.Basis (Finset V) R (ExteriorAlgebra R (V →₀ R)) :=
  (vertexBasis R V).ExteriorAlgebra

noncomputable def toExterior :
    FullChain R V ≃ₗ[R] ExteriorAlgebra R (V →₀ R) :=
  (exteriorBasis R V).repr.symm

@[simp]
theorem toExterior_single (s : Finset V) (r : R) :
    toExterior R V (Finsupp.single s r) = r • exteriorBasis R V s := by
  simp [toExterior]

noncomputable def augmentation : (V →₀ R) →ₗ[R] R :=
  Finsupp.lsum R (fun _ => LinearMap.id)

noncomputable def exteriorContraction :
    ExteriorAlgebra R (V →₀ R) →ₗ[R] ExteriorAlgebra R (V →₀ R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (V →₀ R)))
    (augmentation R V)

omit [LinearOrder V] in
@[simp]
theorem augmentation_single (v : V) (r : R) :
    augmentation R V (Finsupp.single v r) = r := by
  simp [augmentation]

noncomputable def boundary : FullChain R V →ₗ[R] FullChain R V :=
  (exteriorBasis R V).repr ∘ₗ
    exteriorContraction R V ∘ₗ
      (exteriorBasis R V).repr.symm

@[simp]
theorem toExterior_boundary (c : FullChain R V) :
    toExterior R V (boundary R V c) =
      exteriorContraction R V (toExterior R V c) := by
  simp [boundary, toExterior]

theorem boundary_boundary (c : FullChain R V) :
    boundary R V (boundary R V c) = 0 := by
  apply (toExterior R V).injective
  rw [map_zero, toExterior_boundary, toExterior_boundary]
  change CliffordAlgebra.contractLeft (augmentation R V)
      (CliffordAlgebra.contractLeft (augmentation R V) (toExterior R V c)) = 0
  exact CliffordAlgebra.contractLeft_contractLeft _ _

/-! Ordinary (non-augmented) chains exclude the empty face.  We realize
them as the kernel of the empty-face coordinate, and explicitly project
away that coordinate after applying the augmented boundary. -/

noncomputable def positiveSubmodule : Submodule R (FullChain R V) :=
  LinearMap.ker (Finsupp.lapply ∅)

noncomputable abbrev PositiveChain := positiveSubmodule R V

noncomputable def positiveInclusion : PositiveChain R V →ₗ[R] FullChain R V :=
  (positiveSubmodule R V).subtype

noncomputable def projectPositive : FullChain R V →ₗ[R] PositiveChain R V where
  toFun c := ⟨c - Finsupp.single ∅ (c ∅), by
    change c ∅ - (Finsupp.single ∅ (c ∅)) ∅ = 0
    simp⟩
  map_add' c d := by
    apply Subtype.ext
    ext s
    by_cases hs : s = ∅
    · subst s; simp
    · simp [hs]
  map_smul' r c := by
    apply Subtype.ext
    ext s
    by_cases hs : s = ∅
    · subst s; simp
    · simp [hs]

@[simp]
theorem projectPositive_coe (c : FullChain R V) :
    (projectPositive R V c : FullChain R V) =
      c - Finsupp.single ∅ (c ∅) := rfl

@[simp]
theorem positiveInclusion_projectPositive (c : FullChain R V) :
    positiveInclusion R V (projectPositive R V c) =
      c - Finsupp.single ∅ (c ∅) := rfl

@[simp]
theorem projectPositive_apply_empty (c : FullChain R V) :
    (projectPositive R V c : FullChain R V) ∅ = 0 := by simp

@[simp]
theorem projectPositive_inclusion (c : PositiveChain R V) :
    projectPositive R V (positiveInclusion R V c) = c := by
  apply Subtype.ext
  rw [projectPositive_coe]
  have hc : (c : FullChain R V) ∅ = 0 := by
    have hc' := c.property
    change Finsupp.lapply ∅ (c : FullChain R V) = 0 at hc'
    simpa using hc'
  change (c : FullChain R V) -
      Finsupp.single (∅ : Finset V) ((c : FullChain R V) ∅) = (c : FullChain R V)
  rw [hc]
  simp

@[simp]
theorem projectPositive_single_empty (r : R) :
    projectPositive R V (Finsupp.single ∅ r) = 0 := by
  apply Subtype.ext
  ext s
  by_cases hs : s = ∅ <;> simp [projectPositive_coe, hs]

theorem boundary_single_empty (r : R) :
    boundary R V (Finsupp.single ∅ r) = 0 := by
  apply (toExterior R V).injective
  rw [map_zero, toExterior_boundary, toExterior_single]
  change CliffordAlgebra.contractLeft (augmentation R V)
      (r • exteriorBasis R V ∅) = 0
  rw [map_smul]
  suffices exteriorBasis R V ∅ = 1 by
    rw [this, CliffordAlgebra.contractLeft_one, smul_zero]
  change (vertexBasis R V).ExteriorAlgebra ∅ = 1
  simp [ExteriorAlgebra.basis_apply]

theorem boundary_projectPositive (c : FullChain R V) :
    boundary R V (positiveInclusion R V (projectPositive R V c)) =
      boundary R V c := by
  rw [positiveInclusion_projectPositive]
  rw [map_sub, boundary_single_empty, sub_zero]

noncomputable def reducedBoundary : PositiveChain R V →ₗ[R] PositiveChain R V :=
  projectPositive R V ∘ₗ boundary R V ∘ₗ positiveInclusion R V

theorem reducedBoundary_reducedBoundary (c : PositiveChain R V) :
    reducedBoundary R V (reducedBoundary R V c) = 0 := by
  apply Subtype.ext
  change (projectPositive R V
    (boundary R V (positiveInclusion R V (projectPositive R V
      (boundary R V (positiveInclusion R V c))))) : FullChain R V) = 0
  rw [boundary_projectPositive, boundary_boundary]
  simp

variable {R V}

noncomputable def vertexMap {W : Type v} [Fintype W] [LinearOrder W] (f : V → W) :
    (V →₀ R) →ₗ[R] (W →₀ R) :=
  Finsupp.lmapDomain R R f

omit [LinearOrder V] in
@[simp]
theorem vertexMap_single {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (v : V) (r : R) :
    vertexMap f (Finsupp.single v r) = Finsupp.single (f v) r := by
  simp [vertexMap]

omit [LinearOrder V] in
theorem augmentation_vertexMap {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) :
    (augmentation R W).comp (vertexMap f) = augmentation R V := by
  ext v
  simp

noncomputable def map {W : Type v} [Fintype W] [LinearOrder W] (f : V → W) :
    FullChain R V →ₗ[R] FullChain R W :=
  (exteriorBasis R W).repr ∘ₗ
    (ExteriorAlgebra.map (vertexMap f)).toLinearMap ∘ₗ
      (exteriorBasis R V).repr.symm

@[simp]
theorem toExterior_map {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (c : FullChain R V) :
    toExterior R W (map f c) =
      ExteriorAlgebra.map (vertexMap f) (toExterior R V c) := by
  simp [map, toExterior]

theorem map_boundary {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (c : FullChain R V) :
    map f (boundary R V c) = boundary R W (map f c) := by
  apply (toExterior R W).injective
  simp only [toExterior_map, toExterior_boundary]
  exact (contraction_natural (augmentation R V) (augmentation R W)
    (vertexMap f) (augmentation_vertexMap f) (toExterior R V c)).symm

theorem map_single_empty {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (r : R) :
    map f (Finsupp.single ∅ r) = Finsupp.single ∅ r := by
  apply (toExterior R W).injective
  rw [toExterior_map, toExterior_single, toExterior_single, map_smul]
  suffices exteriorBasis R V ∅ = 1 ∧ exteriorBasis R W ∅ = 1 by
    rw [this.1, this.2, map_one]
  constructor <;> change (vertexBasis R _).ExteriorAlgebra ∅ = 1 <;>
    simp [ExteriorAlgebra.basis_apply]

theorem projectPositive_map_projectPositive {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (c : FullChain R V) :
    projectPositive R W
        (map f (positiveInclusion R V (projectPositive R V c))) =
      projectPositive R W (map f c) := by
  rw [positiveInclusion_projectPositive]
  rw [map_sub, map_single_empty, map_sub, projectPositive_single_empty]
  exact sub_zero (projectPositive R W (map f c))

noncomputable def reducedMap {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) : PositiveChain R V →ₗ[R] PositiveChain R W :=
  projectPositive R W ∘ₗ map f ∘ₗ positiveInclusion R V

theorem reducedMap_reducedBoundary {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (c : PositiveChain R V) :
    reducedMap f (reducedBoundary R V c) =
      reducedBoundary R W (reducedMap f c) := by
  apply Subtype.ext
  change (projectPositive R W
      (map f (positiveInclusion R V (projectPositive R V
        (boundary R V (positiveInclusion R V c))))) : FullChain R W) =
    projectPositive R W
      (boundary R W (positiveInclusion R W (projectPositive R W
        (map f (positiveInclusion R V c)))))
  rw [projectPositive_map_projectPositive, boundary_projectPositive, map_boundary]

/-! On a basis simplex, `map` is the exterior product of the vertex images.
This is the normalized simplicial map: alternation supplies the sorting sign,
and a repeated image vertex makes the result zero. -/

theorem toExterior_map_single {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (s : Finset V) :
    toExterior R W (map f (Finsupp.single s 1)) =
      ExteriorAlgebra.map (vertexMap f) (exteriorBasis R V s) := by
  simp

end FiniteVertices

end TargetChains

end

section

namespace TargetBridge

open TargetChains

noncomputable section

variable {X V : Type*} [LinearOrder V]

def wedgePrepend (v : V) : FullChain ℤ V →ₗ[ℤ] FullChain ℤ V :=
  (toExterior ℤ V).symm.toLinearMap ∘ₗ
    (LinearMap.mulLeft ℤ (ExteriorAlgebra.ι ℤ (Finsupp.single v 1))) ∘ₗ
      (toExterior ℤ V).toLinearMap

@[simp]
theorem toExterior_wedgePrepend (v : V) (c : FullChain ℤ V) :
    toExterior ℤ V (wedgePrepend v c) =
      ExteriorAlgebra.ι ℤ (Finsupp.single v 1) * toExterior ℤ V c := by
  simp [wedgePrepend]

def labelList (lab : X → V) : List X → FullChain ℤ V
  | [] => (toExterior ℤ V).symm 1
  | x :: xs => wedgePrepend (lab x) (labelList lab xs)

@[simp]
theorem toExterior_labelList_nil (lab : X → V) :
    toExterior ℤ V (labelList lab []) = 1 := by
  simp [labelList]

@[simp]
theorem toExterior_labelList_cons (lab : X → V) (x : X) (xs : List X) :
    toExterior ℤ V (labelList lab (x :: xs)) =
      ExteriorAlgebra.ι ℤ (Finsupp.single (lab x) 1) *
        toExterior ℤ V (labelList lab xs) := by
  simp [labelList]

def labelLists (lab : X → V) : SourceFlags.Chain X →ₗ[ℤ] FullChain ℤ V :=
  (Finsupp.lift (FullChain ℤ V) ℤ (List X)) (labelList lab)

@[simp]
theorem labelLists_basis (lab : X → V) (l : List X) :
    labelLists lab (SourceFlags.basis l) = labelList lab l := by
  simp [labelLists, SourceFlags.basis]

theorem labelLists_prepend (lab : X → V) (x : X) (c : SourceFlags.Chain X) :
    labelLists lab (SourceFlags.prepend x c) =
      wedgePrepend (lab x) (labelLists lab c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • SourceFlags.basis l by
        simp [SourceFlags.basis]]
      simp [labelList]

theorem boundary_labelList (lab : X → V) (l : List X) :
    boundary ℤ V (labelList lab l) =
      labelLists lab (SourceFlags.boundaryBasis l) := by
  induction l with
  | nil =>
      apply (toExterior ℤ V).injective
      simp [labelList, SourceFlags.boundaryBasis, exteriorContraction,
        CliffordAlgebra.contractLeft_one]
  | cons x xs ih =>
      rw [SourceFlags.boundaryBasis_cons, map_sub, labelLists_basis,
        labelLists_prepend]
      apply (toExterior ℤ V).injective
      rw [map_sub, toExterior_boundary, toExterior_labelList_cons,
        toExterior_wedgePrepend]
      change CliffordAlgebra.contractLeft (augmentation ℤ V)
          (ExteriorAlgebra.ι ℤ (Finsupp.single (lab x) 1) *
            toExterior ℤ V (labelList lab xs)) = _
      rw [CliffordAlgebra.contractLeft_ι_mul, augmentation_single, one_smul]
      have ihE := congrArg (toExterior ℤ V) ih
      rw [show CliffordAlgebra.contractLeft (augmentation ℤ V)
          (toExterior ℤ V (labelList lab xs)) =
          toExterior ℤ V (labelLists lab (SourceFlags.boundaryBasis xs)) by
        simpa [exteriorContraction] using ihE]

theorem labelLists_boundary (lab : X → V) (c : SourceFlags.Chain X) :
    boundary ℤ V (labelLists lab c) =
      labelLists lab (SourceFlags.boundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • SourceFlags.basis l by
        simp [SourceFlags.basis]]
      simp only [map_smul, labelLists_basis, SourceFlags.boundary_basis]
      rw [boundary_labelList]

/-! The direct tuple formula requested by the target-chain construction. -/
theorem labelList_eq_ιMulti (lab : X → V) (l : List X) :
    toExterior ℤ V (labelList lab l) =
      ExteriorAlgebra.ιMulti ℤ l.length
        (fun i => Finsupp.single (lab (l.get i)) 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [toExterior_labelList_cons]
      change _ = ExteriorAlgebra.ιMulti ℤ xs.length.succ
        (fun i : Fin xs.length.succ =>
          Finsupp.single (lab ((x :: xs).get i)) 1)
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      congr 1

theorem labelList_eq_zero_of_repeated (lab : X → V) (l : List X)
    (h : ¬ Function.Injective (fun i => lab (l.get i))) :
    labelList lab l = 0 := by
  apply (toExterior ℤ V).injective
  rw [map_zero, labelList_eq_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro hinj
  apply h
  intro i j hij
  apply hinj
  exact congrArg (fun v : V => Finsupp.single v (1 : ℤ)) hij

end

end TargetBridge

end

section

/-!
The positive-dimensional target complex.  The empty finset is deliberately
removed: it is fixed by every vertex permutation and therefore cannot occur
in the free-orbit argument.
-/

namespace PositiveTarget

open TargetChains TargetBridge

noncomputable section

universe u v

variable (R : Type*) [CommRing R]
variable (V : Type u) [LinearOrder V]

abbrev Chain := PositiveChain R V

abbrev boundary : Chain R V →ₗ[R] Chain R V := reducedBoundary R V

theorem boundary_boundary (c : Chain R V) :
    boundary R V (boundary R V c) = 0 :=
  reducedBoundary_reducedBoundary R V c

/-! A vertex is a genuine positive chain, and the truncated boundary drops
its augmented empty-face boundary. -/
theorem iota_single_eq_exteriorBasis_singleton (v : V) :
    ExteriorAlgebra.ι R (Finsupp.single v 1) =
      exteriorBasis R V {v} := by
  change ExteriorAlgebra.ι R (Finsupp.single v 1) =
    (vertexBasis R V).ExteriorAlgebra {v}
  have hb := ExteriorAlgebra.basis_apply_ofCard (vertexBasis R V)
    (s := ({v} : Finset V)) (n := 1) (by simp)
  rw [hb]
  simp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  simp [vertexBasis, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Finset.orderEmbOfFin_singleton]

theorem wedgePrepend_apply_empty (v : V) (c : FullChain ℤ V) :
    TargetBridge.wedgePrepend v c ∅ = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, add_zero]
  | single s z =>
      rw [show Finsupp.single s z = z • Finsupp.single s (1 : ℤ) by
        simp]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      suffices TargetBridge.wedgePrepend v (Finsupp.single s (1 : ℤ)) ∅ = 0 by
        rw [this, mul_zero]
      by_cases hvs : v ∈ s
      · have hprod : exteriorBasis ℤ V {v} * exteriorBasis ℤ V s = 0 := by
          let sv : Set.powersetCard V 1 := ⟨{v}, by simp⟩
          let ss : Set.powersetCard V s.card := ⟨s, rfl⟩
          apply ExteriorAlgebra.basis_mul_of_not_disjoint (vertexBasis ℤ V) sv ss
          simpa [sv, ss, Finset.disjoint_singleton_left]
        have hw : TargetBridge.wedgePrepend v
            (Finsupp.single s (1 : ℤ)) = 0 := by
          apply (toExterior ℤ V).injective
          rw [map_zero, TargetBridge.toExterior_wedgePrepend,
            toExterior_single, one_smul,
            iota_single_eq_exteriorBasis_singleton, hprod]
        rw [hw]
        rfl
      · let sv : Set.powersetCard V 1 := ⟨{v}, by simp⟩
        let ss : Set.powersetCard V s.card := ⟨s, rfl⟩
        have hd : Disjoint sv.val ss.val := by
          simpa [sv, ss, Finset.disjoint_singleton_left]
        let u : Finset V := (Set.powersetCard.disjUnion hd).val
        have hu : u ≠ ∅ := by
          intro hu0
          have hvu : v ∈ u := by
            change v ∈ (Set.powersetCard.disjUnion hd).val
            simp [Set.powersetCard.disjUnion, sv, ss]
          simp [hu0] at hvu
        have hw : TargetBridge.wedgePrepend v
            (Finsupp.single s (1 : ℤ)) =
            (Set.powersetCard.permOfDisjoint hd).sign •
              Finsupp.single u (1 : ℤ) := by
          apply (toExterior ℤ V).injective
          rw [TargetBridge.toExterior_wedgePrepend, toExterior_single, one_smul,
            iota_single_eq_exteriorBasis_singleton]
          change (vertexBasis ℤ V).ExteriorAlgebra sv.val *
              (vertexBasis ℤ V).ExteriorAlgebra ss.val = _
          rw [ExteriorAlgebra.basis_mul_of_disjoint (vertexBasis ℤ V) sv ss hd]
          simp [u, exteriorBasis]
        rw [hw]
        simp [hu]

theorem fullBoundary_singleton (v : V) :
    TargetChains.boundary R V (Finsupp.single {v} 1) =
      Finsupp.single ∅ 1 := by
  apply (toExterior R V).injective
  rw [toExterior_boundary, toExterior_single, toExterior_single]
  rw [← iota_single_eq_exteriorBasis_singleton]
  rw [one_smul]
  change CliffordAlgebra.contractLeft (augmentation R V)
      (ExteriorAlgebra.ι R (Finsupp.single v 1)) =
    (1 : R) • exteriorBasis R V ∅
  rw [show exteriorBasis R V ∅ = 1 by
    change (vertexBasis R V).ExteriorAlgebra ∅ = 1
    simp [ExteriorAlgebra.basis_apply]]
  simp [CliffordAlgebra.contractLeft_ι, augmentation_single]

noncomputable def vertex (v : V) : Chain R V :=
  projectPositive R V (Finsupp.single {v} 1)

@[simp]
theorem boundary_vertex (v : V) :
    boundary R V (vertex R V v) = 0 := by
  apply Subtype.ext
  change (projectPositive R V
    (TargetChains.boundary R V
      (positiveInclusion R V (projectPositive R V
        (Finsupp.single {v} 1)))) : FullChain R V) = 0
  rw [TargetChains.boundary_projectPositive, fullBoundary_singleton,
    projectPositive_single_empty]
  rfl

/-! This is the ordinary augmentation on 0-chains.  Algebraically it is
the empty-face coefficient of the augmented boundary before that coordinate
is discarded. -/
noncomputable def augmentation : Chain R V →ₗ[R] R :=
  Finsupp.lapply ∅ ∘ₗ TargetChains.boundary R V ∘ₗ positiveInclusion R V

theorem augmentation_boundary (c : Chain R V) :
    augmentation R V (boundary R V c) = 0 := by
  change TargetChains.boundary R V
      (positiveInclusion R V (projectPositive R V
        (TargetChains.boundary R V (positiveInclusion R V c)))) ∅ = 0
  rw [TargetChains.boundary_projectPositive, TargetChains.boundary_boundary]
  rfl

variable {R V}

noncomputable def map {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) : Chain R V →ₗ[R] Chain R W :=
  reducedMap f

theorem map_boundary {W : Type v} [Fintype W] [LinearOrder W]
    (f : V → W) (c : Chain R V) :
    map f (boundary R V c) = boundary R W (map f c) :=
  reducedMap_reducedBoundary f c

section Labels

variable {X : Type*}

noncomputable def labelLists (lab : X → V) :
    SourceFlags.Chain X →ₗ[ℤ] Chain ℤ V :=
  projectPositive ℤ V ∘ₗ TargetBridge.labelLists lab

theorem labelList_nil_eq_single_empty (lab : X → V) :
    TargetBridge.labelList lab [] = Finsupp.single ∅ 1 := by
  apply (toExterior ℤ V).injective
  rw [toExterior_labelList_nil, toExterior_single]
  rw [one_smul]
  change (1 : ExteriorAlgebra ℤ (V →₀ ℤ)) =
    (vertexBasis ℤ V).ExteriorAlgebra ∅
  simp [ExteriorAlgebra.basis_apply]

@[simp]
theorem labelLists_empty (lab : X → V) :
    labelLists lab (SourceFlags.basis []) = 0 := by
  simp only [labelLists, LinearMap.comp_apply, TargetBridge.labelLists_basis]
  rw [labelList_nil_eq_single_empty, projectPositive_single_empty]

theorem labelLists_basis (lab : X → V) (l : List X) :
    labelLists lab (SourceFlags.basis l) =
      projectPositive ℤ V (TargetBridge.labelList lab l) := by
  simp [labelLists]

theorem labelList_apply_empty_of_nonempty (lab : X → V)
    (l : List X) (hl : l ≠ []) :
    TargetBridge.labelList lab l ∅ = 0 := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact wedgePrepend_apply_empty (V := V) (v := lab x)
    (TargetBridge.labelList lab xs)

/- On every actual (nonempty) source flag, projection does nothing: the
reduced label map is literally the pre-existing exterior-algebra label. -/
theorem positiveInclusion_labelLists_basis_of_nonempty (lab : X → V)
    (l : List X) (hl : l ≠ []) :
    positiveInclusion ℤ V (labelLists lab (SourceFlags.basis l)) =
      TargetBridge.labelList lab l := by
  rw [labelLists_basis, positiveInclusion_projectPositive]
  rw [labelList_apply_empty_of_nonempty lab l hl]
  simp

theorem labelLists_boundary (lab : X → V) (c : SourceFlags.Chain X) :
    boundary ℤ V (labelLists lab c) =
      labelLists lab (SourceFlags.boundary c) := by
  apply Subtype.ext
  change (projectPositive ℤ V
      (TargetChains.boundary ℤ V
        (positiveInclusion ℤ V (projectPositive ℤ V
          (TargetBridge.labelLists lab c)))) : FullChain ℤ V) =
    projectPositive ℤ V
      (TargetBridge.labelLists lab (SourceFlags.boundary c))
  rw [boundary_projectPositive, TargetBridge.labelLists_boundary]

end Labels

end

end PositiveTarget

end

section

/-!
The alpha-split target complex for the cyclic Tucker labeling.

A vertex is a sign together with a label index.  At a low index there may be
at most one sign in a face; at a high index there may be at most `p - 1`
signs.  The resulting faces form a downward-closed complex of maximum face
cardinality `alpha + (m - alpha) * (p - 1)`.
-/

namespace AllowedFaces

open scoped BigOperators

abbrev Label (p m : ℕ) := ZMod p × Fin m

/-- Vertices of `s` whose second coordinate is `j`. -/
def fiber {p m : ℕ} (s : Finset (Label p m)) (j : Fin m) :
    Finset (Label p m) :=
  s.filter fun v ↦ v.2 = j

/-- Capacity of the `j`th label coordinate. -/
def capacity (p alpha : ℕ) {m : ℕ} (j : Fin m) : ℕ :=
  if j.val < alpha then 1 else p - 1

/-- The alpha-split faces: one sign at a low index, and at most `p - 1`
signs at a high index. -/
def IsAllowed {p m : ℕ} (alpha : ℕ) (s : Finset (Label p m)) : Prop :=
  ∀ j : Fin m, (fiber s j).card ≤ capacity p alpha j

/-- Allowed faces are closed downward. -/
theorem IsAllowed.mono {p m alpha : ℕ} {s t : Finset (Label p m)}
    (hs : IsAllowed alpha s) (hts : t ⊆ s) : IsAllowed alpha t := by
  intro j
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hts)).trans (hs j)

@[simp] theorem isAllowed_empty (p m alpha : ℕ) :
    IsAllowed (p := p) (m := m) alpha ∅ := by
  intro j
  simp [fiber]

/-- Sum of all alpha-split coordinate capacities. -/
theorem sum_capacity {p m alpha : ℕ} (halpha : alpha ≤ m) :
    (∑ j : Fin m, capacity p alpha j) =
      alpha + (m - alpha) * (p - 1) := by
  change (∑ j : Fin m, if j.val < alpha then 1 else p - 1) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ if j < alpha then 1 else p - 1)]
  have hm : m = alpha + (m - alpha) := by omega
  rw [hm, Finset.sum_range_add]
  have hlow :
      (∑ x ∈ Finset.range alpha,
        if x < alpha then 1 else p - 1) = alpha := by
    calc
      _ = ∑ x ∈ Finset.range alpha, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [Finset.mem_range.1 hx]
      _ = alpha := by simp
  have hhigh :
      (∑ x ∈ Finset.range (m - alpha),
        if alpha + x < alpha then 1 else p - 1) =
        (m - alpha) * (p - 1) := by
    calc
      _ = ∑ x ∈ Finset.range (m - alpha), (p - 1) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        simp
      _ = (m - alpha) * (p - 1) := by simp
  rw [hlow, hhigh]
  simp

/-- Every allowed face has at most the advertised number of vertices. -/
theorem IsAllowed.card_le {p m alpha : ℕ} {s : Finset (Label p m)}
    (hs : IsAllowed alpha s) (halpha : alpha ≤ m) :
    s.card ≤ alpha + (m - alpha) * (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := s) (t := Finset.univ) (f := Prod.snd) (by simp)]
  calc
    (∑ j ∈ Finset.univ, (s.filter fun v ↦ v.2 = j).card) ≤
        ∑ j ∈ Finset.univ, capacity p alpha j := by
          exact Finset.sum_le_sum fun j _ ↦ hs j
    _ = alpha + (m - alpha) * (p - 1) := by
      simpa using sum_capacity (p := p) halpha

/-- The set of allowed exterior-basis indices. -/
def allowedFaceSet (p m alpha : ℕ) : Set (Finset (Label p m)) :=
  {s | IsAllowed alpha s}

/-- The span of allowed basis faces in the full exterior-chain coordinate
module `Finset (Label p m) →₀ R`. -/
def allowedChains (R : Type*) [CommRing R] (p m alpha : ℕ) :
    Submodule R (TargetChains.FullChain R (Label p m)) :=
  Finsupp.supported R R (allowedFaceSet p m alpha)

theorem mem_allowedChains {R : Type*} [CommRing R] {p m alpha : ℕ}
    (c : TargetChains.FullChain R (Label p m)) :
    c ∈ allowedChains R p m alpha ↔
      ∀ s ∈ c.support, IsAllowed alpha s := by
  rw [allowedChains, Finsupp.mem_supported]
  rfl

/-- The allowed submodule is exactly the span of its standard basis faces. -/
theorem allowedChains_eq_span {R : Type*} [CommRing R] (p m alpha : ℕ) :
    allowedChains R p m alpha =
      Submodule.span R
        ((fun s : Finset (Label p m) ↦ Finsupp.single s (1 : R)) ''
          allowedFaceSet p m alpha) := by
  exact Finsupp.supported_eq_span_single R (allowedFaceSet p m alpha)

/-- The homogeneous degree-`q` part, where chain degree `q` means basis
faces of cardinality `q + 1`. -/
def allowedDegreeChains (R : Type*) [CommRing R]
    (p m alpha q : ℕ) :
    Submodule R (TargetChains.FullChain R (Label p m)) :=
  Finsupp.supported R R
    {s | IsAllowed alpha s ∧ s.card = q + 1}

/-- At the first degree above the target dimension, the allowed homogeneous
chain group is zero.  Here `Q` is the maximum allowed face cardinality, so
chain degree `Q` consists of faces of cardinality `Q + 1`. -/
theorem allowedDegreeChains_Q_eq_bot {R : Type*} [CommRing R]
    {p m alpha : ℕ} (halpha : alpha ≤ m) :
    allowedDegreeChains R p m alpha
      (alpha + (m - alpha) * (p - 1)) = ⊥ := by
  apply le_antisymm
  · intro c hc
    change c ∈ Finsupp.supported R R
      {s : Finset (Label p m) |
        IsAllowed alpha s ∧
          s.card = alpha + (m - alpha) * (p - 1) + 1} at hc
    rw [Finsupp.mem_supported] at hc
    rw [Submodule.mem_bot]
    ext s
    by_cases hcs : s ∈ c.support
    · have hs := hc hcs
      have hle := hs.1.card_le halpha
      have hcard := hs.2
      have : ¬ s.card ≤ alpha + (m - alpha) * (p - 1) := by omega
      exact (this hle).elim
    · exact Finsupp.notMem_support_iff.mp hcs
  · exact bot_le

end AllowedFaces

end

section

namespace LabelAllowed

open ZpTuckerScratch
open SignedSphere
open AllowedFaces

noncomputable section

variable {p n m alpha : ℕ}

abbrev Vertex := NonzeroSignedVector p n
abbrev Label := ZMod p × Fin m

def labelAt (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (l : List (Vertex (p := p) (n := n))) (i : Fin l.length) :
    Label (p := p) (m := m) :=
  lab (l.get i)

def labelFace (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (l : List (Vertex (p := p) (n := n))) : Finset (Label (p := p) (m := m)) :=
  Finset.univ.image (labelAt lab l)

def indexFiber (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (l : List (Vertex (p := p) (n := n))) (j : Fin m) : Finset (Fin l.length) :=
  Finset.univ.filter fun i => (labelAt lab l i).2 = j

theorem fiber_labelFace (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (l : List (Vertex (p := p) (n := n))) (j : Fin m) :
    fiber (labelFace lab l) j = (indexFiber lab l j).image (labelAt lab l) := by
  ext v
  simp only [fiber, labelFace, indexFiber, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, hv⟩
    refine ⟨i, ?_, hi⟩
    rw [hi]
    exact hv
  · rintro ⟨i, hi, hiv⟩
    refine ⟨⟨i, hiv⟩, ?_⟩
    rw [← hiv]
    exact hi

theorem comparable_get (l : List (Vertex (p := p) (n := n)))
    (hl : IsStrictFlag l) (i k : Fin l.length) :
    l.get i ≤ l.get k ∨ l.get k ≤ l.get i := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact Or.inl (hl.rel_get_of_lt hik).le
  · exact Or.inl le_rfl
  · exact Or.inr (hl.rel_get_of_lt hki).le

theorem low_fiber_card_le_one
    (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    (l : List (Vertex (p := p) (n := n))) (hl : IsStrictFlag l)
    (j : Fin m) (hj : j.val < alpha) :
    (fiber (labelFace lab l) j).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [fiber, Finset.mem_filter] at ha hb
  have ha' : ∃ i ∈ (Finset.univ : Finset (Fin l.length)), labelAt lab l i = a := by
    exact Finset.mem_image.mp ha.1
  have hb' : ∃ i ∈ (Finset.univ : Finset (Fin l.length)), labelAt lab l i = b := by
    exact Finset.mem_image.mp hb.1
  let i := Classical.choose ha'
  let k := Classical.choose hb'
  have hia : lab (l.get i) = a := (Classical.choose_spec ha').2
  have hkb : lab (l.get k) = b := (Classical.choose_spec hb').2
  have hia2 : (lab (l.get i)).2 = j := (congrArg Prod.snd hia).trans ha.2
  have hkb2 : (lab (l.get k)).2 = j := (congrArg Prod.snd hkb).trans hb.2
  rcases comparable_get l hl i k with hik | hki
  · have hlowi : (lab (l.get i)).2.val < alpha := by
      rw [hia2]
      exact hj
    have hsign := hadm.1 hik (hia2.trans hkb2.symm) hlowi
    calc
      a = lab (l.get i) := hia.symm
      _ = lab (l.get k) := Prod.ext hsign (hia2.trans hkb2.symm)
      _ = b := hkb
  · have hlowk : (lab (l.get k)).2.val < alpha := by
      rw [hkb2]
      exact hj
    have hsign := hadm.1 hki (hkb2.trans hia2.symm) hlowk
    calc
      a = lab (l.get i) := hia.symm
      _ = lab (l.get k) := Prod.ext hsign.symm (hia2.trans hkb2.symm)
      _ = b := hkb

theorem high_fiber_card_le
    (hp : p.Prime)
    (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    (l : List (Vertex (p := p) (n := n))) (hl : IsStrictFlag l)
    (hinj : Function.Injective (labelAt lab l))
    (j : Fin m) (hj : alpha ≤ j.val) :
    (fiber (labelFace lab l) j).card ≤ p - 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [fiber_labelFace, Finset.card_image_of_injective _ hinj]
  by_contra hnot
  have hp_le : p ≤ (indexFiber lab l j).card := by omega
  obtain ⟨u, huI, hucard⟩ := Finset.exists_subset_card_eq hp_le
  let e : Fin p ≃o (u : Finset (Fin l.length)) := Finset.orderIsoOfFin u hucard
  let x : Fin p → Vertex (p := p) (n := n) := fun a => l.get (e a).1
  have hxmono : Monotone x := by
    intro a b hab
    by_cases hab' : a = b
    · subst b
      exact le_rfl
    · have halt : a < b := lt_of_le_of_ne hab hab'
      exact (hl.rel_get_of_lt (e.strictMono halt)).le
  have hxj : ∀ a, (lab (x a)).2 = j := by
    intro a
    have hmemI : (e a).1 ∈ indexFiber lab l j := huI (e a).2
    exact (Finset.mem_filter.mp hmemI).2
  have hsign_inj : Function.Injective (fun a => (lab (x a)).1) := by
    intro a b hab
    have hlab : lab (x a) = lab (x b) := Prod.ext hab ((hxj a).trans (hxj b).symm)
    have hidx : (e a).1 = (e b).1 := hinj hlab
    exact e.injective (Subtype.ext hidx)
  have hcard : Fintype.card (Fin p) = Fintype.card (ZMod p) := by simp [ZMod.card]
  have hsign_surj : Function.Surjective (fun a => (lab (x a)).1) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hsign_inj, hcard⟩ |>.2
  exact hadm.2 x hxmono ⟨j, hj, hxj⟩ hsign_surj

theorem labelFace_isAllowed
    (hp : p.Prime)
    (lab : Vertex (p := p) (n := n) → Label (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    (l : List (Vertex (p := p) (n := n))) (hl : IsStrictFlag l)
    (hinj : Function.Injective (labelAt lab l)) :
    IsAllowed alpha (labelFace lab l) := by
  intro j
  by_cases hj : j.val < alpha
  · simpa [capacity, hj] using low_fiber_card_le_one lab hadm l hl j hj
  · simpa [capacity, hj] using high_fiber_card_le hp lab hadm l hl hinj j (by omega)

end

end LabelAllowed

end

section

open Function

namespace Orientation

open Finset

section ImageOrientation

variable {V W U R : Type*}

/-- Compare an equivalence of two `n`-element finsets with their increasing enumerations. -/
noncomputable def orientationPerm [LinearOrder V] [LinearOrder W] {n : ℕ}
    (s : Finset V) (t : Finset W) (hs : s.card = n) (ht : t.card = n)
    (e : s ≃ t) : Equiv.Perm (Fin n) :=
  (s.orderIsoOfFin hs).toEquiv |>.trans e |>.trans (t.orderIsoOfFin ht).symm.toEquiv

/-- An injective map on a finset is an equivalence with its finset image. -/
noncomputable def imageEquiv [DecidableEq W] (s : Finset V) (f : V → W)
    (hf : Set.InjOn f s) : s ≃ s.image f :=
  Equiv.ofBijective
    (fun x : s ↦ ⟨f x, mem_image_of_mem f x.2⟩)
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (Subtype.ext_iff.mp h)),
      fun y ↦ by
        rcases mem_image.mp y.2 with ⟨x, hx, hxy⟩
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp] theorem coe_imageEquiv_apply [DecidableEq W] (s : Finset V) (f : V → W)
    (hf : Set.InjOn f s) (x : s) :
    ((imageEquiv s f hf x : s.image f) : W) = f x := rfl

/-- The permutation comparing the increasing enumeration of `s`, transported by `f`,
with the increasing enumeration of `s.image f`. -/
noncomputable def imagePerm [LinearOrder V] [LinearOrder W]
    (s : Finset V) (f : V → W) (hf : Set.InjOn f s) : Equiv.Perm (Fin s.card) :=
  orientationPerm s (s.image f) rfl (card_image_of_injOn hf) (imageEquiv s f hf)

@[simp] theorem imagePerm_apply [LinearOrder V] [LinearOrder W]
    (s : Finset V) (f : V → W) (hf : Set.InjOn f s) (i : Fin s.card) :
    imagePerm s f hf i =
      ((s.image f).orderIsoOfFin (card_image_of_injOn hf)).symm
        ⟨f (s.orderIsoOfFin rfl i), mem_image_of_mem f (s.orderIsoOfFin rfl i).2⟩ :=
  rfl

/-- Canonical orientation sign of an injective finite image. -/
noncomputable def imageSign [LinearOrder V] [LinearOrder W]
    (s : Finset V) (f : V → W) (hf : Set.InjOn f s) : ℤˣ :=
  Equiv.Perm.sign (imagePerm s f hf)

/-- A map which preserves the strict order on `s` has positive image orientation. -/
@[simp] theorem imageSign_eq_one_of_strictMonoOn [LinearOrder V] [LinearOrder W]
    (s : Finset V) (f : V → W) (hf : StrictMonoOn f s) :
    imageSign s f hf.injOn = 1 := by
  suffices imagePerm s f hf.injOn = 1 by simp [imageSign, this]
  have hp : StrictMono (imagePerm s f hf.injOn) := by
    intro i j hij
    rw [imagePerm_apply, imagePerm_apply]
    apply ((s.image f).orderIsoOfFin (card_image_of_injOn hf.injOn)).symm.strictMono
    exact hf (s.orderIsoOfFin rfl i).2 (s.orderIsoOfFin rfl j).2
      ((s.orderIsoOfFin rfl).strictMono hij)
  apply Equiv.ext
  exact congrFun hp.eq_id

/-- The normalized coefficient for the image of an ordered finite set: it is its canonical
orientation sign if `f` is injective on `s`, and zero otherwise. -/
noncomputable def imageCoeff [LinearOrder V] [LinearOrder W] [Ring R]
    (s : Finset V) (f : V → W) : R :=
  if hf : Set.InjOn f s then (((imageSign s f hf : ℤˣ) : ℤ) : R) else 0

@[simp] theorem imageCoeff_of_injOn [LinearOrder V] [LinearOrder W] [Ring R]
    (s : Finset V) (f : V → W) (hf : Set.InjOn f s) :
    imageCoeff (R := R) s f = (((imageSign s f hf : ℤˣ) : ℤ) : R) := by
  simp [imageCoeff, hf]

@[simp] theorem imageCoeff_of_not_injOn [LinearOrder V] [LinearOrder W] [Ring R]
    (s : Finset V) (f : V → W) (hf : ¬ Set.InjOn f s) :
    imageCoeff (R := R) s f = 0 := by
  simp [imageCoeff, hf]

end ImageOrientation

end Orientation

end

section

open Function

namespace TargetChains

universe u v

variable {V : Type u} [LinearOrder V]
variable {W : Type v} [Fintype W] [LinearOrder W]

theorem map_single_of_injOn (f : V → W) (s : Finset V)
    (hf : Set.InjOn f s) :
    map (R := ℤ) f (Finsupp.single s 1) =
      Finsupp.single (s.image f)
        ((Orientation.imageSign s f hf : ℤˣ) : ℤ) := by
  apply (toExterior ℤ W).injective
  rw [toExterior_map_single, toExterior_single]
  change ExteriorAlgebra.map (vertexMap f)
      ((vertexBasis ℤ V).ExteriorAlgebra s) =
    ((Orientation.imageSign s f hf : ℤˣ) : ℤ) •
      (vertexBasis ℤ W).ExteriorAlgebra (s.image f)
  rw [ExteriorAlgebra.basis_apply (vertexBasis ℤ V) s,
    ExteriorAlgebra.basis_apply_ofCard (vertexBasis ℤ W)
      (Finset.card_image_of_injOn hf),
    ExteriorAlgebra.map_apply_ιMulti]
  simp only [Set.powersetCard.prodEquiv_symm_apply,
    ExteriorAlgebra.ιMulti_family, Orientation.imageSign]
  let v : Fin s.card → (W →₀ ℤ) :=
    (vertexBasis ℤ W) ∘
      Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (Finset.card_image_of_injOn hf))
  let σ : Equiv.Perm (Fin s.card) := Orientation.imagePerm s f hf
  have hfamily :
      (vertexMap f) ∘ (vertexBasis ℤ V) ∘
          Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard rfl) =
        v ∘ σ := by
    funext i
    simp only [Function.comp_apply, vertexBasis, v, σ,
      Finsupp.coe_basisSingleOne, vertexMap_single]
    congr 1
    exact congrArg Subtype.val
      ((s.image f).orderIsoOfFin (Finset.card_image_of_injOn hf) |>.apply_symm_apply
        ⟨f (s.orderIsoOfFin rfl i), Finset.mem_image_of_mem f
          (s.orderIsoOfFin rfl i).2⟩) |>.symm
  rw [hfamily]
  exact AlternatingMap.map_perm (ExteriorAlgebra.ιMulti ℤ s.card) v σ

end TargetChains

end

section

/-!
The normalized simplicial chain map induced by a `Z_p`-Tucker labeling.

Source simplices are strict flags, represented by lists in their flag order.
The target is the exterior-algebra chain model: repeated labels therefore
normalize to zero, while a permutation of labels contributes its usual sign.
-/

namespace LabelChainMap

open scoped BigOperators

open ZpTuckerScratch

noncomputable section

abbrev SourceVertex (p n : ℕ) := NonzeroSignedVector p n
abbrev TargetVertex (p m : ℕ) := ZMod p × Fin m
abbrev TargetChain (p m : ℕ) := TargetChains.FullChain ℤ (TargetVertex p m)
abbrev TargetExterior (p m : ℕ) :=
  ExteriorAlgebra ℤ (TargetVertex p m →₀ ℤ)

variable {p n m alpha : ℕ} [NeZero p]

noncomputable local instance targetMax : Max (TargetVertex p m) where
  max x y :=
    let e := Fintype.equivFin (TargetVertex p m)
    e.symm (max (e x) (e y))

noncomputable local instance targetMin : Min (TargetVertex p m) where
  min x y :=
    let e := Fintype.equivFin (TargetVertex p m)
    e.symm (min (e x) (e y))

noncomputable local instance targetLinearOrder :
    LinearOrder (TargetVertex p m) :=
  let e := Fintype.equivFin (TargetVertex p m)
  LinearOrder.lift e e.injective
    (by
      intro x y
      change e (e.symm (max (e x) (e y))) = _
      exact e.apply_symm_apply _)
    (by
      intro x y
      change e (e.symm (min (e x) (e y))) = _
      exact e.apply_symm_apply _)

/-- Exterior product of the labeled vertices, in source-flag order. -/
def exteriorFlag
    {ι : Type*} (lab : ι → TargetVertex p m) :
    List ι → TargetExterior p m
  | [] => 1
  | x :: xs =>
      ExteriorAlgebra.ι ℤ (Finsupp.single (lab x) 1) * exteriorFlag lab xs

omit [NeZero p] in
@[simp] theorem exteriorFlag_nil
    (lab : SourceVertex p n → TargetVertex p m) :
    exteriorFlag lab [] = 1 := rfl

omit [NeZero p] in
@[simp] theorem exteriorFlag_cons
    (lab : SourceVertex p n → TargetVertex p m)
    (x : SourceVertex p n) (xs : List (SourceVertex p n)) :
    exteriorFlag lab (x :: xs) =
      ExteriorAlgebra.ι ℤ (Finsupp.single (lab x) 1) * exteriorFlag lab xs := rfl

/-- A source flag list, normalized in the target exterior basis. -/
def normalizedBasis
    (lab : SourceVertex p n → TargetVertex p m)
    (l : List (SourceVertex p n)) : TargetChain p m :=
  (TargetChains.toExterior ℤ (TargetVertex p m)).symm (exteriorFlag lab l)

/-- The exterior-normalized linear map induced by `lab`. -/
def normalizedMap
    (lab : SourceVertex p n → TargetVertex p m) :
    SourceFlags.Chain (SourceVertex p n) →ₗ[ℤ] TargetChain p m :=
  Finsupp.lift (TargetChain p m) ℤ (List (SourceVertex p n))
    (normalizedBasis lab)

@[simp] theorem normalizedMap_basis
    (lab : SourceVertex p n → TargetVertex p m)
    (l : List (SourceVertex p n)) :
    normalizedMap lab (SourceFlags.basis l) = normalizedBasis lab l := by
  simp [normalizedMap, SourceFlags.basis]

@[simp] theorem toExterior_normalizedBasis
    (lab : SourceVertex p n → TargetVertex p m)
    (l : List (SourceVertex p n)) :
    TargetChains.toExterior ℤ (TargetVertex p m) (normalizedBasis lab l) =
      exteriorFlag lab l := by
  simp [normalizedBasis]

/-- Left exterior multiplication by a target vertex. -/
def leftWedge (v : TargetVertex p m) : TargetChain p m →ₗ[ℤ] TargetChain p m :=
  (TargetChains.toExterior ℤ (TargetVertex p m)).symm.toLinearMap.comp
    ((LinearMap.mulLeft ℤ
      (ExteriorAlgebra.ι ℤ (Finsupp.single v 1))).comp
      (TargetChains.toExterior ℤ (TargetVertex p m)).toLinearMap)

@[simp] theorem toExterior_leftWedge
    (v : TargetVertex p m) (c : TargetChain p m) :
    TargetChains.toExterior ℤ (TargetVertex p m) (leftWedge v c) =
      ExteriorAlgebra.ι ℤ (Finsupp.single v 1) *
        TargetChains.toExterior ℤ (TargetVertex p m) c := by
  simp [leftWedge]

/-- The target cyclic shift on vertices. -/
def targetShift (a : ZMod p) (v : TargetVertex p m) : TargetVertex p m :=
  (a + v.1, v.2)

/-- The normalized action of a target vertex map on target chains. -/
def targetAct (a : ZMod p) : TargetChain p m →ₗ[ℤ] TargetChain p m :=
  TargetChains.map (targetShift a)

theorem exteriorFlag_shift
    (lab : SourceVertex p n → TargetVertex p m)
    (heq : IsEquivariant lab) (a : ZMod p)
    (l : List (SourceVertex p n)) :
    exteriorFlag lab (l.map (NonzeroSignedVector.shift a)) =
      ExteriorAlgebra.map (TargetChains.vertexMap (targetShift a))
        (exteriorFlag lab l) := by
  induction l with
  | nil => simp [exteriorFlag]
  | cons x xs ih =>
      simp only [List.map_cons, exteriorFlag_cons, map_mul,
        ExteriorAlgebra.map_apply_ι, TargetChains.vertexMap_single, ih]
      rw [heq a x]
      rfl

/-- Cyclic equivariance of the exterior normalized map. -/
theorem normalizedMap_equivariant
    (lab : SourceVertex p n → TargetVertex p m)
    (heq : IsEquivariant lab) (a : ZMod p)
    (c : SourceFlags.Chain (SourceVertex p n)) :
    normalizedMap lab
        (SourceFlags.mapVertices (NonzeroSignedVector.shift a) c) =
      targetAct a (normalizedMap lab c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • SourceFlags.basis l by
        simp [SourceFlags.basis]]
      apply (TargetChains.toExterior ℤ (TargetVertex p m)).injective
      simp only [map_smul, SourceFlags.mapVertices_basis, normalizedMap_basis,
        toExterior_normalizedBasis, targetAct, TargetChains.toExterior_map]
      rw [exteriorFlag_shift lab heq]

/-! ## The alpha-split target subcomplex -/

end

end LabelChainMap

end

section

/-!
Allowed positive target chains and the reduced labeling map.
-/

namespace PositiveAllowed

open TargetChains PositiveTarget AllowedFaces LabelAllowed SignedSphere
open ZpTuckerScratch

noncomputable section

variable {p n m alpha k : ℕ} [NeZero p]

abbrev SourceVertex := NonzeroSignedVector p n
abbrev TargetVertex := AllowedFaces.Label p m

noncomputable local instance targetOrder :
    LinearOrder (TargetVertex (p := p) (m := m)) :=
  LabelChainMap.targetLinearOrder

def listAt {X : Type*}
    (lab : X → TargetVertex (p := p) (m := m)) (l : List X)
    (i : Fin l.length) : TargetVertex (p := p) (m := m) :=
  lab (l.get i)

def listFace {X : Type*}
    (lab : X → TargetVertex (p := p) (m := m)) (l : List X) :
    Finset (TargetVertex (p := p) (m := m)) :=
  Finset.univ.image (listAt lab l)

theorem labelList_eq_map_univ_general {X : Type*}
    (lab : X → TargetVertex (p := p) (m := m)) (l : List X) :
    TargetBridge.labelList lab l =
      TargetChains.map (listAt lab l)
        (Finsupp.single (Finset.univ : Finset (Fin l.length)) 1) := by
  apply (TargetChains.toExterior ℤ (TargetVertex (p := p) (m := m))).injective
  rw [TargetBridge.labelList_eq_ιMulti,
    TargetChains.toExterior_map_single]
  change ExteriorAlgebra.ιMulti ℤ l.length
      (fun i ↦ Finsupp.single (lab (l.get i)) 1) =
    ExteriorAlgebra.map (TargetChains.vertexMap (listAt lab l))
      ((TargetChains.vertexBasis ℤ (Fin l.length)).ExteriorAlgebra Finset.univ)
  have hcard : (Finset.univ : Finset (Fin l.length)).card = l.length := by simp
  rw [ExteriorAlgebra.basis_apply_ofCard
      (TargetChains.vertexBasis ℤ (Fin l.length)) hcard,
    ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp only [Function.comp_apply, TargetChains.vertexBasis,
    Finsupp.coe_basisSingleOne, TargetChains.vertexMap_single, listAt]
  congr 1
  apply congrArg lab
  apply congrArg l.get
  apply Fin.ext
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Finset.orderEmbOfFin_apply, Fin.sort_univ]

theorem labelList_eq_signed_single_general {X : Type*}
    (lab : X → TargetVertex (p := p) (m := m)) (l : List X)
    (hinj : Function.Injective (listAt lab l)) :
    TargetBridge.labelList lab l =
      Finsupp.single (listFace lab l)
        ((Orientation.imageSign (Finset.univ : Finset (Fin l.length))
          (listAt lab l) hinj.injOn : ℤˣ) : ℤ) := by
  rw [labelList_eq_map_univ_general]
  let img : Finset (TargetVertex (p := p) (m := m)) :=
    @Finset.image (Fin l.length) (TargetVertex (p := p) (m := m))
      (@LinearOrder.toDecidableEq _ targetOrder)
      (listAt lab l) Finset.univ
  have himg : img = listFace lab l := by
    ext v
    simp [img, listFace]
  rw [← himg]
  exact TargetChains.map_single_of_injOn (listAt lab l)
    (Finset.univ : Finset (Fin l.length)) hinj.injOn

/- The exterior label of a list is the normalized finite-image map from
the canonically ordered `Fin l.length` simplex. -/
theorem labelList_eq_map_univ
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (l : List (SourceVertex (p := p) (n := n))) :
    TargetBridge.labelList lab l =
      TargetChains.map (LabelAllowed.labelAt lab l)
        (Finsupp.single (Finset.univ : Finset (Fin l.length)) 1) := by
  apply (TargetChains.toExterior ℤ (TargetVertex (p := p) (m := m))).injective
  rw [TargetBridge.labelList_eq_ιMulti,
    TargetChains.toExterior_map_single]
  change ExteriorAlgebra.ιMulti ℤ l.length
      (fun i ↦ Finsupp.single (lab (l.get i)) 1) =
    ExteriorAlgebra.map (TargetChains.vertexMap (LabelAllowed.labelAt lab l))
      ((TargetChains.vertexBasis ℤ (Fin l.length)).ExteriorAlgebra Finset.univ)
  have hcard : (Finset.univ : Finset (Fin l.length)).card = l.length := by simp
  rw [ExteriorAlgebra.basis_apply_ofCard
      (TargetChains.vertexBasis ℤ (Fin l.length)) hcard,
    ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp only [Function.comp_apply, TargetChains.vertexBasis,
    Finsupp.coe_basisSingleOne, TargetChains.vertexMap_single,
    LabelAllowed.labelAt]
  congr 1
  apply congrArg lab
  apply congrArg l.get
  apply Fin.ext
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Finset.orderEmbOfFin_apply, Fin.sort_univ]

/- A repeated target label kills the exterior simplex. -/
theorem labelList_eq_zero_of_not_injective
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (l : List (SourceVertex (p := p) (n := n)))
    (hinj : ¬ Function.Injective (LabelAllowed.labelAt lab l)) :
    TargetBridge.labelList lab l = 0 := by
  exact TargetBridge.labelList_eq_zero_of_repeated lab l hinj

/- In the injective case the exterior label is one oriented copy of its
finite label image. -/
theorem labelList_eq_signed_single_of_injective
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (l : List (SourceVertex (p := p) (n := n)))
    (hinj : Function.Injective (LabelAllowed.labelAt lab l)) :
    TargetBridge.labelList lab l =
      Finsupp.single (LabelAllowed.labelFace lab l)
        ((Orientation.imageSign (Finset.univ : Finset (Fin l.length))
          (LabelAllowed.labelAt lab l) hinj.injOn : ℤˣ) : ℤ) := by
  rw [labelList_eq_map_univ]
  let img : Finset (TargetVertex (p := p) (m := m)) :=
    @Finset.image (Fin l.length) (TargetVertex (p := p) (m := m))
      (@LinearOrder.toDecidableEq _ targetOrder)
      (LabelAllowed.labelAt lab l) Finset.univ
  have himg : img = LabelAllowed.labelFace lab l := by
    ext v
    simp [img, LabelAllowed.labelFace]
  rw [← himg]
  exact TargetChains.map_single_of_injOn (LabelAllowed.labelAt lab l)
    (Finset.univ : Finset (Fin l.length)) hinj.injOn

/-! ## The positive allowed submodules -/

def allowedPositiveChains (p m alpha : ℕ) [NeZero p] :
    Submodule ℤ
      (PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))) :=
  (AllowedFaces.allowedChains ℤ p m alpha).comap
    (TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m)))

abbrev Chain (p m alpha : ℕ) [NeZero p] :=
  allowedPositiveChains p m alpha

def allowedPositiveDegree (p m alpha q : ℕ) [NeZero p] :
    Submodule ℤ
      (PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))) :=
  (AllowedFaces.allowedDegreeChains ℤ p m alpha q).comap
    (TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m)))

theorem labelLists_basis_mem_allowedPositive
    (hp : p.Prime)
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    (l : List (SourceVertex (p := p) (n := n)))
    (hl : IsStrictFlag l) (hlne : l ≠ []) :
    PositiveTarget.labelLists lab (SourceFlags.basis l) ∈
      allowedPositiveChains p m alpha := by
  change TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m))
      (PositiveTarget.labelLists lab (SourceFlags.basis l)) ∈
        AllowedFaces.allowedChains ℤ p m alpha
  rw [PositiveTarget.positiveInclusion_labelLists_basis_of_nonempty lab l hlne]
  by_cases hinj : Function.Injective (LabelAllowed.labelAt lab l)
  · rw [labelList_eq_signed_single_of_injective lab l hinj]
    rw [AllowedFaces.mem_allowedChains]
    intro s hs
    by_cases hsf : s = LabelAllowed.labelFace lab l
    · subst s
      exact LabelAllowed.labelFace_isAllowed hp lab hadm l hl hinj
    · exfalso
      apply (Finsupp.mem_support_iff.mp hs)
      simp [hsf]
  · rw [labelList_eq_zero_of_not_injective lab l hinj]
    exact (AllowedFaces.allowedChains ℤ p m alpha).zero_mem

theorem labelLists_basis_mem_allowedPositiveDegree
    (hp : p.Prime)
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    (l : List (SourceVertex (p := p) (n := n)))
    (hl : SignedSphere.ExactStrictFlag k l) :
    PositiveTarget.labelLists lab (SourceFlags.basis l) ∈
      allowedPositiveDegree p m alpha (k - 1) := by
  by_cases hlne : l = []
  · subst l
    simp only [PositiveTarget.labelLists_empty]
    exact (allowedPositiveDegree p m alpha (k - 1)).zero_mem
  · change TargetChains.positiveInclusion ℤ
        (TargetVertex (p := p) (m := m))
        (PositiveTarget.labelLists lab (SourceFlags.basis l)) ∈
          AllowedFaces.allowedDegreeChains ℤ p m alpha (k - 1)
    rw [PositiveTarget.positiveInclusion_labelLists_basis_of_nonempty lab l hlne]
    by_cases hinj : Function.Injective (LabelAllowed.labelAt lab l)
    · rw [labelList_eq_signed_single_of_injective lab l hinj]
      change Finsupp.single (LabelAllowed.labelFace lab l) _ ∈
        Finsupp.supported ℤ ℤ
          {s : Finset (TargetVertex (p := p) (m := m)) |
            IsAllowed alpha s ∧ s.card = k - 1 + 1}
      rw [Finsupp.mem_supported]
      intro s hs
      by_cases hsf : s = LabelAllowed.labelFace lab l
      · subst s
        constructor
        · exact LabelAllowed.labelFace_isAllowed hp lab hadm l hl.1 hinj
        · rw [LabelAllowed.labelFace,
              Finset.card_image_of_injective _ hinj]
          simp only [Finset.card_univ, Fintype.card_fin]
          have hlen := hl.2
          have hpos : 0 < l.length := Nat.pos_of_ne_zero (by
            intro hzero
            apply hlne
            exact List.length_eq_zero_iff.mp hzero)
          omega
      · exfalso
        apply (Finsupp.mem_support_iff.mp hs)
        simp [hsf]
    · rw [labelList_eq_zero_of_not_injective lab l hinj]
      exact (AllowedFaces.allowedDegreeChains ℤ p m alpha (k - 1)).zero_mem

theorem labelLists_mem_allowedPositive_of_supported
    (hp : p.Prime)
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    {c : SourceFlags.Chain (SourceVertex (p := p) (n := n))}
    (hc : SignedSphere.Supported
      (fun l ↦ IsStrictFlag l ∧ l ≠ []) c) :
    PositiveTarget.labelLists lab c ∈ allowedPositiveChains p m alpha := by
  let P : List (SourceVertex (p := p) (n := n)) → Prop :=
    fun l ↦ IsStrictFlag l ∧ l ≠ []
  have hc' : c ∈ Finsupp.supported ℤ ℤ {l | P l} := by
    rw [Finsupp.mem_supported]
    intro l hl
    exact hc l (Finsupp.mem_support_iff.mp hl)
  have hle : Finsupp.supported ℤ ℤ {l | P l} ≤
      (allowedPositiveChains p m alpha).comap
        (PositiveTarget.labelLists lab) := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.2
    rintro _ ⟨l, hl, rfl⟩
    exact labelLists_basis_mem_allowedPositive hp lab hadm l hl.1 hl.2
  exact hle hc'

theorem labelLists_mem_allowedPositiveDegree_of_supported_exact
    (hp : p.Prime)
    (lab : SourceVertex (p := p) (n := n) → TargetVertex (p := p) (m := m))
    (hadm : IsAlphaAdmissible alpha lab)
    {c : SourceFlags.Chain (SourceVertex (p := p) (n := n))}
    (hc : SignedSphere.Supported (SignedSphere.ExactStrictFlag k) c) :
    PositiveTarget.labelLists lab c ∈
      allowedPositiveDegree p m alpha (k - 1) := by
  have hc' : c ∈ Finsupp.supported ℤ ℤ
      {l | SignedSphere.ExactStrictFlag k l} := by
    rw [Finsupp.mem_supported]
    intro l hl
    exact hc l (Finsupp.mem_support_iff.mp hl)
  have hle : Finsupp.supported ℤ ℤ
        {l | SignedSphere.ExactStrictFlag k l} ≤
      (allowedPositiveDegree p m alpha (k - 1)).comap
        (PositiveTarget.labelLists lab) := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.2
    rintro _ ⟨l, hl, rfl⟩
    exact labelLists_basis_mem_allowedPositiveDegree hp lab hadm l hl
  exact hle hc'

/-! ## Boundary closure of the allowed target complex -/

theorem labelList_id_mem_allowed_of_subset
    {s : Finset (TargetVertex (p := p) (m := m))}
    (hs : IsAllowed alpha s)
    (l : List (TargetVertex (p := p) (m := m)))
    (hl : l.toFinset ⊆ s) :
    TargetBridge.labelList id l ∈ AllowedFaces.allowedChains ℤ p m alpha := by
  by_cases hinj : Function.Injective (listAt id l)
  · rw [labelList_eq_signed_single_general id l hinj]
    rw [AllowedFaces.mem_allowedChains]
    intro t ht
    by_cases htf : t = listFace id l
    · subst t
      apply hs.mono
      intro v hv
      have hv' : ∃ i : Fin l.length, l.get i = v := by
        simpa [listFace, listAt] using hv
      have hvl : v ∈ l := by
        have h := (List.exists_mem_iff_get
          (l := l) (p := fun x ↦ x = v)).2 hv'
        simpa using h
      exact hl (by simpa using hvl)
    · exfalso
      apply (Finsupp.mem_support_iff.mp ht)
      simp [htf]
  · rw [TargetBridge.labelList_eq_zero_of_repeated id l hinj]
    exact (AllowedFaces.allowedChains ℤ p m alpha).zero_mem

theorem labelLists_id_mem_allowed_of_supported_subset
    {s : Finset (TargetVertex (p := p) (m := m))}
    (hs : IsAllowed alpha s)
    {c : SourceFlags.Chain (TargetVertex (p := p) (m := m))}
    (hc : SignedSphere.Supported (fun l ↦ l.toFinset ⊆ s) c) :
    TargetBridge.labelLists id c ∈ AllowedFaces.allowedChains ℤ p m alpha := by
  have hc' : c ∈ Finsupp.supported ℤ ℤ {l | l.toFinset ⊆ s} := by
    rw [Finsupp.mem_supported]
    intro l hl
    exact hc l (Finsupp.mem_support_iff.mp hl)
  have hle : Finsupp.supported ℤ ℤ {l | l.toFinset ⊆ s} ≤
      (AllowedFaces.allowedChains ℤ p m alpha).comap
        (TargetBridge.labelLists id) := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.2
    rintro _ ⟨l, hl, rfl⟩
    change TargetBridge.labelLists id (SourceFlags.basis l) ∈
      AllowedFaces.allowedChains ℤ p m alpha
    rw [TargetBridge.labelLists_basis]
    exact labelList_id_mem_allowed_of_subset hs l hl
  exact hle hc'

theorem boundary_single_mem_allowed
    (s : Finset (TargetVertex (p := p) (m := m)))
    (hs : IsAllowed alpha s) :
    TargetChains.boundary ℤ (TargetVertex (p := p) (m := m))
        (Finsupp.single s 1) ∈
      AllowedFaces.allowedChains ℤ p m alpha := by
  let l : List (TargetVertex (p := p) (m := m)) := s.sort (· ≤ ·)
  have hlfin : l.toFinset = s := by
    exact Finset.sort_toFinset s (· ≤ ·)
  have hlinj : Function.Injective (listAt id l) := by
    have hget :=
      List.nodup_iff_injective_get.mp (Finset.sort_nodup s (· ≤ ·))
    intro i j hij
    apply hget
    simpa [listAt] using hij
  let u : ℤˣ := Orientation.imageSign (Finset.univ : Finset (Fin l.length))
    (listAt id l) hlinj.injOn
  have hface : listFace id l = s := by
    unfold listFace
    rw [← hlfin]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, listAt, id_eq,
      List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.get_mem l i
    · intro hv
      let i : Fin l.length :=
        ⟨l.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
      refine ⟨i, ?_⟩
      simpa only [List.get_eq_getElem, i] using
        (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv))
  have hlabel : TargetBridge.labelList id l =
      (u : ℤ) • Finsupp.single s (1 : ℤ) := by
    rw [labelList_eq_signed_single_general id l hlinj, hface]
    simp [u]
  have hsupport : SignedSphere.Supported (fun q ↦ q.toFinset ⊆ s)
      (SourceFlags.boundaryBasis l) := by
    refine SignedSphere.Supported.mono
      (SignedSphere.boundaryBasis_supported_terms l) ?_
    intro q hq
    rw [← hlfin]
    intro v hv
    simp only [List.mem_toFinset] at hv ⊢
    exact hq.1.subset hv
  have hb : TargetChains.boundary ℤ (TargetVertex (p := p) (m := m))
      (TargetBridge.labelList id l) ∈
        AllowedFaces.allowedChains ℤ p m alpha := by
    rw [TargetBridge.boundary_labelList]
    exact labelLists_id_mem_allowed_of_supported_subset hs hsupport
  rw [hlabel, map_smul] at hb
  have hbinv := (AllowedFaces.allowedChains ℤ p m alpha).smul_mem
    ((↑(u⁻¹) : ℤ)) hb
  simpa [smul_smul] using hbinv

theorem boundary_mem_allowed
    {c : TargetChains.FullChain ℤ (TargetVertex (p := p) (m := m))}
    (hc : c ∈ AllowedFaces.allowedChains ℤ p m alpha) :
    TargetChains.boundary ℤ (TargetVertex (p := p) (m := m)) c ∈
      AllowedFaces.allowedChains ℤ p m alpha := by
  rw [AllowedFaces.allowedChains_eq_span] at hc
  let M : Submodule ℤ (TargetChains.FullChain ℤ
      (TargetVertex (p := p) (m := m))) :=
    (AllowedFaces.allowedChains ℤ p m alpha).comap
      (TargetChains.boundary ℤ (TargetVertex (p := p) (m := m)))
  have hle : Submodule.span ℤ
      ((fun s : Finset (TargetVertex (p := p) (m := m)) ↦
          Finsupp.single s (1 : ℤ)) '' AllowedFaces.allowedFaceSet p m alpha) ≤ M := by
    apply Submodule.span_le.2
    rintro _ ⟨s, hs, rfl⟩
    exact boundary_single_mem_allowed s hs
  exact hle hc

theorem projectPositive_mem_allowed
    {c : TargetChains.FullChain ℤ (TargetVertex (p := p) (m := m))}
    (hc : c ∈ AllowedFaces.allowedChains ℤ p m alpha) :
    TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m))
        (TargetChains.projectPositive ℤ (TargetVertex (p := p) (m := m)) c) ∈
      AllowedFaces.allowedChains ℤ p m alpha := by
  rw [TargetChains.positiveInclusion_projectPositive]
  apply (AllowedFaces.allowedChains ℤ p m alpha).sub_mem hc
  rw [AllowedFaces.mem_allowedChains]
  intro s hs
  by_cases hsempty : s = ∅
  · subst s
    exact AllowedFaces.isAllowed_empty p m alpha
  · exfalso
    apply (Finsupp.mem_support_iff.mp hs)
    simp [hsempty]

theorem reducedBoundary_mem_allowed
    {c : PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))}
    (hc : c ∈ allowedPositiveChains p m alpha) :
    PositiveTarget.boundary ℤ (TargetVertex (p := p) (m := m)) c ∈
      allowedPositiveChains p m alpha := by
  change TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m))
      (TargetChains.projectPositive ℤ (TargetVertex (p := p) (m := m))
        (TargetChains.boundary ℤ (TargetVertex (p := p) (m := m))
          (TargetChains.positiveInclusion ℤ
            (TargetVertex (p := p) (m := m)) c))) ∈
    AllowedFaces.allowedChains ℤ p m alpha
  apply projectPositive_mem_allowed
  apply boundary_mem_allowed
  exact hc

noncomputable def boundary (p m alpha : ℕ) [NeZero p] :
    Chain p m alpha →ₗ[ℤ] Chain p m alpha where
  toFun c := ⟨PositiveTarget.boundary ℤ
    (TargetVertex (p := p) (m := m)) c.1,
    reducedBoundary_mem_allowed c.2⟩
  map_add' c d := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' z c := by
    apply Subtype.ext
    exact map_smul _ _ _

@[simp]
theorem boundary_coe (c : Chain p m alpha) :
    ((boundary p m alpha c : Chain p m alpha) :
      PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))) =
      PositiveTarget.boundary ℤ (TargetVertex (p := p) (m := m)) c :=
  rfl

theorem boundary_boundary (c : Chain p m alpha) :
    boundary p m alpha (boundary p m alpha c) = 0 := by
  apply Subtype.ext
  exact PositiveTarget.boundary_boundary ℤ
    (TargetVertex (p := p) (m := m)) c

/-! ## The target cyclic action on the restricted complex -/

def targetShift (a : ZMod p) (v : TargetVertex (p := p) (m := m)) :
    TargetVertex (p := p) (m := m) :=
  (a + v.1, v.2)

omit [NeZero p] in
theorem targetShift_injective (a : ZMod p) :
    Function.Injective (targetShift (m := m) a) := by
  intro x y h
  apply Prod.ext
  · exact add_left_cancel (congrArg Prod.fst h)
  · simpa [targetShift] using congrArg Prod.snd h

omit [NeZero p] in
theorem fiber_image_targetShift (a : ZMod p)
    (s : Finset (TargetVertex (p := p) (m := m))) (j : Fin m) :
    AllowedFaces.fiber (s.image (targetShift a)) j =
      (AllowedFaces.fiber s j).image (targetShift a) := by
  ext v
  simp only [AllowedFaces.fiber, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, hwv⟩, hvj⟩
    refine ⟨w, ⟨hw, ?_⟩, hwv⟩
    simpa [← hwv, targetShift] using hvj
  · rintro ⟨w, ⟨hw, hwj⟩, hwv⟩
    refine ⟨⟨w, hw, hwv⟩, ?_⟩
    simpa [← hwv, targetShift] using hwj

omit [NeZero p] in
theorem IsAllowed.image_targetShift (hs : IsAllowed alpha s) (a : ZMod p) :
    IsAllowed alpha (s.image (targetShift (m := m) a)) := by
  intro j
  rw [fiber_image_targetShift,
    Finset.card_image_of_injective _ (targetShift_injective a)]
  exact hs j

theorem targetMap_mem_allowed (a : ZMod p)
    {c : TargetChains.FullChain ℤ (TargetVertex (p := p) (m := m))}
    (hc : c ∈ AllowedFaces.allowedChains ℤ p m alpha) :
    TargetChains.map (targetShift (m := m) a) c ∈
      AllowedFaces.allowedChains ℤ p m alpha := by
  rw [AllowedFaces.allowedChains_eq_span] at hc
  let M : Submodule ℤ (TargetChains.FullChain ℤ
      (TargetVertex (p := p) (m := m))) :=
    (AllowedFaces.allowedChains ℤ p m alpha).comap
      (TargetChains.map (targetShift (m := m) a))
  have hle : Submodule.span ℤ
      ((fun s : Finset (TargetVertex (p := p) (m := m)) ↦
          Finsupp.single s (1 : ℤ)) '' AllowedFaces.allowedFaceSet p m alpha) ≤ M := by
    apply Submodule.span_le.2
    rintro _ ⟨s, hs, rfl⟩
    change TargetChains.map (targetShift (m := m) a)
      (Finsupp.single s (1 : ℤ)) ∈
        AllowedFaces.allowedChains ℤ p m alpha
    rw [TargetChains.map_single_of_injOn (targetShift a) s
      (targetShift_injective a).injOn]
    rw [AllowedFaces.mem_allowedChains]
    intro t ht
    by_cases hteq : t =
        @Finset.image _ _ (@LinearOrder.toDecidableEq _ targetOrder)
          (targetShift a) s
    · subst t
      change IsAllowed alpha s at hs
      have himg :
          @Finset.image _ _ (@LinearOrder.toDecidableEq _ targetOrder)
              (targetShift a) s =
            s.image (targetShift a) := by
        ext v
        simp
      rw [himg]
      exact PositiveAllowed.IsAllowed.image_targetShift hs a
    · exfalso
      apply (Finsupp.mem_support_iff.mp ht)
      rw [Finsupp.single_apply]
      split
      · rename_i h
        exact (hteq h.symm).elim
      · rfl
  exact hle hc

theorem reducedTargetMap_mem_allowed (a : ZMod p)
    {c : PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))}
    (hc : c ∈ allowedPositiveChains p m alpha) :
    PositiveTarget.map (targetShift (m := m) a) c ∈
      allowedPositiveChains p m alpha := by
  change TargetChains.positiveInclusion ℤ (TargetVertex (p := p) (m := m))
      (TargetChains.projectPositive ℤ (TargetVertex (p := p) (m := m))
        (TargetChains.map (targetShift (m := m) a)
          (TargetChains.positiveInclusion ℤ
            (TargetVertex (p := p) (m := m)) c))) ∈
    AllowedFaces.allowedChains ℤ p m alpha
  apply projectPositive_mem_allowed
  apply targetMap_mem_allowed
  exact hc

noncomputable def targetAct (a : ZMod p) :
    Chain p m alpha →ₗ[ℤ] Chain p m alpha where
  toFun c := ⟨PositiveTarget.map (targetShift (m := m) a) c.1,
    reducedTargetMap_mem_allowed a c.2⟩
  map_add' c d := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' z c := by
    apply Subtype.ext
    exact map_smul _ _ _

@[simp]
theorem targetAct_coe (a : ZMod p) (c : Chain p m alpha) :
    ((targetAct (alpha := alpha) a c : Chain p m alpha) :
      PositiveTarget.Chain ℤ (TargetVertex (p := p) (m := m))) =
      PositiveTarget.map (targetShift (m := m) a) c :=
  rfl

end

end PositiveAllowed

end

section

open scoped BigOperators

namespace CyclicAlgebra

abbrev FreeCyclic (p : ℕ) (ι : Type*) := ι → ZMod p → ℤ

variable {p : ℕ} {ι κ : Type*}

def g [NeZero p] : FreeCyclic p ι →+ FreeCyclic p ι where
  toFun x i a := x i (a + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

def D [NeZero p] : FreeCyclic p ι →+ FreeCyclic p ι := g - AddMonoidHom.id _

def N [NeZero p] : FreeCyclic p ι →+ FreeCyclic p ι where
  toFun x i _ := ∑ a : ZMod p, x i a
  map_zero' := by ext i a; simp
  map_add' _ _ := by ext i a; simp [Finset.sum_add_distrib]

def op [NeZero p] (degree : ℕ) : FreeCyclic p ι →+ FreeCyclic p ι :=
  if Odd degree then D else N

def augmentation [NeZero p] [Fintype ι] : FreeCyclic p ι →+ ℤ where
  toFun x := ∑ i, ∑ a : ZMod p, x i a
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

@[simp] theorem g_apply [NeZero p] (x : FreeCyclic p ι) (i : ι) (a : ZMod p) :
    g x i a = x i (a + 1) := rfl

@[simp] theorem D_apply [NeZero p] (x : FreeCyclic p ι) (i : ι) (a : ZMod p) :
    D x i a = x i (a + 1) - x i a := rfl

@[simp] theorem N_apply [NeZero p] (x : FreeCyclic p ι) (i : ι) (a : ZMod p) :
    N x i a = ∑ b : ZMod p, x i b := rfl

@[simp] theorem augmentation_N [NeZero p] [Fintype ι] (x : FreeCyclic p ι) :
    augmentation (N x) = (p : ℤ) * augmentation x := by
  simp only [augmentation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, N_apply]
  simp [ZMod.card, ← Finset.mul_sum]

theorem D_eq_zero_iff [NeZero p] (x : FreeCyclic p ι) :
    D x = 0 ↔ ∀ i a, x i (a + 1) = x i a := by
  constructor
  · intro h i a
    have ha := congrFun (congrFun h i) a
    exact sub_eq_zero.mp (by simpa [D_apply] using ha)
  · intro h
    funext i a
    simp [D_apply, h]

theorem constant_of_D_eq_zero [NeZero p] {x : FreeCyclic p ι} (hx : D x = 0) :
    ∀ i a, x i a = x i 0 := by
  intro i a
  have hstep : ∀ z : ZMod p, x i (z + 1) = x i z := (D_eq_zero_iff x).mp hx i
  have hnat : ∀ n : ℕ, x i (n : ZMod p) = x i 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hstep (n : ZMod p)).trans ih
  rw [← ZMod.natCast_zmod_val a]
  exact hnat a.val

theorem exists_N_of_D_eq_zero [NeZero p] {x : FreeCyclic p ι} (hx : D x = 0) :
    ∃ y, N y = x := by
  let y : FreeCyclic p ι := fun i a => if a = 0 then x i 0 else 0
  refine ⟨y, ?_⟩
  funext i a
  rw [N_apply, constant_of_D_eq_zero hx i a]
  simp [y]

/-- On every free cyclic orbit, a vector whose coordinate sum is zero is a cyclic
difference.  This is the second exactness direction of the two-periodic resolution. -/
theorem exists_D_of_N_eq_zero [NeZero p] {x : FreeCyclic p ι} (hx : N x = 0) :
    ∃ y, D y = x := by
  by_cases hp1 : p = 1
  · let _ : Unique (ZMod p) := hp1 ▸ inferInstance
    have hNx : N x = x := by
      funext i a
      rw [N_apply]
      calc
        (∑ b : ZMod p, x i b) = ∑ _b : ZMod p, x i a := by
          apply Finset.sum_congr rfl
          intro b _
          exact congrArg (x i) (Subsingleton.elim b a)
        _ = x i a := by simp
    have hx0 : x = 0 := by simpa [hNx] using hx
    exact ⟨0, by simp [hx0]⟩
  · have hp : 1 < p := (Nat.one_lt_iff_ne_zero_and_ne_one).2 ⟨NeZero.ne p, hp1⟩
    let _ : Fact (1 < p) := ⟨hp⟩
    let y : FreeCyclic p ι := fun i a => ∑ k ∈ Finset.range a.val, x i (k : ZMod p)
    refine ⟨y, ?_⟩
    funext i a
    rw [D_apply]
    change (∑ k ∈ Finset.range (a + 1).val, x i (k : ZMod p)) -
      (∑ k ∈ Finset.range a.val, x i (k : ZMod p)) = x i a
    have hsum_univ : (∑ b : ZMod p, x i b) = 0 := by
      have h := congrFun (congrFun hx i) 0
      simpa [N_apply] using h
    have hsum_range : (∑ k ∈ Finset.range p, x i (k : ZMod p)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hconvert :
          (∑ k : Fin p, x i (k.val : ZMod p)) = ∑ b : ZMod p, x i b := by
        apply Fintype.sum_equiv (ZMod.finEquiv p)
        intro k
        congr 2
        have hv : (ZMod.finEquiv p k).val = k.val := by
          cases p with
          | zero => exact (NeZero.ne 0 rfl).elim
          | succ p => rfl
        exact (congrArg (fun n : ℕ => (n : ZMod p)) hv.symm).trans
          (ZMod.natCast_zmod_val (ZMod.finEquiv p k))
      exact hconvert.trans hsum_univ
    by_cases ha : a.val + 1 < p
    · have hval : (a + 1).val = a.val + 1 := by
        have hlt : a.val + (1 : ZMod p).val < p := by
          simpa [ZMod.val_one p] using ha
        simpa [ZMod.val_one p] using ZMod.val_add_of_lt hlt
      rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val, add_sub_cancel_left]
    · have hap : a.val + 1 = p := by
        have hva := a.val_lt
        omega
      have hval : (a + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one p, hap, Nat.mod_self]
      have hsum_last :
          (∑ k ∈ Finset.range a.val, x i (k : ZMod p)) + x i a = 0 := by
        rw [← ZMod.natCast_zmod_val a]
        simpa [← hap, Finset.sum_range_succ] using hsum_range
      rw [hval]
      simp only [Finset.sum_range_zero, zero_sub]
      omega

end CyclicAlgebra

end

section

open scoped BigOperators

namespace TargetOrbits

abbrev Label (p m : ℕ) := ZMod p × Fin m

def labelShift {p m : ℕ} (a : ZMod p) : Label p m ≃ Label p m :=
  Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl (Fin m))

@[simp] theorem labelShift_apply {p m : ℕ} (a : ZMod p) (v : Label p m) :
    labelShift a v = (a + v.1, v.2) := rfl

def shiftFinset {p m : ℕ} (a : ZMod p) (s : Finset (Label p m)) :
    Finset (Label p m) := s.map (labelShift a).toEmbedding

@[simp] theorem mem_shiftFinset {p m : ℕ} {a : ZMod p}
    {s : Finset (Label p m)} {v : Label p m} :
    v ∈ shiftFinset a s ↔ (-a + v.1, v.2) ∈ s := by
  constructor
  · intro hv
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hv
    change (a + w.1, w.2) = v at heq
    have h1 : v.1 = a + w.1 := congrArg Prod.fst heq.symm
    have h2 : v.2 = w.2 :=
      (congrArg (fun z : Label p m ↦ z.2) heq).symm
    simpa [h1, h2] using hw
  · intro hv
    refine Finset.mem_map.mpr ⟨(-a + v.1, v.2), hv, ?_⟩
    ext <;> simp

@[simp] theorem shiftFinset_zero {p m : ℕ} (s : Finset (Label p m)) :
    shiftFinset 0 s = s := by ext v; simp

@[simp] theorem shiftFinset_add {p m : ℕ} (a b : ZMod p)
    (s : Finset (Label p m)) :
    shiftFinset a (shiftFinset b s) = shiftFinset (a + b) s := by
  ext v
  simp [neg_add_rev, add_assoc]

def fiber {p m : ℕ} (s : Finset (Label p m)) (j : Fin m) :
    Finset (Label p m) := s.filter fun v ↦ v.2 = j

def Allowed {p m : ℕ} (alpha : ℕ) (s : Finset (Label p m)) : Prop :=
  ∀ j : Fin m, (fiber s j).card ≤ if j.val < alpha then 1 else p - 1

@[simp] theorem fiber_shiftFinset {p m : ℕ} (a : ZMod p)
    (s : Finset (Label p m)) (j : Fin m) :
    fiber (shiftFinset a s) j = shiftFinset a (fiber s j) := by
  ext v
  simp [fiber]

theorem card_shiftFinset {p m : ℕ} (a : ZMod p) (s : Finset (Label p m)) :
    (shiftFinset a s).card = s.card := by simp [shiftFinset]

@[simp] theorem allowed_shiftFinset_iff {p m alpha : ℕ} (a : ZMod p)
    (s : Finset (Label p m)) :
    Allowed alpha (shiftFinset a s) ↔ Allowed alpha s := by
  constructor <;> intro h j
  · have hj := h j
    rw [fiber_shiftFinset, card_shiftFinset] at hj
    exact hj
  · simpa only [fiber_shiftFinset, card_shiftFinset] using h j

theorem mem_shiftFinset_of_mem {p m : ℕ} {a : ZMod p}
    {s : Finset (Label p m)} (hfix : shiftFinset a s = s)
    {v : Label p m} (hv : v ∈ s) : (a + v.1, v.2) ∈ s := by
  rw [← hfix]
  exact Finset.mem_map.mpr ⟨v, hv, rfl⟩

theorem orbit_mem_of_fixed {p m : ℕ} {a : ZMod p}
    {s : Finset (Label p m)} (hfix : shiftFinset a s = s)
    {v : Label p m} (hv : v ∈ s) :
    ∀ n : ℕ, ((n : ZMod p) * a + v.1, v.2) ∈ s := by
  intro n
  induction n with
  | zero => simpa using hv
  | succ n ih =>
      have hs := mem_shiftFinset_of_mem hfix ih
      convert hs using 1
      simp [Nat.cast_succ]
      ring

def signFiberEmbedding {p m : ℕ} (j : Fin m) : ZMod p ↪ Label p m where
  toFun b := (b, j)
  inj' := fun _ _ h ↦ congrArg Prod.fst h

theorem full_fiber_of_fixed {p m : ℕ} [NeZero p] (hp : p.Prime) {a : ZMod p}
    (ha : a ≠ 0) {s : Finset (Label p m)} (hfix : shiftFinset a s = s)
    {v : Label p m} (hv : v ∈ s) :
    Finset.univ.map (signFiberEmbedding v.2) ⊆ fiber s v.2 := by
  let : Fact p.Prime := ⟨hp⟩
  intro w hw
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hw
  obtain ⟨b, rfl⟩ := hw
  simp only [fiber, Finset.mem_filter]
  let z : ZMod p := (b - v.1) * a⁻¹
  have hz := orbit_mem_of_fixed hfix hv z.val
  have hza : (z.val : ZMod p) * a + v.1 = b := by
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    abel
  change (b, v.2) ∈ s ∧ v.2 = v.2
  exact ⟨by simpa only [hza] using hz, rfl⟩

theorem shiftFinset_ne_of_nonzero {p m alpha : ℕ} (hp : p.Prime)
    {a : ZMod p} (ha : a ≠ 0) {s : Finset (Label p m)}
    (hsne : s.Nonempty) (hallowed : Allowed alpha s) :
    shiftFinset a s ≠ s := by
  let : NeZero p := ⟨hp.ne_zero⟩
  intro hfix
  obtain ⟨v, hv⟩ := hsne
  have hsub := full_fiber_of_fixed hp ha hfix hv
  have hlower := Finset.card_le_card hsub
  have hcardMap :
      (Finset.univ.map (signFiberEmbedding (p := p) (m := m) v.2)).card = p := by
    simp [ZMod.card]
  rw [hcardMap] at hlower
  have hupper := hallowed v.2
  have hp2 := hp.two_le
  split at hupper
  · omega
  · omega

def AllowedFace (p m alpha q : ℕ) :=
  {s : Finset (Label p m) // s.card = q + 1 ∧ Allowed alpha s}

noncomputable instance (p m alpha q : ℕ) [NeZero p] : Fintype (AllowedFace p m alpha q) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

noncomputable def shiftFace {p m alpha q : ℕ} (a : ZMod p)
    (s : AllowedFace p m alpha q) : AllowedFace p m alpha q :=
  ⟨shiftFinset a s.1,
    by rw [card_shiftFinset, s.2.1]; exact ⟨rfl, (allowed_shiftFinset_iff a s.1).2 s.2.2⟩⟩

@[simp] theorem shiftFace_zero {p m alpha q : ℕ} (s : AllowedFace p m alpha q) :
    shiftFace 0 s = s := by apply Subtype.ext; simp [shiftFace]

@[simp] theorem shiftFace_add {p m alpha q : ℕ} (a b : ZMod p)
    (s : AllowedFace p m alpha q) :
    shiftFace a (shiftFace b s) = shiftFace (a + b) s := by
  apply Subtype.ext
  simp [shiftFace]

theorem allowedFace_nonempty {p m alpha q : ℕ} (s : AllowedFace p m alpha q) :
    s.1.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := s.2.1
  rw [h] at hc
  simp at hc

theorem shiftFace_eq_self_iff {p m alpha q : ℕ} (hp : p.Prime)
    (a : ZMod p) (s : AllowedFace p m alpha q) :
    shiftFace a s = s ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    apply shiftFinset_ne_of_nonzero hp ha (allowedFace_nonempty s) s.2.2
    exact congrArg Subtype.val h
  · rintro rfl
    simp

def OrbitRel {p m alpha q : ℕ}
    (x y : AllowedFace p m alpha q) : Prop :=
  ∃ a : ZMod p, shiftFace a x = y

theorem orbitRel_refl {p m alpha q : ℕ} (x : AllowedFace p m alpha q) :
    OrbitRel x x := ⟨0, by simp⟩

theorem orbitRel_symm {p m alpha q : ℕ} {x y : AllowedFace p m alpha q} :
    OrbitRel x y → OrbitRel y x := by
  rintro ⟨a, rfl⟩
  refine ⟨-a, ?_⟩
  simp only [shiftFace_add, neg_add_cancel, shiftFace_zero]

theorem orbitRel_trans {p m alpha q : ℕ} {x y z : AllowedFace p m alpha q} :
    OrbitRel x y → OrbitRel y z → OrbitRel x z := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨b + a, by simp [add_comm]⟩

def orbitSetoid (p m alpha q : ℕ) : Setoid (AllowedFace p m alpha q) where
  r := OrbitRel
  iseqv := ⟨orbitRel_refl, orbitRel_symm, orbitRel_trans⟩

abbrev FaceOrbit (p m alpha q : ℕ) := Quotient (orbitSetoid p m alpha q)

noncomputable instance (p m alpha q : ℕ) [NeZero p] :
    Fintype (FaceOrbit p m alpha q) := Fintype.ofFinite _

def orbitMk {p m alpha q : ℕ} (x : AllowedFace p m alpha q) :
    FaceOrbit p m alpha q := Quotient.mk (orbitSetoid p m alpha q) x

noncomputable def orbitRep {p m alpha q : ℕ} (O : FaceOrbit p m alpha q) :
    AllowedFace p m alpha q := Quotient.out O

@[simp] theorem orbitMk_rep {p m alpha q : ℕ} (O : FaceOrbit p m alpha q) :
    orbitMk (orbitRep O) = O := by
  change Quotient.mk (orbitSetoid p m alpha q) (Quotient.out O) = O
  exact Quotient.out_eq O

theorem orbitMk_shiftFace {p m alpha q : ℕ} (a : ZMod p)
    (x : AllowedFace p m alpha q) : orbitMk (shiftFace a x) = orbitMk x := by
  change Quotient.mk (orbitSetoid p m alpha q) (shiftFace a x) =
    Quotient.mk (orbitSetoid p m alpha q) x
  exact Quotient.sound ⟨-a, by simp⟩

theorem exists_orbitCoord {p m alpha q : ℕ} (x : AllowedFace p m alpha q) :
    ∃ a : ZMod p, shiftFace a (orbitRep (orbitMk x)) = x := by
  have hq : orbitMk (orbitRep (orbitMk x)) = orbitMk x := orbitMk_rep _
  change Quotient.mk (orbitSetoid p m alpha q) (orbitRep (orbitMk x)) =
    Quotient.mk (orbitSetoid p m alpha q) x at hq
  exact Quotient.exact hq

noncomputable def orbitCoord {p m alpha q : ℕ} (x : AllowedFace p m alpha q) :
    ZMod p := Classical.choose (exists_orbitCoord x)

theorem orbitCoord_spec {p m alpha q : ℕ} (x : AllowedFace p m alpha q) :
    shiftFace (orbitCoord x) (orbitRep (orbitMk x)) = x :=
  Classical.choose_spec (exists_orbitCoord x)

theorem shiftFace_left_cancel {p m alpha q : ℕ} (hp : p.Prime)
    {a b : ZMod p} {x : AllowedFace p m alpha q}
    (h : shiftFace a x = shiftFace b x) : a = b := by
  have h' := congrArg (shiftFace (-b)) h
  simp only [shiftFace_add] at h'
  have hz : shiftFace (a - b) x = x := by
    simpa only [add_comm (-b) a, sub_eq_add_neg, neg_add_cancel, shiftFace_zero] using h'
  have hz0 := (shiftFace_eq_self_iff hp (a - b) x).1 hz
  exact sub_eq_zero.mp hz0

@[simp] theorem orbitCoord_shiftFace {p m alpha q : ℕ} (hp : p.Prime)
    (b : ZMod p) (x : AllowedFace p m alpha q) :
    orbitCoord (shiftFace b x) = b + orbitCoord x := by
  apply shiftFace_left_cancel hp (x := orbitRep (orbitMk x))
  have hs := orbitCoord_spec (shiftFace b x)
  rw [orbitMk_shiftFace] at hs
  rw [hs]
  calc
    shiftFace b x = shiftFace b
        (shiftFace (orbitCoord x) (orbitRep (orbitMk x))) := by
          rw [orbitCoord_spec]
    _ = shiftFace (b + orbitCoord x) (orbitRep (orbitMk x)) :=
      shiftFace_add _ _ _

theorem orbitCoord_rep {p m alpha q : ℕ} (hp : p.Prime)
    (O : FaceOrbit p m alpha q) : orbitCoord (orbitRep O) = 0 := by
  apply shiftFace_left_cancel hp (x := orbitRep O)
  have hs := orbitCoord_spec (orbitRep O)
  rw [orbitMk_rep] at hs
  simpa using hs

noncomputable def faceOrbitEquiv {p m alpha q : ℕ} (hp : p.Prime) :
    FaceOrbit p m alpha q × ZMod p ≃ AllowedFace p m alpha q where
  toFun z := shiftFace z.2 (orbitRep z.1)
  invFun x := (orbitMk x, orbitCoord x)
  left_inv z := by
    change (orbitMk (shiftFace z.2 (orbitRep z.1)),
      orbitCoord (shiftFace z.2 (orbitRep z.1))) = z
    apply Prod.ext
    · rw [orbitMk_shiftFace, orbitMk_rep]
    · rw [orbitCoord_shiftFace hp, orbitCoord_rep hp, add_zero]
  right_inv x := orbitCoord_spec x

abbrev FaceChain (p m alpha q : ℕ) := AllowedFace p m alpha q →₀ ℤ

noncomputable def chainCoords {p m alpha q : ℕ} (hp : p.Prime) :
    FaceChain p m alpha q ≃ₗ[ℤ] CyclicAlgebra.FreeCyclic p (FaceOrbit p m alpha q) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact
    { toFun := fun c O a ↦ c (faceOrbitEquiv hp (O, a))
      invFun := fun x ↦
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (AllowedFace p m alpha q)).symm
          (fun s ↦ x (orbitMk s) (orbitCoord s))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := by
        intro c
        apply Finsupp.ext
        intro s
        change c (faceOrbitEquiv hp (orbitMk s, orbitCoord s)) = c s
        exact congrArg c ((faceOrbitEquiv hp).apply_symm_apply s)
      right_inv := by
        intro x
        funext O a
        change x (orbitMk (faceOrbitEquiv hp (O, a)))
            (orbitCoord (faceOrbitEquiv hp (O, a))) = x O a
        exact congrArg (fun z ↦ x z.1 z.2)
          ((faceOrbitEquiv hp).symm_apply_apply (O, a)) }

@[simp] theorem chainCoords_apply {p m alpha q : ℕ} (hp : p.Prime)
    (c : FaceChain p m alpha q) (O : FaceOrbit p m alpha q) (a : ZMod p) :
    chainCoords hp c O a = c (shiftFace a (orbitRep O)) := rfl

/-- The generator in the orbitwise reoriented basis.  Thus translation has
coefficient `+1` along every chosen oriented orbit. -/
noncomputable def reorientedShift {p m alpha q : ℕ} (hp : p.Prime) :
    FaceChain p m alpha q →+ FaceChain p m alpha q := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (chainCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.g.comp (chainCoords hp).toAddEquiv.toAddMonoidHom)

/-- `tau = g - 1` in the reoriented orbit basis. -/
noncomputable def tau {p m alpha q : ℕ} (hp : p.Prime) :
    FaceChain p m alpha q →+ FaceChain p m alpha q :=
  reorientedShift hp - AddMonoidHom.id _

/-- The orbit norm `1 + g + ⋯ + g^(p-1)` in the reoriented orbit basis. -/
noncomputable def normOp {p m alpha q : ℕ} (hp : p.Prime) :
    FaceChain p m alpha q →+ FaceChain p m alpha q := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (chainCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.N.comp (chainCoords hp).toAddEquiv.toAddMonoidHom)

@[simp] theorem chainCoords_reorientedShift {p m alpha q : ℕ} [NeZero p]
    (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    chainCoords hp (reorientedShift hp c) =
      CyclicAlgebra.g (chainCoords hp c) := by
  change chainCoords hp ((chainCoords hp).symm
      (CyclicAlgebra.g (chainCoords hp c))) = _
  rw [(chainCoords hp).apply_symm_apply]

@[simp] theorem chainCoords_tau {p m alpha q : ℕ} [NeZero p] (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    chainCoords hp (tau hp c) = CyclicAlgebra.D (chainCoords hp c) := by
  rw [show tau hp c = reorientedShift hp c - c by rfl, map_sub,
    chainCoords_reorientedShift]
  rfl

@[simp] theorem chainCoords_normOp {p m alpha q : ℕ} [NeZero p] (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    chainCoords hp (normOp hp c) = CyclicAlgebra.N (chainCoords hp c) := by
  change chainCoords hp ((chainCoords hp).symm
      (CyclicAlgebra.N (chainCoords hp c))) = _
  rw [(chainCoords hp).apply_symm_apply]

/-! ## One positive allowed module containing every degree

The sigma index excludes the empty face because every `AllowedFace ... q` has
cardinality `q + 1`.  This is the ambient module used by periodic descent: the
boundary can change `q`, while cyclic translation preserves it. -/

abbrev TotalFace (p m alpha : ℕ) := Σ q : ℕ, AllowedFace p m alpha q

abbrev PositiveAllowedFinset (p m alpha : ℕ) :=
  {s : Finset (Label p m) // s.Nonempty ∧ Allowed alpha s}

/-- Forgetting degree identifies the sigma of homogeneous nonempty faces with
all nonempty allowed finsets. -/
noncomputable def totalFaceEquivPositive (p m alpha : ℕ) :
    TotalFace p m alpha ≃ PositiveAllowedFinset p m alpha := by
  let f : TotalFace p m alpha → PositiveAllowedFinset p m alpha :=
    fun z ↦ ⟨z.2.1, allowedFace_nonempty z.2, z.2.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨q, s⟩ ⟨r, t⟩ h
    have hst : s.1 = t.1 := congrArg Subtype.val h
    have hq : q = r := by
      have hs := s.2.1
      have ht := t.2.1
      rw [hst] at hs
      omega
    apply Sigma.ext hq
    cases hq
    exact heq_of_eq (Subtype.ext hst)
  · intro s
    have hs : 0 < s.1.card := Finset.card_pos.mpr s.2.1
    refine ⟨⟨s.1.card - 1, ⟨s.1, by omega, s.2.2⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

noncomputable instance (p m alpha : ℕ) [NeZero p] :
    Fintype (PositiveAllowedFinset p m alpha) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

noncomputable instance (p m alpha : ℕ) [NeZero p] :
    Fintype (TotalFace p m alpha) :=
  Fintype.ofEquiv (PositiveAllowedFinset p m alpha)
    (totalFaceEquivPositive p m alpha).symm

abbrev TotalOrbit (p m alpha : ℕ) := Σ q : ℕ, FaceOrbit p m alpha q

/-- Orbit/coordinate parametrization simultaneously in every positive degree. -/
noncomputable def totalOrbitEquiv {p m alpha : ℕ} (hp : p.Prime) :
    TotalOrbit p m alpha × ZMod p ≃ TotalFace p m alpha where
  toFun z := ⟨z.1.1, faceOrbitEquiv hp (z.1.2, z.2)⟩
  invFun s := ⟨⟨s.1, orbitMk s.2⟩, orbitCoord s.2⟩
  left_inv z := by
    rcases z with ⟨⟨q, O⟩, a⟩
    change (⟨⟨q, orbitMk (faceOrbitEquiv hp (O, a))⟩,
      orbitCoord (faceOrbitEquiv hp (O, a))⟩ :
        TotalOrbit p m alpha × ZMod p) = ⟨⟨q, O⟩, a⟩
    have h := (faceOrbitEquiv hp).symm_apply_apply (O, a)
    exact congrArg (fun z : FaceOrbit p m alpha q × ZMod p ↦
      (⟨⟨q, z.1⟩, z.2⟩ : TotalOrbit p m alpha × ZMod p)) h
  right_inv s := by
    rcases s with ⟨q, s⟩
    change (⟨q, faceOrbitEquiv hp (orbitMk s, orbitCoord s)⟩ :
      TotalFace p m alpha) = ⟨q, s⟩
    exact Sigma.ext rfl (heq_of_eq ((faceOrbitEquiv hp).apply_symm_apply s))

abbrev TotalChain (p m alpha : ℕ) := TotalFace p m alpha →₀ ℤ

/-- The total positive allowed chain module is a direct union of free cyclic
orbits, with one chosen transported orientation on each orbit. -/
noncomputable def totalChainCoords {p m alpha : ℕ} (hp : p.Prime) :
    TotalChain p m alpha ≃ₗ[ℤ]
      CyclicAlgebra.FreeCyclic p (TotalOrbit p m alpha) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact
    { toFun := fun c O a ↦ c (totalOrbitEquiv hp (O, a))
      invFun := fun x ↦
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (TotalFace p m alpha)).symm
          (fun s ↦ x ⟨s.1, orbitMk s.2⟩ (orbitCoord s.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := by
        intro c
        apply Finsupp.ext
        intro s
        change c (totalOrbitEquiv hp
          (⟨s.1, orbitMk s.2⟩, orbitCoord s.2)) = c s
        exact congrArg c ((totalOrbitEquiv hp).apply_symm_apply s)
      right_inv := by
        intro x
        funext O a
        change x ⟨(totalOrbitEquiv hp (O, a)).1,
            orbitMk (totalOrbitEquiv hp (O, a)).2⟩
            (orbitCoord (totalOrbitEquiv hp (O, a)).2) = x O a
        exact congrArg (fun z ↦ x z.1 z.2)
          ((totalOrbitEquiv hp).symm_apply_apply (O, a)) }

@[simp] theorem totalChainCoords_apply {p m alpha : ℕ} (hp : p.Prime)
    (c : TotalChain p m alpha) (O : TotalOrbit p m alpha) (a : ZMod p) :
    totalChainCoords hp c O a = c (totalOrbitEquiv hp (O, a)) := rfl

noncomputable def totalTau {p m alpha : ℕ} (hp : p.Prime) :
    TotalChain p m alpha →+ TotalChain p m alpha := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (totalChainCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.D.comp (totalChainCoords hp).toAddEquiv.toAddMonoidHom)

noncomputable def totalNorm {p m alpha : ℕ} (hp : p.Prime) :
    TotalChain p m alpha →+ TotalChain p m alpha := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (totalChainCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.N.comp (totalChainCoords hp).toAddEquiv.toAddMonoidHom)

@[simp] theorem totalChainCoords_tau {p m alpha : ℕ} [NeZero p]
    (hp : p.Prime) (c : TotalChain p m alpha) :
    totalChainCoords hp (totalTau hp c) =
      CyclicAlgebra.D (totalChainCoords hp c) := by
  change totalChainCoords hp ((totalChainCoords hp).symm
    (CyclicAlgebra.D (totalChainCoords hp c))) = _
  rw [(totalChainCoords hp).apply_symm_apply]

@[simp] theorem totalChainCoords_norm {p m alpha : ℕ} [NeZero p]
    (hp : p.Prime) (c : TotalChain p m alpha) :
    totalChainCoords hp (totalNorm hp c) =
      CyclicAlgebra.N (totalChainCoords hp c) := by
  change totalChainCoords hp ((totalChainCoords hp).symm
    (CyclicAlgebra.N (totalChainCoords hp c))) = _
  rw [(totalChainCoords hp).apply_symm_apply]

end TargetOrbits

end

section

open scoped BigOperators

namespace TargetOrientation

open TargetChains TargetOrbits LabelChainMap

variable {p m : ℕ} [NeZero p]

noncomputable local instance : LinearOrder (Label p m) :=
  LabelChainMap.targetLinearOrder

omit [NeZero p] in
theorem targetShift_injective (a : ZMod p) :
    Function.Injective (targetShift (m := m) a) := by
  intro x y h
  apply Prod.ext
  · have h1 := congrArg Prod.fst h
    dsimp [targetShift] at h1
    exact add_left_cancel h1
  · simpa [targetShift] using congrArg Prod.snd h

omit [NeZero p] in
@[simp] theorem image_targetShift (a : ZMod p) (s : Finset (Label p m)) :
    s.image (targetShift a) = shiftFinset a s := by
  ext v
  simp only [Finset.mem_image, mem_shiftFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [targetShift]
  · intro hv
    refine ⟨(-a + v.1, v.2), hv, ?_⟩
    ext <;> simp [targetShift]

noncomputable def targetOrientation (a : ZMod p) (s : Finset (Label p m)) : ℤˣ :=
  Orientation.imageSign s (targetShift a) (targetShift_injective a).injOn

theorem targetAct_single_one (a : ZMod p) (s : Finset (Label p m)) :
    targetAct a (Finsupp.single s 1) =
      Finsupp.single (shiftFinset a s) (targetOrientation a s : ℤ) := by
  change TargetChains.map (targetShift a) (Finsupp.single s 1) = _
  have h := TargetChains.map_single_of_injOn (targetShift a) s
    (targetShift_injective a).injOn
  have himage :
      @Finset.image _ _ LabelChainMap.targetLinearOrder.toDecidableEq
        (targetShift a) s = shiftFinset a s := by
    ext v
    simp only [Finset.mem_image, mem_shiftFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [targetShift]
    · intro hv
      refine ⟨(-a + v.1, v.2), hv, ?_⟩
      ext <;> simp [targetShift]
  rw [himage] at h
  exact h

theorem targetAct_add (a b : ZMod p) (c : TargetChain p m) :
    targetAct a (targetAct b c) = targetAct (a + b) c := by
  change TargetChains.map (targetShift a) (TargetChains.map (targetShift b) c) =
    TargetChains.map (targetShift (a + b)) c
  apply (TargetChains.toExterior ℤ (Label p m)).injective
  rw [TargetChains.toExterior_map, TargetChains.toExterior_map,
    TargetChains.toExterior_map]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      change TargetChains.vertexMap (targetShift a)
          (TargetChains.vertexMap (targetShift b) x) =
        TargetChains.vertexMap (targetShift (a + b)) x at hx
      change TargetChains.vertexMap (targetShift a)
          (TargetChains.vertexMap (targetShift b) y) =
        TargetChains.vertexMap (targetShift (a + b)) y at hy
      change TargetChains.vertexMap (targetShift a)
          (TargetChains.vertexMap (targetShift b) (x + y)) =
        TargetChains.vertexMap (targetShift (a + b)) (x + y)
      rw [map_add, map_add, map_add, hx, hy]
  | single v z =>
      change TargetChains.vertexMap (targetShift a)
          (TargetChains.vertexMap (targetShift b) (Finsupp.single v z)) =
        TargetChains.vertexMap (targetShift (a + b)) (Finsupp.single v z)
      rw [TargetChains.vertexMap_single, TargetChains.vertexMap_single,
        TargetChains.vertexMap_single]
      congr 1
      ext <;> simp [targetShift, add_assoc]

theorem targetOrientation_add (a b : ZMod p) (s : Finset (Label p m)) :
    targetOrientation (a + b) s =
      targetOrientation a (shiftFinset b s) * targetOrientation b s := by
  have h := targetAct_add a b (Finsupp.single s 1)
  rw [targetAct_single_one, targetAct_single_one] at h
  have hone :
      Finsupp.single (shiftFinset b s) (targetOrientation b s : ℤ) =
        (targetOrientation b s : ℤ) •
          Finsupp.single (shiftFinset b s) 1 := by
    ext t
    by_cases ht : t = shiftFinset b s <;> simp [ht]
  rw [hone, map_smul, targetAct_single_one, shiftFinset_add] at h
  have hc := congrArg (fun c : TargetChain p m ↦ c (shiftFinset (a + b) s)) h
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same] at hc
  apply Units.ext
  simpa [mul_comm] using hc.symm

@[simp] theorem targetOrientation_zero (s : Finset (Label p m)) :
    targetOrientation 0 s = 1 := by
  have h := targetOrientation_add 0 0 s
  simp only [zero_add, shiftFinset_zero] at h
  have h' := congrArg (fun z : ℤˣ ↦ (targetOrientation 0 s)⁻¹ * z) h
  simpa using h'.symm

section FixedDegree

variable {alpha q : ℕ}

/-- Orbit coordinates with the cyclic parameter reversed.  In this convention
actual target translation by `+1` becomes `x(a) ↦ x(a+1)`. -/
noncomputable def negFaceOrbitEquiv (hp : p.Prime) :
    FaceOrbit p m alpha q × ZMod p ≃ AllowedFace p m alpha q :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.neg (ZMod p))).trans (faceOrbitEquiv hp)

omit [NeZero p] in
@[simp] theorem negFaceOrbitEquiv_apply (hp : p.Prime)
    (O : FaceOrbit p m alpha q) (a : ZMod p) :
    negFaceOrbitEquiv hp (O, a) = shiftFace (-a) (orbitRep O) := rfl

/-- The unit by which the transported exterior orientation differs from the
canonical increasing orientation of its underlying finset. -/
noncomputable def orbitWeight (_hp : p.Prime)
    (z : FaceOrbit p m alpha q × ZMod p) : ℤˣ :=
  targetOrientation (-z.2) (orbitRep z.1).1

/-- Coefficients in the genuinely transported exterior basis
`targetAct (-a) [orbitRep O]`. -/
noncomputable def orientedChainCoords (hp : p.Prime) :
    FaceChain p m alpha q ≃ₗ[ℤ]
      CyclicAlgebra.FreeCyclic p (FaceOrbit p m alpha q) := by
  let e : FaceOrbit p m alpha q × ZMod p ≃ AllowedFace p m alpha q :=
    negFaceOrbitEquiv (m := m) (alpha := alpha) (q := q) hp
  let w : FaceOrbit p m alpha q × ZMod p → ℤˣ :=
    orbitWeight (m := m) (alpha := alpha) (q := q) hp
  exact
    { toFun := fun c O a ↦ (↑((w (O, a))⁻¹) : ℤ) * c (e (O, a))
      invFun := fun x ↦
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (AllowedFace p m alpha q)).symm
          (fun s ↦ (w (e.symm s) : ℤ) * x (e.symm s).1 (e.symm s).2)
      map_add' := by intros; funext O a; simp [mul_add]
      map_smul' := by
        intro z c
        funext O a
        change (↑((w (O, a))⁻¹) : ℤ) *
            (z * c (e (O, a))) =
          z * ((↑((w (O, a))⁻¹) : ℤ) * c (e (O, a)))
        ring
      left_inv := by
        intro c
        apply Finsupp.ext
        intro s
        rw [Finsupp.linearEquivFunOnFinite_symm_apply]
        change (w (e.symm s) : ℤ) *
            ((↑((w (e.symm s))⁻¹) : ℤ) * c (e (e.symm s))) = c s
        rw [e.apply_symm_apply]
        rw [← mul_assoc, Units.mul_inv, one_mul]
      right_inv := by
        intro x
        funext O a
        change (↑((w (O, a))⁻¹) : ℤ) *
            ((w (e.symm (e (O, a))) : ℤ) *
              x (e.symm (e (O, a))).1 (e.symm (e (O, a))).2) = x O a
        rw [e.symm_apply_apply]
        rw [← mul_assoc, Units.inv_mul, one_mul] }

@[simp] theorem orientedChainCoords_apply (hp : p.Prime)
    (c : FaceChain p m alpha q) (O : FaceOrbit p m alpha q) (a : ZMod p) :
    orientedChainCoords hp c O a =
      (↑((targetOrientation (-a) (orbitRep O).1)⁻¹) : ℤ) *
        c (shiftFace (-a) (orbitRep O)) := rfl

/-- The restriction of the *actual exterior action* `targetAct 1` to a
homogeneous allowed-face module, written coefficientwise. -/
noncomputable def actualFaceAct :
    FaceChain p m alpha q →ₗ[ℤ] FaceChain p m alpha q where
  toFun c :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (AllowedFace p m alpha q)).symm
      (fun t ↦ (targetOrientation 1 (shiftFace (-1) t).1 : ℤ) *
        c (shiftFace (-1) t))
  map_add' c d := by
    apply (Finsupp.linearEquivFunOnFinite ℤ ℤ
      (AllowedFace p m alpha q)).injective
    rw [(Finsupp.linearEquivFunOnFinite ℤ ℤ
        (AllowedFace p m alpha q)).apply_symm_apply, map_add,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (AllowedFace p m alpha q)).apply_symm_apply,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (AllowedFace p m alpha q)).apply_symm_apply]
    funext t
    simp [mul_add]
  map_smul' z c := by
    apply (Finsupp.linearEquivFunOnFinite ℤ ℤ
      (AllowedFace p m alpha q)).injective
    rw [(Finsupp.linearEquivFunOnFinite ℤ ℤ
        (AllowedFace p m alpha q)).apply_symm_apply, map_smul,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (AllowedFace p m alpha q)).apply_symm_apply]
    funext t
    change _ * (z * _) = z * (_ * _)
    ring

@[simp] theorem actualFaceAct_apply (c : FaceChain p m alpha q)
    (t : AllowedFace p m alpha q) :
    actualFaceAct c t =
      (targetOrientation 1 (shiftFace (-1) t).1 : ℤ) *
        c (shiftFace (-1) t) := by
  let f : AllowedFace p m alpha q → ℤ := fun u ↦
    (targetOrientation 1 (shiftFace (-1) u).1 : ℤ) *
      c (shiftFace (-1) u)
  change ((Finsupp.linearEquivFunOnFinite ℤ ℤ
    (AllowedFace p m alpha q)).symm f) t = f t
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℤ ℤ
    (AllowedFace p m alpha q)).apply_symm_apply f) t

/-- Forget the cardinality/allowedness witness and regard a fixed-degree
allowed-face chain as an ordinary exterior target chain. -/
noncomputable def faceInclusion :
    FaceChain p m alpha q →ₗ[ℤ] TargetChain p m :=
  Finsupp.lmapDomain ℤ ℤ (fun s : AllowedFace p m alpha q ↦ s.1)

omit [NeZero p] in
@[simp] theorem faceInclusion_single (s : AllowedFace p m alpha q) (z : ℤ) :
    faceInclusion (p := p) (m := m) (alpha := alpha) (q := q)
        (Finsupp.single s z) = Finsupp.single s.1 z := by
  simp [faceInclusion]

/-- **Actual-action conjugacy.**  With orbit parameter reversed and each
canonical face reoriented by its exterior permutation sign, the concrete
`targetAct (+1)` restriction is exactly `CyclicAlgebra.g`. -/
theorem orientedChainCoords_actualFaceAct (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    orientedChainCoords hp (actualFaceAct c) =
      CyclicAlgebra.g (orientedChainCoords hp c) := by
  funext O a
  rw [orientedChainCoords_apply, actualFaceAct_apply,
    CyclicAlgebra.g_apply, orientedChainCoords_apply]
  have hshift :
      shiftFace (-1) (shiftFace (-a) (orbitRep O)) =
        shiftFace (-(a + 1)) (orbitRep O) := by
    rw [shiftFace_add]
    congr 1
    abel
  rw [hshift]
  have hw := targetOrientation_add (p := p) (m := m)
    1 (-(a + 1)) (orbitRep O).1
  have hadd : (1 : ZMod p) + -(a + 1) = -a := by abel
  rw [hadd] at hw
  rw [hw]
  let u := targetOrientation 1 (shiftFace (-(a + 1)) (orbitRep O)).1
  let v := targetOrientation (-(a + 1)) (orbitRep O).1
  have huv : (u * v)⁻¹ * u = v⁻¹ := by
    calc
      (u * v)⁻¹ * u = (v⁻¹ * u⁻¹) * u := by rw [mul_inv_rev]
      _ = v⁻¹ * (u⁻¹ * u) := by rw [mul_assoc]
      _ = v⁻¹ := by simp
  have huvZ := congrArg (fun z : ℤˣ ↦ (z : ℤ)) huv
  simp only [Units.val_mul] at huvZ
  change (↑((u * v)⁻¹) : ℤ) * ((u : ℤ) * _) =
    (↑(v⁻¹) : ℤ) * _
  rw [← mul_assoc, huvZ]

/-- The concrete exterior translation difference `targetAct (+1) - id`,
restricted to a fixed allowed degree. -/
noncomputable def actualTau :
    FaceChain p m alpha q →+ FaceChain p m alpha q :=
  actualFaceAct.toAddMonoidHom - AddMonoidHom.id _

/-- The orbit norm transported through the sign-corrected coordinates. -/
noncomputable def actualNorm (hp : p.Prime) :
    FaceChain p m alpha q →+ FaceChain p m alpha q :=
  (orientedChainCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.N.comp
      (orientedChainCoords hp).toAddEquiv.toAddMonoidHom)

@[simp] theorem orientedChainCoords_actualTau (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    orientedChainCoords hp (actualTau c) =
      CyclicAlgebra.D (orientedChainCoords hp c) := by
  rw [show actualTau c = actualFaceAct c - c by rfl, map_sub,
    orientedChainCoords_actualFaceAct]
  rfl

@[simp] theorem orientedChainCoords_actualNorm (hp : p.Prime)
    (c : FaceChain p m alpha q) :
    orientedChainCoords hp (actualNorm hp c) =
      CyclicAlgebra.N (orientedChainCoords hp c) := by
  change orientedChainCoords hp ((orientedChainCoords hp).symm
      (CyclicAlgebra.N (orientedChainCoords hp c))) = _
  rw [(orientedChainCoords hp).apply_symm_apply]

end FixedDegree

end TargetOrientation

end

section

open scoped BigOperators

namespace SignedTargetOrbits

open TargetChains TargetOrbits

variable {p m alpha : ℕ} [NeZero p]

noncomputable local instance : LinearOrder (Label p m) :=
  LabelChainMap.targetLinearOrder

noncomputable abbrev PChain (p m : ℕ) := PositiveTarget.Chain ℤ (Label p m)

/-- The actual exterior-algebra action induced by translation of target vertices. -/
noncomputable def targetAct (a : ZMod p) : PChain p m →ₗ[ℤ] PChain p m :=
  PositiveTarget.map (LabelChainMap.targetShift (m := m) a)

omit [NeZero p] in
theorem targetShift_injective (a : ZMod p) :
    Function.Injective (LabelChainMap.targetShift (m := m) a) := by
  intro x y h
  apply Prod.ext
  · exact add_left_cancel (congrArg Prod.fst h)
  · simpa [LabelChainMap.targetShift] using congrArg Prod.snd h

omit [NeZero p] in
@[simp] theorem image_targetShift (a : ZMod p) (s : Finset (Label p m)) :
    s.image (LabelChainMap.targetShift a) = shiftFinset a s := by
  ext v
  simp only [Finset.mem_image, mem_shiftFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [LabelChainMap.targetShift]
  · intro hv
    refine ⟨(-a + v.1, v.2), hv, ?_⟩
    ext <;> simp [LabelChainMap.targetShift]

noncomputable def orientation (a : ZMod p) (s : Finset (Label p m)) : ℤˣ :=
  Orientation.imageSign s (LabelChainMap.targetShift a)
    (targetShift_injective a).injOn

omit [NeZero p] in
theorem shiftFinset_nonempty (a : ZMod p) {s : Finset (Label p m)}
    (hs : s.Nonempty) : (shiftFinset a s).Nonempty := by
  rcases hs with ⟨v, hv⟩
  exact ⟨labelShift a v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩

noncomputable def positiveSingle (s : Finset (Label p m))
    (hs : s.Nonempty) : PChain p m :=
  ⟨Finsupp.single s 1, by
    change (Finsupp.single s (1 : ℤ)) ∅ = 0
    simp [Finset.nonempty_iff_ne_empty.mp hs]⟩

omit [NeZero p] in
@[simp] theorem positiveSingle_coe (s : Finset (Label p m)) (hs : s.Nonempty) :
    (positiveSingle s hs : TargetChains.FullChain ℤ (Label p m)) =
      Finsupp.single s 1 := rfl

@[simp] theorem targetAct_positiveSingle (a : ZMod p)
    (s : Finset (Label p m)) (hs : s.Nonempty) :
    targetAct a (positiveSingle s hs) =
      (orientation a s : ℤ) •
        positiveSingle (shiftFinset a s)
          (shiftFinset_nonempty a hs) := by
  apply Subtype.ext
  simp only [targetAct, PositiveTarget.map, TargetChains.reducedMap,
    LinearMap.comp_apply]
  rw [show TargetChains.positiveInclusion ℤ (Label p m)
      (positiveSingle s hs) = Finsupp.single s 1 by rfl]
  have hmap : TargetChains.map (LabelChainMap.targetShift a)
      (Finsupp.single s 1) =
      Finsupp.single (shiftFinset a s) (orientation a s : ℤ) := by
    have h := TargetChains.map_single_of_injOn
      (LabelChainMap.targetShift a) s (targetShift_injective a).injOn
    have himage :
        @Finset.image _ _ LabelChainMap.targetLinearOrder.toDecidableEq
          (LabelChainMap.targetShift a) s = shiftFinset a s := by
      ext v
      simp only [Finset.mem_image, mem_shiftFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [LabelChainMap.targetShift]
      · intro hv
        refine ⟨(-a + v.1, v.2), hv, ?_⟩
        ext <;> simp [LabelChainMap.targetShift]
    rw [himage] at h
    exact h
  rw [hmap]
  have hne : shiftFinset a s ≠ ∅ := by
    exact Finset.nonempty_iff_ne_empty.mp (shiftFinset_nonempty a hs)
  change (Finsupp.single (shiftFinset a s) (orientation a s : ℤ) -
      Finsupp.single ∅
        ((Finsupp.single (shiftFinset a s) (orientation a s : ℤ)) ∅)) = _
  ext t
  by_cases ht : t = ∅ <;> simp [ht, hne, positiveSingle]

/-- Translation on the sigma-indexed positive allowed faces. -/
noncomputable def shiftTotalFace (a : ZMod p)
    (s : TotalFace p m alpha) : TotalFace p m alpha :=
  ⟨s.1, shiftFace a s.2⟩

omit [NeZero p] in
@[simp] theorem shiftTotalFace_zero (s : TotalFace p m alpha) :
    shiftTotalFace 0 s = s := by
  rcases s with ⟨q, s⟩
  simp [shiftTotalFace]

omit [NeZero p] in
@[simp] theorem shiftTotalFace_add (a b : ZMod p)
    (s : TotalFace p m alpha) :
    shiftTotalFace a (shiftTotalFace b s) = shiftTotalFace (a + b) s := by
  rcases s with ⟨q, s⟩
  simp [shiftTotalFace]

def totalFaceVal (s : TotalFace p m alpha) : Finset (Label p m) := s.2.1

omit [NeZero p] in
theorem totalFaceVal_injective :
    Function.Injective (totalFaceVal (p := p) (m := m) (alpha := alpha)) := by
  rintro ⟨q, s⟩ ⟨r, t⟩ h
  have hq : q = r := by
    have hs := s.2.1
    have ht := t.2.1
    change s.1 = t.1 at h
    rw [h] at hs
    omega
  apply Sigma.ext hq
  cases hq
  exact heq_of_eq (Subtype.ext h)

omit [NeZero p] in
theorem totalFaceVal_ne_empty (s : TotalFace p m alpha) :
    totalFaceVal s ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp (allowedFace_nonempty s.2)

/-- Include allowed total chains into the actual positive exterior target. -/
noncomputable def totalInclusion : TotalChain p m alpha →ₗ[ℤ] PChain p m where
  toFun c := ⟨Finsupp.mapDomain totalFaceVal c, by
    change Finsupp.mapDomain totalFaceVal c ∅ = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨s, hs⟩
    exact totalFaceVal_ne_empty s hs⟩
  map_add' c d := by
    apply Subtype.ext
    exact Finsupp.mapDomain_add
  map_smul' r c := by
    apply Subtype.ext
    change Finsupp.mapDomain totalFaceVal (r • c) =
      r • Finsupp.mapDomain totalFaceVal c
    exact Finsupp.mapDomain_smul
      (f := totalFaceVal (p := p) (m := m) (alpha := alpha)) r c

omit [NeZero p] in
theorem totalInclusion_injective :
    Function.Injective
      (totalInclusion (p := p) (m := m) (alpha := alpha)) := by
  intro c d h
  apply Finsupp.mapDomain_injective totalFaceVal_injective
  exact congrArg Subtype.val h

omit [NeZero p] in
@[simp] theorem totalInclusion_single (s : TotalFace p m alpha) (r : ℤ) :
    totalInclusion (Finsupp.single s r) =
      r • positiveSingle s.2.1 (allowedFace_nonempty s.2) := by
  apply Subtype.ext
  simp [totalInclusion, positiveSingle, totalFaceVal]

/-- The restriction of the actual exterior action to allowed total chains,
written on the canonical Finset basis with its genuine permutation sign. -/
noncomputable def totalTargetAct (a : ZMod p) :
    TotalChain p m alpha →ₗ[ℤ] TotalChain p m alpha :=
  Finsupp.linearCombination ℤ fun s ↦
    (orientation a s.2.1 : ℤ) •
      Finsupp.single (shiftTotalFace a s) 1

@[simp] theorem totalTargetAct_single (a : ZMod p)
    (s : TotalFace p m alpha) (r : ℤ) :
    totalTargetAct a (Finsupp.single s r) =
      (r * (orientation a s.2.1 : ℤ)) •
        Finsupp.single (shiftTotalFace a s) 1 := by
  rw [totalTargetAct, Finsupp.linearCombination_single]
  simp [mul_comm]

@[simp] theorem totalTargetAct_apply (a : ZMod p)
    (c : TotalChain p m alpha) (t : TotalFace p m alpha) :
    totalTargetAct a c t =
      (orientation a (shiftTotalFace (-a) t |>.2.1) : ℤ) *
        c (shiftTotalFace (-a) t) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd, mul_add]
  | single s r =>
      rw [totalTargetAct_single]
      by_cases h : t = shiftTotalFace a s
      · subst t
        have hs : shiftTotalFace (-a) (shiftTotalFace a s) = s := by
          rw [shiftTotalFace_add]
          simp
        rw [hs]
        simp [mul_comm]
      · have hne : shiftTotalFace (-a) t ≠ s := by
          intro he
          apply h
          rw [← he, shiftTotalFace_add]
          simp
        simp [h, hne]

/-- This is the key geometric certification: the signed action above is not
defined by conjugation; its inclusion is literally `PositiveTarget.map`. -/
theorem totalInclusion_targetAct (a : ZMod p) (c : TotalChain p m alpha) :
    totalInclusion (totalTargetAct a c) = targetAct a (totalInclusion c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
      rw [totalTargetAct_single]
      calc
        totalInclusion
            ((r * (orientation a s.2.1 : ℤ)) •
              Finsupp.single (shiftTotalFace a s) 1) =
            (r * (orientation a s.2.1 : ℤ)) •
              positiveSingle (shiftFinset a s.2.1)
                (shiftFinset_nonempty a (allowedFace_nonempty s.2)) := by
              rw [map_smul, totalInclusion_single]
              simp [shiftTotalFace, shiftFace]
        _ = targetAct a
            (r • positiveSingle s.2.1 (allowedFace_nonempty s.2)) := by
              rw [map_smul, targetAct_positiveSingle]
              simp [smul_smul]
        _ = targetAct a (totalInclusion (Finsupp.single s r)) := by
              rw [totalInclusion_single]

/-! ## Orientation-correct coordinates on all positive degrees -/

/-- Reverse the orbit parameter so that actual translation by `+1` acts on
coordinates by reading at `a + 1`, exactly `CyclicAlgebra.g`. -/
noncomputable def negTotalOrbitEquiv (hp : p.Prime) :
    TotalOrbit p m alpha × ZMod p ≃ TotalFace p m alpha :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.neg (ZMod p))).trans
    (totalOrbitEquiv hp)

omit [NeZero p] in
@[simp] theorem negTotalOrbitEquiv_apply (hp : p.Prime)
    (O : TotalOrbit p m alpha) (a : ZMod p) :
    negTotalOrbitEquiv hp (O, a) =
      ⟨O.1, shiftFace (-a) (orbitRep O.2)⟩ := rfl

noncomputable def totalOrbitWeight (_hp : p.Prime)
    (z : TotalOrbit p m alpha × ZMod p) : ℤˣ :=
  orientation (-z.2) (orbitRep z.1.2).1

/-- The total positive allowed chain module in genuinely transported wedge
orientations `targetAct (-a) [orbitRep O]`. -/
noncomputable def orientedTotalCoords (hp : p.Prime) :
    TotalChain p m alpha ≃ₗ[ℤ]
      CyclicAlgebra.FreeCyclic p (TotalOrbit p m alpha) := by
  let e : TotalOrbit p m alpha × ZMod p ≃ TotalFace p m alpha :=
    negTotalOrbitEquiv hp
  let w : TotalOrbit p m alpha × ZMod p → ℤˣ := totalOrbitWeight hp
  exact
    { toFun := fun c O a ↦ (↑((w (O, a))⁻¹) : ℤ) * c (e (O, a))
      invFun := fun x ↦
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (TotalFace p m alpha)).symm
          (fun s ↦ (w (e.symm s) : ℤ) * x (e.symm s).1 (e.symm s).2)
      map_add' := by intros; funext O a; simp [mul_add]
      map_smul' := by
        intro z c
        funext O a
        change (↑((w (O, a))⁻¹) : ℤ) * (z * c (e (O, a))) =
          z * ((↑((w (O, a))⁻¹) : ℤ) * c (e (O, a)))
        ring
      left_inv := by
        intro c
        apply Finsupp.ext
        intro s
        rw [Finsupp.linearEquivFunOnFinite_symm_apply]
        change (w (e.symm s) : ℤ) *
            ((↑((w (e.symm s))⁻¹) : ℤ) * c (e (e.symm s))) = c s
        rw [e.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
      right_inv := by
        intro x
        funext O a
        change (↑((w (O, a))⁻¹) : ℤ) *
            ((w (e.symm (e (O, a))) : ℤ) *
              x (e.symm (e (O, a))).1 (e.symm (e (O, a))).2) = x O a
        rw [e.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul] }

@[simp] theorem orientedTotalCoords_apply (hp : p.Prime)
    (c : TotalChain p m alpha) (O : TotalOrbit p m alpha) (a : ZMod p) :
    orientedTotalCoords hp c O a =
      (↑((orientation (-a) (orbitRep O.2).1)⁻¹) : ℤ) *
        c ⟨O.1, shiftFace (-a) (orbitRep O.2)⟩ := rfl

/-- Coefficient form of the actual restricted `targetAct 1`. -/
noncomputable def actualTotalAct :
    TotalChain p m alpha →ₗ[ℤ] TotalChain p m alpha where
  toFun c :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (TotalFace p m alpha)).symm
      (fun t ↦ (orientation 1 (shiftTotalFace (-1) t |>.2.1) : ℤ) *
        c (shiftTotalFace (-1) t))
  map_add' c d := by
    apply (Finsupp.linearEquivFunOnFinite ℤ ℤ
      (TotalFace p m alpha)).injective
    rw [(Finsupp.linearEquivFunOnFinite ℤ ℤ
        (TotalFace p m alpha)).apply_symm_apply, map_add,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (TotalFace p m alpha)).apply_symm_apply,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (TotalFace p m alpha)).apply_symm_apply]
    funext t
    simp [mul_add]
  map_smul' z c := by
    apply (Finsupp.linearEquivFunOnFinite ℤ ℤ
      (TotalFace p m alpha)).injective
    rw [(Finsupp.linearEquivFunOnFinite ℤ ℤ
        (TotalFace p m alpha)).apply_symm_apply, map_smul,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (TotalFace p m alpha)).apply_symm_apply]
    funext t
    change _ * (z * _) = z * (_ * _)
    ring

@[simp] theorem actualTotalAct_apply (c : TotalChain p m alpha)
    (t : TotalFace p m alpha) :
    actualTotalAct c t =
      (orientation 1 (shiftTotalFace (-1) t |>.2.1) : ℤ) *
        c (shiftTotalFace (-1) t) := by
  let f : TotalFace p m alpha → ℤ := fun u ↦
    (orientation 1 (shiftTotalFace (-1) u |>.2.1) : ℤ) *
      c (shiftTotalFace (-1) u)
  change ((Finsupp.linearEquivFunOnFinite ℤ ℤ
    (TotalFace p m alpha)).symm f) t = f t
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℤ ℤ
    (TotalFace p m alpha)).apply_symm_apply f) t

/-- The coordinate action is the same signed restriction whose positive
inclusion is literally `PositiveTarget.map`. -/
theorem actualTotalAct_eq_totalTargetAct :
    actualTotalAct (p := p) (m := m) (alpha := alpha) = totalTargetAct 1 := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
      apply Finsupp.ext
      intro t
      rw [actualTotalAct_apply, totalTargetAct_single]
      by_cases h : t = shiftTotalFace 1 s
      · subst t
        have hs : shiftTotalFace (-1) (shiftTotalFace 1 s) = s := by simp
        rw [hs]
        simp [mul_comm]
      · have hne : shiftTotalFace (-1) t ≠ s := by
          intro he
          apply h
          rw [← he]
          simp
        simp [h, hne]

theorem totalInclusion_actualTotalAct (c : TotalChain p m alpha) :
    totalInclusion (actualTotalAct c) = targetAct 1 (totalInclusion c) := by
  rw [actualTotalAct_eq_totalTargetAct, totalInclusion_targetAct]

/-- **Total actual-action conjugacy.**  This is the positive-degree ambient
statement used by periodic descent; no empty face occurs in either index. -/
theorem orientedTotalCoords_actualTotalAct (hp : p.Prime)
    (c : TotalChain p m alpha) :
    orientedTotalCoords hp (actualTotalAct c) =
      CyclicAlgebra.g (orientedTotalCoords hp c) := by
  funext O a
  rw [orientedTotalCoords_apply, actualTotalAct_apply,
    CyclicAlgebra.g_apply, orientedTotalCoords_apply]
  have hshift :
      shiftTotalFace (-1)
          ⟨O.1, shiftFace (-a) (orbitRep O.2)⟩ =
        ⟨O.1, shiftFace (-(a + 1)) (orbitRep O.2)⟩ := by
    rcases O with ⟨q, O⟩
    change (⟨q, shiftFace (-1) (shiftFace (-a) (orbitRep O))⟩ :
      TotalFace p m alpha) = ⟨q, shiftFace (-(a + 1)) (orbitRep O)⟩
    apply congrArg (fun s : AllowedFace p m alpha q ↦
      (⟨q, s⟩ : TotalFace p m alpha))
    rw [shiftFace_add]
    congr 1
    abel
  rw [hshift]
  have hw := TargetOrientation.targetOrientation_add (p := p) (m := m)
    1 (-(a + 1)) (orbitRep O.2).1
  have hadd : (1 : ZMod p) + -(a + 1) = -a := by abel
  rw [hadd] at hw
  change orientation (-a) (orbitRep O.2).1 =
    orientation 1 (shiftFinset (-(a + 1)) (orbitRep O.2).1) *
      orientation (-(a + 1)) (orbitRep O.2).1 at hw
  rw [hw]
  let u := orientation 1 (shiftFace (-(a + 1)) (orbitRep O.2)).1
  let v := orientation (-(a + 1)) (orbitRep O.2).1
  have huv : (u * v)⁻¹ * u = v⁻¹ := by
    calc
      (u * v)⁻¹ * u = (v⁻¹ * u⁻¹) * u := by rw [mul_inv_rev]
      _ = v⁻¹ * (u⁻¹ * u) := by rw [mul_assoc]
      _ = v⁻¹ := by simp
  have huvZ := congrArg (fun z : ℤˣ ↦ (z : ℤ)) huv
  simp only [Units.val_mul] at huvZ
  change (↑((u * v)⁻¹) : ℤ) * ((u : ℤ) * _) =
    (↑(v⁻¹) : ℤ) * _
  rw [← mul_assoc, huvZ]

/-- General geometric translation formula.  In transported coordinates,
translation by `a` reads the old coordinate at `b + a`. -/
theorem orientedTotalCoords_totalTargetAct (hp : p.Prime)
    (a : ZMod p) (c : TotalChain p m alpha)
    (O : TotalOrbit p m alpha) (b : ZMod p) :
    orientedTotalCoords hp (totalTargetAct a c) O b =
      orientedTotalCoords hp c O (b + a) := by
  rw [orientedTotalCoords_apply, totalTargetAct_apply,
    orientedTotalCoords_apply]
  have hshift :
      shiftTotalFace (-a)
          ⟨O.1, shiftFace (-b) (orbitRep O.2)⟩ =
        ⟨O.1, shiftFace (-(b + a)) (orbitRep O.2)⟩ := by
    rcases O with ⟨q, O⟩
    change (⟨q, shiftFace (-a) (shiftFace (-b) (orbitRep O))⟩ :
      TotalFace p m alpha) = ⟨q, shiftFace (-(b + a)) (orbitRep O)⟩
    apply congrArg (fun s : AllowedFace p m alpha q ↦
      (⟨q, s⟩ : TotalFace p m alpha))
    rw [shiftFace_add]
    congr 1
    abel
  rw [hshift]
  have hw := TargetOrientation.targetOrientation_add (p := p) (m := m)
    a (-(b + a)) (orbitRep O.2).1
  have hadd : a + -(b + a) = -b := by abel
  rw [hadd] at hw
  change orientation (-b) (orbitRep O.2).1 =
    orientation a (shiftFinset (-(b + a)) (orbitRep O.2).1) *
      orientation (-(b + a)) (orbitRep O.2).1 at hw
  rw [hw]
  let u := orientation a (shiftFace (-(b + a)) (orbitRep O.2)).1
  let v := orientation (-(b + a)) (orbitRep O.2).1
  have huv : (u * v)⁻¹ * u = v⁻¹ := by
    calc
      (u * v)⁻¹ * u = (v⁻¹ * u⁻¹) * u := by rw [mul_inv_rev]
      _ = v⁻¹ * (u⁻¹ * u) := by rw [mul_assoc]
      _ = v⁻¹ := by simp
  have huvZ := congrArg (fun z : ℤˣ ↦ (z : ℤ)) huv
  simp only [Units.val_mul] at huvZ
  change (↑((u * v)⁻¹) : ℤ) * ((u : ℤ) * _) =
    (↑(v⁻¹) : ℤ) * _
  rw [← mul_assoc, huvZ]

/-- The literal geometric orbit sum of all target translations. -/
noncomputable def geometricTotalNorm :
    TotalChain p m alpha →ₗ[ℤ] TotalChain p m alpha :=
  ∑ a : ZMod p, totalTargetAct a

@[simp] theorem orientedTotalCoords_geometricTotalNorm (hp : p.Prime)
    (c : TotalChain p m alpha) :
    orientedTotalCoords hp (geometricTotalNorm c) =
      CyclicAlgebra.N (orientedTotalCoords hp c) := by
  funext O b
  change orientedTotalCoords hp
      ((∑ a : ZMod p, totalTargetAct a) c) O b = _
  rw [LinearMap.sum_apply, map_sum]
  simp only [Finset.sum_apply, orientedTotalCoords_totalTargetAct,
    CyclicAlgebra.N_apply]
  exact Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ ↦ rfl)

/-! ## The actual two-periodic operators on the total positive module -/

/-- The actual geometric translation difference on all positive allowed
degrees at once. -/
noncomputable def actualTotalTau :
    TotalChain p m alpha →+ TotalChain p m alpha :=
  actualTotalAct.toAddMonoidHom - AddMonoidHom.id _

/-- The cyclic norm transported through the sign-corrected total
coordinates. -/
noncomputable def actualTotalNorm (hp : p.Prime) :
    TotalChain p m alpha →+ TotalChain p m alpha :=
  (orientedTotalCoords hp).symm.toAddEquiv.toAddMonoidHom.comp
    (CyclicAlgebra.N.comp
      (orientedTotalCoords hp).toAddEquiv.toAddMonoidHom)

@[simp] theorem orientedTotalCoords_actualTotalTau (hp : p.Prime)
    (c : TotalChain p m alpha) :
    orientedTotalCoords hp (actualTotalTau c) =
      CyclicAlgebra.D (orientedTotalCoords hp c) := by
  rw [show actualTotalTau c = actualTotalAct c - c by rfl, map_sub,
    orientedTotalCoords_actualTotalAct]
  rfl

@[simp] theorem orientedTotalCoords_actualTotalNorm (hp : p.Prime)
    (c : TotalChain p m alpha) :
    orientedTotalCoords hp (actualTotalNorm hp c) =
      CyclicAlgebra.N (orientedTotalCoords hp c) := by
  change orientedTotalCoords hp ((orientedTotalCoords hp).symm
      (CyclicAlgebra.N (orientedTotalCoords hp c))) = _
  rw [(orientedTotalCoords hp).apply_symm_apply]

/-- The transported norm is the literal sum of all geometric target
translations. -/
theorem actualTotalNorm_eq_geometricTotalNorm (hp : p.Prime) :
    actualTotalNorm (m := m) (alpha := alpha) hp =
      (geometricTotalNorm (p := p) (m := m) (alpha := alpha)).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro c
  apply (orientedTotalCoords hp).injective
  change orientedTotalCoords hp (actualTotalNorm hp c) =
    orientedTotalCoords hp (geometricTotalNorm c)
  rw [orientedTotalCoords_actualTotalNorm,
    orientedTotalCoords_geometricTotalNorm]

theorem exists_actualTotalNorm_of_actualTotalTau_eq_zero (hp : p.Prime)
    {c : TotalChain p m alpha} (hc : actualTotalTau c = 0) :
    ∃ d, actualTotalNorm hp d = c := by
  have hD : CyclicAlgebra.D (orientedTotalCoords hp c) = 0 := by
    rw [← orientedTotalCoords_actualTotalTau]
    simp [hc]
  obtain ⟨y, hy⟩ := CyclicAlgebra.exists_N_of_D_eq_zero hD
  refine ⟨(orientedTotalCoords hp).symm y, ?_⟩
  apply (orientedTotalCoords hp).injective
  rw [orientedTotalCoords_actualTotalNorm,
    (orientedTotalCoords hp).apply_symm_apply, hy]

theorem exists_actualTotalTau_of_actualTotalNorm_eq_zero (hp : p.Prime)
    {c : TotalChain p m alpha} (hc : actualTotalNorm hp c = 0) :
    ∃ d, actualTotalTau d = c := by
  have hN : CyclicAlgebra.N (orientedTotalCoords hp c) = 0 := by
    rw [← orientedTotalCoords_actualTotalNorm]
    simp [hc]
  obtain ⟨y, hy⟩ := CyclicAlgebra.exists_D_of_N_eq_zero hN
  refine ⟨(orientedTotalCoords hp).symm y, ?_⟩
  apply (orientedTotalCoords hp).injective
  rw [orientedTotalCoords_actualTotalTau,
    (orientedTotalCoords hp).apply_symm_apply, hy]

end SignedTargetOrbits

end

section

namespace ReducedLabelEquivariance

open TargetChains
open ZpTuckerScratch

variable {p n m : ℕ} [NeZero p]

noncomputable local instance : LinearOrder (LabelChainMap.TargetVertex p m) :=
  LabelChainMap.targetLinearOrder

theorem normalizedBasis_eq_labelList
    (lab : LabelChainMap.SourceVertex p n → LabelChainMap.TargetVertex p m)
    (l : List (LabelChainMap.SourceVertex p n)) :
    LabelChainMap.normalizedBasis lab l = TargetBridge.labelList lab l := by
  apply (TargetChains.toExterior ℤ (LabelChainMap.TargetVertex p m)).injective
  rw [LabelChainMap.toExterior_normalizedBasis]
  induction l with
  | nil => simp [LabelChainMap.exteriorFlag]
  | cons x xs ih =>
      rw [TargetBridge.toExterior_labelList_cons]
      simp only [LabelChainMap.exteriorFlag_cons, ih]

theorem normalizedMap_eq_labelLists
    (lab : LabelChainMap.SourceVertex p n → LabelChainMap.TargetVertex p m)
    (c : SourceFlags.Chain (LabelChainMap.SourceVertex p n)) :
    LabelChainMap.normalizedMap lab c = TargetBridge.labelLists lab c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single l z =>
      rw [show Finsupp.single l z = z • SourceFlags.basis l by
        simp [SourceFlags.basis]]
      simp only [map_smul, LabelChainMap.normalizedMap_basis,
        TargetBridge.labelLists_basis, normalizedBasis_eq_labelList]

theorem positiveLabelLists_eq_projectNormalized
    (lab : LabelChainMap.SourceVertex p n → LabelChainMap.TargetVertex p m)
    (c : SourceFlags.Chain (LabelChainMap.SourceVertex p n)) :
    PositiveTarget.labelLists lab c =
      TargetChains.projectPositive ℤ (LabelChainMap.TargetVertex p m)
        (LabelChainMap.normalizedMap lab c) := by
  apply Subtype.ext
  simp only [PositiveTarget.labelLists, LinearMap.comp_apply,
    normalizedMap_eq_labelLists]

/-- The reduced exterior labeling map is equivariant for the literal
positive target action. -/
theorem positiveLabelLists_equivariant
    (lab : LabelChainMap.SourceVertex p n → LabelChainMap.TargetVertex p m)
    (heq : IsEquivariant lab) (a : ZMod p)
    (c : SourceFlags.Chain (LabelChainMap.SourceVertex p n)) :
    PositiveTarget.labelLists lab
        (SourceFlags.mapVertices (NonzeroSignedVector.shift a) c) =
      SignedTargetOrbits.targetAct a (PositiveTarget.labelLists lab c) := by
  rw [positiveLabelLists_eq_projectNormalized,
    positiveLabelLists_eq_projectNormalized,
    LabelChainMap.normalizedMap_equivariant lab heq]
  apply Subtype.ext
  exact congrArg Subtype.val
    (TargetChains.projectPositive_map_projectPositive
      (LabelChainMap.targetShift a) (LabelChainMap.normalizedMap lab c)).symm

end ReducedLabelEquivariance

end

section

/-!
The normalized (nonempty) simplicial chain complex on the allowed target
faces.  `TargetOrbits.TotalChain` is the coefficient model used by the orbit
calculation; `PositiveAllowed` is the same module inside the exterior-algebra
positive target chains.
-/

namespace AllowedComplex

open TargetChains

noncomputable section

variable {p m alpha : ℕ} [NeZero p]

abbrev Vertex (p m : ℕ) := ZMod p × Fin m

noncomputable local instance targetOrder : LinearOrder (Vertex p m) :=
  LabelChainMap.targetLinearOrder

omit [NeZero p] in
theorem targetAllowed_iff (s : Finset (Vertex p m)) :
    TargetOrbits.Allowed alpha s ↔ AllowedFaces.IsAllowed alpha s := by
  rfl

/-! ## Basis faces and downward closure -/

/-- Increasing enumeration of a finite target face.  The `List.ofFn` form
keeps its length definitionally tied to `s.card`, which is convenient for the
exterior basis. -/
noncomputable def faceList (s : Finset (Vertex p m)) : List (Vertex p m) :=
  List.ofFn (fun i : Fin s.card ↦ s.orderEmbOfFin rfl i)

@[simp] theorem faceList_length (s : Finset (Vertex p m)) :
    (faceList s).length = s.card := by simp [faceList]

@[simp] theorem faceList_toFinset (s : Finset (Vertex p m)) :
    (faceList s).toFinset = s := by
  ext v
  simp only [faceList, List.mem_toFinset, List.mem_ofFn]
  change v ∈ Set.range (s.orderEmbOfFin rfl) ↔ v ∈ (s : Set (Vertex p m))
  rw [Finset.range_orderEmbOfFin]

/-- Positive target chains whose nonzero faces satisfy the capacity bounds. -/
noncomputable def PositiveAllowed (p m alpha : ℕ) [NeZero p] :
    Submodule ℤ (PositiveTarget.Chain ℤ (Vertex p m)) :=
  (AllowedFaces.allowedChains ℤ p m alpha).comap
    (TargetChains.positiveInclusion ℤ (Vertex p m))

theorem mem_positiveAllowed
    (c : PositiveTarget.Chain ℤ (Vertex p m)) :
    c ∈ PositiveAllowed p m alpha ↔
      ∀ s ∈ (c : TargetChains.FullChain ℤ (Vertex p m)).support,
        AllowedFaces.IsAllowed alpha s := by
  rw [PositiveAllowed, Submodule.mem_comap,
    AllowedFaces.mem_allowedChains]
  rfl

/-- The corresponding supported submodule of the full coefficient module.
The predicate includes nonemptiness, so no augmentation coordinate occurs. -/
noncomputable def NonemptyAllowed (p m alpha : ℕ) [NeZero p] :
    Submodule ℤ (TargetChains.FullChain ℤ (Vertex p m)) :=
  Finsupp.supported ℤ ℤ
    {s | s.Nonempty ∧ AllowedFaces.IsAllowed alpha s}

theorem mem_nonemptyAllowed
    (c : TargetChains.FullChain ℤ (Vertex p m)) :
    c ∈ NonemptyAllowed p m alpha ↔
      ∀ s ∈ c.support,
        s.Nonempty ∧ AllowedFaces.IsAllowed alpha s := by
  rw [NonemptyAllowed, Finsupp.mem_supported]
  constructor
  · intro h s hs
    exact h hs
  · intro h s hs
    exact h s hs

/-- Forgetting the positive-chain subtype identifies positive allowed chains
with full chains supported on nonempty allowed faces. -/
noncomputable def positiveAllowedEquivSupported :
    PositiveAllowed p m alpha ≃ₗ[ℤ] NonemptyAllowed p m alpha := by
  let f : PositiveAllowed p m alpha →ₗ[ℤ]
      TargetChains.FullChain ℤ (Vertex p m) :=
    (TargetChains.positiveInclusion ℤ (Vertex p m)).comp
      (PositiveAllowed p m alpha).subtype
  let g : PositiveAllowed p m alpha →ₗ[ℤ] NonemptyAllowed p m alpha :=
    f.codRestrict (NonemptyAllowed p m alpha) (by
      intro c
      rw [mem_nonemptyAllowed]
      intro s hs
      constructor
      · rw [Finset.nonempty_iff_ne_empty]
        intro hse
        subst s
        have hc0 : ((c.1 : PositiveTarget.Chain ℤ (Vertex p m)) :
            TargetChains.FullChain ℤ (Vertex p m)) ∅ = 0 := by
          have hker := c.1.property
          change Finsupp.lapply ∅
            ((c.1 : PositiveTarget.Chain ℤ (Vertex p m)) :
              TargetChains.FullChain ℤ (Vertex p m)) = 0 at hker
          simpa using hker
        exact (Finsupp.mem_support_iff.mp hs) hc0
      · exact (mem_positiveAllowed c.1).1 c.2 s hs)
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    have hfull :
        (g x : TargetChains.FullChain ℤ (Vertex p m)) = g y :=
      congrArg (fun z : NonemptyAllowed p m alpha ↦
        (z.1 : TargetChains.FullChain ℤ (Vertex p m))) h
    exact Subtype.ext (Subtype.ext hfull)
  · intro c
    have hc0 : (c.1 : TargetChains.FullChain ℤ (Vertex p m)) ∅ = 0 := by
      by_contra h
      have hempty : (∅ : Finset (Vertex p m)) ∈ c.1.support :=
        Finsupp.mem_support_iff.mpr h
      exact ((mem_nonemptyAllowed c.1).1 c.2 ∅ hempty).1.ne_empty rfl
    let pc : PositiveTarget.Chain ℤ (Vertex p m) :=
      ⟨c.1, by
        change Finsupp.lapply ∅
          (c.1 : TargetChains.FullChain ℤ (Vertex p m)) = 0
        simpa using hc0⟩
    have hpa : pc ∈ PositiveAllowed p m alpha := by
      rw [mem_positiveAllowed]
      intro s hs
      exact ((mem_nonemptyAllowed c.1).1 c.2 s hs).2
    refine ⟨⟨pc, hpa⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- The two files' definitionally equivalent allowed-face predicates induce
an equivalence of their nonempty face subtypes. -/
noncomputable def positivePredicateEquiv :
    TargetOrbits.PositiveAllowedFinset p m alpha ≃
      {s : Finset (Vertex p m) //
        s.Nonempty ∧ AllowedFaces.IsAllowed alpha s} where
  toFun s := ⟨s.1, s.2.1, (targetAllowed_iff s.1).1 s.2.2⟩
  invFun s := ⟨s.1, s.2.1, (targetAllowed_iff s.1).2 s.2.2⟩
  left_inv _s := Subtype.ext rfl
  right_inv _s := Subtype.ext rfl

/-- The orbit-indexed total face basis, with the duplicate target predicate
replaced by `AllowedFaces.IsAllowed`. -/
noncomputable def totalFaceEquivNonemptyAllowed :
    TargetOrbits.TotalFace p m alpha ≃
      {s : Finset (Vertex p m) //
        s.Nonempty ∧ AllowedFaces.IsAllowed alpha s} :=
  (TargetOrbits.totalFaceEquivPositive p m alpha).trans
    (positivePredicateEquiv (p := p) (m := m) (alpha := alpha))

/-- Canonical coefficient equivalence between orbit/descent total chains and
the positive allowed submodule of the normalized target complex. -/
noncomputable def totalChainEquivPositiveAllowed :
    TargetOrbits.TotalChain p m alpha ≃ₗ[ℤ] PositiveAllowed p m alpha :=
  (Finsupp.lcongr (totalFaceEquivNonemptyAllowed (p := p) (m := m)
      (alpha := alpha)) (LinearEquiv.refl ℤ ℤ)).trans
    ((Finsupp.supportedEquivFinsupp
      {s : Finset (Vertex p m) |
        s.Nonempty ∧ AllowedFaces.IsAllowed alpha s}).symm.trans
      (positiveAllowedEquivSupported (p := p) (m := m)
        (alpha := alpha)).symm)

end

end AllowedComplex

end

section

/-!
The algebraic downward step in the periodic-resolution proof.  All degrees
may live in one ambient chain module; homogeneity is needed only to establish
that the chosen top chain is zero.
-/

namespace PeriodicDescent

variable {A : Type*} [AddCommGroup A]

structure Datum (A : Type*) [AddCommGroup A] where
  boundary : A →+ A
  tau : A →+ A
  normOp : A →+ A
  boundary_sq : ∀ x, boundary (boundary x) = 0
  boundary_tau : ∀ x, boundary (tau x) = tau (boundary x)
  boundary_norm : ∀ x, boundary (normOp x) = normOp (boundary x)
  ker_tau : ∀ {x}, tau x = 0 → ∃ y, normOp y = x
  ker_norm : ∀ {x}, normOp x = 0 → ∃ y, tau y = x

namespace Datum

variable (P : Datum A)

def op (i : ℕ) : A →+ A := if Odd i then P.tau else P.normOp

@[simp] theorem op_zero : P.op 0 = P.normOp := by simp [op]

theorem boundary_op (i : ℕ) (x : A) :
    P.boundary (P.op i x) = P.op i (P.boundary x) := by
  by_cases hi : Odd i
  · simp [op, hi, P.boundary_tau]
  · simp [op, hi, P.boundary_norm]

theorem exact_op_succ (i : ℕ) {x : A} (hx : P.op (i + 1) x = 0) :
    ∃ y, P.op i y = x := by
  rcases Nat.even_or_odd i with hi | hi
  · have hni : ¬ Odd i := Nat.not_odd_iff_even.mpr hi
    have his : Odd (i + 1) := hi.add_one
    simpa [op, hni] using P.ker_tau (by simpa [op, his] using hx)
  · have his : ¬ Odd (i + 1) := Nat.not_odd_iff_even.mpr hi.add_one
    simpa [op, hi] using P.ker_norm (by simpa [op, his] using hx)

/-- Starting from a decomposition in degree `i`, descend to degree zero.
The `next` argument is the degree-`i+1` correction and `same` is the
degree-`i` correction.
-/
theorem descend_from
    (y : ℕ → A)
    (hrel : ∀ i, P.boundary (y (i + 1)) = P.op (i + 1) (y i)) :
    ∀ (i : ℕ) (next same : A),
      y i = P.boundary next + P.op i same →
      ∃ z₁ z₀ : A, y 0 = P.boundary z₁ + P.normOp z₀ := by
  intro i
  induction i with
  | zero =>
      intro next same h
      exact ⟨next, same, by simpa using h⟩
  | succ i ih =>
      intro next same h
      have hk : P.op (i + 1) (y i - P.boundary same) = 0 := by
        rw [map_sub, ← hrel i]
        have hb := congrArg P.boundary h
        simp only [map_add, P.boundary_op, P.boundary_sq, zero_add] at hb
        exact sub_eq_zero.mpr hb
      obtain ⟨previous, hp⟩ := P.exact_op_succ i hk
      apply ih same previous
      rw [hp]
      abel

/-- If a resolution chain has zero top component, its bottom component is a
boundary plus a norm. -/
theorem bottom_decomposition
    (y : ℕ → A)
    (hrel : ∀ i, P.boundary (y (i + 1)) = P.op (i + 1) (y i))
    (Q : ℕ) (htop : y Q = 0) :
    ∃ z₁ z₀ : A, y 0 = P.boundary z₁ + P.normOp z₀ := by
  apply P.descend_from y hrel Q 0 0
  simp [htop]

end Datum
end PeriodicDescent

end

section

open scoped BigOperators

namespace CyclicAlgebra

variable {p : ℕ} {ι : Type*}

/-! ## The two exactness identities -/

/-- The canonical partial-sum primitive on each cyclic orbit.  At coordinate
`a`, it is the sum of the coordinates strictly before `a` in the standard
representative interval `[0,p)`.
-/
def cyclicPrimitive [NeZero p] (x : FreeCyclic p ι) : FreeCyclic p ι :=
  fun i a => ∑ k ∈ Finset.range a.val, x i (k : ZMod p)

/-- The partial-sum primitive differentiates to `x` whenever the cyclic
coordinate sum of `x` is zero.  The wraparound coordinate is exactly where
the hypothesis `N x = 0` is used.
-/
theorem D_cyclicPrimitive_of_N_eq_zero [NeZero p]
    {x : FreeCyclic p ι} (hx : N x = 0) : D (cyclicPrimitive x) = x := by
  by_cases hp1 : p = 1
  · let : Unique (ZMod p) := hp1 ▸ inferInstance
    have hx0 : x = 0 := by
      funext i a
      have h := congrFun (congrFun hx i) (0 : ZMod p)
      have hsum : (∑ b : ZMod p, x i b) = 0 := by
        simpa only [N_apply, Pi.zero_apply] using h
      calc
        x i a = ∑ b : ZMod p, x i b := by
          simp only [Fintype.sum_unique]
          congr 1
          exact Subsingleton.elim _ _
        _ = 0 := hsum
    rw [hx0]
    funext i a
    simp [D_apply, cyclicPrimitive]
  · have hp : 1 < p :=
      (Nat.one_lt_iff_ne_zero_and_ne_one).2 ⟨NeZero.ne p, hp1⟩
    let : Fact (1 < p) := ⟨hp⟩
    funext i a
    rw [D_apply]
    change (∑ k ∈ Finset.range (a + 1).val, x i (k : ZMod p)) -
      (∑ k ∈ Finset.range a.val, x i (k : ZMod p)) = x i a
    have hsum_univ : (∑ b : ZMod p, x i b) = 0 := by
      have h := congrFun (congrFun hx i) 0
      simpa [N_apply] using h
    have hsum_range : (∑ k ∈ Finset.range p, x i (k : ZMod p)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hconvert :
          (∑ k : Fin p, x i (k.val : ZMod p)) = ∑ b : ZMod p, x i b := by
        apply Fintype.sum_equiv (ZMod.finEquiv p)
        intro k
        congr 2
        have hv : (ZMod.finEquiv p k).val = k.val := by
          cases p with
          | zero => exact (NeZero.ne 0 rfl).elim
          | succ p => rfl
        exact (congrArg (fun n : ℕ => (n : ZMod p)) hv.symm).trans
          (ZMod.natCast_zmod_val (ZMod.finEquiv p k))
      exact hconvert.trans hsum_univ
    by_cases ha : a.val + 1 < p
    · have hval : (a + 1).val = a.val + 1 := by
        have hlt : a.val + (1 : ZMod p).val < p := by
          simpa [ZMod.val_one p] using ha
        simpa [ZMod.val_one p] using ZMod.val_add_of_lt hlt
      rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val,
        add_sub_cancel_left]
    · have hap : a.val + 1 = p := by
        have hva := a.val_lt
        omega
      have hval : (a + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one p, hap, Nat.mod_self]
      have hsum_last :
          (∑ k ∈ Finset.range a.val, x i (k : ZMod p)) + x i a = 0 := by
        rw [← ZMod.natCast_zmod_val a]
        simpa [← hap, Finset.sum_range_succ] using hsum_range
      rw [hval]
      simp only [Finset.sum_range_zero, zero_sub]
      omega

/-- Explicit range witness for the kernel of `N`. -/
theorem exists_cyclicPrimitive_of_N_eq_zero [NeZero p]
    {x : FreeCyclic p ι} (hx : N x = 0) :
    ∃ y, D y = x :=
  ⟨cyclicPrimitive x, D_cyclicPrimitive_of_N_eq_zero hx⟩

/-! ## Augmentation -/

/-- Cyclic differences have augmentation zero. -/
@[simp] theorem augmentation_D [NeZero p] [Fintype ι] (x : FreeCyclic p ι) :
    augmentation (D x) = 0 := by
  simp only [augmentation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, D_apply]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ a : ZMod p, x i (a + 1)) = ∑ a : ZMod p, x i a := by
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  rw [hshift, sub_self]

end CyclicAlgebra

end

section

namespace AllowedDescent

open TargetChains

noncomputable section

variable {p m alpha : ℕ} [NeZero p]

abbrev Vertex := ZMod p × Fin m
abbrev Total := TargetOrbits.TotalChain p m alpha
abbrev PA := AllowedComplex.PositiveAllowed p m alpha

noncomputable local instance targetOrder : LinearOrder (Vertex (p := p) (m := m)) :=
  LabelChainMap.targetLinearOrder

omit [NeZero p] in
theorem single_empty_mem_allowed (r : ℤ) :
    Finsupp.single (∅ : Finset (Vertex (p := p) (m := m))) r ∈
      AllowedFaces.allowedChains ℤ p m alpha := by
  rw [AllowedFaces.mem_allowedChains]
  intro s hs
  by_cases h : s = ∅
  · subst s
    exact AllowedFaces.isAllowed_empty p m alpha
  · exact ((Finsupp.mem_support_iff.mp hs) (by simp [h])).elim

noncomputable def positiveBoundary : PA (p := p) (m := m) (alpha := alpha) →ₗ[ℤ]
    PA (p := p) (m := m) (alpha := alpha) :=
  (PositiveTarget.boundary ℤ (Vertex (p := p) (m := m))).domRestrict
      (AllowedComplex.PositiveAllowed p m alpha) |>.codRestrict
    (AllowedComplex.PositiveAllowed p m alpha) (by
      intro c
      change TargetChains.positiveInclusion ℤ (Vertex (p := p) (m := m))
          (PositiveTarget.boundary ℤ (Vertex (p := p) (m := m)) c.1) ∈
        AllowedFaces.allowedChains ℤ p m alpha
      change TargetChains.positiveInclusion ℤ (Vertex (p := p) (m := m))
          (TargetChains.projectPositive ℤ (Vertex (p := p) (m := m))
            (TargetChains.boundary ℤ (Vertex (p := p) (m := m))
              (TargetChains.positiveInclusion ℤ (Vertex (p := p) (m := m)) c.1))) ∈ _
      rw [TargetChains.positiveInclusion_projectPositive]
      apply Submodule.sub_mem
      · exact PositiveAllowed.boundary_mem_allowed c.2
      · exact single_empty_mem_allowed _)

noncomputable def totalBoundary : Total (p := p) (m := m) (alpha := alpha) →ₗ[ℤ]
    Total (p := p) (m := m) (alpha := alpha) :=
  (AllowedComplex.totalChainEquivPositiveAllowed (p := p) (m := m)
      (alpha := alpha)).symm.toLinearMap.comp
    ((positiveBoundary (p := p) (m := m) (alpha := alpha)).comp
      (AllowedComplex.totalChainEquivPositiveAllowed (p := p) (m := m)
        (alpha := alpha)).toLinearMap)

theorem equiv_coe_eq_totalInclusion
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    (AllowedComplex.totalChainEquivPositiveAllowed c).1 =
      SignedTargetOrbits.totalInclusion c := by
  apply Subtype.ext
  let P := AllowedComplex.positiveAllowedEquivSupported
    (p := p) (m := m) (alpha := alpha)
  let S := Finsupp.supportedEquivFinsupp
    (R := ℤ) (M := ℤ)
    {s : Finset (Vertex (p := p) (m := m)) |
      s.Nonempty ∧ AllowedFaces.IsAllowed alpha s}
  let L := Finsupp.lcongr
    (AllowedComplex.totalFaceEquivNonemptyAllowed
      (p := p) (m := m) (alpha := alpha))
    (LinearEquiv.refl ℤ ℤ)
  have hc : P (AllowedComplex.totalChainEquivPositiveAllowed c) =
      S.symm (L c) := by
    change P (P.symm (S.symm (L c))) = S.symm (L c)
    exact P.apply_symm_apply _
  change
    ((P (AllowedComplex.totalChainEquivPositiveAllowed c)).1 :
        TargetChains.FullChain ℤ (Vertex (p := p) (m := m))) =
      (SignedTargetOrbits.totalInclusion c).1
  rw [hc]
  ext t
  change (S.symm (L c)).1 t =
    Finsupp.mapDomain SignedTargetOrbits.totalFaceVal c t
  by_cases h : t.Nonempty ∧ AllowedFaces.IsAllowed alpha t
  · let st : {s : Finset (Vertex (p := p) (m := m)) //
        s.Nonempty ∧ AllowedFaces.IsAllowed alpha s} := ⟨t, h⟩
    let s : TargetOrbits.TotalFace p m alpha :=
      (AllowedComplex.totalFaceEquivNonemptyAllowed
        (p := p) (m := m) (alpha := alpha)).symm st
    have hs : SignedTargetOrbits.totalFaceVal s = t := by
      change s.2.1 = t
      exact congrArg Subtype.val
        ((AllowedComplex.totalFaceEquivNonemptyAllowed
          (p := p) (m := m) (alpha := alpha)).apply_symm_apply st)
    rw [← hs, Finsupp.mapDomain_apply
      SignedTargetOrbits.totalFaceVal_injective]
    have hsallowed :
        (SignedTargetOrbits.totalFaceVal s).Nonempty ∧
          AllowedFaces.IsAllowed alpha
            (SignedTargetOrbits.totalFaceVal s) :=
      ⟨TargetOrbits.allowedFace_nonempty s.2,
        (AllowedComplex.targetAllowed_iff s.2.1).1 s.2.2.2⟩
    let u : TargetOrbits.PositiveAllowedFinset p m alpha :=
      ⟨t, h.1, (AllowedComplex.targetAllowed_iff t).2 h.2⟩
    have hu : SignedTargetOrbits.totalFaceVal
        ((TargetOrbits.totalFaceEquivPositive p m alpha).symm u) = t := by
      exact congrArg Subtype.val
        ((TargetOrbits.totalFaceEquivPositive p m alpha).apply_symm_apply u)
    simp [S, L, s, st, u, hu, h,
      AllowedComplex.totalFaceEquivNonemptyAllowed,
      AllowedComplex.positivePredicateEquiv]
  · have ht : t ∉ Set.range
        (SignedTargetOrbits.totalFaceVal
          (p := p) (m := m) (alpha := alpha)) := by
      rintro ⟨s, rfl⟩
      apply h
      exact ⟨TargetOrbits.allowedFace_nonempty s.2,
        (AllowedComplex.targetAllowed_iff s.2.1).1 s.2.2.2⟩
    rw [Finsupp.mapDomain_of_notMem_range c t ht]
    simp [S, L, h]

theorem totalInclusion_boundary
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    SignedTargetOrbits.totalInclusion (totalBoundary c) =
      PositiveTarget.boundary ℤ (Vertex (p := p) (m := m))
        (SignedTargetOrbits.totalInclusion c) := by
  rw [← equiv_coe_eq_totalInclusion (c := totalBoundary c),
    ← equiv_coe_eq_totalInclusion (c := c)]
  change (AllowedComplex.totalChainEquivPositiveAllowed
    ((AllowedComplex.totalChainEquivPositiveAllowed).symm
      (positiveBoundary (AllowedComplex.totalChainEquivPositiveAllowed c)))).1 =
        PositiveTarget.boundary ℤ (Vertex (p := p) (m := m))
          (AllowedComplex.totalChainEquivPositiveAllowed c).1
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem totalBoundary_sq (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (totalBoundary c) = 0 := by
  apply SignedTargetOrbits.totalInclusion_injective
  rw [totalInclusion_boundary, totalInclusion_boundary,
    PositiveTarget.boundary_boundary]
  simp

theorem totalBoundary_targetAct (a : ZMod p)
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (SignedTargetOrbits.totalTargetAct a c) =
      SignedTargetOrbits.totalTargetAct a (totalBoundary c) := by
  apply SignedTargetOrbits.totalInclusion_injective
  rw [totalInclusion_boundary,
    SignedTargetOrbits.totalInclusion_targetAct,
    SignedTargetOrbits.totalInclusion_targetAct,
    totalInclusion_boundary]
  exact (PositiveTarget.map_boundary
    (LabelChainMap.targetShift (m := m) a)
    (SignedTargetOrbits.totalInclusion c)).symm

theorem totalBoundary_actualTotalAct
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (SignedTargetOrbits.actualTotalAct c) =
      SignedTargetOrbits.actualTotalAct (totalBoundary c) := by
  rw [SignedTargetOrbits.actualTotalAct_eq_totalTargetAct]
  exact totalBoundary_targetAct 1 c

theorem totalBoundary_actualTotalTau
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (SignedTargetOrbits.actualTotalTau c) =
      SignedTargetOrbits.actualTotalTau (totalBoundary c) := by
  change totalBoundary (SignedTargetOrbits.actualTotalAct c - c) =
    SignedTargetOrbits.actualTotalAct (totalBoundary c) - totalBoundary c
  rw [map_sub, totalBoundary_actualTotalAct]

theorem totalBoundary_geometricTotalNorm
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (SignedTargetOrbits.geometricTotalNorm c) =
      SignedTargetOrbits.geometricTotalNorm (totalBoundary c) := by
  simp only [SignedTargetOrbits.geometricTotalNorm,
    LinearMap.sum_apply, map_sum, totalBoundary_targetAct]

theorem totalBoundary_actualTotalNorm (hp : p.Prime)
    (c : Total (p := p) (m := m) (alpha := alpha)) :
    totalBoundary (SignedTargetOrbits.actualTotalNorm hp c) =
      SignedTargetOrbits.actualTotalNorm hp (totalBoundary c) := by
  rw [SignedTargetOrbits.actualTotalNorm_eq_geometricTotalNorm hp]
  exact totalBoundary_geometricTotalNorm c

noncomputable def datum (hp : p.Prime) :
    PeriodicDescent.Datum (Total (p := p) (m := m) (alpha := alpha)) where
  boundary := totalBoundary.toAddMonoidHom
  tau := SignedTargetOrbits.actualTotalTau
  normOp := SignedTargetOrbits.actualTotalNorm hp
  boundary_sq := totalBoundary_sq
  boundary_tau := totalBoundary_actualTotalTau
  boundary_norm := totalBoundary_actualTotalNorm hp
  ker_tau := SignedTargetOrbits.exists_actualTotalNorm_of_actualTotalTau_eq_zero hp
  ker_norm := SignedTargetOrbits.exists_actualTotalTau_of_actualTotalNorm_eq_zero hp

end

end AllowedDescent

end

section

open scoped BigOperators

namespace Erdos780Core

open ZpTuckerScratch

noncomputable section

variable {p n m alpha : ℕ}

abbrev Vertex (p m : ℕ) := ZMod p × Fin m
abbrev Total (p m alpha : ℕ) := TargetOrbits.TotalChain p m alpha

noncomputable local instance targetOrder [NeZero p] : LinearOrder (Vertex p m) :=
  LabelChainMap.targetLinearOrder

theorem map_apply_empty
    {V W : Type*} [Fintype W]
    [LinearOrder V] [LinearOrder W]
    (f : V → W) (hf : Function.Injective f)
    (c : TargetChains.FullChain ℤ V) :
    TargetChains.map f c ∅ = c ∅ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single s z =>
      by_cases hs : s = ∅
      · subst s
        rw [TargetChains.map_single_empty]
        simp
      · rw [show Finsupp.single s z = z • Finsupp.single s (1 : ℤ) by simp,
          map_smul, TargetChains.map_single_of_injOn f s hf.injOn]
        simp [hs]

theorem augmentation_map
    {V W : Type*} [Fintype W]
    [LinearOrder V] [LinearOrder W]
    (f : V → W) (hf : Function.Injective f)
    (c : PositiveTarget.Chain ℤ V) :
    PositiveTarget.augmentation ℤ W (PositiveTarget.map f c) =
      PositiveTarget.augmentation ℤ V c := by
  change TargetChains.boundary ℤ W
      (TargetChains.positiveInclusion ℤ W
        (TargetChains.projectPositive ℤ W
          (TargetChains.map f
            (TargetChains.positiveInclusion ℤ V c)))) ∅ =
    TargetChains.boundary ℤ V
      (TargetChains.positiveInclusion ℤ V c) ∅
  rw [TargetChains.boundary_projectPositive, ← TargetChains.map_boundary]
  exact map_apply_empty f hf _

theorem augmentation_targetAct [NeZero p] (a : ZMod p)
    (c : PositiveTarget.Chain ℤ (Vertex p m)) :
    PositiveTarget.augmentation ℤ (Vertex p m)
        (SignedTargetOrbits.targetAct a c) =
      PositiveTarget.augmentation ℤ (Vertex p m) c :=
  augmentation_map (LabelChainMap.targetShift a)
    (SignedTargetOrbits.targetShift_injective a) c

noncomputable def liftSphere [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (i : ℕ) (hi : i < n) : Total p m alpha :=
  (AllowedComplex.totalChainEquivPositiveAllowed
    (p := p) (m := m) (alpha := alpha)).symm
      ⟨PositiveTarget.labelLists lab (SignedSphere.y p n i), by
        exact PositiveAllowed.labelLists_mem_allowedPositive_of_supported
          hp lab hadm ((SignedSphere.y_supported_exact hi).mono (by
            intro l hl
            refine ⟨hl.1, ?_⟩
            intro hnil
            subst l
            simp [SignedSphere.ExactStrictFlag] at hl))⟩

theorem totalInclusion_liftSphere [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (i : ℕ) (hi : i < n) :
    SignedTargetOrbits.totalInclusion
        (liftSphere hp lab hadm i hi) =
      PositiveTarget.labelLists lab (SignedSphere.y p n i) := by
  rw [← AllowedDescent.equiv_coe_eq_totalInclusion]
  simp [liftSphere]

theorem totalInclusion_tau_liftSphere [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (heq : IsEquivariant lab)
    (hadm : IsAlphaAdmissible alpha lab)
    (i : ℕ) (hi : i < n) :
    SignedTargetOrbits.totalInclusion
        (SignedTargetOrbits.actualTotalTau (liftSphere hp lab hadm i hi)) =
      PositiveTarget.labelLists lab
        (SignedSphere.tau (SignedSphere.y p n i)) := by
  change SignedTargetOrbits.totalInclusion
      (SignedTargetOrbits.actualTotalAct (liftSphere hp lab hadm i hi) -
        liftSphere hp lab hadm i hi) = _
  rw [map_sub, SignedTargetOrbits.totalInclusion_actualTotalAct,
    totalInclusion_liftSphere]
  rw [SignedSphere.tau]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  exact congrArg (fun z => z - PositiveTarget.labelLists lab
      (SignedSphere.y p n i))
    (ReducedLabelEquivariance.positiveLabelLists_equivariant
      lab heq 1 (SignedSphere.y p n i)).symm

theorem totalInclusion_norm_liftSphere [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (heq : IsEquivariant lab)
    (hadm : IsAlphaAdmissible alpha lab)
    (i : ℕ) (hi : i < n) :
    SignedTargetOrbits.totalInclusion
        (SignedTargetOrbits.actualTotalNorm hp (liftSphere hp lab hadm i hi)) =
      PositiveTarget.labelLists lab
        (SignedSphere.norm (SignedSphere.y p n i)) := by
  rw [SignedTargetOrbits.actualTotalNorm_eq_geometricTotalNorm hp]
  change SignedTargetOrbits.totalInclusion
      (SignedTargetOrbits.geometricTotalNorm (liftSphere hp lab hadm i hi)) = _
  simp only [SignedTargetOrbits.geometricTotalNorm, SignedSphere.norm,
    LinearMap.sum_apply]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [SignedTargetOrbits.totalInclusion_targetAct,
    totalInclusion_liftSphere]
  exact (ReducedLabelEquivariance.positiveLabelLists_equivariant
    lab heq a (SignedSphere.y p n i)).symm

theorem boundary_liftSphere_succ [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (heq : IsEquivariant lab)
    (hadm : IsAlphaAdmissible alpha lab)
    (i : ℕ) (hi : i + 1 < n) :
    AllowedDescent.totalBoundary (liftSphere hp lab hadm (i + 1) hi) =
      (AllowedDescent.datum hp).op (i + 1)
        (liftSphere hp lab hadm i (by omega)) := by
  apply SignedTargetOrbits.totalInclusion_injective
  rw [AllowedDescent.totalInclusion_boundary,
    totalInclusion_liftSphere,
    PositiveTarget.labelLists_boundary,
    SignedSphere.boundary_y_succ hi]
  by_cases hodd : Odd (i + 1)
  · rw [PeriodicDescent.Datum.op, if_pos hodd,
      SignedSphere.periodicOp, if_pos (Nat.odd_iff.mp hodd)]
    exact (totalInclusion_tau_liftSphere hp lab heq hadm i (by omega)).symm
  · rw [PeriodicDescent.Datum.op, if_neg hodd,
      SignedSphere.periodicOp, if_neg (by
        intro hmod
        exact hodd (Nat.odd_iff.mpr hmod))]
    exact (totalInclusion_norm_liftSphere hp lab heq hadm i (by omega)).symm

theorem liftSphere_top_eq_zero [NeZero p]
    (hp : p.Prime) (halpha : alpha ≤ m)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (hQn : alpha + (m - alpha) * (p - 1) < n) :
    liftSphere hp lab hadm
        (alpha + (m - alpha) * (p - 1)) hQn = 0 := by
  apply SignedTargetOrbits.totalInclusion_injective
  rw [totalInclusion_liftSphere]
  let Q := alpha + (m - alpha) * (p - 1)
  have hm := PositiveAllowed.labelLists_mem_allowedPositiveDegree_of_supported_exact
    hp lab hadm (SignedSphere.y_supported_exact hQn)
  change TargetChains.positiveInclusion ℤ (Vertex p m)
      (PositiveTarget.labelLists lab (SignedSphere.y p n Q)) ∈
    AllowedFaces.allowedDegreeChains ℤ p m alpha ((Q + 1) - 1) at hm
  have hdeg : (Q + 1) - 1 = Q := by omega
  rw [hdeg, AllowedFaces.allowedDegreeChains_Q_eq_bot halpha] at hm
  have hz : TargetChains.positiveInclusion ℤ (Vertex p m)
      (PositiveTarget.labelLists lab (SignedSphere.y p n Q)) = 0 :=
    (Submodule.mem_bot ℤ).mp hm
  apply Subtype.ext
  exact hz

noncomputable def resolutionSequence [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (hQn : alpha + (m - alpha) * (p - 1) < n) :
    ℕ → Total p m alpha := fun i =>
  if hi : i ≤ alpha + (m - alpha) * (p - 1) then
    liftSphere hp lab hadm i (hi.trans_lt hQn)
  else 0

theorem resolutionSequence_rel [NeZero p]
    (hp : p.Prime) (halpha : alpha ≤ m)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (heq : IsEquivariant lab)
    (hadm : IsAlphaAdmissible alpha lab)
    (hQn : alpha + (m - alpha) * (p - 1) < n) (i : ℕ) :
    (AllowedDescent.datum hp).boundary
        (resolutionSequence hp lab hadm hQn (i + 1)) =
      (AllowedDescent.datum hp).op (i + 1)
        (resolutionSequence hp lab hadm hQn i) := by
  let Q := alpha + (m - alpha) * (p - 1)
  by_cases hs : i + 1 ≤ Q
  · have hi : i ≤ Q := by omega
    have hsucc : resolutionSequence hp lab hadm hQn (i + 1) =
        liftSphere hp lab hadm (i + 1) (hs.trans_lt hQn) := by
      rw [resolutionSequence, dif_pos hs]
    have hcur : resolutionSequence hp lab hadm hQn i =
        liftSphere hp lab hadm i (hi.trans_lt hQn) := by
      rw [resolutionSequence, dif_pos hi]
    rw [hsucc, hcur]
    exact boundary_liftSphere_succ hp lab heq hadm i
      ((show i + 1 ≤ Q from hs).trans_lt hQn)
  · have hsucc : resolutionSequence hp lab hadm hQn (i + 1) = 0 := by
      rw [resolutionSequence, dif_neg hs]
    rw [hsucc, map_zero]
    by_cases hi : i ≤ Q
    · have hiQ : i = Q := by omega
      subst i
      rw [show resolutionSequence hp lab hadm hQn Q =
          liftSphere hp lab hadm Q hQn by
            rw [resolutionSequence, dif_pos (le_refl Q)]]
      rw [liftSphere_top_eq_zero hp halpha lab hadm hQn, map_zero]
    · rw [show resolutionSequence hp lab hadm hQn i = 0 by
          rw [resolutionSequence, dif_neg hi], map_zero]

theorem resolutionSequence_top [NeZero p]
    (hp : p.Prime) (halpha : alpha ≤ m)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (hQn : alpha + (m - alpha) * (p - 1) < n) :
    resolutionSequence hp lab hadm hQn
        (alpha + (m - alpha) * (p - 1)) = 0 := by
  rw [show resolutionSequence hp lab hadm hQn
      (alpha + (m - alpha) * (p - 1)) =
      liftSphere hp lab hadm
        (alpha + (m - alpha) * (p - 1)) hQn by
    rw [resolutionSequence, dif_pos (le_refl _)]]
  exact liftSphere_top_eq_zero hp halpha lab hadm hQn

theorem augmentation_liftSphere_zero [NeZero p]
    (hp : p.Prime)
    (lab : NonzeroSignedVector p n → Vertex p m)
    (hadm : IsAlphaAdmissible alpha lab)
    (hn : 0 < n) :
    PositiveTarget.augmentation ℤ (Vertex p m)
        (SignedTargetOrbits.totalInclusion
          (liftSphere hp lab hadm 0 hn)) = 1 := by
  rw [totalInclusion_liftSphere, SignedSphere.y_zero hn]
  let x : NonzeroSignedVector p n := SignedSphere.unit ⟨0, hn⟩ 0
  change PositiveTarget.augmentation ℤ (Vertex p m)
      (PositiveTarget.labelLists lab (SourceFlags.basis [x])) = 1
  change TargetChains.boundary ℤ (Vertex p m)
      (TargetChains.positiveInclusion ℤ (Vertex p m)
        (PositiveTarget.labelLists lab (SourceFlags.basis [x]))) ∅ = 1
  rw [PositiveTarget.positiveInclusion_labelLists_basis_of_nonempty
    lab [x] (by simp)]
  rw [TargetBridge.boundary_labelList]
  simp [SourceFlags.boundaryBasis, PositiveTarget.labelList_nil_eq_single_empty]

theorem augmentation_totalNorm [NeZero p] (hp : p.Prime)
    (c : Total p m alpha) :
    PositiveTarget.augmentation ℤ (Vertex p m)
        (SignedTargetOrbits.totalInclusion
          (SignedTargetOrbits.actualTotalNorm hp c)) =
      (p : ℤ) * PositiveTarget.augmentation ℤ (Vertex p m)
        (SignedTargetOrbits.totalInclusion c) := by
  rw [SignedTargetOrbits.actualTotalNorm_eq_geometricTotalNorm hp]
  change PositiveTarget.augmentation ℤ (Vertex p m)
      (SignedTargetOrbits.totalInclusion
        (SignedTargetOrbits.geometricTotalNorm c)) = _
  change PositiveTarget.augmentation ℤ (Vertex p m)
      (SignedTargetOrbits.totalInclusion
        ((∑ a : ZMod p, SignedTargetOrbits.totalTargetAct a) c)) = _
  rw [LinearMap.sum_apply, map_sum, map_sum]
  simp_rw [SignedTargetOrbits.totalInclusion_targetAct,
    augmentation_targetAct]
  simp

theorem zpTucker_alpha
    {p n m alpha : ℕ} (hp : p.Prime) (halpha : alpha ≤ m)
    (lab : NonzeroSignedVector p n → ZMod p × Fin m)
    (heq : IsEquivariant lab)
    (hadm : IsAlphaAdmissible alpha lab) :
    n ≤ alpha + (m - alpha) * (p - 1) := by
  by_contra hle
  have hQn : alpha + (m - alpha) * (p - 1) < n := by omega
  let : NeZero p := ⟨hp.ne_zero⟩
  let seq := resolutionSequence hp lab hadm hQn
  obtain ⟨z₁, z₀, hdecomp⟩ :=
    (AllowedDescent.datum hp).bottom_decomposition seq
      (resolutionSequence_rel hp halpha lab heq hadm hQn)
      (alpha + (m - alpha) * (p - 1))
      (resolutionSequence_top hp halpha lab hadm hQn)
  have haug0 : PositiveTarget.augmentation ℤ (Vertex p m)
      (SignedTargetOrbits.totalInclusion (seq 0)) = 1 := by
    change PositiveTarget.augmentation ℤ (Vertex p m)
      (SignedTargetOrbits.totalInclusion
        (resolutionSequence hp lab hadm hQn 0)) = 1
    rw [show resolutionSequence hp lab hadm hQn 0 =
        liftSphere hp lab hadm 0 (by omega) by
      simp [resolutionSequence]]
    exact augmentation_liftSphere_zero hp lab hadm (by omega)
  have h : (1 : ℤ) = (p : ℤ) *
      PositiveTarget.augmentation ℤ (Vertex p m)
        (SignedTargetOrbits.totalInclusion z₀) := by
    change seq 0 = AllowedDescent.totalBoundary z₁ +
      SignedTargetOrbits.actualTotalNorm hp z₀ at hdecomp
    rw [← haug0, hdecomp, map_add, map_add,
      AllowedDescent.totalInclusion_boundary,
      PositiveTarget.augmentation_boundary,
      zero_add, augmentation_totalNorm hp]
  have hdivZ : (p : ℤ) ∣ 1 := ⟨_, h⟩
  have hdivN : p ∣ 1 := by exact_mod_cast hdivZ
  have hp2 : 2 ≤ p := hp.two_le
  have hple := Nat.le_of_dvd (by decide : 0 < 1) hdivN
  omega

end

end Erdos780Core

end

section

/-- A vertex contains at most one point from each fiber of the partition. -/
def Transversal {n q : ℕ} (f : Fin n → Fin q) (k : ℕ) :=
  {A : Finset (Fin n) // A.card = k ∧ Set.InjOn f (A : Set (Fin n))}

def Matching {n q k m : ℕ} {f : Fin n → Fin q} (r : ℕ)
    (c : Transversal f k → Fin m) (i : Fin m) :=
  ∃ A : Fin r → Transversal f k,
    Pairwise (fun j l => Disjoint (A j).1 (A l).1) ∧ ∀ j, c (A j) = i

/-- The threshold for a monochromatic matching, with vertex size written as (k+1). -/
def MatchingBound (r : ℕ) : Prop :=
  ∀ {n q k m : ℕ} (f : Fin n → Fin q),
    (∀ y, Fintype.card {x // f x = y} ≤ r) →
    r * k + m * (r - 1) < n →
    ∀ c : Transversal f (k + 1) → Fin m, ∃ i, Matching r c i

noncomputable def fiberEmbedding {n q s : ℕ} (f : Fin n → Fin q)
    (h : ∀ y, Fintype.card {x // f x = y} ≤ s) (y : Fin q) :
    {x // f x = y} ↪ Fin s :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (h y))

noncomputable def liftTransversal {n q k N : ℕ} {f : Fin n → Fin q}
    (e : Fin N ↪ Fin n) (A : Transversal (f ∘ e) k) : Transversal f k :=
  ⟨A.1.map e, by
    refine ⟨by simpa using A.2.1, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact congrArg e (A.2.2 ha hb hxy)⟩

/-- Split each fiber into at most `b` parts of size at most `a`.
A transversal for the refined partition supports a `b`-matching for the original
partition. A monochromatic `a`-matching of these transversals combines the inner
matchings. -/
theorem matchingBound_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Ba : MatchingBound a) (Bb : MatchingBound b) : MatchingBound (a * b) := by
  classical
  intro n q k m f hf hn c
  let slot (x : Fin n) : Fin b × Fin a :=
    finProdFinEquiv.symm (fiberEmbedding f (fun y => (mul_comm a b) ▸ hf y) (f x) ⟨x, rfl⟩)
  have hslot {x y : Fin n} (hxy : f x = f y) (h : slot x = slot y) : x = y := by
    unfold slot at h
    have h' := finProdFinEquiv.symm.injective h
    have fiber_inj (s t : Fin q) (X : {x // f x = s}) (Y : {x // f x = t})
        (hst : s = t) (he : fiberEmbedding f (fun u => (mul_comm a b) ▸ hf u) s X =
          fiberEmbedding f (fun u => (mul_comm a b) ▸ hf u) t Y) : X.val = Y.val := by
      subst t
      exact congrArg Subtype.val ((fiberEmbedding f _ s).injective he)
    exact fiber_inj _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ hxy h'
  let g (x : Fin n) : Fin (q * b) := finProdFinEquiv (f x, (slot x).1)
  have hg (y : Fin (q * b)) : Fintype.card {x // g x = y} ≤ a := by
    simpa using Fintype.card_le_of_injective
      (fun x : {x // g x = y} => (slot x.1).2) (by
        intro x z h₂
        have hpair := finProdFinEquiv.injective (x.2.trans z.2.symm)
        exact Subtype.ext <| hslot (congrArg Prod.fst hpair)
          (Prod.ext (congrArg Prod.snd hpair) h₂))
  let K := b * k + m * (b - 1)
  have houter : a * K + m * (a - 1) < n := by
    have hsub₁ : a - 1 + 1 = a := by omega
    have hsub₂ : b - 1 + 1 = b := by omega
    have hsub₃ : a * b - 1 + 1 = a * b := by
      have := Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b)
      omega
    have hsub : a * (b - 1) + (a - 1) = a * b - 1 := by nlinarith
    calc
      a * K + m * (a - 1) = (a * b) * k + m * (a * (b - 1) + (a - 1)) := by
        dsimp [K]
        ring
      _ < n := by rw [hsub]; exact hn
  have inner (A : Transversal g (K + 1)) :
      ∃ i : Fin m, ∃ B : Fin b → Transversal f (k + 1),
        Pairwise (fun j l => Disjoint (B j).1 (B l).1) ∧
        ∀ j, c (B j) = i ∧ (B j).1 ⊆ A.1 := by
    let e : Fin (K + 1) ≃ ↥A.1 := (Fintype.equivFinOfCardEq (by simpa using A.2.1)).symm
    let emb : Fin (K + 1) ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have he (x) : emb x ∈ A.1 := (e x).2
    have hinner (y : Fin q) : Fintype.card {x // (f ∘ emb) x = y} ≤ b := by
      simpa using Fintype.card_le_of_injective
        (fun x : {x // (f ∘ emb) x = y} => (slot (emb x.1)).1) (by
          intro x z hs
          have h : g (emb x.1) = g (emb z.1) := by
            exact congrArg finProdFinEquiv (Prod.ext (x.2.trans z.2.symm) hs)
          exact Subtype.ext (emb.injective (A.2.2 (he x.1) (he z.1) h)))
    obtain ⟨i, B, hdisj, hcolor⟩ :=
      Bb (f ∘ emb) hinner (Nat.lt_succ_self K) (fun V => c (liftTransversal emb V))
    refine ⟨i, fun j => liftTransversal emb (B j), ?_, ?_⟩
    · intro j l h
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hx'
      exact Finset.disjoint_left.mp (hdisj h) hu (emb.injective hvu ▸ hv)
    · intro j
      refine ⟨hcolor j, ?_⟩
      intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hx
      exact he v
  let outerColor := fun A => Classical.choose (inner A)
  obtain ⟨i, A, hA, hcA⟩ := Ba g hg houter outerColor
  choose B hB hcB using fun j : Fin a => Classical.choose_spec (inner (A j))
  refine ⟨i, fun j => B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, ?_, ?_⟩
  · intro j l hjl
    let u := (finProdFinEquiv.symm : Fin (a * b) ≃ Fin a × Fin b) j
    let v := (finProdFinEquiv.symm : Fin (a * b) ≃ Fin a × Fin b) l
    change Disjoint (B u.1 u.2).1 (B v.1 v.2).1
    by_cases h : u.1 = v.1
    · have hne : u.2 ≠ v.2 := fun h' => hjl (finProdFinEquiv.symm.injective (Prod.ext h h'))
      rw [← h]
      exact hB u.1 hne
    · exact (hA h).mono (hcB u.1 u.2).2 (hcB v.1 v.2).2
  · intro j
    exact (hcB _ _).1.trans (hcA _)

end

section

open Finset ZpTuckerScratch
open scoped BigOperators

section PrimeLabels

variable {p n q k m : ℕ} [NeZero p]
variable (f : Fin n → Fin q)

def signedFiber (x : SignedVector p n) (a : ZMod p) : Finset (Fin n) :=
  univ.filter fun j => x j = some a

omit [NeZero p] in
@[simp] theorem mem_signedFiber {x : SignedVector p n} {a : ZMod p} {j : Fin n} :
    j ∈ signedFiber x a ↔ x j = some a := by simp [signedFiber]

def available (x : SignedVector p n) (a : ZMod p) : Finset (Fin q) :=
  (signedFiber x a).image f

omit [NeZero p] in
theorem mem_available {x : SignedVector p n} {a : ZMod p} {y : Fin q} :
    y ∈ available f x a ↔ ∃ j, x j = some a ∧ f j = y := by
  simp [available]

omit [NeZero p] in
theorem shift_eq_some {x : SignedVector p n} (g a : ZMod p) (j : Fin n) :
    x.shift g j = some a ↔ x j = some (a - g) := by
  cases hx : x j with
  | none => simp [SignedVector.shift, hx]
  | some b =>
    simp only [SignedVector.shift_apply, hx, Option.map_some, Option.some.injEq]
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel

omit [NeZero p] in
theorem available_shift (x : SignedVector p n) (g a : ZMod p) :
    available f (x.shift g) a = available f x (a - g) := by
  ext y
  simp only [mem_available, shift_eq_some]

def rank (x : SignedVector p n) : ℕ := ∑ a : ZMod p, (available f x a).card

theorem rank_shift (x : SignedVector p n) (g : ZMod p) :
    rank f (x.shift g) = rank f x := by
  simp only [rank, available_shift]
  apply Fintype.sum_equiv (Equiv.addRight (-g))
  intro a
  change (available f x (a - g)).card = (available f x (a + -g)).card
  rw [sub_eq_add_neg]

omit [NeZero p] in
theorem available_mono {x z : SignedVector p n} (hxz : x ≤ z) (a : ZMod p) :
    available f x a ⊆ available f z a := by
  intro y hy
  rcases (mem_available f).mp hy with ⟨j, hj, hfj⟩
  exact (mem_available f).mpr ⟨j, hxz j a hj, hfj⟩

theorem available_eq_of_rank_eq {x z : SignedVector p n} (hxz : x ≤ z)
    (he : rank f x = rank f z) (a : ZMod p) :
    available f x a = available f z a := by
  have hs := available_mono f hxz
  by_contra h
  have hlt := card_lt_card (ssubset_of_subset_of_ne (hs a) h)
  have hsum : rank f x < rank f z :=
    sum_lt_sum (fun j _ => card_le_card (hs j)) ⟨a, mem_univ a, hlt⟩
  omega

def activeBlocks (x : SignedVector p n) : Finset (Fin q) :=
  univ.biUnion (available f x)

theorem mem_activeBlocks {x : SignedVector p n} {y : Fin q} :
    y ∈ activeBlocks f x ↔ ∃ j, x j ≠ none ∧ f j = y := by
  simp only [activeBlocks, mem_biUnion, mem_univ, true_and, mem_available]
  constructor
  · rintro ⟨a, j, hj, hf⟩
    exact ⟨j, by simp [hj], hf⟩
  · rintro ⟨j, hj, hf⟩
    cases he : x j with
    | none => exact (hj he).elim
    | some a => exact ⟨a, j, he, hf⟩

theorem activeBlocks_nonempty (x : NonzeroSignedVector p n) :
    (activeBlocks f x.1).Nonempty := by
  obtain ⟨j, hj⟩ := x.2
  exact ⟨f j, (mem_activeBlocks f).mpr ⟨j, hj, rfl⟩⟩

theorem rank_pos (x : NonzeroSignedVector p n) : 0 < rank f x.1 := by
  obtain ⟨j, hj⟩ := x.2
  cases he : x.1 j with
  | none => exact (hj he).elim
  | some a =>
    have ha : 0 < (available f x.1 a).card :=
      card_pos.mpr ⟨f j, (mem_available f).mpr ⟨j, he, rfl⟩⟩
    apply ha.trans_le
    unfold rank
    exact Finset.single_le_sum (f := fun t : ZMod p => (available f x.1 t).card)
      (fun _ _ => Nat.zero_le _) (mem_univ a)

def firstBlock (x : NonzeroSignedVector p n) : Fin q :=
  (activeBlocks f x.1).min' (activeBlocks_nonempty f x)

theorem firstBlock_mem (x : NonzeroSignedVector p n) :
    firstBlock f x ∈ activeBlocks f x.1 :=
  min'_mem _ _

theorem firstBlock_eq {x z : NonzeroSignedVector p n}
    (h : activeBlocks f x.1 = activeBlocks f z.1) :
    firstBlock f x = firstBlock f z := by
  unfold firstBlock
  exact le_antisymm (min'_le _ _ (h.symm ▸ firstBlock_mem f z))
    (min'_le _ _ (h ▸ firstBlock_mem f x))

theorem firstBlock_shift (x : NonzeroSignedVector p n) (g : ZMod p) :
    firstBlock f (x.shift g) = firstBlock f x := by
  apply firstBlock_eq
  ext y
  simp only [mem_activeBlocks, NonzeroSignedVector.coe_shift]
  congr! 2
  cases h : x.1 _ <;> simp [h]

def block (y : Fin q) : Finset (Fin n) := univ.filter fun j => f j = y

@[simp] theorem mem_block {j : Fin n} {y : Fin q} :
    j ∈ block f y ↔ f j = y := by simp [block]

theorem card_block (y : Fin q) : (block f y).card = Fintype.card {j // f j = y} := by
  simp [block, Fintype.card_subtype]

def blockSigns (x : SignedVector p n) (y : Fin q) : Finset (ZMod p) :=
  univ.filter fun a => y ∈ available f x a

@[simp] theorem mem_blockSigns {x : SignedVector p n} {y : Fin q} {a : ZMod p} :
    a ∈ blockSigns f x y ↔ y ∈ available f x a := by simp [blockSigns]

theorem blockSigns_shift (x : SignedVector p n) (g : ZMod p) (y : Fin q) :
    blockSigns f (x.shift g) y = (blockSigns f x y).map (Equiv.addLeft g).toEmbedding := by
  ext a
  rw [mem_blockSigns, available_shift, mem_map]
  constructor
  · intro h
    refine ⟨a - g, (mem_blockSigns f).mpr h, ?_⟩
    change g + (a - g) = a
    abel
  · rintro ⟨b, hb, e⟩
    change g + b = a at e
    have : a - g = b := by rw [← e]; abel
    rw [this]
    exact (mem_blockSigns f).mp hb

theorem blockSigns_nonempty {x : SignedVector p n} {y : Fin q}
    (hy : y ∈ activeBlocks f x) : (blockSigns f x y).Nonempty := by
  rcases mem_biUnion.mp hy with ⟨a, -, ha⟩
  exact ⟨a, (mem_blockSigns f).mpr ha⟩

theorem fullBlock_signed (hf : ∀ y, Fintype.card {x // f x = y} ≤ p)
    {x : SignedVector p n} {y : Fin q} (h : blockSigns f x y = univ)
    {j : Fin n} (hj : j ∈ block f y) : x j ≠ none := by
  let active := (block f y).filter fun i => x i ≠ none
  have hs : blockSigns f x y = active.image (fun i => (x i).getD 0) := by
    ext a
    rw [mem_blockSigns, mem_available, mem_image]
    constructor
    · rintro ⟨i, hi, hfi⟩
      exact ⟨i, mem_filter.mpr ⟨(mem_block f).mpr hfi, by simp [hi]⟩, by simp [hi]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
      refine ⟨i, ?_, (mem_block f).mp hi₁⟩
      cases he : x i with
      | none => exact (hi₂ he).elim
      | some a => simp
  have hlarge : p ≤ active.card := by
    have hc := card_image_le (s := active) (f := fun i => (x i).getD 0)
    rwa [← hs, h, card_univ, ZMod.card] at hc
  have he : active = block f y :=
    eq_of_subset_of_card_le (filter_subset _ _) ((card_block f y).le.trans ((hf y).trans hlarge))
  have hj' : j ∈ active := he.symm ▸ hj
  have hmem : j ∈ (block f y).filter (fun i => x i ≠ none) := hj'
  exact (mem_filter.mp hmem).2

def anchorSign (x : SignedVector p n) (y : Fin q) : ZMod p :=
  if h : (block f y).Nonempty then (x ((block f y).min' h)).getD 0 else 0

variable [Fact p.Prime]

/-- Average the signs over a nonempty proper subset of the cyclic group.
If every sign occurs, the fiber bound forces every coordinate in this block to be
signed, so the first coordinate supplies the sign. -/
noncomputable def smallSign (x : SignedVector p n) (y : Fin q) : ZMod p :=
  if blockSigns f x y = univ then anchorSign f x y
  else (∑ a ∈ blockSigns f x y, a) / ((blockSigns f x y).card : ZMod p)

theorem smallSign_eq (hf : ∀ y, Fintype.card {x // f x = y} ≤ p)
    {x z : SignedVector p n} (hxz : x ≤ z) {y : Fin q}
    (h : blockSigns f x y = blockSigns f z y) :
    smallSign f x y = smallSign f z y := by
  unfold smallSign
  rw [← h]
  split_ifs with hs
  · unfold anchorSign
    split_ifs with hb
    · let j := (block f y).min' hb
      have hj := fullBlock_signed f hf hs (min'_mem (block f y) hb)
      cases he : x j with
      | none => exact (hj he).elim
      | some a =>
        exact congrArg (fun t : Option (ZMod p) => t.getD 0) (hxz j a he).symm
    · rfl
  · rfl

theorem smallSign_shift (hf : ∀ y, Fintype.card {x // f x = y} ≤ p)
    {x : SignedVector p n} {y : Fin q} (hy : y ∈ activeBlocks f x) (g : ZMod p) :
    smallSign f (x.shift g) y = g + smallSign f x y := by
  have he := blockSigns_shift f x g y
  have hcard : (blockSigns f (x.shift g) y).card = (blockSigns f x y).card := by
    rw [he, card_map]
  have hfull : blockSigns f (x.shift g) y = univ ↔ blockSigns f x y = univ := by
    rw [← card_eq_iff_eq_univ, ← card_eq_iff_eq_univ, hcard]
  unfold smallSign
  by_cases hs : blockSigns f x y = univ
  · rw [if_pos (hfull.mpr hs), if_pos hs]
    have hb : (block f y).Nonempty := by
      obtain ⟨j, -, hj⟩ := (mem_activeBlocks f).mp hy
      exact ⟨j, (mem_block f).mpr hj⟩
    unfold anchorSign
    rw [dif_pos hb, dif_pos hb]
    let j := (block f y).min' hb
    have hj := fullBlock_signed f hf hs (min'_mem (block f y) hb)
    cases hx : x j with
    | none => exact (hj hx).elim
    | some a =>
      change ((x j).map (g + ·)).getD 0 = g + a
      rw [hx]
      rfl
  · rw [if_neg (hfull.not.mpr hs), if_neg hs]
    have hpos := card_pos.mpr (blockSigns_nonempty f hy)
    have hlt : (blockSigns f x y).card < p := by
      have hle := card_le_univ (blockSigns f x y)
      rw [ZMod.card] at hle
      apply lt_of_le_of_ne hle
      intro hh
      apply hs
      exact (card_eq_iff_eq_univ _).mp (hh.trans (ZMod.card p).symm)
    have hn : ((blockSigns f x y).card : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    rw [hcard, he, sum_map]
    change (∑ a ∈ blockSigns f x y, (g + a)) / _ = _
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_comm _ g,
      mul_div_cancel_right₀ g hn]

def Eligible (x : SignedVector p n) (A : Transversal f (k + 1)) : Prop :=
  ∃ a, ∀ j ∈ A.1, x j = some a

omit [NeZero p] in
theorem eligible_shift (x : SignedVector p n) (g : ZMod p) :
    {A : Transversal f (k + 1) | Eligible f (x.shift g) A} =
      {A : Transversal f (k + 1) | Eligible f x A} := by
  ext A
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a - g, fun j hj => (shift_eq_some g a j).mp (ha j hj)⟩
  · rintro ⟨a, ha⟩
    refine ⟨g + a, fun j hj => (shift_eq_some g (g + a) j).mpr ?_⟩
    convert ha j hj using 2; abel

omit [Fact p.Prime] in
theorem rank_le_of_no_eligible {x : SignedVector p n}
    (h : ¬ {A : Transversal f (k + 1) | Eligible f x A}.Nonempty) :
    rank f x ≤ p * k := by
  classical
  have hav (a : ZMod p) : (available f x a).card ≤ k := by
    by_contra! hlarge
    obtain ⟨t, ht, htcard⟩ := exists_subset_card_eq (show k + 1 ≤ _ from hlarge)
    have hsurj : Set.SurjOn f (signedFiber x a : Set (Fin n)) t := by
      intro y hy
      obtain ⟨j, hj, hf⟩ := (mem_available f).mp (ht hy)
      exact ⟨j, mem_signedFiber.mpr hj, hf⟩
    obtain ⟨A, hA, hinj, himg⟩ :=
      exists_subset_injOn_image_eq_of_surjOn (signedFiber x a : Set (Fin n)) t hsurj
    have hcard : A.card = k + 1 := by
      rw [← card_image_of_injOn hinj, himg, htcard]
    exact h ⟨⟨A, hcard, hinj⟩, a, fun j hj => mem_signedFiber.mp (hA hj)⟩
  calc
    rank f x ≤ ∑ _a : ZMod p, k := sum_le_sum (fun a _ => hav a)
    _ = p * k := by simp [ZMod.card]

def vertexAnchor (A : Transversal f (k + 1)) : Fin n :=
  A.1.min' (card_pos.mp (by rw [A.2.1]; omega))

def vertexSign (x : SignedVector p n) (A : Transversal f (k + 1)) : ZMod p :=
  (x (vertexAnchor f A)).getD 0

omit [NeZero p] in
theorem vertexSign_spec {x : SignedVector p n} {A : Transversal f (k + 1)}
    (h : Eligible f x A) : ∀ j ∈ A.1, x j = some (vertexSign f x A) := by
  obtain ⟨a, ha⟩ := h
  have he : vertexSign f x A = a := by
    have hmem : vertexAnchor f A ∈ A.1 := min'_mem _ _
    rw [vertexSign, ha _ hmem]
    rfl
  rw [he]
  exact ha

omit [NeZero p] in
theorem vertexSign_shift {x : SignedVector p n} {A : Transversal f (k + 1)}
    (h : Eligible f x A) (g : ZMod p) :
    vertexSign f (x.shift g) A = g + vertexSign f x A := by
  obtain ⟨a, ha⟩ := h
  have hmem : vertexAnchor f A ∈ A.1 := min'_mem _ _
  have hx := ha _ hmem
  change ((x (vertexAnchor f A)).map (g + ·)).getD 0 = g + (x (vertexAnchor f A)).getD 0
  rw [hx]
  rfl

noncomputable def primeLabel (c : Transversal f (k + 1) → Fin m)
    (x : NonzeroSignedVector p n) : ZMod p × Fin (p * k + m) := by
  classical
  exact if h : {A : Transversal f (k + 1) | Eligible f x.1 A}.Nonempty then
    (vertexSign f x.1 h.some, ⟨p * k + (c h.some).val, by have := (c h.some).isLt; omega⟩)
  else
    (smallSign f x.1 (firstBlock f x), ⟨rank f x.1 - 1, by
      have := rank_pos f x
      have := rank_le_of_no_eligible (p := p) f h
      omega⟩)

theorem primeLabel_equivariant (hf : ∀ y, Fintype.card {x // f x = y} ≤ p)
    (c : Transversal f (k + 1) → Fin m) : IsEquivariant (primeLabel (p := p) f c) := by
  classical
  intro g x
  have he := eligible_shift (k := k) f x.1 g
  have he' : {A : Transversal f (k + 1) | Eligible f (x.shift g).1 A}.Nonempty ↔
      {A : Transversal f (k + 1) | Eligible f x.1 A}.Nonempty :=
    Iff.of_eq (congrArg Set.Nonempty he)
  unfold primeLabel
  by_cases h : {A : Transversal f (k + 1) | Eligible f x.1 A}.Nonempty
  · rw [dif_pos (he'.mpr h), dif_pos h]
    have hchoose {s t : Set (Transversal f (k + 1))} (e : s = t)
        (hs : s.Nonempty) (ht : t.Nonempty) : hs.some = ht.some := by
      subst t
      rfl
    have hav : (he'.mpr h).some = h.some := hchoose he (he'.mpr h) h
    apply Prod.ext
    · dsimp only
      rw [hav]
      exact vertexSign_shift f h.some_mem g
    · apply Fin.ext
      dsimp only
      rw [hav]
  · rw [dif_neg (he'.not.mpr h), dif_neg h]
    apply Prod.ext
    · dsimp only
      rw [firstBlock_shift]
      exact smallSign_shift f hf (firstBlock_mem f x) g
    · apply Fin.ext
      dsimp only
      rw [NonzeroSignedVector.coe_shift, rank_shift]

theorem primeLabel_low (hf : ∀ y, Fintype.card {x // f x = y} ≤ p)
    (c : Transversal f (k + 1) → Fin m)
    {x z : NonzeroSignedVector p n} (hxz : x ≤ z)
    (he : (primeLabel f c x).2 = (primeLabel f c z).2)
    (hsmall : (primeLabel f c x).2.val < p * k) :
    (primeLabel f c x).1 = (primeLabel f c z).1 := by
  classical
  have low (u : NonzeroSignedVector p n) (hu : (primeLabel f c u).2.val < p * k) :
      ¬ {A : Transversal f (k + 1) | Eligible f u.1 A}.Nonempty := by
    intro h
    rw [primeLabel, dif_pos h] at hu
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) hu
  have hx := low x hsmall
  have hz := low z (he ▸ hsmall)
  have hval := congrArg Fin.val he
  rw [primeLabel, primeLabel, dif_neg hx, dif_neg hz] at hval ⊢
  change rank f x.1 - 1 = rank f z.1 - 1 at hval
  have hRank : rank f x.1 = rank f z.1 := by
    have := rank_pos f x
    have := rank_pos f z
    omega
  have ha := available_eq_of_rank_eq f (show x.1 ≤ z.1 from hxz) hRank
  have hBlock : firstBlock f x = firstBlock f z :=
    firstBlock_eq f (congrArg (fun F : ZMod p → Finset (Fin q) => univ.biUnion F) (funext ha))
  dsimp only
  rw [hBlock]
  apply smallSign_eq f hf hxz
  ext a
  rw [mem_blockSigns, mem_blockSigns, ha]

theorem primeLabel_high (c : Transversal f (k + 1) → Fin m) (x : NonzeroSignedVector p n)
    (h : p * k ≤ (primeLabel f c x).2.val) :
    ∃ A : Transversal f (k + 1), (primeLabel f c x).2.val = p * k + (c A).val ∧
      ∀ j ∈ A.1, x.1 j = some (primeLabel f c x).1 := by
  classical
  by_cases he : {A : Transversal f (k + 1) | Eligible f x.1 A}.Nonempty
  · rw [primeLabel, dif_pos he]
    exact ⟨he.some, rfl, vertexSign_spec f he.some_mem⟩
  · rw [primeLabel, dif_neg he] at h
    change p * k ≤ rank f x.1 - 1 at h
    have := rank_pos f x
    have := rank_le_of_no_eligible (p := p) f he
    omega

end PrimeLabels

theorem matchingBound_prime {p : ℕ} (hp : p.Prime) : MatchingBound p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  intro n q k m f hf hn c
  by_contra h
  let lab := primeLabel (p := p) f c
  have hadm : IsAlphaAdmissible (p * k) lab := by
    refine ⟨fun _ _ hle he hs => primeLabel_low f hf c hle he hs, ?_⟩
    intro X hx hcolor hsign
    obtain ⟨color, hc, hcol⟩ := hcolor
    have hv (j : Fin p) := primeLabel_high f c (X j) (show p * k ≤ (lab (X j)).2.val by
      rw [hcol j]
      exact hc)
    choose A hAcolor hAsign using hv
    let e : Fin p ≃ ZMod p := (Fintype.equivFinOfCardEq (ZMod.card p)).symm
    choose idx hidx using fun j : Fin p => hsign (e j)
    let j₀ : Fin p := ⟨0, hp.pos⟩
    apply h
    refine ⟨c (A j₀), fun j => A (idx j), ?_, ?_⟩
    · intro j l hjl
      apply Finset.disjoint_left.mpr
      intro v hvj hvl
      have hs₁ : (X (idx j)).1 v = some (e j) := by
        exact (hidx j) ▸ hAsign (idx j) v hvj
      have hs₂ : (X (idx l)).1 v = some (e l) := by
        exact (hidx l) ▸ hAsign (idx l) v hvl
      apply hjl
      apply e.injective
      rcases le_total (idx j) (idx l) with hle | hle
      · exact Option.some.inj ((hx hle v _ hs₁).symm.trans hs₂)
      · exact Option.some.inj (hs₁.symm.trans (hx hle v _ hs₂))
    · intro j
      apply Fin.ext
      have h₁ := hAcolor (idx j)
      have h₂ := hAcolor j₀
      change (lab (X (idx j))).2.val = _ at h₁
      change (lab (X j₀)).2.val = _ at h₂
      rw [hcol] at h₁ h₂
      change (c (A (idx j))).val = (c (A j₀)).val
      omega
  have ht := Erdos780Core.zpTucker_alpha hp (Nat.le_add_right (p * k) m) lab
    (primeLabel_equivariant (p := p) f hf c) hadm
  rw [Nat.add_sub_cancel_left] at ht
  exact (Nat.not_le_of_gt hn) ht

end

section

theorem matchingBound_all {r : ℕ} (hr : 2 ≤ r) : MatchingBound r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hp : r.Prime
    · exact matchingBound_prime hp
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hr).mp hp
    have ha₂ : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    have hb₂ : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    rw [← hab]
    exact matchingBound_mul (by omega) (by omega) (ih a ha ha₂) (ih b hb hb₂)

theorem coloring_bound {r n k m : ℕ} (hr : 2 ≤ r)
    (c : Finset (Fin n) → Fin m)
    (hc : OMA.S_arxiv_2107_12741.IsGoodColoring r n (k + 1) m c) :
    n * (r - 1) ≤ r * k + m * (r - 1) := by
  classical
  by_contra! hn
  let e : Fin (n * (r - 1)) ≃ Fin n × Fin (r - 1) := finProdFinEquiv.symm
  let f : Fin (n * (r - 1)) → Fin n := fun x => (e x).1
  have hf (y : Fin n) : Fintype.card {x // f x = y} ≤ r := by
    refine le_trans ?_ (Nat.sub_le r 1)
    simpa using Fintype.card_le_of_injective
      (fun x : {x // f x = y} => (e x.1).2) (by
        intro x z h
        exact Subtype.ext (e.injective (Prod.ext (x.2.trans z.2.symm) h)))
  obtain ⟨i, A, hd, hcolor⟩ :=
    matchingBound_all hr f hf hn (fun A => c (A.1.image f))
  obtain ⟨y, hy⟩ := hc i (fun j => (A j).1.image f) (fun j =>
    ⟨(Finset.card_image_of_injOn (A j).2.2).trans (A j).2.1, hcolor j⟩)
  choose x hx hxy using fun j => Finset.mem_image.mp (hy j)
  have hinj : Function.Injective (fun j : Fin r => (e (x j)).2) := by
    intro j l h
    by_contra hne
    have he : x j = x l := e.injective (Prod.ext ((hxy j).trans (hxy l).symm) h)
    exact Finset.disjoint_left.mp (hd hne) (hx j) (he.symm ▸ hx l)
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

end

end Proof_S_arxiv_2107_12741

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_12741.main := by
  intro r n k m hr _ hex
  obtain ⟨c, hc⟩ := hex
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := hc (c ∅) (fun _ => ∅) (fun _ => ⟨Finset.card_empty, rfl⟩)
    exact (Finset.notMem_empty x (hx ⟨0, by omega⟩)).elim
  | succ k =>
    have h := Proof_S_arxiv_2107_12741.coloring_bound hr c hc
    have hr₁ : 1 ≤ r := by omega
    have hrq : (1 : ℚ) < (r : ℚ) := by exact_mod_cast (show 1 < r by omega)
    have hq : (n : ℚ) * ((r : ℚ) - 1) ≤ (r : ℚ) * (k : ℚ) + (m : ℚ) * ((r : ℚ) - 1) := by
      have hq' := (Nat.cast_le (α := ℚ)).mpr h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr₁, Nat.cast_one] using hq'
    have hh : (n : ℚ) - (m : ℚ) ≤ (r : ℚ) * (k : ℚ) / ((r : ℚ) - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hrq)).mpr
      linarith only [hq]
    rw [Nat.cast_succ, add_sub_cancel_right, div_mul_eq_mul_div]
    linarith only [hh]
