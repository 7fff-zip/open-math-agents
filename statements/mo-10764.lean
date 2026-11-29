import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Trace

/-!
# Is there an analogue of the Lefschetz fixed point theorem for discrete dynamical systems?

Source: https://mathoverflow.net/questions/10764 (Qiaochu Yuan, 5 January 2010, edited 8 January 2010; CC BY-SA 2.5).
Credit: @dzako

Question:
- What is a sensible definition of the (say, integral) homology of a discrete dynamical system
  `(X, f)` without any further structure? What conditions on `X` are necessary to ensure that
  there are only finitely many homology groups, and do they hold for `X(G)` and/or `X(G, H)`?
- Under what conditions does an analogue of the Lefschetz fixed point theorem hold for this
  homology theory, and can it be made to correctly reproduce the `X(G)` and `X(G, H)`
  computations?

Here `X(G)` is the discrete dynamical system of aperiodic closed walks (of positive length) with a
distinguished starting vertex on a finite directed graph `G` (possibly with loops), where `f`
shifts the distinguished vertex one step forward; and for a proper subgraph `H` of `G`, `X(G, H)`
is the subsystem of aperiodic closed walks on `G` with at least one vertex or edge not in `H`.

Translation choices:
* A discrete dynamical system without further structure is a carrier `Type` with a self-map
  `step : carrier → carrier`; morphisms are equivariant maps `φ` satisfying `φ ∘ f = g ∘ φ`.
* Since the Lefschetz zeta function identity `ζ_f(t) = ∏_k det(1 - t f_* | H_k(X, ℚ))^{(-1)^(k+1)}`
  is equivalent (via logarithmic differentiation in `ℚ[[t]]`) to the Lefschetz trace formula
  `Fix(f^n) = ∑_k (-1)^k tr((f_*)^n | H_k(X, ℚ))` for all `n ≥ 1`, we state the question directly
  for rational homology functors `H_k` (`k : ℕ`) into `ℚ`-vector spaces (any integral homology
  theory induces one via `⊗_ℤ ℚ`). No Eilenberg–Steenrod axioms beyond functoriality are assumed.
* The predicate `P : DiscreteDynSys → Prop` leaves open what conditions on `(X, f)` ensure finite
  homology and the Lefschetz formula, requiring only that `P`, finite-dimensionality, vanishing in
  sufficiently high degree, and the Lefschetz trace formula hold on every `X(G)` and `X(G, H)`.
* Finite directed graphs (possibly with loops) are represented as simple directed graphs on `Fin n`
  (requiring the formula on simple directed graphs with loops is weaker than requiring it on
  directed multigraphs).
* `main` states the affirmative answer ("yes, such a homology theory exists"); a disproof proves
  that no such functorial homology theory exists.
-/

namespace OMA.S_mo_10764

/-- A discrete dynamical system `(X, f)` without further structure: a set with a self-map. -/
structure DiscreteDynSys where
  carrier : Type
  step : carrier → carrier

/-- A morphism of discrete dynamical systems: an equivariant map `φ ∘ f = g ∘ φ`. -/
structure DiscreteDynSys.Hom (X Y : DiscreteDynSys) where
  toFun : X.carrier → Y.carrier
  comm : ∀ x, toFun (X.step x) = Y.step (toFun x)

/-- The identity morphism on a discrete dynamical system. -/
def DiscreteDynSys.Hom.id (X : DiscreteDynSys) : DiscreteDynSys.Hom X X :=
  ⟨fun x => x, fun _ => rfl⟩

/-- Composition of equivariant maps. -/
def DiscreteDynSys.Hom.comp {X Y Z : DiscreteDynSys}
    (g : DiscreteDynSys.Hom Y Z) (f : DiscreteDynSys.Hom X Y) :
    DiscreteDynSys.Hom X Z :=
  ⟨fun x => g.toFun (f.toFun x), fun x => by rw [f.comm, g.comm]⟩

/-- The canonical endomorphism `f : (X, f) → (X, f)` of a discrete dynamical system. -/
def DiscreteDynSys.Hom.stepEnd (X : DiscreteDynSys) : DiscreteDynSys.Hom X X :=
  ⟨X.step, fun _ => rfl⟩

/-- The set of fixed points of the `n`-th iterate `f^[n]`. -/
def fixedSet (X : DiscreteDynSys) (n : ℕ) : Set X.carrier :=
  {x | X.step^[n] x = x}

/-- Every positive iterate `f^[n]` has finitely many fixed points. -/
def HasFinitePeriodicPoints (X : DiscreteDynSys) : Prop :=
  ∀ n : ℕ, 0 < n → (fixedSet X n).Finite

/-- The number `Fix(f^n)` of fixed points of `f^[n]`. -/
noncomputable def fixCount (X : DiscreteDynSys) (n : ℕ) : ℕ :=
  (fixedSet X n).ncard

/-- A finite directed graph (possibly with loops) on `Fin numVertices`. -/
structure FinDigraph where
  numVertices : ℕ
  adj : Fin numVertices → Fin numVertices → Prop

/-- A subgraph `K` of a finite directed graph `G`. -/
structure FinDigraph.Subgraph (G : FinDigraph) where
  verts : Set (Fin G.numVertices)
  adj : Fin G.numVertices → Fin G.numVertices → Prop
  adj_sub : ∀ u v, adj u v → u ∈ verts ∧ v ∈ verts ∧ G.adj u v

/-- A subgraph `K` of `G` is proper if at least one vertex or directed edge of `G` is not in `K`. -/
def FinDigraph.Subgraph.IsProper {G : FinDigraph} (K : G.Subgraph) : Prop :=
  (∃ v, v ∉ K.verts) ∨ (∃ u v, G.adj u v ∧ ¬ K.adj u v)

/-- An aperiodic closed walk of positive length on `G` with a distinguished starting vertex
`vertex 0`. -/
structure AperiodicClosedWalk (G : FinDigraph) where
  len : ℕ
  len_pos : 0 < len
  vertex : Fin len → Fin G.numVertices
  isWalk : ∀ i : Fin len, G.adj (vertex i) (vertex ⟨(i.val + 1) % len, Nat.mod_lt _ len_pos⟩)
  aperiodic : ∀ k : ℕ, 0 < k → k < len →
    ∃ i : Fin len, vertex ⟨(i.val + k) % len, Nat.mod_lt _ len_pos⟩ ≠ vertex i

/-- Shift the distinguished vertex of an aperiodic closed walk one step forward along the walk. -/
def AperiodicClosedWalk.shift {G : FinDigraph} (w : AperiodicClosedWalk G) :
    AperiodicClosedWalk G where
  len := w.len
  len_pos := w.len_pos
  vertex i := w.vertex ⟨(i.val + 1) % w.len, Nat.mod_lt _ w.len_pos⟩
  isWalk i := w.isWalk ⟨(i.val + 1) % w.len, Nat.mod_lt _ w.len_pos⟩
  aperiodic k hk1 hk2 := by
    rcases w.aperiodic k hk1 hk2 with ⟨i, hi⟩
    refine ⟨⟨(i.val + w.len - 1) % w.len, Nat.mod_lt _ w.len_pos⟩, ?_⟩
    have h1 : ((i.val + w.len - 1) % w.len + 1) % w.len = i.val := by
      have hi_lt : i.val < w.len := i.isLt
      have hpos : 0 < w.len := w.len_pos
      have hsub : i.val + w.len - 1 + 1 = i.val + w.len := by omega
      rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    have h2 : (((i.val + w.len - 1) % w.len + k) % w.len + 1) % w.len = (i.val + k) % w.len := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.mod_add_mod,
        Nat.add_mod, h1, ← Nat.add_mod]
    have e1 : (⟨((i.val + w.len - 1) % w.len + 1) % w.len, Nat.mod_lt _ w.len_pos⟩ : Fin w.len) =
        i := Fin.ext h1
    have e2 : (⟨(((i.val + w.len - 1) % w.len + k) % w.len + 1) % w.len,
        Nat.mod_lt _ w.len_pos⟩ : Fin w.len) =
        ⟨(i.val + k) % w.len, Nat.mod_lt _ w.len_pos⟩ := Fin.ext h2
    rw [e1, e2]
    exact hi

/-- A closed walk `w` on `G` lies entirely inside the subgraph `K`. -/
def AperiodicClosedWalk.inSubgraph {G : FinDigraph} (K : G.Subgraph)
    (w : AperiodicClosedWalk G) : Prop :=
  ∀ i : Fin w.len,
    w.vertex i ∈ K.verts ∧
    K.adj (w.vertex i) (w.vertex ⟨(i.val + 1) % w.len, Nat.mod_lt _ w.len_pos⟩)

/-- The discrete dynamical system `X(G)` of aperiodic closed walks on `G` with distinguished
vertex, under shifting the distinguished vertex one step forward. -/
def graphSystem (G : FinDigraph) : DiscreteDynSys where
  carrier := AperiodicClosedWalk G
  step := AperiodicClosedWalk.shift

/-- The discrete dynamical system `X(G, K)` of aperiodic closed walks on `G` with at least one
vertex or edge not in `K`. -/
def relGraphSystem (G : FinDigraph) (K : G.Subgraph) : DiscreteDynSys where
  carrier := {w : AperiodicClosedWalk G // ¬ w.inSubgraph K}
  step w := ⟨w.1.shift, fun h => w.2 (fun i => by
    have hi := h ⟨(i.val + w.1.len - 1) % w.1.len, Nat.mod_lt _ w.1.len_pos⟩
    have h1 : ((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len = i.val := by
      have hi_lt : i.val < w.1.len := i.isLt
      have hpos : 0 < w.1.len := w.1.len_pos
      have hsub : i.val + w.1.len - 1 + 1 = i.val + w.1.len := by omega
      rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    have h2 : (((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len + 1) % w.1.len =
        (i.val + 1) % w.1.len := by
      rw [h1]
    have e1 : (⟨((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len,
        Nat.mod_lt _ w.1.len_pos⟩ : Fin w.1.len) = i := Fin.ext h1
    have e2 : (⟨(((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len + 1) % w.1.len,
        Nat.mod_lt _ w.1.len_pos⟩ : Fin w.1.len) =
        ⟨(i.val + 1) % w.1.len, Nat.mod_lt _ w.1.len_pos⟩ := Fin.ext h2
    change (w.1.vertex ⟨((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len, _⟩ ∈ K.verts ∧
      K.adj (w.1.vertex ⟨((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len, _⟩)
        (w.1.vertex ⟨(((i.val + w.1.len - 1) % w.1.len + 1) % w.1.len + 1) % w.1.len, _⟩)) at hi
    rw [e1, e2] at hi
    exact hi)⟩

/-- A rational homology theory defined on the full subcategory of discrete dynamical systems
satisfying `P`: for each degree `k : ℕ`, a covariant functor `H_k` to `ℚ`-vector spaces. -/
structure RationalHomologyTheory (P : DiscreteDynSys → Prop) where
  obj : ℕ → (X : DiscreteDynSys) → P X → Type
  [addCommGroup : ∀ k X hX, AddCommGroup (obj k X hX)]
  [module : ∀ k X hX, Module ℚ (obj k X hX)]
  map : ∀ k {X Y : DiscreteDynSys} (hX : P X) (hY : P Y),
    DiscreteDynSys.Hom X Y → (obj k X hX →ₗ[ℚ] obj k Y hY)
  map_id : ∀ k (X : DiscreteDynSys) (hX : P X),
    map k hX hX (DiscreteDynSys.Hom.id X) = LinearMap.id
  map_comp : ∀ k {X Y Z : DiscreteDynSys} (hX : P X) (hY : P Y) (hZ : P Z)
    (g : DiscreteDynSys.Hom Y Z) (f : DiscreteDynSys.Hom X Y),
    map k hX hZ (DiscreteDynSys.Hom.comp g f) = (map k hY hZ g).comp (map k hX hY f)

instance {P : DiscreteDynSys → Prop} (H : RationalHomologyTheory P) (k : ℕ)
    (X : DiscreteDynSys) (hX : P X) : AddCommGroup (H.obj k X hX) :=
  H.addCommGroup k X hX

instance {P : DiscreteDynSys → Prop} (H : RationalHomologyTheory P) (k : ℕ)
    (X : DiscreteDynSys) (hX : P X) : Module ℚ (H.obj k X hX) :=
  H.module k X hX

/-- On `(X, f)`, `H` has finitely many nonzero homology groups, each finite-dimensional over `ℚ`,
and satisfies the Lefschetz trace formula `Fix(f^n) = ∑_k (-1)^k tr((f_*)^n | H_k(X))` for all
`n ≥ 1`. -/
def SatisfiesLefschetz {P : DiscreteDynSys → Prop} (H : RationalHomologyTheory P)
    (X : DiscreteDynSys) (hX : P X) : Prop :=
  HasFinitePeriodicPoints X ∧
  (∀ k, FiniteDimensional ℚ (H.obj k X hX)) ∧
  ∃ N : ℕ, (∀ k, N ≤ k → Subsingleton (H.obj k X hX)) ∧
    ∀ n : ℕ, 0 < n →
      (fixCount X n : ℚ) =
        ∑ k ∈ Finset.range N,
          (-1 : ℚ) ^ k *
            LinearMap.trace ℚ (H.obj k X hX)
              ((H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)) ^ n)

/-- Existence of a functorial rational homology theory on a class `P` of discrete dynamical systems
(without further structure) that has finite-dimensional bounded homology and satisfies the
Lefschetz fixed-point trace formula on every `X(G)` and `X(G, H)`. -/
theorem main :
    ∃ (P : DiscreteDynSys → Prop) (H : RationalHomologyTheory P),
      (∀ G : FinDigraph, ∃ hG : P (graphSystem G),
        SatisfiesLefschetz H (graphSystem G) hG) ∧
      (∀ (G : FinDigraph) (K : G.Subgraph), K.IsProper →
        ∃ hGK : P (relGraphSystem G K),
          SatisfiesLefschetz H (relGraphSystem G K) hGK) := by
  sorry

end OMA.S_mo_10764
