import Mathlib

/-!
# Question about the balance of a signed graph construction

Source: https://mathoverflow.net/questions/111420
Credit: @Aryan-Poonacha

A connected undirected graph with finitely many edges, parallel edges and loops allowed, has its
edges enumerated `e_1, …, e_n` and added one by one to the empty graph; `Γ_{i-1}` consists of
`e_1, …, e_{i-1}`. The edge `e_i` is positive if and only if its endpoints have valences of like
parity in `Γ_{i-1}`. The result is balanced if every closed walk passes over an even number of
negative edges. For boundaries of polygons the outcome does not depend on the ordering. The
source asks: are there other graphs where the outcome is independent of the ordering of the edges?

Translation choices.
* A graph is a vertex set `Fin m` with edges indexed by `Fin n`; edge `e` has endpoints `(E e).1`
  and `(E e).2`. Distinct indices with the same endpoints are parallel edges; an edge with equal
  endpoints is a loop. The order of the two endpoints plays no role in any definition below.
* An ordering is a permutation `σ` of the edge indices: `σ k` is the edge added at step `k + 1`,
  so it is `e_{k+1}` of the source. The valence of `v` in the graph of the first `k` added edges
  counts the endpoints at `v` of those edges, a loop at `v` counting twice.
* A closed walk of length `L` is a sequence of vertices `x 0, …, x L` with `x 0 = x L` and
  edges `f 0, …, f (L-1)`, the edge `f i` joining `x i` and `x (i+1)`. Negative edges are counted
  with multiplicity along the walk.
* Connectedness is connectedness of the underlying simple graph (loops and multiplicities do not
  affect it).
* The boundary of a polygon with `n ≥ 1` sides is the graph with vertices `v_0, …, v_{n-1}`
  (all distinct, and all the vertices of the graph) and `n` edges, the `k`-th joining `v_k` and
  `v_{k+1 mod n}`. This includes the loop (`n = 1`) and two parallel edges (`n = 2`).
* `main` asserts that some connected graph which is not the boundary of a polygon has a balance
  outcome that is the same for every ordering of its edges. Read literally, as here, the
  question does not exclude trees; the answers note that trees (always balanced) qualify.
-/

namespace OMA.S_mo_111420

/-- Number of endpoints of edge `e` at vertex `v`; a loop at `v` counts twice. -/
def inc {m n : ℕ} (E : Fin n → Fin m × Fin m) (e : Fin n) (v : Fin m) : ℕ :=
  (if (E e).1 = v then 1 else 0) + (if (E e).2 = v then 1 else 0)

/-- Valence of `v` in the graph formed by the first `k` edges added in the ordering `σ`. -/
def deg {m n : ℕ} (E : Fin n → Fin m × Fin m) (σ : Equiv.Perm (Fin n)) (k : ℕ) (v : Fin m) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < k), inc E (σ l) v

/-- Edge `e` is positive when its endpoints have valences of like parity just before `e` is
added, that is, in the graph of the edges added at the earlier steps. -/
def Positive {m n : ℕ} (E : Fin n → Fin m × Fin m) (σ : Equiv.Perm (Fin n)) (e : Fin n) : Prop :=
  deg E σ (σ.symm e) (E e).1 % 2 = deg E σ (σ.symm e) (E e).2 % 2

/-- Edge `e` joins `a` and `b`. -/
def Joins {m n : ℕ} (E : Fin n → Fin m × Fin m) (e : Fin n) (a b : Fin m) : Prop :=
  E e = (a, b) ∨ E e = (b, a)

open Classical in
/-- Every closed walk passes over an even number of negative edges, counted with multiplicity. -/
def Balanced {m n : ℕ} (E : Fin n → Fin m × Fin m) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (L : ℕ) (x : Fin (L + 1) → Fin m) (f : Fin L → Fin n),
    x 0 = x (Fin.last L) → (∀ i : Fin L, Joins E (f i) (x i.castSucc) (x i.succ)) →
      Even (Finset.univ.filter (fun i : Fin L => ¬ Positive E σ (f i))).card

/-- The graph is connected. -/
def IsConnected {m n : ℕ} (E : Fin n → Fin m × Fin m) : Prop :=
  (SimpleGraph.fromRel fun a b => ∃ e, E e = (a, b)).Connected

/-- The graph is the boundary of a polygon: its vertices can be listed as `φ 0, …, φ (n-1)` and
its edges as `ψ 0, …, ψ (n-1)` so that `ψ k` joins `φ k` and `φ (k+1 mod n)`. -/
def IsPolygon {m n : ℕ} (E : Fin n → Fin m × Fin m) : Prop :=
  0 < n ∧ ∃ (φ : Fin n ≃ Fin m) (ψ : Equiv.Perm (Fin n)),
    ∀ k : Fin n, Joins E (ψ k) (φ k) (φ (finRotate n k))

theorem main :
    ∃ (m n : ℕ) (E : Fin n → Fin m × Fin m), IsConnected E ∧ ¬ IsPolygon E ∧
      ∀ σ τ : Equiv.Perm (Fin n), (Balanced E σ ↔ Balanced E τ) := by
  sorry

end OMA.S_mo_111420
