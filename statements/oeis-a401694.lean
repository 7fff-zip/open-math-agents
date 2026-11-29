import Mathlib

namespace OMA.S_oeis_a401694

/-- A forest in nearest-to-road order. A node is a matched pair, containing its
children, followed by the remaining siblings. This is the Dyck-word grammar. -/
inductive Forest where
  | nil
  | node (children siblings : Forest)
  deriving DecidableEq, Repr

namespace Forest
def arcs : Forest → ℕ
  | .nil => 0
  | .node a b => 1 + arcs a + arcs b

def cat : Forest → Forest → Forest
  | .nil, t => t
  | .node a b, t => .node a (cat b t)
end Forest

/-- The first pair of forests is nearest the cut. Each subsequent frame
records the forests immediately outside the corresponding through arc. -/
abbrev Frame := Forest × Forest
structure State where
  left : Forest
  right : Forest
  outer : List Frame
  deriving DecidableEq, Repr

def above (v : State) : ℕ := 2*v.left.arcs + (v.outer.map (fun f => 2*f.1.arcs+1)).sum
def below (v : State) : ℕ := 2*v.right.arcs + (v.outer.map (fun f => 2*f.2.arcs+1)).sum
def nested (r : ℕ) : State := ⟨.nil,.nil,List.replicate r (.nil,.nil)⟩
def openEven : State := ⟨.node .nil .nil,.nil,[]⟩

/-- In this zipper, cutting an internal arc open adds a frame, and moving
a through arc entirely to one side removes a frame. The three join cases
correspond to adjacent symbols right-left, right-right and left-left.
Adjacent matched endpoints have no join. -/
inductive Move : State → State → Prop where
  | insert (a b : Forest) (s : List Frame) :
    Move ⟨a,b,s⟩ ⟨.nil,.nil,(a,b)::s⟩
  | upL (a b c : Forest) (s : List Frame) :
    Move ⟨.node a b,c,s⟩ ⟨a,.nil,(b,c)::s⟩
  | upR (a b c : Forest) (s : List Frame) :
    Move ⟨c,.node a b,s⟩ ⟨.nil,a,(c,b)::s⟩
  | downL (a b c : Forest) (s : List Frame) :
    Move ⟨a,.nil,(b,c)::s⟩ ⟨.node a b,c,s⟩
  | downR (a b c : Forest) (s : List Frame) :
    Move ⟨.nil,a,(b,c)::s⟩ ⟨b,.node a c,s⟩
  | joinUp (a b c d : Forest) (s : List Frame) :
    Move ⟨.node a b,.node c d,s⟩ ⟨a,c,(b,d)::s⟩
  | joinL (a b u v : Forest) (s : List Frame) :
    Move ⟨.node a b,.nil,(u,v)::s⟩ ⟨a.cat (.node b u),v,s⟩
  | joinR (a b u v : Forest) (s : List Frame) :
    Move ⟨.nil,.node a b,(u,v)::s⟩ ⟨u,a.cat (.node b v),s⟩

/-- Exactly t transfer moves. A start is retained at its layer, and the
requirements imposed on the endpoint implement the strand-count pruning.
Each intermediate side length is at most the final bound plus the number
of steps from that intermediate state, since each step changes it by one. -/
inductive Mode | o | s deriving DecidableEq

def seed : Mode → ℕ → State → Prop
  | .o,N,v => v = if N%2=1 then nested 1 else openEven
  | .s,N,v => ∃ r, r ≤ N-2 ∧ r%2=N%2 ∧ v=nested r

def bounded (s : ℕ) (v : State) : Prop :=
  above v ≤ s ∧ below v ≤ s ∧ above v % 2 = s % 2 ∧ below v % 2=s%2 ∧ 0<above v+below v

def threshold (m : Mode) (n : ℕ) := if m=.o ∧ n=1 then 4 else 3*n+1+n%2

/-- At the step leaving s crossings to go apply the actual two side cutoffs. -/
inductive Run : ℕ → State → ℕ → State → Prop where
  | refl (s : ℕ) (v : State) : Run s v 0 v
  | step {s t : ℕ} {u v w : State} : Run (s+1) u t v → Move v w →
      above w ≤ s → below w ≤ s → Run s u (t+1) w

def transfers (m : Mode) (N s : ℕ) : Set (State × State) :=
  {p | (∃ v, seed m N v ∧ Run s v (N-s) p.1) ∧ Move p.1 p.2 ∧ bounded (s-1) p.2}

def buckets (s : ℕ) : Set (State × State) :=
  {p | bounded s p.1 ∧ Move p.1 p.2 ∧ bounded (s-1) p.2}

def actualStates (m : Mode) (N s : ℕ) : Set State := {v | ∃ u, seed m N u ∧ Run s u (N-s) v}

/-- Saturation threshold for the number of mathematical transfer buckets of the
open and semi-meander processes in the step with n crossings left afterwards. -/
theorem main : ∀ (m : Mode) (n N : ℕ), 1 ≤ n → n+1 ≤ N →
    ((transfers m N (n+1)).ncard ≤ (buckets (n+1)).ncard ∧
     ((transfers m N (n+1)).ncard=(buckets (n+1)).ncard ↔ threshold m n≤N)) ∧
    ((actualStates m N (n+1)).ncard ≤ {v : State | bounded (n+1) v}.ncard ∧
     ((actualStates m N (n+1)).ncard={v : State | bounded (n+1) v}.ncard ↔ threshold m n≤N)) := by
  sorry
end OMA.S_oeis_a401694
