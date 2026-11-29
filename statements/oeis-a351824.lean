import Mathlib
namespace OMA.S_oeis_a351824

abbrev tri (j : ℕ) := j*(j+1)/2

/-- All positive consecutive partitions of length j and sum at most n, counted
by their smallest part u+1. These are the remaining lengths A235791(n,j)
of Pol's octant boundary path. -/
def side (n j : ℕ) := if j*(j+1)/2 ≤ n then 1+(n-j*(j+1)/2)/j else 0

abbrev retained (n j : ℕ) : Prop := j*(j+1)/2 ≤ n ∧ j∣n-j*(j+1)/2

/-- A horizontal leg j spans diagonal indices side(n,j+1) through side(n,j)-1.
The other legs are vertical. This sums the actual horizontal movement from
the outside axis to the diagonal slice q units from the center. -/
def pathX (n nlegs q : ℕ) : ℤ :=
  ∑ i ∈ Finset.range nlegs, if i%2=0 then
    ((side n (i+1)-q : ℕ) : ℤ)-((side n (i+2)-q : ℕ) : ℤ) else 0

/-- Difference of the horizontal coordinates of the two boundaries at the
same diagonal slice; the vertical coordinates differ by the same amount. -/
def width (n q : ℕ) : ℤ := pathX n n q - pathX (n-1) n q

def cut (n q : ℕ) : ℕ := Nat.findGreatest (fun j => q<side n j) n

/-- Diagonal columns of the consecutive unit layer born at the outside boundary
of leg j, measured towards the center within the left octant. -/
def runCells (n j : ℕ) : Finset ℕ := (Finset.range (side n j)).filter fun q =>
  ∀ z ∈ Finset.Ico q (side n j), width n (side n j)<width n z

/-- Active odd labels in the numeric pairing algorithm, nearest first. -/
def openLabels (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => if retained n (j+1) then
      if j%2=0 then (j+1)::openLabels n j else (openLabels n j).tail else openLabels n j

/-- First removal of the odd label, or n+1 when it survives. -/
noncomputable def partner (n j : ℕ) : ℕ :=
  sInf {e : ℕ | j<e ∧ (e=n+1 ∨ j∉openLabels n e)}

/-- On column q of an odd staircase the successive excisions remove the
nearest still present odd label; only events whose footprint contains q
need be processed. -/
def zigCells (n j : ℕ) : Finset ℕ := (Finset.range (side n j)).filter fun q =>
  retained n j ∧ j∈openLabels n (cut n q)

/-- Parameter u gives the positive consecutive parts u+1 through u+j. -/
def partitions (n j : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun u => tri j+j*u=n

/-- Number of unit layers which start at this leg in the original octant. -/
def octant (n j : ℕ) : ℕ :=
  (Finset.Ioc (width n (side n j)).toNat (width n (side n j-1)).toNat).card

/-- Reflection about the center produces either two wings of equal size, or
one connected central subpart, with its center column counted once. -/
def reflected (s : Finset ℕ) : Multiset ℕ :=
  if s=∅ then 0 else if 0∈s then {2*s.card-1} else {s.card,s.card}

def srs (n j : ℕ) := reflected (runCells n j)

/-- Total cross-sectional area of the surviving ziggurat staircase, with step
rise j and unit height on its two outermost steps. -/
def zigArea (n j : ℕ) : ℕ :=
  ∑ q ∈ zigCells n j, (if q=0 then 1 else 2) * (1+j*(side n j-1-q))

/-- Number of steps of the original double staircase; inactive labels have none. -/
def stairs (n j : ℕ) := if retained n j then 2*side n j-1 else 0

/-- Entries belonging to an odd label in Pol's numerical pairing algorithm
A280850. Matched labels fill two entries; an unmatched label keeps its entry. -/
noncomputable def numerical (n j : ℕ) : Multiset ℕ :=
  if ¬retained n j then 0 else if partner n j ≤ n then
    let x := (stairs n j-stairs n (partner n j))/2
    {x,x}
  else {stairs n j}

def births (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun b => width n b < width n (b-1)
def labels (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun j => j%2=1 ∧ retained n j

/-- Actual full subpart multiset. At each outward boundary of a new superlevel
run, follow that width-one layer until it ends, then reflect the octant. -/
def sigmaParts (n : ℕ) : Multiset ℕ :=
  ∑ b ∈ births n, ∑ h ∈ Finset.Ioc (width n b).toNat (width n (b-1)).toNat,
    reflected ((Finset.range b).filter fun q => ∀ z∈Finset.Ico q b, (h:ℤ) ≤ width n z)

/-- Pol's two support assertions together with the complete multiset of subpart
sizes returned by the A280850 numerical algorithm. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    sigmaParts n = ∑ j ∈ labels n, numerical n j ∧
    ∀ k : ℕ, 1 ≤ k → let j := 2*k-1
      tri j ≤ n →
      octant n j = (partitions n j).card ∧
      ((partitions n j).card = 1 ↔ 0 < zigArea n j) ∧
      ((partitions n j).card = 1 ↔ 0 < (srs n j).sum) ∧
      ((partitions n j).card = 1 ↔ 0 < (srs n j).card) ∧
      srs n j = numerical n j ∧ zigCells n j = runCells n j := by
  sorry
end OMA.S_oeis_a351824
