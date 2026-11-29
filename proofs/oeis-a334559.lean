import OMAStatements.S_oeis_a334559

namespace OMA.Kings.Trace

/-- All positions, birth coordinates, sweep numbers, and cursor coordinates are one-based. -/
abbrev Point := ℤ × ℤ

structure Capture where
  source : Point
  dest : Point
  victim : Point

def inBoard (n r c : ℤ) : Bool := decide (1 ≤ r ∧ r ≤ n ∧ 1 ≤ c ∧ c ≤ n)

def before (s r c t i j : ℤ) : Bool := decide (s < t ∨ s = t ∧ (r < i ∨ r = i ∧ c < j))

def downRight (n r c : ℤ) : Bool :=
  decide (r < n ∧ c < n ∧ ((c < r ∧ c % 2 = 1) ∨ (r % 2 = 1 ∧ r ≤ c)))

def rightEdge (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 1 < n ∧ c = n)

def penultimateEdge (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r + 1 = n ∧ c = n)

def bottomRight (n r c : ℤ) : Bool :=
  decide (r = n ∧ c % 4 = 1 ∧ c < n ∧ (n % 2 = 1 ∨ c + 1 < n))

def bottomLeft (n r c : ℤ) : Bool :=
  decide (r = n ∧ c % 4 = 3 ∧ (n % 2 = 1 ∨ c + 1 < n))

def bottomCorner (n r c : ℤ) : Bool :=
  decide (r = n ∧ c = n ∧ n % 4 = 1)

def vertical (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ c % 2 = 1 ∧ c ≤ r ∧ (r + 2 < n ∨ (c % 4 = 3 ∧ c + 2 < n)))

def bottomVertical (n r c : ℤ) : Bool :=
  decide (r + 2 = n ∧ n % 2 = 1 ∧ c % 2 = 1 ∧ c ≤ r ∧ (c % 4 = 1 ∨ c + 2 = n))

def horizontal (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ r < c ∧ c % 2 = 0 ∧ c + 2 < n)

def horizontalEnd (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ r < c ∧ c % 2 = 0 ∧ c + 2 = n)

def oddReturn (n r c : ℤ) : Bool :=
  decide (n % 2 = 1 ∧ r % 2 = 1 ∧ r + 2 < n ∧ c = n)

def oddFinish (n r c : ℤ) : Bool :=
  decide (n % 2 = 1 ∧ r + 2 = n ∧ c = n)

def penultimateUp (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r + 1 = n ∧ c % 4 = 3 ∧ c + 3 < n)

def penultimateRight (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 1 = n ∧ c + 3 = n)

def penultimateReturn (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 1 = n ∧ c + 1 = n)

def penultimateLeft (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r + 1 = n ∧ c + 1 = n)

def bottomUp (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r = n ∧ c % 4 = 3 ∧ c + 2 < n)

def bottomAdvance (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r = n ∧ c + 3 = n)

def evenFinishFour (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r + 3 = n ∧ c + 3 = n)

def evenFinishTwo (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 3 = n ∧ c + 3 = n)

def capture (n s r c : ℤ) : Option Capture :=
    if s = 1 ∧ downRight n r c then some ⟨(r, c), (r + 1, c + 1), (r + 1, c + 1)⟩ else
    if s = 1 ∧ rightEdge n r c then some ⟨(r, c), (r + 1, c), (r, c - 1)⟩ else
    if s = 1 ∧ penultimateEdge n r c then some ⟨(r, c), (r + 1, c - 1), (r + 1, c - 1)⟩ else
    if s = 1 ∧ bottomRight n r c then some ⟨(r, c), (r, c + 1), (r - 1, c)⟩ else
    if s = 1 ∧ bottomLeft n r c then some ⟨(r, c), (r, c - 1), (r, c - 2)⟩ else
    if s = 1 ∧ bottomCorner n r c then some ⟨(r, c), (r, c - 1), (r - 1, c - 2)⟩ else
    if s = 2 ∧ vertical n r c then some ⟨(r + 1, c + 1), (r + 2, c + 1), (r + 1, c)⟩ else
    if s = 2 ∧ bottomVertical n r c then some ⟨(r + 1, c + 1), (r + 2, c + 1), (r + 2, c + 2)⟩ else
    if s = 2 ∧ horizontal n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 1)⟩ else
    if s = 2 ∧ horizontalEnd n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 2)⟩ else
    if s = 2 ∧ oddReturn n r c then some ⟨(r + 1, c), (r + 1, c - 1), (r, c - 3)⟩ else
    if s = 2 ∧ oddFinish n r c then some ⟨(r + 1, c), (r + 2, c - 1), (r, c - 2)⟩ else
    if s = 2 ∧ penultimateUp n r c then some ⟨(r + 1, c + 1), (r, c + 1), (r - 2, c)⟩ else
    if s = 2 ∧ penultimateRight n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 3)⟩ else
    if s = 2 ∧ penultimateReturn n r c then some ⟨(r + 1, c + 1), (r + 1, c), (r, c - 2)⟩ else
    if s = 2 ∧ penultimateLeft n r c then some ⟨(r + 1, c + 1), (r + 1, c), (r, c + 1)⟩ else
    if s = 2 ∧ bottomUp n r c then some ⟨(r, c - 1), (r - 1, c - 1), (r - 3, c - 2)⟩ else
    if s = 2 ∧ bottomAdvance n r c then some ⟨(r, c + 1), (r, c + 2), (r - 1, c + 2)⟩ else
    if s = 3 ∧ evenFinishFour n r c then some ⟨(r + 2, c + 1), (r + 3, c + 2), (r + 3, c)⟩ else
    if s = 3 ∧ evenFinishTwo n r c then some ⟨(r + 2, c + 1), (r + 3, c + 2), (r + 2, c + 2)⟩ else
    none

/-- The king born at (r,c) was taken before the indicated turn. Inverting each branch only requires translating by its fixed victim offset. -/
def dead (n t i j r c : ℤ) : Bool :=
  (inBoard n (r - 1) (c - 1) && downRight n (r - 1) (c - 1) && before 1 (r - 1) (c - 1) t i j) ||
  (inBoard n r (c + 1) && rightEdge n r (c + 1) && before 1 r (c + 1) t i j) ||
  (inBoard n (r - 1) (c + 1) && penultimateEdge n (r - 1) (c + 1) && before 1 (r - 1) (c + 1) t i j) ||
  (inBoard n (r + 1) c && bottomRight n (r + 1) c && before 1 (r + 1) c t i j) ||
  (inBoard n r (c + 2) && bottomLeft n r (c + 2) && before 1 r (c + 2) t i j) ||
  (inBoard n (r + 1) (c + 2) && bottomCorner n (r + 1) (c + 2) && before 1 (r + 1) (c + 2) t i j) ||
  (inBoard n (r - 1) c && vertical n (r - 1) c && before 2 (r - 1) c t i j) ||
  (inBoard n (r - 2) (c - 2) && bottomVertical n (r - 2) (c - 2) && before 2 (r - 2) (c - 2) t i j) ||
  (inBoard n r (c - 1) && horizontal n r (c - 1) && before 2 r (c - 1) t i j) ||
  (inBoard n r (c - 2) && horizontalEnd n r (c - 2) && before 2 r (c - 2) t i j) ||
  (inBoard n r (c + 3) && oddReturn n r (c + 3) && before 2 r (c + 3) t i j) ||
  (inBoard n r (c + 2) && oddFinish n r (c + 2) && before 2 r (c + 2) t i j) ||
  (inBoard n (r + 2) c && penultimateUp n (r + 2) c && before 2 (r + 2) c t i j) ||
  (inBoard n r (c - 3) && penultimateRight n r (c - 3) && before 2 r (c - 3) t i j) ||
  (inBoard n r (c + 2) && penultimateReturn n r (c + 2) && before 2 r (c + 2) t i j) ||
  (inBoard n r (c - 1) && penultimateLeft n r (c - 1) && before 2 r (c - 1) t i j) ||
  (inBoard n (r + 3) (c + 2) && bottomUp n (r + 3) (c + 2) && before 2 (r + 3) (c + 2) t i j) ||
  (inBoard n (r + 1) (c - 2) && bottomAdvance n (r + 1) (c - 2) && before 2 (r + 1) (c - 2) t i j) ||
  (inBoard n (r - 3) c && evenFinishFour n (r - 3) c && before 3 (r - 3) c t i j) ||
  (inBoard n (r - 2) (c - 2) && evenFinishTwo n (r - 2) (c - 2) && before 3 (r - 2) (c - 2) t i j)

/-- Most recent landing square before turn (t,i,j), or its original square. -/
def landing (n t i j r c : ℤ) : Point :=
    if evenFinishTwo n r c ∧ before 3 r c t i j then (r + 3, c + 2) else
    if evenFinishFour n r c ∧ before 3 r c t i j then (r + 3, c + 2) else
    if bottomAdvance n r c ∧ before 2 r c t i j then (r, c + 2) else
    if bottomUp n r c ∧ before 2 r c t i j then (r - 1, c - 1) else
    if penultimateLeft n r c ∧ before 2 r c t i j then (r + 1, c) else
    if penultimateReturn n r c ∧ before 2 r c t i j then (r + 1, c) else
    if penultimateRight n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if penultimateUp n r c ∧ before 2 r c t i j then (r, c + 1) else
    if oddFinish n r c ∧ before 2 r c t i j then (r + 2, c - 1) else
    if oddReturn n r c ∧ before 2 r c t i j then (r + 1, c - 1) else
    if horizontalEnd n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if horizontal n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if bottomVertical n r c ∧ before 2 r c t i j then (r + 2, c + 1) else
    if vertical n r c ∧ before 2 r c t i j then (r + 2, c + 1) else
    if bottomCorner n r c ∧ before 1 r c t i j then (r, c - 1) else
    if bottomLeft n r c ∧ before 1 r c t i j then (r, c - 1) else
    if bottomRight n r c ∧ before 1 r c t i j then (r, c + 1) else
    if penultimateEdge n r c ∧ before 1 r c t i j then (r + 1, c - 1) else
    if rightEdge n r c ∧ before 1 r c t i j then (r + 1, c) else
    if downRight n r c ∧ before 1 r c t i j then (r + 1, c + 1) else
    (r,c)

/-- Position just before turn (t,i,j). -/
def position (n t i j r c : ℤ) : Option Point :=
  if dead n t i j r c then none else some (landing n t i j r c)

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def onI (n r c : ℤ) : Prop := 1 ≤ r ∧ r ≤ n ∧ 1 ≤ c ∧ c ≤ n

def lexI (u v : Point) : Prop := u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2

def touch (a b : Option Point) : Prop :=
  match a, b with
  | some p, some q => |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1
  | _, _ => False

def adjacent (n s r c x y : ℤ) : Prop :=
  (x,y) ≠ (r,c) ∧ touch (position n s r c r c) (position n s r c x y)

def W (n : ℤ) : Point :=
  if n % 2 = 1 then (n-2,n) else if n % 4 = 2 then (n,n-3) else (n,n-5)

def InitClaim : Prop := ∀ n x y : ℤ, 5 ≤ n → onI n x y →
  position n 1 1 1 x y = some (x,y)

def RowClaim : Prop := ∀ n s r x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → 1 ≤ r → r ≤ n → onI n x y →
  position n s r (n+1) x y = position n s (r+1) 1 x y

def SweepClaim : Prop := ∀ n s x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → onI n x y →
  position n s (n+1) 1 x y = position n (s+1) 1 1 x y

def MoveClaim : Prop := ∀ n s r c x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → onI n r c → onI n x y →
  match capture n s r c with
  | none => ¬ adjacent n s r c x y ∧ position n s r (c+1) x y = position n s r c x y
  | some e =>
    onI n e.victim.1 e.victim.2 ∧ e.victim ≠ (r,c) ∧
    position n s r c r c = some e.source ∧ position n s r c e.victim.1 e.victim.2 = some e.dest ∧
    touch (some e.source) (some e.dest) ∧ (adjacent n s r c x y → lexI (x,y) e.victim) ∧
    position n s r (c+1) x y =
      if (x,y) = e.victim then none else if (x,y) = (r,c) then some e.dest else position n s r c x y

def SeparatedClaim : Prop := ∀ n r c x y : ℤ, 5 ≤ n → onI n r c → onI n x y →
  (x,y) ≠ (r,c) → ¬ touch (position n 4 1 1 r c) (position n 4 1 1 x y)

def WinnerClaim : Prop := ∀ n x y : ℤ, 5 ≤ n → onI n x y →
  (position n 4 1 1 (W n).1 (W n).2).isSome = true ∧
  ((position n 4 1 1 x y).isSome = true → lexI (x,y) (W n))

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem ue_pattern0 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : downRight n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), (c + 1)),((r + 1), (c + 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), (c + 1)) := by
  have h := hg
  simp only [downRight, inBoard, decide_eq_true_eq] at h _hon
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h1, h2, h3, h4, h5]

theorem ue_pattern1 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : rightEdge n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), c),(r, (c - 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [rightEdge, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h2, h3, h4, h5]

theorem ue_pattern2 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateEdge n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), (c - 1)),((r + 1), (c - 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), (c - 1)) := by
  have h := hg
  simp only [penultimateEdge, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h3, h4, h5]

theorem ue_pattern3 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomRight n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c + 1)),((r - 1), c)⟩ ∧
    landing n 1 r (c+1) r c = (r, (c + 1)) := by
  have h := hg
  simp only [bottomRight, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h4, h5]

theorem ue_pattern4 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomLeft n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c - 1)),(r, (c - 2))⟩ ∧
    landing n 1 r (c+1) r c = (r, (c - 1)) := by
  have h := hg
  simp only [bottomLeft, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h3, h5]

theorem ue_pattern5 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomCorner n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c - 1)),((r - 1), (c - 2))⟩ ∧
    landing n 1 r (c+1) r c = (r, (c - 1)) := by
  have h := hg
  simp only [bottomCorner, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h3, h4]

theorem ue_pattern6 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : vertical n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 2), (c + 1)),((r + 1), c)⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c + 1)) := by
  have h := hg
  simp only [vertical, inBoard, decide_eq_true_eq] at h _hon
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern7 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomVertical n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 2), (c + 1)),((r + 2), (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c + 1)) := by
  have h := hg
  simp only [bottomVertical, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern8 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : horizontal n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 1))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [horizontal, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern9 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : horizontalEnd n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [horizontalEnd, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern10 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : oddReturn n r c = true) :
    capture n 2 r c = some ⟨((r + 1), c),((r + 1), (c - 1)),(r, (c - 3))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c - 1)) := by
  have h := hg
  simp only [oddReturn, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern11 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : oddFinish n r c = true) :
    capture n 2 r c = some ⟨((r + 1), c),((r + 2), (c - 1)),(r, (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c - 1)) := by
  have h := hg
  simp only [oddFinish, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17]

theorem ue_pattern12 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateUp n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),(r, (c + 1)),((r - 2), c)⟩ ∧
    landing n 2 r (c+1) r c = (r, (c + 1)) := by
  have h := hg
  simp only [penultimateUp, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h13, h14, h15, h16, h17]

theorem ue_pattern13 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateRight n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 3))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [penultimateRight, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h14, h15, h16, h17]

theorem ue_pattern14 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateReturn n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), c),(r, (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [penultimateReturn, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h15, h16, h17]

theorem ue_pattern15 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateLeft n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), c),(r, (c + 1))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [penultimateLeft, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16, h17]

theorem ue_pattern16 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomUp n r c = true) :
    capture n 2 r c = some ⟨(r, (c - 1)),((r - 1), (c - 1)),((r - 3), (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r - 1), (c - 1)) := by
  have h := hg
  simp only [bottomUp, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17]

theorem ue_pattern17 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomAdvance n r c = true) :
    capture n 2 r c = some ⟨(r, (c + 1)),(r, (c + 2)),((r - 1), (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = (r, (c + 2)) := by
  have h := hg
  simp only [bottomAdvance, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem ue_pattern18 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : evenFinishFour n r c = true) :
    capture n 3 r c = some ⟨((r + 2), (c + 1)),((r + 3), (c + 2)),((r + 3), c)⟩ ∧
    landing n 3 r (c+1) r c = ((r + 3), (c + 2)) := by
  have h := hg
  simp only [evenFinishFour, inBoard, decide_eq_true_eq] at h _hon
  have h19 : evenFinishTwo n r c = false := by
    simp only [evenFinishTwo, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h19]

theorem ue_pattern19 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : evenFinishTwo n r c = true) :
    capture n 3 r c = some ⟨((r + 2), (c + 1)),((r + 3), (c + 2)),((r + 2), (c + 2))⟩ ∧
    landing n 3 r (c+1) r c = ((r + 3), (c + 2)) := by
  have h := hg
  simp only [evenFinishTwo, inBoard, decide_eq_true_eq] at h _hon
  have h18 : evenFinishFour n r c = false := by
    simp only [evenFinishFour, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h18]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def ue_now (n s r c x y : ℤ) : Bool :=
  (inBoard n (x - 1) (y - 1) && downRight n (x - 1) (y - 1) && decide (1=s ∧ (x - 1)=r ∧ (y - 1)=c)) ||
  (inBoard n x (y + 1) && rightEdge n x (y + 1) && decide (1=s ∧ x=r ∧ (y + 1)=c)) ||
  (inBoard n (x - 1) (y + 1) && penultimateEdge n (x - 1) (y + 1) && decide (1=s ∧ (x - 1)=r ∧ (y + 1)=c)) ||
  (inBoard n (x + 1) y && bottomRight n (x + 1) y && decide (1=s ∧ (x + 1)=r ∧ y=c)) ||
  (inBoard n x (y + 2) && bottomLeft n x (y + 2) && decide (1=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 1) (y + 2) && bottomCorner n (x + 1) (y + 2) && decide (1=s ∧ (x + 1)=r ∧ (y + 2)=c)) ||
  (inBoard n (x - 1) y && vertical n (x - 1) y && decide (2=s ∧ (x - 1)=r ∧ y=c)) ||
  (inBoard n (x - 2) (y - 2) && bottomVertical n (x - 2) (y - 2) && decide (2=s ∧ (x - 2)=r ∧ (y - 2)=c)) ||
  (inBoard n x (y - 1) && horizontal n x (y - 1) && decide (2=s ∧ x=r ∧ (y - 1)=c)) ||
  (inBoard n x (y - 2) && horizontalEnd n x (y - 2) && decide (2=s ∧ x=r ∧ (y - 2)=c)) ||
  (inBoard n x (y + 3) && oddReturn n x (y + 3) && decide (2=s ∧ x=r ∧ (y + 3)=c)) ||
  (inBoard n x (y + 2) && oddFinish n x (y + 2) && decide (2=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 2) y && penultimateUp n (x + 2) y && decide (2=s ∧ (x + 2)=r ∧ y=c)) ||
  (inBoard n x (y - 3) && penultimateRight n x (y - 3) && decide (2=s ∧ x=r ∧ (y - 3)=c)) ||
  (inBoard n x (y + 2) && penultimateReturn n x (y + 2) && decide (2=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n x (y - 1) && penultimateLeft n x (y - 1) && decide (2=s ∧ x=r ∧ (y - 1)=c)) ||
  (inBoard n (x + 3) (y + 2) && bottomUp n (x + 3) (y + 2) && decide (2=s ∧ (x + 3)=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 1) (y - 2) && bottomAdvance n (x + 1) (y - 2) && decide (2=s ∧ (x + 1)=r ∧ (y - 2)=c)) ||
  (inBoard n (x - 3) y && evenFinishFour n (x - 3) y && decide (3=s ∧ (x - 3)=r ∧ y=c)) ||
  (inBoard n (x - 2) (y - 2) && evenFinishTwo n (x - 2) (y - 2) && decide (3=s ∧ (x - 2)=r ∧ (y - 2)=c))

theorem ue_before (a u v s r c : ℤ) : before a u v s r (c+1) =
    (before a u v s r c || decide (a=s ∧ u=r ∧ v=c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [before,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem ue_dead (n s r c x y : ℤ) : dead n s r (c+1) x y =
    (dead n s r c x y || ue_now n s r c x y) := by
  unfold dead ue_now
  simp only [ue_before,Bool.and_or_distrib_left]
  ac_rfl

theorem ue_now_sound {n s r c x y : ℤ} (hn : 5 ≤ n) (h : ue_now n s r c x y = true) :
    ∃ e, capture n s r c = some e ∧ e.victim = (x,y) := by
  simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] at h
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19
  · rcases h0 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern0 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h1 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern1 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h2 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern2 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h3 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern3 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h4 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern4 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h5 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern5 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h6 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern6 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h7 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern7 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h8 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern8 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h9 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern9 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h10 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern10 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h11 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern11 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h12 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern12 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h13 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern13 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h14 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern14 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h15 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern15 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h16 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern16 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h17 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern17 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h18 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern18 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h19 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern19 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega

theorem ue_now_complete {n s r c x y : ℤ} {e : Capture} (hb : inBoard n r c = true)
    (h : capture n s r c = some e) (hv : e.victim = (x,y)) : ue_now n s r c x y = true := by
  unfold capture at h
  by_cases hg : s = 1 ∧ downRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 1 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), (c - 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : (y + 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 2 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 3 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 4 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 5 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ vertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 6 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 2), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 2) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 7 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontal n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 8 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 9 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 3)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 3) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 10 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 11 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 2), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 2) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 12 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 3)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 3) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 13 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 14 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 15 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 3), (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 3) = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 16 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 17 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 3), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 3) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 18 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 2), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 2) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 19 right
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  contradiction

theorem ue_landing_act {n s r c : ℤ} {e : Capture} (hn : 5 ≤ n) (hb : inBoard n r c = true)
    (h : capture n s r c = some e) : landing n s r (c+1) r c = e.dest := by
  unfold capture at h
  by_cases hg : s = 1 ∧ downRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood0⟩ := hg
    subst s
    cases h
    exact (ue_pattern0 hn hb hgood0).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood1⟩ := hg
    subst s
    cases h
    exact (ue_pattern1 hn hb hgood1).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood2⟩ := hg
    subst s
    cases h
    exact (ue_pattern2 hn hb hgood2).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood3⟩ := hg
    subst s
    cases h
    exact (ue_pattern3 hn hb hgood3).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood4⟩ := hg
    subst s
    cases h
    exact (ue_pattern4 hn hb hgood4).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood5⟩ := hg
    subst s
    cases h
    exact (ue_pattern5 hn hb hgood5).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ vertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood6⟩ := hg
    subst s
    cases h
    exact (ue_pattern6 hn hb hgood6).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood7⟩ := hg
    subst s
    cases h
    exact (ue_pattern7 hn hb hgood7).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontal n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood8⟩ := hg
    subst s
    cases h
    exact (ue_pattern8 hn hb hgood8).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood9⟩ := hg
    subst s
    cases h
    exact (ue_pattern9 hn hb hgood9).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood10⟩ := hg
    subst s
    cases h
    exact (ue_pattern10 hn hb hgood10).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood11⟩ := hg
    subst s
    cases h
    exact (ue_pattern11 hn hb hgood11).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood12⟩ := hg
    subst s
    cases h
    exact (ue_pattern12 hn hb hgood12).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood13⟩ := hg
    subst s
    cases h
    exact (ue_pattern13 hn hb hgood13).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood14⟩ := hg
    subst s
    cases h
    exact (ue_pattern14 hn hb hgood14).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood15⟩ := hg
    subst s
    cases h
    exact (ue_pattern15 hn hb hgood15).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood16⟩ := hg
    subst s
    cases h
    exact (ue_pattern16 hn hb hgood16).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood17⟩ := hg
    subst s
    cases h
    exact (ue_pattern17 hn hb hgood17).2
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood18⟩ := hg
    subst s
    cases h
    exact (ue_pattern18 hn hb hgood18).2
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood19⟩ := hg
    subst s
    cases h
    exact (ue_pattern19 hn hb hgood19).2
  rw [if_neg hg] at h
  contradiction

theorem ue_unchanged_landing {n s r c x y : ℤ} (hn : 5 ≤ n) (hb : inBoard n x y = true)
    (h : capture n s r c = none ∨ (x,y) ≠ (r,c)) :
    landing n s r (c+1) x y = landing n s r c x y := by
  have he (a : ℤ) (g : Bool) (hg : g = true → ∃ e, capture n a x y = some e) :
      (g = true ∧ before a x y s r (c+1) = true) ↔ (g = true ∧ before a x y s r c = true) := by
    rw [ue_before,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h1,h2|⟨rfl,rfl,rfl⟩⟩
      · exact ⟨h1,h2⟩
      · have ⟨e,ha⟩ := hg h1
        rcases h with h|h
        · simp [h] at ha
        · exact False.elim (h rfl)
    · rintro ⟨h1,h2⟩
      exact ⟨h1,Or.inl h2⟩
  unfold landing
  simp only [
    he 1 _ (fun h => ⟨_,(ue_pattern0 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern1 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern2 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern3 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern4 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern5 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern6 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern7 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern8 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern9 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern10 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern11 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern12 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern13 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern14 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern15 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern16 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern17 hn hb h).1⟩),
    he 3 _ (fun h => ⟨_,(ue_pattern18 hn hb h).1⟩),
    he 3 _ (fun h => ⟨_,(ue_pattern19 hn hb h).1⟩)]

theorem update_general {n s r c x y : ℤ} (hn : 5 ≤ n) (hb : inBoard n r c = true)
    (hx : inBoard n x y = true)
    (alive : ∀ e, capture n s r c = some e → (position n s r c r c).isSome = true) :
    position n s r (c+1) x y = match capture n s r c with
      | none => position n s r c x y
      | some e => if (x,y) = e.victim then none else if (x,y) = (r,c) then some e.dest else position n s r c x y := by
  cases hcap : capture n s r c with
  | none =>
    have h0 : ue_now n s r c x y = false := by
      cases he : ue_now n s r c x y with
      | false => rfl
      | true =>
        have ⟨_,hp,_⟩ := ue_now_sound hn he
        simp [hcap] at hp
    simp only [position,ue_dead,h0,Bool.or_false,ue_unchanged_landing hn hx (Or.inl hcap)]
  | some e =>
    by_cases hv : (x,y) = e.victim
    · have h1 := ue_now_complete hb hcap hv.symm
      simp only [position,ue_dead,h1,Bool.or_true,if_true,hv]
    · have h0 : ue_now n s r c x y = false := by
        cases he : ue_now n s r c x y with
        | false => rfl
        | true =>
          obtain ⟨v,hp,heq⟩ := ue_now_sound hn he
          rw [hcap] at hp
          cases hp
          exact False.elim (hv heq.symm)
      by_cases hi : (x,y) = (r,c)
      · obtain ⟨hr,hc⟩ := Prod.mk.inj hi
        subst r c
        have ha := alive e hcap
        simp only [position] at ha
        cases hd : dead n s x y x y with
        | true => simp [hd] at ha
        | false => simp [position,ue_dead,h0,hd,hv,ue_landing_act hn hb hcap]
      · simp only [position,ue_dead,h0,Bool.or_false,if_neg hi,if_neg hv,ue_unchanged_landing hn hx (Or.inr hi)]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem dead_cases (n s r c x y : ℤ) : dead n s r c x y = true ↔
    (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) s r c = true) ∨
    (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) s r c = true) ∨
    (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) s r c = true) ∨
    (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) s r c = true) ∨
    (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) s r c = true) ∨
    (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y s r c = true) ∨
    (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) s r c = true) ∨
    (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) s r c = true) ∨
    (inBoard n x (y - 2) = true ∧ horizontalEnd n x (y - 2) = true ∧ before 2 x (y - 2) s r c = true) ∨
    (inBoard n x (y + 3) = true ∧ oddReturn n x (y + 3) = true ∧ before 2 x (y + 3) s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ oddFinish n x (y + 2) = true ∧ before 2 x (y + 2) s r c = true) ∨
    (inBoard n (x + 2) y = true ∧ penultimateUp n (x + 2) y = true ∧ before 2 (x + 2) y s r c = true) ∨
    (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) s r c = true) ∨
    (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) s r c = true) ∨
    (inBoard n (x + 3) (y + 2) = true ∧ bottomUp n (x + 3) (y + 2) = true ∧ before 2 (x + 3) (y + 2) s r c = true) ∨
    (inBoard n (x + 1) (y - 2) = true ∧ bottomAdvance n (x + 1) (y - 2) = true ∧ before 2 (x + 1) (y - 2) s r c = true) ∨
    (inBoard n (x - 3) y = true ∧ evenFinishFour n (x - 3) y = true ∧ before 3 (x - 3) y s r c = true) ∨
    (inBoard n (x - 2) (y - 2) = true ∧ evenFinishTwo n (x - 2) (y - 2) = true ∧ before 3 (x - 2) (y - 2) s r c = true) := by
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true, or_assoc, and_assoc]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

set_option maxHeartbeats 2000000 in
theorem downRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : downRight n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [downRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem downRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (_hg : downRight n r c = true) :
    position n 1 r c (r + 1) (c + 1) = some ((r + 1), (c + 1)) := by
  simp only [downRight, decide_eq_true_eq] at _hg
  unfold onI at _ho
  have hd : dead n 1 r c (r + 1) (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  have b2 : before 2 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem rightEdgeActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : rightEdge n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [rightEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem rightEdgeVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : rightEdge n r c = true) :
    position n 1 r c r (c - 1) = some ((r + 1), c) := by
  simp only [rightEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r (c - 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 1) 1 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 r (c - 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c - 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c - 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c - 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c - 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r (c - 1) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r (c - 1) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateEdgeActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateEdge n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [penultimateEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem penultimateEdgeVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateEdge n r c = true) :
    position n 1 r c (r + 1) (c - 1) = some ((r + 1), (c - 1)) := by
  simp only [penultimateEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r + 1) (c - 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  have b2 : before 2 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomRight n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomRight n r c = true) :
    position n 1 r c (r - 1) c = some (r, (c + 1)) := by
  simp only [bottomRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r - 1) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) c 1 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) c 1 r c = false := by
    simp [before]
  have b3 : before 3 (r - 1) c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r - 1) c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r - 1) c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r - 1) c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r - 1) c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r - 1) c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r - 1) c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomLeftActor {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : bottomLeft n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomLeft, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomLeftVictim {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : bottomLeft n r c = true) :
    position n 1 r c r (c - 2) = some (r, (c - 1)) := by
  simp only [bottomLeft, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 1 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 1 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 1 r c = false := by
    simp [before]
  have b3 : before 3 r (c - 2) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c - 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c - 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : bottomRight n r (c - 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_pos h3]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomCornerActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomCorner n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomCorner, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomCornerVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomCorner n r c = true) :
    position n 1 r c (r - 1) (c - 2) = some (r, (c - 1)) := by
  simp only [bottomCorner, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r - 1) (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) (c - 2) 1 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) (c - 2) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r - 1) (c - 2) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r - 1) (c - 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r - 1) (c - 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r - 1) (c - 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r - 1) (c - 2) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r - 1) (c - 2) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r - 1) (c - 2) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem verticalActor {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : vertical n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [vertical, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem verticalVictim {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : vertical n r c = true) :
    position n 2 r c (r + 1) c = some ((r + 2), (c + 1)) := by
  simp only [vertical, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 2 r c (r + 1) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) c 2 r c = true := by
    simp [before]
  have b2 : before 2 (r + 1) c 2 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r + 1) c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r + 1) c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r + 1) c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r + 1) c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r + 1) c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r + 1) c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomVerticalActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomVertical n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [bottomVertical, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem bottomVerticalVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomVertical n r c = true) :
    position n 2 r c (r + 2) (c + 2) = some ((r + 2), (c + 1)) := by
  simp only [bottomVertical, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r + 2) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 2) (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r + 2) (c + 2) 2 r c = false := by
    simp [before]
  have b3 : before 3 (r + 2) (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  by_cases h5 : bottomCorner n (r + 2) (c + 2) = true
  · rw [if_pos h5] <;> (first | rfl | (apply Prod.ext <;> dsimp <;> omega))
  rw [if_neg h5]
  simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : bottomLeft n (r + 2) (c + 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_pos h4]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem horizontalActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontal n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [horizontal, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem horizontalVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontal n r c = true) :
    position n 2 r c r (c + 1) = some ((r + 1), (c + 2)) := by
  simp only [horizontal, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 1) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 1) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 1) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c + 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r (c + 1) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r (c + 1) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem horizontalEndActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontalEnd n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [horizontalEnd, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem horizontalEndVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontalEnd n r c = true) :
    position n 2 r c r (c + 2) = some ((r + 1), (c + 2)) := by
  simp only [horizontalEnd, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 2) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c + 2) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r (c + 2) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddReturnActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddReturn n r c = true) :
    position n 2 r c r c = some ((r + 1), c) := by
  simp only [oddReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddReturnVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddReturn n r c = true) :
    position n 2 r c r (c - 3) = some ((r + 1), (c - 1)) := by
  simp only [oddReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 3) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 3) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 3) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 3) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 3) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 3) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 3) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 3) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r (c - 3) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r (c - 3) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r (c - 3) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r (c - 3) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r (c - 3) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : horizontal n r (c - 3) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_pos h8]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem oddFinishActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddFinish n r c = true) :
    position n 2 r c r c = some ((r + 1), c) := by
  simp only [oddFinish, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddFinishVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddFinish n r c = true) :
    position n 2 r c r (c - 2) = some ((r + 2), (c - 1)) := by
  simp only [oddFinish, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r (c - 2) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r (c - 2) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r (c - 2) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r (c - 2) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r (c - 2) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : bottomVertical n r (c - 2) = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_pos h7]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateUpActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateUp n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateUpVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateUp n r c = true) :
    position n 2 r c (r - 2) c = some (r, (c + 1)) := by
  simp only [penultimateUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 2) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 2) c 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 2) c 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 2) c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 2) c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 2) c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r - 2) c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n (r - 2) c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n (r - 2) c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n (r - 2) c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n (r - 2) c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n (r - 2) c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n (r - 2) c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n (r - 2) c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n (r - 2) c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n (r - 2) c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateRight n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateRight n r c = true) :
    position n 2 r c r (c + 3) = some ((r + 1), (c + 2)) := by
  simp only [penultimateRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 3) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 3) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 3) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 3) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 3) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 3) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 3) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : penultimateEdge n r (c + 3) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_pos h2]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateReturnActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateReturn n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateReturnVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateReturn n r c = true) :
    position n 2 r c r (c - 2) = some ((r + 1), c) := by
  simp only [penultimateReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : penultimateRight n r (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_pos h13]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateLeftActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateLeft n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateLeft, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateLeftVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateLeft n r c = true) :
    position n 2 r c r (c + 1) = some ((r + 1), c) := by
  simp only [penultimateLeft, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 1) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 1) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 1) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : penultimateEdge n r (c + 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_pos h2]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomUpActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomUp n r c = true) :
    position n 2 r c r c = some (r, (c - 1)) := by
  simp only [bottomUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_pos h4]

set_option maxHeartbeats 2000000 in
theorem bottomUpVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomUp n r c = true) :
    position n 2 r c (r - 3) (c - 2) = some ((r - 1), (c - 1)) := by
  simp only [bottomUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 3) (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 3) (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 3) (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 3) (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 3) (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 3) (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r - 3) (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n (r - 3) (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n (r - 3) (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n (r - 3) (c - 2) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n (r - 3) (c - 2) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n (r - 3) (c - 2) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n (r - 3) (c - 2) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n (r - 3) (c - 2) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n (r - 3) (c - 2) = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n (r - 3) (c - 2) = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomAdvanceActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomAdvance n r c = true) :
    position n 2 r c r c = some (r, (c + 1)) := by
  simp only [bottomAdvance, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_pos h3]

set_option maxHeartbeats 2000000 in
theorem bottomAdvanceVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomAdvance n r c = true) :
    position n 2 r c (r - 1) (c + 2) = some (r, (c + 2)) := by
  simp only [bottomAdvance, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 1) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) (c + 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 1) (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 1) (c + 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 1) (c + 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : penultimateLeft n (r - 1) (c + 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_pos h15]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem evenFinishFourActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishFour n r c = true) :
    position n 3 r c r c = some ((r + 2), (c + 1)) := by
  simp only [evenFinishFour, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 3 r c = true := by
    simp [before]
  have b2 : before 2 r c 3 r c = true := by
    simp [before]
  have b3 : before 3 r c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n r c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n r c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]

set_option maxHeartbeats 2000000 in
theorem evenFinishFourVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishFour n r c = true) :
    position n 3 r c (r + 3) c = some ((r + 3), (c + 2)) := by
  simp only [evenFinishFour, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c (r + 3) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 3) c 3 r c = true := by
    simp [before]
  have b2 : before 2 (r + 3) c 3 r c = true := by
    simp [before]
  have b3 : before 3 (r + 3) c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : bottomAdvance n (r + 3) c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_pos h17]

set_option maxHeartbeats 2000000 in
theorem evenFinishTwoActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishTwo n r c = true) :
    position n 3 r c r c = some ((r + 2), (c + 1)) := by
  simp only [evenFinishTwo, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 3 r c = true := by
    simp [before]
  have b2 : before 2 r c 3 r c = true := by
    simp [before]
  have b3 : before 3 r c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n r c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n r c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]

set_option maxHeartbeats 2000000 in
theorem evenFinishTwoVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishTwo n r c = true) :
    position n 3 r c (r + 2) (c + 2) = some ((r + 3), (c + 2)) := by
  simp only [evenFinishTwo, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c (r + 2) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 2) (c + 2) 3 r c = true := by
    simp [before]
  have b2 : before 2 (r + 2) (c + 2) 3 r c = true := by
    simp [before]
  have b3 : before 3 (r + 2) (c + 2) 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r + 2) (c + 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r + 2) (c + 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r + 2) (c + 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : penultimateReturn n (r + 2) (c + 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_pos h14]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem priorityAlive0 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive1 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive2 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive3 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive4 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive5 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive6 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive7 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive8 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive9 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 2) = true ∧ horizontalEnd n x (y - 2) = true ∧ before 2 x (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive10 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 3) = true ∧ oddReturn n x (y + 3) = true ∧ before 2 x (y + 3) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive11 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ oddFinish n x (y + 2) = true ∧ before 2 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive12 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 2) y = true ∧ penultimateUp n (x + 2) y = true ∧ before 2 (x + 2) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive13 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive14 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive15 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive16 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 3) (y + 2) = true ∧ bottomUp n (x + 3) (y + 2) = true ∧ before 2 (x + 3) (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive17 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) (y - 2) = true ∧ bottomAdvance n (x + 1) (y - 2) = true ∧ before 2 (x + 1) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive18 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 3) y = true ∧ evenFinishFour n (x - 3) y = true ∧ before 3 (x - 3) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive19 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 2) (y - 2) = true ∧ evenFinishTwo n (x - 2) (y - 2) = true ∧ before 3 (x - 2) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_0 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some (x, y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxRecDepth 6000 in
theorem downRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : downRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r + 1), (c + 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf0_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf0_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf0_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf0_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf0_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf0_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf0_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf0_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf0_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf0_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf0_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf0_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf0_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf0_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf0_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf0_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf0_4 n r c x y hh dist
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf0_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf0_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf0_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf0_0 n r c x y hh dist

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_4 (n r c x y : ℤ)
    (hg : rightEdge n r c = true)
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [before, rightEdge, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_1 (n r c x y : ℤ)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : rightEdge n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, rightEdge, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem rightEdgePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : rightEdge n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) (r, (c - 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf1_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf1_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf1_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf1_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf1_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf1_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf1_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf1_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf1_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf1_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf1_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf1_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf1_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf1_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf1_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf1_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf1_4 n r c x y hg m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf1_3 n r c x y hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf1_2 n r c x y hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf1_1 n r c x y hne hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf1_0 n r c x y hj hg hne hh dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateEdge n r c = true)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem penultimateEdgePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateEdge n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r + 1), (c - 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf2_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf2_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf2_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf2_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf2_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf2_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf2_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf2_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf2_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf2_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf2_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf2_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf2_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf2_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf2_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf2_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf2_4 n r c x y hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf2_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf2_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf2_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf2_0 n r c x y hj hg hh (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_6 (n r c x y : ℤ)
    (hi : onI n r c)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_5 (n r c x y : ℤ)
    (hi : onI n r c)
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_4 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_3 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_2 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), c))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_1 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), c))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, downRight, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomRight n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, c)) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 1 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r - 1), c) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf3_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf3_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf3_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf3_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf3_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf3_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf3_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf3_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf3_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf3_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf3_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf3_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf3_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf3_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf3_6 n r c x y hi m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf3_5 n r c x y hi dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf3_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf3_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf3_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf3_1 n r c x y hg hh dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf3_0 n r c x y hj hg hne dist m0 (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomCorner, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_4 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateEdge, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_2 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_1 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomLeft n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, bottomLeft, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomLeftPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomLeft n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf4_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf4_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf4_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf4_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf4_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf4_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf4_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf4_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf4_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf4_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf4_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf4_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf4_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf4_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf4_6 n r c x y hh dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf4_5 n r c x y hh dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf4_4 n r c x y hg hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf4_3 n r c x y hh dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf4_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf4_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf4_0 n r c x y hj hg hne hh dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_6 (n r c x y : ℤ)
    (hi : onI n r c)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_5 (n r c x y : ℤ)
    (hi : onI n r c)
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_4 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, bottomRight, bottomCorner, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_3 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [before, penultimateEdge, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_2 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_1 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c - 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomCorner n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomCorner, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomCornerPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomCorner n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r - 1), (c - 2)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf5_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf5_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf5_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf5_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf5_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf5_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf5_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf5_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf5_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf5_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf5_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf5_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf5_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf5_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf5_6 n r c x y hi m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf5_5 n r c x y hi dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf5_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf5_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf5_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf5_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf5_0 n r c x y hj hg hne dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_6 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_5 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_4 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_3 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_2 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_1 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, downRight, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    (hh : ¬ lexI (x,y) ((r + 1), c))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, bottomLeft, vertical, abs_le, decide_eq_true_eq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = c ∨ y = (c + 1) ∨ y = (c + 2) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals omega

set_option maxRecDepth 6000 in
theorem verticalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : vertical n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r + 1), c) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf6_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf6_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf6_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf6_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf6_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf6_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf6_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf6_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf6_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf6_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf6_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf6_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf6_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf6_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf6_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf6_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf6_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf6_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf6_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf6_1 n r c x y hg hh dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf6_0 n r c x y hj hg dist m0 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive4 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_17 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_13 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_6 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomCorner, bottomVertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_5 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomLeft, bottomVertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_3 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_0 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomVerticalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomVertical n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r + 2), (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf7_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf7_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf7_18 n r c x y hh dist
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf7_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf7_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf7_15 n r c x y hh dist
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf7_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf7_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf7_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf7_11 n r c x y hh dist
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf7_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf7_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf7_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf7_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf7_6 n r c x y hg hh dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf7_5 n r c x y hg hh dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf7_4 n r c x y hh dist
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf7_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf7_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf7_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf7_0 n r c x y hh dist

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_6 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_5 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_4 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_3 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_2 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontal n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, vertical, horizontal, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem horizontalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : horizontal n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 1)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf8_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf8_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf8_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf8_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf8_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf8_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf8_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf8_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf8_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf8_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf8_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf8_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf8_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf8_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf8_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf8_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf8_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf8_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf8_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf8_1 n r c x y hj hg hh dist (priorityAlive0 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf8_0 n r c x y hj hg dist m0 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_6 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_5 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_4 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_3 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_2 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, rightEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontalEnd n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, vertical, horizontalEnd, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m1 : ¬ (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    (m2 : ¬ (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, penultimateEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem horizontalEndPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : horizontalEnd n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf9_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf9_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf9_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf9_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf9_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf9_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf9_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf9_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf9_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf9_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf9_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf9_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf9_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf9_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf9_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf9_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf9_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf9_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf9_2 n r c x y hg hh dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf9_1 n r c x y hj hg hh dist (priorityAlive0 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf9_0 n r c x y hj hg dist m0 m1 m2 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_18 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_17 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_16 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_15 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_14 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_13 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_10 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, horizontalEnd, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_9 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_8 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_7 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_6 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_5 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_4 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_3 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_2 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, oddReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (d8 : ¬ (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, horizontal, oddReturn, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, y)))
    (m1 : ¬ (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem oddReturnPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : oddReturn n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), c)) (position n 2 r c x y)) : lexI (x,y) (r, (c - 3)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), c)) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf10_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf10_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf10_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf10_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf10_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf10_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf10_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf10_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf10_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf10_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf10_10 n r c x y hg m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf10_9 n r c x y hg hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf10_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf10_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf10_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf10_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf10_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf10_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf10_2 n r c x y hg hne dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf10_1 n r c x y hj hg dist m0 (priorityAlive1 n 2 r c x y hd) (priorityAlive8 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf10_0 n r c x y hj hg dist m1 (priorityAlive0 n 2 r c x y hd) (priorityAlive1 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_18 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_17 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_16 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_15 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_14 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_13 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_10 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, horizontalEnd, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_9 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_8 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomVertical, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_7 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_6 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : oddFinish n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    (d7 : ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) 2 r c = true))
    : False := by
  simp only [inBoard, before, bottomCorner, bottomVertical, oddFinish, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_5 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d7 : ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, bottomLeft, bottomVertical, oddFinish, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_4 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, bottomRight, bottomLeft, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_3 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_2 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, oddFinish, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (d3 : ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y 2 r c = true))
    (d5 : ¬ (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, rightEdge, bottomRight, bottomCorner, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), c)) (some (x, y)))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (m5 : ¬ (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, rightEdge, bottomLeft, bottomCorner, oddFinish, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = (c - 1) ∨ y = c ∨ y = (c + 1) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem oddFinishPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : oddFinish n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), c)) (position n 2 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), c)) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf11_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf11_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf11_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf11_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf11_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf11_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf11_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf11_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf11_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf11_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf11_10 n r c x y hg m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf11_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf11_8 n r c x y hg hh m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf11_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf11_6 n r c x y hn hg m5 (priorityAlive7 n 2 r c x y hd)
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf11_5 n r c x y hj hg m4 (priorityAlive7 n 2 r c x y hd)
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf11_4 n r c x y hj hg m3 (priorityAlive4 n 2 r c x y hd)
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf11_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf11_2 n r c x y hg hne hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf11_1 n r c x y hj hg hh dist m0 (priorityAlive1 n 2 r c x y hd) (priorityAlive3 n 2 r c x y hd) (priorityAlive5 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf11_0 n r c x y hj hg hne dist m4 m5 (priorityAlive0 n 2 r c x y hd) (priorityAlive1 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_18 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_16 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_15 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_14 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_13 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_12 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_11 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_10 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_9 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_8 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_7 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (hh : ¬ lexI (x,y) ((r - 2), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, vertical, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_6 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_5 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_4 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_3 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_2 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateUp n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, vertical, penultimateUp, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, bottomLeft, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateUpPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateUp n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 2), c) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf12_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf12_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf12_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf12_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf12_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf12_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf12_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf12_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf12_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf12_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf12_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf12_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf12_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf12_7 n r c x y hg hh dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf12_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf12_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf12_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf12_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf12_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf12_1 n r c x y hj hg hne dist m0 (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf12_0 n r c x y hj hg dist m0 m3 m4 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_18 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_16 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_6 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_5 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_4 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_3 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_2 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_1 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, bottomRight, bottomLeft, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 3)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf13_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf13_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf13_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf13_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf13_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf13_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf13_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf13_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf13_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf13_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf13_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf13_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf13_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf13_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf13_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf13_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf13_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf13_3 n r c x y hg hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf13_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf13_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf13_0 n r c x y hj hg hh m3 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_18 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_16 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_14 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_13 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_10 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_9 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_8 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_7 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_6 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_5 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_4 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_3 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : penultimateReturn n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 2 r c = true))
    : False := by
  simp only [inBoard, before, penultimateEdge, penultimateRight, penultimateReturn, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_2 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_1 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, downRight, penultimateReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_0 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hj : onI n x y)
    (hg : penultimateReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 2 r c = true))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, penultimateEdge, penultimateRight, penultimateReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = c ∨ y = (c + 1) ∨ y = (c + 2) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem penultimateReturnPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateReturn n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf14_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf14_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf14_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf14_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf14_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf14_15 n r c x y hh dist m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf14_14 n r c x y hg hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf14_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf14_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf14_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf14_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf14_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf14_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf14_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf14_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf14_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf14_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf14_3 n r c x y hn hg m2 (priorityAlive13 n 2 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf14_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf14_1 n r c x y hg hne dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf14_0 n r c x y hn hj hg hne dist (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd) (priorityAlive13 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_15 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_14 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_6 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_5 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_4 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_3 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_2 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_1 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, bottomRight, bottomLeft, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateLeftPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateLeft n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 1)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf15_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf15_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf15_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf15_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf15_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf15_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf15_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf15_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf15_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf15_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf15_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf15_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf15_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf15_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf15_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf15_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf15_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf15_3 n r c x y hg hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf15_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf15_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf15_0 n r c x y hj hg hh m3 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_18 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomUp, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_17 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_16 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_15 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateReturn, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_14 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    (d14 : ¬ (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, penultimateRight, penultimateReturn, bottomUp, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_13 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_12 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_11 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_10 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_9 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_8 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_7 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (hh : ¬ lexI (x,y) ((r - 3), (c - 2)))
    (dist : touch (some (r, (c - 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, vertical, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_6 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_5 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, (c - 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, bottomUp, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_4 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, bottomRight, bottomLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_3 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_2 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d3 : ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, vertical, bottomUp, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, bottomLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomUpPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomUp n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, (c - 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 3), (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, (c - 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf16_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf16_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf16_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf16_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf16_16 n r c x y hg dist m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf16_15 n r c x y hg dist m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf16_14 n r c x y hj hg m13 (priorityAlive14 n 2 r c x y hd)
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf16_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf16_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf16_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf16_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf16_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf16_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf16_7 n r c x y hg hh dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf16_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf16_5 n r c x y hg hne dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf16_4 n r c x y hj hg dist m3 (priorityAlive4 n 2 r c x y hd)
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf16_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf16_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf16_1 n r c x y hj hg dist m0 (priorityAlive3 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf16_0 n r c x y hj hg dist m0 m3 m4 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_18 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_17 (n r c x y : ℤ)
    (dist : touch (some (r, (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 1), y)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_15 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_14 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_13 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_12 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_11 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_10 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_9 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_6 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_5 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_4 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, bottomAdvance, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_3 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomAdvance n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d15 : ¬ (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, penultimateEdge, penultimateLeft, bottomAdvance, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_2 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_1 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomAdvance n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some (x, y)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, penultimateEdge, bottomRight, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomAdvancePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomAdvance n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 1), (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf17_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf17_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf17_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf17_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf17_16 n r c x y hh dist m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf17_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf17_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf17_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf17_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf17_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf17_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf17_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf17_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf17_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf17_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf17_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf17_4 n r c x y hg hne dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf17_3 n r c x y hj hg m2 (priorityAlive15 n 2 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf17_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf17_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf17_0 n r c x y hj hg hh dist m3 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_20 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true))
    : False := by
  simp only [before, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_19 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 3), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_17 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomUp, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_15 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, penultimateReturn, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_14 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, penultimateRight, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_13 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_6 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [before, bottomCorner, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_5 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_4 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : evenFinishFour n r c = true)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 3 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 3 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem evenFinishFourPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : evenFinishFour n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 2), (c + 1))) (position n 3 r c x y)) : lexI (x,y) ((r + 3), c) := by
  by_contra hh
  have hd : dead n 3 r c x y = false := by
    cases h : dead n 3 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 2), (c + 1))) (some (landing n 3 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf18_20 n r c x y hg m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf18_19 n r c x y hh dist
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf18_18 n r c x y hh dist
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf18_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf18_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf18_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf18_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf18_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf18_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf18_11 n r c x y hh dist
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf18_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf18_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf18_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf18_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf18_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf18_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf18_4 n r c x y hg hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf18_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf18_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf18_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf18_0 n r c x y hj hg hh (priorityAlive0 n 3 r c x y hd) (priorityAlive2 n 3 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_20 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 3), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_19 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 3 r c = true))
    : False := by
  simp only [before, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_18 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, bottomAdvance, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_17 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomUp, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_13 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_11 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, oddReturn, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_6 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [before, bottomCorner, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_5 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_4 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomRight, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_3 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : evenFinishTwo n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 3 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 3 r c = true))
    : False := by
  simp only [inBoard, before, penultimateEdge, penultimateRight, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : evenFinishTwo n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some (x, y)))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 3 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 3 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, penultimateEdge, bottomLeft, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem evenFinishTwoPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : evenFinishTwo n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 2), (c + 1))) (position n 3 r c x y)) : lexI (x,y) ((r + 2), (c + 2)) := by
  by_contra hh
  have hd : dead n 3 r c x y = false := by
    cases h : dead n 3 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 2), (c + 1))) (some (landing n 3 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf19_20 n r c x y hh dist
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf19_19 n r c x y hg m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf19_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf19_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf19_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf19_15 n r c x y hh dist
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf19_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf19_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf19_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf19_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf19_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf19_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf19_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf19_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf19_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf19_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf19_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf19_3 n r c x y hn hg m2 (priorityAlive13 n 3 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf19_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf19_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf19_0 n r c x y hj hg hh dist m4 (priorityAlive0 n 3 r c x y hd) (priorityAlive2 n 3 r c x y hd)

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem no_event_cases {n s r c : ℤ} (hp : capture n s r c = none) :
    ¬ (s = 1 ∧ downRight n r c = true) ∧
    ¬ (s = 1 ∧ rightEdge n r c = true) ∧
    ¬ (s = 1 ∧ penultimateEdge n r c = true) ∧
    ¬ (s = 1 ∧ bottomRight n r c = true) ∧
    ¬ (s = 1 ∧ bottomLeft n r c = true) ∧
    ¬ (s = 1 ∧ bottomCorner n r c = true) ∧
    ¬ (s = 2 ∧ vertical n r c = true) ∧
    ¬ (s = 2 ∧ bottomVertical n r c = true) ∧
    ¬ (s = 2 ∧ horizontal n r c = true) ∧
    ¬ (s = 2 ∧ horizontalEnd n r c = true) ∧
    ¬ (s = 2 ∧ oddReturn n r c = true) ∧
    ¬ (s = 2 ∧ oddFinish n r c = true) ∧
    ¬ (s = 2 ∧ penultimateUp n r c = true) ∧
    ¬ (s = 2 ∧ penultimateRight n r c = true) ∧
    ¬ (s = 2 ∧ penultimateReturn n r c = true) ∧
    ¬ (s = 2 ∧ penultimateLeft n r c = true) ∧
    ¬ (s = 2 ∧ bottomUp n r c = true) ∧
    ¬ (s = 2 ∧ bottomAdvance n r c = true) ∧
    ¬ (s = 3 ∧ evenFinishFour n r c = true) ∧
    ¬ (s = 3 ∧ evenFinishTwo n r c = true) := by
  unfold capture at hp
  by_cases h0 : s = 1 ∧ downRight n r c = true
  · rw [if_pos h0] at hp
    contradiction
  rw [if_neg h0] at hp
  by_cases h1 : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos h1] at hp
    contradiction
  rw [if_neg h1] at hp
  by_cases h2 : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos h2] at hp
    contradiction
  rw [if_neg h2] at hp
  by_cases h3 : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos h3] at hp
    contradiction
  rw [if_neg h3] at hp
  by_cases h4 : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos h4] at hp
    contradiction
  rw [if_neg h4] at hp
  by_cases h5 : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos h5] at hp
    contradiction
  rw [if_neg h5] at hp
  by_cases h6 : s = 2 ∧ vertical n r c = true
  · rw [if_pos h6] at hp
    contradiction
  rw [if_neg h6] at hp
  by_cases h7 : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos h7] at hp
    contradiction
  rw [if_neg h7] at hp
  by_cases h8 : s = 2 ∧ horizontal n r c = true
  · rw [if_pos h8] at hp
    contradiction
  rw [if_neg h8] at hp
  by_cases h9 : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos h9] at hp
    contradiction
  rw [if_neg h9] at hp
  by_cases h10 : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos h10] at hp
    contradiction
  rw [if_neg h10] at hp
  by_cases h11 : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos h11] at hp
    contradiction
  rw [if_neg h11] at hp
  by_cases h12 : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos h12] at hp
    contradiction
  rw [if_neg h12] at hp
  by_cases h13 : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos h13] at hp
    contradiction
  rw [if_neg h13] at hp
  by_cases h14 : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos h14] at hp
    contradiction
  rw [if_neg h14] at hp
  by_cases h15 : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos h15] at hp
    contradiction
  rw [if_neg h15] at hp
  by_cases h16 : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos h16] at hp
    contradiction
  rw [if_neg h16] at hp
  by_cases h17 : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos h17] at hp
    contradiction
  rw [if_neg h17] at hp
  by_cases h18 : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos h18] at hp
    contradiction
  rw [if_neg h18] at hp
  by_cases h19 : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos h19] at hp
    contradiction
  rw [if_neg h19] at hp
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

set_option maxHeartbeats 4000000 in
theorem passDead1 {n r c : ℤ} (hn : 5 ≤ n) (ho : onI n r c)
    (hp : capture n 1 r c = none) : dead n 1 r c r c = true := by
  by_contra hd
  rw [dead_cases] at hd
  simp only [not_or] at hd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩ := hd
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19⟩ := no_event_cases hp
  unfold onI at ho
  by_cases h0 : c%2 = 0
  · by_cases h1 : c ≤ r + (0)
    · apply d0
      simp [downRight, before, inBoard]
      omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c = n - 0
        · by_cases h4 : c ≤ r + (1)
          · apply m2
            simp [penultimateEdge]
            omega
          · apply m1
            simp [rightEdge]
            omega
        · apply m0
          simp [downRight]
          omega
  · by_cases h1 : c ≤ r + (0)
    · by_cases h2 : r = n - 0
      · by_cases h3 : c%4 = 1
        · by_cases h4 : c ≤ r + (-2)
          · apply m3
            simp [bottomRight]
            omega
          · by_cases h5 : n%2 = 0
            · apply d2
              simp [penultimateEdge, before, inBoard]
              omega
            · apply m5
              simp [bottomCorner]
              omega
        · by_cases h4 : c = r + (-1)
          · apply d2
            simp [penultimateEdge, before, inBoard]
            omega
          · apply m4
            simp [bottomLeft]
            omega
      · apply m0
        simp [downRight]
        omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c = n - 0
        · apply m1
          simp [rightEdge]
          omega
        · apply m0
          simp [downRight]
          omega

set_option maxHeartbeats 4000000 in
theorem passDead2 {n r c : ℤ} (hn : 5 ≤ n) (ho : onI n r c)
    (hp : capture n 2 r c = none) : dead n 2 r c r c = true := by
  by_contra hd
  rw [dead_cases] at hd
  simp only [not_or] at hd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩ := hd
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19⟩ := no_event_cases hp
  unfold onI at ho
  by_cases h0 : c%2 = 0
  · by_cases h1 : c ≤ r + (0)
    · apply d0
      simp [downRight, before, inBoard]
      omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c ≤ n - 3
        · apply m8
          simp [horizontal]
          omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c = n - 0
            · by_cases h6 : c ≤ r + (1)
              · by_cases h7 : n%4 = 0
                · apply d15
                  simp [penultimateLeft, before, inBoard]
                  omega
                · apply d13
                  simp [penultimateRight, before, inBoard]
                  omega
              · apply d9
                simp [horizontalEnd, before, inBoard]
                omega
            · apply m9
              simp [horizontalEnd]
              omega
          · apply d1
            simp [rightEdge, before, inBoard]
            omega
  · by_cases h1 : c ≤ r + (0)
    · by_cases h2 : r%2 = 0
      · by_cases h3 : r ≤ n - 2
        · apply d6
          simp [vertical, before, inBoard]
          omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-4)
              · apply d4
                simp [bottomLeft, before, inBoard]
                omega
              · by_cases h7 : n%4 = 0
                · apply m17
                  simp [bottomAdvance]
                  omega
                · apply d2
                  simp [penultimateEdge, before, inBoard]
                  omega
            · by_cases h6 : c ≤ r + (-3)
              · apply m16
                simp [bottomUp]
                omega
              · apply d2
                simp [penultimateEdge, before, inBoard]
                omega
          · by_cases h5 : c%4 = 1
            · apply d3
              simp [bottomRight, before, inBoard]
              omega
            · by_cases h6 : c ≤ r + (-3)
              · apply d6
                simp [vertical, before, inBoard]
                omega
              · apply d5
                simp [bottomCorner, before, inBoard]
                omega
      · by_cases h3 : r ≤ n - 2
        · by_cases h4 : r = n - 2
          · by_cases h5 : c%4 = 1
            · apply m7
              simp [bottomVertical]
              omega
            · by_cases h6 : c ≤ r + (-2)
              · apply m6
                simp [vertical]
                omega
              · apply m7
                simp [bottomVertical]
                omega
          · apply m6
            simp [vertical]
            omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-2)
              · apply d3
                simp [bottomRight, before, inBoard]
                omega
              · apply m14
                simp [penultimateReturn]
                omega
            · by_cases h6 : c ≤ r + (-4)
              · apply m12
                simp [penultimateUp]
                omega
              · by_cases h7 : n%4 = 0
                · apply m15
                  simp [penultimateLeft]
                  omega
                · apply m13
                  simp [penultimateRight]
                  omega
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-2)
              · apply d4
                simp [bottomLeft, before, inBoard]
                omega
              · apply d7
                simp [bottomVertical, before, inBoard]
                omega
            · apply d7
              simp [bottomVertical, before, inBoard]
              omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c ≤ n - 2
        · apply d8
          simp [horizontal, before, inBoard]
          omega
        · by_cases h4 : n%2 = 0
          · apply d1
            simp [rightEdge, before, inBoard]
            omega
          · by_cases h5 : c ≤ r + (2)
            · apply m11
              simp [oddFinish]
              omega
            · apply m10
              simp [oddReturn]
              omega

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem final_live (n r c : ℤ) :
    (position n 4 1 1 r c).isSome = true ↔ dead n 4 1 1 r c = false := by
  unfold position
  cases dead n 4 1 1 r c <;> simp

theorem final_dead (n r c : ℤ) : dead n 4 1 1 r c = true ↔
    (inBoard n (r - 1) (c - 1) = true ∧ downRight n (r - 1) (c - 1) = true) ∨
    (inBoard n r (c + 1) = true ∧ rightEdge n r (c + 1) = true) ∨
    (inBoard n (r - 1) (c + 1) = true ∧ penultimateEdge n (r - 1) (c + 1) = true) ∨
    (inBoard n (r + 1) c = true ∧ bottomRight n (r + 1) c = true) ∨
    (inBoard n r (c + 2) = true ∧ bottomLeft n r (c + 2) = true) ∨
    (inBoard n (r + 1) (c + 2) = true ∧ bottomCorner n (r + 1) (c + 2) = true) ∨
    (inBoard n (r - 1) c = true ∧ vertical n (r - 1) c = true) ∨
    (inBoard n (r - 2) (c - 2) = true ∧ bottomVertical n (r - 2) (c - 2) = true) ∨
    (inBoard n r (c - 1) = true ∧ horizontal n r (c - 1) = true) ∨
    (inBoard n r (c - 2) = true ∧ horizontalEnd n r (c - 2) = true) ∨
    (inBoard n r (c + 3) = true ∧ oddReturn n r (c + 3) = true) ∨
    (inBoard n r (c + 2) = true ∧ oddFinish n r (c + 2) = true) ∨
    (inBoard n (r + 2) c = true ∧ penultimateUp n (r + 2) c = true) ∨
    (inBoard n r (c - 3) = true ∧ penultimateRight n r (c - 3) = true) ∨
    (inBoard n r (c + 2) = true ∧ penultimateReturn n r (c + 2) = true) ∨
    (inBoard n r (c - 1) = true ∧ penultimateLeft n r (c - 1) = true) ∨
    (inBoard n (r + 3) (c + 2) = true ∧ bottomUp n (r + 3) (c + 2) = true) ∨
    (inBoard n (r + 1) (c - 2) = true ∧ bottomAdvance n (r + 1) (c - 2) = true) ∨
    (inBoard n (r - 3) c = true ∧ evenFinishFour n (r - 3) c = true) ∨
    (inBoard n (r - 2) (c - 2) = true ∧ evenFinishTwo n (r - 2) (c - 2) = true) := by
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true, before, decide_eq_true_eq, true_or, and_true,
    Int.reduceLT, or_assoc]
  

theorem winning_label_live {n : ℤ} (_hn : 5 ≤ n) :
    (position n 4 1 1 (W n).1 (W n).2).isSome = true := by
  rw [final_live, Bool.eq_false_iff]
  intro h
  rw [final_dead] at h
  simp only [W] at h
  split at h <;> try split at h
  all_goals
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
      omega

theorem winner_no_larger {n x y : ℤ} (hn : 5 ≤ n) (hxy : onI n x y)
    (hl : (position n 4 1 1 x y).isSome = true) : lexI (x,y) (W n) := by
  rw [final_live] at hl
  have h : ¬ dead n 4 1 1 x y = true := by simp [hl]
  rw [final_dead] at h
  simp only [not_or] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  dsimp [onI] at hxy
  unfold lexI W
  by_cases hodd : n % 2 = 1
  · simp only [hodd, if_true]
    by_contra hbad
    by_cases hw0 : y % 2 = 0
    · apply h0
      simp only [inBoard, downRight, decide_eq_true_eq]
      omega
    · by_cases hw1 : x = n
      · by_cases hw2 : y % 4 = 1
        · by_cases hw3 : y = n - 0
          · apply h7
            simp only [inBoard, bottomVertical, decide_eq_true_eq]
            omega
          · apply h4
            simp only [inBoard, bottomLeft, decide_eq_true_eq]
            omega
        · apply h7
          simp only [inBoard, bottomVertical, decide_eq_true_eq]
          omega
      · by_cases hw2 : y % 4 = 1
        · by_cases hw3 : y = n - 0
          · apply h0
            simp only [inBoard, downRight, decide_eq_true_eq]
            omega
          · apply h3
            simp only [inBoard, bottomRight, decide_eq_true_eq]
            omega
        · by_cases hw3 : y = n - 0
          · apply h0
            simp only [inBoard, downRight, decide_eq_true_eq]
            omega
          · by_cases hw4 : y = n - 2
            · apply h5
              simp only [inBoard, bottomCorner, decide_eq_true_eq]
              omega
            · apply h6
              simp only [inBoard, vertical, decide_eq_true_eq]
              omega
  · by_cases htwo : n % 4 = 2
    · simp only [hodd, htwo, if_false, if_true]
      by_contra hbad
      by_cases hw0 : y = n - 1
      · apply h2
        simp only [inBoard, penultimateEdge, decide_eq_true_eq]
        omega
      · apply h0
        simp only [inBoard, downRight, decide_eq_true_eq]
        omega
    · simp only [hodd, htwo, if_false]
      by_contra hbad
      by_cases hw0 : y % 2 = 0
      · apply h0
        simp only [inBoard, downRight, decide_eq_true_eq]
        omega
      · by_cases hw1 : y = n - 1
        · apply h2
          simp only [inBoard, penultimateEdge, decide_eq_true_eq]
          omega
        · apply h18
          simp only [inBoard, evenFinishFour, decide_eq_true_eq]
          omega

theorem boundaryWinner : WinnerClaim := by
  intro n x y hn hxy
  exact ⟨winning_label_live hn, winner_no_larger hn hxy⟩

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def onFinalSquare (n u v : ℤ) : Prop :=
  (v % 2 = 0 ∧ ((u % 2 = 0 ∧ u + 2 ≤ v) ∨ (u % 2 = 1 ∧ v < u)) ∧
     (n % 2 = 0 → u = n-1 → v ≤ n-4) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n) ∨
   (n % 2 = 0 ∧ u = n ∧ v = n-1)

def birthOnFinalSquare (n u v : ℤ) : Point :=
  if n % 2 = 0 ∧ u = n then (n-3,n-3)
  else if n % 2 = 0 ∧ u = n-1 then
    if v % 4 = 2 then (n,v+1) else (n-1,v-1)
  else if u % 2 = 0 then
    (u-1, if n % 2 = 1 ∧ v+1=n then n else v-2)
  else (u-2, if n % 2 = 1 ∧ u=n ∧ v+1=n then n else v-1)

def terminalShape (n r c : ℤ) : Prop :=
  let p := landing n 4 1 1 r c
  onFinalSquare n p.1 p.2 ∧ birthOnFinalSquare n p.1 p.2 = (r,c)

set_option maxHeartbeats 1000000 in
theorem terminalCase0 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : c ≤ r) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase1 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : r % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase2 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = true := by
      simp only [horizontal, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase3 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (_z1 : ¬ c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : r = n - 1) (z7 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))
    simp only [inBoard, penultimateLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase4 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (_z1 : ¬ c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : r = n - 1) (z7 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
    simp only [inBoard, penultimateRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase5 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : ¬ r = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    simp only [inBoard, horizontalEnd, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase6 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = true := by
      simp only [horizontalEnd, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase7 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inl ?_))
    simp only [inBoard, rightEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase8 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
    simp only [inBoard, oddReturn, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase9 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : r ≤ n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    simp only [inBoard, vertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase10 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    simp only [inBoard, bottomLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase11 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ c ≤ n - 4) (z7 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
    simp only [inBoard, evenFinishFour, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase12 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ c ≤ n - 4) (z7 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inl ?_)))
    simp only [inBoard, penultimateEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase13 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (_z5 : ¬ c % 4 = 1) (z6 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inl ?_)))
    simp only [inBoard, penultimateEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase14 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r - 1, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = true := by
      simp only [bottomUp, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase15 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : c % 4 = 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [inBoard, bottomRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase16 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    simp only [inBoard, bottomCorner, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase17 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    simp only [inBoard, vertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase18 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : r ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = false := by
      simp only [bottomVertical, decide_eq_false_iff_not]
      omega
    have g13 : vertical n r c = true := by
      simp only [vertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase19 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : r = n - 1) (z7 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))))))))))))
    simp only [inBoard, evenFinishTwo, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase20 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [inBoard, bottomRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase21 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 3, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = true := by
      simp only [evenFinishFour, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase22 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : ¬ c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    simp only [inBoard, bottomUp, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase23 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = true := by
      simp only [penultimateUp, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase24 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c ≤ n - 4) (z8 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))
    simp only [inBoard, bottomAdvance, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase25 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c ≤ n - 4) (z8 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))
    simp only [inBoard, penultimateReturn, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase26 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 3, c + 2) := by
    have g0 : evenFinishTwo n r c = true := by
      simp only [evenFinishTwo, decide_eq_true_eq]
      omega
    simp [landing, before, g0]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase27 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : ¬ c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))
    simp only [inBoard, penultimateUp, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase28 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (_z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : c % 4 = 1) (z7 : c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    simp only [inBoard, bottomVertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase29 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : c % 4 = 1) (z7 : ¬ c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    simp only [inBoard, bottomLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase30 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : ¬ c % 4 = 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    simp only [inBoard, bottomVertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase31 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : c % 4 = 1) (z7 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
    simp only [inBoard, oddFinish, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase32 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : c % 4 = 1) (z7 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = true := by
      simp only [bottomVertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase33 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : ¬ c % 4 = 1) (z7 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
    simp only [inBoard, oddFinish, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase34 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : ¬ c % 4 = 1) (z7 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = false := by
      simp only [bottomVertical, decide_eq_false_iff_not]
      omega
    have g13 : vertical n r c = true := by
      simp only [vertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase35 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : r % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase36 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : c ≤ n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    simp only [inBoard, horizontal, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase37 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : n % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inl ?_))
    simp only [inBoard, rightEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase38 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : r = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = true := by
      simp only [oddFinish, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase39 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = true := by
      simp only [oddReturn, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

theorem terminalCorrect (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false) :
    terminalShape n r c := by
  by_cases z0 : c % 2 = 0
  · by_cases z1 : c ≤ r
    · exact terminalCase0 n r c hn hxy ha z0 z1
    · by_cases z2 : r % 2 = 0
      · exact terminalCase1 n r c hn hxy ha z0 z1 z2
      · by_cases z3 : c ≤ n - 4
        · exact terminalCase2 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c = n - 0
            · by_cases z6 : r = n - 1
              · by_cases z7 : n % 4 = 0
                · exact terminalCase3 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase4 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · exact terminalCase5 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
            · exact terminalCase6 n r c hn hxy ha z0 z1 z2 z3 z4 z5
          · by_cases z5 : c = n - 1
            · exact terminalCase7 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · exact terminalCase8 n r c hn hxy ha z0 z1 z2 z3 z4 z5
  · by_cases z1 : c ≤ r
    · by_cases z2 : r % 2 = 0
      · by_cases z3 : r ≤ n - 2
        · exact terminalCase9 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c % 4 = 1
            · by_cases z6 : c ≤ n - 4
              · exact terminalCase10 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · by_cases z7 : n % 4 = 0
                · exact terminalCase11 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase12 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
            · by_cases z6 : c = n - 1
              · exact terminalCase13 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · exact terminalCase14 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
          · by_cases z5 : c % 4 = 1
            · exact terminalCase15 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · by_cases z6 : c = n - 2
              · exact terminalCase16 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · exact terminalCase17 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
      · by_cases z3 : r ≤ n - 4
        · exact terminalCase18 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c % 4 = 1
            · by_cases z6 : r = n - 1
              · by_cases z7 : c = n - 1
                · exact terminalCase19 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase20 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · by_cases z7 : c = n - 3
                · exact terminalCase21 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase22 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
            · by_cases z6 : r = n - 1
              · by_cases z7 : c ≤ n - 4
                · exact terminalCase23 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · by_cases z8 : n % 4 = 0
                  · exact terminalCase24 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7 z8
                  · exact terminalCase25 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7 z8
              · by_cases z7 : c = n - 3
                · exact terminalCase26 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase27 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
          · by_cases z5 : r = n - 0
            · by_cases z6 : c % 4 = 1
              · by_cases z7 : c = n - 0
                · exact terminalCase28 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase29 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · exact terminalCase30 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
            · by_cases z6 : c % 4 = 1
              · by_cases z7 : c = n - 2
                · exact terminalCase31 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase32 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · by_cases z7 : c = n - 2
                · exact terminalCase33 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase34 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
    · by_cases z2 : r % 2 = 0
      · exact terminalCase35 n r c hn hxy ha z0 z1 z2
      · by_cases z3 : c ≤ n - 2
        · exact terminalCase36 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · exact terminalCase37 n r c hn hxy ha z0 z1 z2 z3 z4
          · by_cases z5 : r = n - 2
            · exact terminalCase38 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · exact terminalCase39 n r c hn hxy ha z0 z1 z2 z3 z4 z5

theorem distinctFinalSquares {n u v a b : ℤ} (_hn : 5 ≤ n)
    (h : onFinalSquare n u v) (h' : onFinalSquare n a b)
    (hy : |a-u| ≤ 1) (hx : |b-v| ≤ 1) : u = a ∧ v = b := by
  rw [abs_le] at hy hx
  unfold onFinalSquare at h h'
  omega

theorem boundarySeparated : SeparatedClaim := by
  intro n r c x y hn hrc hxy hne
  by_cases hA : dead n 4 1 1 r c = true
  · simp [position, hA, touch]
  by_cases hB : dead n 4 1 1 x y = true
  · have ha := Bool.eq_false_iff.mpr hA
    simp [position, ha, hB, touch]
  have ha := Bool.eq_false_iff.mpr hA
  have hb := Bool.eq_false_iff.mpr hB
  intro ht
  simp only [position, ha, hb, Bool.false_eq_true, ↓reduceIte, touch] at ht
  obtain ⟨a1,a2⟩ := terminalCorrect n r c hn hrc ha
  obtain ⟨b1,b2⟩ := terminalCorrect n x y hn hxy hb
  obtain ⟨h1,h2⟩ := distinctFinalSquares hn a1 b1 ht.1 ht.2
  exact hne (b2.symm.trans (by rw [← h1, ← h2, a2]))


theorem gapThirdMover {n x y : ℤ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    (hxy : onI n x y) (hne : (x,y) ≠ (n-3,n-3)) :
    ¬ touch (position n 4 1 1 x y) (some (n-1,n-2)) := by
  by_cases hd : dead n 4 1 1 x y = true
  · simp [position, hd, touch]
  have ha := Bool.eq_false_iff.mpr hd
  intro ht
  let p := landing n 4 1 1 x y
  have ht' : |(n-1)-p.1| ≤ 1 ∧ |(n-2)-p.2| ≤ 1 := by
    simpa only [position, ha, Bool.false_eq_true, ↓reduceIte, touch, p] using ht
  rcases ht' with ⟨h1,h2⟩
  rw [abs_le] at h1 h2
  obtain ⟨hp, hbirth⟩ := terminalCorrect n x y hn hxy ha
  change onFinalSquare n p.1 p.2 at hp
  have hu : p.1 = n := by unfold onFinalSquare at hp; omega
  change birthOnFinalSquare n p.1 p.2 = (x,y) at hbirth
  apply hne
  simpa [birthOnFinalSquare, heven, hu] using hbirth.symm

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def mover3 (n : ℤ) : Point := (n-3,n-3)
def victim3 (n : ℤ) : Point := if n % 4 = 0 then (n,n-3) else (n-1,n-1)

theorem third_congr {n s r c t i j x y : ℤ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (clock : n%2 = 0 → ((x,y) = mover3 n ∨ (x,y) = victim3 n) →
      before 3 (n-3) (n-3) s r c = before 3 (n-3) (n-3) t i j) :
    position n s r c x y = position n t i j x y := by
  have early (q a b : ℤ) (hq : q ≤ 2) : before q a b s r c = before q a b t i j := by
    simp only [before,show q < s by omega,show q < t by omega,true_or]
  have clocks {a b : ℤ} (h : a+3=n ∧ b+3=n ∧ n%2=0)
      (hx : (x,y) = mover3 n ∨ (x,y) = victim3 n) :
      before 3 a b s r c = before 3 a b t i j := by
    rw [show a = n-3 by omega,show b = n-3 by omega]
    exact clock h.2.2 hx
  have c4 (h : evenFinishFour n (x-3) y = true) :
      before 3 (x-3) y s r c = before 3 (x-3) y t i j := by
    simp only [evenFinishFour,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inr ?_)
    simp only [victim3,h.1,if_true,Prod.mk.injEq]
    omega
  have c2 (h : evenFinishTwo n (x-2) (y-2) = true) :
      before 3 (x-2) (y-2) s r c = before 3 (x-2) (y-2) t i j := by
    simp only [evenFinishTwo,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inr ?_)
    simp only [victim3,if_neg (by omega : n%4 ≠ 0),Prod.mk.injEq]
    omega
  have mover (h : evenFinishFour n x y = true ∨ evenFinishTwo n x y = true) :
      before 3 x y s r c = before 3 x y t i j := by
    simp only [evenFinishFour,evenFinishTwo,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inl ?_)
    simp only [mover3,Prod.mk.injEq]
    omega
  have gate (u v l r' : Bool) (h : v = true → l=r') :
      (u && v && l) = (u && v && r') := by
    cases v <;> simp_all
  have guard (v l r' : Bool) (h : v = true → l=r') :
      (v = true ∧ l = true) ↔ (v = true ∧ r' = true) := by
    cases v <;> simp_all
  have hd : dead n s r c x y = dead n t i j x y := by
    simp only [dead,early 1 _ _ (by decide),early 2 _ _ (by decide),
      gate _ _ _ _ c4, gate _ _ _ _ c2]
  have hl : landing n s r c x y = landing n t i j x y := by
    simp only [landing,early 1 _ _ (by decide),early 2 _ _ (by decide),
      guard _ _ _ (fun h => mover (Or.inl h)),guard _ _ _ (fun h => mover (Or.inr h))]
  simp only [position,hd,hl]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem gapThirdDest {n x y : ℤ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    (hxy : onI n x y) (hne : (x,y) ≠ mover3 n) :
    ¬ touch (position n 4 1 1 x y) (some (n,n-1)) := by
  by_cases hd : dead n 4 1 1 x y = true
  · simp [position, hd, touch]
  have ha := Bool.eq_false_iff.mpr hd
  intro ht
  let p := landing n 4 1 1 x y
  have ht' : |n-p.1| ≤ 1 ∧ |(n-1)-p.2| ≤ 1 := by
    simpa only [position, ha, Bool.false_eq_true, ↓reduceIte, touch, p] using ht
  rcases ht' with ⟨h1,h2⟩
  rw [abs_le] at h1 h2
  obtain ⟨hp,hbirth⟩ := terminalCorrect n x y hn hxy ha
  change onFinalSquare n p.1 p.2 at hp
  have hu : p.1 = n := by unfold onFinalSquare at hp; omega
  change birthOnFinalSquare n p.1 p.2 = (x,y) at hbirth
  apply hne
  simpa [birthOnFinalSquare, mover3, heven, hu] using hbirth.symm

theorem thirdMoverHasEvent {n r c : ℤ} (heven : n%2 = 0) (hm : (r,c) = mover3 n) :
    capture n 3 r c ≠ none := by
  simp only [mover3, Prod.mk.injEq] at hm
  by_cases h4 : n%4 = 0
  · have hg : evenFinishFour n r c = true := by
      simp only [evenFinishFour, decide_eq_true_eq]; omega
    simp [capture, hg]
  · have hf : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]; omega
    have hg : evenFinishTwo n r c = true := by
      simp only [evenFinishTwo, decide_eq_true_eq]; omega
    simp [capture, hf, hg]

theorem passThirdCore {n r c x y : ℤ} (hn : 5 ≤ n) (hrc : onI n r c) (hxy : onI n x y)
    (hp : capture n 3 r c = none)
    (source : n%2 = 0 → position n 3 (n-3) (n-3) (n-3) (n-3) = some (n-1,n-2))
    (target : n%2 = 0 →
      position n 3 (n-3) (n-3) (victim3 n).1 (victim3 n).2 = some (n,n-1)) :
    ¬ adjacent n 3 r c x y := by
  rintro ⟨hneq, ht⟩
  have endGame
      (h : n%2 = 0 → before 3 (n-3) (n-3) 3 r c = true) :
      ∀ u v, position n 3 r c u v = position n 4 1 1 u v := by
    intro u v
    apply third_congr (by decide) (by decide)
    intro hn' _
    rw [h hn']
    simp [before]
  have hs := boundarySeparated n r c x y hn hrc hxy hneq
  by_cases he : n%2 = 0
  · by_cases ha : before 3 (n-3) (n-3) 3 r c = true
    · rw [endGame (fun _ => ha) r c, endGame (fun _ => ha) x y] at ht
      exact hs ht
    have hm : (r,c) ≠ mover3 n := fun eq => thirdMoverHasEvent he eq hp
    have hv : (r,c) ≠ victim3 n := by
      intro hv
      apply ha
      simp only [before, decide_eq_true_eq]
      refine Or.inr ⟨True.intro, Or.inl ?_⟩
      have hx := congrArg Prod.fst hv
      unfold victim3 at hx
      split at hx <;> dsimp at hx <;> omega
    have ordinary (u v : ℤ) (h₁ : (u,v) ≠ mover3 n) (h₂ : (u,v) ≠ victim3 n) :
        position n 3 r c u v = position n 4 1 1 u v := by
      apply third_congr (by decide) (by decide)
      intro _ hk
      exact False.elim (hk.elim h₁ h₂)
    have early (u v : ℤ) : position n 3 r c u v = position n 3 (n-3) (n-3) u v := by
      apply third_congr (by decide) (by decide)
      intro _ _
      rw [Bool.eq_false_iff.mpr ha]
      simp [before]
    rw [ordinary r c hm hv] at ht
    by_cases hm' : (x,y) = mover3 n
    · rcases Prod.mk.inj hm' with ⟨hx,hy⟩
      rw [early x y, hx, hy, source he] at ht
      exact gapThirdMover hn he hrc hm ht
    by_cases hv' : (x,y) = victim3 n
    · have hx := congrArg Prod.fst hv'
      have hy := congrArg Prod.snd hv'
      change x = (victim3 n).1 at hx
      change y = (victim3 n).2 at hy
      rw [early x y, hx, hy, target he] at ht
      exact gapThirdDest hn he hrc hm ht
    rw [ordinary x y hm' hv'] at ht
    exact hs ht
  · rw [endGame (fun a => False.elim (he a)) r c,
        endGame (fun a => False.elim (he a)) x y] at ht
    exact hs ht

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem passThird {n r c x y : ℤ} (hn : 5 ≤ n) (hrc : onI n r c) (hxy : onI n x y)
    (hp : capture n 3 r c = none) : ¬ adjacent n 3 r c x y := by
  have ho : onI n (n-3) (n-3) := by unfold onI; omega
  have sum1 : n-3+1 = n-2 := by omega
  have sum2 : n-3+2 = n-1 := by omega
  have sum3 : n-3+3 = n := by omega
  apply passThirdCore hn hrc hxy hp
  · intro he
    by_cases h4 : n % 4 = 0
    · have g : evenFinishFour n (n-3) (n-3) = true := by simp [evenFinishFour, h4, sum3]
      simpa only [sum1,sum2] using evenFinishFourActor hn ho g
    · have g : evenFinishTwo n (n-3) (n-3) = true := by
        simp only [evenFinishTwo,decide_eq_true_eq]; omega
      simpa only [sum1,sum2] using evenFinishTwoActor hn ho g
  · intro he
    by_cases h4 : n % 4 = 0
    · have g : evenFinishFour n (n-3) (n-3) = true := by simp [evenFinishFour, h4, sum3]
      simpa only [victim3,h4,if_true,sum2,sum3] using evenFinishFourVictim hn ho g
    · have g : evenFinishTwo n (n-3) (n-3) = true := by
        simp only [evenFinishTwo,decide_eq_true_eq]; omega
      simpa only [victim3,if_neg h4,sum2,sum3] using evenFinishTwoVictim hn ho g

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def EventOK (n s r c : ℤ) (e : Capture) : Prop :=
  onI n e.victim.1 e.victim.2 ∧ e.victim ≠ (r,c) ∧
  position n s r c r c = some e.source ∧ position n s r c e.victim.1 e.victim.2 = some e.dest ∧
  touch (some e.source) (some e.dest) ∧ ∀ x y, onI n x y → adjacent n s r c x y → lexI (x,y) e.victim

theorem makeEventOK {n s r c : ℤ} {e : Capture}
    (ha : position n s r c r c = some e.source)
    (hv : position n s r c e.victim.1 e.victim.2 = some e.dest)
    (hm : ∀ x y, onI n x y → (x,y) ≠ (r,c) → touch (some e.source) (position n s r c x y) → lexI (x,y) e.victim)
    (hon : onI n e.victim.1 e.victim.2) (hne : e.victim ≠ (r,c))
    (ht : touch (some e.source) (some e.dest)) : EventOK n s r c e := by
  refine ⟨hon,hne,ha,hv,ht,?_⟩
  rintro x y hj ⟨hxy,hq⟩
  rw [ha] at hq
  exact hm x y hj hxy hq

set_option maxHeartbeats 1200000 in
theorem eventsOK {n s r c : ℤ} {e : Capture} (hn : 5 ≤ n) (hi : onI n r c)
    (hp : capture n s r c = some e) : EventOK n s r c e := by
  unfold capture at hp
  by_cases h0 : s = 1 ∧ downRight n r c = true
  · rw [if_pos h0] at hp
    have g0 := h0.2
    have hs := h0.1
    subst s
    cases hp
    refine makeEventOK (downRightActor hn hi g0) (downRightVictim hn hi g0)
      (fun x y hj he ht => downRightPriority n r c x y hn hi hj g0 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [downRight,decide_eq_true_eq,onI] at ho g0
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h0] at hp
  by_cases h1 : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos h1] at hp
    have g1 := h1.2
    have hs := h1.1
    subst s
    cases hp
    refine makeEventOK (rightEdgeActor hn hi g1) (rightEdgeVictim hn hi g1)
      (fun x y hj he ht => rightEdgePriority n r c x y hn hi hj g1 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [rightEdge,decide_eq_true_eq,onI] at ho g1
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h1] at hp
  by_cases h2 : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos h2] at hp
    have g2 := h2.2
    have hs := h2.1
    subst s
    cases hp
    refine makeEventOK (penultimateEdgeActor hn hi g2) (penultimateEdgeVictim hn hi g2)
      (fun x y hj he ht => penultimateEdgePriority n r c x y hn hi hj g2 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateEdge,decide_eq_true_eq,onI] at ho g2
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h2] at hp
  by_cases h3 : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos h3] at hp
    have g3 := h3.2
    have hs := h3.1
    subst s
    cases hp
    refine makeEventOK (bottomRightActor hn hi g3) (bottomRightVictim hn hi g3)
      (fun x y hj he ht => bottomRightPriority n r c x y hn hi hj g3 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomRight,decide_eq_true_eq,onI] at ho g3
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h3] at hp
  by_cases h4 : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos h4] at hp
    have g4 := h4.2
    have hs := h4.1
    subst s
    cases hp
    refine makeEventOK (bottomLeftActor hn hi g4) (bottomLeftVictim hn hi g4)
      (fun x y hj he ht => bottomLeftPriority n r c x y hn hi hj g4 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomLeft,decide_eq_true_eq,onI] at ho g4
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h4] at hp
  by_cases h5 : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos h5] at hp
    have g5 := h5.2
    have hs := h5.1
    subst s
    cases hp
    refine makeEventOK (bottomCornerActor hn hi g5) (bottomCornerVictim hn hi g5)
      (fun x y hj he ht => bottomCornerPriority n r c x y hn hi hj g5 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomCorner,decide_eq_true_eq,onI] at ho g5
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h5] at hp
  by_cases h6 : s = 2 ∧ vertical n r c = true
  · rw [if_pos h6] at hp
    have g6 := h6.2
    have hs := h6.1
    subst s
    cases hp
    refine makeEventOK (verticalActor hn hi g6) (verticalVictim hn hi g6)
      (fun x y hj he ht => verticalPriority n r c x y hn hi hj g6 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [vertical,decide_eq_true_eq,onI] at ho g6
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h6] at hp
  by_cases h7 : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos h7] at hp
    have g7 := h7.2
    have hs := h7.1
    subst s
    cases hp
    refine makeEventOK (bottomVerticalActor hn hi g7) (bottomVerticalVictim hn hi g7)
      (fun x y hj he ht => bottomVerticalPriority n r c x y hn hi hj g7 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomVertical,decide_eq_true_eq,onI] at ho g7
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h7] at hp
  by_cases h8 : s = 2 ∧ horizontal n r c = true
  · rw [if_pos h8] at hp
    have g8 := h8.2
    have hs := h8.1
    subst s
    cases hp
    refine makeEventOK (horizontalActor hn hi g8) (horizontalVictim hn hi g8)
      (fun x y hj he ht => horizontalPriority n r c x y hn hi hj g8 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [horizontal,decide_eq_true_eq,onI] at ho g8
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h8] at hp
  by_cases h9 : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos h9] at hp
    have g9 := h9.2
    have hs := h9.1
    subst s
    cases hp
    refine makeEventOK (horizontalEndActor hn hi g9) (horizontalEndVictim hn hi g9)
      (fun x y hj he ht => horizontalEndPriority n r c x y hn hi hj g9 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [horizontalEnd,decide_eq_true_eq,onI] at ho g9
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h9] at hp
  by_cases h10 : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos h10] at hp
    have g10 := h10.2
    have hs := h10.1
    subst s
    cases hp
    refine makeEventOK (oddReturnActor hn hi g10) (oddReturnVictim hn hi g10)
      (fun x y hj he ht => oddReturnPriority n r c x y hn hi hj g10 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [oddReturn,decide_eq_true_eq,onI] at ho g10
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h10] at hp
  by_cases h11 : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos h11] at hp
    have g11 := h11.2
    have hs := h11.1
    subst s
    cases hp
    refine makeEventOK (oddFinishActor hn hi g11) (oddFinishVictim hn hi g11)
      (fun x y hj he ht => oddFinishPriority n r c x y hn hi hj g11 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [oddFinish,decide_eq_true_eq,onI] at ho g11
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h11] at hp
  by_cases h12 : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos h12] at hp
    have g12 := h12.2
    have hs := h12.1
    subst s
    cases hp
    refine makeEventOK (penultimateUpActor hn hi g12) (penultimateUpVictim hn hi g12)
      (fun x y hj he ht => penultimateUpPriority n r c x y hn hi hj g12 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateUp,decide_eq_true_eq,onI] at ho g12
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h12] at hp
  by_cases h13 : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos h13] at hp
    have g13 := h13.2
    have hs := h13.1
    subst s
    cases hp
    refine makeEventOK (penultimateRightActor hn hi g13) (penultimateRightVictim hn hi g13)
      (fun x y hj he ht => penultimateRightPriority n r c x y hn hi hj g13 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateRight,decide_eq_true_eq,onI] at ho g13
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h13] at hp
  by_cases h14 : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos h14] at hp
    have g14 := h14.2
    have hs := h14.1
    subst s
    cases hp
    refine makeEventOK (penultimateReturnActor hn hi g14) (penultimateReturnVictim hn hi g14)
      (fun x y hj he ht => penultimateReturnPriority n r c x y hn hi hj g14 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateReturn,decide_eq_true_eq,onI] at ho g14
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h14] at hp
  by_cases h15 : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos h15] at hp
    have g15 := h15.2
    have hs := h15.1
    subst s
    cases hp
    refine makeEventOK (penultimateLeftActor hn hi g15) (penultimateLeftVictim hn hi g15)
      (fun x y hj he ht => penultimateLeftPriority n r c x y hn hi hj g15 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateLeft,decide_eq_true_eq,onI] at ho g15
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h15] at hp
  by_cases h16 : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos h16] at hp
    have g16 := h16.2
    have hs := h16.1
    subst s
    cases hp
    refine makeEventOK (bottomUpActor hn hi g16) (bottomUpVictim hn hi g16)
      (fun x y hj he ht => bottomUpPriority n r c x y hn hi hj g16 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomUp,decide_eq_true_eq,onI] at ho g16
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h16] at hp
  by_cases h17 : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos h17] at hp
    have g17 := h17.2
    have hs := h17.1
    subst s
    cases hp
    refine makeEventOK (bottomAdvanceActor hn hi g17) (bottomAdvanceVictim hn hi g17)
      (fun x y hj he ht => bottomAdvancePriority n r c x y hn hi hj g17 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomAdvance,decide_eq_true_eq,onI] at ho g17
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h17] at hp
  by_cases h18 : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos h18] at hp
    have g18 := h18.2
    have hs := h18.1
    subst s
    cases hp
    refine makeEventOK (evenFinishFourActor hn hi g18) (evenFinishFourVictim hn hi g18)
      (fun x y hj he ht => evenFinishFourPriority n r c x y hn hi hj g18 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [evenFinishFour,decide_eq_true_eq,onI] at ho g18
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h18] at hp
  by_cases h19 : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos h19] at hp
    have g19 := h19.2
    have hs := h19.1
    subst s
    cases hp
    refine makeEventOK (evenFinishTwoActor hn hi g19) (evenFinishTwoVictim hn hi g19)
      (fun x y hj he ht => evenFinishTwoPriority n r c x y hn hi hj g19 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [evenFinishTwo,decide_eq_true_eq,onI] at ho g19
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h19] at hp
  contradiction

theorem verifiedMove : MoveClaim := by
  intro n s r c x y hn hs ht hi hj
  have hu := update_general (s:=s) (r:=r) (c:=c) (x:=x) (y:=y) hn (by simpa [inBoard,onI] using hi) (by simpa [inBoard,onI] using hj)
    (fun e hp => by rw [(eventsOK hn hi hp).2.2.1]; rfl)
  cases hp : capture n s r c with
  | none =>
    refine ⟨?_,by simpa only [hp] using hu⟩
    have hz : s=1 ∨ s=2 ∨ s=3 := by omega
    rcases hz with h1|h2|h3
    · subst s
      simp [adjacent,position,passDead1 hn hi hp,touch]
    · subst s
      simp [adjacent,position,passDead2 hn hi hp,touch]
    · subst s
      exact passThird hn hi hj hp
  | some e =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := eventsOK hn hi hp
    exact ⟨h1,h2,h3,h4,h5,h6 x y hj,by simpa only [hp] using hu⟩

end OMA.Kings.Trace

namespace OMA.Kings
open OMA.S_oeis_a334559

abbrev Cell := ℕ × ℕ
abbrev Square := ℤ × ℤ
abbrev Board := Cell → Option Square
def On (n : ℕ) (x : Cell) : Prop := x.1 < n ∧ x.2 < n
def LexLE (x y : Cell) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2
def tag (n : ℕ) (x : Cell) : ℕ := x.1*n + x.2 + 1
def decell (n j : ℕ) : Cell := ((j-1)/n, (j-1)%n)
def Adj (b : Board) (i j : Cell) : Prop :=
  j ≠ i ∧ ∃ p q, b i = some p ∧ b j = some q ∧ |q.1-p.1| ≤ 1 ∧ |q.2-p.2| ≤ 1
def Same (n : ℕ) (b c : Board) : Prop := ∀ j, On n j → c j = b j
def Legal (n : ℕ) (i : Cell) (b c : Board) : Prop :=
  ((∀ j, On n j → ¬ Adj b i j) ∧ Same n b c) ∨
  ∃ v, On n v ∧ Adj b i v ∧ (∀ j, On n j → Adj b i j → LexLE j v) ∧
    ∀ j, On n j → c j = if j = v then none else if j = i then b v else b j
def Matches (n : ℕ) (pos : ℕ → Option Square) (b : Board) : Prop :=
  ∀ j, On n j → pos (tag n j) = b j

theorem tag_bounds {n : ℕ} {x : Cell} (h : On n x) :
    1 ≤ tag n x ∧ tag n x ≤ n^2 := by
  obtain ⟨hr,hc⟩ := h
  have hw := Nat.mul_le_mul_right n (show x.1+1 ≤ n by omega)
  rw [Nat.add_mul] at hw
  simp only [one_mul] at hw
  dsimp [tag]
  rw [pow_two]
  omega

theorem decell_tag {n : ℕ} {x : Cell} (hx : On n x) : decell n (tag n x) = x := by
  obtain ⟨hr,hc⟩ := hx
  have hn : 0 < n := by omega
  apply Prod.ext
  · simp [decell, tag, Nat.mul_comm x.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc]
  · simp [decell, tag, Nat.add_mod, Nat.mod_eq_of_lt hc]

theorem tag_decell {n j : ℕ} (hj : 1 ≤ j) : tag n (decell n j) = j := by
  have h := Nat.mod_add_div (j-1) n
  dsimp [tag, decell]
  rw [Nat.mul_comm]
  omega

theorem on_decell {n j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n^2) : On n (decell n j) := by
  have hn : 0 < n := by by_contra! h; interval_cases n; simp_all
  exact ⟨(Nat.div_lt_iff_lt_mul hn).2 (by rw [← pow_two]; omega), Nat.mod_lt _ hn⟩

theorem tag_inj {n : ℕ} {x y : Cell} (hx : On n x) (hy : On n y) :
    tag n x = tag n y ↔ x = y := by
  constructor
  · intro h
    simpa only [decell_tag hx, decell_tag hy] using congrArg (decell n) h
  · rintro rfl
    rfl

theorem tag_le {n : ℕ} {x y : Cell} (hx : On n x) (h : LexLE x y) :
    tag n x ≤ tag n y := by
  obtain ⟨hr,hc⟩ := hx
  obtain h|⟨h,h'⟩ := h
  · have hw := Nat.mul_le_mul_right n (show x.1+1 ≤ y.1 by omega)
    rw [Nat.add_mul, one_mul] at hw
    dsimp [tag]
    omega
  · simp only [tag,h]
    omega

theorem near_iff {p : Square} {q : Option Square} :
    near p q = true ↔ ∃ z, q = some z ∧ |z.1-p.1| ≤ 1 ∧ |z.2-p.2| ≤ 1 := by
  cases q <;> simp [near]

theorem step_matches {n t : ℕ} {i : Cell} {b c : Board} {pos : ℕ → Option Square}
    (hi : On n i) (ht : t % n^2 + 1 = tag n i) (hm : Matches n pos b)
    (hl : Legal n i b c) : Matches n (step n pos t) c := by
  intro j hj
  unfold step
  rw [ht]
  cases hpi : pos (tag n i) with
  | none =>
    simp only
    rcases hl with ⟨_,hs⟩ | ⟨v,_,⟨_,p,q,hp,_⟩,_⟩
    · rw [hs j hj, hm j hj]
    · rw [←hm i hi,hpi] at hp
      contradiction
  | some p =>
    simp only
    let f := (Finset.Icc 1 (n^2)).filter (fun z => z ≠ tag n i ∧ near p (pos z) = true)
    have hmem (x : Cell) (hx : On n x) : tag n x ∈ f ↔ Adj b i x := by
      have hb := tag_bounds hx
      have hp : b i = some p := (hm i hi).symm.trans hpi
      simp [f, Finset.mem_Icc, hb.1, hb.2, tag_inj hx hi, hm x hx, Adj, hp, near_iff]
    have hextract {z : ℕ} (hz : z ∈ f) :
        On n (decell n z) ∧ tag n (decell n z) = z := by
      have hz' := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
      exact ⟨on_decell hz'.1 hz'.2,tag_decell hz'.1⟩
    change (if f.Nonempty then Function.update (Function.update pos (tag n i)
      (pos (f.sup id))) (f.sup id) none else pos) (tag n j) = c j
    rcases hl with ⟨hnone,hs⟩ | ⟨v,hv,hav,hmax,hu⟩
    · have hf : ¬ f.Nonempty := by
        rintro ⟨z,hz⟩
        obtain ⟨hx,he⟩ := hextract hz
        exact hnone _ hx ((hmem _ hx).1 (by rw [he]; exact hz))
      rw [if_neg hf,hs j hj,hm j hj]
    · have hv' := (hmem v hv).2 hav
      have hs : f.sup id = tag n v := by
        apply Nat.le_antisymm _ (Finset.le_sup (f := id) hv')
        apply Finset.sup_le
        intro z hz
        obtain ⟨hx,he⟩ := hextract hz
        have hz' : tag n (decell n z) ∈ f := by rw [he]; exact hz
        change z ≤ tag n v
        calc
          z = tag n (decell n z) := he.symm
          _ ≤ tag n v := tag_le hx (hmax _ hx ((hmem _ hx).1 hz'))
      rw [if_pos ⟨_,hv'⟩,hs,hu j hj]
      simp only [Function.update_apply,tag_inj hj hv,tag_inj hj hi,hm v hv,hm j hj]

theorem matches_same {n : ℕ} {p : ℕ → Option Square} {b c : Board}
    (h : Matches n p b) (he : Same n b c) : Matches n p c := by
  intro j hj
  exact (h j hj).trans (he j hj).symm

theorem certified (n rounds : ℕ) (P : ℕ → Cell → Board)
    (hinit : ∀ j, On n j → P 0 (0,0) j = some ((j.1 : ℤ),(j.2 : ℤ)))
    (hrow : ∀ s < rounds, ∀ r < n, Same n (P s (r,n)) (P s (r+1,0)))
    (hsweep : ∀ s < rounds, Same n (P s (n,0)) (P (s+1) (0,0)))
    (hlegal : ∀ s < rounds, ∀ i, On n i → Legal n i (P s i) (P s (i.1,i.2+1))) :
    Matches n (state n (rounds*n^2)) (P rounds (0,0)) := by
  have hstart : Matches n (state n 0) (P 0 (0,0)) := by
    intro j hj
    have hb := tag_bounds hj
    have hd := decell_tag hj
    rw [hinit j hj]
    simp only [state, init, hb.1, hb.2, and_self, if_true]
    congr 2
    · exact_mod_cast congrArg Prod.fst hd
    · exact_mod_cast congrArg Prod.snd hd
  have sweep (s : ℕ) (hs : s ≤ rounds) :
      Matches n (state n (s*n^2)) (P s (0,0)) := by
    induction s with
    | zero => simpa using hstart
    | succ s ih =>
      have hlt : s < rounds := by omega
      have row (r : ℕ) (hr : r ≤ n) :
          Matches n (state n (s*n^2+r*n)) (P s (r,0)) := by
        induction r with
        | zero => simpa using ih (by omega)
        | succ r ihr =>
          have hr' : r < n := by omega
          have col (c : ℕ) (hc : c ≤ n) :
              Matches n (state n (s*n^2+r*n+c)) (P s (r,c)) := by
            induction c with
            | zero => simpa using ihr (by omega)
            | succ c ihc =>
              have hi : On n (r,c) := ⟨hr',by omega⟩
              have hb := (tag_bounds hi).2
              change r*n+c+1 ≤ n^2 at hb
              have ht : (s*n^2+r*n+c) % n^2 + 1 = tag n (r,c) := by
                rw [Nat.add_assoc, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
                rfl
              exact step_matches hi ht (ihc (by omega)) (hlegal _ hlt _ hi)
          simpa only [Nat.succ_mul, Nat.add_assoc] using
            matches_same (col n (by omega)) (hrow s hlt r hr')
      simpa only [Nat.succ_mul, pow_two] using
        matches_same (row n (by omega)) (hsweep s hlt)
  exact sweep rounds (by omega)

theorem finished {n T : ℕ} {b : Board} {w : Cell} (hw : On n w)
    (hm : Matches n (state n T) b) (hnone : ∀ i, On n i → ∀ j, On n j → ¬ Adj b i j)
    (halive : (b w).isSome) (hmax : ∀ j, On n j → (b j).isSome → LexLE j w) :
    ∀ t ≥ T, maxAlive n (state n t) = tag n w := by
  have hn : 0 < n := by have := hw.1; omega
  have hpos : 0 < n^2 := by positivity
  have hsteady (t : ℕ) (ht : T ≤ t) : Matches n (state n t) b := by
    induction t,ht using Nat.le_induction with
    | base => exact hm
    | succ t ht ih =>
      let k := t % n^2 + 1
      have hlow : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
      have hupp : k ≤ n^2 := by dsimp [k]; have := Nat.mod_lt t hpos; omega
      have hi := on_decell hlow hupp
      exact step_matches hi (tag_decell hlow).symm ih
        (Or.inl ⟨hnone _ hi, fun _ _ => rfl⟩)
  intro t ht
  have hmatch := hsteady t ht
  unfold maxAlive
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hk,hak⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have hi := on_decell hk1 hk2
    have he := tag_decell (n:=n) hk1
    rw [← he,hmatch _ hi] at hak
    exact he ▸ tag_le hi (hmax _ hi hak)
  · apply Finset.le_sup (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr (tag_bounds hw), ?_⟩
    change (state n t (tag n w)).isSome = true
    rw [hmatch w hw]
    exact halive

end OMA.Kings

namespace OMA.Kings
open OMA.S_oeis_a334559
open Trace

def oneCell (i : Cell) : Point := ((i.1 : ℤ)+1,(i.2 : ℤ)+1)
def zeroCell (i : Point) : Cell := ((i.1-1).toNat,(i.2-1).toNat)
def lowerPoint (p : Point) : Square := (p.1-1,p.2-1)
def P (n s : ℕ) (k i : Cell) : Option Square :=
  (position n ((s : ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell i).1 (oneCell i).2).map lowerPoint

theorem on_oneCell {n : ℕ} {i : Cell} (hi : On n i) : onI n (oneCell i).1 (oneCell i).2 := by
  obtain ⟨a,b⟩ := hi
  dsimp [onI,oneCell]
  omega

theorem on_zeroCell {n : ℕ} {p : Point} (h : onI n p.1 p.2) : On n (zeroCell p) := by
  dsimp [onI] at h
  dsimp [On,zeroCell]
  omega

theorem one_zeroCell {n : ℤ} {p : Point} (h : onI n p.1 p.2) : oneCell (zeroCell p) = p := by
  dsimp [onI] at h
  apply Prod.ext <;> dsimp [oneCell,zeroCell] <;> omega

theorem oneCell_eq {i j : Cell} : oneCell i = oneCell j ↔ i = j := by
  simp [oneCell,Prod.ext_iff]

theorem lex_oneCell {i j : Cell} : lexI (oneCell i) (oneCell j) ↔ LexLE i j := by
  simp [lexI,oneCell,LexLE]

theorem touch_map (a b : Option Point) :
    (∃ p q, a.map lowerPoint = some p ∧ b.map lowerPoint = some q ∧
      |q.1-p.1| ≤ 1 ∧ |q.2-p.2| ≤ 1) ↔ touch a b := by
  cases a <;> cases b <;> simp [touch,lowerPoint]

theorem adj_P (n s : ℕ) (k i j : Cell) :
    Adj (P n s k) i j ↔ oneCell j ≠ oneCell i ∧
    touch (position n ((s:ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell i).1 (oneCell i).2)
      (position n ((s:ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell j).1 (oneCell j).2) := by
  simp only [Adj,P,touch_map]
  exact and_congr (not_congr oneCell_eq).symm Iff.rfl

theorem active_adj_P (n s : ℕ) (i j : Cell) :
    Adj (P n s i) i j ↔ adjacent n ((s:ℤ)+1) (oneCell i).1 (oneCell i).2
      (oneCell j).1 (oneCell j).2 := by
  exact adj_P n s i i j

theorem legal_P (move : MoveClaim) {n s : ℕ} (hn : 5 ≤ n) (hs : s < 3)
    (i : Cell) (hi : On n i) : Legal n i (P n s i) (P n s (i.1,i.2+1)) := by
  let k := oneCell i
  let t := (s:ℤ)+1
  have rule (j : Cell) (hj : On n j) :=
    move (n:ℤ) t k.1 k.2 (oneCell j).1 (oneCell j).2 (by exact_mod_cast hn)
      (by dsimp [t]; omega) (by dsimp [t]; omega) (on_oneCell hi) (on_oneCell hj)
  have after (j : Cell) : P n s (i.1,i.2+1) j =
      (position n t k.1 (k.2+1) (oneCell j).1 (oneCell j).2).map lowerPoint := by
    simp [P,k,t,oneCell,add_assoc]
  cases he : capture n t k.1 k.2 with
  | none =>
    left
    constructor
    · intro j hj
      have h := rule j hj
      rw [he] at h
      exact fun h' => h.1 ((active_adj_P n s i j).1 h')
    · intro j hj
      have h := rule j hj
      rw [he] at h
      exact (after j).trans (congrArg (Option.map lowerPoint) h.2)
  | some e =>
    have hr := rule i hi
    rw [he] at hr
    obtain ⟨hv,hd,ha,hp,ht,_⟩ := hr
    let v := zeroCell e.victim
    have hvi : On n v := on_zeroCell hv
    have hev : oneCell v = e.victim := one_zeroCell hv
    right
    refine ⟨v,hvi,?_,?_,?_⟩
    · apply (adj_P n s i i v).2
      rw [hev]
      refine ⟨hd,?_⟩
      change touch (position n t k.1 k.2 k.1 k.2) (position n t k.1 k.2 e.victim.1 e.victim.2)
      rw [ha,hp]
      exact ht
    · intro j hj hadj
      have h := rule j hj
      rw [he] at h
      apply lex_oneCell.mp
      rw [hev]
      exact h.2.2.2.2.2.1 ((active_adj_P n s i j).1 hadj)
    · intro j hj
      have h := rule j hj
      rw [he] at h
      have hg := congrArg (Option.map lowerPoint) h.2.2.2.2.2.2
      have hval : P n s i v = some (lowerPoint e.dest) := by
        unfold P
        rw [hev, hp]
        rfl
      rw [after]
      change (position n t k.1 (k.2+1) (oneCell j).1 (oneCell j).2).map lowerPoint =
        (if oneCell j = e.victim then none else if oneCell j = oneCell i then some e.dest
          else position n t k.1 k.2 (oneCell j).1 (oneCell j).2).map lowerPoint at hg
      have hviff : oneCell j = e.victim ↔ j = v := by
        rw [← hev]
        exact oneCell_eq
      change _ = (if j = v then none else if j = i then P n s i v else P n s i j)
      rw [hval]
      by_cases hjv : j = v
      · simpa only [if_pos hjv,if_pos (hviff.2 hjv),Option.map_none] using hg
      · have hDifferent := fun (h : oneCell j = e.victim) => hjv (hviff.1 h)
        by_cases hji : j = i
        · simpa only [if_neg hjv,if_neg hDifferent,if_pos hji,if_pos (oneCell_eq.2 hji),
            Option.map_some] using hg
        · have hnotI := fun (h : oneCell j = oneCell i) => hji (oneCell_eq.1 h)
          simpa only [if_neg hjv,if_neg hDifferent,if_neg hji,if_neg hnotI,P,k,t] using hg

theorem wOn {n : ℕ} (hn : 5 ≤ n) : onI n (W n).1 (W n).2 := by
  dsimp [W,onI]
  split_ifs <;> dsimp <;> omega

theorem wTag {n : ℕ} (hn : 5 ≤ n) : tag n (zeroCell (W n)) = a n := by
  by_cases ht : n = 5
  · subst n
    decide
  have hn6 : 6 ≤ n := by omega
  have h1 : n ≠ 1 := by omega
  have h4 : n ≠ 4 := by omega
  have hsub : 1 ≤ n := by omega
  have hodd : 1 ≤ (n-1)^2 := by nlinarith [Nat.sub_add_cancel hsub]
  have h3 : 3 ≤ n^2 := by nlinarith
  have h5 : 5 ≤ n^2 := by nlinarith
  dsimp [tag,zeroCell,W,a]
  rw [if_neg h1,if_neg h4]
  split_ifs <;> dsimp <;> try omega
  all_goals
    zify [hsub,hodd,h3,h5]
    simp only [Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-2-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-3-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-5-1 by omega)]
    ring

theorem general_from_claims (initOK : InitClaim) (rowOK : RowClaim) (sweepOK : SweepClaim)
    (moveOK : MoveClaim) (sepOK : SeparatedClaim) (winOK : WinnerClaim)
    {n : ℕ} (hn : 5 ≤ n) : ∃ T : ℕ, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hs := certified n 3 (P n) (by
    intro j hj
    have h := initOK n (oneCell j).1 (oneCell j).2 hn' (on_oneCell hj)
    simpa [P,lowerPoint,oneCell] using congrArg (Option.map lowerPoint) h) (by
    intro s hs r hr j hj
    have h := rowOK n ((s:ℤ)+1) ((r:ℤ)+1) (oneCell j).1 (oneCell j).2 hn'
      (by omega) (by omega) (by omega) (by omega) (on_oneCell hj)
    simpa [P,oneCell,add_assoc] using congrArg (Option.map lowerPoint) h.symm) (by
    intro s hs j hj
    have h := sweepOK n ((s:ℤ)+1) (oneCell j).1 (oneCell j).2 hn' (by omega) (by omega)
      (on_oneCell hj)
    simpa [P,oneCell,add_assoc] using congrArg (Option.map lowerPoint) h.symm)
    (fun _ hs _ hi => legal_P moveOK hn hs _ hi)
  let w := zeroCell (W n)
  have hw : On n w := on_zeroCell (wOn hn)
  have he : oneCell w = W n := one_zeroCell (wOn hn)
  have halt (i : Cell) (hi : On n i) (j : Cell) (hj : On n j) : ¬ Adj (P n 3 (0,0)) i j := by
    intro ha
    have h := (adj_P n 3 (0,0) i j).1 ha
    exact sepOK n _ _ _ _ hn' (on_oneCell hi) (on_oneCell hj) h.1 h.2
  have hwin (j : Cell) (hj : On n j) := winOK n _ _ hn' (on_oneCell hj)
  have alive : ((P n 3 (0,0) w).isSome = true) := by
    change (Option.map lowerPoint (position n 4 1 1 (oneCell w).1 (oneCell w).2)).isSome = true
    simpa only [he,Option.isSome_map] using (hwin w hw).1
  have hmax (j : Cell) (hj : On n j) (ha : (P n 3 (0,0) j).isSome) : LexLE j w := by
    apply lex_oneCell.mp
    rw [he]
    apply (hwin j hj).2
    simpa [P,oneCell] using ha
  refine ⟨3*n^2,?_⟩
  rw [← wTag hn]
  exact finished hw hs halt alive hmax

end OMA.Kings

namespace OMA.Kings.Small
open OMA.S_oeis_a334559

def smallPos (n : ℕ) (xs : List ℕ) (k : ℕ) : Option (ℤ × ℤ) :=
  let v := (xs[k]?).getD 0
  if v = 0 then none else some (((v - 1) / n : ℕ), ((v - 1) % n : ℕ))

theorem smallPos_out {n k : ℕ} {xs : List ℕ} (h : xs.length ≤ k) :
    smallPos n xs k = none := by
  simp [smallPos, List.getElem?_eq_none h]

theorem smallStep_out {n t k : ℕ} {p : ℕ → Option (ℤ × ℤ)}
    (hn : 0 < n) (hk : n^2 < k) : step n p t k = p k := by
  have hi : t % n^2 + 1 ≤ n^2 := Nat.mod_lt t (by positivity) 
  unfold step
  cases he : p (t % n^2+1) with
  | none => rfl
  | some q =>
    dsimp only
    let f := (Finset.Icc 1 (n^2)).filter (fun j => j ≠ t % n^2 + 1 ∧ near q (p j) = true)
    change (if f.Nonempty then Function.update (Function.update p (t % n^2 + 1)
      (p (f.sup id))) (f.sup id) none else p) k = p k
    by_cases hf : f.Nonempty
    · have hm : ((Finset.Icc 1 (n^2)).filter
          (fun j => j ≠ t % n^2 + 1 ∧ near q (p j) = true)).sup id ≤ n^2 := by
        apply Finset.sup_le
        intro j hj
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      have hm' : k ≠ f.sup id := Nat.ne_of_gt (lt_of_le_of_lt hm hk)
      have hi' : k ≠ t % n^2 + 1 := by omega
      simp [hf, Function.update_of_ne, hm', hi']
    · simp [hf]

theorem smallStep_eq {n t : ℕ} {xs ys : List ℕ} (hn : 0 < n)
    (hx : xs.length ≤ n^2+1) (hy : ys.length ≤ n^2+1)
    (hc : ∀ k : Fin (n^2+1), step n (smallPos n xs) t k = smallPos n ys k) :
    step n (smallPos n xs) t = smallPos n ys := by
  funext k
  by_cases hk : k < n^2+1
  · exact hc ⟨k,hk⟩
  · rw [smallStep_out hn (by omega), smallPos_out (by omega : xs.length ≤ k),
        smallPos_out (by omega : ys.length ≤ k)]

theorem smallInit_eq {n : ℕ} {xs : List ℕ} (hx : xs.length ≤ n^2+1)
    (hc : ∀ k : Fin (n^2+1), init n k = smallPos n xs k) :
    init n = smallPos n xs := by
  funext k
  by_cases hk : k < n^2+1
  · exact hc ⟨k,hk⟩
  · have h : ¬ k ≤ n^2 := by omega
    simp [init, h, smallPos_out (by omega : xs.length ≤ k)]

theorem small_stable {n t₀ : ℕ} {xs : List ℕ}
    (hpos : state n t₀ = smallPos n xs)
    (hstep : ∀ r : Fin (n^2), step n (smallPos n xs) r = smallPos n xs)
    (hn : 0 < n)
    (hmax : maxAlive n (smallPos n xs) = a n) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  refine ⟨t₀, ?_⟩
  intro t ht
  suffices h : state n t = smallPos n xs by simpa only [h] using hmax
  induction t, ht using Nat.le_induction with
  | base => exact hpos
  | succ t ht ih =>
    rw [state, ih]
    have hh := hstep ⟨t % n^2, Nat.mod_lt _ (by positivity)⟩
    simpa only [step, Nat.mod_mod] using hh


theorem smallCertificate {n T : ℕ} (p : ℕ → List ℕ) (hn : 0 < n)
    (hlen : ∀ u : Fin (T+1), (p u).length ≤ n^2+1)
    (hinit : ∀ k : Fin (n^2+1), init n k = smallPos n (p 0) k)
    (hsteps : ∀ u : Fin T, ∀ k : Fin (n^2+1),
      step n (smallPos n (p u)) u k = smallPos n (p (u+1)) k)
    (hfinal : ∀ r : Fin (n^2), ∀ k : Fin (n^2+1),
      step n (smallPos n (p T)) r k = smallPos n (p T) k)
    (hmax : maxAlive n (smallPos n (p T)) = a n) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  have h : ∀ u ≤ T, state n u = smallPos n (p u) := by
    intro u hu
    induction u with
    | zero => exact smallInit_eq (hlen ⟨0,by omega⟩) hinit
    | succ u ih =>
      rw [state, ih (by omega)]
      exact smallStep_eq hn (hlen ⟨u,by omega⟩) (hlen ⟨u+1,by omega⟩)
        (hsteps ⟨u,by omega⟩)
  exact small_stable (h T le_rfl) (fun r =>
    smallStep_eq hn (hlen ⟨T,by omega⟩) (hlen ⟨T,by omega⟩) (hfinal r)) hn hmax

def smallTable1 : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase1 : ∃ T, ∀ t ≥ T, maxAlive 1 (state 1 t) = a 1 := by
  apply smallCertificate (T := 0) smallTable1 <;> decide

def smallTable2 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4]
  | 1 => [0, 4, 2, 3, 0]
  | 2 => [0, 4, 3, 0, 0]
  | 3 => [0, 4, 3, 0, 0]
  | 4 => [0, 4, 3, 0, 0]
  | 5 => [0, 3, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase2 : ∃ T, ∀ t ≥ T, maxAlive 2 (state 2 t) = a 2 := by
  apply smallCertificate (T := 5) smallTable2 <;> decide

def smallTable3 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => [0, 5, 2, 3, 4, 0, 6, 7, 8, 9]
  | 2 => [0, 5, 6, 3, 4, 0, 0, 7, 8, 9]
  | 3 => [0, 5, 0, 6, 4, 0, 0, 7, 8, 9]
  | 4 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 5 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 6 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 7 => [0, 5, 0, 6, 0, 0, 0, 8, 0, 9]
  | 8 => [0, 5, 0, 6, 0, 0, 0, 8, 0, 9]
  | 9 => [0, 5, 0, 6, 0, 0, 0, 0, 0, 8]
  | 10 => [0, 8, 0, 6, 0, 0, 0, 0, 0, 0]
  | 11 => [0, 8, 0, 6, 0, 0, 0, 0, 0, 0]
  | 12 => [0, 0, 0, 8, 0, 0, 0, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase3 : ∃ T, ∀ t ≥ T, maxAlive 3 (state 3 t) = a 3 := by
  apply smallCertificate (T := 12) smallTable3 <;> decide

def smallTable4 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 1 => [0, 6, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 2 => [0, 6, 7, 3, 4, 5, 0, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 3 => [0, 6, 7, 8, 4, 5, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16]
  | 4 => [0, 6, 7, 0, 8, 5, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16]
  | 5 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 6 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 7 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 8 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 9 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 11, 12, 13, 0, 15, 16]
  | 10 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 11, 12, 13, 0, 15, 16]
  | 11 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 16, 12, 13, 0, 15, 0]
  | 12 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 16, 15, 13, 0, 0, 0]
  | 13 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 14 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 15 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 16 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 17 => [0, 10, 7, 0, 8, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 18 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 19 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 20 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 21 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 22 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 23 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 24 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 25 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 26 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 27 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 0, 0]
  | 28 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 0, 0]
  | 29 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 30 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 31 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 32 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 33 => [0, 15, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase4 : ∃ T, ∀ t ≥ T, maxAlive 4 (state 4 t) = a 4 := by
  apply smallCertificate (T := 33) smallTable4 <;> decide

theorem smallCases (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  interval_cases n
  · exact smallCase1
  · exact smallCase2
  · exact smallCase3
  · exact smallCase4

end OMA.Kings.Small

namespace OMA.Kings.Trace

theorem pos_before_congr {n s i j t a b x y : ℤ} (hon : inBoard n x y = true)
    (h : ∀ z r c, inBoard n r c = true →
      before z r c s i j = before z r c t a b) :
    position n s i j x y = position n t a b x y := by
  have hg (z r c : ℤ) (v : Bool) :
      (inBoard n r c && v && before z r c s i j) =
        (inBoard n r c && v && before z r c t a b) := by
    cases hv : inBoard n r c with
    | false => rfl
    | true => rw [h _ _ _ hv]
  have hd : dead n s i j x y = dead n t a b x y := by
    unfold dead
    simp only [hg]
  have hl : landing n s i j x y = landing n t a b x y := by
    unfold landing
    simp only [h _ _ _ hon]
  simp only [position, hd, hl]

theorem boundaryRow : RowClaim := by
  intro n s r x y hn hs ht hr hnr hxy
  apply pos_before_congr (by simpa only [inBoard, onI, decide_eq_true_eq] using hxy)
  intro z u v huv
  simp only [inBoard, decide_eq_true_eq] at huv
  unfold before
  congr 1
  apply propext
  omega

theorem boundarySweep : SweepClaim := by
  intro n s x y hn hs ht hxy
  apply pos_before_congr (by simpa only [inBoard, onI, decide_eq_true_eq] using hxy)
  intro z u v huv
  simp only [inBoard, decide_eq_true_eq] at huv
  unfold before
  congr 1
  apply propext
  omega

theorem boundaryInit : InitClaim := by
  intro n x y hn hxy
  have hb (s u v : ℤ) (hs : 1 ≤ s) (huv : inBoard n u v = true) :
      before s u v 1 1 1 = false := by
    simp only [inBoard, decide_eq_true_eq] at huv
    simp only [before, decide_eq_false_iff_not]
    omega
  have hg (s u v : ℤ) (b : Bool) (hs : 1 ≤ s) :
      (inBoard n u v && b && before s u v 1 1 1) = false := by
    cases hv : inBoard n u v with
    | false => rfl
    | true => simp only [hb _ _ _ hs hv, Bool.and_false]
  have hhere : inBoard n x y = true := by
    simpa only [inBoard, onI, decide_eq_true_eq] using hxy
  have hd : dead n 1 1 1 x y = false := by
    simp only [dead, hg 1 _ _ _ (by decide), hg 2 _ _ _ (by decide),
      hg 3 _ _ _ (by decide), Bool.false_or]
  have hl : landing n 1 1 1 x y = (x,y) := by
    simp [landing, hb 1 _ _ (by decide) hhere, hb 2 _ _ (by decide) hhere,
      hb 3 _ _ (by decide) hhere]
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, hl]

end OMA.Kings.Trace

open OMA.Kings.Trace

theorem OMA.solution : type_of% @OMA.S_oeis_a334559.main := by
  intro n hn
  by_cases h4 : n ≤ 4
  · exact OMA.Kings.Small.smallCases n hn h4
  · exact OMA.Kings.general_from_claims boundaryInit boundaryRow boundarySweep verifiedMove
      boundarySeparated boundaryWinner (by omega)
