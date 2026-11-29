import OMAStatements.S_opg_a_game_on_an_n_x_n_grid

/-!
# The least winning board in the square achievement game

Martin Erickson posed the game. Thomas Jenrich established the small-board
outcomes, including the first-player win on the 5 × 5 board
(https://arxiv.org/abs/1109.2341). Sean Reid proved the all-board outcome and
published the 5 × 5 strategy and Lean sources (https://arxiv.org/abs/2610.22410,
https://github.com/sean-reid/square-achievement/tree/440d1a1a4bb955737b35256ff6b5e146abdeff52).

This formalization for the Left to Solve statement is contributed by bdolan02
with Codex. AkiRA-COM-FP contributed the registered statement in PR 22826.
The proof translates Reid's winning relation to the registered one. The
small boards use explicit defensive pairings. On 5 × 5, bit masks record the
players' marks and a finite certificate supplies the first player's moves.
A move with two immediate threats covers every reply. A move with one threat
requires continuing only when it is blocked. At a quiet move the verifier
checks a continuation for each legal reply. Rotations and reflections extend
five certified replies to the opening to all 24 possibilities.
-/

/-
Sean Reid, The Square Achievement Game on n × n Boards (2026).
Ported at revision 440d1a1a4bb955737b35256ff6b5e146abdeff52.

MIT License

Copyright (c) 2026 Sean Reid

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Cells, boards, and axis-aligned squares

Cells live in the infinite quarter-plane `ℕ × ℕ`; the `n × n` board is a
finset of it. Working in the quarter-plane makes cross-board statements
(a square on a small board is a square on every larger board) direct.

A winning square is the four-corner set of an axis-aligned square with
side length at least 1, so the smallest winner is a 2x2 block of cells.
-/

namespace SquareAchievement

abbrev Cell := ℕ × ℕ

/-- The `n × n` board in the quarter-plane. -/
def board (n : ℕ) : Finset Cell := Finset.range n ×ˢ Finset.range n

theorem mem_board {n : ℕ} {x : Cell} : x ∈ board n ↔ x.1 < n ∧ x.2 < n := by
  simp [board]

/-- The four corners of the axis-aligned square anchored at `(r, c)`
with side length `s`. -/
def corners (r c s : ℕ) : Finset Cell :=
  {(r, c), (r, c + s), (r + s, c), (r + s, c + s)}

theorem mem_corners {r c s : ℕ} {x : Cell} :
    x ∈ corners r c s ↔
      x = (r, c) ∨ x = (r, c + s) ∨ x = (r + s, c) ∨ x = (r + s, c + s) := by
  simp [corners]

/-- `stones` contains all four corners of some winning square. -/
def HasSquare (stones : Finset Cell) : Prop :=
  ∃ r c s, 0 < s ∧ corners r c s ⊆ stones

theorem HasSquare.mono {A B : Finset Cell} (h : HasSquare A) (hAB : A ⊆ B) :
    HasSquare B := by
  obtain ⟨r, c, s, hs, hsub⟩ := h
  exact ⟨r, c, s, hs, hsub.trans hAB⟩

theorem not_hasSquare_empty : ¬ HasSquare (∅ : Finset Cell) := by
  rintro ⟨r, c, s, -, hsub⟩
  exact absurd (hsub (by simp [mem_corners])) (Finset.notMem_empty (r, c))

/-- Fewer than four stones hold no square. -/
theorem not_hasSquare_of_card_lt {S : Finset Cell} (h : S.card < 4) :
    ¬ HasSquare S := by
  rintro ⟨a, b, s, hs, hsub⟩
  have h1 : ((a, b) : Cell) ≠ (a, b + s) := by
    simp [Prod.ext_iff]; omega
  have h2 : ((a, b) : Cell) ≠ (a + s, b) := by
    simp [Prod.ext_iff]; omega
  have h3 : ((a, b) : Cell) ≠ (a + s, b + s) := by
    simp [Prod.ext_iff]; omega
  have h4 : ((a, b + s) : Cell) ≠ (a + s, b) := by
    simp [Prod.ext_iff]; omega
  have h5 : ((a, b + s) : Cell) ≠ (a + s, b + s) := by
    simp [Prod.ext_iff]; omega
  have h6 : ((a + s, b) : Cell) ≠ (a + s, b + s) := by
    simp [Prod.ext_iff]; omega
  have hcard : (corners a b s).card = 4 := by
    rw [corners]
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]),
      Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

end SquareAchievement

namespace SquareAchievement
/-- Cells of the `n × n` board not held by either player. -/
def empties (n : ℕ) (p1 p2 : Finset Cell) : Finset Cell :=
  board n \ (p1 ∪ p2)

theorem mem_empties {n : ℕ} {p1 p2 : Finset Cell} {x : Cell} :
    x ∈ empties n p1 p2 ↔ x ∈ board n ∧ x ∉ p1 ∧ x ∉ p2 := by
  simp [empties]


inductive P1CanWin (n : ℕ) : Finset Cell → Finset Cell → Prop
  /-- P1 completes a square right now. -/
  | now {p1 p2 : Finset Cell} (m : Cell) (hm : m ∈ empties n p1 p2)
      (hwin : HasSquare (insert m p1)) :
      P1CanWin n p1 p2
  /-- P1 plays `m`; every P2 reply fails to complete a P2 square and
  leaves a position P1 still wins. -/
  | step {p1 p2 : Finset Cell} (m : Cell) (hm : m ∈ empties n p1 p2)
      (hne : (empties n (insert m p1) p2).Nonempty)
      (hsafe : ∀ r ∈ empties n (insert m p1) p2, ¬ HasSquare (insert r p2))
      (hwins : ∀ r ∈ empties n (insert m p1) p2,
        P1CanWin n (insert m p1) (insert r p2)) :
      P1CanWin n p1 p2

/-- A winning position always has a move available. -/
theorem P1CanWin.nonempty_empties {n : ℕ} {p1 p2 : Finset Cell}
    (h : P1CanWin n p1 p2) : (empties n p1 p2).Nonempty := by
  induction h with
  | now m hm hwin => exact ⟨m, hm⟩
  | step m hm hne hsafe hwins ih => exact ⟨m, hm⟩

/-- No board, no win: the 0-board has no cells to move on. -/
theorem not_p1CanWin_zero : ¬ P1CanWin 0 ∅ ∅ := by
  intro h
  obtain ⟨m, hm⟩ := h.nonempty_empties
  have := (mem_empties.mp hm).1
  have := (mem_board.mp this).1
  omega

end SquareAchievement

namespace SquareAchievementPort

open OMA.S_opg_a_game_on_an_n_x_n_grid
open SquareAchievement (P1CanWin)

def cellEmbedding (n : ℕ) : Cell n ↪ SquareAchievement.Cell where
  toFun c := (c.1.val, c.2.val)
  inj' := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def liftCells {n : ℕ} (S : Finset (Cell n)) : Finset SquareAchievement.Cell :=
  S.map (cellEmbedding n)

@[simp] theorem lift_empty (n : ℕ) : liftCells (∅ : Finset (Cell n)) = ∅ := by
  simp [liftCells]

@[simp] theorem lift_insert {n : ℕ} (m : Cell n) (S : Finset (Cell n)) :
    liftCells (insert m S) = insert (cellEmbedding n m) (liftCells S) := by
  simp [liftCells]

theorem mem_lift {n : ℕ} (p : Cell n) (A : Finset (Cell n)) :
    cellEmbedding n p ∈ liftCells A ↔ p ∈ A := by simp [liftCells]

theorem lift_on_board {n : ℕ} (S : Finset (Cell n)) {m : SquareAchievement.Cell}
    (h : m ∈ liftCells S) : m ∈ SquareAchievement.board n := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h
  exact SquareAchievement.mem_board.mpr ⟨p.1.isLt,p.2.isLt⟩

theorem square_iff {n : ℕ} (S : Finset (Cell n)) :
    HasSquare S ↔ SquareAchievement.HasSquare (liftCells S) := by
  constructor
  · rintro ⟨x₁,x₂,y₁,y₂,hx,hy,he,h00,h01,h10,h11⟩
    have hxv : x₁.val < x₂.val := hx
    have hyv : y₁.val < y₂.val := hy
    let s := x₂.val-x₁.val
    have xadd : x₁.val+s=x₂.val := by dsimp [s]; omega
    have yadd : y₁.val+s=y₂.val := by dsimp [s]; omega
    refine ⟨x₁.val,y₁.val,s,by dsimp [s]; omega,?_⟩
    intro z hz
    rcases SquareAchievement.mem_corners.mp hz with h | h | h | h
    · subst z; exact (mem_lift (x₁,y₁) S).mpr h00
    · subst z; rw [yadd]; exact (mem_lift (x₁,y₂) S).mpr h01
    · subst z; rw [xadd]; exact (mem_lift (x₂,y₁) S).mpr h10
    · subst z; rw [xadd,yadd]; exact (mem_lift (x₂,y₂) S).mpr h11
  · rintro ⟨x,y,s,hs,sub⟩
    have h00 : (x,y) ∈ liftCells S := sub (by simp [SquareAchievement.corners])
    have h01 : (x,y+s) ∈ liftCells S := sub (by simp [SquareAchievement.corners])
    have h10 : (x+s,y) ∈ liftCells S := sub (by simp [SquareAchievement.corners])
    have h11 : (x+s,y+s) ∈ liftCells S := sub (by simp [SquareAchievement.corners])
    obtain ⟨hx,hy⟩ := SquareAchievement.mem_board.mp (lift_on_board S h00)
    obtain ⟨hx',hy'⟩ := SquareAchievement.mem_board.mp (lift_on_board S h11)
    let x₁ : Fin n := ⟨x,hx⟩
    let y₁ : Fin n := ⟨y,hy⟩
    let x₂ : Fin n := ⟨x+s,hx'⟩
    let y₂ : Fin n := ⟨y+s,hy'⟩
    refine ⟨x₁,x₂,y₁,y₂,?_,?_,?_,(mem_lift (x₁,y₁) S).mp h00,(mem_lift (x₁,y₂) S).mp h01,
      (mem_lift (x₂,y₁) S).mp h10,(mem_lift (x₂,y₂) S).mp h11⟩
    · change x < x+s; omega
    · change y < y+s; omega
    · change (x+s)-x = (y+s)-y; omega

theorem free_iff {n : ℕ} (m : Cell n) (A B : Finset (Cell n)) :
    cellEmbedding n m ∈ SquareAchievement.empties n (liftCells A) (liftCells B) ↔
    Unoccupied m A B := by
  rw [SquareAchievement.mem_empties,mem_lift,mem_lift]
  exact ⟨fun h => h.2, fun h => ⟨SquareAchievement.mem_board.mpr ⟨m.1.isLt,m.2.isLt⟩,h⟩⟩

theorem of_free {n : ℕ} {A B : Finset (Cell n)} {m : SquareAchievement.Cell}
    (hm : m ∈ SquareAchievement.empties n (liftCells A) (liftCells B)) :
    ∃ c : Cell n, cellEmbedding n c = m ∧ Unoccupied c A B := by
  obtain ⟨hx,hy⟩ := SquareAchievement.mem_board.mp (SquareAchievement.mem_empties.mp hm).1
  let c : Cell n := (⟨m.1,hx⟩,⟨m.2,hy⟩)
  exact ⟨c,rfl,(free_iff c A B).mp hm⟩

theorem from_reid {n : ℕ} {X Y : Finset SquareAchievement.Cell} (h : P1CanWin n X Y) :
    ∀ A B : Finset (Cell n), X = liftCells A → Y = liftCells B →
      ¬ HasSquare A → ¬ HasSquare B → FirstForcesWin n true A B := by
  induction h with
  | now m hm win =>
    intro A B hX hY ha hb
    subst_vars
    obtain ⟨c,rfl,hc⟩ := of_free hm
    apply FirstForcesWin.firstMove ha hb hc
    exact .won ((square_iff _).mpr (by simpa using win)) hb
  | step m hm hne hsafe hwins ih =>
    intro A B hX hY ha hb
    subst_vars
    obtain ⟨c,rfl,hc⟩ := of_free hm
    apply FirstForcesWin.firstMove ha hb hc
    by_cases already : HasSquare (insert c A)
    · exact .won already hb
    apply FirstForcesWin.secondMove already hb
    · obtain ⟨r,hr⟩ := hne
      obtain ⟨d,_,hd⟩ := of_free (A := insert c A) (B := B) (m := r) (by simpa using hr)
      exact ⟨d,hd⟩
    · intro d hd
      have hreply := (free_iff d (insert c A) B).mpr hd
      rw [lift_insert] at hreply
      have safe : ¬ HasSquare (insert d B) := by
        intro hsq
        exact hsafe _ hreply (by simpa using (square_iff _).mp hsq)
      exact ih _ hreply (insert c A) (insert d B) (by simp) (by simp) already safe

theorem catalogue_safe {n t A B} (h : FirstForcesWin n t A B) : ¬ HasSquare B := by
  cases h <;> assumption

def reidTurn {n : ℕ} (t : Bool) (A B : Finset (Cell n)) : Prop :=
  match t with
  | true => P1CanWin n (liftCells A) (liftCells B)
  | false => (∃ d, Unoccupied d A B) ∧
      ∀ d, Unoccupied d A B → ¬ HasSquare (insert d B) ∧ P1CanWin n (liftCells A) (liftCells (insert d B))

theorem to_reid {n t A B} (h : FirstForcesWin n t A B) :
    ¬ HasSquare A → reidTurn t A B := by
  induction h with
  | won h _ => intro no; exact (no h).elim
  | @firstMove A B c ha hb hc hnext ih =>
    intro _
    have first := (free_iff c A B).mpr hc
    by_cases win : HasSquare (insert c A)
    · exact .now _ first (by simpa using (square_iff _).mp win)
    obtain ⟨⟨r,hr⟩, replies⟩ := ih win
    have nonempty := (free_iff r (insert c A) B).mpr hr
    apply P1CanWin.step (cellEmbedding n c) first
    · exact ⟨_,by simpa using nonempty⟩
    · intro m hm
      obtain ⟨d,rfl,hd⟩ := of_free (A := insert c A) (B := B) (m := m) (by simpa using hm)
      intro hsq
      exact (replies d hd).1 ((square_iff _).mpr (by simpa using hsq))
    · intro m hm
      obtain ⟨d,rfl,hd⟩ := of_free (A := insert c A) (B := B) (m := m) (by simpa using hm)
      simpa using (replies d hd).2
  | secondMove ha hb existsFree all ih =>
    intro _
    exact ⟨existsFree, fun d hd => ⟨catalogue_safe (all d hd), ih d hd ha⟩⟩

theorem empty_square_free (n : ℕ) : ¬ HasSquare (∅ : Finset (Cell n)) := by
  rintro ⟨_,_,_,_,_,_,_,h,_⟩
  simp at h

theorem starting_iff (n : ℕ) : FirstForcesWin n true ∅ ∅ ↔ P1CanWin n ∅ ∅ := by
  constructor
  · intro h
    simpa only [reidTurn,lift_empty] using to_reid h (empty_square_free n)
  · intro h
    exact from_reid h ∅ ∅ (by simp) (by simp) (empty_square_free n) (empty_square_free n)
end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid
open SquareAchievement (P1CanWin)

def protectedSquares {n : ℕ} (b : Cell n) (f : Cell n → Cell n) : Prop :=
  ∀ (i j k l : Fin n), i < j → k < l → j.val-i.val = l.val-k.val →
    let Q : Finset (Cell n) := {(i,k),(i,l),(j,k),(j,l)}
    b ∈ Q ∨ ∃ x : Cell n, x ∈ Q ∧ f x ∈ Q ∧ f x ≠ x

def paired {n : ℕ} (f : Cell n → Cell n) (A B : Finset (Cell n)) : Prop :=
  ∀ x ∈ A, f x ≠ x → f x ∈ B

theorem cannot_finish {n : ℕ} {b m : Cell n} {f : Cell n → Cell n} {A B : Finset (Cell n)}
    (inv : ∀ x, f (f x) = x) (cover : protectedSquares b f) (hb : b ∈ B)
    (disj : Disjoint A B) (ok : paired f A B) (free : Unoccupied m A B) :
    ¬ HasSquare (insert m A) := by
  rintro ⟨i,j,k,l,hij,hkl,hs,h00,h01,h10,h11⟩
  let Q : Finset (Cell n) := {(i,k),(i,l),(j,k),(j,l)}
  have sub : Q ⊆ insert m A := by
    intro r hr
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have noOverlap (x : Cell n) (hA : x ∈ insert m A) (hB : x ∈ B) : False := by
    rcases Finset.mem_insert.mp hA with rfl | ha
    · exact free.2 hB
    · exact Finset.disjoint_left.mp disj ha hB
  rcases cover i j k l hij hkl hs with covered | ⟨x,hx,hy,hne⟩
  · exact noOverlap _ (sub covered) hb
  have Hx := sub hx
  have Hy := sub hy
  rcases Finset.mem_insert.mp Hx with rfl | hax
  · have hay := (Finset.mem_insert.mp Hy).resolve_left hne
    have hf : f (f x) ≠ f x := by simpa only [inv] using hne.symm
    have H := ok _ hay hf
    rw [inv] at H
    exact noOverlap _ (Finset.mem_insert_self _ _) H
  · exact noOverlap _ Hy (ok _ hax hne)

theorem find_defence {n : ℕ} {m : Cell n} {f : Cell n → Cell n} {A B : Finset (Cell n)}
    (inv : ∀ x, f (f x) = x) (ok : paired f A B) (free : Unoccupied m A B)
    (avail : ∃ z, Unoccupied z (insert m A) B) :
    ∃ r, Unoccupied r (insert m A) B ∧ paired f (insert m A) (insert r B) := by
  have extend (r : Cell n) (mr : f m ≠ m → f m ∈ insert r B) :
      paired f (insert m A) (insert r B) := by
    intro x hx hne
    rcases Finset.mem_insert.mp hx with rfl | ha
    · exact mr hne
    · exact Finset.mem_insert_of_mem (ok _ ha hne)
  by_cases need : f m ≠ m ∧ f m ∉ B
  · have notA : f m ∉ A := by
      intro h
      have hf : f (f m) ≠ f m := by simpa only [inv] using need.1.symm
      have H := ok _ h hf
      rw [inv] at H
      exact free.2 H
    exact ⟨f m,⟨fun h => (Finset.mem_insert.mp h).elim need.1 notA,need.2⟩,
      extend _ (fun _ => Finset.mem_insert_self _ _)⟩
  · obtain ⟨r,hr⟩ := avail
    refine ⟨r,hr,extend _ (fun hne => Finset.mem_insert_of_mem ?_)⟩
    by_contra hn
    exact need ⟨hne,hn⟩

theorem paired_no_win {n : ℕ} {b : Cell n} {f : Cell n → Cell n}
    (inv : ∀ x, f (f x) = x) (cover : protectedSquares b f)
    {X Y : Finset SquareAchievement.Cell} (win : P1CanWin n X Y) :
    ∀ A B : Finset (Cell n), X = liftCells A → Y = liftCells B →
      b ∈ B → Disjoint A B → paired f A B → False := by
  induction win with
  | now m hm sq =>
    intro A B hX hY hb disj ok
    subst_vars
    obtain ⟨c,rfl,free⟩ := of_free hm
    exact cannot_finish inv cover hb disj ok free ((square_iff _).mpr (by simpa using sq))
  | step m hm avail _ _ ih =>
    intro A B hX hY hb disj ok
    subst_vars
    obtain ⟨c,rfl,free⟩ := of_free hm
    obtain ⟨z,hz⟩ := avail
    obtain ⟨z',_,hz'⟩ := of_free (A := insert c A) (B := B) (m := z) (by simpa using hz)
    obtain ⟨r,hr,hrOk⟩ := find_defence inv ok free ⟨z',hz'⟩
    have hr' := (free_iff r (insert c A) B).mpr hr
    rw [lift_insert] at hr'
    apply ih _ hr' (insert c A) (insert r B) (by simp) (by simp) (Finset.mem_insert_of_mem hb) _ hrOk
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    rcases Finset.mem_insert.mp hxb with rfl | hxB
    · exact hr.1 hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact free.2 hxB
    · exact Finset.disjoint_left.mp disj hxA hxB

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

def boardIndex (p : Cell 4) := 4*p.1.val+p.2.val
def boardCell (k : ℕ) : Cell 4 := (⟨(k/4)%4, by omega⟩, ⟨k%4, by omega⟩)
def answers : List ℕ := [5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
def partnerRows : List (List ℕ) := [
  [0, 3, 8, 1, 14, 5, 7, 6, 2, 13, 11, 10, 15, 9, 4, 12],
  [15, 1, 8, 11, 12, 5, 7, 6, 2, 13, 14, 3, 4, 9, 10, 0],
  [8, 3, 2, 1, 14, 5, 7, 6, 0, 13, 11, 10, 15, 9, 4, 12],
  [15, 11, 8, 3, 12, 5, 7, 6, 2, 13, 14, 1, 4, 9, 10, 0],
  [8, 3, 7, 1, 4, 5, 14, 2, 0, 13, 11, 10, 15, 9, 6, 12],
  [2, 4, 0, 11, 1, 5, 6, 13, 9, 8, 14, 3, 15, 7, 10, 12],
  [8, 3, 7, 1, 14, 5, 6, 2, 0, 13, 11, 10, 15, 9, 4, 12],
  [8, 3, 6, 1, 14, 5, 2, 7, 0, 13, 11, 10, 15, 9, 4, 12],
  [2, 3, 0, 1, 14, 5, 7, 6, 8, 13, 11, 10, 15, 9, 4, 12],
  [2, 11, 0, 15, 12, 5, 7, 6, 13, 9, 14, 1, 4, 8, 10, 3],
  [15, 3, 8, 1, 12, 5, 7, 6, 2, 13, 10, 14, 4, 9, 11, 0],
  [2, 9, 0, 15, 12, 5, 7, 6, 13, 1, 14, 11, 4, 8, 10, 3],
  [15, 3, 8, 1, 14, 5, 7, 6, 2, 13, 11, 10, 12, 9, 4, 0],
  [2, 11, 0, 15, 12, 5, 7, 6, 9, 8, 14, 1, 4, 13, 10, 3],
  [8, 3, 7, 1, 6, 5, 4, 2, 0, 13, 11, 10, 15, 9, 14, 12],
  [12, 3, 8, 1, 14, 5, 7, 6, 2, 13, 11, 10, 0, 9, 4, 15]]
def answer (p : Cell 4) := boardCell (answers.getD (boardIndex p) 0)
def partner (p x : Cell 4) := boardCell ((partnerRows.getD (boardIndex p) []).getD (boardIndex x) 0)
end SquareAchievementPort
namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

instance {n : ℕ} (b : Cell n) (f : Cell n → Cell n) : Decidable (protectedSquares b f) := by
  unfold protectedSquares
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pairing_certificate : ∀ c : Cell 4, answer c ≠ c ∧ partner c c = c ∧
    (∀ x, partner c (partner c x) = x) ∧ protectedSquares (answer c) (partner c) := by
  decide +kernel

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

theorem block_opening {n : ℕ} (defend : ∀ c : Cell n, ∃ (b : Cell n) (f : Cell n → Cell n),
    b ≠ c ∧ f c = c ∧ (∀ x, f (f x) = x) ∧ protectedSquares b f) :
    ¬ SquareAchievement.P1CanWin n ∅ ∅ := by
  intro h
  cases h with
  | now m _ win =>
    exact (SquareAchievement.not_hasSquare_of_card_lt (by simp : (insert m (∅ : Finset SquareAchievement.Cell)).card < 4)) win
  | step m hm _ _ hw =>
    obtain ⟨c,rfl,_⟩ := of_free (A := (∅ : Finset (Cell n))) (B := ∅) (by simpa using hm)
    obtain ⟨b,f,hne,hfixed,hinv,hcover⟩ := defend c
    have hfree : Unoccupied b ({c} : Finset (Cell n)) ∅ := by simp [Unoccupied,hne]
    have reply := (free_iff _ _ _).mpr hfree
    have eqsingleton (x : Cell n) : liftCells ({x} : Finset (Cell n)) = {cellEmbedding n x} := by
      simp [liftCells]
    rw [eqsingleton,lift_empty] at reply
    have win := hw (cellEmbedding n b) (by simpa using reply)
    apply paired_no_win hinv hcover win {c} {b} (by simp [liftCells]) (by simp [liftCells])
      (by simp) (by simpa using hne.symm)
    intro x hx neq
    have : x=c := Finset.mem_singleton.mp hx
    subst x
    exact (neq hfixed).elim

theorem no_square_no_strategy {n : ℕ} (no : ∀ S : Finset (Cell n), ¬ HasSquare S) {t A B}
    (h : FirstForcesWin n t A B) : False := by
  induction h with
  | won hw _ => exact no _ hw
  | firstMove _ _ _ _ ih => exact ih
  | secondMove _ _ free _ ih =>
    obtain ⟨c,hc⟩ := free
    exact ih c hc

def twoAnswer (c : Cell 2) : Cell 2 := (c.1.rev,c.2)

theorem defend_two : ∀ c : Cell 2, twoAnswer c ≠ c ∧ protectedSquares (twoAnswer c) id := by
  decide +kernel

def threeIndex (c : Cell 3) := 3*c.1.val+c.2.val
def threeCell (k : ℕ) : Cell 3 := (⟨(k/3)%3,by omega⟩,⟨k%3,by omega⟩)
def threeAnswers : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0]
def threePartners : List (List ℕ) := [
  [0, 1, 6, 3, 7, 5, 2, 4, 8],
  [0, 1, 2, 6, 5, 4, 3, 7, 8],
  [0, 1, 2, 6, 5, 4, 3, 7, 8],
  [0, 2, 1, 3, 7, 5, 6, 4, 8],
  [0, 2, 1, 6, 4, 7, 3, 5, 8],
  [0, 2, 1, 3, 7, 5, 6, 4, 8],
  [0, 2, 1, 3, 7, 5, 6, 4, 8],
  [0, 2, 1, 4, 3, 8, 6, 7, 5],
  [0, 1, 2, 6, 5, 4, 3, 7, 8]]
def threeAnswer (c : Cell 3) := threeCell (threeAnswers.getD (threeIndex c) 0)
def threePartner (c x : Cell 3) := threeCell ((threePartners.getD (threeIndex c) []).getD (threeIndex x) 0)

theorem defend_three : ∀ c : Cell 3, threeAnswer c ≠ c ∧ threePartner c c = c ∧
    (∀ x, threePartner c (threePartner c x)=x) ∧ protectedSquares (threeAnswer c) (threePartner c) := by
  decide +kernel

theorem compact_lower (n : ℕ) (hn : n < 5) : ¬ FirstForcesWin n true ∅ ∅ := by
  intro win
  interval_cases n
  · exact SquareAchievement.not_p1CanWin_zero ((starting_iff 0).mp win)
  · apply no_square_no_strategy (n := 1) _ win
    rintro S ⟨i,j,_,_,hij,_⟩
    exact hij.ne (Subsingleton.elim i j)
  · apply block_opening (n := 2) _ ((starting_iff 2).mp win)
    intro c
    exact ⟨twoAnswer c,id,(defend_two c).1,rfl,fun _ => rfl,(defend_two c).2⟩
  · apply block_opening (n := 3) _ ((starting_iff 3).mp win)
    intro c
    exact ⟨threeAnswer c,threePartner c,defend_three c⟩
  · apply block_opening (n := 4) _ ((starting_iff 4).mp win)
    intro c
    exact ⟨answer c,partner c,pairing_certificate c⟩

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

def ix (c : Cell 5) : ℕ := 5*c.1.val+c.2.val
def vertex (k : ℕ) : Cell 5 := (⟨k/5%5, by omega⟩,⟨k%5,by omega⟩)

theorem vertex_ix : ∀ c : Cell 5, vertex (ix c) = c := by decide +kernel
theorem ix_vertex {k : ℕ} (h : k < 25) : ix (vertex k) = k := by
  change 5 * (k / 5 % 5) + k % 5 = k
  omega

def region (a : ℕ) : Finset (Cell 5) := Finset.univ.filter fun c => a.testBit (ix c)
def mark (a k : ℕ) := a ||| 2^k

theorem mem_region {c : Cell 5} {a : ℕ} : c ∈ region a ↔ a.testBit (ix c) = true := by
  simp [region]

theorem region_mark {a k : ℕ} (hk : k < 25) :
    region (mark a k) = insert (vertex k) (region a) := by
  ext c
  simp only [mem_region,Finset.mem_insert,mark,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  have he : k = ix c ↔ c = vertex k := by
    constructor
    · rintro rfl; exact (vertex_ix c).symm
    · rintro rfl; exact (ix_vertex hk).symm
  tauto

def quad (a b c d : ℕ) : ℕ := 2^a ||| 2^b ||| 2^c ||| 2^d

theorem subset_mask (a z : ℕ) :
    a &&& z = z ↔ ∀ i, z.testBit i = true → a.testBit i = true := by
  constructor
  · intro h i hi
    have hh := congrArg (fun n : ℕ => n.testBit i) h
    simpa only [Nat.testBit_and,hi,Bool.and_true] using hh
  · intro H
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : z.testBit i
    · simp
    · simp [H i h]

theorem subset_quad (a i j k l : ℕ) :
    a &&& quad i j k l = quad i j k l ↔
    a.testBit i = true ∧ a.testBit j = true ∧ a.testBit k = true ∧ a.testBit l = true := by
  rw [subset_mask]
  simp only [quad,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro H
    exact ⟨H i (by tauto),H j (by tauto),H k (by tauto),H l (by tauto)⟩
  · rintro ⟨hi,hj,hk,hl⟩ q h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> assumption

def cornerMask (i j k l : Fin 5) :=
  quad (ix (i,k)) (ix (i,l)) (ix (j,k)) (ix (j,l))

def squareMasks : List ℕ := [99, 198, 396, 792, 3168, 6336, 12672, 25344, 101376, 202752, 405504, 811008, 3244032, 6488064, 12976128, 25952256, 5125, 10250, 20500, 164000, 328000, 656000, 5248000, 10496000, 20992000, 294921, 589842, 9437472, 18874944, 17825809]

theorem mask_complete : ∀ i j k l : Fin 5, i < j → k < l → j.val-i.val=l.val-k.val →
    cornerMask i j k l ∈ squareMasks := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem mask_valid : ∀ m ∈ squareMasks, ∃ i j k l : Fin 5, i < j ∧ k < l ∧
    j.val-i.val=l.val-k.val ∧ m=cornerMask i j k l := by decide +kernel

def won (a : ℕ) : Bool := squareMasks.any fun q => a &&& q == q

theorem won_iff (a : ℕ) : won a = true ↔ HasSquare (region a) := by
  rw [won,List.any_eq_true]
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨i,j,k,l,hij,hkl,hs,rfl⟩ := mask_valid m hm
    obtain ⟨h00,h01,h10,h11⟩ := (subset_quad ..).mp (eq_of_beq h)
    exact ⟨i,j,k,l,hij,hkl,hs,mem_region.mpr h00,mem_region.mpr h01,mem_region.mpr h10,mem_region.mpr h11⟩
  · rintro ⟨i,j,k,l,hij,hkl,hs,h00,h01,h10,h11⟩
    refine ⟨_,mask_complete i j k l hij hkl hs,beq_iff_eq.mpr ?_⟩
    apply (subset_quad ..).mpr
    exact ⟨mem_region.mp h00,mem_region.mp h01,mem_region.mp h10,mem_region.mp h11⟩

def avail (a b k : ℕ) : Bool := decide (k<25) && !(a.testBit k) && !(b.testBit k)
def safe (a b : ℕ) : Bool := (List.range 25).all fun k => !(avail a b k) || !(won (mark b k))

theorem avail_spec {a b k : ℕ} (h : avail a b k = true) :
    k < 25 ∧ Unoccupied (vertex k) (region a) (region b) := by
  simp only [avail,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  refine ⟨h.1.1,?_,?_⟩
  · simpa only [mem_region,ix_vertex h.1.1,h.1.2] using Bool.false_ne_true
  · simpa only [mem_region,ix_vertex h.1.1,h.2] using Bool.false_ne_true

theorem ix_lt (c : Cell 5) : ix c < 25 := by
  have h := c.1.isLt
  have h' := c.2.isLt
  unfold ix
  omega

theorem avail_of_mem {a b : ℕ} {c : Cell 5} (h : Unoccupied c (region a) (region b)) :
    avail a b (ix c) = true := by
  obtain ⟨ha,hb⟩ := h
  simp only [mem_region,Bool.not_eq_true] at ha hb
  simp [avail,ix_lt,ha,hb]

theorem safe_reply {a b : ℕ} {c : Cell 5} (h : safe a b = true)
    (hc : Unoccupied c (region a) (region b)) : ¬ HasSquare (insert c (region b)) := by
  have H := List.all_eq_true.mp h (ix c) (List.mem_range.mpr (ix_lt c))
  simp only [avail_of_mem hc,Bool.not_true,Bool.false_or,Bool.not_eq_true'] at H
  intro hsq
  have hw : won (mark b (ix c)) = true := (won_iff _).mpr (by simpa only [region_mark (ix_lt c),vertex_ix] using hsq)
  simp [hw] at H

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid
open SquareAchievement (P1CanWin)

abbrev Winning (a b : ℕ) : Prop := P1CanWin 5 (liftCells (region a)) (liftCells (region b))

def finishAt (a b t : ℕ) : Bool := avail a b t && won (mark a t)

theorem finish_after {a b t r : ℕ} (ht : finishAt a b t = true)
    (hne : t ≠ r) : Winning a (mark b r) := by
  obtain ⟨ht,hwin⟩ := Bool.and_eq_true_iff.mp ht
  have ⟨hlt,hfree⟩ := avail_spec ht
  have hv : avail a (mark b r) t = true := by
    unfold avail at ht ⊢
    simpa [mark,Nat.testBit_two_pow,Ne.symm hne] using ht
  apply P1CanWin.now (cellEmbedding 5 (vertex t)) ((free_iff _ _ _).mpr (avail_spec hv).2)
  have H := (square_iff _).mp ((won_iff _).mp hwin)
  simpa only [region_mark hlt,lift_insert] using H

theorem certified_step {a b m : ℕ} (hm : avail a b m = true)
    (hsafe : safe (mark a m) b = true) (nonempty : ∃ r, avail (mark a m) b r = true)
    (each : ∀ r, avail (mark a m) b r = true → Winning (mark a m) (mark b r)) :
    Winning a b := by
  obtain ⟨hm25,free⟩ := avail_spec hm
  have state : liftCells (region (mark a m)) =
      insert (cellEmbedding 5 (vertex m)) (liftCells (region a)) := by
    rw [region_mark hm25,lift_insert]
  apply P1CanWin.step _ ((free_iff _ _ _).mpr free)
  · obtain ⟨r,hr⟩ := nonempty
    have H := (free_iff _ _ _).mpr (avail_spec hr).2
    exact ⟨_,state ▸ H⟩
  · intro d hd
    rw [← state] at hd
    obtain ⟨c,rfl,hc⟩ := of_free hd
    intro h
    exact safe_reply hsafe hc ((square_iff _).mpr (by simpa only [lift_insert] using h))
  · intro d hd
    rw [← state] at hd ⊢
    obtain ⟨c,rfl,hc⟩ := of_free hd
    have H := each (ix c) (avail_of_mem hc)
    simpa only [Winning,region_mark (ix_lt c),vertex_ix,lift_insert] using H

/-- Cells use row-major numbers from 0 to 24. A fork names a move and two
immediate winning threats. A forcing move names its threat and the strategy
after the forced block. A branch lists each legal reply with its continuation.
A saved node reuses a previously certified position with exactly the same
two bit masks. -/
inductive Plan where
  | fork (m t u : ℕ)
  | force (m t : ℕ) (next : Plan)
  | branch (m : ℕ) (next : List (ℕ × Plan))
  | saved

def common (a b m : ℕ) : Bool := avail a b m && safe (mark a m) b

def verify (seen : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Plan → Bool
  | 0, _, _, _ => false
  | _ + 1, a, b, .saved => seen a b
  | _ + 1, a, b, .fork m t u =>
    let p := mark a m
    common a b m && finishAt p b t && finishAt p b u && decide (t ≠ u)
  | n + 1, a, b, .force m t next =>
    let p := mark a m
    common a b m && finishAt p b t && verify seen n p (mark b t) next
  | n + 1, a, b, .branch m next =>
    let p := mark a m
    let rs := (List.range 25).filter (avail p b)
    common a b m && !rs.isEmpty &&
      rs.all (fun r => next.any fun entry => entry.1 == r && verify seen n p (mark b r) entry.2)

theorem verify_sound {seen : ℕ → ℕ → Bool} (known : ∀ a b, seen a b = true → Winning a b) :
    ∀ n a b plan, verify seen n a b plan = true → Winning a b := by
  intro n
  induction n with
  | zero => simp [verify]
  | succ n ih =>
    intro a b plan
    cases plan with
    | saved => exact known a b
    | fork m t u =>
      simp only [verify,common,Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨⟨⟨⟨hm,hs⟩,ht⟩,hu⟩,htne⟩
      apply certified_step hm hs ⟨t,(Bool.and_eq_true_iff.mp ht).1⟩
      intro r _
      by_cases h : t=r
      · exact finish_after hu (h ▸ htne).symm
      · exact finish_after ht h
    | force m t next =>
      simp only [verify,common,Bool.and_eq_true]
      rintro ⟨⟨⟨hm,hs⟩,ht⟩,hn⟩
      apply certified_step hm hs ⟨t,(Bool.and_eq_true_iff.mp ht).1⟩
      intro r _
      by_cases h : t=r
      · subst r; exact ih _ _ _ hn
      · exact finish_after ht h
    | branch m next =>
      simp only [verify,common,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.any_eq_true,
        List.mem_filter,List.mem_range,beq_iff_eq]
      rintro ⟨⟨⟨hm,hs⟩,ne⟩,br⟩
      have nonempty : ∃ r, avail (mark a m) b r = true := by
        cases h : (List.range 25).filter (avail (mark a m) b) with
        | nil => simp [h] at ne
        | cons x xs =>
          have H : x ∈ (List.range 25).filter (avail (mark a m) b) := by simp [h]
          exact ⟨x,(List.mem_filter.mp H).2⟩
      apply certified_step hm hs nonempty
      intro r hr
      obtain ⟨z,_,_,hv⟩ := br r ⟨(avail_spec hr).1,hr⟩
      exact ih _ _ _ hv

end SquareAchievementPort

namespace SquareAchievementPort

structure CertifiedPosition where
  first : ℕ
  second : ℕ
  wins : Winning first second

def seen (prior : List CertifiedPosition) (a b : ℕ) : Bool :=
  prior.any fun c => c.first == a && c.second == b

theorem seen_sound (prior : List CertifiedPosition) (a b : ℕ)
    (h : seen prior a b = true) : Winning a b := by
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,rfl⟩ := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using hc
  exact c.wins

def certify (prior : List CertifiedPosition) (a b : ℕ) (plan : Plan)
    (h : verify (seen prior) 14 a b plan = true) : CertifiedPosition :=
  ⟨a,b,verify_sound (seen_sound prior) _ a b plan h⟩

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

def turnCell (d : Fin 8) (c : Cell 5) : Cell 5 :=
  let (x,y) := c
  match d.val with
  | 0 => (x,y)
  | 1 => (y,x.rev)
  | 2 => (x.rev,y.rev)
  | 3 => (y.rev,x)
  | 4 => (x,y.rev)
  | 5 => (x.rev,y)
  | 6 => (y,x)
  | _ => (y.rev,x.rev)

def undoTurn (d : Fin 8) : Fin 8 := if d=1 then 3 else if d=3 then 1 else d

theorem two_turns : ∀ (d : Fin 8) (c : Cell 5),
    turnCell (undoTurn d) (turnCell d c) = c ∧ turnCell d (turnCell (undoTurn d) c) = c := by
  decide +kernel

def symmetry (d : Fin 8) : Cell 5 ≃ Cell 5 where
  toFun := turnCell d
  invFun := turnCell (undoTurn d)
  left_inv c := (two_turns d c).1
  right_inv c := (two_turns d c).2

def fourCorners (i j k l : Fin 5) : Finset (Cell 5) := {(i,k),(i,l),(j,k),(j,l)}

def patterns : List (Finset (Cell 5)) := [
  fourCorners 0 1 0 1, fourCorners 0 1 1 2, fourCorners 0 1 2 3, fourCorners 0 1 3 4,
  fourCorners 1 2 0 1, fourCorners 1 2 1 2, fourCorners 1 2 2 3, fourCorners 1 2 3 4,
  fourCorners 2 3 0 1, fourCorners 2 3 1 2, fourCorners 2 3 2 3, fourCorners 2 3 3 4,
  fourCorners 3 4 0 1, fourCorners 3 4 1 2, fourCorners 3 4 2 3, fourCorners 3 4 3 4,
  fourCorners 0 2 0 2, fourCorners 0 2 1 3, fourCorners 0 2 2 4, fourCorners 1 3 0 2,
  fourCorners 1 3 1 3, fourCorners 1 3 2 4, fourCorners 2 4 0 2, fourCorners 2 4 1 3,
  fourCorners 2 4 2 4, fourCorners 0 3 0 3, fourCorners 0 3 1 4, fourCorners 1 4 0 3,
  fourCorners 1 4 1 4, fourCorners 0 4 0 4]

local instance (S : Finset (Cell 5)) : Decidable (HasSquare S) := by
  unfold HasSquare
  infer_instance

theorem pattern_complete : ∀ i j k l : Fin 5, i<j → k<l → j.val-i.val=l.val-k.val →
    fourCorners i j k l ∈ patterns := by decide +kernel

theorem has_four_corners (i j k l : Fin 5) (hij : i<j) (hkl : k<l)
    (he : j.val-i.val=l.val-k.val) : HasSquare (fourCorners i j k l) :=
  ⟨i,j,k,l,hij,hkl,he,by simp [fourCorners],by simp [fourCorners],
    by simp [fourCorners],by simp [fourCorners]⟩

theorem pattern_valid (Q : Finset (Cell 5)) (hQ : Q ∈ patterns) : HasSquare Q := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact has_four_corners _ _ _ _ (by decide) (by decide) (by decide)

theorem pattern_iff (S : Finset (Cell 5)) : HasSquare S ↔ ∃ Q ∈ patterns, Q ⊆ S := by
  constructor
  · rintro ⟨i,j,k,l,hij,hkl,he,h00,h01,h10,h11⟩
    refine ⟨_,pattern_complete _ _ _ _ hij hkl he,?_⟩
    intro x hx
    simp only [fourCorners,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rintro ⟨Q,hQ,sub⟩
    obtain ⟨i,j,k,l,hij,hkl,he,h00,h01,h10,h11⟩ := pattern_valid Q hQ
    exact ⟨i,j,k,l,hij,hkl,he,sub h00,sub h01,sub h10,sub h11⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem patterns_check : ∀ d : Fin 8,
    patterns.all (fun Q => decide (Q.map (symmetry d).toEmbedding ∈ patterns)) = true := by
  decide +kernel

theorem closed_patterns (d : Fin 8) (Q : Finset (Cell 5)) (h : Q ∈ patterns) :
    Q.map (symmetry d).toEmbedding ∈ patterns :=
  of_decide_eq_true (List.all_eq_true.mp (patterns_check d) Q h)

theorem move_square (d : Fin 8) (S : Finset (Cell 5)) (h : HasSquare S) :
    HasSquare (S.map (symmetry d).toEmbedding) := by
  obtain ⟨Q,hQ,sub⟩ := (pattern_iff _).mp h
  exact (pattern_iff _).mpr ⟨_,closed_patterns d Q hQ,Finset.map_subset_map.mpr sub⟩

theorem recover_map (d : Fin 8) (S : Finset (Cell 5)) :
    (S.map (symmetry d).toEmbedding).map (symmetry (undoTurn d)).toEmbedding = S := by
  ext c
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    simpa only [Equiv.toEmbedding_apply,symmetry,Equiv.coe_fn_mk,(two_turns d x).1] using hx
  · intro hc
    exact Finset.mem_map.mpr ⟨_,Finset.mem_map.mpr ⟨c,hc,rfl⟩,(two_turns d c).1⟩

theorem move_square_iff (d : Fin 8) (S : Finset (Cell 5)) :
    HasSquare (S.map (symmetry d).toEmbedding) ↔ HasSquare S := by
  refine ⟨?_,move_square d S⟩
  intro h
  simpa only [recover_map] using move_square (undoTurn d) _ h

theorem move_free (d : Fin 8) (m : Cell 5) (A B : Finset (Cell 5)) :
    Unoccupied (symmetry d m) (A.map (symmetry d).toEmbedding) (B.map (symmetry d).toEmbedding) ↔
    Unoccupied m A B := by simp [Unoccupied]

theorem move_strategy {t A B} (d : Fin 8) (h : FirstForcesWin 5 t A B) :
    FirstForcesWin 5 t (A.map (symmetry d).toEmbedding) (B.map (symmetry d).toEmbedding) := by
  induction h with
  | won ha hb => exact .won ((move_square_iff ..).mpr ha) (fun h => hb ((move_square_iff ..).mp h))
  | firstMove ha hb hm _ ih =>
    apply FirstForcesWin.firstMove (fun h => ha ((move_square_iff ..).mp h)) (fun h => hb ((move_square_iff ..).mp h)) ((move_free d _ _ _).mpr hm)
    simpa only [Finset.map_insert,Equiv.toEmbedding_apply] using ih
  | secondMove ha hb existsFree _ ih =>
    apply FirstForcesWin.secondMove (fun h => ha ((move_square_iff ..).mp h)) (fun h => hb ((move_square_iff ..).mp h))
    · obtain ⟨r,hr⟩ := existsFree
      exact ⟨_,(move_free d r _ _).mpr hr⟩
    · intro r hr
      obtain ⟨c,rfl⟩ := (symmetry d).surjective r
      simpa only [Finset.map_insert,Equiv.toEmbedding_apply] using ih c ((move_free d c _ _).mp hr)

def representatives : List (Fin 25) := [0,5,10,18,17]

theorem fixes_center : ∀ d : Fin 8, symmetry d (vertex 12) = vertex 12 := by decide +kernel

theorem covers_replies : ∀ c : Cell 5, c ≠ vertex 12 →
    ∃ s ∈ representatives, ∃ d : Fin 8, symmetry d (vertex s.val) = c := by decide +kernel

end SquareAchievementPort

namespace SquareAchievementPort

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos145 : CertifiedPosition :=
  certify [] 8654976 10243
    (.branch 3 [
      (2, (.force 17 22 (.fork 19 9 24))),
      (4, (.force 2 8 (.force 17 22 (.fork 19 9 24)))),
      (5, (.branch 6 [
        (2, (.force 8 16 (.force 4 9 (.force 22 17 (.fork 24 14 19))))),
        (4, (.fork 8 2 16)),
        (8, (.force 17 22 (.fork 19 9 24))),
        (9, (.fork 8 2 16)),
        (10, (.fork 8 2 16)),
        (14, (.fork 8 2 16)),
        (15, (.fork 8 2 16)),
        (16, (.force 2 8 (.force 17 22 (.fork 19 9 24)))),
        (17, (.fork 8 2 16)),
        (19, (.fork 8 2 16)),
        (20, (.fork 8 2 16)),
        (21, (.fork 8 2 16)),
        (22, (.fork 8 2 16)),
        (24, (.fork 8 2 16))
      ])),
      (6, (.branch 5 [
        (2, (.fork 17 15 22)),
        (4, (.fork 8 2 20)),
        (8, (.fork 17 15 22)),
        (9, (.fork 8 2 20)),
        (10, (.fork 8 2 20)),
        (14, (.fork 8 2 20)),
        (15, (.fork 8 2 20)),
        (16, (.fork 8 2 20)),
        (17, (.fork 8 2 20)),
        (19, (.fork 8 2 20)),
        (20, (.fork 17 15 22)),
        (21, (.fork 8 2 20)),
        (22, (.fork 8 2 20)),
        (24, (.fork 8 2 20))
      ])),
      (8, (.force 17 22 (.fork 19 9 24))),
      (9, (.force 2 8 (.force 14 4 (.fork 22 17 24)))),
      (10, (.force 2 8 (.force 14 4 (.fork 22 17 24)))),
      (14, (.force 8 2 (.force 4 9 (.force 5 20 (.fork 17 15 22))))),
      (15, (.force 2 8 (.force 14 4 (.fork 22 17 24)))),
      (16, (.force 2 8 (.force 17 22 (.fork 19 9 24)))),
      (17, (.force 2 8 (.force 14 4 (.fork 24 19 22)))),
      (19, (.force 2 8 (.force 22 17 (.fork 14 4 24)))),
      (20, (.force 2 8 (.force 14 4 (.fork 24 19 22)))),
      (21, (.force 2 8 (.force 14 4 (.fork 22 17 24)))),
      (22, (.force 8 2 (.force 5 20 (.force 16 6 (.force 17 15 (.fork 9 4 19)))))),
      (24, (.force 8 2 (.force 4 9 (.force 5 20 (.fork 17 15 22)))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos388 : CertifiedPosition :=
  certify [gamePos145] 266368 10241
    (.branch 23 [
      (1, .saved),
      (2, (.force 17 22 (.fork 19 9 24))),
      (3, (.branch 1 [
        (2, (.force 17 22 (.fork 19 9 24))),
        (4, (.force 2 6 (.force 17 22 (.fork 19 9 24)))),
        (5, (.force 6 2 (.force 8 16 (.force 17 22 (.fork 19 9 24))))),
        (6, (.force 17 22 (.fork 19 9 24))),
        (8, (.force 2 6 (.force 17 22 (.fork 19 9 24)))),
        (9, (.force 2 6 (.force 17 22 (.force 5 15 (.force 4 14 (.force 8 20 (.fork 19 16 24))))))),
        (10, (.force 6 2 (.force 16 8 (.fork 19 4 24)))),
        (14, (.force 2 6 (.force 17 22 (.fork 19 9 24)))),
        (15, (.force 2 6 (.force 4 14 (.fork 19 16 24)))),
        (16, (.force 2 6 (.force 4 14 (.force 17 22 (.fork 19 9 24))))),
        (17, (.force 2 6 (.force 4 14 (.fork 19 16 24)))),
        (19, (.force 2 6 (.force 14 4 (.fork 22 17 24)))),
        (20, (.force 2 6 (.force 4 14 (.fork 19 16 24)))),
        (21, (.force 2 6 (.force 4 14 (.fork 19 16 24)))),
        (22, (.force 2 6 (.force 4 14 (.fork 19 16 24)))),
        (24, (.force 2 6 (.force 4 14 (.force 17 22 (.fork 19 9 16)))))
      ])),
      (4, (.force 17 22 (.fork 19 9 24))),
      (5, (.force 17 22 (.fork 19 9 24))),
      (6, (.force 17 22 (.fork 19 9 24))),
      (8, (.force 17 22 (.fork 19 9 24))),
      (9, (.force 17 22 (.force 5 15 (.force 8 20 (.force 2 3 (.force 1 6 (.force 4 14 (.fork 19 16 24)))))))),
      (10, (.force 17 22 (.fork 19 9 24))),
      (14, (.force 17 22 (.fork 19 9 24))),
      (15, (.force 17 22 (.fork 19 9 24))),
      (16, (.force 17 22 (.fork 19 9 24))),
      (17, (.force 24 19 (.force 22 14 (.branch 8 [
        (1, (.force 3 2 (.fork 20 5 10))),
        (2, (.fork 20 5 10)),
        (3, (.branch 1 [
          (2, (.fork 20 5 10)),
          (4, (.fork 6 2 16)),
          (5, (.fork 6 2 16)),
          (6, (.fork 20 5 10)),
          (9, (.fork 6 2 16)),
          (10, (.fork 6 2 16)),
          (15, (.fork 6 2 16)),
          (16, (.fork 20 5 10)),
          (20, (.fork 6 2 16)),
          (21, (.fork 6 2 16))
        ])),
        (4, (.fork 20 5 10)),
        (5, (.force 3 2 (.force 6 16 (.fork 9 4 21)))),
        (6, (.fork 20 5 10)),
        (9, (.fork 20 5 10)),
        (10, (.force 3 2 (.force 5 20 (.force 9 4 (.fork 6 16 21))))),
        (15, (.fork 20 5 10)),
        (16, (.fork 20 5 10)),
        (20, (.force 3 2 (.force 6 16 (.fork 9 4 21)))),
        (21, (.fork 20 5 10))
      ])))),
      (19, (.force 22 17 (.force 14 24 (.force 2 4 (.force 20 10 (.fork 8 3 5)))))),
      (20, (.force 17 22 (.fork 19 9 24))),
      (21, (.force 17 22 (.fork 19 9 24))),
      (22, (.force 19 24 (.branch 8 [
        (1, (.force 3 2 (.fork 9 4 17))),
        (2, (.force 6 16 (.force 17 9 (.fork 5 15 20)))),
        (3, (.branch 1 [
          (2, (.fork 16 4 6)),
          (4, (.force 20 5 (.fork 6 2 16))),
          (5, (.fork 6 2 16)),
          (6, (.force 4 16 (.force 2 14 (.force 5 20 (.fork 17 9 15))))),
          (9, (.fork 6 2 16)),
          (10, (.fork 6 2 16)),
          (14, (.fork 6 2 16)),
          (15, (.fork 6 2 16)),
          (16, (.force 2 6 (.force 4 14 (.force 5 20 (.fork 17 9 15))))),
          (17, (.fork 6 2 16)),
          (20, (.force 4 16 (.fork 2 6 14))),
          (21, (.fork 6 2 16))
        ])),
        (4, (.force 20 5 (.force 6 16 (.fork 2 1 3)))),
        (5, (.force 3 2 (.fork 9 4 17))),
        (6, (.force 3 2 (.fork 9 4 17))),
        (9, (.force 6 16 (.fork 2 1 3))),
        (10, (.force 2 3 (.force 1 6 (.force 5 20 (.fork 4 14 16))))),
        (14, (.force 2 3 (.force 1 6 (.force 4 16 (.force 5 20 (.fork 17 9 15)))))),
        (15, (.force 2 3 (.force 1 6 (.fork 4 14 16)))),
        (16, (.force 2 3 (.force 1 6 (.force 4 14 (.force 5 20 (.fork 17 9 15)))))),
        (17, (.force 2 3 (.force 1 6 (.fork 4 14 16)))),
        (20, (.branch 4 [
          (1, (.fork 3 2 9)),
          (2, (.fork 9 3 17)),
          (3, (.force 1 16 (.fork 2 6 14))),
          (5, (.fork 2 3 14)),
          (6, (.fork 2 3 14)),
          (9, (.fork 2 3 14)),
          (10, (.fork 2 3 14)),
          (14, (.fork 3 2 9)),
          (15, (.fork 2 3 14)),
          (16, (.fork 2 3 14)),
          (17, (.fork 2 3 14)),
          (21, (.fork 2 3 14))
        ])),
        (21, (.force 3 2 (.fork 9 4 17)))
      ]))),
      (24, (.force 17 22 (.branch 8 [
        (1, (.force 3 2 (.fork 5 15 20))),
        (2, (.fork 5 15 20)),
        (3, (.branch 1 [
          (2, (.fork 5 15 20)),
          (4, (.force 20 5 (.fork 6 2 16))),
          (5, (.fork 6 2 16)),
          (6, (.fork 5 15 20)),
          (9, (.fork 5 15 20)),
          (10, (.fork 5 15 20)),
          (14, (.fork 5 15 20)),
          (15, (.fork 6 2 16)),
          (16, (.fork 5 15 20)),
          (19, (.fork 5 15 20)),
          (20, (.branch 4 [
            (2, (.fork 16 6 19)),
            (5, (.fork 2 6 14)),
            (6, (.fork 19 9 16)),
            (9, (.fork 2 6 14)),
            (10, (.fork 2 6 14)),
            (14, (.fork 6 2 16)),
            (15, (.fork 2 6 14)),
            (16, (.fork 2 6 14)),
            (19, (.fork 2 6 14)),
            (21, (.fork 2 6 14))
          ])),
          (21, (.fork 5 15 20))
        ])),
        (4, (.force 20 5 (.force 6 16 (.fork 2 1 3)))),
        (5, (.force 3 2 (.fork 9 4 19))),
        (6, (.fork 5 15 20)),
        (9, (.fork 5 15 20)),
        (10, (.fork 5 15 20)),
        (14, (.fork 5 15 20)),
        (15, (.force 2 3 (.force 1 6 (.force 4 14 (.fork 19 9 16))))),
        (16, (.fork 5 15 20)),
        (19, (.fork 5 15 20)),
        (20, (.branch 4 [
          (1, (.fork 3 2 9)),
          (2, (.fork 9 3 19)),
          (3, (.branch 1 [
            (2, (.fork 16 6 19)),
            (5, (.fork 2 6 14)),
            (6, (.fork 19 9 16)),
            (9, (.fork 2 6 14)),
            (10, (.fork 2 6 14)),
            (14, (.fork 6 2 16)),
            (15, (.fork 2 6 14)),
            (16, (.fork 2 6 14)),
            (19, (.fork 2 6 14)),
            (21, (.fork 2 6 14))
          ])),
          (5, (.fork 2 3 14)),
          (6, (.fork 2 3 14)),
          (9, (.fork 2 3 14)),
          (10, (.fork 2 3 14)),
          (14, (.fork 3 2 9)),
          (15, (.fork 2 3 14)),
          (16, (.fork 2 3 14)),
          (19, (.fork 2 3 14)),
          (21, (.fork 2 3 14))
        ])),
        (21, (.fork 5 15 20))
      ])))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos581 : CertifiedPosition :=
  certify [] 12587136 10243
    (.branch 3 [
      (2, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (4, (.force 2 8 (.force 18 17 (.fork 24 14 19)))),
      (5, (.branch 6 [
        (2, (.force 10 20 (.force 17 18 (.force 21 16 (.fork 9 19 24))))),
        (4, (.force 2 8 (.force 10 20 (.force 24 14 (.force 9 21 (.fork 17 18 19)))))),
        (8, (.force 10 20 (.force 17 18 (.force 21 16 (.fork 9 19 24))))),
        (9, (.force 2 8 (.fork 14 4 24))),
        (10, (.force 2 8 (.fork 14 4 24))),
        (14, (.force 8 2 (.fork 18 16 17))),
        (15, (.force 2 8 (.fork 14 4 24))),
        (16, (.force 2 8 (.fork 14 4 24))),
        (17, (.force 2 8 (.fork 14 4 24))),
        (18, (.force 2 8 (.fork 14 4 24))),
        (19, (.force 2 8 (.fork 14 4 24))),
        (20, (.force 2 8 (.fork 14 4 24))),
        (21, (.force 2 8 (.fork 14 4 24))),
        (24, (.force 8 2 (.fork 18 16 17)))
      ])),
      (6, (.branch 5 [
        (2, (.fork 17 15 18)),
        (4, (.fork 8 2 20)),
        (8, (.fork 17 15 18)),
        (9, (.fork 8 2 20)),
        (10, (.fork 8 2 20)),
        (14, (.fork 8 2 20)),
        (15, (.fork 8 2 20)),
        (16, (.fork 8 2 20)),
        (17, (.fork 8 2 20)),
        (18, (.fork 8 2 20)),
        (19, (.fork 8 2 20)),
        (20, (.fork 17 15 18)),
        (21, (.fork 8 2 20)),
        (24, (.fork 8 2 20))
      ])),
      (8, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (9, (.force 2 8 (.fork 14 4 24))),
      (10, (.force 2 8 (.fork 14 4 24))),
      (14, (.force 8 2 (.fork 20 5 10))),
      (15, (.force 2 8 (.fork 14 4 24))),
      (16, (.force 2 8 (.fork 14 4 24))),
      (17, (.force 2 8 (.fork 14 4 24))),
      (18, (.force 2 8 (.fork 14 4 24))),
      (19, (.force 2 8 (.fork 14 4 24))),
      (20, (.force 2 8 (.fork 14 4 24))),
      (21, (.force 2 8 (.fork 14 4 24))),
      (24, (.force 8 2 (.fork 20 5 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos702 : CertifiedPosition :=
  certify [] 12587136 10249
    (.branch 1 [
      (2, (.force 10 20 (.force 17 18 (.force 15 5 (.force 16 21 (.fork 19 4 9)))))),
      (4, (.force 2 6 (.force 10 20 (.force 24 14 (.fork 18 17 19))))),
      (5, (.force 2 6 (.force 10 20 (.fork 14 4 24)))),
      (6, (.force 10 20 (.force 14 24 (.force 4 2 (.force 16 19 (.fork 17 18 21)))))),
      (8, (.force 2 6 (.fork 14 4 24))),
      (9, (.force 2 6 (.fork 14 4 24))),
      (10, (.force 6 2 (.force 14 24 (.force 17 18 (.force 15 5 (.force 16 21 (.fork 19 4 9))))))),
      (14, (.force 6 2 (.force 18 17 (.force 8 16 (.fork 20 5 10))))),
      (15, (.force 18 17 (.fork 24 14 19))),
      (16, (.force 2 6 (.fork 14 4 24))),
      (17, (.force 2 6 (.fork 14 4 24))),
      (18, (.branch 15 [
        (2, (.force 5 17 (.fork 20 8 10))),
        (4, (.force 2 6 (.force 5 17 (.fork 20 8 10)))),
        (5, (.force 2 6 (.force 10 20 (.fork 14 4 24)))),
        (6, (.force 5 17 (.fork 20 8 10))),
        (8, (.force 5 17 (.force 6 2 (.force 20 10 (.force 21 16 (.fork 24 9 14)))))),
        (9, (.force 2 6 (.fork 14 4 24))),
        (10, (.force 2 6 (.force 5 17 (.fork 14 4 24)))),
        (14, (.branch 19 [
          (2, (.fork 17 5 9)),
          (4, (.fork 17 5 9)),
          (5, (.force 6 2 (.force 9 17 (.force 16 4 (.fork 20 10 21))))),
          (6, (.fork 17 5 9)),
          (8, (.force 9 17 (.force 2 6 (.force 16 4 (.fork 20 10 21))))),
          (9, (.branch 8 [
            (2, (.fork 5 17 20)),
            (4, (.fork 5 17 20)),
            (5, (.force 6 2 (.force 16 4 (.fork 20 10 21)))),
            (6, (.fork 5 17 20)),
            (10, (.fork 5 17 20)),
            (16, (.fork 5 17 20)),
            (17, (.fork 20 5 10)),
            (20, (.force 6 2 (.force 17 5 (.fork 16 4 21)))),
            (21, (.fork 5 17 20)),
            (24, (.fork 5 17 20))
          ])),
          (10, (.fork 17 5 9)),
          (16, (.fork 17 5 9)),
          (17, (.force 2 6 (.force 16 4 (.fork 20 10 21)))),
          (20, (.fork 17 5 9)),
          (21, (.fork 17 5 9)),
          (24, (.fork 17 5 9))
        ])),
        (16, (.force 5 17 (.fork 20 8 10))),
        (17, (.force 2 6 (.fork 14 4 24))),
        (19, (.force 14 24 (.fork 2 4 6))),
        (20, (.force 2 6 (.fork 14 4 24))),
        (21, (.force 2 6 (.fork 14 4 24))),
        (24, (.force 2 6 (.force 5 17 (.fork 20 8 10))))
      ])),
      (19, (.force 2 6 (.fork 14 4 24))),
      (20, (.force 2 6 (.fork 14 4 24))),
      (21, (.force 2 6 (.fork 14 4 24))),
      (24, (.force 2 6 (.force 4 14 (.force 10 20 (.force 19 16 (.fork 17 9 18))))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos763 : CertifiedPosition :=
  certify [gamePos581, gamePos702] 4198528 10241
    (.branch 23 [
      (1, .saved),
      (2, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (3, .saved),
      (4, (.force 10 20 (.force 24 14 (.fork 18 17 19)))),
      (5, (.force 10 20 (.force 14 24 (.force 4 2 (.force 17 18 (.force 16 21 (.fork 19 1 9))))))),
      (6, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (8, (.force 10 20 (.force 14 24 (.force 4 2 (.force 17 18 (.force 15 5 (.force 16 21 (.fork 19 1 9)))))))),
      (9, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (10, (.force 14 24 (.force 4 2 (.force 17 18 (.force 16 21 (.fork 19 1 9)))))),
      (14, (.force 18 17 (.force 24 19 (.branch 8 [
        (1, (.force 3 2 (.fork 20 5 10))),
        (2, (.fork 20 5 10)),
        (3, (.branch 1 [
          (2, (.fork 20 5 10)),
          (4, (.fork 6 2 16)),
          (5, (.fork 6 2 16)),
          (6, (.fork 20 5 10)),
          (9, (.fork 6 2 16)),
          (10, (.fork 6 2 16)),
          (15, (.fork 6 2 16)),
          (16, (.fork 20 5 10)),
          (20, (.fork 6 2 16)),
          (21, (.fork 6 2 16))
        ])),
        (4, (.fork 20 5 10)),
        (5, (.force 3 2 (.force 6 16 (.fork 9 4 21)))),
        (6, (.fork 20 5 10)),
        (9, (.fork 20 5 10)),
        (10, (.force 3 2 (.force 5 20 (.force 9 4 (.fork 6 16 21))))),
        (15, (.fork 20 5 10)),
        (16, (.fork 20 5 10)),
        (20, (.force 3 2 (.force 6 16 (.fork 9 4 21)))),
        (21, (.fork 20 5 10))
      ])))),
      (15, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (16, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (17, (.force 14 24 (.force 2 4 (.force 20 10 (.fork 8 3 5))))),
      (18, (.force 14 24 (.force 2 4 (.force 20 10 (.fork 8 3 5))))),
      (19, (.force 14 24 (.force 2 4 (.force 20 10 (.fork 8 3 5))))),
      (20, (.force 14 24 (.force 4 2 (.force 17 18 (.force 15 5 (.force 16 21 (.fork 19 1 9))))))),
      (21, (.force 10 20 (.force 18 17 (.fork 24 14 19)))),
      (24, (.force 17 18 (.force 16 21 (.force 20 10 (.fork 5 8 15)))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos800 : CertifiedPosition :=
  certify [gamePos763] 4224 8193
    (.branch 22 [
      (1, (.force 14 24 (.force 2 4 (.force 20 10 (.force 8 3 (.force 11 6 (.force 5 23 (.fork 17 15 16)))))))),
      (2, (.force 10 20 (.force 11 6 (.fork 16 15 17)))),
      (3, (.force 10 20 (.force 11 6 (.fork 16 15 17)))),
      (4, (.force 10 20 (.force 24 14 (.force 11 6 (.fork 16 15 17))))),
      (5, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (6, (.force 20 10 (.branch 5 [
        (1, (.force 8 23 (.force 3 2 (.force 4 9 (.force 17 15 (.fork 16 11 21)))))),
        (2, (.force 8 23 (.force 14 24 (.force 17 15 (.fork 16 11 21))))),
        (3, (.force 14 24 (.force 2 4 (.force 17 15 (.force 18 23 (.fork 16 11 21)))))),
        (4, (.force 8 23 (.force 3 2 (.force 14 24 (.force 17 15 (.fork 16 11 21)))))),
        (8, (.force 14 24 (.force 2 4 (.force 17 15 (.fork 16 11 21))))),
        (9, (.force 8 23 (.force 2 3 (.fork 14 4 24)))),
        (11, (.force 14 24 (.force 2 4 (.fork 8 3 23)))),
        (14, (.force 8 23 (.force 3 2 (.force 4 9 (.force 17 15 (.fork 16 11 21)))))),
        (15, (.force 8 23 (.force 3 2 (.force 9 4 (.force 17 19 (.fork 16 11 21)))))),
        (16, (.force 8 23 (.force 2 3 (.fork 14 4 24)))),
        (17, (.force 8 23 (.force 2 3 (.fork 14 4 24)))),
        (18, (.force 8 23 (.force 2 3 (.force 15 17 (.fork 14 4 24))))),
        (19, (.force 8 23 (.force 2 3 (.fork 14 4 24)))),
        (21, (.force 17 15 (.fork 23 8 18))),
        (23, (.force 14 24 (.force 2 4 (.force 3 8 (.force 17 15 (.fork 16 11 21)))))),
        (24, (.force 8 23 (.force 3 2 (.force 9 4 (.fork 17 15 19)))))
      ]))),
      (8, (.force 6 11 (.force 14 24 (.fork 2 1 4)))),
      (9, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (10, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (11, .saved),
      (14, (.force 10 20 (.force 11 6 (.fork 16 15 17)))),
      (15, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (16, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (17, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (18, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (19, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (20, (.force 6 11 (.force 2 1 (.force 3 8 (.fork 14 4 24))))),
      (21, (.force 10 20 (.force 11 6 (.fork 16 15 17)))),
      (23, (.force 10 20 (.force 11 6 (.fork 16 15 17)))),
      (24, (.force 11 6 (.force 16 17 (.fork 10 15 20))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos839 : CertifiedPosition :=
  certify [gamePos388, gamePos800] 4096 1
    (.branch 7 [
      (1, (.force 6 11 (.force 8 13 (.force 3 2 (.force 9 4 (.force 16 18 (.force 21 24 (.force 20 15 (.fork 17 19 22))))))))),
      (2, (.force 11 6 (.force 13 8 (.fork 17 16 18)))),
      (3, (.force 6 11 (.force 2 1 (.force 13 8 (.force 17 18 (.force 15 5 (.force 9 19 (.force 24 21 (.fork 14 4 22))))))))),
      (4, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (5, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (6, (.force 8 13 (.force 3 2 (.force 9 4 (.force 17 19 (.force 5 15 (.force 16 11 (.force 22 21 (.fork 23 18 20))))))))),
      (8, (.force 11 6 (.force 17 16 (.force 18 13 (.force 5 15 (.force 23 22 (.fork 19 9 24))))))),
      (9, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (10, (.force 6 11 (.force 1 2 (.force 8 13 (.force 16 18 (.force 19 4 (.force 17 9 (.force 15 5 (.fork 21 20 22))))))))),
      (11, (.branch 18 [
        (1, (.fork 13 8 17)),
        (2, (.fork 13 8 17)),
        (3, (.fork 13 8 17)),
        (4, (.fork 13 8 17)),
        (5, (.fork 13 8 17)),
        (6, (.fork 13 8 17)),
        (8, (.force 17 13 (.force 5 15 (.force 9 19 (.force 22 23 (.force 21 16 (.force 10 20 (.fork 24 6 14)))))))),
        (9, (.fork 13 8 17)),
        (10, (.fork 13 8 17)),
        (13, .saved),
        (14, (.fork 13 8 17)),
        (15, (.fork 13 8 17)),
        (16, (.fork 13 8 17)),
        (17, (.force 8 13 (.force 6 16 (.fork 2 1 3)))),
        (19, (.fork 13 8 17)),
        (20, (.fork 13 8 17)),
        (21, (.fork 13 8 17)),
        (22, (.fork 13 8 17)),
        (23, (.fork 13 8 17)),
        (24, (.fork 13 8 17))
      ])),
      (13, .saved),
      (14, (.force 6 11 (.force 1 2 (.force 8 13 (.force 16 18 (.force 19 4 (.force 17 9 (.force 15 5 (.fork 21 20 22))))))))),
      (15, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (16, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (17, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (18, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (19, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (20, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (21, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (22, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (23, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (24, (.force 6 11 (.force 2 1 (.fork 8 3 13))))
    ]) (by decide +kernel)

theorem seedWin0 : Winning 4096 1 := gamePos839.wins

end SquareAchievementPort

namespace SquareAchievementPort

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos2356 : CertifiedPosition :=
  certify [] 4096 32
    (.branch 17 [
      (0, (.force 11 16 (.force 13 18 (.fork 7 6 8)))),
      (1, (.force 11 16 (.force 13 18 (.fork 7 6 8)))),
      (2, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (3, (.force 11 16 (.force 6 7 (.force 18 13 (.force 22 23 (.force 14 24 (.force 2 4 (.fork 10 0 20)))))))),
      (4, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (6, (.force 11 16 (.force 13 18 (.force 8 7 (.force 9 14 (.fork 3 1 4)))))),
      (7, (.force 11 16 (.force 18 13 (.force 22 23 (.force 14 24 (.force 2 4 (.fork 10 0 20))))))),
      (8, (.force 11 16 (.force 7 6 (.force 18 13 (.force 23 22 (.fork 19 9 24)))))),
      (9, (.force 11 16 (.force 6 7 (.force 18 13 (.force 22 23 (.force 14 24 (.force 2 4 (.fork 10 0 20)))))))),
      (10, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (11, (.force 13 18 (.force 8 7 (.force 14 9 (.force 2 4 (.force 10 0 (.fork 22 20 24))))))),
      (13, (.force 16 11 (.force 22 21 (.force 23 18 (.force 10 20 (.force 2 0 (.fork 14 4 24))))))),
      (14, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (15, (.force 11 16 (.force 6 7 (.force 18 13 (.force 22 23 (.force 14 24 (.force 2 4 (.fork 10 0 20)))))))),
      (16, (.force 13 18 (.force 7 8 (.force 6 11 (.force 2 1 (.force 4 14 (.force 9 19 (.force 24 21 (.fork 0 10 20))))))))),
      (18, (.force 11 16 (.force 7 6 (.force 8 13 (.force 2 3 (.force 14 4 (.force 22 24 (.fork 10 0 20)))))))),
      (19, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (20, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (21, (.force 11 16 (.force 6 7 (.force 18 13 (.force 22 23 (.force 14 24 (.force 2 4 (.fork 10 0 20)))))))),
      (22, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (23, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (24, (.force 11 16 (.force 7 6 (.fork 13 8 18))))
    ]) (by decide +kernel)

theorem seedWin5 : Winning 4096 32 := gamePos2356.wins

end SquareAchievementPort

namespace SquareAchievementPort

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos10065 : CertifiedPosition :=
  certify [] 143552 298240
    (.branch 16 [
      (0, (.branch 3 [
        (1, (.force 9 19 (.fork 21 22 24))),
        (2, (.force 9 19 (.fork 21 22 24))),
        (4, (.force 1 2 (.force 9 19 (.fork 21 22 24)))),
        (5, (.force 1 2 (.fork 19 4 9))),
        (9, (.force 2 1 (.force 14 4 (.fork 22 21 24)))),
        (14, (.force 1 2 (.fork 19 4 9))),
        (19, (.force 2 1 (.force 14 4 (.fork 22 21 24)))),
        (20, (.force 1 2 (.fork 19 4 9))),
        (21, (.force 1 2 (.fork 19 4 9))),
        (22, (.force 1 2 (.fork 19 4 9))),
        (23, (.force 1 2 (.fork 19 4 9))),
        (24, (.force 1 2 (.fork 19 4 9)))
      ])),
      (1, (.force 9 19 (.fork 21 22 24))),
      (2, (.force 9 19 (.fork 21 22 24))),
      (3, (.branch 0 [
        (1, (.force 9 19 (.fork 21 22 24))),
        (2, (.force 1 5 (.fork 19 4 9))),
        (4, (.force 9 19 (.fork 1 2 5))),
        (5, (.force 1 2 (.fork 19 4 9))),
        (9, (.branch 4 [
          (1, (.force 14 2 (.fork 22 21 24))),
          (2, (.fork 1 5 19)),
          (5, (.fork 1 2 19)),
          (14, (.fork 1 2 5)),
          (19, (.fork 1 2 5)),
          (20, (.fork 1 2 5)),
          (21, (.fork 1 2 5)),
          (22, (.fork 1 2 5)),
          (23, (.fork 1 2 5)),
          (24, (.fork 1 2 5))
        ])),
        (14, (.fork 1 2 5)),
        (19, (.fork 1 2 5)),
        (20, (.fork 1 2 5)),
        (21, (.fork 1 2 5)),
        (22, (.fork 1 2 5)),
        (23, (.fork 1 2 5)),
        (24, (.fork 1 2 5))
      ])),
      (4, (.force 1 2 (.force 0 5 (.force 9 19 (.fork 21 22 24))))),
      (5, (.force 1 2 (.fork 19 4 9))),
      (9, (.force 1 2 (.force 0 5 (.force 4 19 (.force 22 21 (.fork 24 14 20)))))),
      (14, (.force 1 2 (.fork 19 4 9))),
      (19, (.force 2 1 (.force 14 4 (.fork 22 21 24)))),
      (20, (.force 1 2 (.fork 19 4 9))),
      (21, (.force 1 2 (.fork 19 4 9))),
      (22, (.force 1 2 (.fork 19 4 9))),
      (23, (.force 1 2 (.fork 19 4 9))),
      (24, (.force 1 2 (.fork 19 4 9)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos10083 : CertifiedPosition :=
  certify [gamePos10065] 143488 265472
    (.branch 6 [
      (0, (.force 2 1 (.force 9 19 (.force 15 5 (.force 24 21 (.fork 14 4 22)))))),
      (1, (.branch 21 [
        (0, (.fork 9 19 24)),
        (2, (.fork 9 19 24)),
        (3, (.fork 9 19 24)),
        (4, (.fork 9 19 24)),
        (5, (.fork 9 19 24)),
        (9, (.force 15 5 (.fork 16 20 22))),
        (14, (.fork 9 19 24)),
        (15, (.force 16 22 (.fork 9 19 24))),
        (16, (.force 15 5 (.fork 9 19 24))),
        (19, (.force 15 5 (.fork 16 20 22))),
        (20, (.fork 9 19 24)),
        (22, (.fork 9 19 24)),
        (23, (.fork 9 19 24)),
        (24, (.force 15 5 (.fork 16 20 22)))
      ])),
      (2, (.branch 16 [
        (0, (.force 9 19 (.fork 21 22 24))),
        (1, (.force 5 15 (.force 9 19 (.fork 21 22 24)))),
        (3, (.force 5 15 (.force 0 1 (.force 9 19 (.fork 21 22 24))))),
        (4, (.force 5 15 (.force 0 1 (.force 9 19 (.fork 21 22 24))))),
        (5, (.force 9 19 (.fork 21 22 24))),
        (9, (.force 15 5 (.fork 21 20 22))),
        (14, (.force 5 15 (.force 0 1 (.force 9 19 (.fork 21 22 24))))),
        (15, (.force 9 19 (.fork 21 22 24))),
        (19, (.force 15 5 (.fork 21 20 22))),
        (20, (.force 5 15 (.force 0 1 (.force 9 19 (.fork 21 22 24))))),
        (21, (.force 5 15 (.force 19 9 (.fork 1 0 4)))),
        (22, (.force 5 15 (.force 19 9 (.fork 1 0 4)))),
        (23, (.force 5 15 (.force 0 1 (.force 21 22 (.fork 9 19 24))))),
        (24, (.force 5 15 (.force 19 9 (.fork 1 0 4))))
      ])),
      (3, (.force 1 2 (.fork 5 0 15))),
      (4, (.force 1 2 (.fork 5 0 15))),
      (5, (.force 2 1 (.force 9 19 (.force 24 21 (.fork 14 4 22))))),
      (9, (.force 1 2 (.fork 5 0 15))),
      (14, (.force 1 2 (.fork 5 0 15))),
      (15, .saved),
      (16, (.force 15 5 (.force 9 19 (.force 24 21 (.force 14 22 (.fork 2 1 4)))))),
      (19, (.force 1 2 (.fork 5 0 15))),
      (20, (.force 1 2 (.fork 5 0 15))),
      (21, (.force 1 2 (.fork 5 0 15))),
      (22, (.force 1 2 (.fork 5 0 15))),
      (23, (.force 1 2 (.fork 5 0 15))),
      (24, (.force 1 2 (.fork 5 0 15)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos10223 : CertifiedPosition :=
  certify [] 2297856 4205568
    (.branch 6 [
      (0, (.force 8 18 (.force 9 24 (.force 3 4 (.force 20 15 (.fork 7 2 19)))))),
      (1, (.branch 3 [
        (0, (.force 8 18 (.fork 9 4 24))),
        (2, (.force 8 18 (.fork 9 4 24))),
        (4, (.force 8 18 (.force 7 2 (.fork 9 19 24)))),
        (5, (.force 8 18 (.fork 9 4 24))),
        (7, (.force 8 18 (.fork 9 4 24))),
        (8, (.force 9 24 (.force 7 19 (.fork 15 5 20)))),
        (9, (.force 8 18 (.force 7 2 (.fork 15 5 20)))),
        (14, (.force 9 24 (.fork 8 4 18))),
        (15, (.force 8 18 (.fork 9 4 24))),
        (18, (.force 9 24 (.force 4 8 (.force 14 2 (.force 15 20 (.fork 7 5 19)))))),
        (19, (.force 9 24 (.fork 8 4 18))),
        (20, (.force 8 18 (.fork 9 4 24))),
        (23, (.force 8 18 (.fork 9 4 24))),
        (24, (.force 8 18 (.force 2 7 (.fork 4 9 14))))
      ])),
      (2, (.force 8 18 (.force 9 24 (.force 15 20 (.fork 7 5 19))))),
      (3, (.branch 1 [
        (0, (.force 2 7 (.fork 4 14 19))),
        (2, (.force 0 5 (.force 4 19 (.fork 20 15 24)))),
        (4, (.force 0 5 (.force 7 2 (.fork 9 19 24)))),
        (5, (.force 2 7 (.fork 4 14 19))),
        (7, (.force 0 5 (.force 4 19 (.fork 20 15 24)))),
        (8, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (9, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (14, (.force 0 5 (.force 2 7 (.force 20 15 (.fork 4 19 24))))),
        (15, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (18, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (19, (.force 0 5 (.force 2 7 (.force 18 8 (.force 20 15 (.fork 4 14 24)))))),
        (20, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (23, (.force 0 5 (.force 2 7 (.fork 4 14 19)))),
        (24, (.force 0 5 (.force 2 7 (.fork 4 14 19))))
      ])),
      (4, (.force 8 18 (.force 15 20 (.force 7 5 (.fork 2 1 3))))),
      (5, (.force 8 18 (.force 9 24 (.force 3 4 (.fork 7 2 19))))),
      (7, (.force 8 18 (.force 20 15 (.force 5 23 (.force 24 9 (.fork 0 1 4)))))),
      (8, (.force 9 24 (.force 7 19 (.fork 15 5 20)))),
      (9, (.force 8 18 (.force 15 20 (.force 7 5 (.fork 2 1 3))))),
      (14, (.force 9 24 (.force 7 19 (.force 18 8 (.fork 15 5 20))))),
      (15, (.force 8 18 (.force 9 24 (.force 3 4 (.fork 7 2 19))))),
      (18, (.force 9 24 (.force 15 20 (.fork 7 5 19)))),
      (19, (.force 9 24 (.force 15 20 (.force 5 7 (.force 18 8 (.fork 0 1 3)))))),
      (20, (.force 8 18 (.force 9 24 (.force 19 7 (.fork 4 1 3))))),
      (23, (.force 8 18 (.force 9 24 (.force 19 7 (.fork 4 1 3))))),
      (24, (.force 8 18 (.force 15 20 (.force 7 5 (.fork 2 1 3)))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos10270 : CertifiedPosition :=
  certify [gamePos10083, gamePos10223] 4096 1024
    (.branch 17 [
      (0, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (1, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (2, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (3, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (4, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (5, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (6, (.force 11 16 (.force 13 18 (.force 8 7 (.force 1 3 (.force 14 9 (.force 4 2 (.force 23 21 (.force 24 22 (.fork 20 0 5)))))))))),
      (7, (.force 16 11 (.force 18 13 (.fork 22 21 23)))),
      (8, (.force 11 16 (.force 7 6 (.force 18 13 (.force 5 15 (.force 23 22 (.fork 19 9 24))))))),
      (9, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (11, (.force 13 18 (.force 7 8 .saved))),
      (13, (.force 16 11 (.force 21 22 .saved))),
      (14, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (15, (.force 11 16 (.force 6 7 (.force 13 18 (.force 1 3 (.force 0 5 (.force 21 23 (.force 24 9 (.force 14 22 (.fork 4 2 20)))))))))),
      (16, (.force 13 18 (.force 7 8 (.force 6 11 (.force 15 5 (.force 9 19 (.force 24 21 (.force 14 22 (.fork 2 1 4))))))))),
      (18, (.force 11 16 (.force 7 6 (.force 8 13 (.force 3 2 (.fork 9 4 19)))))),
      (19, (.force 11 16 (.force 6 7 (.force 13 18 (.force 1 3 (.force 0 5 (.force 21 23 (.force 24 9 (.force 14 22 (.fork 4 2 20)))))))))),
      (20, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (21, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (22, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (23, (.force 11 16 (.force 7 6 (.fork 13 8 18)))),
      (24, (.force 11 16 (.force 7 6 (.fork 13 8 18))))
    ]) (by decide +kernel)

theorem seedWin10 : Winning 4096 1024 := gamePos10270.wins

end SquareAchievementPort

namespace SquareAchievementPort

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos22291 : CertifiedPosition :=
  certify [] 4096 262144
    (.branch 7 [
      (0, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (1, (.force 8 13 (.force 2 3 (.force 11 6 (.force 0 10 (.force 17 16 (.force 4 14 (.force 19 9 (.force 5 15 (.fork 20 23 24)))))))))),
      (2, (.force 11 6 (.force 13 8 (.force 16 17 (.force 1 3 (.force 4 19 (.force 15 10 (.fork 21 20 23)))))))),
      (3, (.force 11 6 (.force 13 8 (.force 16 17 (.force 15 10 (.fork 21 20 23)))))),
      (4, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (5, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (6, (.force 8 13 (.force 2 3 (.force 14 4 (.force 22 24 (.fork 10 0 20)))))),
      (8, (.force 6 11 (.force 2 1 (.force 10 0 (.force 14 4 (.fork 22 20 24)))))),
      (9, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (10, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (11, (.force 8 13 (.force 2 3 (.force 1 6 (.force 14 4 (.force 22 24 (.fork 10 0 20))))))),
      (13, (.force 6 11 (.force 2 1 (.force 3 8 (.force 10 0 (.force 14 4 (.fork 22 20 24))))))),
      (14, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (15, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (16, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (17, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (19, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (20, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (21, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (22, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (23, (.force 6 11 (.force 2 1 (.fork 8 3 13)))),
      (24, (.force 6 11 (.force 2 1 (.fork 8 3 13))))
    ]) (by decide +kernel)

theorem seedWin18 : Winning 4096 262144 := gamePos22291.wins

end SquareAchievementPort

namespace SquareAchievementPort

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos19483 : CertifiedPosition :=
  certify [] 4097 131074
    (.branch 4 [
      (2, (.branch 6 [
        (3, (.force 20 24 (.force 10 22 (.fork 11 5 7)))),
        (5, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (7, (.force 24 20 (.force 9 21 (.force 8 3 (.fork 14 13 22))))),
        (8, (.force 20 24 (.force 10 22 (.fork 11 5 7)))),
        (9, (.force 20 24 (.force 10 22 (.fork 11 5 7)))),
        (10, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (11, (.force 24 20 (.force 9 21 (.force 8 3 (.fork 13 7 14))))),
        (13, (.force 11 7 (.force 5 10 (.force 20 24 (.force 8 23 (.force 18 16 (.fork 3 9 15))))))),
        (14, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (15, (.force 20 24 (.force 10 22 (.fork 11 5 7)))),
        (16, (.force 11 7 (.force 20 24 (.fork 10 5 22)))),
        (18, (.force 7 11 (.force 24 20 (.force 9 21 (.fork 8 3 13))))),
        (19, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (20, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (21, (.force 11 7 (.force 20 24 (.fork 10 5 22)))),
        (22, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16))))),
        (23, (.force 11 7 (.force 5 10 (.force 24 20 (.force 9 21 (.force 8 3 (.fork 14 13 22))))))),
        (24, (.force 7 11 (.force 8 13 (.force 3 9 (.fork 18 15 16)))))
      ])),
      (3, (.fork 2 10 14)),
      (5, (.fork 2 10 14)),
      (6, (.fork 2 10 14)),
      (7, (.fork 2 10 14)),
      (8, (.fork 2 10 14)),
      (9, (.fork 2 10 14)),
      (10, (.force 14 2 (.fork 24 20 22))),
      (11, (.fork 2 10 14)),
      (13, (.fork 2 10 14)),
      (14, (.force 10 2 (.fork 20 22 24))),
      (15, (.fork 2 10 14)),
      (16, (.fork 2 10 14)),
      (18, (.fork 2 10 14)),
      (19, (.fork 2 10 14)),
      (20, (.fork 2 10 14)),
      (21, (.fork 2 10 14)),
      (22, (.fork 2 10 14)),
      (23, (.fork 2 10 14)),
      (24, (.fork 2 10 14))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos19635 : CertifiedPosition :=
  certify [] 4169 163846
    (.branch 9 [
      (4, (.branch 16 [
        (5, (.force 7 11 (.fork 8 13 18))),
        (7, (.branch 5 [
          (8, (.force 10 11 (.force 22 20 (.fork 24 14 21)))),
          (10, (.force 8 18 (.force 13 14 (.force 21 24 (.fork 23 11 20))))),
          (11, (.force 8 18 (.force 14 13 (.fork 24 21 22)))),
          (13, (.force 8 18 (.force 10 11 (.fork 20 22 23)))),
          (14, (.force 8 18 (.force 10 11 (.fork 20 22 23)))),
          (18, (.force 10 11 (.force 22 20 (.fork 24 14 21)))),
          (19, (.force 8 18 (.force 10 11 (.fork 20 22 23)))),
          (20, (.force 8 18 (.force 10 11 (.force 14 13 (.fork 24 21 22))))),
          (21, (.force 8 18 (.force 10 11 (.fork 20 22 23)))),
          (22, (.force 8 18 (.force 23 20 (.force 11 10 (.fork 13 14 21))))),
          (23, (.force 10 11 (.force 8 18 (.force 22 20 (.fork 14 13 24))))),
          (24, (.force 8 18 (.force 10 11 (.fork 20 22 23))))
        ])),
        (8, (.force 24 21 (.force 22 14 (.force 10 20 (.fork 11 5 7))))),
        (10, (.force 7 11 (.fork 8 13 18))),
        (11, (.force 8 18 (.fork 13 7 14))),
        (13, (.force 18 8 (.force 24 21 (.force 22 14 (.force 10 20 (.fork 11 5 7)))))),
        (14, (.force 7 11 (.fork 8 13 18))),
        (18, (.force 24 21 (.force 22 14 (.force 10 20 (.fork 11 5 7))))),
        (19, (.force 7 11 (.fork 8 13 18))),
        (20, (.force 7 11 (.fork 8 13 18))),
        (21, (.force 7 11 (.fork 8 13 18))),
        (22, (.force 7 11 (.fork 8 13 18))),
        (23, (.force 7 11 (.fork 8 13 18))),
        (24, (.force 7 11 (.fork 8 13 18)))
      ])),
      (5, (.force 7 11 (.fork 8 4 13))),
      (7, (.branch 5 [
        (4, (.force 10 11 (.force 22 20 (.fork 24 14 21)))),
        (8, (.force 10 11 (.force 20 22 (.fork 24 4 21)))),
        (10, (.force 4 8 (.fork 24 20 21))),
        (11, (.force 4 8 (.fork 24 20 21))),
        (13, (.force 4 8 (.fork 24 20 21))),
        (14, (.force 4 8 (.fork 24 20 21))),
        (16, (.force 4 8 (.fork 24 20 21))),
        (18, (.force 4 8 (.fork 24 20 21))),
        (19, (.force 4 8 (.fork 24 20 21))),
        (20, (.force 8 4 (.force 10 11 (.force 14 13 (.fork 24 21 22))))),
        (21, (.force 4 8 (.force 10 11 (.fork 20 22 24)))),
        (22, (.force 4 8 (.fork 24 20 21))),
        (23, (.force 4 8 (.fork 24 20 21))),
        (24, (.force 8 4 (.force 10 11 (.fork 20 22 23))))
      ])),
      (8, (.force 7 11 (.force 24 21 (.force 20 4 (.fork 22 10 14))))),
      (10, (.force 4 8 (.fork 24 20 21))),
      (11, (.force 4 8 (.fork 24 20 21))),
      (13, (.force 4 8 (.fork 24 20 21))),
      (14, (.force 4 8 (.fork 24 20 21))),
      (16, (.force 4 8 (.fork 24 20 21))),
      (18, (.force 4 8 (.fork 24 20 21))),
      (19, (.force 4 8 (.fork 24 20 21))),
      (20, (.force 7 11 (.fork 8 4 13))),
      (21, (.force 7 11 (.fork 8 4 13))),
      (22, (.force 4 8 (.fork 24 20 21))),
      (23, (.force 4 8 (.fork 24 20 21))),
      (24, (.force 7 11 (.fork 8 4 13)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos19761 : CertifiedPosition :=
  certify [] 4169 196614
    (.branch 22 [
      (4, (.branch 19 [
        (5, (.force 7 11 (.force 8 13 (.force 10 20 (.force 24 14 (.fork 18 15 23)))))),
        (7, (.force 10 20 (.force 5 11 (.force 14 24 (.fork 18 13 15))))),
        (8, (.force 7 11 (.force 10 20 (.force 14 24 (.fork 18 13 15))))),
        (9, (.force 7 11 (.force 8 13 (.force 10 20 (.force 24 14 (.fork 18 15 23)))))),
        (10, (.force 11 7 (.force 14 24 (.fork 18 13 15)))),
        (11, (.force 10 20 (.force 14 24 (.fork 18 13 15)))),
        (13, (.force 7 11 (.force 10 20 (.force 24 14 (.fork 18 15 23))))),
        (14, (.force 10 20 (.fork 11 5 7))),
        (15, (.force 11 7 (.force 5 10 (.force 14 24 (.force 13 18 (.force 8 9 (.fork 23 20 21))))))),
        (18, (.force 10 20 (.fork 11 5 7))),
        (20, (.force 7 11 (.force 8 13 (.force 24 14 (.fork 18 15 23))))),
        (21, (.force 7 11 (.force 13 8 (.fork 14 18 24)))),
        (23, (.force 7 11 (.force 10 20 (.force 14 24 (.fork 13 8 18))))),
        (24, (.force 7 11 (.force 10 20 (.force 13 8 (.fork 18 14 15)))))
      ])),
      (5, (.force 7 11 (.force 8 13 (.force 4 9 (.fork 20 10 24))))),
      (7, (.force 15 18 (.force 20 10 (.fork 24 4 14)))),
      (8, (.force 7 11 (.force 15 18 (.force 20 10 (.fork 24 4 14))))),
      (9, (.force 7 11 (.force 8 13 (.force 15 18 (.force 20 10 (.fork 24 4 14)))))),
      (10, (.force 7 11 (.force 15 18 (.force 8 13 (.force 4 9 (.fork 24 14 20)))))),
      (11, (.force 15 18 (.force 20 10 (.fork 24 4 14)))),
      (13, (.force 7 11 (.force 15 18 (.force 20 10 (.fork 24 4 14))))),
      (14, (.force 7 11 (.force 8 13 (.force 4 9 (.fork 20 10 24))))),
      (15, (.force 24 14 (.fork 20 4 10))),
      (18, (.force 7 11 (.force 8 13 (.force 4 9 (.fork 20 10 24))))),
      (19, (.branch 4 [
        (5, (.fork 20 10 24)),
        (7, (.force 9 8 (.fork 24 14 20))),
        (8, (.fork 20 10 24)),
        (9, (.force 7 11 (.fork 20 10 24))),
        (10, (.fork 24 14 20)),
        (11, (.fork 20 10 24)),
        (13, (.fork 20 10 24)),
        (14, (.fork 20 10 24)),
        (15, (.fork 20 10 24)),
        (18, (.fork 20 10 24)),
        (20, (.force 7 11 (.fork 8 9 13))),
        (21, (.fork 20 10 24)),
        (23, (.fork 20 10 24)),
        (24, (.force 7 11 (.fork 8 9 13)))
      ])),
      (20, (.force 7 11 (.force 8 13 (.force 24 14 (.fork 9 4 21))))),
      (21, (.force 7 11 (.force 13 8 (.force 14 24 (.fork 18 15 19))))),
      (23, (.force 7 11 (.force 13 8 (.force 14 24 (.fork 18 15 19))))),
      (24, (.force 10 20 (.fork 11 5 7)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos19885 : CertifiedPosition :=
  certify [] 1052745 4587526
    (.branch 23 [
      (4, (.force 5 8 (.fork 11 7 10))),
      (5, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
      (7, (.force 4 24 (.fork 8 5 9))),
      (8, (.force 11 7 (.force 5 10 (.force 21 13 (.fork 24 4 9))))),
      (9, (.force 4 24 (.force 5 8 (.fork 11 7 10)))),
      (10, (.force 4 24 (.fork 8 5 9))),
      (11, (.force 4 24 (.fork 8 5 9))),
      (13, (.force 4 24 (.fork 8 5 9))),
      (14, (.force 4 24 (.fork 8 5 9))),
      (15, (.force 4 24 (.fork 8 5 9))),
      (16, (.branch 21 [
        (4, (.branch 19 [
          (5, (.fork 11 7 13)),
          (7, (.force 5 8 (.fork 11 10 13))),
          (8, (.fork 11 7 13)),
          (9, (.fork 11 7 13)),
          (10, (.fork 11 7 13)),
          (11, (.force 8 5 (.force 9 24 (.fork 13 7 14)))),
          (13, (.force 5 8 (.fork 11 7 10))),
          (14, (.fork 11 7 13)),
          (15, (.fork 11 7 13)),
          (24, (.fork 11 7 13))
        ])),
        (5, (.fork 11 7 13)),
        (7, (.fork 24 4 9)),
        (8, (.fork 11 7 13)),
        (9, (.fork 11 7 13)),
        (10, (.fork 11 7 13)),
        (11, (.fork 24 4 9)),
        (13, (.fork 24 4 9)),
        (14, (.fork 11 7 13)),
        (15, (.fork 11 7 13)),
        (19, (.force 4 24 (.fork 8 5 9))),
        (24, (.fork 11 7 13))
      ])),
      (19, (.force 4 24 (.fork 8 5 9))),
      (21, (.branch 16 [
        (4, (.force 5 8 (.fork 11 7 10))),
        (5, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (7, (.force 4 24 (.fork 8 5 9))),
        (8, (.force 4 24 (.force 11 7 (.fork 10 5 15)))),
        (9, (.force 4 24 (.force 5 8 (.fork 11 7 10)))),
        (10, (.force 4 24 (.fork 8 5 9))),
        (11, (.force 4 24 (.fork 8 5 9))),
        (13, (.force 4 24 (.fork 8 5 9))),
        (14, (.force 4 24 (.fork 8 5 9))),
        (15, (.force 4 24 (.fork 8 5 9))),
        (19, (.force 4 24 (.fork 8 5 9))),
        (24, (.force 5 8 (.fork 11 7 10)))
      ])),
      (24, (.force 5 8 (.fork 11 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos19909 : CertifiedPosition :=
  certify [gamePos19635, gamePos19761, gamePos19885] 4161 131078
    (.branch 3 [
      (4, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (5, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (7, (.branch 9 [
        (4, (.force 15 18 (.force 24 21 (.force 22 14 (.force 10 20 (.fork 11 5 16)))))),
        (5, (.force 15 18 (.force 4 8 (.fork 24 20 21)))),
        (8, (.force 15 18 (.force 24 21 (.force 20 4 (.fork 22 10 14))))),
        (10, (.force 4 8 (.fork 24 20 21))),
        (11, (.force 4 8 (.fork 24 20 21))),
        (13, (.force 4 8 (.fork 24 20 21))),
        (14, (.force 4 8 (.fork 24 20 21))),
        (15, (.branch 5 [
          (4, (.force 10 11 (.force 22 20 (.fork 24 14 21)))),
          (8, (.force 10 11 (.force 20 22 (.fork 24 4 21)))),
          (10, (.force 4 8 (.fork 24 20 21))),
          (11, (.force 4 8 (.fork 24 20 21))),
          (13, (.force 4 8 (.fork 24 20 21))),
          (14, (.force 4 8 (.fork 24 20 21))),
          (16, (.force 4 8 (.fork 24 20 21))),
          (18, (.force 4 8 (.fork 24 20 21))),
          (19, (.force 4 8 (.fork 24 20 21))),
          (20, (.force 8 4 (.force 10 11 (.force 14 13 (.fork 24 21 22))))),
          (21, (.force 4 8 (.force 10 11 (.fork 20 22 24)))),
          (22, (.force 4 8 (.fork 24 20 21))),
          (23, (.force 4 8 (.fork 24 20 21))),
          (24, (.force 8 4 (.force 10 11 (.fork 20 22 23))))
        ])),
        (16, (.force 4 8 (.fork 24 20 21))),
        (18, (.force 4 8 (.fork 24 20 21))),
        (19, (.force 4 8 (.fork 24 20 21))),
        (20, (.force 8 4 (.fork 18 15 16))),
        (21, (.force 8 4 (.fork 18 15 16))),
        (22, (.force 4 8 (.fork 24 20 21))),
        (23, (.force 4 8 (.fork 24 20 21))),
        (24, (.force 8 4 (.fork 18 15 16)))
      ])),
      (8, (.force 11 7 (.force 10 5 (.fork 15 16 18)))),
      (9, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (10, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (11, (.branch 4 [
        (5, (.force 8 9 (.fork 18 15 16))),
        (7, (.force 9 8 (.fork 24 20 21))),
        (8, (.force 18 15 (.force 24 20 (.force 14 22 (.fork 19 13 23))))),
        (9, (.force 18 15 (.force 16 8 (.force 24 20 (.force 14 22 (.fork 19 13 23)))))),
        (10, (.force 8 9 (.fork 18 15 16))),
        (13, (.force 8 9 (.fork 18 15 16))),
        (14, (.force 8 9 (.fork 18 15 16))),
        (15, (.force 9 8 (.fork 24 20 21))),
        (16, (.force 9 8 (.fork 24 20 21))),
        (18, (.force 9 8 (.fork 24 20 21))),
        (19, (.force 8 9 (.force 7 13 (.fork 18 15 16)))),
        (20, (.force 8 9 (.fork 18 15 16))),
        (21, (.force 8 9 (.fork 18 15 16))),
        (22, (.force 8 9 (.fork 18 15 16))),
        (23, (.force 8 9 (.fork 18 15 16))),
        (24, (.force 8 9 (.fork 18 15 16)))
      ])),
      (13, (.force 11 7 (.force 5 10 (.force 18 15 (.force 8 16 (.force 20 23 (.fork 4 9 24))))))),
      (14, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (15, .saved),
      (16, .saved),
      (18, (.branch 20 [
        (4, (.force 11 7 (.fork 10 5 22))),
        (5, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (7, (.force 22 10 (.fork 24 4 14))),
        (8, (.force 4 24 (.force 11 7 (.fork 10 5 22)))),
        (9, (.force 7 11 (.force 8 13 (.force 22 10 (.fork 24 4 14))))),
        (10, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (11, (.force 22 10 (.fork 24 4 14))),
        (13, (.force 4 24 (.force 9 8 (.force 11 7 (.fork 10 5 22))))),
        (14, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (15, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (16, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (19, (.force 7 11 (.force 13 8 (.force 22 10 (.fork 24 4 14))))),
        (21, (.force 4 24 (.force 7 11 (.fork 8 9 13)))),
        (22, .saved),
        (23, (.force 22 10 (.fork 24 4 14))),
        (24, (.force 11 7 (.fork 10 5 22)))
      ])),
      (19, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (20, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (21, (.force 7 11 (.force 18 15 (.fork 8 13 16)))),
      (22, (.force 7 11 (.force 8 13 (.fork 18 15 16)))),
      (23, (.force 7 11 (.force 18 15 (.fork 8 13 16)))),
      (24, (.force 7 11 (.force 8 13 (.fork 18 15 16))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20109 : CertifiedPosition :=
  certify [] 4673 131236
    (.branch 15 [
      (1, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (3, (.branch 8 [
        (1, (.force 13 14 (.force 16 18 (.fork 21 20 24)))),
        (4, (.force 13 14 (.force 16 18 (.fork 21 20 24)))),
        (10, (.force 13 14 (.force 16 18 (.fork 21 20 24)))),
        (11, (.force 13 14 (.force 16 18 (.fork 21 20 24)))),
        (13, (.force 16 18 (.fork 21 20 24))),
        (14, (.force 16 18 (.fork 21 20 24))),
        (16, (.force 14 13 (.fork 24 21 22))),
        (18, (.force 13 14 (.force 21 24 (.force 16 20 (.fork 11 10 23))))),
        (19, (.force 13 14 (.force 16 18 (.fork 21 20 24)))),
        (20, (.force 13 14 (.force 16 18 (.force 11 10 (.fork 21 23 24))))),
        (21, (.force 14 13 (.force 16 18 (.force 22 24 (.fork 10 11 20))))),
        (22, (.force 13 14 (.force 21 24 (.fork 16 18 20)))),
        (23, (.force 13 14 (.force 21 24 (.fork 16 18 20)))),
        (24, (.force 13 14 (.force 16 18 (.force 10 11 (.fork 20 21 22)))))
      ])),
      (4, (.force 3 18 (.force 21 24 (.force 16 20 (.force 11 10 (.fork 13 1 23)))))),
      (8, (.force 3 18 (.force 24 21 (.force 20 4 (.fork 22 10 14))))),
      (10, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (11, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (13, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (14, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (16, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (18, (.force 24 21 (.force 4 20 (.force 8 3 (.fork 14 13 22))))),
      (19, (.force 3 18 (.force 4 8 (.fork 24 20 21)))),
      (20, (.force 3 18 (.force 8 4 (.force 13 14 (.force 11 1 (.fork 21 23 24)))))),
      (21, (.force 3 18 (.branch 22 [
        (1, (.force 4 8 (.fork 20 10 24))),
        (4, (.force 10 20 (.force 11 16 (.force 14 24 (.fork 13 1 8))))),
        (8, (.force 20 10 (.fork 24 4 14))),
        (10, (.force 4 8 (.fork 24 14 20))),
        (11, (.force 4 8 (.fork 20 10 24))),
        (13, (.force 4 8 (.fork 20 10 24))),
        (14, (.force 4 8 (.fork 20 10 24))),
        (16, (.force 4 8 (.fork 20 10 24))),
        (19, (.force 4 8 (.fork 20 10 24))),
        (20, (.force 8 4 (.fork 14 13 24))),
        (23, (.force 4 8 (.fork 20 10 24))),
        (24, (.force 8 4 (.force 10 20 (.force 11 16 (.fork 13 1 14)))))
      ]))),
      (22, (.force 21 24 (.force 16 20 (.fork 18 3 8)))),
      (23, (.force 18 3 (.force 8 16 (.force 14 13 (.fork 24 21 22))))),
      (24, (.force 3 18 (.force 8 4 (.force 13 14 (.force 11 1 (.force 16 10 (.fork 21 20 23)))))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20238 : CertifiedPosition :=
  certify [] 4673 2228260
    (.branch 22 [
      (1, (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14))))),
      (3, (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14))))),
      (4, (.force 10 20 (.force 11 7 (.force 15 16 (.force 3 18 (.force 14 24 (.fork 13 1 8))))))),
      (7, (.branch 15 [
        (1, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (3, (.branch 8 [
          (1, (.fork 14 13 24)),
          (4, (.fork 14 13 24)),
          (10, (.fork 14 13 24)),
          (11, (.fork 14 13 24)),
          (13, (.force 10 20 (.fork 16 11 18))),
          (14, (.force 10 20 (.fork 16 11 18))),
          (16, (.fork 14 13 24)),
          (18, (.fork 14 13 24)),
          (19, (.fork 14 13 24)),
          (20, (.fork 14 13 24)),
          (23, (.fork 14 13 24)),
          (24, (.force 10 20 (.fork 16 11 18)))
        ])),
        (4, (.force 3 18 (.force 10 20 (.force 11 16 (.force 14 24 (.fork 13 1 8)))))),
        (8, (.force 3 18 (.force 20 10 (.fork 24 4 14)))),
        (10, (.force 3 18 (.force 4 8 (.fork 24 14 20)))),
        (11, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (13, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (14, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (16, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (18, (.force 20 10 (.fork 24 4 14))),
        (19, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (20, (.force 3 18 (.force 8 4 (.fork 14 13 24)))),
        (23, (.force 3 18 (.force 4 8 (.fork 20 10 24)))),
        (24, (.force 3 18 (.force 8 4 (.force 10 20 (.force 11 16 (.fork 13 1 14))))))
      ])),
      (8, (.force 7 11 (.force 20 10 (.fork 24 4 14)))),
      (10, (.force 7 11 (.force 24 14 (.force 4 20 (.fork 8 3 13))))),
      (11, (.force 20 10 (.fork 24 4 14))),
      (13, (.force 20 10 (.fork 24 4 14))),
      (14, (.force 7 11 (.force 20 10 (.force 4 24 (.fork 8 3 13))))),
      (15, (.force 7 11 (.force 13 8 (.force 24 14 (.fork 20 4 10))))),
      (16, (.force 7 11 (.force 13 8 (.force 24 14 (.fork 20 4 10))))),
      (18, (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14))))),
      (19, (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14))))),
      (20, (.force 14 24 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (23, (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14))))),
      (24, (.force 10 20 (.force 11 7 (.force 15 16 (.force 3 18 (.force 8 4 (.fork 13 1 14)))))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20252 : CertifiedPosition :=
  certify [gamePos20109, gamePos20238] 4161 131108
    (.branch 9 [
      (1, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (3, (.force 7 11 (.force 13 8 (.force 24 21 (.force 20 4 (.fork 22 10 14)))))),
      (4, (.force 11 7 (.branch 15 [
        (1, (.force 3 18 (.force 16 10 (.fork 21 20 24)))),
        (3, (.branch 8 [
          (1, (.fork 16 10 18)),
          (10, (.force 13 14 (.fork 21 23 24))),
          (13, (.fork 16 10 18)),
          (14, (.fork 16 10 18)),
          (16, (.force 13 14 (.fork 21 23 24))),
          (18, (.force 10 16 (.force 13 14 (.fork 21 23 24)))),
          (19, (.fork 16 10 18)),
          (20, (.fork 16 10 18)),
          (21, (.fork 16 10 18)),
          (22, (.fork 16 10 18)),
          (23, (.fork 16 10 18)),
          (24, (.fork 16 10 18))
        ])),
        (8, (.force 3 18 (.force 1 13 (.force 10 16 (.force 24 21 (.fork 22 14 20)))))),
        (10, (.force 3 18 (.force 13 1 (.fork 21 23 24)))),
        (13, (.force 3 18 (.force 10 16 (.force 22 20 (.fork 24 14 21))))),
        (14, (.force 3 18 (.force 10 16 (.force 21 24 (.fork 13 1 23))))),
        (16, (.force 3 18 (.force 21 24 (.fork 13 1 23)))),
        (18, (.force 10 16 (.force 22 20 (.fork 24 14 21)))),
        (19, (.force 3 18 (.force 13 1 (.force 16 10 (.fork 21 20 23))))),
        (20, (.force 3 18 (.force 10 16 (.force 21 24 (.fork 13 1 23))))),
        (21, (.force 3 18 (.force 10 16 (.force 22 20 (.force 14 24 (.fork 13 1 8)))))),
        (22, (.force 16 10 (.fork 18 3 8))),
        (23, (.force 10 16 (.force 24 21 (.fork 22 14 20)))),
        (24, (.force 3 18 (.force 13 1 (.force 8 14 (.force 16 10 (.fork 21 20 23))))))
      ]))),
      (7, .saved),
      (8, (.force 7 11 (.force 24 21 (.force 20 4 (.fork 22 10 14))))),
      (10, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (11, (.force 24 21 (.force 4 20 (.force 8 3 (.fork 13 7 14))))),
      (13, (.force 24 21 (.force 20 4 (.fork 22 10 14)))),
      (14, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (15, (.force 7 11 (.force 13 8 (.force 24 21 (.force 20 4 (.fork 22 10 14)))))),
      (16, (.force 7 11 (.force 13 8 (.force 24 21 (.force 22 14 (.fork 20 4 10)))))),
      (18, (.force 7 11 (.force 13 8 (.force 24 21 (.force 20 4 (.fork 22 10 14)))))),
      (19, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (20, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (21, .saved),
      (22, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16))))),
      (23, (.force 7 11 (.force 8 13 (.force 21 24 (.force 3 4 (.fork 18 15 16)))))),
      (24, (.force 7 11 (.force 8 13 (.force 3 4 (.fork 18 15 16)))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos4848 : CertifiedPosition :=
  certify [] 4193 131206
    (.branch 8 [
      (3, (.force 11 10 (.force 18 16 (.force 23 20 (.force 19 24 (.fork 13 14 21)))))),
      (4, (.force 10 11 (.fork 20 22 23))),
      (9, (.branch 19 [
        (3, (.force 11 10 (.force 18 16 (.fork 23 20 24)))),
        (4, (.force 10 11 (.fork 20 22 23))),
        (10, (.force 18 16 (.fork 23 20 24))),
        (11, (.force 16 18 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
        (13, (.force 11 10 (.force 18 16 (.fork 23 20 24)))),
        (14, (.force 10 11 (.fork 20 22 23))),
        (15, (.force 10 11 (.fork 20 22 23))),
        (16, (.force 10 11 (.fork 20 22 23))),
        (18, (.force 10 11 (.fork 20 22 23))),
        (20, (.force 10 11 (.force 18 16 (.force 24 23 (.fork 14 13 22))))),
        (21, (.force 10 11 (.fork 20 22 23))),
        (22, (.force 10 11 (.force 23 20 (.fork 18 16 24)))),
        (23, (.force 10 11 (.force 18 16 (.force 22 20 (.fork 14 13 24))))),
        (24, (.force 10 11 (.fork 20 22 23)))
      ])),
      (10, (.force 18 16 (.force 20 23 (.force 4 24 (.fork 3 9 15))))),
      (11, (.force 16 18 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
      (13, (.force 11 10 (.force 18 16 (.force 3 15 (.force 20 23 (.fork 4 9 24)))))),
      (14, (.force 10 11 (.fork 20 22 23))),
      (15, (.force 10 11 (.fork 20 22 23))),
      (16, (.force 10 11 (.fork 20 22 23))),
      (18, (.force 10 11 (.fork 20 22 23))),
      (19, (.branch 9 [
        (3, (.force 10 11 (.force 13 14 (.fork 20 22 23)))),
        (4, (.force 16 18 (.force 10 11 (.fork 20 22 23)))),
        (10, (.force 3 4 (.force 16 18 (.force 13 14 (.force 21 24 (.fork 23 11 20)))))),
        (11, (.force 3 4 (.force 16 18 (.force 14 13 (.fork 24 21 22))))),
        (13, (.force 4 3 (.force 11 10 (.fork 20 23 24)))),
        (14, (.force 4 3 (.fork 20 23 24))),
        (15, (.force 3 4 (.force 16 18 (.force 10 11 (.fork 20 22 23))))),
        (16, (.force 4 3 (.fork 20 23 24))),
        (18, (.force 4 3 (.fork 20 23 24))),
        (20, (.force 3 4 (.force 16 18 (.force 10 11 (.force 14 13 (.fork 24 21 22)))))),
        (21, (.force 3 4 (.force 16 18 (.force 10 11 (.fork 20 22 23))))),
        (22, (.force 3 4 (.force 16 18 (.force 23 20 (.force 11 10 (.fork 13 14 21)))))),
        (23, (.force 4 3 (.fork 24 20 21))),
        (24, (.force 3 4 (.force 16 18 (.force 23 20 (.force 11 10 (.fork 13 14 21))))))
      ])),
      (20, (.force 11 10 (.branch 9 [
        (3, (.force 13 14 (.fork 21 23 24))),
        (4, (.force 13 14 (.fork 21 23 24))),
        (13, (.force 3 4 (.fork 18 15 16))),
        (14, (.force 3 4 (.fork 18 15 16))),
        (15, (.force 3 4 (.force 13 14 (.fork 21 23 24)))),
        (16, (.force 4 3 (.force 13 14 (.fork 21 23 24)))),
        (18, (.force 3 4 (.force 13 14 (.fork 21 23 24)))),
        (19, (.force 3 4 (.force 16 18 (.force 13 14 (.fork 21 23 24))))),
        (21, (.force 3 4 (.fork 18 15 16))),
        (22, (.force 3 4 (.fork 18 15 16))),
        (23, (.force 3 4 (.fork 18 15 16))),
        (24, (.force 3 4 (.fork 18 15 16)))
      ]))),
      (21, (.force 10 11 (.fork 20 22 23))),
      (22, (.force 11 10 (.force 23 20 (.force 18 16 (.force 21 13 (.fork 24 9 19)))))),
      (23, (.force 10 11 (.force 18 16 (.force 22 20 (.force 14 24 (.fork 13 9 19)))))),
      (24, (.force 10 11 (.fork 20 22 23)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20368 : CertifiedPosition :=
  certify [] 4417 141316
    (.branch 20 [
      (1, (.branch 3 [
        (4, (.fork 18 15 16)),
        (5, (.fork 4 9 24)),
        (7, (.fork 4 9 24)),
        (9, (.fork 18 15 16)),
        (10, (.fork 4 9 24)),
        (14, (.fork 4 9 24)),
        (15, (.fork 4 9 24)),
        (16, (.fork 4 9 24)),
        (18, (.fork 4 9 24)),
        (19, (.fork 4 9 24)),
        (21, (.force 23 5 (.fork 4 9 24))),
        (22, (.fork 4 9 24)),
        (23, (.branch 21 [
          (4, (.fork 15 16 18)),
          (5, (.fork 4 9 24)),
          (7, (.fork 4 9 24)),
          (9, (.fork 15 16 18)),
          (10, (.fork 4 9 24)),
          (14, (.fork 4 9 24)),
          (15, (.fork 4 9 24)),
          (16, (.fork 4 9 24)),
          (18, (.force 22 10 (.fork 24 4 9))),
          (19, (.fork 4 9 24)),
          (22, (.fork 18 15 16)),
          (24, (.fork 15 16 18))
        ])),
        (24, (.fork 18 15 16))
      ])),
      (3, (.force 1 5 (.force 4 24 (.fork 16 18 19)))),
      (4, (.fork 5 1 23)),
      (5, (.force 4 24 (.force 3 9 (.fork 18 15 16)))),
      (7, (.fork 5 1 23)),
      (9, (.fork 5 1 23)),
      (10, (.fork 5 1 23)),
      (14, (.fork 5 1 23)),
      (15, (.fork 5 1 23)),
      (16, (.fork 5 1 23)),
      (18, (.fork 5 1 23)),
      (19, (.fork 5 1 23)),
      (21, (.force 23 5 (.force 4 24 (.force 3 9 (.fork 18 15 16))))),
      (22, (.fork 5 1 23)),
      (23, (.branch 21 [
        (1, (.branch 3 [
          (4, (.fork 15 16 18)),
          (5, (.fork 4 9 24)),
          (7, (.fork 4 9 24)),
          (9, (.fork 15 16 18)),
          (10, (.fork 4 9 24)),
          (14, (.fork 4 9 24)),
          (15, (.fork 4 9 24)),
          (16, (.fork 4 9 24)),
          (18, (.force 22 10 (.fork 24 4 9))),
          (19, (.fork 4 9 24)),
          (22, (.fork 18 15 16)),
          (24, (.fork 15 16 18))
        ])),
        (3, (.force 1 5 (.fork 16 15 18))),
        (4, (.fork 16 15 18)),
        (5, (.fork 16 15 18)),
        (7, (.fork 16 15 18)),
        (9, (.fork 16 15 18)),
        (10, (.fork 16 15 18)),
        (14, (.fork 16 15 18)),
        (15, (.fork 24 4 9)),
        (16, (.fork 24 4 9)),
        (18, (.force 22 10 (.fork 24 4 9))),
        (19, (.fork 16 15 18)),
        (22, (.force 18 16 (.fork 24 4 9))),
        (24, (.fork 16 15 18))
      ])),
      (24, (.fork 5 1 23))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20417 : CertifiedPosition :=
  certify [gamePos20368] 4161 133124
    (.branch 8 [
      (1, (.force 13 7 (.force 9 14 (.force 3 4 (.fork 18 15 16))))),
      (3, (.force 1 5 (.force 16 18 (.force 4 19 (.force 24 20 (.force 9 21 (.fork 13 7 14))))))),
      (4, (.force 1 5 (.force 18 16 (.force 13 7 (.force 15 3 (.fork 14 9 19)))))),
      (5, (.force 18 16 (.force 13 7 (.force 15 3 (.fork 14 9 19))))),
      (7, (.force 5 1 (.force 16 18 (.force 20 23 (.force 22 10 (.fork 24 4 14)))))),
      (9, (.force 5 1 (.force 16 18 (.force 20 23 (.force 22 10 (.fork 24 4 14)))))),
      (10, (.force 1 5 (.force 16 18 (.force 4 19 (.force 9 3 (.fork 13 7 14)))))),
      (13, .saved),
      (14, (.force 5 1 (.force 13 7 (.force 16 18 (.force 20 23 (.force 22 10 (.force 21 15 (.fork 24 4 9)))))))),
      (15, (.force 5 1 (.force 13 7 (.force 9 14 (.force 4 3 (.fork 20 23 24)))))),
      (16, (.force 5 1 (.force 13 7 (.force 9 14 (.force 4 3 (.fork 20 23 24)))))),
      (18, (.force 5 1 (.force 13 7 (.force 9 14 (.force 4 3 (.fork 20 23 24)))))),
      (19, (.force 5 1 (.force 13 7 (.force 9 14 (.force 4 3 (.fork 20 23 24)))))),
      (20, (.force 1 5 (.force 16 18 (.force 4 19 (.force 9 3 (.fork 13 7 14)))))),
      (21, (.force 1 5 (.force 16 18 (.force 4 19 (.force 9 3 (.fork 13 7 14)))))),
      (22, (.force 5 1 (.force 13 7 (.force 9 14 (.force 3 4 (.fork 18 15 16)))))),
      (23, (.force 1 5 (.force 18 16 (.force 13 7 (.force 15 3 (.fork 14 9 19)))))),
      (24, (.force 1 5 (.force 18 16 (.force 13 7 (.force 15 3 (.fork 14 9 19))))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20525 : CertifiedPosition :=
  certify [] 4097 131080
    (.branch 4 [
      (1, (.fork 2 10 14)),
      (2, (.branch 8 [
        (1, (.force 24 20 (.force 14 22 (.fork 13 7 9)))),
        (5, (.force 24 20 (.force 14 22 (.fork 13 7 9)))),
        (6, (.force 24 20 (.force 14 22 (.fork 13 7 9)))),
        (7, (.force 20 24 (.force 5 23 (.force 6 1 (.fork 10 11 22))))),
        (9, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (10, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (11, (.force 13 7 (.force 9 14 (.force 24 20 (.force 6 21 (.force 16 18 (.fork 1 5 19))))))),
        (13, (.force 20 24 (.force 5 23 (.force 6 1 (.fork 11 7 10))))),
        (14, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (15, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (16, (.force 7 13 (.force 20 24 (.force 5 23 (.fork 6 1 11))))),
        (18, (.force 13 7 (.force 24 20 (.fork 14 9 22)))),
        (19, (.force 24 20 (.force 14 22 (.fork 13 7 9)))),
        (20, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (21, (.force 13 7 (.force 9 14 (.force 20 24 (.force 5 23 (.force 6 1 (.fork 10 11 22))))))),
        (22, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19))))),
        (23, (.force 13 7 (.force 24 20 (.fork 14 9 22)))),
        (24, (.force 7 13 (.force 6 11 (.force 1 5 (.fork 16 18 19)))))
      ])),
      (5, (.fork 2 10 14)),
      (6, (.fork 2 10 14)),
      (7, (.fork 2 10 14)),
      (8, (.fork 2 10 14)),
      (9, (.fork 2 10 14)),
      (10, (.force 14 2 (.fork 24 20 22))),
      (11, (.fork 2 10 14)),
      (13, (.fork 2 10 14)),
      (14, (.force 10 2 (.fork 20 22 24))),
      (15, (.fork 2 10 14)),
      (16, (.fork 2 10 14)),
      (18, (.fork 2 10 14)),
      (19, (.fork 2 10 14)),
      (20, (.fork 2 10 14)),
      (21, (.fork 2 10 14)),
      (22, (.fork 2 10 14)),
      (23, (.fork 2 10 14)),
      (24, (.fork 2 10 14))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos8539 : CertifiedPosition :=
  certify [] 16781313 131232
    (.branch 15 [
      (1, (.force 2 10 (.fork 4 14 20))),
      (2, (.force 3 18 (.force 20 4 (.fork 22 10 14)))),
      (3, (.force 2 10 (.fork 4 14 20))),
      (4, (.force 2 10 (.force 14 22 (.force 18 3 (.fork 19 13 23))))),
      (6, (.force 3 18 (.force 4 20 (.fork 2 10 14)))),
      (8, (.force 2 10 (.fork 4 14 20))),
      (9, (.branch 19 [
        (1, (.fork 18 3 23)),
        (2, (.fork 18 3 23)),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.fork 18 3 23)),
        (6, (.fork 18 3 23)),
        (8, (.fork 18 3 23)),
        (10, (.fork 18 3 23)),
        (11, (.fork 18 3 23)),
        (13, (.fork 18 3 23)),
        (14, (.fork 18 3 23)),
        (16, (.fork 18 3 23)),
        (18, (.force 2 10 (.fork 4 14 20))),
        (20, (.fork 18 3 23)),
        (21, (.fork 18 3 23)),
        (22, (.fork 18 3 23)),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (10, (.force 3 18 (.force 4 20 (.fork 14 2 22)))),
      (11, (.force 3 18 (.force 4 20 (.fork 2 10 14)))),
      (13, (.force 2 10 (.fork 4 14 20))),
      (14, (.force 3 18 (.force 10 2 (.fork 20 4 22)))),
      (16, (.force 2 10 (.fork 4 14 20))),
      (18, (.force 2 10 (.fork 4 14 20))),
      (19, (.branch 9 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 3 18 (.fork 4 8 20))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 2 10 (.force 14 22 (.force 8 13 (.force 18 3 (.fork 6 16 21)))))),
        (6, (.force 3 18 (.fork 4 8 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (10, (.force 3 18 (.fork 4 8 20))),
        (11, (.force 2 10 (.force 6 21 (.fork 4 14 20)))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 2 10 (.force 4 20 (.fork 3 8 18)))),
        (16, (.force 2 10 (.fork 4 14 20))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (20, (.force 2 10 (.fork 14 4 22))),
      (21, (.force 2 10 (.fork 4 14 20))),
      (22, (.force 2 10 (.fork 4 14 20))),
      (23, (.force 2 10 (.fork 4 14 20)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos8621 : CertifiedPosition :=
  certify [] 16781313 131712
    (.branch 19 [
      (1, (.force 2 10 (.fork 4 14 20))),
      (2, (.force 4 20 (.force 1 16 (.force 5 6 (.force 18 23 (.fork 14 13 22)))))),
      (3, (.force 2 10 (.fork 4 14 20))),
      (4, (.force 2 10 (.force 14 22 (.fork 18 13 23)))),
      (5, (.branch 15 [
        (1, (.fork 18 3 23)),
        (2, (.fork 18 3 23)),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.fork 18 3 23)),
        (6, (.fork 18 3 23)),
        (8, (.fork 18 3 23)),
        (10, (.fork 18 3 23)),
        (11, (.fork 18 3 23)),
        (13, (.fork 18 3 23)),
        (14, (.fork 18 3 23)),
        (16, (.fork 18 3 23)),
        (18, (.force 2 10 (.fork 4 14 20))),
        (20, (.fork 18 3 23)),
        (21, (.fork 18 3 23)),
        (22, (.fork 18 3 23)),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (6, (.force 2 10 (.fork 4 14 20))),
      (8, (.force 2 10 (.fork 4 14 20))),
      (10, (.force 4 20 (.fork 14 2 22))),
      (11, (.force 2 10 (.fork 4 14 20))),
      (13, (.force 2 10 (.fork 4 14 20))),
      (14, (.force 4 20 (.force 16 1 (.force 18 23 (.force 15 3 (.fork 10 2 11)))))),
      (15, (.branch 5 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 1 6 (.fork 4 16 20))),
        (3, (.force 1 6 (.fork 4 16 20))),
        (4, (.force 1 6 (.force 2 10 (.force 14 22 (.fork 18 13 23))))),
        (6, (.force 2 10 (.fork 4 14 20))),
        (8, (.force 1 6 (.fork 4 16 20))),
        (10, (.force 1 6 (.fork 4 16 20))),
        (11, (.force 1 6 (.fork 4 16 20))),
        (13, (.force 1 6 (.fork 4 16 20))),
        (14, (.force 1 6 (.fork 4 16 20))),
        (16, (.force 1 6 (.force 10 2 (.fork 20 4 22)))),
        (18, (.force 1 6 (.fork 4 16 20))),
        (20, (.force 1 6 (.force 2 10 (.fork 4 14 16)))),
        (21, (.force 1 6 (.fork 4 16 20))),
        (22, (.force 1 6 (.fork 4 16 20))),
        (23, (.force 1 6 (.fork 4 16 20)))
      ])),
      (16, (.force 2 10 (.fork 4 14 20))),
      (18, (.force 2 10 (.fork 4 14 20))),
      (20, (.force 2 10 (.fork 14 4 22))),
      (21, (.force 2 10 (.fork 4 14 20))),
      (22, (.force 2 10 (.fork 4 14 20))),
      (23, (.force 2 10 (.fork 4 14 20)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos8696 : CertifiedPosition :=
  certify [] 16781313 163968
    (.branch 5 [
      (1, (.force 2 10 (.fork 4 14 20))),
      (2, (.force 1 6 (.force 20 4 (.fork 22 10 14)))),
      (3, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (4, (.force 1 6 (.force 10 2 (.fork 22 14 20)))),
      (6, (.force 2 10 (.fork 4 14 20))),
      (8, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (9, (.branch 19 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 1 6 (.fork 4 16 20))),
        (3, (.force 1 6 (.fork 4 16 20))),
        (4, (.force 1 6 (.force 2 10 (.force 14 22 (.fork 18 13 23))))),
        (6, (.force 2 10 (.fork 4 14 20))),
        (8, (.force 1 6 (.fork 4 16 20))),
        (10, (.force 1 6 (.fork 4 16 20))),
        (11, (.force 1 6 (.fork 4 16 20))),
        (13, (.force 1 6 (.fork 4 16 20))),
        (14, (.force 1 6 (.fork 4 16 20))),
        (16, (.force 1 6 (.force 10 2 (.fork 20 4 22)))),
        (18, (.force 1 6 (.fork 4 16 20))),
        (20, (.force 1 6 (.force 2 10 (.fork 4 14 16)))),
        (21, (.force 1 6 (.fork 4 16 20))),
        (22, (.force 1 6 (.fork 4 16 20))),
        (23, (.force 1 6 (.fork 4 16 20)))
      ])),
      (10, (.force 1 6 (.force 4 20 (.fork 14 2 22)))),
      (11, (.force 1 6 (.force 4 20 (.fork 2 10 14)))),
      (13, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (14, (.force 1 6 (.force 10 2 (.fork 20 4 22)))),
      (16, (.force 1 6 (.force 10 2 (.fork 20 4 22)))),
      (18, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (19, (.branch 9 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.fork 6 1 21)),
        (3, (.fork 6 1 21)),
        (4, (.fork 6 1 21)),
        (6, (.force 2 10 (.fork 4 14 20))),
        (8, (.fork 6 1 21)),
        (10, (.fork 6 1 21)),
        (11, (.fork 6 1 21)),
        (13, (.fork 6 1 21)),
        (14, (.fork 6 1 21)),
        (16, (.fork 6 1 21)),
        (18, (.fork 6 1 21)),
        (20, (.fork 6 1 21)),
        (21, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
        (22, (.fork 6 1 21)),
        (23, (.fork 6 1 21))
      ])),
      (20, (.force 1 6 (.force 2 10 (.fork 14 4 22)))),
      (21, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (22, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
      (23, (.force 1 6 (.force 2 10 (.fork 4 14 20))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos8742 : CertifiedPosition :=
  certify [] 16781313 655488
    (.branch 9 [
      (1, (.force 2 10 (.fork 4 14 20))),
      (2, (.force 4 20 (.force 6 21 (.force 5 1 (.force 8 3 (.fork 14 13 22)))))),
      (3, (.force 2 10 (.fork 4 14 20))),
      (4, (.force 6 21 (.force 10 2 (.fork 5 1 11)))),
      (5, (.branch 15 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 3 18 (.fork 4 8 20))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 2 10 (.force 14 22 (.force 8 13 (.force 18 3 (.fork 6 16 21)))))),
        (6, (.force 3 18 (.fork 4 8 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (10, (.force 3 18 (.fork 4 8 20))),
        (11, (.force 2 10 (.force 6 21 (.fork 4 14 20)))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 2 10 (.force 4 20 (.fork 3 8 18)))),
        (16, (.force 2 10 (.fork 4 14 20))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (6, (.force 2 10 (.fork 4 14 20))),
      (8, (.force 2 10 (.fork 4 14 20))),
      (10, (.force 4 20 (.fork 14 2 22))),
      (11, (.force 2 10 (.fork 4 14 20))),
      (13, (.force 2 10 (.fork 4 14 20))),
      (14, (.force 4 20 (.force 3 8 (.force 6 21 (.force 5 1 (.fork 10 2 11)))))),
      (15, (.branch 5 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.fork 6 1 21)),
        (3, (.fork 6 1 21)),
        (4, (.fork 6 1 21)),
        (6, (.force 2 10 (.fork 4 14 20))),
        (8, (.fork 6 1 21)),
        (10, (.fork 6 1 21)),
        (11, (.fork 6 1 21)),
        (13, (.fork 6 1 21)),
        (14, (.fork 6 1 21)),
        (16, (.fork 6 1 21)),
        (18, (.fork 6 1 21)),
        (20, (.fork 6 1 21)),
        (21, (.force 1 6 (.force 2 10 (.fork 4 14 20)))),
        (22, (.fork 6 1 21)),
        (23, (.fork 6 1 21))
      ])),
      (16, (.force 2 10 (.fork 4 14 20))),
      (18, (.force 2 10 (.fork 4 14 20))),
      (20, (.force 2 10 (.fork 14 4 22))),
      (21, (.force 2 10 (.fork 4 14 20))),
      (22, (.force 2 10 (.fork 4 14 20))),
      (23, (.force 2 10 (.fork 4 14 20)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos20999 : CertifiedPosition :=
  certify [] 16781329 5374976
    (.branch 18 [
      (1, (.force 2 14 (.force 3 15 (.fork 8 7 9)))),
      (2, (.force 3 15 (.force 8 9 (.force 7 13 (.fork 6 11 16))))),
      (3, (.force 14 2 (.fork 19 13 23))),
      (5, (.force 2 14 (.force 3 15 (.force 7 8 (.force 23 19 (.fork 6 1 11)))))),
      (6, (.force 2 14 (.force 3 15 (.fork 8 7 9)))),
      (7, (.force 2 14 (.force 19 23 (.force 16 1 (.force 8 6 (.fork 3 9 15)))))),
      (8, (.force 3 15 (.force 14 2 (.fork 19 13 23)))),
      (9, (.force 2 14 (.force 3 15 (.force 19 23 (.force 16 1 (.fork 8 6 7)))))),
      (11, (.force 2 14 (.force 19 23 (.force 3 15 (.force 16 1 (.fork 8 6 7)))))),
      (13, (.force 2 14 (.force 3 15 (.fork 8 7 9)))),
      (14, (.force 3 15 (.force 8 9 (.fork 7 2 13)))),
      (15, (.force 2 14 (.force 19 23 (.force 16 1 (.force 8 6 (.fork 3 7 9)))))),
      (16, (.branch 21 [
        (1, (.force 2 14 (.force 9 6 (.fork 3 8 15)))),
        (2, (.force 6 9 (.force 5 1 (.force 7 11 (.force 15 3 (.force 13 8 (.fork 19 14 23))))))),
        (3, (.force 2 14 (.force 6 9 (.fork 1 5 7)))),
        (5, (.force 2 14 (.force 6 9 (.fork 7 1 11)))),
        (6, (.force 2 14 (.force 23 19 (.force 3 15 (.force 11 13 (.fork 8 7 9)))))),
        (7, (.force 2 14 (.force 9 6 (.fork 3 8 15)))),
        (8, (.force 6 9 (.force 1 5 (.force 23 19 (.fork 7 2 11))))),
        (9, (.force 14 2 (.fork 19 13 23))),
        (11, (.force 15 3 (.force 2 14 (.force 6 9 (.fork 1 5 7))))),
        (13, (.force 2 14 (.force 9 6 (.fork 3 8 15)))),
        (14, (.force 6 9 (.force 1 5 (.fork 7 2 11)))),
        (15, (.branch 11 [
          (1, (.fork 6 7 9)),
          (2, (.fork 6 7 9)),
          (3, (.fork 6 7 9)),
          (5, (.force 7 6 (.fork 13 8 23))),
          (6, (.fork 23 13 19)),
          (7, (.branch 5 [
            (1, (.fork 23 13 19)),
            (2, (.fork 6 1 9)),
            (3, (.fork 6 1 9)),
            (6, (.fork 23 13 19)),
            (8, (.fork 6 1 9)),
            (9, (.force 19 23 (.fork 14 2 13))),
            (13, (.fork 6 1 9)),
            (14, (.fork 6 1 9)),
            (19, (.force 9 6 (.force 2 14 (.force 3 8 (.fork 13 1 23))))),
            (23, (.fork 6 1 9))
          ])),
          (8, (.fork 6 7 9)),
          (9, (.fork 23 13 19)),
          (13, (.fork 6 7 9)),
          (14, (.fork 6 7 9)),
          (19, (.fork 6 7 9)),
          (23, (.fork 6 7 9))
        ])),
        (19, (.force 2 14 (.force 6 9 (.fork 7 1 11)))),
        (23, (.force 2 14 (.force 6 9 (.fork 1 5 7))))
      ])),
      (19, (.force 2 14 (.force 3 15 (.fork 8 7 9)))),
      (21, (.branch 16 [
        (1, (.force 2 14 (.force 3 15 (.fork 8 6 7)))),
        (2, (.fork 19 1 23)),
        (3, (.fork 19 1 23)),
        (5, (.fork 19 1 23)),
        (6, (.fork 19 1 23)),
        (7, (.fork 19 1 23)),
        (8, (.fork 19 1 23)),
        (9, (.fork 19 1 23)),
        (11, (.fork 19 1 23)),
        (13, (.fork 19 1 23)),
        (14, (.fork 19 1 23)),
        (15, (.fork 19 1 23)),
        (19, (.force 2 14 (.force 3 15 (.fork 8 6 7)))),
        (23, (.force 1 19 (.fork 6 5 8)))
      ])),
      (23, (.force 2 14 (.force 3 15 (.fork 8 7 9))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21020 : CertifiedPosition :=
  certify [gamePos20999] 4097 132096
    (.branch 4 [
      (1, (.force 14 2 (.fork 24 20 22))),
      (2, (.force 20 24 (.branch 8 [
        (1, (.force 3 9 (.force 5 23 (.force 7 13 (.force 18 15 (.fork 6 11 16)))))),
        (3, (.force 5 23 (.force 1 6 (.force 13 7 (.force 19 16 (.fork 14 9 18)))))),
        (5, (.force 3 9 (.force 7 13 (.force 6 11 (.fork 18 15 16))))),
        (6, (.force 5 23 (.force 9 3 (.fork 13 7 14)))),
        (7, (.force 5 23 (.force 6 1 (.force 18 16 (.fork 3 9 15))))),
        (9, (.force 5 23 (.force 6 1 (.fork 7 11 13)))),
        (11, (.force 3 9 (.force 5 23 (.force 6 1 (.fork 18 15 16))))),
        (13, (.force 3 9 (.force 5 23 (.force 6 1 (.fork 18 15 16))))),
        (14, (.force 3 9 (.force 5 23 (.force 6 1 (.fork 7 11 13))))),
        (15, (.force 3 9 (.force 5 23 (.force 6 1 (.fork 7 11 13))))),
        (16, (.force 3 9 (.force 5 23 (.force 6 1 (.fork 7 11 13))))),
        (18, (.force 3 9 (.force 7 13 (.force 6 11 (.fork 5 1 23))))),
        (19, (.force 3 9 (.force 7 13 (.force 5 23 (.force 18 15 (.fork 6 1 11)))))),
        (21, (.force 5 23 (.force 1 6 (.force 9 3 (.fork 13 7 14))))),
        (22, (.force 3 9 (.force 5 23 (.force 18 15 (.fork 6 1 16))))),
        (23, (.force 3 9 (.force 7 13 (.force 18 15 (.fork 6 11 16)))))
      ]))),
      (3, (.force 14 2 (.fork 24 20 22))),
      (5, (.force 14 2 (.fork 24 20 22))),
      (6, (.force 14 2 (.fork 24 20 22))),
      (7, (.force 14 2 (.fork 24 20 22))),
      (8, (.force 14 2 (.fork 24 20 22))),
      (9, (.force 14 2 (.fork 24 20 22))),
      (11, (.force 14 2 (.fork 24 20 22))),
      (13, (.force 14 2 (.fork 24 20 22))),
      (14, (.force 20 24 (.branch 6 [
        (1, (.force 7 11 (.force 8 13 (.fork 3 2 9)))),
        (2, (.force 1 5 (.force 7 11 (.force 8 13 (.fork 16 18 19))))),
        (3, (.force 1 5 (.fork 7 2 11))),
        (5, (.force 7 11 (.force 1 2 (.force 8 13 (.fork 16 18 19))))),
        (7, (.force 5 1 (.force 8 23 (.force 18 16 (.fork 3 9 15))))),
        (8, (.force 1 5 (.fork 7 2 11))),
        (9, (.force 1 5 (.fork 7 2 11))),
        (11, (.force 1 5 (.force 7 2 (.force 8 13 (.fork 16 18 19))))),
        (13, (.force 1 5 (.fork 7 2 11))),
        (15, (.force 1 5 (.fork 7 2 11))),
        (16, (.force 1 5 (.fork 7 2 11))),
        (18, (.force 1 5 (.fork 7 2 11))),
        (19, (.force 1 5 (.fork 7 2 11))),
        (21, (.force 1 5 (.fork 7 2 11))),
        (22, (.force 1 5 (.fork 7 2 11))),
        (23, (.force 1 5 (.fork 7 2 11)))
      ]))),
      (15, (.force 14 2 (.fork 24 20 22))),
      (16, (.force 14 2 (.fork 24 20 22))),
      (18, (.force 14 2 (.fork 24 20 22))),
      (19, (.force 14 2 (.fork 24 20 22))),
      (20, (.force 2 14 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ]))),
      (21, (.force 14 2 (.fork 24 20 22))),
      (22, (.force 24 20 .saved)),
      (23, (.force 14 2 (.fork 24 20 22))),
      (24, (.force 2 14 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11))
      ])))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos14913 : CertifiedPosition :=
  certify [] 4113 133124
    (.branch 8 [
      (1, (.force 3 9 (.force 18 15 (.force 24 20 (.force 14 22 (.fork 13 7 19)))))),
      (3, (.force 13 7 (.force 9 14 (.force 24 20 (.force 6 21 (.force 16 18 (.fork 1 5 19))))))),
      (5, (.force 9 3 (.fork 13 7 14))),
      (6, (.force 3 9 (.force 18 15 (.force 24 20 (.force 14 22 (.fork 13 7 19)))))),
      (7, (.force 9 3 (.force 13 14 (.force 24 20 (.force 6 21 (.force 16 18 (.fork 1 5 19))))))),
      (9, (.branch 1 [
        (3, (.force 5 6 (.fork 20 23 24))),
        (5, (.force 19 16 (.force 24 20 (.force 18 23 (.fork 13 7 14))))),
        (6, (.force 13 7 (.force 19 16 (.force 14 18 (.fork 24 20 22))))),
        (7, (.force 19 16 (.force 5 6 (.fork 20 23 24)))),
        (10, (.force 5 6 (.fork 20 23 24))),
        (13, (.force 5 6 (.fork 20 23 24))),
        (14, (.force 5 6 (.fork 20 23 24))),
        (15, (.force 5 6 (.fork 20 23 24))),
        (16, (.force 5 6 (.fork 20 23 24))),
        (18, (.force 5 6 (.fork 20 23 24))),
        (19, (.force 7 13 (.force 5 6 (.fork 20 23 24)))),
        (20, (.force 6 5 (.fork 16 18 19))),
        (21, (.force 6 5 (.fork 16 18 19))),
        (22, (.force 5 6 (.fork 20 23 24))),
        (23, (.force 5 6 (.force 13 7 (.force 19 16 (.force 24 20 (.fork 14 18 22)))))),
        (24, (.force 6 5 (.fork 16 18 19)))
      ])),
      (10, (.force 3 9 (.force 20 24 (.force 5 23 (.force 6 1 (.fork 18 15 16)))))),
      (13, (.force 3 9 (.force 18 15 (.force 16 6 (.force 24 20 (.fork 19 1 23)))))),
      (14, (.force 3 9 (.force 7 13 (.force 18 15 (.force 16 6 (.force 19 1 (.fork 24 20 23))))))),
      (15, (.force 9 3 (.fork 13 7 14))),
      (16, (.force 9 3 (.fork 13 7 14))),
      (18, (.force 9 3 (.fork 13 7 14))),
      (19, (.force 9 3 (.fork 13 7 14))),
      (20, (.force 9 3 (.fork 13 7 14))),
      (21, (.force 3 9 (.force 18 15 (.force 16 6 (.force 24 20 (.fork 19 1 23)))))),
      (22, (.force 3 9 (.force 7 13 (.force 18 15 (.force 16 6 (.force 19 1 (.fork 24 20 23))))))),
      (23, (.force 3 9 (.force 18 15 (.force 16 6 (.force 24 20 (.force 14 22 (.fork 13 7 19))))))),
      (24, (.force 9 3 (.fork 13 7 14)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos18054 : CertifiedPosition :=
  certify [] 4105 139268
    (.branch 6 [
      (1, (.force 11 7 (.force 5 10 (.force 18 15 (.force 8 16 (.force 20 23 (.fork 4 9 24))))))),
      (4, (.force 5 1 (.fork 11 7 10))),
      (5, (.branch 4 [
        (1, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (7, (.force 15 18 (.force 9 8 (.fork 24 20 21)))),
        (8, (.force 11 7 (.force 15 18 (.force 10 16 (.fork 20 22 24))))),
        (9, (.force 15 18 (.force 20 24 (.force 16 21 (.fork 10 11 22))))),
        (10, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (11, (.force 8 9 (.fork 18 15 16))),
        (14, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (15, (.force 7 11 (.force 9 8 (.fork 24 20 21)))),
        (16, (.force 7 11 (.force 9 8 (.fork 24 20 21)))),
        (18, (.force 7 11 (.force 9 8 (.fork 24 20 21)))),
        (19, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (20, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (21, (.force 8 9 (.fork 18 15 16))),
        (22, (.force 7 11 (.force 8 9 (.fork 18 15 16)))),
        (23, (.force 8 9 (.fork 18 15 16))),
        (24, (.force 7 11 (.force 8 9 (.fork 18 15 16))))
      ])),
      (7, (.force 5 1 (.force 10 11 (.force 15 18 (.force 20 22 (.force 23 8 (.force 21 16 (.fork 24 4 9)))))))),
      (8, (.force 1 5 (.force 11 7 (.force 15 18 (.force 16 10 (.force 20 21 (.fork 4 19 24))))))),
      (9, (.force 5 1 (.fork 11 7 10))),
      (10, (.force 5 1 (.force 11 7 (.force 18 15 (.force 8 16 (.force 20 23 (.fork 4 9 24))))))),
      (11, (.force 5 1 (.branch 20 [
        (4, (.force 10 22 (.force 18 15 (.fork 8 16 23)))),
        (7, (.force 4 24 (.fork 8 9 23))),
        (8, (.force 15 18 (.force 21 16 (.fork 24 4 9)))),
        (9, (.force 4 24 (.force 10 22 (.force 18 15 (.fork 8 16 23))))),
        (10, (.force 4 24 (.fork 8 9 23))),
        (14, (.force 4 24 (.fork 8 9 23))),
        (15, (.force 4 24 (.fork 8 9 23))),
        (16, (.force 4 24 (.fork 8 9 23))),
        (18, (.force 4 24 (.fork 8 9 23))),
        (19, (.force 4 24 (.fork 8 9 23))),
        (21, (.force 23 8 (.force 15 18 (.force 22 10 (.fork 24 4 14))))),
        (22, (.force 4 24 (.fork 8 9 23))),
        (23, (.branch 21 [
          (4, (.fork 15 16 18)),
          (7, (.fork 15 16 18)),
          (8, (.fork 15 16 18)),
          (9, (.fork 15 16 18)),
          (10, (.fork 15 16 18)),
          (14, (.fork 15 16 18)),
          (15, (.fork 24 4 9)),
          (16, (.fork 24 4 9)),
          (18, (.force 22 10 (.fork 24 4 9))),
          (19, (.fork 15 16 18)),
          (22, (.force 18 15 (.fork 24 4 9))),
          (24, (.fork 15 16 18))
        ])),
        (24, (.force 10 22 (.force 18 15 (.fork 8 16 23))))
      ]))),
      (14, (.force 5 1 (.fork 11 7 10))),
      (15, (.force 5 1 (.fork 11 7 10))),
      (16, (.force 5 1 (.fork 11 7 10))),
      (18, (.force 5 1 (.fork 11 7 10))),
      (19, (.force 5 1 (.fork 11 7 10))),
      (20, (.force 5 1 (.fork 11 7 10))),
      (21, (.force 5 1 (.fork 11 7 10))),
      (22, (.force 5 1 (.fork 11 7 10))),
      (23, (.force 5 1 (.fork 11 7 10))),
      (24, (.force 5 1 (.fork 11 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos18137 : CertifiedPosition :=
  certify [gamePos18054] 4097 139264
    (.branch 3 [
      (1, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (2, .saved),
      (4, (.force 2 10 (.force 7 8 (.fork 6 1 11)))),
      (5, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (6, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (7, (.force 10 2 (.force 15 18 (.force 16 11 (.fork 20 21 22))))),
      (8, (.force 10 2 (.force 15 18 (.force 11 16 (.fork 6 5 7))))),
      (9, (.force 2 10 (.force 7 8 (.force 14 4 (.fork 6 1 11))))),
      (10, (.branch 4 [
        (1, (.force 2 14 (.fork 8 7 9))),
        (2, (.force 8 9 (.force 18 15 (.force 16 6 (.force 24 20 (.fork 19 1 23)))))),
        (5, (.force 2 14 (.fork 8 7 9))),
        (6, (.force 2 14 (.fork 8 7 9))),
        (7, (.force 9 8 (.force 14 2 (.fork 24 20 22)))),
        (8, (.force 14 2 (.fork 24 20 22))),
        (9, (.force 14 2 (.fork 24 20 22))),
        (11, (.force 2 14 (.fork 8 7 9))),
        (14, (.force 8 9 (.force 7 2 (.force 6 11 (.fork 18 15 16))))),
        (15, (.force 2 14 (.fork 8 7 9))),
        (16, (.force 2 14 (.fork 8 7 9))),
        (18, (.force 8 9 (.fork 2 7 14))),
        (19, (.force 2 14 (.force 18 15 (.fork 8 7 9)))),
        (20, (.force 2 14 (.fork 8 7 9))),
        (21, (.force 2 14 (.fork 8 7 9))),
        (22, (.force 2 14 (.fork 8 7 9))),
        (23, (.force 2 14 (.fork 8 7 9))),
        (24, (.force 2 14 (.fork 8 7 9)))
      ])),
      (11, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (14, (.force 10 2 (.force 18 15 (.force 20 22 (.force 4 24 (.force 8 9 (.force 5 23 (.fork 6 1 11)))))))),
      (15, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (16, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (18, (.force 2 10 (.force 7 8 (.fork 6 1 11)))),
      (19, (.force 2 10 (.force 4 14 (.force 18 15 (.fork 8 7 9))))),
      (20, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (21, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (22, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (23, (.force 2 10 (.force 4 14 (.fork 8 7 9)))),
      (24, (.force 2 10 (.force 4 14 (.fork 8 7 9))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21238 : CertifiedPosition :=
  certify [] 4099 163904
    (.branch 24 [
      (2, (.force 20 4 (.fork 22 10 14))),
      (3, (.force 2 10 (.fork 4 14 20))),
      (4, (.force 10 2 (.fork 22 14 20))),
      (5, (.branch 7 [
        (2, (.force 8 13 (.force 20 4 (.fork 22 10 14)))),
        (3, (.force 4 20 (.fork 2 10 14))),
        (4, (.force 8 13 (.fork 2 3 10))),
        (8, (.force 10 2 (.fork 20 4 22))),
        (9, (.force 4 20 (.fork 2 10 14))),
        (10, (.branch 11 [
          (2, (.fork 13 3 8)),
          (3, (.force 4 20 (.fork 14 2 22))),
          (4, (.fork 13 3 8)),
          (8, (.force 3 13 (.force 14 22 (.fork 4 2 20)))),
          (9, (.fork 13 3 8)),
          (13, (.force 4 20 (.fork 14 2 22))),
          (14, (.fork 13 3 8)),
          (16, (.fork 13 3 8)),
          (18, (.fork 13 3 8)),
          (19, (.fork 13 3 8)),
          (20, (.fork 13 3 8)),
          (21, (.fork 13 3 8)),
          (22, (.fork 13 3 8)),
          (23, (.fork 13 3 8))
        ])),
        (11, (.force 10 2 (.fork 20 4 22))),
        (13, (.force 4 20 (.fork 2 10 14))),
        (14, (.force 4 20 (.force 8 13 (.fork 2 3 10)))),
        (16, (.force 8 13 (.fork 2 3 10))),
        (18, (.force 4 20 (.fork 2 10 14))),
        (19, (.force 4 20 (.fork 2 10 14))),
        (20, (.force 8 13 (.fork 2 3 10))),
        (21, (.force 4 20 (.force 16 19 (.fork 2 10 14)))),
        (22, (.force 4 20 (.fork 2 10 14))),
        (23, (.force 4 20 (.force 8 13 (.fork 2 3 10))))
      ])),
      (7, (.branch 5 [
        (2, (.force 20 4 (.fork 22 10 14))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 10 2 (.fork 22 14 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (9, (.branch 19 [
          (2, (.fork 4 16 20)),
          (3, (.fork 4 16 20)),
          (4, (.force 2 10 (.force 14 22 (.fork 18 13 23)))),
          (8, (.fork 4 16 20)),
          (10, (.fork 4 16 20)),
          (11, (.fork 4 16 20)),
          (13, (.fork 4 16 20)),
          (14, (.fork 4 16 20)),
          (16, (.force 10 2 (.fork 20 4 22))),
          (18, (.fork 4 16 20)),
          (20, (.force 2 10 (.fork 4 14 16))),
          (21, (.fork 4 16 20)),
          (22, (.fork 4 16 20)),
          (23, (.fork 4 16 20))
        ])),
        (10, (.force 4 20 (.fork 14 2 22))),
        (11, (.force 4 20 (.fork 2 10 14))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 10 2 (.fork 20 4 22))),
        (16, (.force 10 2 (.fork 20 4 22))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (19, (.branch 9 [
          (2, (.force 4 20 (.force 8 3 (.fork 14 13 22)))),
          (3, (.force 2 10 (.fork 4 14 20))),
          (4, (.force 10 2 (.fork 22 14 20))),
          (8, (.force 2 10 (.fork 4 14 20))),
          (10, (.force 4 20 (.fork 14 2 22))),
          (11, (.force 4 20 (.fork 2 10 14))),
          (13, (.force 2 10 (.fork 4 14 20))),
          (14, (.force 10 2 (.fork 20 4 22))),
          (16, (.force 10 2 (.fork 20 4 22))),
          (18, (.force 2 10 (.fork 4 14 20))),
          (20, (.force 2 10 (.fork 14 4 22))),
          (21, (.force 2 10 (.fork 4 14 20))),
          (22, (.force 2 10 (.fork 4 14 20))),
          (23, (.force 2 10 (.fork 4 14 20)))
        ])),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (8, (.force 2 10 (.fork 4 14 20))),
      (9, (.force 2 10 (.fork 4 14 20))),
      (10, (.force 4 20 (.fork 14 2 22))),
      (11, (.force 4 20 (.fork 2 10 14))),
      (13, (.force 2 10 (.fork 4 14 20))),
      (14, (.force 10 2 (.fork 20 4 22))),
      (16, (.force 10 2 (.fork 20 4 22))),
      (18, (.force 2 10 (.fork 4 14 20))),
      (19, (.force 2 10 (.fork 4 14 20))),
      (20, (.force 2 10 (.fork 14 4 22))),
      (21, (.force 2 10 (.fork 4 14 20))),
      (22, (.force 2 10 (.fork 4 14 20))),
      (23, (.force 2 10 (.fork 4 14 20)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21290 : CertifiedPosition :=
  certify [gamePos21238] 4097 163840
    (.branch 1 [
      (2, (.force 5 6 (.branch 8 [
        (3, (.force 7 13 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
        (4, (.force 13 7 (.force 3 11 (.force 14 9 (.force 19 18 (.force 20 23 (.fork 22 10 24))))))),
        (7, (.force 20 23 (.force 22 10 (.fork 24 4 14)))),
        (9, (.force 7 13 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
        (10, (.force 13 7 (.force 9 14 (.fork 3 4 11)))),
        (11, (.force 13 7 (.force 9 14 (.force 4 3 (.fork 20 23 24))))),
        (13, (.force 20 23 (.force 22 10 (.fork 24 4 14)))),
        (14, (.force 13 7 (.force 3 11 (.force 20 23 (.fork 4 9 24))))),
        (16, (.force 7 13 (.force 20 23 (.force 24 4 (.fork 22 10 14))))),
        (18, (.force 7 13 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
        (19, (.force 7 13 (.force 20 23 (.force 22 10 (.fork 24 4 14))))),
        (20, (.force 13 7 (.force 3 11 (.fork 9 4 14)))),
        (21, (.force 13 7 (.force 3 11 (.fork 9 4 14)))),
        (22, (.force 13 7 (.force 3 11 (.fork 9 4 14)))),
        (23, (.force 13 7 (.force 3 11 (.fork 9 4 14)))),
        (24, (.force 13 7 (.force 3 11 (.fork 9 4 14))))
      ]))),
      (3, (.force 2 10 (.fork 6 5 7))),
      (4, (.force 2 10 (.fork 6 5 7))),
      (5, (.branch 7 [
        (2, (.force 11 6 (.fork 13 3 8))),
        (3, (.fork 2 6 10)),
        (4, (.fork 2 6 10)),
        (6, (.force 8 13 (.fork 2 3 10))),
        (8, (.fork 2 6 10)),
        (9, (.fork 2 6 10)),
        (10, (.fork 6 2 11)),
        (11, (.fork 2 6 10)),
        (13, (.fork 2 6 10)),
        (14, (.fork 2 6 10)),
        (16, (.fork 2 6 10)),
        (18, (.fork 2 6 10)),
        (19, (.fork 2 6 10)),
        (20, (.fork 2 6 10)),
        (21, (.fork 2 6 10)),
        (22, (.fork 2 6 10)),
        (23, (.fork 2 6 10)),
        (24, (.fork 2 6 10))
      ])),
      (6, .saved),
      (7, (.force 5 6 (.branch 24 [
        (2, (.force 20 4 (.fork 22 10 14))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 10 2 (.fork 22 14 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (9, (.branch 19 [
          (2, (.fork 4 16 20)),
          (3, (.fork 4 16 20)),
          (4, (.force 2 10 (.force 14 22 (.fork 18 13 23)))),
          (8, (.fork 4 16 20)),
          (10, (.fork 4 16 20)),
          (11, (.fork 4 16 20)),
          (13, (.fork 4 16 20)),
          (14, (.fork 4 16 20)),
          (16, (.force 10 2 (.fork 20 4 22))),
          (18, (.fork 4 16 20)),
          (20, (.force 2 10 (.fork 4 14 16))),
          (21, (.fork 4 16 20)),
          (22, (.fork 4 16 20)),
          (23, (.fork 4 16 20))
        ])),
        (10, (.force 4 20 (.fork 14 2 22))),
        (11, (.force 4 20 (.fork 2 10 14))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 10 2 (.fork 20 4 22))),
        (16, (.force 10 2 (.fork 20 4 22))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (19, (.branch 9 [
          (2, (.force 4 20 (.force 8 3 (.fork 14 13 22)))),
          (3, (.force 2 10 (.fork 4 14 20))),
          (4, (.force 10 2 (.fork 22 14 20))),
          (8, (.force 2 10 (.fork 4 14 20))),
          (10, (.force 4 20 (.fork 14 2 22))),
          (11, (.force 4 20 (.fork 2 10 14))),
          (13, (.force 2 10 (.fork 4 14 20))),
          (14, (.force 10 2 (.fork 20 4 22))),
          (16, (.force 10 2 (.fork 20 4 22))),
          (18, (.force 2 10 (.fork 4 14 20))),
          (20, (.force 2 10 (.fork 14 4 22))),
          (21, (.force 2 10 (.fork 4 14 20))),
          (22, (.force 2 10 (.fork 4 14 20))),
          (23, (.force 2 10 (.fork 4 14 20)))
        ])),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ]))),
      (8, (.force 2 10 (.fork 6 5 7))),
      (9, (.force 2 10 (.fork 6 5 7))),
      (10, (.force 6 5 (.fork 7 2 11))),
      (11, (.force 5 6 (.branch 4 [
        (2, (.force 20 24 (.force 8 23 (.force 9 3 (.fork 13 7 14))))),
        (3, (.fork 2 10 14)),
        (7, (.fork 2 10 14)),
        (8, (.fork 2 10 14)),
        (9, (.fork 2 10 14)),
        (10, (.force 16 19 (.force 14 2 (.fork 24 20 22)))),
        (13, (.fork 2 10 14)),
        (14, (.force 10 2 (.fork 20 22 24))),
        (16, (.force 10 2 (.fork 20 22 24))),
        (18, (.fork 2 10 14)),
        (19, (.fork 2 10 14)),
        (20, (.fork 2 10 14)),
        (21, (.fork 2 10 14)),
        (22, (.fork 2 10 14)),
        (23, (.fork 2 10 14)),
        (24, (.fork 2 10 14))
      ]))),
      (13, (.force 2 10 (.fork 6 5 7))),
      (14, (.force 2 10 (.fork 6 5 7))),
      (16, (.force 6 5 (.fork 7 2 11))),
      (18, (.force 2 10 (.fork 6 5 7))),
      (19, (.force 2 10 (.fork 6 5 7))),
      (20, (.force 2 10 (.fork 6 5 7))),
      (21, (.force 2 10 (.fork 6 5 7))),
      (22, (.force 2 10 (.fork 6 5 7))),
      (23, (.force 2 10 (.fork 6 5 7))),
      (24, (.force 2 10 (.fork 6 5 7)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21472 : CertifiedPosition :=
  certify [] 4161 4390912
    (.branch 21 [
      (1, (.force 2 10 (.force 4 14 (.fork 24 9 20)))),
      (2, (.force 5 1 (.fork 11 7 10))),
      (3, (.force 1 5 (.fork 2 7 10))),
      (4, (.force 1 5 (.fork 2 7 10))),
      (5, (.force 2 10 (.fork 7 1 11))),
      (7, (.force 2 10 (.force 4 14 (.fork 24 9 20)))),
      (8, (.force 1 5 (.fork 2 7 10))),
      (9, (.force 1 5 (.fork 2 7 10))),
      (10, (.force 1 5 (.fork 7 2 11))),
      (11, (.force 1 5 (.fork 2 7 10))),
      (13, (.force 1 5 (.fork 2 7 10))),
      (14, (.force 1 5 (.fork 2 7 10))),
      (15, (.force 1 5 (.fork 7 2 11))),
      (18, (.branch 23 [
        (1, (.fork 11 7 13)),
        (2, (.fork 11 7 13)),
        (3, (.fork 11 7 13)),
        (4, (.fork 11 7 13)),
        (5, (.fork 11 7 13)),
        (7, (.force 2 10 (.force 4 14 (.fork 24 9 20)))),
        (8, (.fork 11 7 13)),
        (9, (.fork 11 7 13)),
        (10, (.fork 11 7 13)),
        (11, (.force 1 5 (.fork 2 7 10))),
        (13, (.force 1 5 (.fork 2 7 10))),
        (14, (.fork 11 7 13)),
        (15, (.fork 11 7 13)),
        (19, (.fork 11 7 13)),
        (20, (.fork 11 7 13)),
        (24, (.fork 11 7 13))
      ])),
      (19, (.force 1 5 (.fork 2 7 10))),
      (20, (.force 1 5 (.fork 2 7 10))),
      (23, (.branch 18 [
        (1, (.force 2 10 (.force 4 14 (.fork 24 9 20)))),
        (2, (.force 1 5 (.force 7 11 (.force 8 13 (.force 9 24 (.fork 3 4 15)))))),
        (3, (.force 1 5 (.fork 2 7 10))),
        (4, (.force 1 5 (.fork 2 7 10))),
        (5, (.force 2 10 (.fork 7 1 11))),
        (7, (.force 1 5 (.force 15 3 (.force 2 10 (.force 4 14 (.fork 24 9 20)))))),
        (8, (.force 2 10 (.fork 1 5 7))),
        (9, (.force 1 5 (.fork 2 7 10))),
        (10, (.force 1 5 (.fork 7 2 11))),
        (11, (.force 1 5 (.fork 2 7 10))),
        (13, (.force 1 5 (.fork 2 7 10))),
        (14, (.force 1 5 (.fork 2 7 10))),
        (15, (.force 1 5 (.fork 7 2 11))),
        (19, (.force 1 5 (.fork 2 7 10))),
        (20, (.force 2 10 (.fork 1 5 7))),
        (24, (.force 1 5 (.fork 2 7 10)))
      ])),
      (24, (.force 1 5 (.fork 2 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21477 : CertifiedPosition :=
  certify [gamePos21472] 4097 196608
    (.branch 6 [
      (1, (.force 10 2 (.fork 11 5 7))),
      (2, (.force 5 1 (.fork 11 7 10))),
      (3, (.force 1 5 (.fork 2 7 10))),
      (4, (.force 1 5 (.fork 2 7 10))),
      (5, (.force 2 10 (.fork 7 1 11))),
      (7, (.force 5 1 (.fork 10 2 11))),
      (8, (.force 1 5 (.fork 2 7 10))),
      (9, (.force 1 5 (.fork 2 7 10))),
      (10, (.force 1 5 (.fork 7 2 11))),
      (11, (.force 1 5 (.fork 2 7 10))),
      (13, (.force 1 5 (.fork 2 7 10))),
      (14, (.force 1 5 (.fork 2 7 10))),
      (15, (.force 1 5 (.fork 7 2 11))),
      (18, (.force 1 5 (.fork 2 7 10))),
      (19, (.force 1 5 (.fork 2 7 10))),
      (20, (.force 1 5 (.fork 2 7 10))),
      (21, (.branch 22 [
        (1, (.fork 10 2 20)),
        (2, (.force 1 5 (.force 7 11 (.force 13 8 (.force 24 14 (.fork 20 4 10)))))),
        (3, (.fork 10 2 20)),
        (4, (.fork 10 2 20)),
        (5, (.fork 10 2 20)),
        (7, (.fork 10 2 20)),
        (8, (.fork 10 2 20)),
        (9, (.fork 10 2 20)),
        (10, (.force 1 5 (.fork 7 2 11))),
        (11, (.fork 10 2 20)),
        (13, (.fork 10 2 20)),
        (14, (.fork 10 2 20)),
        (15, (.force 20 10 (.force 11 7 (.force 5 1 (.fork 24 4 14))))),
        (18, (.fork 10 2 20)),
        (19, (.fork 10 2 20)),
        (20, (.branch 15 [
          (1, (.force 2 10 (.fork 14 4 24))),
          (2, (.force 1 5 (.force 3 18 (.fork 11 7 13)))),
          (3, (.force 1 5 (.fork 2 7 10))),
          (4, (.force 1 5 (.fork 2 7 10))),
          (5, (.force 2 10 (.fork 7 1 11))),
          (7, (.force 1 5 (.force 2 10 (.fork 14 4 24)))),
          (8, (.force 2 10 (.fork 1 5 7))),
          (9, (.force 1 5 (.fork 2 7 10))),
          (10, (.force 1 5 (.fork 7 2 11))),
          (11, (.force 1 5 (.fork 2 7 10))),
          (13, (.force 1 5 (.fork 2 7 10))),
          (14, (.force 1 5 (.fork 2 7 10))),
          (18, (.force 1 5 (.fork 2 7 10))),
          (19, (.force 1 5 (.fork 2 7 10))),
          (23, (.force 2 10 (.fork 1 5 7))),
          (24, (.force 1 5 (.fork 2 7 10)))
        ])),
        (23, (.fork 10 2 20)),
        (24, (.fork 10 2 20))
      ])),
      (22, .saved),
      (23, (.force 1 5 (.fork 2 7 10))),
      (24, (.force 1 5 (.fork 2 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21579 : CertifiedPosition :=
  certify [] 4161 4587520
    (.branch 23 [
      (1, (.force 2 10 (.force 4 14 (.force 7 11 (.fork 8 3 13))))),
      (2, (.force 5 1 (.fork 11 7 10))),
      (3, (.force 1 5 (.fork 2 7 10))),
      (4, (.force 1 5 (.fork 2 7 10))),
      (5, (.force 2 10 (.fork 7 1 11))),
      (7, (.force 2 10 (.force 4 14 (.force 5 1 (.fork 20 8 24))))),
      (8, (.force 1 5 (.fork 2 7 10))),
      (9, (.force 1 5 (.fork 2 7 10))),
      (10, (.force 1 5 (.fork 7 2 11))),
      (11, (.force 1 5 (.fork 2 7 10))),
      (13, (.force 1 5 (.fork 2 7 10))),
      (14, (.force 1 5 (.fork 2 7 10))),
      (15, (.force 1 5 (.fork 7 2 11))),
      (16, (.branch 21 [
        (1, (.fork 11 7 13)),
        (2, (.fork 11 7 13)),
        (3, (.fork 11 7 13)),
        (4, (.fork 11 7 13)),
        (5, (.fork 11 7 13)),
        (7, (.force 2 10 (.force 4 14 (.fork 24 9 20)))),
        (8, (.fork 11 7 13)),
        (9, (.fork 11 7 13)),
        (10, (.fork 11 7 13)),
        (11, (.force 1 5 (.fork 2 7 10))),
        (13, (.force 1 5 (.fork 2 7 10))),
        (14, (.fork 11 7 13)),
        (15, (.fork 11 7 13)),
        (19, (.fork 11 7 13)),
        (20, (.fork 11 7 13)),
        (24, (.fork 11 7 13))
      ])),
      (19, (.force 1 5 (.fork 2 7 10))),
      (20, (.force 1 5 (.fork 2 7 10))),
      (21, (.branch 16 [
        (1, (.force 2 10 (.force 4 14 (.force 7 11 (.fork 8 3 13))))),
        (2, (.force 5 1 (.fork 11 7 10))),
        (3, (.force 1 5 (.fork 2 7 10))),
        (4, (.force 1 5 (.fork 2 7 10))),
        (5, (.force 2 10 (.fork 7 1 11))),
        (7, (.force 2 10 (.force 4 14 (.fork 1 5 19)))),
        (8, (.force 1 5 (.fork 2 7 10))),
        (9, (.force 1 5 (.fork 2 7 10))),
        (10, (.force 1 5 (.fork 7 2 11))),
        (11, (.force 1 5 (.fork 2 7 10))),
        (13, (.force 1 5 (.fork 2 7 10))),
        (14, (.force 1 5 (.fork 2 7 10))),
        (15, (.force 1 5 (.fork 7 2 11))),
        (19, (.force 1 5 (.fork 2 7 10))),
        (20, (.force 1 5 (.fork 2 7 10))),
        (24, (.force 1 5 (.fork 2 7 10)))
      ])),
      (24, (.force 1 5 (.fork 2 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos21642 : CertifiedPosition :=
  certify [gamePos21579] 4097 393216
    (.branch 6 [
      (1, (.force 2 10 (.force 4 14 (.force 7 11 (.fork 8 3 13))))),
      (2, (.force 5 1 (.fork 11 7 10))),
      (3, (.force 1 5 (.fork 2 7 10))),
      (4, (.force 1 5 (.fork 2 7 10))),
      (5, (.force 2 10 (.fork 7 1 11))),
      (7, (.force 5 1 (.fork 10 2 11))),
      (8, (.force 1 5 (.fork 2 7 10))),
      (9, (.force 1 5 (.fork 2 7 10))),
      (10, (.force 1 5 (.fork 7 2 11))),
      (11, (.force 1 5 (.fork 2 7 10))),
      (13, (.force 1 5 (.fork 2 7 10))),
      (14, (.force 1 5 (.fork 2 7 10))),
      (15, (.force 1 5 (.fork 7 2 11))),
      (16, (.force 1 5 (.fork 2 7 10))),
      (19, (.force 1 5 (.fork 2 7 10))),
      (20, (.force 1 5 (.fork 2 7 10))),
      (21, (.force 1 5 (.fork 2 7 10))),
      (22, .saved),
      (23, (.branch 22 [
        (1, (.fork 10 2 20)),
        (2, (.force 1 5 (.force 7 11 (.force 13 8 (.force 20 10 (.fork 24 4 14)))))),
        (3, (.fork 10 2 20)),
        (4, (.fork 10 2 20)),
        (5, (.fork 10 2 20)),
        (7, (.fork 10 2 20)),
        (8, (.fork 10 2 20)),
        (9, (.fork 10 2 20)),
        (10, (.force 1 5 (.fork 7 2 11))),
        (11, (.fork 10 2 20)),
        (13, (.fork 10 2 20)),
        (14, (.fork 10 2 20)),
        (15, (.fork 10 2 20)),
        (16, (.fork 10 2 20)),
        (19, (.force 24 14 (.branch 13 [
          (1, (.fork 7 8 11)),
          (2, (.fork 7 8 11)),
          (3, (.fork 7 8 11)),
          (4, (.fork 7 8 11)),
          (5, (.fork 7 8 11)),
          (7, (.force 9 21 (.fork 10 2 20))),
          (8, (.fork 10 2 20)),
          (9, (.fork 7 8 11)),
          (10, (.fork 7 8 11)),
          (11, (.fork 10 2 20)),
          (15, (.fork 7 8 11)),
          (16, (.fork 7 8 11)),
          (20, (.fork 7 8 11)),
          (21, (.fork 7 8 11))
        ]))),
        (20, (.force 2 10 (.fork 1 5 7))),
        (21, (.fork 10 2 20)),
        (24, (.branch 19 [
          (1, (.fork 10 2 20)),
          (2, (.force 5 1 (.fork 10 11 20))),
          (3, (.fork 10 2 20)),
          (4, (.fork 10 2 20)),
          (5, (.fork 10 2 20)),
          (7, (.fork 10 2 20)),
          (8, (.fork 10 2 20)),
          (9, (.fork 10 2 20)),
          (10, (.force 1 5 (.fork 7 2 11))),
          (11, (.fork 10 2 20)),
          (13, (.fork 10 2 20)),
          (14, (.fork 10 2 20)),
          (15, (.fork 10 2 20)),
          (16, (.fork 10 2 20)),
          (20, (.force 2 10 (.fork 1 5 7))),
          (21, (.fork 10 2 20))
        ]))
      ])),
      (24, (.force 1 5 (.fork 2 7 10)))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos22052 : CertifiedPosition :=
  certify [] 2363397 4424704
    (.branch 11 [
      (1, (.force 4 14 (.force 7 6 (.fork 8 3 13)))),
      (3, (.force 4 14 (.force 6 7 (.force 5 1 (.fork 24 9 20))))),
      (4, (.force 7 6 (.fork 8 3 13))),
      (5, (.force 7 6 (.fork 8 3 13))),
      (6, (.force 4 14 (.force 13 23 (.force 3 1 (.fork 8 7 9))))),
      (7, (.branch 5 [
        (1, (.force 4 14 (.force 20 24 (.fork 23 8 13)))),
        (3, (.force 1 6 (.force 4 14 (.force 20 24 (.fork 23 8 13))))),
        (4, (.force 1 6 (.fork 13 3 23))),
        (6, (.force 4 14 (.force 20 24 (.fork 23 8 13)))),
        (8, (.force 1 6 (.fork 13 3 23))),
        (9, (.branch 19 [
          (1, (.fork 13 14 23)),
          (3, (.fork 13 14 23)),
          (4, (.fork 13 14 23)),
          (6, (.fork 13 14 23)),
          (8, (.fork 13 14 23)),
          (13, (.force 1 6 (.force 24 23 (.fork 4 14 20)))),
          (14, (.fork 23 13 24)),
          (20, (.fork 13 14 23)),
          (23, (.fork 14 4 13)),
          (24, (.fork 13 14 23))
        ])),
        (13, (.force 4 14 (.force 6 1 (.fork 24 9 20)))),
        (14, (.force 1 6 (.fork 13 3 23))),
        (19, (.branch 9 [
          (1, (.force 4 14 (.fork 24 6 20))),
          (3, (.fork 6 1 24)),
          (4, (.force 1 6 (.fork 13 3 23))),
          (6, (.force 4 14 (.force 3 8 (.fork 13 1 23)))),
          (8, (.fork 6 1 24)),
          (13, (.fork 6 1 24)),
          (14, (.fork 6 1 24)),
          (20, (.fork 6 1 24)),
          (23, (.fork 6 1 24)),
          (24, (.force 1 6 (.fork 13 3 23)))
        ])),
        (20, (.force 1 6 (.fork 13 3 23))),
        (23, (.force 1 6 (.force 13 3 (.fork 14 4 19)))),
        (24, (.force 1 6 (.fork 13 3 23)))
      ])),
      (8, (.force 4 14 (.force 6 7 (.force 5 1 (.fork 24 9 20))))),
      (9, (.force 4 14 (.force 7 6 (.fork 8 3 13)))),
      (13, (.force 4 14 (.force 6 7 (.force 5 1 (.fork 24 9 20))))),
      (14, (.force 6 7 (.force 5 1 (.force 23 13 (.fork 24 9 19))))),
      (19, (.force 4 14 (.force 7 6 (.fork 8 3 13)))),
      (20, (.force 4 14 (.force 6 7 (.force 5 1 (.force 23 13 (.fork 24 9 19)))))),
      (23, (.force 4 14 (.force 6 7 (.force 5 1 (.fork 24 9 20))))),
      (24, (.force 4 14 (.force 7 6 (.fork 8 3 13))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos22092 : CertifiedPosition :=
  certify [gamePos22052] 266245 4391936
    (.branch 21 [
      (1, (.force 4 14 (.force 15 3 (.force 24 20 (.force 23 19 (.force 11 13 (.fork 6 7 9))))))),
      (3, (.force 4 14 (.force 24 20 (.force 6 9 (.fork 1 5 7))))),
      (4, (.branch 19 [
        (1, (.force 13 14 (.fork 23 11 24))),
        (3, (.force 13 14 (.fork 23 11 24))),
        (5, (.force 13 14 (.fork 23 11 24))),
        (6, (.force 13 14 (.fork 23 11 24))),
        (7, (.force 13 14 (.fork 23 11 24))),
        (8, (.force 13 14 (.fork 23 11 24))),
        (9, (.force 13 14 (.fork 23 11 24))),
        (11, (.force 15 3 (.force 13 14 (.branch 6 [
          (1, (.fork 24 9 23)),
          (5, (.fork 7 1 8)),
          (7, (.fork 24 9 23)),
          (8, (.force 9 24 (.fork 1 5 7))),
          (9, (.force 8 7 (.force 5 1 (.fork 23 20 24)))),
          (20, (.fork 1 5 7)),
          (23, (.fork 1 5 7)),
          (24, (.fork 1 5 7))
        ])))),
        (13, (.force 24 23 (.force 6 9 (.fork 1 5 7)))),
        (14, (.force 23 24 (.force 3 15 (.force 11 13 (.fork 7 6 8))))),
        (15, (.branch 11 [
          (1, (.fork 13 14 23)),
          (3, (.fork 13 14 23)),
          (5, (.force 7 6 (.fork 13 8 14))),
          (6, (.fork 13 14 23)),
          (7, (.branch 5 [
            (1, (.fork 13 14 23)),
            (3, (.fork 13 14 23)),
            (6, (.fork 13 14 23)),
            (8, (.fork 13 14 23)),
            (9, (.fork 13 14 23)),
            (13, (.force 6 1 (.fork 24 9 23))),
            (14, (.fork 23 13 24)),
            (20, (.fork 13 14 23)),
            (23, (.force 1 6 (.fork 13 3 14))),
            (24, (.fork 13 14 23))
          ])),
          (8, (.fork 13 14 23)),
          (9, (.fork 13 14 23)),
          (13, (.force 6 7 (.force 5 1 (.fork 24 9 23)))),
          (14, (.fork 23 13 24)),
          (20, (.fork 13 14 23)),
          (23, (.force 7 6 (.fork 8 3 13))),
          (24, (.fork 13 14 23))
        ])),
        (20, (.force 13 14 (.fork 23 11 24))),
        (23, (.force 13 14 (.force 3 15 (.force 11 1 (.fork 7 6 8))))),
        (24, (.force 13 14 (.force 3 15 (.fork 11 1 23))))
      ])),
      (5, (.force 4 14 (.force 15 3 (.force 24 20 (.force 6 9 (.fork 7 1 11)))))),
      (6, (.force 4 14 (.force 24 20 (.force 23 19 (.force 3 15 (.force 11 13 (.fork 8 7 9))))))),
      (7, (.force 4 14 (.force 24 20 (.force 9 6 (.fork 3 8 15))))),
      (8, (.force 4 14 (.branch 13 [
        (1, (.force 11 23 (.force 6 7 (.fork 24 9 20)))),
        (3, (.force 11 23 (.force 6 7 (.fork 24 9 20)))),
        (5, (.force 11 23 (.force 20 24 (.fork 3 1 15)))),
        (6, (.force 3 15 (.fork 11 1 23))),
        (7, (.force 11 23 (.fork 3 1 15))),
        (9, (.force 3 15 (.fork 11 1 23))),
        (11, (.force 15 3 (.force 24 20 (.force 6 9 (.fork 1 5 7))))),
        (15, (.force 11 23 (.force 1 3 (.fork 6 5 7)))),
        (19, (.force 3 15 (.fork 11 1 23))),
        (20, (.force 3 15 (.fork 11 1 23))),
        (23, (.force 20 24 (.branch 1 [
          (3, (.fork 6 5 7)),
          (5, (.fork 3 11 15)),
          (6, (.fork 3 11 15)),
          (7, (.fork 3 11 15)),
          (9, (.fork 3 11 15)),
          (11, (.force 15 3 (.fork 6 5 7))),
          (15, (.force 11 3 (.fork 6 5 7))),
          (19, (.fork 3 11 15))
        ]))),
        (24, (.force 3 15 (.fork 11 1 23)))
      ]))),
      (9, (.force 15 3 (.branch 13 [
        (1, (.fork 14 4 19)),
        (4, (.force 8 7 (.force 19 14 (.fork 23 11 24)))),
        (5, (.fork 14 4 19)),
        (6, (.fork 14 4 19)),
        (7, (.force 19 14 (.fork 23 11 24))),
        (8, (.force 4 14 (.force 23 11 (.fork 24 19 20)))),
        (11, (.fork 14 4 19)),
        (14, (.force 11 23 (.fork 7 6 8))),
        (19, (.force 7 8 (.force 4 14 (.fork 6 1 11)))),
        (20, (.fork 14 4 19)),
        (23, (.fork 14 4 19)),
        (24, (.fork 14 4 19))
      ]))),
      (11, (.force 15 3 (.force 4 14 (.force 24 20 (.force 6 9 (.fork 1 5 7)))))),
      (13, (.force 4 14 (.force 24 20 (.force 9 6 (.fork 3 8 15))))),
      (14, (.branch 11 [
        (1, (.force 3 15 (.fork 7 6 8))),
        (3, (.force 6 7 (.force 5 1 (.force 23 13 (.fork 24 9 19))))),
        (4, (.force 3 15 (.fork 7 6 8))),
        (5, (.force 3 15 (.fork 7 6 8))),
        (6, (.force 3 15 (.fork 13 1 23))),
        (7, (.force 13 23 (.fork 3 1 15))),
        (8, (.force 3 15 (.fork 13 1 23))),
        (9, (.force 3 15 (.fork 7 6 8))),
        (13, (.force 3 15 (.fork 7 6 8))),
        (15, (.force 6 7 (.force 5 1 (.force 23 13 (.fork 24 9 19))))),
        (19, (.force 3 15 (.fork 7 6 8))),
        (20, (.force 3 15 (.fork 7 6 8))),
        (23, (.force 3 15 (.fork 7 6 8))),
        (24, (.force 3 15 (.fork 7 6 8)))
      ])),
      (15, .saved),
      (19, (.force 4 14 (.force 15 3 (.force 24 20 (.force 6 9 (.fork 7 1 11)))))),
      (20, (.force 14 4 (.force 19 13 (.force 24 23 (.force 6 9 (.fork 1 5 7)))))),
      (23, (.force 4 14 (.force 15 3 (.force 24 20 (.force 6 9 (.fork 1 5 7)))))),
      (24, (.force 4 14 (.branch 11 [
        (1, (.force 3 15 (.fork 7 6 8))),
        (3, (.force 7 6 (.fork 13 8 23))),
        (5, (.force 3 15 (.fork 7 6 8))),
        (6, (.force 3 15 (.fork 8 7 9))),
        (7, (.force 13 23 (.fork 3 1 15))),
        (8, (.force 3 15 (.fork 13 1 23))),
        (9, (.force 3 15 (.fork 7 6 8))),
        (13, (.force 3 15 (.fork 7 6 8))),
        (15, (.force 7 6 (.fork 8 3 13))),
        (19, (.force 3 15 (.fork 7 6 8))),
        (20, (.force 3 15 (.fork 7 6 8))),
        (23, (.force 3 15 (.fork 7 6 8)))
      ])))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos22145 : CertifiedPosition :=
  certify [gamePos22092] 4101 4326400
    (.branch 18 [
      (1, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (3, (.force 14 4 (.force 13 19 (.fork 8 7 9)))),
      (4, (.force 3 15 (.force 7 8 (.fork 6 1 11)))),
      (5, (.force 3 15 (.force 7 8 (.fork 6 1 11)))),
      (6, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (7, (.force 4 14 (.force 15 3 (.force 20 24 (.force 16 21 (.force 6 8 (.fork 1 5 19))))))),
      (8, (.force 4 14 (.force 15 3 (.force 20 24 (.force 16 21 (.force 1 19 (.fork 6 5 7))))))),
      (9, (.force 3 15 (.force 4 14 (.force 24 20 (.force 19 23 (.force 16 1 (.fork 8 6 7))))))),
      (11, (.force 4 14 (.force 15 3 (.force 20 24 (.force 16 21 (.force 1 19 (.fork 6 5 7))))))),
      (13, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (14, (.force 3 15 (.force 7 8 (.fork 6 1 11)))),
      (15, (.force 4 14 (.force 24 20 (.force 19 23 (.force 16 1 (.force 8 6 (.fork 3 7 9))))))),
      (16, .saved),
      (19, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (20, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (21, (.branch 16 [
        (1, (.force 3 15 (.fork 8 6 7))),
        (3, (.force 4 14 (.force 1 19 (.fork 6 5 7)))),
        (4, (.force 3 15 (.fork 8 6 7))),
        (5, (.force 3 15 (.force 7 8 (.fork 6 1 11)))),
        (6, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
        (7, (.force 4 14 (.force 6 8 (.fork 1 5 19)))),
        (8, (.force 3 15 (.force 4 14 (.force 1 19 (.fork 6 5 7))))),
        (9, (.force 3 15 (.fork 8 6 7))),
        (11, (.force 3 15 (.fork 8 6 7))),
        (13, (.force 3 15 (.fork 8 6 7))),
        (14, (.force 3 15 (.fork 8 6 7))),
        (15, (.force 4 14 (.force 1 19 (.fork 6 5 7)))),
        (19, (.force 3 15 (.fork 8 6 7))),
        (20, (.force 3 15 (.fork 8 6 7))),
        (23, (.force 3 15 (.fork 8 6 7))),
        (24, (.force 3 15 (.fork 8 6 7)))
      ])),
      (23, (.force 3 15 (.force 4 14 (.fork 8 7 9)))),
      (24, (.force 3 15 (.force 4 14 (.fork 8 7 9))))
    ]) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def gamePos22210 : CertifiedPosition :=
  certify [gamePos4848, gamePos8539, gamePos8621, gamePos8696, gamePos8742, gamePos14913, gamePos18137, gamePos19483, gamePos19909, gamePos20252, gamePos20417, gamePos20525, gamePos21020, gamePos21290, gamePos21477, gamePos21642, gamePos22145] 4096 131072
    (.branch 0 [
      (1, .saved),
      (2, (.branch 6 [
        (1, .saved),
        (3, (.force 5 1 (.fork 11 7 10))),
        (4, (.force 5 1 (.fork 11 7 10))),
        (5, .saved),
        (7, (.force 5 1 .saved)),
        (8, (.force 5 1 (.fork 11 7 10))),
        (9, (.force 5 1 (.fork 11 7 10))),
        (10, (.force 5 1 (.branch 8 [
          (3, (.fork 7 11 13)),
          (4, (.fork 7 11 13)),
          (7, (.force 18 16 (.force 20 23 (.force 4 24 (.fork 3 9 15))))),
          (9, (.fork 7 11 13)),
          (11, (.force 13 7 (.force 9 14 (.force 3 4 (.fork 18 15 16))))),
          (13, (.force 11 7 (.force 18 16 (.force 3 15 (.force 20 23 (.fork 4 9 24)))))),
          (14, (.fork 7 11 13)),
          (15, (.fork 7 11 13)),
          (16, (.fork 7 11 13)),
          (18, (.fork 7 11 13)),
          (19, (.fork 7 11 13)),
          (20, (.fork 7 11 13)),
          (21, (.fork 7 11 13)),
          (22, (.fork 7 11 13)),
          (23, (.fork 7 11 13)),
          (24, (.fork 7 11 13))
        ]))),
        (11, .saved),
        (13, (.force 5 1 (.fork 11 7 10))),
        (14, (.force 5 1 (.fork 11 7 10))),
        (15, (.force 5 1 (.fork 11 7 10))),
        (16, (.force 5 1 (.fork 11 7 10))),
        (18, (.force 5 1 (.fork 11 7 10))),
        (19, (.force 5 1 (.fork 11 7 10))),
        (20, (.force 5 1 (.fork 11 7 10))),
        (21, (.force 5 1 (.fork 11 7 10))),
        (22, (.force 5 1 (.fork 11 7 10))),
        (23, (.force 5 1 (.fork 11 7 10))),
        (24, (.force 5 1 (.fork 11 7 10)))
      ])),
      (3, .saved),
      (4, (.force 2 10 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (14, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ]))),
      (5, (.force 10 2 (.branch 15 [
        (1, (.force 3 18 (.force 11 16 (.force 7 6 (.force 8 13 (.force 4 9 (.fork 20 22 24))))))),
        (3, (.force 16 11 (.fork 20 21 22))),
        (4, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (6, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (7, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (8, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (9, (.force 3 18 (.force 11 16 (.force 13 1 (.fork 7 6 8))))),
        (11, (.force 18 3 (.force 20 22 (.force 4 24 (.force 16 21 (.force 19 1 (.force 13 14 (.fork 8 6 7)))))))),
        (13, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (14, (.force 3 18 (.force 11 16 (.force 13 1 (.fork 7 6 8))))),
        (16, (.force 18 3 (.force 22 20 (.force 14 24 (.force 13 19 (.fork 8 7 9)))))),
        (18, (.force 16 11 (.fork 20 21 22))),
        (19, (.force 3 18 (.force 16 11 (.fork 20 21 22)))),
        (20, (.force 3 18 (.force 11 16 (.force 13 1 (.fork 7 6 8))))),
        (21, (.force 3 18 (.force 11 16 (.force 22 20 (.force 13 1 (.fork 7 6 8)))))),
        (22, (.force 16 11 (.force 18 3 (.force 8 6 (.force 20 21 (.force 24 4 (.force 19 23 (.fork 13 7 14)))))))),
        (23, (.force 16 11 (.fork 20 21 22))),
        (24, (.force 3 18 (.force 11 16 (.force 13 1 (.fork 7 6 8)))))
      ]))),
      (6, (.branch 24 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 20 4 (.fork 22 10 14))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 10 2 (.fork 22 14 20))),
        (5, (.force 4 20 (.fork 2 10 14))),
        (7, (.force 2 10 (.fork 4 14 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (9, (.force 2 10 (.fork 4 14 20))),
        (10, (.force 4 20 (.fork 14 2 22))),
        (11, (.force 4 20 (.fork 2 10 14))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 10 2 (.fork 20 4 22))),
        (15, (.force 2 10 (.fork 4 14 20))),
        (16, (.force 2 10 (.fork 4 14 20))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (19, (.force 2 10 (.fork 4 14 20))),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (7, (.branch 24 [
        (1, (.force 2 10 (.fork 4 14 20))),
        (2, (.force 20 4 (.fork 22 10 14))),
        (3, (.force 2 10 (.fork 4 14 20))),
        (4, (.force 10 2 (.fork 22 14 20))),
        (5, .saved),
        (6, (.force 2 10 (.fork 4 14 20))),
        (8, (.force 2 10 (.fork 4 14 20))),
        (9, .saved),
        (10, (.force 4 20 (.fork 14 2 22))),
        (11, (.force 2 10 (.fork 4 14 20))),
        (13, (.force 2 10 (.fork 4 14 20))),
        (14, (.force 10 2 (.fork 20 4 22))),
        (15, .saved),
        (16, (.force 2 10 (.fork 4 14 20))),
        (18, (.force 2 10 (.fork 4 14 20))),
        (19, .saved),
        (20, (.force 2 10 (.fork 14 4 22))),
        (21, (.force 2 10 (.fork 4 14 20))),
        (22, (.force 2 10 (.fork 4 14 20))),
        (23, (.force 2 10 (.fork 4 14 20)))
      ])),
      (8, (.branch 6 [
        (1, (.force 10 2 (.fork 11 5 7))),
        (2, (.force 5 1 (.fork 11 7 10))),
        (3, (.force 1 5 (.fork 2 7 10))),
        (4, (.force 1 5 (.fork 2 7 10))),
        (5, (.force 2 10 (.fork 7 1 11))),
        (7, (.force 5 1 (.fork 10 2 11))),
        (9, (.force 1 5 (.fork 2 7 10))),
        (10, (.force 1 5 (.fork 7 2 11))),
        (11, (.force 1 5 (.fork 2 7 10))),
        (13, (.force 1 5 (.fork 2 7 10))),
        (14, (.force 1 5 (.fork 2 7 10))),
        (15, (.force 1 5 (.fork 7 2 11))),
        (16, (.force 1 5 (.fork 2 7 10))),
        (18, (.force 1 5 (.fork 2 7 10))),
        (19, (.force 1 5 (.fork 2 7 10))),
        (20, (.force 2 10 (.fork 1 5 7))),
        (21, (.force 1 5 (.fork 2 7 10))),
        (22, (.force 1 5 (.fork 2 7 10))),
        (23, (.force 2 10 (.fork 1 5 7))),
        (24, (.force 1 5 (.fork 2 7 10)))
      ])),
      (9, (.force 2 10 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (4, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (14, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ]))),
      (10, .saved),
      (11, (.branch 4 [
        (1, (.fork 2 10 14)),
        (2, .saved),
        (3, (.fork 2 10 14)),
        (5, (.fork 2 10 14)),
        (6, (.fork 2 10 14)),
        (7, (.fork 2 10 14)),
        (8, (.fork 2 10 14)),
        (9, (.fork 2 10 14)),
        (10, (.force 14 2 (.fork 24 20 22))),
        (13, (.fork 2 10 14)),
        (14, (.force 10 2 (.fork 20 22 24))),
        (15, (.fork 2 10 14)),
        (16, (.fork 2 10 14)),
        (18, (.fork 2 10 14)),
        (19, (.fork 2 10 14)),
        (20, (.fork 2 10 14)),
        (21, (.fork 2 10 14)),
        (22, (.fork 2 10 14)),
        (23, (.fork 2 10 14)),
        (24, (.fork 2 10 14))
      ])),
      (13, .saved),
      (14, (.force 2 10 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (4, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ]))),
      (15, .saved),
      (16, .saved),
      (18, .saved),
      (19, (.force 2 10 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (4, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (14, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ]))),
      (20, (.force 2 10 (.force 4 14 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ])))),
      (21, (.force 2 10 (.force 14 4 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.force 22 24 (.fork 6 1 11))),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (22, (.branch 16 [
          (1, (.fork 8 3 13)),
          (3, (.fork 6 1 11)),
          (5, (.fork 6 1 11)),
          (6, (.fork 8 3 13)),
          (8, (.fork 6 1 11)),
          (9, (.fork 6 1 11)),
          (11, (.fork 8 3 13)),
          (13, (.fork 6 1 11)),
          (15, (.fork 6 1 11)),
          (18, (.branch 23 [
            (1, (.fork 8 3 13)),
            (3, (.fork 6 1 11)),
            (5, (.fork 6 1 11)),
            (6, (.fork 8 3 13)),
            (8, (.fork 6 1 11)),
            (9, (.fork 6 1 11)),
            (11, (.fork 8 3 13)),
            (13, (.fork 6 1 11)),
            (15, (.fork 6 1 11)),
            (19, (.fork 6 1 11)),
            (20, (.fork 6 1 11)),
            (24, (.fork 6 1 11))
          ])),
          (19, (.fork 6 1 11)),
          (20, (.fork 6 1 11)),
          (23, (.branch 18 [
            (1, (.fork 8 3 6)),
            (3, (.fork 6 1 8)),
            (5, (.fork 6 1 8)),
            (6, (.fork 3 8 15)),
            (8, (.fork 6 1 11)),
            (9, (.fork 6 1 8)),
            (11, (.fork 13 8 19)),
            (13, (.force 11 6 (.fork 3 8 15))),
            (15, (.fork 6 1 8)),
            (19, (.fork 6 1 8)),
            (20, (.fork 6 1 8)),
            (24, (.fork 6 1 8))
          ])),
          (24, (.fork 6 1 11))
        ])),
        (23, (.fork 6 1 11)),
        (24, (.fork 6 1 11))
      ])))),
      (22, (.force 2 10 .saved)),
      (23, (.force 2 10 (.force 14 4 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.force 22 24 (.branch 19 [
          (1, (.fork 8 3 13)),
          (3, (.fork 6 1 11)),
          (5, (.fork 6 1 11)),
          (6, (.fork 8 3 13)),
          (8, (.fork 6 1 11)),
          (9, (.fork 6 1 11)),
          (11, (.fork 8 3 13)),
          (13, (.fork 6 1 11)),
          (15, (.fork 6 1 11)),
          (16, (.fork 6 1 11)),
          (20, (.fork 6 1 11)),
          (21, (.fork 6 1 11))
        ]))),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.branch 18 [
          (1, (.fork 3 8 15)),
          (3, (.fork 6 1 11)),
          (5, (.fork 3 8 15)),
          (6, (.fork 3 8 15)),
          (8, (.fork 6 1 11)),
          (9, (.fork 3 8 15)),
          (11, (.fork 3 8 15)),
          (13, (.fork 3 8 15)),
          (15, (.fork 6 1 11)),
          (16, (.branch 21 [
            (1, (.force 19 13 (.fork 3 8 15))),
            (3, (.fork 6 1 11)),
            (5, (.fork 3 8 15)),
            (6, (.fork 3 8 15)),
            (8, (.fork 6 1 11)),
            (9, (.fork 3 8 15)),
            (11, (.force 15 3 (.fork 13 8 19))),
            (13, (.fork 3 8 15)),
            (15, (.force 11 6 (.fork 8 3 13))),
            (19, (.force 1 6 (.fork 3 8 15))),
            (20, (.fork 3 8 15)),
            (24, (.fork 3 8 15))
          ])),
          (19, (.fork 3 8 15)),
          (20, (.fork 3 8 15)),
          (21, (.branch 16 [
            (1, (.fork 8 3 6)),
            (3, (.fork 6 1 8)),
            (5, (.fork 6 1 8)),
            (6, (.fork 3 8 15)),
            (8, (.fork 6 1 11)),
            (9, (.fork 6 1 8)),
            (11, (.fork 13 8 19)),
            (13, (.force 11 6 (.fork 3 8 15))),
            (15, (.fork 6 1 8)),
            (19, (.fork 6 1 8)),
            (20, (.fork 6 1 8)),
            (24, (.fork 6 1 8))
          ])),
          (24, (.fork 3 8 15))
        ])),
        (24, (.fork 6 1 11))
      ])))),
      (24, (.force 2 10 (.force 4 14 (.branch 7 [
        (1, (.fork 8 3 13)),
        (3, (.fork 6 1 11)),
        (5, (.fork 6 1 11)),
        (6, (.fork 8 3 13)),
        (8, (.fork 6 1 11)),
        (9, (.fork 6 1 11)),
        (11, (.fork 8 3 13)),
        (13, (.fork 6 1 11)),
        (15, (.fork 6 1 11)),
        (16, (.fork 6 1 11)),
        (18, (.fork 6 1 11)),
        (19, (.fork 6 1 11)),
        (20, (.fork 6 1 11)),
        (21, (.fork 6 1 11)),
        (22, (.fork 6 1 11)),
        (23, (.fork 6 1 11))
      ]))))
    ]) (by decide +kernel)

theorem seedWin17 : Winning 4096 131072 := gamePos22210.wins

end SquareAchievementPort

namespace SquareAchievementPort
open OMA.S_opg_a_game_on_an_n_x_n_grid

theorem singleton_square_free (c : Cell 5) : ¬ HasSquare {c} := by
  rintro ⟨i,j,k,l,_,hkl,_,h00,h01,_⟩
  have he : (i,k) = (i,l) := (Finset.mem_singleton.mp h00).trans (Finset.mem_singleton.mp h01).symm
  exact hkl.ne (congrArg Prod.snd he)

theorem region_zero : region 0 = ∅ := by decide +kernel

theorem region_pow {s : ℕ} (h : s < 25) : region (2^s) = {vertex s} := by
  have hm := region_mark (a := 0) h
  simpa [mark,region_zero] using hm

theorem representative_wins (s : Fin 25) (hs : s ∈ representatives) :
    FirstForcesWin 5 true {vertex 12} {vertex s.val} := by
  have h : Winning (2^12) (2^s.val) := by
    simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact seedWin0
    · exact seedWin5
    · exact seedWin10
    · exact seedWin18
    · exact seedWin17
  rw [Winning,region_pow (by decide : 12 < 25),region_pow s.isLt] at h
  exact from_reid h _ _ rfl rfl (singleton_square_free _) (singleton_square_free _)

theorem five_wins : FirstForcesWin 5 true ∅ ∅ := by
  apply FirstForcesWin.firstMove (cell := vertex 12) (empty_square_free _) (empty_square_free _) (by simp [Unoccupied])
  simp only [Finset.insert_empty]
  apply FirstForcesWin.secondMove (singleton_square_free _) (empty_square_free _)
  · exact ⟨vertex 0,by unfold Unoccupied; decide +kernel⟩
  · intro c hc
    have hne : c ≠ vertex 12 := by simpa [Unoccupied] using hc
    obtain ⟨s,hs,d,rfl⟩ := covers_replies c hne
    simpa only [Finset.map_singleton,Equiv.toEmbedding_apply,fixes_center,Finset.insert_empty] using
      move_strategy d (representative_wins s hs)

theorem minimum_board : IsLeast {n : ℕ | 0 < n ∧ FirstForcesWin n true ∅ ∅} 5 := by
  refine ⟨⟨by decide,five_wins⟩,?_⟩
  intro n hn
  exact le_of_not_gt (fun h => compact_lower n h hn.2)

end SquareAchievementPort

theorem OMA.solution : type_of% @OMA.S_opg_a_game_on_an_n_x_n_grid.main :=
  SquareAchievementPort.minimum_board
