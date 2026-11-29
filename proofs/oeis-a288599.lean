import OMAStatements.S_oeis_a288599
import Mathlib

-- From word 1 on, every word is the prefix [false] followed by blocks T F^k (k in [0, 1, 3, 4]), and the
-- rewriting acts on the blocks as a substitution: TF^0 -> TF^0; TF^1 -> TF^3; TF^3 -> TF^4 TF^1 TF^0; TF^4 -> TF^4 TF^1 TF^1.
inductive Blk_oeis_a288599 where
  | k0 : Blk_oeis_a288599
  | k1 : Blk_oeis_a288599
  | k3 : Blk_oeis_a288599
  | k4 : Blk_oeis_a288599

def ab : List Blk_oeis_a288599 → List Bool
  | [] => []
  | Blk_oeis_a288599.k0 :: r => true :: ab r
  | Blk_oeis_a288599.k1 :: r => true :: false :: ab r
  | Blk_oeis_a288599.k3 :: r => true :: false :: false :: false :: ab r
  | Blk_oeis_a288599.k4 :: r => true :: false :: false :: false :: false :: ab r

def am : Blk_oeis_a288599 → List Blk_oeis_a288599
  | Blk_oeis_a288599.k0 => [Blk_oeis_a288599.k0]
  | Blk_oeis_a288599.k1 => [Blk_oeis_a288599.k3]
  | Blk_oeis_a288599.k3 => [Blk_oeis_a288599.k4, Blk_oeis_a288599.k1, Blk_oeis_a288599.k0]
  | Blk_oeis_a288599.k4 => [Blk_oeis_a288599.k4, Blk_oeis_a288599.k1, Blk_oeis_a288599.k1]

theorem av : OMA.S_oeis_a288599.rewrite [] = [] := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem aw (x : Bool) : OMA.S_oeis_a288599.rewrite [x] = [x] := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem ao (w : List Bool) : OMA.S_oeis_a288599.rewrite (false :: false :: w) = [false, true, false, true] ++ OMA.S_oeis_a288599.rewrite w := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem aq (w : List Bool) : OMA.S_oeis_a288599.rewrite (true :: false :: w) = [true, false, false, false] ++ OMA.S_oeis_a288599.rewrite w := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem ap (w : List Bool) : OMA.S_oeis_a288599.rewrite (false :: true :: w) = false :: OMA.S_oeis_a288599.rewrite (true :: w) := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem ar (w : List Bool) : OMA.S_oeis_a288599.rewrite (true :: true :: w) = true :: OMA.S_oeis_a288599.rewrite (true :: w) := by
  first | rw [OMA.S_oeis_a288599.rewrite] | simp [OMA.S_oeis_a288599.rewrite]

theorem ag (y : Blk_oeis_a288599) (s : List Blk_oeis_a288599) : ∃ w, ab (y :: s) = true :: w := by
  cases y <;> exact ⟨_, rfl⟩

-- Rewriting a concatenation of blocks applies the substitution block by block.
theorem au (bs : List Blk_oeis_a288599) :
    OMA.S_oeis_a288599.rewrite (ab bs) = ab (bs.flatMap am) := by
  induction bs with
  | nil => exact av
  | cons x r ih =>
    cases x with
    | k0 =>
      cases r with
      | nil =>
        show OMA.S_oeis_a288599.rewrite [true] = [true]
        rw [aw]
        all_goals rfl
      | cons y r' =>
        obtain ⟨w, hw⟩ := ag y r'
        have e1 : ab (Blk_oeis_a288599.k0 :: y :: r') = true :: true :: w := by
          show true :: ab (y :: r') = _
          rw [hw]
        have e2 : (Blk_oeis_a288599.k0 :: y :: r').flatMap am = Blk_oeis_a288599.k0 :: (y :: r').flatMap am := rfl
        rw [e1, ar, ← hw, ih, e2]
        all_goals rfl
    | k1 =>
      have e1 : ab (Blk_oeis_a288599.k1 :: r) = true :: false :: ab r := rfl
      have e2 : (Blk_oeis_a288599.k1 :: r).flatMap am = Blk_oeis_a288599.k3 :: r.flatMap am := rfl
      rw [e1, aq, ih, e2]
      all_goals rfl
    | k3 =>
      have e1 : ab (Blk_oeis_a288599.k3 :: r) = true :: false :: false :: false :: ab r := rfl
      have e2 : (Blk_oeis_a288599.k3 :: r).flatMap am = Blk_oeis_a288599.k4 :: Blk_oeis_a288599.k1 :: Blk_oeis_a288599.k0 :: r.flatMap am := rfl
      rw [e1, aq, ao, ih, e2]
      all_goals rfl
    | k4 =>
      cases r with
      | nil =>
        show OMA.S_oeis_a288599.rewrite [true, false, false, false, false] = [true, false, false, false, false, true, false, true, false]
        rw [aq, ao, aw]
        all_goals rfl
      | cons y r' =>
        obtain ⟨w, hw⟩ := ag y r'
        have e1 : ab (Blk_oeis_a288599.k4 :: y :: r') = true :: false :: false :: false :: false :: true :: w := by
          show true :: false :: false :: false :: false :: ab (y :: r') = _
          rw [hw]
        have e2 : (Blk_oeis_a288599.k4 :: y :: r').flatMap am = Blk_oeis_a288599.k4 :: Blk_oeis_a288599.k1 :: Blk_oeis_a288599.k1 :: (y :: r').flatMap am := rfl
        rw [e1, aq, ao, ap, ← hw, ih, e2]
        all_goals rfl

theorem an (bs : List Blk_oeis_a288599) :
    OMA.S_oeis_a288599.rewrite (false :: ab bs) = false :: ab (bs.flatMap am) := by
  cases bs with
  | nil =>
    show OMA.S_oeis_a288599.rewrite [false] = [false]
    rw [aw]
    all_goals rfl
  | cons y s =>
    obtain ⟨w, hw⟩ := ag y s
    rw [hw, ap, ← hw, au]
    all_goals rfl

-- Number of blocks of each kind.
def ac : List Blk_oeis_a288599 → ℕ
  | [] => 0
  | Blk_oeis_a288599.k0 :: r => 1 + ac r
  | Blk_oeis_a288599.k1 :: r => ac r
  | Blk_oeis_a288599.k3 :: r => ac r
  | Blk_oeis_a288599.k4 :: r => ac r

def ad : List Blk_oeis_a288599 → ℕ
  | [] => 0
  | Blk_oeis_a288599.k0 :: r => ad r
  | Blk_oeis_a288599.k1 :: r => 1 + ad r
  | Blk_oeis_a288599.k3 :: r => ad r
  | Blk_oeis_a288599.k4 :: r => ad r

def ae : List Blk_oeis_a288599 → ℕ
  | [] => 0
  | Blk_oeis_a288599.k0 :: r => ae r
  | Blk_oeis_a288599.k1 :: r => ae r
  | Blk_oeis_a288599.k3 :: r => 1 + ae r
  | Blk_oeis_a288599.k4 :: r => ae r

def af : List Blk_oeis_a288599 → ℕ
  | [] => 0
  | Blk_oeis_a288599.k0 :: r => af r
  | Blk_oeis_a288599.k1 :: r => af r
  | Blk_oeis_a288599.k3 :: r => af r
  | Blk_oeis_a288599.k4 :: r => 1 + af r

theorem al (bs : List Blk_oeis_a288599) :
    (ab bs).length = 1 * ac bs + 2 * ad bs + 4 * ae bs + 5 * af bs := by
  induction bs with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | k0 =>
      show (ab r).length + 1 = 1 * (1 + ac r) + 2 * (ad r) + 4 * (ae r) + 5 * (af r)
      omega
    | k1 =>
      show (ab r).length + 1 + 1 = 1 * (ac r) + 2 * (1 + ad r) + 4 * (ae r) + 5 * (af r)
      omega
    | k3 =>
      show (ab r).length + 1 + 1 + 1 + 1 = 1 * (ac r) + 2 * (ad r) + 4 * (1 + ae r) + 5 * (af r)
      omega
    | k4 =>
      show (ab r).length + 1 + 1 + 1 + 1 + 1 = 1 * (ac r) + 2 * (ad r) + 4 * (ae r) + 5 * (1 + af r)
      omega

theorem ah (bs : List Blk_oeis_a288599) :
    ac (bs.flatMap am) = 1 * ac bs + 1 * ae bs ∧
    ad (bs.flatMap am) = 1 * ae bs + 2 * af bs ∧
    ae (bs.flatMap am) = 1 * ad bs ∧
    af (bs.flatMap am) = 1 * ae bs + 1 * af bs := by
  induction bs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x r ih =>
    obtain ⟨h0, h1, h3, h4⟩ := ih
    cases x with
    | k0 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 1 + ac (r.flatMap am) = 1 * (1 + ac r) + 1 * (ae r)
        omega
      · show ad (r.flatMap am) = 1 * (ae r) + 2 * (af r)
        omega
      · show ae (r.flatMap am) = 1 * (ad r)
        omega
      · show af (r.flatMap am) = 1 * (ae r) + 1 * (af r)
        omega
    | k1 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ac (r.flatMap am) = 1 * (ac r) + 1 * (ae r)
        omega
      · show ad (r.flatMap am) = 1 * (ae r) + 2 * (af r)
        omega
      · show 1 + ae (r.flatMap am) = 1 * (1 + ad r)
        omega
      · show af (r.flatMap am) = 1 * (ae r) + 1 * (af r)
        omega
    | k3 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 1 + ac (r.flatMap am) = 1 * (ac r) + 1 * (1 + ae r)
        omega
      · show 1 + ad (r.flatMap am) = 1 * (1 + ae r) + 2 * (af r)
        omega
      · show ae (r.flatMap am) = 1 * (ad r)
        omega
      · show 1 + af (r.flatMap am) = 1 * (1 + ae r) + 1 * (af r)
        omega
    | k4 =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ac (r.flatMap am) = 1 * (ac r) + 1 * (ae r)
        omega
      · show 1 + (1 + ad (r.flatMap am)) = 1 * (ae r) + 2 * (1 + af r)
        omega
      · show ae (r.flatMap am) = 1 * (ad r)
        omega
      · show 1 + af (r.flatMap am) = 1 * (ae r) + 1 * (1 + af r)
        omega

def aa : ℕ → List Blk_oeis_a288599
  | 0 => [Blk_oeis_a288599.k1, Blk_oeis_a288599.k0]
  | n + 1 => (aa n).flatMap am

theorem aj (n : ℕ) :
    OMA.S_oeis_a288599.word (n + 1) = false :: ab (aa n) := by
  induction n with
  | zero =>
    show OMA.S_oeis_a288599.rewrite [false, false] = [false, true, false, true]
    rw [ao, av]
    all_goals rfl
  | succ n ih =>
    show OMA.S_oeis_a288599.rewrite (OMA.S_oeis_a288599.word (n + 1)) = _
    rw [ih, an]
    all_goals rfl

theorem ai (n : ℕ) :
    (OMA.S_oeis_a288599.word (n + 1)).length = 1 + (1 * ac (aa n) + 2 * ad (aa n) + 4 * ae (aa n) + 5 * af (aa n)) := by
  rw [aj]
  simp only [List.length_cons]
  rw [al]
  omega

theorem ak (n : ℕ) :
    ac (aa (n + 1)) = 0 + (1 * ac (aa n) + 1 * ae (aa n)) ∧
    ad (aa (n + 1)) = 0 + (1 * ae (aa n) + 2 * af (aa n)) ∧
    ae (aa (n + 1)) = 0 + (1 * ad (aa n)) ∧
    af (aa (n + 1)) = 0 + (1 * ae (aa n) + 1 * af (aa n)) := by
  obtain ⟨h0, h1, h3, h4⟩ := ah (aa n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ac ((aa n).flatMap am) = _
    omega
  · show ad ((aa n).flatMap am) = _
    omega
  · show ae ((aa n).flatMap am) = _
    omega
  · show af ((aa n).flatMap am) = _
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288599.main := by
  have c0_0 : ac (aa 0) = 1 := rfl
  have c0_1 : ad (aa 0) = 1 := rfl
  have c0_3 : ae (aa 0) = 0 := rfl
  have c0_4 : af (aa 0) = 0 := rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ =>
      have rv : OMA.S_oeis_a288599.reference 1 = 4 := rfl
      rw [ai 0, rv]
      omega
    | 2, _ =>
      have rv : OMA.S_oeis_a288599.reference 2 = 6 := rfl
      have a0_0 : ac (aa 1) = 0 + (1 * ac (aa 0) + 1 * ae (aa 0)) := (ak 0).1
      have a0_1 : ad (aa 1) = 0 + (1 * ae (aa 0) + 2 * af (aa 0)) := (ak 0).2.1
      have a0_3 : ae (aa 1) = 0 + (1 * ad (aa 0)) := (ak 0).2.2.1
      have a0_4 : af (aa 1) = 0 + (1 * ae (aa 0) + 1 * af (aa 0)) := (ak 0).2.2.2
      rw [ai 1, rv]
      omega
    | 3, _ =>
      have rv : OMA.S_oeis_a288599.reference 3 = 10 := rfl
      have a0_0 : ac (aa 1) = 0 + (1 * ac (aa 0) + 1 * ae (aa 0)) := (ak 0).1
      have a0_1 : ad (aa 1) = 0 + (1 * ae (aa 0) + 2 * af (aa 0)) := (ak 0).2.1
      have a0_3 : ae (aa 1) = 0 + (1 * ad (aa 0)) := (ak 0).2.2.1
      have a0_4 : af (aa 1) = 0 + (1 * ae (aa 0) + 1 * af (aa 0)) := (ak 0).2.2.2
      have a1_0 : ac (aa 2) = 0 + (1 * ac (aa 1) + 1 * ae (aa 1)) := (ak 1).1
      have a1_1 : ad (aa 2) = 0 + (1 * ae (aa 1) + 2 * af (aa 1)) := (ak 1).2.1
      have a1_3 : ae (aa 2) = 0 + (1 * ad (aa 1)) := (ak 1).2.2.1
      have a1_4 : af (aa 2) = 0 + (1 * ae (aa 1) + 1 * af (aa 1)) := (ak 1).2.2.2
      rw [ai 2, rv]
      omega
    | 4, _ =>
      have rv : OMA.S_oeis_a288599.reference 4 = 16 := rfl
      have a0_0 : ac (aa 1) = 0 + (1 * ac (aa 0) + 1 * ae (aa 0)) := (ak 0).1
      have a0_1 : ad (aa 1) = 0 + (1 * ae (aa 0) + 2 * af (aa 0)) := (ak 0).2.1
      have a0_3 : ae (aa 1) = 0 + (1 * ad (aa 0)) := (ak 0).2.2.1
      have a0_4 : af (aa 1) = 0 + (1 * ae (aa 0) + 1 * af (aa 0)) := (ak 0).2.2.2
      have a1_0 : ac (aa 2) = 0 + (1 * ac (aa 1) + 1 * ae (aa 1)) := (ak 1).1
      have a1_1 : ad (aa 2) = 0 + (1 * ae (aa 1) + 2 * af (aa 1)) := (ak 1).2.1
      have a1_3 : ae (aa 2) = 0 + (1 * ad (aa 1)) := (ak 1).2.2.1
      have a1_4 : af (aa 2) = 0 + (1 * ae (aa 1) + 1 * af (aa 1)) := (ak 1).2.2.2
      have a2_0 : ac (aa 3) = 0 + (1 * ac (aa 2) + 1 * ae (aa 2)) := (ak 2).1
      have a2_1 : ad (aa 3) = 0 + (1 * ae (aa 2) + 2 * af (aa 2)) := (ak 2).2.1
      have a2_3 : ae (aa 3) = 0 + (1 * ad (aa 2)) := (ak 2).2.2.1
      have a2_4 : af (aa 3) = 0 + (1 * ae (aa 2) + 1 * af (aa 2)) := (ak 2).2.2.2
      rw [ai 3, rv]
      omega
    | k + 5, ih =>
      have i1 := ih (k + 1) (by omega)
      have i4 := ih (k + 4) (by omega)
      have rr : OMA.S_oeis_a288599.reference (k + 5) =
          (-1) * OMA.S_oeis_a288599.reference (k + 1) + (2) * OMA.S_oeis_a288599.reference (k + 4) := by
        rw [OMA.S_oeis_a288599.reference]
        ring
      rw [ai k] at i1
      rw [ai (k + 3)] at i4
      rw [ai (k + 4), rr, ← i1, ← i4]
      have a0_0 : ac (aa (k + 1)) = 0 + (1 * ac (aa k) + 1 * ae (aa k)) := (ak k).1
      have a0_1 : ad (aa (k + 1)) = 0 + (1 * ae (aa k) + 2 * af (aa k)) := (ak k).2.1
      have a0_3 : ae (aa (k + 1)) = 0 + (1 * ad (aa k)) := (ak k).2.2.1
      have a0_4 : af (aa (k + 1)) = 0 + (1 * ae (aa k) + 1 * af (aa k)) := (ak k).2.2.2
      have a1_0 : ac (aa (k + 2)) = 0 + (1 * ac (aa (k + 1)) + 1 * ae (aa (k + 1))) := (ak (k + 1)).1
      have a1_1 : ad (aa (k + 2)) = 0 + (1 * ae (aa (k + 1)) + 2 * af (aa (k + 1))) := (ak (k + 1)).2.1
      have a1_3 : ae (aa (k + 2)) = 0 + (1 * ad (aa (k + 1))) := (ak (k + 1)).2.2.1
      have a1_4 : af (aa (k + 2)) = 0 + (1 * ae (aa (k + 1)) + 1 * af (aa (k + 1))) := (ak (k + 1)).2.2.2
      have a2_0 : ac (aa (k + 3)) = 0 + (1 * ac (aa (k + 2)) + 1 * ae (aa (k + 2))) := (ak (k + 2)).1
      have a2_1 : ad (aa (k + 3)) = 0 + (1 * ae (aa (k + 2)) + 2 * af (aa (k + 2))) := (ak (k + 2)).2.1
      have a2_3 : ae (aa (k + 3)) = 0 + (1 * ad (aa (k + 2))) := (ak (k + 2)).2.2.1
      have a2_4 : af (aa (k + 3)) = 0 + (1 * ae (aa (k + 2)) + 1 * af (aa (k + 2))) := (ak (k + 2)).2.2.2
      have a3_0 : ac (aa (k + 4)) = 0 + (1 * ac (aa (k + 3)) + 1 * ae (aa (k + 3))) := (ak (k + 3)).1
      have a3_1 : ad (aa (k + 4)) = 0 + (1 * ae (aa (k + 3)) + 2 * af (aa (k + 3))) := (ak (k + 3)).2.1
      have a3_3 : ae (aa (k + 4)) = 0 + (1 * ad (aa (k + 3))) := (ak (k + 3)).2.2.1
      have a3_4 : af (aa (k + 4)) = 0 + (1 * ae (aa (k + 3)) + 1 * af (aa (k + 3))) := (ak (k + 3)).2.2.2
      push_cast
      omega
