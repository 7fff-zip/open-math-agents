import OMAStatements.S_oeis_a273331

namespace A273331Aux

open OMA.S_oeis_a273331

private def C (t : ℕ) (i j : ℤ) : Bool :=
  cell 654 t i j

private def stepRule (c n1 n2 n3 n4 : Bool) : Bool :=
  (654 : ℕ).testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

private lemma C_succ (t : ℕ) (i j : ℤ) :
    C (t + 1) i j =
      stepRule (C t i j) (C t (i + 1) j) (C t (i - 1) j) (C t i (j + 1)) (C t i (j - 1)) :=
  rfl

private lemma stepRule_comm12 (c n1 n2 n3 n4 : Bool) :
    stepRule c n2 n1 n3 n4 = stepRule c n1 n2 n3 n4 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

private lemma stepRule_comm34 (c n1 n2 n3 n4 : Bool) :
    stepRule c n1 n2 n4 n3 = stepRule c n1 n2 n3 n4 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

private lemma stepRule_swap12_34 (c n1 n2 n3 n4 : Bool) :
    stepRule c n3 n4 n1 n2 = stepRule c n1 n2 n3 n4 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

private lemma stepRule_false_all :
    stepRule false false false false false = false := by
  decide

private lemma stepRule_true_quad (a : Bool) :
    stepRule true a a a a = true := by
  cases a <;> decide

private lemma stepRule_false_pairs (a b : Bool) :
    stepRule false a b a b = false := by
  cases a <;> cases b <;> decide

private lemma stepRule_true_three (a b : Bool) :
    stepRule true b a b b = true := by
  cases a <;> cases b <;> decide

private lemma stepRule_false_ge2 (n1 n2 n3 n4 : Bool)
    (h : 2 ≤ n1.toNat + n2.toNat + n3.toNat + n4.toNat) :
    stepRule false n1 n2 n3 n4 = false := by
  cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    (try exact absurd h (by decide)) <;> decide

private lemma stepRule_false_one :
    stepRule false false true false false = true := by
  decide

/-! ### Global symmetries, light cone, origin, and diagonal firewall -/

private lemma C_neg_x (t : ℕ) : ∀ i j : ℤ, C t (-i) j = C t i j := by
  induction t with
  | zero =>
    intro i j
    simp [C, cell]
  | succ t ih =>
    intro i j
    rw [C_succ, C_succ]
    have h1 : (-i : ℤ) + 1 = -(i - 1) := by ring
    have h2 : (-i : ℤ) - 1 = -(i + 1) := by ring
    rw [h1, h2, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    exact stepRule_comm12 _ _ _ _ _

private lemma C_neg_y (t : ℕ) : ∀ i j : ℤ, C t i (-j) = C t i j := by
  induction t with
  | zero =>
    intro i j
    simp [C, cell]
  | succ t ih =>
    intro i j
    rw [C_succ, C_succ]
    have h1 : (-j : ℤ) + 1 = -(j - 1) := by ring
    have h2 : (-j : ℤ) - 1 = -(j + 1) := by ring
    rw [h1, h2, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    exact stepRule_comm34 _ _ _ _ _

private lemma C_swap (t : ℕ) : ∀ i j : ℤ, C t j i = C t i j := by
  induction t with
  | zero =>
    intro i j
    simp only [C, cell, and_comm]
  | succ t ih =>
    intro i j
    rw [C_succ, C_succ]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    exact stepRule_swap12_34 _ _ _ _ _

private lemma C_abs (t : ℕ) (i j : ℤ) : C t (i.natAbs : ℤ) (j.natAbs : ℤ) = C t i j := by
  have hx : C t (i.natAbs : ℤ) (j.natAbs : ℤ) = C t i (j.natAbs : ℤ) := by
    rcases le_or_gt 0 i with hi | hi
    · rw [show (i.natAbs : ℤ) = i by omega]
    · rw [show (i.natAbs : ℤ) = -i by omega, C_neg_x]
  rw [hx]
  rcases le_or_gt 0 j with hj | hj
  · rw [show (j.natAbs : ℤ) = j by omega]
  · rw [show (j.natAbs : ℤ) = -j by omega, C_neg_y]

private lemma C_lightcone (t : ℕ) :
    ∀ i j : ℤ, (t : ℤ) < (i.natAbs : ℤ) + (j.natAbs : ℤ) → C t i j = false := by
  induction t with
  | zero =>
    intro i j h
    simp only [C, cell, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i j h
    rw [C_succ]
    rw [ih i j (by omega), ih (i + 1) j (by omega), ih (i - 1) j (by omega),
        ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    exact stepRule_false_all

private lemma C_origin (t : ℕ) : C t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [C_succ, ih]
    have h1 : C t (0 + 1) 0 = C t 1 0 := by norm_num
    have h2 : C t (0 - 1) 0 = C t 1 0 := by
      rw [show (0 : ℤ) - 1 = -(1 : ℤ) by ring, C_neg_x]
    have h3 : C t 0 (0 + 1) = C t 1 0 := by
      rw [show (0 : ℤ) + 1 = 1 by ring, C_swap]
    have h4 : C t 0 (0 - 1) = C t 1 0 := by
      rw [show (0 : ℤ) - 1 = -(1 : ℤ) by ring, C_neg_y, C_swap]
    rw [h1, h2, h3, h4]
    exact stepRule_true_quad _

private lemma C_diag_pos (t : ℕ) : ∀ k : ℤ, 0 < k → C t k k = false := by
  induction t with
  | zero =>
    intro k hk
    simp only [C, cell, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro k hk
    rw [C_succ, ih k hk]
    rw [C_swap t k (k + 1), C_swap t k (k - 1)]
    exact stepRule_false_pairs _ _

private lemma C_diag (t : ℕ) (i j : ℤ) (heq : i.natAbs = j.natAbs) (hne : i ≠ 0) :
    C t i j = false := by
  rw [← C_abs, ← heq]
  exact C_diag_pos t (i.natAbs : ℤ) (by omega)

/-! ### Fast O(1) lookup table for t = 0 .. 8 -/

private def baseMask : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 0 => 1 | 1, 1 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 2 => 3 | 3, 3 => 1
  | 4, 0 => 1 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 1
  | 5, 0 => 1 | 5, 2 => 3 | 5, 4 => 3 | 5, 5 => 1
  | 6, 0 => 1 | 6, 2 => 2 | 6, 4 => 7 | 6, 5 => 1 | 6, 6 => 1
  | 7, 0 => 1 | 7, 1 => 1 | 7, 2 => 2 | 7, 3 => 5 | 7, 4 => 13 | 7, 5 => 4 | 7, 6 => 3 | 7, 7 => 1
  | 8, 0 => 1 | 8, 1 => 1 | 8, 2 => 2 | 8, 3 => 5 | 8, 4 => 13 | 8, 5 => 4 | 8, 6 => 3 | 8, 7 => 1 | 8, 8 => 1
  | _, _ => 0

private def baseCell (t : ℕ) (i j : ℤ) : Bool :=
  let a := i.natAbs
  let b := j.natAbs
  if b ≤ a then (baseMask t a).testBit b else (baseMask t b).testBit a

private lemma baseCell_abs (t : ℕ) (i j : ℤ) :
    baseCell t (i.natAbs : ℤ) (j.natAbs : ℤ) = baseCell t i j := by
  simp only [baseCell, Int.natAbs_natCast]

private lemma baseCell_swap (t : ℕ) (i j : ℤ) : baseCell t j i = baseCell t i j := by
  simp only [baseCell]
  by_cases h1 : i.natAbs ≤ j.natAbs
  · by_cases h2 : j.natAbs ≤ i.natAbs
    · have heq : i.natAbs = j.natAbs := le_antisymm h1 h2
      simp [heq]
    · simp [h1, h2]
  · have h2 : j.natAbs ≤ i.natAbs := by omega
    simp [h1, h2]

private lemma baseMask_zero_gt8 (t a : ℕ) (ha : 9 ≤ a) : baseMask t a = 0 := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | a
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;> rfl

private lemma base_step_fin :
    ∀ t : Fin 8, ∀ a b : Fin 9, b.1 ≤ a.1 → a.1 + b.1 ≤ t.1 + 1 →
      stepRule (baseCell t.1 a.1 b.1) (baseCell t.1 ((a.1 : ℤ) + 1) b.1)
        (baseCell t.1 ((a.1 : ℤ) - 1) b.1) (baseCell t.1 a.1 ((b.1 : ℤ) + 1))
        (baseCell t.1 a.1 ((b.1 : ℤ) - 1)) = baseCell (t.1 + 1) a.1 b.1 := by
  decide

private lemma base_zero_fin :
    ∀ t : Fin 9, ∀ a b : Fin 9, b.1 ≤ a.1 → t.1 < a.1 + b.1 →
      (baseMask t.1 a.1).testBit b.1 = false := by
  decide

private lemma baseCell_lightcone (t : ℕ) (ht : t ≤ 8) (i j : ℤ)
    (h : (t : ℤ) < (i.natAbs : ℤ) + (j.natAbs : ℤ)) :
    baseCell t i j = false := by
  have hab : t < i.natAbs + j.natAbs := by omega
  simp only [baseCell]
  split_ifs with hba
  · by_cases ha : i.natAbs < 9
    · have hb : j.natAbs < 9 := by omega
      exact base_zero_fin ⟨t, by omega⟩ ⟨i.natAbs, ha⟩ ⟨j.natAbs, hb⟩ hba hab
    · rw [baseMask_zero_gt8 t i.natAbs (by omega)]
      simp
  · by_cases hb : j.natAbs < 9
    · have ha : i.natAbs < 9 := by omega
      exact base_zero_fin ⟨t, by omega⟩ ⟨j.natAbs, hb⟩ ⟨i.natAbs, ha⟩ (by dsimp; omega) (by dsimp; omega)
    · rw [baseMask_zero_gt8 t j.natAbs (by omega)]
      simp

private lemma C_eq_base : ∀ t : ℕ, t ≤ 8 → ∀ i j : ℤ, C t i j = baseCell t i j := by
  intro t ht
  induction t with
  | zero =>
    intro i j
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; rfl
    · have hgt : (0 : ℤ) < (i.natAbs : ℤ) + (j.natAbs : ℤ) := by omega
      rw [C_lightcone 0 i j hgt, baseCell_lightcone 0 (by omega) i j hgt]
  | succ t ih =>
    have iht := ih (by omega)
    intro i j
    by_cases hgt : ((t + 1 : ℕ) : ℤ) < (i.natAbs : ℤ) + (j.natAbs : ℤ)
    · rw [C_lightcone (t + 1) i j hgt, baseCell_lightcone (t + 1) ht i j hgt]
    · rw [← C_abs, ← baseCell_abs]
      have hsum : i.natAbs + j.natAbs ≤ t + 1 := by omega
      suffices hmain : ∀ a b : ℕ, b ≤ a → a + b ≤ t + 1 →
          C (t + 1) a b = baseCell (t + 1) a b by
        rcases le_or_gt j.natAbs i.natAbs with hle | hlt
        · exact hmain i.natAbs j.natAbs hle hsum
        · rw [C_swap, baseCell_swap]
          exact hmain j.natAbs i.natAbs (le_of_lt hlt) (by omega)
      intro a b hba hab
      rw [C_succ, iht, iht, iht, iht, iht]
      exact base_step_fin ⟨t, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hba hab

private lemma C_1_0_1 : C 1 0 1 = true := by
  rw [C_eq_base 1 (by omega)]; decide

private lemma C_2_0_1 : C 2 0 1 = true := by
  rw [C_eq_base 2 (by omega)]; decide

/-! ### Local patch around (M, 0) inside Region A -/

private def patchCell (s : ℕ) (dx dy : ℤ) (old : Bool) : Bool :=
  if dx = -1 ∧ dy = 0 then decide (s = 0 ∨ 3 ≤ s)
  else if dx = -2 ∧ dy = 0 then decide (s ≤ 1)
  else if dx = -3 ∧ dy = 0 then decide (3 ≤ s)
  else if dx = -4 ∧ dy = 0 then decide (s ≤ 3)
  else if dx = -4 ∧ (dy = 1 ∨ dy = -1) then decide (5 ≤ s)
  else old

private def inChanging (dx dy : ℤ) : Bool :=
  decide ((dx = -1 ∧ dy = 0) ∨ (dx = -2 ∧ dy = 0) ∨ (dx = -3 ∧ dy = 0) ∨
    (dx = -4 ∧ dy = 0) ∨ (dx = -4 ∧ dy = 1) ∨ (dx = -4 ∧ dy = -1))

private def inCore (dx dy : ℤ) : Bool :=
  decide (inChanging dx dy = true ∨
    (dx = -5 ∧ dy = -1) ∨ (dx = -5 ∧ dy = 0) ∨ (dx = -5 ∧ dy = 1) ∨
    (dx = -4 ∧ dy = -2) ∨ (dx = -4 ∧ dy = 2) ∨
    (dx = -3 ∧ dy = -1) ∨ (dx = -3 ∧ dy = 1) ∨
    (dx = -2 ∧ dy = -1) ∨ (dx = -2 ∧ dy = 1))

private def localVal (k : ℕ) (dx dy : ℤ) : Bool :=
  if dx = 0 ∧ dy = 0 then true
  else if dx + (dy.natAbs : ℤ) = 0 then false
  else patchCell k dx dy (baseCell 7 (8 + dx) dy)

private lemma patchCell_min5 (s : ℕ) (dx dy : ℤ) (old : Bool) :
    patchCell s dx dy old = patchCell (min s 5) dx dy old := by
  unfold patchCell
  split_ifs <;> simp

private lemma patchCell_not_changing (s : ℕ) (dx dy : ℤ) (old : Bool)
    (h : inChanging dx dy = false) : patchCell s dx dy old = old := by
  unfold inChanging at h
  unfold patchCell
  simp only [decide_eq_false_iff_not, not_or] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have h56 : ¬(dx = -4 ∧ (dy = 1 ∨ dy = -1)) := by
    rintro ⟨rfl, rfl | rfl⟩
    · exact h5 ⟨rfl, rfl⟩
    · exact h6 ⟨rfl, rfl⟩
  simp [h1, h2, h3, h4, h56]

private lemma patchCell_zero_base (dx dy : ℤ) (h : inChanging dx dy = true) :
    patchCell 0 dx dy (baseCell 7 (8 + dx) dy) = baseCell 7 (8 + dx) dy := by
  unfold inChanging at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

private lemma localVal_step_fin :
    ∀ k : Fin 6, ∀ a : Fin 5, ∀ b : Fin 5,
      let dx : ℤ := -(a.1 + 1 : ℤ)
      let dy : ℤ := (b.1 : ℤ) - 2
      inCore dx dy = true →
      stepRule (localVal k.1 dx dy) (localVal k.1 (dx + 1) dy) (localVal k.1 (dx - 1) dy)
        (localVal k.1 dx (dy + 1)) (localVal k.1 dx (dy - 1)) =
      localVal (min (k.1 + 1) 5) dx dy := by
  decide

private lemma inCore_bounds (dx dy : ℤ) (hc : inCore dx dy = true) :
    -5 ≤ dx ∧ dx ≤ -1 ∧ -2 ≤ dy ∧ dy ≤ 2 ∧
      dx + (dy.natAbs : ℤ) ≤ -1 ∧ (dy.natAbs : ℤ) - dx ≤ 6 := by
  unfold inCore inChanging at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma localVal_step (k : ℕ) (hk : k ≤ 5) (dx dy : ℤ) (hc : inCore dx dy = true) :
    stepRule (localVal k dx dy) (localVal k (dx + 1) dy) (localVal k (dx - 1) dy)
      (localVal k dx (dy + 1)) (localVal k dx (dy - 1)) =
    localVal (min (k + 1) 5) dx dy := by
  have hb := inCore_bounds dx dy hc
  have ha : (-dx - 1).toNat < 5 := by omega
  have hb' : (dy + 2).toNat < 5 := by omega
  have hdx : -(((-dx - 1).toNat : ℤ) + 1) = dx := by omega
  have hdy : ((dy + 2).toNat : ℤ) - 2 = dy := by omega
  have h := localVal_step_fin ⟨k, by omega⟩ ⟨(-dx - 1).toNat, ha⟩ ⟨(dy + 2).toNat, hb'⟩
  dsimp only at h
  rw [hdx, hdy] at h
  exact h hc

private lemma not_inChanging_fin :
    ∀ a : Fin 6, ∀ b : Fin 5,
      let dx : ℤ := -(a.1 : ℤ)
      let dy : ℤ := (b.1 : ℤ) - 2
      dx + (dy.natAbs : ℤ) ≤ -1 →
      (inChanging dx dy = true ∨ inChanging (dx + 1) dy = true ∨ inChanging (dx - 1) dy = true ∨
       inChanging dx (dy + 1) = true ∨ inChanging dx (dy - 1) = true) →
      inCore dx dy = true := by
  decide

private lemma not_inChanging_of_not_inCore (dx dy dx' dy' : ℤ)
    (hnc : inCore dx dy = false)
    (hnb : (dx' = dx ∧ dy' = dy) ∨ (dx' = dx + 1 ∧ dy' = dy) ∨ (dx' = dx - 1 ∧ dy' = dy) ∨
      (dx' = dx ∧ dy' = dy + 1) ∨ (dx' = dx ∧ dy' = dy - 1))
    (hA : dx + (dy.natAbs : ℤ) ≤ -1) :
    inChanging dx' dy' = false := by
  by_contra hch
  have hch' : inChanging dx' dy' = true := Bool.eq_true_of_not_eq_false hch
  have hb' : -4 ≤ dx' ∧ dx' ≤ -1 ∧ -1 ≤ dy' ∧ dy' ≤ 1 := by
    unfold inChanging at hch'
    simp only [decide_eq_true_eq] at hch'
    omega
  have hb : -5 ≤ dx ∧ dx ≤ 0 ∧ -2 ≤ dy ∧ dy ≤ 2 := by
    rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hdisj : inChanging dx dy = true ∨ inChanging (dx + 1) dy = true ∨
      inChanging (dx - 1) dy = true ∨ inChanging dx (dy + 1) = true ∨
      inChanging dx (dy - 1) = true := by
    rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hch'
    · exact Or.inr (Or.inl hch')
    · exact Or.inr (Or.inr (Or.inl hch'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hch')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hch')))
  have ha : (-dx).toNat < 6 := by omega
  have hbn : (dy + 2).toNat < 5 := by omega
  have hdx : -((-dx).toNat : ℤ) = dx := by omega
  have hdy : ((dy + 2).toNat : ℤ) - 2 = dy := by omega
  have hfin := not_inChanging_fin ⟨(-dx).toNat, ha⟩ ⟨(dy + 2).toNat, hbn⟩
  dsimp only at hfin
  rw [hdx, hdy] at hfin
  have hc : inCore dx dy = true := hfin hA hdisj
  rw [hc] at hnc
  cases hnc

/-! ### Main inductive invariant at scale M = 2^n (n >= 3) -/

private structure Inv (M : ℕ) : Prop where
  hM : 8 ≤ M
  heven : Even M
  hbnd : ∀ x y : ℤ, (x.natAbs : ℤ) + (y.natAbs : ℤ) = (M : ℤ) - 1 → C (M - 1) x y = true
  htip : ∀ dx dy : ℤ, -6 ≤ dx → (dy.natAbs : ℤ) - dx ≤ 7 → dx + (dy.natAbs : ℤ) ≤ -1 →
    C (M - 1) ((M : ℤ) + dx) dy = baseCell 7 (8 + dx) dy
  hstill : ∀ x y : ℤ, (x.natAbs : ℤ) + (y.natAbs : ℤ) ≤ (M : ℤ) - 1 → C M x y = C (M - 1) x y

private lemma inv_eight : Inv 8 where
  hM := le_rfl
  heven := ⟨4, rfl⟩
  hbnd := by
    intro x y hxy
    rw [C_eq_base 7 (by omega), ← baseCell_abs]
    have hfin : ∀ a b : Fin 9, a.1 + b.1 = 7 → baseCell 7 a.1 b.1 = true := by decide
    exact hfin ⟨x.natAbs, by omega⟩ ⟨y.natAbs, by omega⟩ (by dsimp; omega)
  htip := by
    intro dx dy _ _ _
    exact C_eq_base 7 (by omega) (8 + dx) dy
  hstill := by
    intro x y hxy
    rw [C_eq_base 8 (by omega), C_eq_base 7 (by omega), ← baseCell_abs 8, ← baseCell_abs 7]
    have hfin : ∀ a b : Fin 9, a.1 + b.1 ≤ 7 → baseCell 8 a.1 b.1 = baseCell 7 a.1 b.1 := by
      decide
    exact hfin ⟨x.natAbs, by omega⟩ ⟨y.natAbs, by omega⟩ (by dsimp; omega)

/-! ### Unified Evolution Theorem for M + s (0 <= s <= M) -/

private lemma evolve {M : ℕ} (hI : Inv M) :
    ∀ s : ℕ, s ≤ M →
      (∀ x y : ℤ, (y.natAbs : ℤ) < x → x + (y.natAbs : ℤ) ≤ (M : ℤ) - 1 →
        C (M + s) x y = patchCell s (x - M) y (C (M - 1) x y)) ∧
      (∀ x y : ℤ, (y.natAbs : ℤ) < x → x + (y.natAbs : ℤ) = (M : ℤ) → y ≠ 0 →
        C (M + s) x y = false) ∧
      (C (M + s) M 0 = true) ∧
      (∀ x y : ℤ, (y.natAbs : ℤ) < x → (M : ℤ) < x + (y.natAbs : ℤ) →
        C (M + s) x y = C s (x - M) y) := by
  intro s hs
  have hM8 : 8 ≤ M := hI.hM
  induction s with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hlt hle
      simp only [Nat.add_zero]
      have hst : C M x y = C (M - 1) x y := hI.hstill x y (by omega)
      rw [hst]
      by_cases hch : inChanging (x - M) y = true
      · have hbounds : -6 ≤ x - M ∧ (y.natAbs : ℤ) - (x - M) ≤ 7 ∧ (x - M) + (y.natAbs : ℤ) ≤ -1 := by
          unfold inChanging at hch
          simp only [decide_eq_true_eq] at hch
          rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            omega
        have htip := hI.htip (x - M) y hbounds.1 hbounds.2.1 hbounds.2.2
        have hadd : (M : ℤ) + (x - M) = x := by ring
        rw [hadd] at htip
        rw [htip, patchCell_zero_base (x - M) y hch]
      · have hchf : inChanging (x - M) y = false := Bool.eq_false_iff.mpr hch
        rw [patchCell_not_changing 0 (x - M) y _ hchf]
    · intro x y hlt heq hne
      simp only [Nat.add_zero]
      have hMm : M = (M - 1) + 1 := by omega
      rw [hMm, C_succ]
      have hc0 : C (M - 1) x y = false := C_lightcone (M - 1) x y (by omega)
      rw [hc0]
      apply stepRule_false_ge2
      have hnb1 : C (M - 1) (x - 1) y = true := hI.hbnd (x - 1) y (by omega)
      rcases lt_or_gt_of_ne hne with hy | hy
      · have hnb2 : C (M - 1) x (y + 1) = true := hI.hbnd x (y + 1) (by omega)
        rw [hnb1, hnb2]; simp; omega
      · have hnb2 : C (M - 1) x (y - 1) = true := hI.hbnd x (y - 1) (by omega)
        rw [hnb1, hnb2]; simp; omega
    · simp only [Nat.add_zero]
      have hMm : M = (M - 1) + 1 := by omega
      rw [hMm, C_succ, ← hMm]
      rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) - 1 = -1 by ring]
      rw [C_lightcone (M - 1) M 0 (by omega),
          C_lightcone (M - 1) ((M : ℤ) + 1) 0 (by omega),
          hI.hbnd ((M : ℤ) - 1) 0 (by omega),
          C_lightcone (M - 1) M 1 (by omega),
          C_lightcone (M - 1) M (-1) (by omega)]
      exact stepRule_false_one
    · intro x y hlt hgt
      simp only [Nat.add_zero]
      rw [C_lightcone M x y (by omega)]
      simp only [C, cell]
      rw [eq_comm, decide_eq_false_iff_not]
      intro ⟨h1, h2⟩
      omega
  | succ s ih =>
    rcases ih (by omega) with ⟨ihA, ihB, ihTip, ihC⟩
    have hsM : s < M := by omega
    have ihOuter : ∀ x y : ℤ, (y.natAbs : ℤ) ≤ x → (M : ℤ) ≤ x + (y.natAbs : ℤ) →
        C (M + s) x y = C s (x - M) y := by
      intro x y hle hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [C_diag (M + s) x y (by omega) (by omega)]
        rw [C_lightcone s (x - M) y (by omega)]
      · rcases eq_or_lt_of_le hge with hsum | hgt
        · by_cases hy : y = 0
          · have hx : x = M := by omega
            subst hy; subst hx
            rw [ihTip, show (M : ℤ) - M = 0 by ring, C_origin]
          · rw [ihB x y hlt hsum.symm hy]
            rw [C_diag s (x - M) y (by omega) (by omega)]
        · exact ihC x y hlt hgt
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Part 1: Region A
      intro x y hlt hle
      rw [show M + (s + 1) = (M + s) + 1 by omega, C_succ]
      set dx : ℤ := x - M
      set dy : ℤ := y
      have hx_eq : x = (M : ℤ) + dx := by omega
      by_cases hcore : inCore dx dy = true
      · -- Inside 15-cell core
        have hloc : ∀ dx' dy' : ℤ,
            ((dx' = dx ∧ dy' = dy) ∨ (dx' = dx + 1 ∧ dy' = dy) ∨ (dx' = dx - 1 ∧ dy' = dy) ∨
             (dx' = dx ∧ dy' = dy + 1) ∨ (dx' = dx ∧ dy' = dy - 1)) →
            C (M + s) ((M : ℤ) + dx') dy' = localVal (min s 5) dx' dy' := by
          intro dx' dy' hnb
          have hcb := inCore_bounds dx dy hcore
          have hstep_b : -6 ≤ dx' ∧ (dy'.natAbs : ℤ) - dx' ≤ 7 ∧ dx' + (dy'.natAbs : ℤ) ≤ 0 := by
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          unfold localVal
          by_cases h0 : dx' = 0 ∧ dy' = 0
          · rcases h0 with ⟨rfl, rfl⟩
            simp [ihTip]
          · simp only [h0, ↓reduceIte]
            by_cases hB : dx' + (dy'.natAbs : ℤ) = 0
            · simp only [hB, ↓reduceIte]
              have hne : dy' ≠ 0 := by omega
              exact ihB ((M : ℤ) + dx') dy' (by omega) (by omega) hne
            · simp only [hB, ↓reduceIte]
              have hA' : dx' + (dy'.natAbs : ℤ) ≤ -1 := by omega
              rw [ihA ((M : ℤ) + dx') dy' (by omega) (by omega)]
              rw [show (M : ℤ) + dx' - M = dx' by ring]
              rw [hI.htip dx' dy' hstep_b.1 hstep_b.2.1 hA']
              exact patchCell_min5 s dx' dy' _
        rw [hx_eq, show (M : ℤ) + dx + 1 = (M : ℤ) + (dx + 1) by ring,
            show (M : ℤ) + dx - 1 = (M : ℤ) + (dx - 1) by ring]
        rw [hloc dx dy (Or.inl ⟨rfl, rfl⟩),
            hloc (dx + 1) dy (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            hloc (dx - 1) dy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
            hloc dx (dy + 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            hloc dx (dy - 1) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))]
        rw [localVal_step (min s 5) (Nat.min_le_right s 5) dx dy hcore]
        have hmin : min (min s 5 + 1) 5 = min (s + 1) 5 := by omega
        rw [hmin]
        have hcb := inCore_bounds dx dy hcore
        have htip_xy := hI.htip dx dy (by omega) (by omega) (by omega)
        unfold localVal
        have h0 : ¬(dx = 0 ∧ dy = 0) := by omega
        have hB : dx + (dy.natAbs : ℤ) ≠ 0 := by omega
        simp only [h0, hB, ↓reduceIte]
        rw [← htip_xy, ← hx_eq, ← patchCell_min5 (s + 1) dx dy]
      · -- Outside 15-cell core
        have hnc : inCore dx dy = false := Bool.eq_false_iff.mpr hcore
        have hch0 : inChanging dx dy = false :=
          not_inChanging_of_not_inCore dx dy dx dy hnc (Or.inl ⟨rfl, rfl⟩) (by omega)
        rw [patchCell_not_changing (s + 1) dx dy _ hch0]
        have hsame : ∀ x' y' : ℤ,
            ((x' = x ∧ y' = y) ∨ (x' = x + 1 ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨
             (x' = x ∧ y' = y + 1) ∨ (x' = x ∧ y' = y - 1)) →
            C (M + s) x' y' = C (M - 1) x' y' := by
          intro x' y' hnb
          have hle' : (y'.natAbs : ℤ) ≤ x' := by
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          have hsum' : x' + (y'.natAbs : ℤ) ≤ (M : ℤ) := by
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          rcases eq_or_lt_of_le hle' with hdiag | hlt'
          · by_cases hx0 : x' = 0
            · have hy0 : y' = 0 := by omega
              subst hx0; subst hy0
              rw [C_origin, C_origin]
            · rw [C_diag (M + s) x' y' (by omega) hx0, C_diag (M - 1) x' y' (by omega) hx0]
          · rcases eq_or_lt_of_le hsum' with hB' | hA'
            · have hne0 : y' ≠ 0 := by
                intro hy0
                have hdx1 : dx = -1 ∧ dy = 0 := by
                  rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    omega
                have : inCore dx dy = true := by
                  rcases hdx1 with ⟨h1, h2⟩
                  rw [h1, h2]; decide
                rw [this] at hnc; cases hnc
              rw [ihB x' y' hlt' hB' hne0, C_lightcone (M - 1) x' y' (by omega)]
            · rw [ihA x' y' hlt' (by omega)]
              have hnb_d : (x' - M = dx ∧ y' = dy) ∨ (x' - M = dx + 1 ∧ y' = dy) ∨
                  (x' - M = dx - 1 ∧ y' = dy) ∨ (x' - M = dx ∧ y' = dy + 1) ∨
                  (x' - M = dx ∧ y' = dy - 1) := by
                rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  omega
              have hch' := not_inChanging_of_not_inCore dx dy (x' - M) y' hnc hnb_d (by omega)
              exact patchCell_not_changing s (x' - M) y' _ hch'
        rw [hsame x y (Or.inl ⟨rfl, rfl⟩),
            hsame (x + 1) y (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            hsame (x - 1) y (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
            hsame x (y + 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            hsame x (y - 1) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))]
        have hMm : M = (M - 1) + 1 := by omega
        rw [← C_succ (M - 1) x y, ← hMm]
        exact hI.hstill x y (by omega)
    · -- Part 2: Region B
      intro x y hlt heq hne
      suffices hpos : ∀ x y : ℤ, 0 < y → y < x → x + y = (M : ℤ) → C (M + (s + 1)) x y = false by
        rcases lt_or_gt_of_ne hne with hy | hy
        · rw [← C_neg_y]
          exact hpos x (-y) (by omega) (by omega) (by omega)
        · exact hpos x y hy (by omega) (by omega)
      intro x y hy hlt hsum
      rw [show M + (s + 1) = (M + s) + 1 by omega, C_succ]
      rw [ihB x y (by omega) (by omega) (by omega)]
      apply stepRule_false_ge2
      rcases hI.heven with ⟨k, hk⟩
      have hx_minus_y : 2 ≤ x - y := by omega
      have hnb1 : C (M + s) (x - 1) y = true := by
        rw [ihA (x - 1) y (by omega) (by omega)]
        have hnc : inChanging (x - 1 - M) y = false := by
          unfold inChanging
          simp only [decide_eq_false_iff_not]
          omega
        rw [patchCell_not_changing s _ _ _ hnc]
        exact hI.hbnd (x - 1) y (by omega)
      by_cases hy1 : y = 1
      · subst hy1
        have hxM1 : x = (M : ℤ) - 1 := by omega
        rw [hxM1] at hnb1 ⊢
        by_cases hs12 : s = 1 ∨ s = 2
        · have hnb2 : C (M + s) ((M : ℤ) - 1 + 1) 1 = true := by
            rw [show (M : ℤ) - 1 + 1 = M by ring]
            rw [ihC M 1 (by omega) (by omega), show (M : ℤ) - M = 0 by ring]
            rcases hs12 with rfl | rfl
            · exact C_1_0_1
            · exact C_2_0_1
          rw [hnb1, hnb2]; simp; omega
        · have hnb2 : C (M + s) ((M : ℤ) - 1) (1 - 1) = true := by
            rw [show (1 : ℤ) - 1 = 0 by ring]
            rw [ihA ((M : ℤ) - 1) 0 (by omega) (by omega)]
            rw [show (M : ℤ) - 1 - M = -1 by ring]
            unfold patchCell
            simp only [and_self, ↓reduceIte, decide_eq_true_eq]
            omega
          rw [hnb1, hnb2]; simp; omega
      · have hy2 : 2 ≤ y := by omega
        have hnb2 : C (M + s) x (y - 1) = true := by
          rw [ihA x (y - 1) (by omega) (by omega)]
          have hnc : inChanging (x - M) (y - 1) = false := by
            unfold inChanging
            simp only [decide_eq_false_iff_not]
            omega
          rw [patchCell_not_changing s _ _ _ hnc]
          exact hI.hbnd x (y - 1) (by omega)
        rw [hnb1, hnb2]; simp; omega
    · -- Part 3: Tip (M, 0)
      rw [show M + (s + 1) = (M + s) + 1 by omega, C_succ, ihTip]
      rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) - 1 = -1 by ring]
      rw [ihOuter ((M : ℤ) + 1) 0 (by omega) (by omega),
          ihOuter M 1 (by omega) (by omega),
          ihOuter M (-1) (by omega) (by omega)]
      rw [show (M : ℤ) + 1 - M = 1 by ring, show (M : ℤ) - M = 0 by ring]
      rw [C_neg_y s 0 1, C_swap s 0 1]
      exact stepRule_true_three _ _
    · -- Part 4: Region C
      intro x y hlt hgt
      rw [show M + (s + 1) = (M + s) + 1 by omega, C_succ, C_succ]
      rw [ihOuter x y (by omega) (by omega),
          ihOuter (x + 1) y (by omega) (by omega),
          ihOuter (x - 1) y (by omega) (by omega),
          ihOuter x (y + 1) (by omega) (by omega),
          ihOuter x (y - 1) (by omega) (by omega)]
      rw [show x + 1 - M = x - M + 1 by ring, show x - 1 - M = x - M - 1 by ring]

/-! ### Doubling the invariant: Inv M -> Inv (2 * M) -/

private lemma inv_double {M : ℕ} (hI : Inv M) : Inv (2 * M) := by
  have hM8 : 8 ≤ M := hI.hM
  have hev1 := evolve hI (M - 1) (by omega)
  have hev2 := evolve hI M le_rfl
  have h2M1 : M + (M - 1) = 2 * M - 1 := by omega
  have h2M2 : M + M = 2 * M := by omega
  rw [h2M1] at hev1
  rw [h2M2] at hev2
  rcases hev1 with ⟨e1A, e1B, e1Tip, e1C⟩
  rcases hev2 with ⟨e2A, e2B, e2Tip, e2C⟩
  refine ⟨by omega, ⟨M, by omega⟩, ?_, ?_, ?_⟩
  · -- hbnd for 2 * M
    intro x y hxy
    rw [← C_abs]
    suffices h : ∀ a b : ℤ, 0 ≤ b → b ≤ a → a + b = ((2 * M : ℕ) : ℤ) - 1 →
        C (2 * M - 1) a b = true by
      rcases le_or_gt (y.natAbs : ℤ) (x.natAbs : ℤ) with hle | hlt
      · exact h (x.natAbs : ℤ) (y.natAbs : ℤ) (by omega) hle (by omega)
      · rw [C_swap]
        exact h (y.natAbs : ℤ) (x.natAbs : ℤ) (by omega) (le_of_lt hlt) (by omega)
    intro a b hb hba hab
    rw [e1C a b (by omega) (by omega)]
    exact hI.hbnd (a - M) b (by omega)
  · -- htip for 2 * M
    intro dx dy hdx h1 h2
    have hlt : (dy.natAbs : ℤ) < ((2 * M : ℕ) : ℤ) + dx := by omega
    have hgt : (M : ℤ) < ((2 * M : ℕ) : ℤ) + dx + (dy.natAbs : ℤ) := by omega
    rw [e1C (((2 * M : ℕ) : ℤ) + dx) dy hlt hgt]
    rw [show ((2 * M : ℕ) : ℤ) + dx - M = (M : ℤ) + dx by push_cast; ring]
    exact hI.htip dx dy hdx h1 h2
  · -- hstill for 2 * M
    intro x y hxy
    rw [← C_abs (2 * M), ← C_abs (2 * M - 1)]
    suffices h : ∀ a b : ℤ, 0 ≤ b → b ≤ a → a + b ≤ ((2 * M : ℕ) : ℤ) - 1 →
        C (2 * M) a b = C (2 * M - 1) a b by
      rcases le_or_gt (y.natAbs : ℤ) (x.natAbs : ℤ) with hle | hlt
      · exact h (x.natAbs : ℤ) (y.natAbs : ℤ) (by omega) hle (by omega)
      · rw [C_swap (2 * M), C_swap (2 * M - 1)]
        exact h (y.natAbs : ℤ) (x.natAbs : ℤ) (by omega) (le_of_lt hlt) (by omega)
    intro a b hb hba hab
    rcases eq_or_lt_of_le hba with rfl | hlt
    · by_cases hb0 : b = 0
      · subst hb0; rw [C_origin, C_origin]
      · rw [C_diag (2 * M) b b rfl hb0, C_diag (2 * M - 1) b b rfl hb0]
    · by_cases hA : a + (b.natAbs : ℤ) ≤ (M : ℤ) - 1
      · rw [e2A a b (by omega) hA, e1A a b (by omega) hA]
        rw [patchCell_min5 M, patchCell_min5 (M - 1)]
        have hmin : min M 5 = min (M - 1) 5 := by omega
        rw [hmin]
      · by_cases hB : a + (b.natAbs : ℤ) = (M : ℤ)
        · by_cases hb0 : b = 0
          · subst hb0
            have haM : a = M := by omega
            subst haM
            rw [e2Tip, e1Tip]
          · rw [e2B a b (by omega) hB hb0, e1B a b (by omega) hB hb0]
        · have hC : (M : ℤ) < a + (b.natAbs : ℤ) := by omega
          rw [e2C a b (by omega) hC, e1C a b (by omega) hC]
          exact hI.hstill (a - M) b (by omega)

private lemma inv_pow2 (n : ℕ) (hn : 3 ≤ n) : Inv (2 ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => exact inv_eight
  | succ n hn ih =>
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
    exact inv_double ih

/-! ### Exact counting recurrence: onCount 654 (2 * M - 1) = 4 * onCount 654 (M - 1) + 5 -/

private def ind (t : ℕ) (x y : ℤ) : ℕ :=
  if C t x y then 1 else 0

private noncomputable def box (t : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(t : ℤ)) t ×ˢ Finset.Icc (-(t : ℤ)) t

private noncomputable def east (t : ℕ) : Finset (ℤ × ℤ) :=
  (box t).filter (fun p => (p.2.natAbs : ℤ) < p.1)

private noncomputable def west (t : ℕ) : Finset (ℤ × ℤ) :=
  (box t).filter (fun p => (p.2.natAbs : ℤ) < -p.1)

private lemma onCount_eq_box (t : ℕ) :
    onCount 654 t = ∑ p ∈ box t, ind t p.1 p.2 := by
  unfold onCount box ind C
  rw [Finset.sum_product]
  have hbij : ∀ f : ℤ → ℕ,
      ∑ i ∈ Finset.range (2 * t + 1), f ((i : ℤ) - t) =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) t, f x := by
    intro f
    refine Finset.sum_nbij (fun i : ℕ => (i : ℤ) - t) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ h
      dsimp only at h
      omega
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_Icc] at hx
      refine ⟨(x + t).toNat, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro _ _; rfl
  rw [hbij (fun x => ∑ j ∈ Finset.range (2 * t + 1), if cell 654 t x ((j : ℤ) - t) then 1 else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact hbij (fun y => if cell 654 t x y then 1 else 0)

private lemma west_sum_eq_east_sum (t : ℕ) :
    ∑ p ∈ west t, ind t p.1 p.2 = ∑ p ∈ east t, ind t p.1 p.2 := by
  refine Finset.sum_nbij (fun p : ℤ × ℤ => (-p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [west, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  · intro q hq
    simp only [Finset.mem_coe, east, box, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hq
    refine ⟨(-q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_coe, west, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · simp
  · intro p _
    simp only [ind, C_neg_x]

private lemma onCount_eq_four_east (t : ℕ) :
    onCount 654 t = 1 + 4 * ∑ p ∈ east t, ind t p.1 p.2 := by
  rw [onCount_eq_box]
  set E := east t
  set W := west t
  set N := (box t).filter (fun p => (p.1.natAbs : ℤ) < p.2)
  set S := (box t).filter (fun p => (p.1.natAbs : ℤ) < -p.2)
  set O : Finset (ℤ × ℤ) := {(0, 0)}
  set D := (box t).filter (fun p => p.1.natAbs = p.2.natAbs ∧ p.1 ≠ 0)
  have hsum_eq : ∑ p ∈ box t, ind t p.1 p.2 =
      ∑ p ∈ (O ∪ D ∪ E ∪ W ∪ N ∪ S), ind t p.1 p.2 := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨x, y⟩
    simp only [O, D, E, W, N, S, east, west, box, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hxy : x.natAbs = y.natAbs
      · by_cases hx0 : x = 0
        · left; left; left; left; left; omega
        · left; left; left; left; right; exact ⟨h, hxy, hx0⟩
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rcases lt_or_gt_of_ne (show y ≠ 0 by omega) with hy | hy
          · right; exact ⟨h, by omega⟩
          · left; right; exact ⟨h, by omega⟩
        · rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with hx | hx
          · left; left; right; exact ⟨h, by omega⟩
          · left; left; left; right; exact ⟨h, by omega⟩
    · rintro (((((⟨rfl, rfl⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
      · omega
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
  rw [hsum_eq]
  have hd1 : Disjoint O D := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [O, D, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    subst hp1; exact hp2.2.2 rfl
  have hd2 : Disjoint (O ∪ D) E := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [O, D, E, east, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    rcases hp1 with rfl | ⟨_, h, _⟩ <;> omega
  have hd3 : Disjoint (O ∪ D ∪ E) W := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [O, D, E, W, east, west, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    rcases hp1 with (rfl | ⟨_, h, _⟩) | ⟨_, h⟩ <;> omega
  have hd4 : Disjoint (O ∪ D ∪ E ∪ W) N := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [O, D, E, W, N, east, west, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    rcases hp1 with ((rfl | ⟨_, h, _⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
  have hd5 : Disjoint (O ∪ D ∪ E ∪ W ∪ N) S := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [O, D, E, W, N, S, east, west, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    rcases hp1 with (((rfl | ⟨_, h, _⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
  rw [Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3,
      Finset.sum_union hd2, Finset.sum_union hd1]
  have hO : ∑ p ∈ O, ind t p.1 p.2 = 1 := by
    simp only [O, Finset.sum_singleton, ind, C_origin, ↓reduceIte]
  have hD : ∑ p ∈ D, ind t p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [D, Finset.mem_filter] at hp
    simp [ind, C_diag t p.1 p.2 hp.2.1 hp.2.2]
  have hW : ∑ p ∈ W, ind t p.1 p.2 = ∑ p ∈ E, ind t p.1 p.2 := west_sum_eq_east_sum t
  have hN : ∑ p ∈ N, ind t p.1 p.2 = ∑ p ∈ E, ind t p.1 p.2 := by
    refine Finset.sum_nbij (fun p : ℤ × ℤ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [N, E, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [Finset.mem_coe, E, east, box, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hq
      exact ⟨(q.2, q.1),
        by simp only [Finset.mem_coe, N, box, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]; omega,
        by simp⟩
    · intro p _; simp only [ind, C_swap]
  have hS : ∑ p ∈ S, ind t p.1 p.2 = ∑ p ∈ E, ind t p.1 p.2 := by
    refine Finset.sum_nbij (fun p : ℤ × ℤ => (-p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, E, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (by omega)
    · intro q hq
      simp only [Finset.mem_coe, E, east, box, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hq
      exact ⟨(q.2, -q.1),
        by simp only [Finset.mem_coe, S, box, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]; omega,
        by simp⟩
    · intro p _
      unfold ind
      rw [C_neg_x, C_swap]
  rw [hO, hD, hW, hN, hS]
  omega

private lemma east_double {M : ℕ} (hI : Inv M) :
    ∑ p ∈ east (2 * M - 1), ind (2 * M - 1) p.1 p.2 = onCount 654 (M - 1) + 1 := by
  have hM8 : 8 ≤ M := hI.hM
  have hev := evolve hI (M - 1) (by omega)
  rw [show M + (M - 1) = 2 * M - 1 by omega] at hev
  rcases hev with ⟨eA, eB, eTip, eC⟩
  set P := east (2 * M - 1)
  set PA := P.filter (fun p => p.1 + (p.2.natAbs : ℤ) ≤ (M : ℤ) - 1)
  set PB := P.filter (fun p => p.1 + (p.2.natAbs : ℤ) = (M : ℤ) ∧ p.2 ≠ 0)
  set PC := P.filter (fun p => ((M : ℤ) < p.1 + (p.2.natAbs : ℤ) ∨ (p.1 = (M : ℤ) ∧ p.2 = 0)) ∧
      p.1 + (p.2.natAbs : ℤ) ≤ ((2 * M - 1 : ℕ) : ℤ))
  set PO := P.filter (fun p => ((2 * M - 1 : ℕ) : ℤ) < p.1 + (p.2.natAbs : ℤ))
  have hP : P = PA ∪ PB ∪ PC ∪ PO := by
    ext ⟨x, y⟩
    simp only [PA, PB, PC, PO, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h1 : ((2 * M - 1 : ℕ) : ℤ) < x + (y.natAbs : ℤ)
      · right; exact ⟨h, h1⟩
      · left
        by_cases h2 : x + (y.natAbs : ℤ) ≤ (M : ℤ) - 1
        · left; left; exact ⟨h, h2⟩
        · by_cases h3 : x + (y.natAbs : ℤ) = (M : ℤ)
          · by_cases hy : y = 0
            · right; exact ⟨h, Or.inr ⟨by omega, hy⟩, by omega⟩
            · left; right; exact ⟨h, h3, hy⟩
          · right; exact ⟨h, Or.inl (by omega), by omega⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint PA PB := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [PA, PB, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (PA ∪ PB) PC := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [PA, PB, PC, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h, hy⟩ <;> rcases h2.2.1 with h' | ⟨hx, hy'⟩ <;> omega
  have hd3 : Disjoint (PA ∪ PB ∪ PC) PO := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [PA, PB, PC, PO, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (⟨_, h⟩ | ⟨_, h, _⟩) | ⟨_, _, h⟩ <;> omega
  rw [hP, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  -- 1. PO sum = 0 (lightcone)
  have hPO : ∑ p ∈ PO, ind (2 * M - 1) p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [PO, P, east, Finset.mem_filter] at hp
    simp [ind, C_lightcone (2 * M - 1) p.1 p.2 (by omega)]
  -- 2. PB sum = 0 (Region B)
  have hPB : ∑ p ∈ PB, ind (2 * M - 1) p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [PB, P, east, Finset.mem_filter] at hp
    simp [ind, eB p.1 p.2 hp.1.2 hp.2.1 hp.2.2]
  -- 3. PA sum = (∑ p ∈ east (M - 1), ind (M - 1) p.1 p.2) + 1
  have hPA : ∑ p ∈ PA, ind (2 * M - 1) p.1 p.2 = (∑ p ∈ east (M - 1), ind (M - 1) p.1 p.2) + 1 := by
    have hPA_eq : PA = (east (M - 1)).filter (fun p => p.1 + (p.2.natAbs : ℤ) ≤ (M : ℤ) - 1) := by
      ext ⟨x, y⟩
      simp only [PA, P, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    have heast_eq : ∑ p ∈ east (M - 1), ind (M - 1) p.1 p.2 =
        ∑ p ∈ PA, ind (M - 1) p.1 p.2 := by
      rw [hPA_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [east, Finset.mem_filter] at hp
      split_ifs with h
      · rfl
      · simp [ind, C_lightcone (M - 1) p.1 p.2 (by omega)]
    rw [heast_eq]
    set q1 : ℤ × ℤ := ((M : ℤ) - 4, 0)
    set q2 : ℤ × ℤ := ((M : ℤ) - 2, 0)
    set q3 : ℤ × ℤ := ((M : ℤ) - 3, 0)
    set q4 : ℤ × ℤ := ((M : ℤ) - 4, 1)
    set q5 : ℤ × ℤ := ((M : ℤ) - 4, -1)
    set F : Finset (ℤ × ℤ) := {q1, q2, q3, q4, q5}
    have hF_sub : F ⊆ PA := by
      intro p hp
      simp only [F, q1, q2, q3, q4, q5, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [PA, P, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [← Finset.sum_sdiff hF_sub, ← Finset.sum_sdiff hF_sub]
    have hrest : ∑ p ∈ PA \ F, ind (2 * M - 1) p.1 p.2 = ∑ p ∈ PA \ F, ind (M - 1) p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_sdiff] at hp
      rcases hp with ⟨hpA, hpF⟩
      simp only [PA, P, east, Finset.mem_filter] at hpA
      simp only [F, q1, q2, q3, q4, q5, Finset.mem_insert, Finset.mem_singleton, not_or] at hpF
      unfold ind
      rw [eA p.1 p.2 hpA.1.2 hpA.2]
      by_cases h1 : p.1 = (M : ℤ) - 1 ∧ p.2 = 0
      · rcases h1 with ⟨hx, hy⟩
        rw [hx, hy]
        have htip1 := hI.htip (-1) 0 (by omega) (by omega) (by omega)
        rw [show (M : ℤ) + (-1) = (M : ℤ) - 1 by ring] at htip1
        have hb1 : baseCell 7 (8 + (-1)) 0 = true := by decide
        rw [htip1, hb1, show (M : ℤ) - 1 - M = -1 by ring]
        unfold patchCell
        simp only [and_self, ↓reduceIte, decide_eq_true_eq]
        have hge3 : 3 ≤ M - 1 := by omega
        simp [hge3]
      · have hnc : inChanging (p.1 - M) p.2 = false := by
          unfold inChanging
          simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro ⟨a, b⟩; exact h1 ⟨by omega, b⟩
          · intro ⟨a, b⟩; exact hpF.2.1 (Prod.ext (by omega) b)
          · intro ⟨a, b⟩; exact hpF.2.2.1 (Prod.ext (by omega) b)
          · intro ⟨a, b⟩; exact hpF.1 (Prod.ext (by omega) b)
          · intro ⟨a, b⟩; exact hpF.2.2.2.1 (Prod.ext (by omega) b)
          · intro ⟨a, b⟩; exact hpF.2.2.2.2 (Prod.ext (by omega) b)
        rw [patchCell_not_changing (M - 1) (p.1 - M) p.2 _ hnc]
    have hF_new : ∑ p ∈ F, ind (2 * M - 1) p.1 p.2 = 3 := by
      have hne1 : q1 ∉ ({q2, q3, q4, q5} : Finset (ℤ × ℤ)) := by simp [q1, q2, q3, q4, q5]
      have hne2 : q2 ∉ ({q3, q4, q5} : Finset (ℤ × ℤ)) := by simp [q2, q3, q4, q5]
      have hne3 : q3 ∉ ({q4, q5} : Finset (ℤ × ℤ)) := by simp [q3, q4, q5]
      have hne4 : q4 ∉ ({q5} : Finset (ℤ × ℤ)) := by simp [q4, q5]
      rw [show F = insert q1 (insert q2 (insert q3 (insert q4 {q5}))) from rfl,
          Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
          Finset.sum_insert hne4, Finset.sum_singleton]
      have hq1 : C (2 * M - 1) q1.1 q1.2 = false := by
        rw [eA q1.1 q1.2 (by simp [q1]; omega) (by simp [q1])]
        simp only [q1, show (M : ℤ) - 4 - M = -4 by ring, patchCell]
        simp only [show ¬(-4 : ℤ) = -1 by omega, show ¬(-4 : ℤ) = -2 by omega,
          show ¬(-4 : ℤ) = -3 by omega, false_and, ↓reduceIte, and_self, decide_eq_false_iff_not]
        omega
      have hq2 : C (2 * M - 1) q2.1 q2.2 = false := by
        rw [eA q2.1 q2.2 (by simp [q2]; omega) (by simp [q2])]
        simp only [q2, show (M : ℤ) - 2 - M = -2 by ring, patchCell]
        simp only [show ¬(-2 : ℤ) = -1 by omega, false_and, ↓reduceIte, and_self,
          decide_eq_false_iff_not]
        omega
      have hq3 : C (2 * M - 1) q3.1 q3.2 = true := by
        rw [eA q3.1 q3.2 (by simp [q3]; omega) (by simp [q3])]
        simp only [q3, show (M : ℤ) - 3 - M = -3 by ring, patchCell]
        simp only [show ¬(-3 : ℤ) = -1 by omega, show ¬(-3 : ℤ) = -2 by omega,
          false_and, ↓reduceIte, and_self, decide_eq_true_eq]
        omega
      have hq4 : C (2 * M - 1) q4.1 q4.2 = true := by
        rw [eA q4.1 q4.2 (by simp [q4]; omega) (by simp [q4]; omega)]
        simp only [q4, show (M : ℤ) - 4 - M = -4 by ring, patchCell]
        simp only [show ¬(-4 : ℤ) = -1 by omega, show ¬(-4 : ℤ) = -2 by omega,
          show ¬(-4 : ℤ) = -3 by omega, show ¬(1 : ℤ) = 0 by omega,
          and_false, ↓reduceIte, true_or, and_self, decide_eq_true_eq]
        omega
      have hq5 : C (2 * M - 1) q5.1 q5.2 = true := by
        rw [eA q5.1 q5.2 (by simp [q5]; omega) (by simp [q5]; omega)]
        simp only [q5, show (M : ℤ) - 4 - M = -4 by ring, patchCell]
        simp only [show ¬(-4 : ℤ) = -1 by omega, show ¬(-4 : ℤ) = -2 by omega,
          show ¬(-4 : ℤ) = -3 by omega, show ¬(-1 : ℤ) = 0 by omega,
          and_false, ↓reduceIte, or_true, and_self, decide_eq_true_eq]
        omega
      simp only [ind, hq1, hq2, hq3, hq4, hq5]
      rfl
    have hF_old : ∑ p ∈ F, ind (M - 1) p.1 p.2 = 2 := by
      have hne1 : q1 ∉ ({q2, q3, q4, q5} : Finset (ℤ × ℤ)) := by simp [q1, q2, q3, q4, q5]
      have hne2 : q2 ∉ ({q3, q4, q5} : Finset (ℤ × ℤ)) := by simp [q2, q3, q4, q5]
      have hne3 : q3 ∉ ({q4, q5} : Finset (ℤ × ℤ)) := by simp [q3, q4, q5]
      have hne4 : q4 ∉ ({q5} : Finset (ℤ × ℤ)) := by simp [q4, q5]
      rw [show F = insert q1 (insert q2 (insert q3 (insert q4 {q5}))) from rfl,
          Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
          Finset.sum_insert hne4, Finset.sum_singleton]
      have hq1 : C (M - 1) q1.1 q1.2 = true := by
        have h := hI.htip (-4) 0 (by omega) (by omega) (by omega)
        have hb : baseCell 7 (8 + (-4)) 0 = true := by decide
        simpa [q1, sub_eq_add_neg] using h.trans hb
      have hq2 : C (M - 1) q2.1 q2.2 = true := by
        have h := hI.htip (-2) 0 (by omega) (by omega) (by omega)
        have hb : baseCell 7 (8 + (-2)) 0 = true := by decide
        simpa [q2, sub_eq_add_neg] using h.trans hb
      have hq3 : C (M - 1) q3.1 q3.2 = false := by
        have h := hI.htip (-3) 0 (by omega) (by omega) (by omega)
        have hb : baseCell 7 (8 + (-3)) 0 = false := by decide
        simpa [q3, sub_eq_add_neg] using h.trans hb
      have hq4 : C (M - 1) q4.1 q4.2 = false := by
        have h := hI.htip (-4) 1 (by omega) (by omega) (by omega)
        have hb : baseCell 7 (8 + (-4)) 1 = false := by decide
        simpa [q4, sub_eq_add_neg] using h.trans hb
      have hq5 : C (M - 1) q5.1 q5.2 = false := by
        have h := hI.htip (-4) (-1) (by omega) (by omega) (by omega)
        have hb : baseCell 7 (8 + (-4)) (-1) = false := by decide
        simpa [q5, sub_eq_add_neg] using h.trans hb
      simp only [ind, hq1, hq2, hq3, hq4, hq5]
      rfl
    rw [hrest, hF_new, hF_old]
  -- 4. PC sum + east (M - 1) sum = onCount 654 (M - 1)
  have hPC : ∑ p ∈ PC, ind (2 * M - 1) p.1 p.2 + ∑ p ∈ east (M - 1), ind (M - 1) p.1 p.2 =
      onCount 654 (M - 1) := by
    rw [← west_sum_eq_east_sum (M - 1), onCount_eq_box (M - 1)]
    set Q := (box (M - 1)).filter (fun q =>
      (q.1.natAbs : ℤ) + (q.2.natAbs : ℤ) ≤ ((M - 1 : ℕ) : ℤ) ∧
        (0 < q.1 + (q.2.natAbs : ℤ) ∨ (q.1 = 0 ∧ q.2 = 0)))
    have hPC_eq_Q : ∑ p ∈ PC, ind (2 * M - 1) p.1 p.2 = ∑ q ∈ Q, ind (M - 1) q.1 q.2 := by
      refine Finset.sum_nbij (fun p : ℤ × ℤ => (p.1 - M, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [PC, P, east, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Q, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        rcases hp.2.1 with hgt | ⟨hx, hy⟩ <;> omega
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) h.2
      · intro q hq
        simp only [Finset.mem_coe, Q, box, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hq
        refine ⟨(q.1 + M, q.2), ?_, by simp⟩
        simp only [Finset.mem_coe, PC, P, east, box, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]
        rcases hq.2.2 with hgt | ⟨hx, hy⟩ <;> omega
      · intro p hp
        simp only [PC, P, east, Finset.mem_filter] at hp
        unfold ind
        rcases hp.2.1 with hgt | ⟨hx, hy⟩
        · rw [eC p.1 p.2 hp.1.2 hgt]
        · rw [hx, hy, eTip, show (M : ℤ) - M = 0 by ring, C_origin]
    rw [hPC_eq_Q]
    have hdisj : Disjoint Q (west (M - 1)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Q, west, Finset.mem_filter] at h1 h2
      rcases h1.2.2 with h | ⟨h1', h2'⟩ <;> omega
    rw [← Finset.sum_union hdisj]
    have hsub : Q ∪ west (M - 1) ⊆ box (M - 1) := by
      intro q hq
      simp only [Q, west, Finset.mem_union, Finset.mem_filter] at hq
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rw [← Finset.sum_sdiff hsub]
    have hrem : ∑ q ∈ box (M - 1) \ (Q ∪ west (M - 1)), ind (M - 1) q.1 q.2 = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_sdiff] at hq
      rcases hq with ⟨hqB, hqNot⟩
      simp only [Q, west, Finset.mem_union, Finset.mem_filter, not_or] at hqNot
      by_cases hlc : ((M - 1 : ℕ) : ℤ) < (q.1.natAbs : ℤ) + (q.2.natAbs : ℤ)
      · simp [ind, C_lightcone (M - 1) q.1 q.2 hlc]
      · have hle : (q.1.natAbs : ℤ) + (q.2.natAbs : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by omega
        have hnotW : ¬((q.2.natAbs : ℤ) < -q.1) := fun hw => hqNot.2 ⟨hqB, hw⟩
        have hnotQ : ¬(0 < q.1 + (q.2.natAbs : ℤ) ∨ (q.1 = 0 ∧ q.2 = 0)) := fun h =>
          hqNot.1 ⟨hqB, hle, h⟩
        have hdiag : q.1.natAbs = q.2.natAbs ∧ q.1 ≠ 0 := by omega
        simp [ind, C_diag (M - 1) q.1 q.2 hdiag.1 hdiag.2]
    rw [hrem, zero_add]
  omega

private lemma onCount_double {M : ℕ} (hI : Inv M) :
    onCount 654 (2 * M - 1) = 4 * onCount 654 (M - 1) + 5 := by
  rw [onCount_eq_four_east (2 * M - 1), east_double hI]
  omega

private lemma onCount_seven : onCount 654 7 = 69 := by
  have h1 : onCount 654 7 =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if baseCell 7 ((i : ℤ) - (7 : ℕ)) ((j : ℤ) - (7 : ℕ)) then 1 else 0 := by
    unfold onCount
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := C_eq_base 7 (by omega) ((i : ℤ) - (7 : ℕ)) ((j : ℤ) - (7 : ℕ))
    change (if C 7 ((i : ℤ) - (7 : ℕ)) ((j : ℤ) - (7 : ℕ)) then 1 else 0) = _
    rw [h]
  rw [h1]
  decide

private lemma main_aux :
    ∀ n : ℕ, 3 ≤ n → (a n : ℚ) = (53 * (4 : ℚ) ^ (n - 2) - 5) / 3 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    unfold a
    rw [show 2 ^ 3 - 1 = 7 by norm_num, onCount_seven]
    norm_num
  | succ n hn ih =>
    have hrec : onCount 654 (2 ^ (n + 1) - 1) = 4 * onCount 654 (2 ^ n - 1) + 5 := by
      rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
      exact onCount_double (inv_pow2 n hn)
    have ha_rec : (a (n + 1) : ℚ) = 4 * (a n : ℚ) + 5 := by
      unfold a
      rw [hrec]
      push_cast
      ring
    rw [ha_rec, ih]
    have hexp : n + 1 - 2 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ]
    ring

end A273331Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273331.main :=
  A273331Aux.main_aux
