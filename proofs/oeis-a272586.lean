import OMAStatements.S_oeis_a272586

/-!
Proof of A272586:
1. At odd step t = 2k + 1, the defects of Rule 507 (cells differing from the ON background)
   are in exact bijection with the Ulam-Warburton cellular automaton U(k + 1) (plus the origin
   for k >= 1).
2. At power-of-two times p = 2^m, U(p) satisfies a diamond-freezing and 4-tip invariant,
   yielding an exact doubling decomposition U(2p) from U(p) and the exact count
   3 * |U(2^m)| = 4^(m+1) + 11.
3. Combining (1) and (2) gives a(n) = (11 * 4^n - 12 * 2^n - 8) / 3 for n >= 2, from which
   the linear recurrence and generating function follow algebraically.
-/

namespace A272586Proof

open OMA.S_oeis_a272586

/-! ### Section 1: Ulam-Warburton automaton and basic properties -/

def uwNbrs (f : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (f (x + 1) y).toNat + (f (x - 1) y).toNat + (f x (y + 1)).toNat + (f x (y - 1)).toNat

def U : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => U t x y || decide (uwNbrs (U t) x y = 1)

lemma uwNbrs_congr {f g : ℤ → ℤ → Bool} {x y : ℤ}
    (h1 : f (x + 1) y = g (x + 1) y) (h2 : f (x - 1) y = g (x - 1) y)
    (h3 : f x (y + 1) = g x (y + 1)) (h4 : f x (y - 1) = g x (y - 1)) :
    uwNbrs f x y = uwNbrs g x y := by
  simp only [uwNbrs, h1, h2, h3, h4]

lemma uwNbrs_mono (f g : ℤ → ℤ → Bool) (h : ∀ x y, f x y = true → g x y = true) (x y : ℤ) :
    uwNbrs f x y ≤ uwNbrs g x y := by
  have hle : ∀ a b, (f a b).toNat ≤ (g a b).toNat := fun a b => by
    cases hfab : f a b
    · simp
    · simp [h a b hfab]
  unfold uwNbrs
  linarith [hle (x + 1) y, hle (x - 1) y, hle x (y + 1), hle x (y - 1)]

lemma U_neg_x : ∀ t x y, U t (-x) y = U t x y
  | 0, x, y => by simp [U]
  | t + 1, x, y => by
    simp only [U, U_neg_x t]
    congr 1
    have hnbr : uwNbrs (U t) (-x) y = uwNbrs (U t) x y := by
      unfold uwNbrs
      have h1 : -x + 1 = -(x - 1) := by ring
      have h2 : -x - 1 = -(x + 1) := by ring
      rw [h1, h2, U_neg_x t (x - 1) y, U_neg_x t (x + 1) y, U_neg_x t x (y + 1), U_neg_x t x (y - 1)]
      omega
    rw [hnbr]

lemma U_neg_y : ∀ t x y, U t x (-y) = U t x y
  | 0, x, y => by simp [U]
  | t + 1, x, y => by
    simp only [U, U_neg_y t]
    congr 1
    have hnbr : uwNbrs (U t) x (-y) = uwNbrs (U t) x y := by
      unfold uwNbrs
      have h1 : -y + 1 = -(y - 1) := by ring
      have h2 : -y - 1 = -(y + 1) := by ring
      rw [h1, h2, U_neg_y t (x + 1) y, U_neg_y t (x - 1) y, U_neg_y t x (y - 1), U_neg_y t x (y + 1)]
      omega
    rw [hnbr]

lemma U_swap : ∀ t x y, U t y x = U t x y
  | 0, x, y => by simp [U, and_comm]
  | t + 1, x, y => by
    simp only [U, U_swap t]
    congr 1
    have hnbr : uwNbrs (U t) y x = uwNbrs (U t) x y := by
      unfold uwNbrs
      rw [U_swap t (y + 1) x, U_swap t (y - 1) x, U_swap t y (x + 1), U_swap t y (x - 1)]
      omega
    rw [hnbr]

lemma U_natAbs (t : ℕ) (x y : ℤ) : U t (x.natAbs : ℤ) (y.natAbs : ℤ) = U t x y := by
  have hx : ∀ z : ℤ, U t (z.natAbs : ℤ) y = U t z y := fun z => by
    rcases Int.natAbs_eq z with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [U_neg_x]
  have hy : ∀ z w : ℤ, U t z (w.natAbs : ℤ) = U t z w := fun z w => by
    rcases Int.natAbs_eq w with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [U_neg_y]
  rw [hy, hx]

lemma U_mono {t : ℕ} {x y : ℤ} (h : U t x y = true) : U (t + 1) x y = true := by
  simp [U, h]

lemma U_mono_le {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {x y : ℤ} (h : U t₁ x y = true) : U t₂ x y = true := by
  induction ht with
  | refl => exact h
  | step _ ih => exact U_mono ih

lemma U_zero_zero (t : ℕ) : U t 0 0 = true := by
  induction t with
  | zero => simp [U]
  | succ t ih => exact U_mono ih

lemma U_one_iff (x y : ℤ) : U 1 x y = decide (x.natAbs + y.natAbs ≤ 1) := by
  simp only [U, uwNbrs]
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩; decide
  · by_cases h1 : (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have ha : ¬(x.natAbs + y.natAbs ≤ 1) := by omega
      have hb1 : ¬(x + 1 = 0 ∧ y = 0) := by omega
      have hb2 : ¬(x - 1 = 0 ∧ y = 0) := by omega
      have hb3 : ¬(x = 0 ∧ y + 1 = 0) := by omega
      have hb4 : ¬(x = 0 ∧ y - 1 = 0) := by omega
      simp [h0, ha, hb1, hb2, hb3, hb4]

lemma U_zero_one {t : ℕ} (ht : 1 ≤ t) : U t 0 1 = true := by
  exact U_mono_le ht (by rw [U_one_iff]; decide)

lemma U_diag_false : ∀ t x, x ≠ 0 → U t x x = false
  | 0, x, hx => by simp [U, hx]
  | t + 1, x, hx => by
    simp only [U, U_diag_false t x hx, Bool.false_or, decide_eq_false_iff_not]
    unfold uwNbrs
    rw [U_swap t x (x + 1), U_swap t x (x - 1)]
    omega

lemma U_abs_eq_false (t : ℕ) {x y : ℤ} (hx : x ≠ 0) (heq : x.natAbs = y.natAbs) :
    U t x y = false := by
  rw [← U_natAbs, ← heq]
  exact U_diag_false t (x.natAbs : ℤ) (by omega)

lemma U_support : ∀ t x y, U t x y = true → x.natAbs + y.natAbs ≤ t
  | 0, x, y, h => by
    simp only [U, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | t + 1, x, y, h => by
    simp only [U, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Nat.le_succ_of_le (U_support t x y h)
    · unfold uwNbrs at h
      by_cases h1 : U t (x + 1) y = true
      · have := U_support t (x + 1) y h1; omega
      · by_cases h2 : U t (x - 1) y = true
        · have := U_support t (x - 1) y h2; omega
        · by_cases h3 : U t x (y + 1) = true
          · have := U_support t x (y + 1) h3; omega
          · by_cases h4 : U t x (y - 1) = true
            · have := U_support t x (y - 1) h4; omega
            · simp only [Bool.not_eq_true] at h1 h2 h3 h4
              simp [h1, h2, h3, h4] at h

/-! ### Section 2: Doubling theorem for U(2^m) -/

def UWInv (p : ℕ) : Prop :=
  (∀ u v : ℤ, u.natAbs + v.natAbs = p →
    (U p u v = true ↔ (u = p ∧ v = 0) ∨ (u = -p ∧ v = 0) ∨ (u = 0 ∧ v = p) ∨ (u = 0 ∧ v = -p))) ∧
  (∀ u v : ℤ, u.natAbs + v.natAbs ≤ p → U p u v = false → 2 ≤ uwNbrs (U p) u v)

lemma uw_tip_pred {p : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) : U p 0 ((p : ℤ) - 1) = true := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have htip : U (q + 1) 0 (q + 1 : ℕ) = true := by
    rw [hinv.1 0 (q + 1 : ℕ) (by omega)]
    right; right; left; exact ⟨rfl, by push_cast; ring⟩
  have hnot : U q 0 (q + 1 : ℕ) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    have := U_support q 0 (q + 1 : ℕ) h
    omega
  simp only [U, hnot, Bool.false_or, decide_eq_true_eq] at htip
  have h1 : U q (0 + 1) (q + 1 : ℕ) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q (0 + 1) (q + 1 : ℕ) h; omega
  have h2 : U q (0 - 1) (q + 1 : ℕ) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q (0 - 1) (q + 1 : ℕ) h; omega
  have h3 : U q 0 ((q + 1 : ℕ) + 1) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q 0 ((q + 1 : ℕ) + 1) h; omega
  unfold uwNbrs at htip
  rw [h1, h2, h3] at htip
  have h4 : U q 0 (q : ℤ) = true := by
    cases hval : U q 0 (q : ℤ)
    · have hsub : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by push_cast; ring
      rw [hsub, hval] at htip
      simp at htip
    · rfl
  rw [show ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) by push_cast; ring]
  exact U_mono h4

def uwDouble (p s : ℕ) (u v : ℤ) : Bool :=
  if u.natAbs + v.natAbs ≤ p then U p u v
  else if (v.natAbs : ℤ) < u then U s (u - p) v
  else if (v.natAbs : ℤ) < -u then U s (u + p) v
  else if (u.natAbs : ℤ) < v then U s u (v - p)
  else if (u.natAbs : ℤ) < -v then U s u (v + p)
  else false

lemma uwDouble_neg_x (p s : ℕ) (u v : ℤ) : uwDouble p s (-u) v = uwDouble p s u v := by
  unfold uwDouble
  simp only [Int.natAbs_neg, neg_neg]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_neg_x p u v
  · rw [show -u - (p : ℤ) = -(u + p) by ring, U_neg_x]
  · rw [show -u + (p : ℤ) = -(u - p) by ring, U_neg_x]
  · exact U_neg_x s u (v - p)
  · exact U_neg_x s u (v + p)
  · rfl

lemma uwDouble_neg_y (p s : ℕ) (u v : ℤ) : uwDouble p s u (-v) = uwDouble p s u v := by
  unfold uwDouble
  simp only [Int.natAbs_neg, neg_neg]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_neg_y p u v
  · exact U_neg_y s (u - p) v
  · exact U_neg_y s (u + p) v
  · rw [show -v - (p : ℤ) = -(v + p) by ring, U_neg_y]
  · rw [show -v + (p : ℤ) = -(v - p) by ring, U_neg_y]
  · rfl

lemma uwDouble_swap (p s : ℕ) (u v : ℤ) : uwDouble p s v u = uwDouble p s u v := by
  unfold uwDouble
  have hcomm : v.natAbs + u.natAbs = u.natAbs + v.natAbs := Nat.add_comm _ _
  rw [hcomm]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_swap p u v
  · exact U_swap s u (v - p)
  · exact U_swap s u (v + p)
  · exact U_swap s (u - p) v
  · exact U_swap s (u + p) v
  · rfl

lemma uw_double_east_nbr {p s : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) (hs : s < p)
    {u v u' v' : ℤ}
    (hu : (v.natAbs : ℤ) < u) (hout : p < u.natAbs + v.natAbs)
    (hadj : (u' - u).natAbs + (v' - v).natAbs = 1) :
    uwDouble p s u' v' = U s (u' - p) v' := by
  have hge1 : (v'.natAbs : ℤ) ≤ u' := by omega
  have hge2 : p ≤ u'.natAbs + v'.natAbs := by omega
  by_cases hbound : u'.natAbs + v'.natAbs = p
  · have hle : u'.natAbs + v'.natAbs ≤ p := le_of_eq hbound
    simp only [uwDouble, hle, ↓reduceIte]
    by_cases htip : u' = p ∧ v' = 0
    · rcases htip with ⟨rfl, rfl⟩
      have h1 : U p (p : ℤ) 0 = true := by
        rw [hinv.1 (p : ℤ) 0 (by omega)]; left; exact ⟨rfl, rfl⟩
      rw [h1, sub_self, U_zero_zero]
    · have hfalse : U p u' v' = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        rw [hinv.1 u' v' hbound] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact htip ⟨h1, h2⟩
        · omega
        · omega
        · omega
      have hdiag : U s (u' - p) v' = false := by
        apply U_abs_eq_false s
        · omega
        · omega
      rw [hfalse, hdiag]
  · have hgt : p < u'.natAbs + v'.natAbs := by omega
    by_cases hstr : (v'.natAbs : ℤ) < u'
    · simp only [uwDouble, show ¬(u'.natAbs + v'.natAbs ≤ p) by omega, hstr, ↓reduceIte]
    · have heq : u' = (v'.natAbs : ℤ) := by omega
      have hfalse1 : uwDouble p s u' v' = false := by
        unfold uwDouble
        split_ifs <;> try (exfalso; omega)
        rfl
      have hfalse2 : U s (u' - p) v' = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        have hsup := U_support s (u' - p) v' h
        omega
      rw [hfalse1, hfalse2]

lemma uw_doubling {p : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) :
    ∀ s ≤ p, ∀ u v : ℤ, U (p + s) u v = uwDouble p s u v := by
  intro s hs
  induction s with
  | zero =>
    intro u v
    simp only [Nat.add_zero]
    unfold uwDouble
    split_ifs with h0 h1 h2 h3 h4
    · rfl
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 (u - p) v = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 (u + p) v = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 u (v - p) = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 u (v + p) = false := by simp [U]; omega
      rw [hL, hR]
    · by_contra h; simp only [Bool.not_eq_false] at h
      have := U_support p u v h; omega
  | succ s ih =>
    have hs_lt : s < p := by omega
    have hih := ih (by omega)
    have hcore : ∀ u v : ℤ,
        (u.natAbs + v.natAbs ≤ p ∨ (v.natAbs : ℤ) < u ∨ u.natAbs = v.natAbs) →
        U (p + (s + 1)) u v = uwDouble p (s + 1) u v := by
      intro u v hcase
      rcases hcase with hin | heast | hdiag
      · -- Region 1: inside D(p)
        simp only [uwDouble, hin, ↓reduceIte]
        rw [show p + (s + 1) = (p + s) + 1 by omega]
        cases hup : U p u v
        · have hus : U (p + s) u v = false := by
            rw [hih]; simp [uwDouble, hin, hup]
          have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
            have h1 := hinv.2 u v hin hup
            have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
            omega
          simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
        · exact U_mono_le (by omega) hup
      · -- Region 3: strict East wedge (if outside D(p))
        by_cases hin : u.natAbs + v.natAbs ≤ p
        · simp only [uwDouble, hin, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          cases hup : U p u v
          · have hus : U (p + s) u v = false := by
              rw [hih]; simp [uwDouble, hin, hup]
            have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
              have h1 := hinv.2 u v hin hup
              have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
              omega
            simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
          · exact U_mono_le (by omega) hup
        · have hout : p < u.natAbs + v.natAbs := by omega
          simp only [uwDouble, hin, heast, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          simp only [U]
          have hself : U (p + s) u v = U s (u - p) v := by
            rw [hih]; simp only [uwDouble, hin, heast, ↓reduceIte]
          have hn1 : U (p + s) (u + 1) v = U s (u - p + 1) v := by
            rw [hih, show u - p + 1 = (u + 1) - p by ring]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn2 : U (p + s) (u - 1) v = U s (u - p - 1) v := by
            rw [hih, show u - p - 1 = (u - 1) - p by ring]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn3 : U (p + s) u (v + 1) = U s (u - p) (v + 1) := by
            rw [hih]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn4 : U (p + s) u (v - 1) = U s (u - p) (v - 1) := by
            rw [hih]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          rw [hself]
          congr 1
          have hnbr : uwNbrs (U (p + s)) u v = uwNbrs (U s) (u - p) v := by
            unfold uwNbrs; rw [hn1, hn2, hn3, hn4]
          rw [hnbr]
      · -- Region 2: diagonal u.natAbs = v.natAbs
        by_cases hin : u.natAbs + v.natAbs ≤ p
        · simp only [uwDouble, hin, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          cases hup : U p u v
          · have hus : U (p + s) u v = false := by
              rw [hih]; simp [uwDouble, hin, hup]
            have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
              have h1 := hinv.2 u v hin hup
              have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
              omega
            simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
          · exact U_mono_le (by omega) hup
        · have hu0 : u ≠ 0 := by omega
          have hL : U (p + (s + 1)) u v = false := U_abs_eq_false _ hu0 hdiag
          have hR : uwDouble p (s + 1) u v = false := by
            unfold uwDouble
            split_ifs <;> try (exfalso; omega)
            rfl
          rw [hL, hR]
    intro u v
    by_cases h1 : (v.natAbs : ℤ) < u
    · exact hcore u v (Or.inr (Or.inl h1))
    · by_cases h2 : (v.natAbs : ℤ) < -u
      · rw [← U_neg_x, ← uwDouble_neg_x]
        exact hcore (-u) v (Or.inr (Or.inl h2))
      · by_cases h3 : (u.natAbs : ℤ) < v
        · rw [← U_swap, ← uwDouble_swap]
          exact hcore v u (Or.inr (Or.inl h3))
        · by_cases h4 : (u.natAbs : ℤ) < -v
          · rw [← U_neg_y, ← uwDouble_neg_y, ← U_swap, ← uwDouble_swap]
            exact hcore (-v) u (Or.inr (Or.inl h4))
          · exact hcore u v (Or.inr (Or.inr (by omega)))

lemma uw_inv_double {p : ℕ} (hp : 1 ≤ p) (hpar : p = 1 ∨ 2 ∣ p) (hinv : UWInv p) :
    UWInv (2 * p) := by
  have h2p : ∀ u v : ℤ, U (2 * p) u v = uwDouble p p u v := by
    intro u v
    rw [show 2 * p = p + p by omega]
    exact uw_doubling hp hinv p (le_refl p) u v
  constructor
  · -- Part 1: Tips at |u| + |v| = 2p
    intro u v hsum
    have hout : ¬(u.natAbs + v.natAbs ≤ p) := by omega
    rw [h2p u v]
    have heast_tip : ∀ a b : ℤ, a.natAbs + b.natAbs = 2 * p → (b.natAbs : ℤ) < a →
        (U p (a - p) b = true ↔ a = (2 * p : ℕ) ∧ b = 0) := by
      intro a b hab hlt
      by_cases ha : (p : ℤ) ≤ a
      · have hs : (a - p).natAbs + b.natAbs = p := by omega
        rw [hinv.1 (a - p) b hs]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · rintro ⟨h1, h2⟩; left; omega
      · constructor
        · intro h
          have := U_support p (a - p) b h
          omega
        · intro h; omega
    unfold uwDouble
    simp only [hout, ↓reduceIte]
    split_ifs with h1 h2 h3 h4
    · rw [heast_tip u v hsum h1]; omega
    · have := heast_tip (-u) v (by omega) h2
      rw [show (-u) - p = -(u + p) by ring, U_neg_x] at this
      rw [this]; omega
    · have := heast_tip v u (by omega) h3
      rw [U_swap] at this
      rw [this]; omega
    · have := heast_tip (-v) u (by omega) h4
      rw [show (-v) - p = -(v + p) by ring, U_neg_x, U_swap] at this
      rw [this]; omega
    · simp only [false_iff]
      omega
  · -- Part 2: Frozen diamond |u| + |v| <= 2p
    intro u v hle hfalse
    by_cases hin : u.natAbs + v.natAbs ≤ p
    · have hup : U p u v = false := by
        rw [h2p] at hfalse; simp [uwDouble, hin] at hfalse; exact hfalse
      have h1 := hinv.2 u v hin hup
      have h2 := uwNbrs_mono (U p) (U (2 * p)) (fun a b hab => U_mono_le (by omega : p ≤ 2 * p) hab) u v
      omega
    · -- Outside D(p): reduce by D4 symmetry to either (0 < u = v) or (|v| < u)
      have hcore_diag : ∀ w : ℤ, 0 < w → p < 2 * w.natAbs → 2 * w.natAbs ≤ 2 * p →
          2 ≤ uwNbrs (U (2 * p)) w w := by
        intro w hw hgt hle2
        by_cases hwp : w = p
        · subst hwp
          have hnbr1 : U (2 * p) (p : ℤ) ((p : ℤ) - 1) = true := by
            rw [h2p]
            by_cases hp1 : p = 1
            · subst hp1
              simp only [uwDouble]
              have hle1 : ((1 : ℕ) : ℤ).natAbs + (((1 : ℕ) : ℤ) - 1).natAbs ≤ 1 := by decide
              simp only [hle1, ↓reduceIte]
              rw [U_one_iff]; decide
            · have hout1 : ¬(((p : ℤ)).natAbs + (((p : ℤ) - 1)).natAbs ≤ p) := by omega
              have hlt1 : ((((p : ℤ) - 1)).natAbs : ℤ) < (p : ℤ) := by omega
              simp only [uwDouble, hout1, hlt1, ↓reduceIte, sub_self]
              exact uw_tip_pred hp hinv
          have hnbr2 : U (2 * p) ((p : ℤ) - 1) (p : ℤ) = true := by
            rw [U_swap]; exact hnbr1
          unfold uwNbrs
          rw [hnbr1, hnbr2]
          simp only [Bool.toNat_true]
          omega
        · -- w < p, so p >= 2 and 2 | p, hence 2w >= p + 2
          have hp2 : 2 ≤ p := by omega
          have heven : 2 ∣ p := by
            rcases hpar with rfl | he
            · omega
            · exact he
          have hw2 : p + 2 ≤ 2 * w.natAbs := by
            rcases heven with ⟨q, hq⟩; omega
          -- Consider Q = (w - p, w) on boundary of D(p)
          have hQsum : (w - p).natAbs + w.natAbs = p := by omega
          have hQfalse : U p (w - p) w = false := by
            by_contra h
            simp only [Bool.not_eq_false] at h
            rw [hinv.1 (w - p) w hQsum] at h
            omega
          have hQnbrs : 2 ≤ uwNbrs (U p) (w - p) w := hinv.2 (w - p) w (le_of_eq hQsum) hQfalse
          have hQout1 : U p (w - p - 1) w = false := by
            by_contra h; simp only [Bool.not_eq_false] at h
            have := U_support p (w - p - 1) w h; omega
          have hQout2 : U p (w - p) (w + 1) = false := by
            by_contra h; simp only [Bool.not_eq_false] at h
            have := U_support p (w - p) (w + 1) h; omega
          unfold uwNbrs at hQnbrs
          rw [hQout1, hQout2] at hQnbrs
          have hP1 : U p (w - p) (w - 1) = true := by
            cases hv1 : U p (w - p) (w - 1)
            · cases hv2 : U p (w - p + 1) w <;> simp [hv1, hv2] at hQnbrs
            · rfl
          have hP2 : U p (w - p + 1) w = true := by
            cases hv2 : U p (w - p + 1) w
            · cases hv1 : U p (w - p) (w - 1) <;> simp [hv1, hv2] at hQnbrs
            · rfl
          have hnbr1 : U (2 * p) w (w - 1) = true := by
            rw [h2p]
            have ho : ¬(w.natAbs + (w - 1).natAbs ≤ p) := by omega
            have hl : ((w - 1).natAbs : ℤ) < w := by omega
            simp only [uwDouble, ho, hl, ↓reduceIte]
            exact hP1
          have hnbr2 : U (2 * p) (w - 1) w = true := by
            rw [U_swap]; exact hnbr1
          unfold uwNbrs
          rw [hnbr1, hnbr2]
          simp only [Bool.toNat_true]
          omega
      have hcore_east : ∀ a b : ℤ, p < a.natAbs + b.natAbs → a.natAbs + b.natAbs ≤ 2 * p →
          (b.natAbs : ℤ) < a → U (2 * p) a b = false → 2 ≤ uwNbrs (U (2 * p)) a b := by
        intro a b hout hle2 hlt hfa
        have hxfalse : U p (a - p) b = false := by
          rw [h2p] at hfa
          simp only [uwDouble, show ¬(a.natAbs + b.natAbs ≤ p) by omega, hlt, ↓reduceIte] at hfa
          exact hfa
        have hxle : (a - p).natAbs + b.natAbs ≤ p := by omega
        have hxnbrs : 2 ≤ uwNbrs (U p) (a - p) b := hinv.2 (a - p) b hxle hxfalse
        have htrans : ∀ a' b' : ℤ, (a' - a).natAbs + (b' - b).natAbs = 1 →
            U p (a' - p) b' = true → U (2 * p) a' b' = true := by
          intro a' b' hadj htrue
          have hsup := U_support p (a' - p) b' htrue
          have hge1 : (b'.natAbs : ℤ) ≤ a' := by omega
          have hge2 : p ≤ a'.natAbs + b'.natAbs := by omega
          rw [h2p]
          by_cases hbnd : a'.natAbs + b'.natAbs ≤ p
          · simp only [uwDouble, hbnd, ↓reduceIte]
            have hsum_eq : a'.natAbs + b'.natAbs = p := by omega
            -- Then (a' - p) + |b'| = 0, so |a' - p| = |b'|, hence a' = p ∧ b' = 0
            have hzero : a' = p ∧ b' = 0 := by
              by_contra hne
              have ha0 : a' - p ≠ 0 := by omega
              have hdiag := U_abs_eq_false p ha0 (by omega : (a' - p).natAbs = b'.natAbs)
              rw [hdiag] at htrue; exact Bool.false_ne_true htrue
            rcases hzero with ⟨rfl, rfl⟩
            rw [hinv.1 (p : ℤ) 0 (by omega)]; left; exact ⟨rfl, rfl⟩
          · by_cases hstr : (b'.natAbs : ℤ) < a'
            · simp only [uwDouble, hbnd, hstr, ↓reduceIte]; exact htrue
            · -- Hit diagonal a' = |b'|, so |a' - p| + |b'| >= p, hence = p and must be tip (0, ±p)
              exfalso
              have hsum_x : (a' - p).natAbs + b'.natAbs = p := by omega
              rw [hinv.1 (a' - p) b' hsum_x] at htrue
              rcases htrue with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · omega
              · omega
              · -- (a' - p, b') = (0, p), so (a', b') = (p, p); only adjacent cell in east wedge inside D(2p) is (p, p - 1)
                have hab : a = p ∧ b = (p : ℤ) - 1 := by omega
                rcases hab with ⟨rfl, rfl⟩
                have htp := uw_tip_pred hp hinv
                rw [sub_self, htp] at hxfalse
                exact Bool.noConfusion hxfalse
              · -- (a' - p, b') = (0, -p), so (a', b') = (p, -p); only adjacent cell is (p, -(p - 1))
                have hab : a = p ∧ b = -((p : ℤ) - 1) := by omega
                rcases hab with ⟨rfl, rfl⟩
                have htp : U p 0 (-((p : ℤ) - 1)) = true := by
                  rw [U_neg_y]; exact uw_tip_pred hp hinv
                rw [sub_self, htp] at hxfalse
                exact Bool.noConfusion hxfalse
        have hstep : ∀ a' b' : ℤ, (a' - a).natAbs + (b' - b).natAbs = 1 →
            (U p (a' - p) b').toNat ≤ (U (2 * p) a' b').toNat := fun a' b' hadj => by
          cases hv : U p (a' - p) b'
          · simp
          · simp [htrans a' b' hadj hv]
        unfold uwNbrs at hxnbrs ⊢
        have h1 := hstep (a + 1) b (by omega)
        have h2 := hstep (a - 1) b (by omega)
        have h3 := hstep a (b + 1) (by omega)
        have h4 := hstep a (b - 1) (by omega)
        rw [show a + 1 - p = a - p + 1 by ring] at h1
        rw [show a - 1 - p = a - p - 1 by ring] at h2
        omega
      -- Dispatch all 4 wedges and 4 diagonal rays using D4 symmetry
      have hnbr_neg_x : ∀ a b : ℤ, uwNbrs (U (2 * p)) (-a) b = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [show -a + 1 = -(a - 1) by ring, show -a - 1 = -(a + 1) by ring,
          U_neg_x, U_neg_x, U_neg_x, U_neg_x]; omega
      have hnbr_neg_y : ∀ a b : ℤ, uwNbrs (U (2 * p)) a (-b) = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [show -b + 1 = -(b - 1) by ring, show -b - 1 = -(b + 1) by ring,
          U_neg_y, U_neg_y, U_neg_y, U_neg_y]; omega
      have hnbr_swap : ∀ a b : ℤ, uwNbrs (U (2 * p)) b a = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [U_swap (2 * p) (b + 1) a, U_swap (2 * p) (b - 1) a,
          U_swap (2 * p) b (a + 1), U_swap (2 * p) b (a - 1)]; omega
      by_cases h1 : (v.natAbs : ℤ) < u
      · exact hcore_east u v (by omega) hle h1 hfalse
      · by_cases h2 : (v.natAbs : ℤ) < -u
        · rw [← hnbr_neg_x]
          exact hcore_east (-u) v (by omega) (by omega) h2 (by rw [U_neg_x]; exact hfalse)
        · by_cases h3 : (u.natAbs : ℤ) < v
          · rw [← hnbr_swap]
            exact hcore_east v u (by omega) (by omega) h3 (by rw [U_swap]; exact hfalse)
          · by_cases h4 : (u.natAbs : ℤ) < -v
            · rw [← hnbr_neg_y, ← hnbr_swap]
              exact hcore_east (-v) u (by omega) (by omega) h4 (by rw [U_swap, U_neg_y]; exact hfalse)
            · -- Diagonal: u.natAbs = v.natAbs > 0
              have heq : u.natAbs = v.natAbs := by omega
              have hu_pos : 0 < (u.natAbs : ℤ) := by omega
              have hnat : uwNbrs (U (2 * p)) (u.natAbs : ℤ) (v.natAbs : ℤ) = uwNbrs (U (2 * p)) u v := by
                have hx : ∀ a b : ℤ, uwNbrs (U (2 * p)) (a.natAbs : ℤ) b = uwNbrs (U (2 * p)) a b := fun a b => by
                  rcases Int.natAbs_eq a with h | h
                  · rw [← h]
                  · conv_rhs => rw [h]; rw [hnbr_neg_x]
                have hy : ∀ a b : ℤ, uwNbrs (U (2 * p)) a (b.natAbs : ℤ) = uwNbrs (U (2 * p)) a b := fun a b => by
                  rcases Int.natAbs_eq b with h | h
                  · rw [← h]
                  · conv_rhs => rw [h]; rw [hnbr_neg_y]
                rw [hy, hx]
              rw [← hnat, ← heq]
              exact hcore_diag (u.natAbs : ℤ) hu_pos (by omega) (by omega)

theorem uw_inv_pow2 : ∀ m : ℕ, UWInv (2 ^ m)
  | 0 => by
    constructor
    · intro u v hsum
      rw [show (2 : ℕ) ^ 0 = 1 by norm_num] at hsum ⊢
      rw [U_one_iff]
      simp only [hsum, le_refl, decide_true, true_iff]
      omega
    · intro u v hle hfalse
      rw [show (2 : ℕ) ^ 0 = 1 by norm_num] at hle hfalse ⊢
      rw [U_one_iff] at hfalse
      simp only [decide_eq_false_iff_not] at hfalse
      omega
  | m + 1 => by
    rw [pow_succ']
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpar : 2 ^ m = 1 ∨ 2 ∣ 2 ^ m := by
      cases m with
      | zero => left; rfl
      | succ k => right; rw [pow_succ']; exact dvd_mul_right 2 _
    exact uw_inv_double hp hpar (uw_inv_pow2 m)

/-! ### Section 3: Exact cardinality of U(2^m) -/

noncomputable def box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)

noncomputable def uwSet (t : ℕ) : Finset (ℤ × ℤ) :=
  (box t).filter (fun q => U t q.1 q.2)

lemma mem_box_iff (R : ℕ) (q : ℤ × ℤ) :
    q ∈ box R ↔ -(R : ℤ) ≤ q.1 ∧ q.1 ≤ R ∧ -(R : ℤ) ≤ q.2 ∧ q.2 ≤ R := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma mem_uwSet_iff (t : ℕ) (q : ℤ × ℤ) : q ∈ uwSet t ↔ U t q.1 q.2 = true := by
  simp only [uwSet, Finset.mem_filter, mem_box_iff, and_iff_right_iff_imp]
  intro h
  have := U_support t q.1 q.2 h
  omega

lemma uwSet_card_one : (uwSet 1).card = 5 := by
  have heq : uwSet 1 = ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [mem_uwSet_iff, U_one_iff, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [heq]
  decide

lemma uwSet_card_double {p : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) :
    (uwSet (2 * p)).card + 11 = 4 * (uwSet p).card := by
  have h2p : ∀ u v : ℤ, U (2 * p) u v = uwDouble p p u v := by
    intro u v; rw [show 2 * p = p + p by omega]; exact uw_doubling hp hinv p (le_refl p) u v
  -- Partition uwSet p into {(0, 0)} and 4 open diagonal wedges
  let WE := (uwSet p).filter (fun q => (q.2.natAbs : ℤ) < q.1)
  let WW := (uwSet p).filter (fun q => (q.2.natAbs : ℤ) < -q.1)
  let WN := (uwSet p).filter (fun q => (q.1.natAbs : ℤ) < q.2)
  let WS := (uwSet p).filter (fun q => (q.1.natAbs : ℤ) < -q.2)
  have hWW : WW.card = WE.card := by
    refine Finset.card_bij (fun q _ => (-q.1, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [WW, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [WW, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp only [neg_neg]; exact hq.2⟩
  have hWN : WN.card = WE.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [WN, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [WN, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, hq.2⟩
  have hWS : WS.card = WE.card := by
    refine Finset.card_bij (fun q _ => (-q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [WS, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x, U_swap]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(q.2, -q.1), ?_, by simp⟩
      simp only [WS, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_y, U_swap]; exact hq.1, by simp only [neg_neg]; exact hq.2⟩
  have hpart_p : uwSet p = {(0, 0)} ∪ (WE ∪ WW ∪ WN ∪ WS) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, WE, WW, WN, WS, mem_uwSet_iff]
    constructor
    · intro hq
      by_cases h0 : q = (0, 0)
      · left; exact h0
      · right
        have hne : q.1.natAbs ≠ q.2.natAbs := by
          intro heq
          have hx0 : q.1 ≠ 0 := by intro h; apply h0; ext <;> omega
          have := U_abs_eq_false p hx0 heq
          rw [this] at hq; exact Bool.false_ne_true hq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hq, by omega⟩
          · right; exact ⟨hq, by omega⟩
        · by_cases hx : 0 < q.1
          · left; left; left; exact ⟨hq, by omega⟩
          · left; left; right; exact ⟨hq, by omega⟩
    · rintro (rfl | ((((h | h) | h) | h)))
      · exact U_zero_zero p
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
  have hcard_p : (uwSet p).card = 4 * WE.card + 1 := by
    rw [hpart_p]
    have hd1 : Disjoint ({(0, 0)} : Finset (ℤ × ℤ)) (WE ∪ WW ∪ WN ∪ WS) := by
      simp [WE, WW, WN, WS]
    have hd2 : Disjoint (WE ∪ WW ∪ WN) WS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WW, WN, WS]
      rintro q (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)) ⟨_, h'⟩ <;> omega
    have hd3 : Disjoint (WE ∪ WW) WN := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WW, WN]
      rintro q (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> omega
    have hd4 : Disjoint WE WW := by
      simp only [Finset.disjoint_left, Finset.mem_filter, WE, WW]
      rintro q ⟨_, h⟩ ⟨_, h'⟩; omega
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
      Finset.card_singleton, hWW, hWN, hWS]
    omega
  -- Partition uwSet (2 * p) into uwSet p and 4 outer wedges OE, OW, ON, OS
  let OE := (uwSet (2 * p)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.2.natAbs : ℤ) < q.1)
  let OW := (uwSet (2 * p)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.2.natAbs : ℤ) < -q.1)
  let ON := (uwSet (2 * p)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.1.natAbs : ℤ) < q.2)
  let OS := (uwSet (2 * p)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.1.natAbs : ℤ) < -q.2)
  have hOW : OW.card = OE.card := by
    refine Finset.card_bij (fun q _ => (-q.1, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [OW, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp [hq.2.1], hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [OW, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp [hq.2.1], by simp only [neg_neg]; exact hq.2.2⟩
  have hON : ON.card = OE.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [ON, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, by omega, hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [ON, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, by omega, hq.2.2⟩
  have hOS : OS.card = OE.card := by
    refine Finset.card_bij (fun q _ => (-q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [OS, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x, U_swap]; exact hq.1, by omega, hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(q.2, -q.1), ?_, by simp⟩
      simp only [OS, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_y, U_swap]; exact hq.1, by omega, by simp only [neg_neg]; exact hq.2.2⟩
  have hpart_2p : uwSet (2 * p) = uwSet p ∪ (OE ∪ OW ∪ ON ∪ OS) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS, mem_uwSet_iff]
    constructor
    · intro hq
      by_cases hin : q.1.natAbs + q.2.natAbs ≤ p
      · left; rw [h2p] at hq; simp [uwDouble, hin] at hq; exact hq
      · right
        have hout : p < q.1.natAbs + q.2.natAbs := by omega
        have hne : q.1.natAbs ≠ q.2.natAbs := by
          intro heq
          have hx0 : q.1 ≠ 0 := by omega
          have := U_abs_eq_false (2 * p) hx0 heq
          rw [this] at hq; exact Bool.false_ne_true hq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hq, hout, by omega⟩
          · right; exact ⟨hq, hout, by omega⟩
        · by_cases hx : 0 < q.1
          · left; left; left; exact ⟨hq, hout, by omega⟩
          · left; left; right; exact ⟨hq, hout, by omega⟩
    · rintro (h | ((((h | h) | h) | h)))
      · exact U_mono_le (by omega) h
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
  have hcard_2p : (uwSet (2 * p)).card = (uwSet p).card + 4 * OE.card := by
    rw [hpart_2p]
    have hd1 : Disjoint (uwSet p) (OE ∪ OW ∪ ON ∪ OS) := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS, mem_uwSet_iff]
      intro q hq h
      have hsup := U_support p q.1 q.2 hq
      rcases h with (((⟨_, h, _⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩) <;> omega
    have hd2 : Disjoint (OE ∪ OW ∪ ON) OS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS]
      rintro q (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)) ⟨_, _, h'⟩ <;> omega
    have hd3 : Disjoint (OE ∪ OW) ON := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON]
      rintro q (⟨_, _, h⟩ | ⟨_, _, h⟩) ⟨_, _, h'⟩ <;> omega
    have hd4 : Disjoint OE OW := by
      simp only [Finset.disjoint_left, Finset.mem_filter, OE, OW]
      rintro q ⟨_, _, h⟩ ⟨_, _, h'⟩; omega
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
      hOW, hON, hOS]
    omega
  -- Bijection between (WE ∪ WN ∪ WS) \ {(0, p), (0, -p)} and OE via (x, y) ↦ (x + p, y)
  let S3 := (WE ∪ WN ∪ WS) \ {(0, (p : ℤ)), (0, -(p : ℤ))}
  have hOE : OE.card = S3.card := by
    symm
    refine Finset.card_bij (fun q _ => (q.1 + p, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [S3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, WE, WN, WS, mem_uwSet_iff] at hq
      rcases hq with ⟨h3, hnt⟩
      have hU : U p q.1 q.2 = true := by
        rcases h3 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hsup := U_support p q.1 q.2 hU
      have hpos : 0 < q.1 + (q.2.natAbs : ℤ) := by
        rcases h3 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
      have hout : p < (q.1 + p).natAbs + q.2.natAbs := by omega
      have hlt : (q.2.natAbs : ℤ) < q.1 + p := by
        by_contra hle
        have heq : q.1.natAbs + q.2.natAbs = p := by omega
        rw [hinv.1 q.1 q.2 heq] at hU
        rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · apply hnt; left; ext <;> assumption
        · apply hnt; right; ext <;> assumption
      simp only [OE, Finset.mem_filter, mem_uwSet_iff]
      refine ⟨?_, hout, hlt⟩
      rw [h2p]; simp only [uwDouble, show ¬((q.1 + p).natAbs + q.2.natAbs ≤ p) by omega, hlt,
        ↓reduceIte, add_sub_cancel_right]
      exact hU
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      simp only [OE, Finset.mem_filter, mem_uwSet_iff] at hq
      rcases hq with ⟨hU2, hout, hlt⟩
      rw [h2p] at hU2
      simp only [uwDouble, show ¬(q.1.natAbs + q.2.natAbs ≤ p) by omega, hlt, ↓reduceIte] at hU2
      refine ⟨(q.1 - p, q.2), ?_, by ext <;> [ring; rfl]⟩
      have hne : (q.1 - p).natAbs ≠ q.2.natAbs := by
        intro heq
        have hx0 : q.1 - p ≠ 0 := by omega
        have := U_abs_eq_false p hx0 heq
        rw [this] at hU2; exact Bool.false_ne_true hU2
      simp only [S3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, WE, WN, WS, mem_uwSet_iff]
      refine ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h1 | h2
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hU2, by omega⟩
          · right; exact ⟨hU2, by omega⟩
        · left; left; exact ⟨hU2, by omega⟩
      · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> omega
  have hS3 : S3.card + 2 = 3 * WE.card := by
    have hsub : ({(0, (p : ℤ)), (0, -(p : ℤ))} : Finset (ℤ × ℤ)) ⊆ WE ∪ WN ∪ WS := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_union, Finset.mem_filter, WE, WN, WS, mem_uwSet_iff]
      rcases hq with rfl | rfl
      · left; right
        exact ⟨by rw [hinv.1 0 (p : ℤ) (by omega)]; right; right; left; exact ⟨rfl, rfl⟩, by omega⟩
      · right
        exact ⟨by rw [hinv.1 0 (-(p : ℤ)) (by omega)]; right; right; right; exact ⟨rfl, rfl⟩, by omega⟩
    have hpair : ({(0, (p : ℤ)), (0, -(p : ℤ))} : Finset (ℤ × ℤ)).card = 2 := by
      rw [Finset.card_pair]
      intro h; simp only [Prod.mk.injEq] at h; omega
    have hd_wn : Disjoint (WE ∪ WN) WS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WN, WS]
      rintro q (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> omega
    have hd_we : Disjoint WE WN := by
      simp only [Finset.disjoint_left, Finset.mem_filter, WE, WN]
      rintro q ⟨_, h⟩ ⟨_, h'⟩; omega
    have hu3 : (WE ∪ WN ∪ WS).card = 3 * WE.card := by
      rw [Finset.card_union_of_disjoint hd_wn, Finset.card_union_of_disjoint hd_we, hWN, hWS]
      omega
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [hpair, hu3] at this
    exact this
  omega

theorem uwSet_card_pow2 : ∀ m : ℕ, 3 * (uwSet (2 ^ m)).card = 4 ^ (m + 1) + 11
  | 0 => by rw [pow_zero, uwSet_card_one]; norm_num
  | m + 1 => by
    rw [pow_succ']
    have h := uwSet_card_double (Nat.one_le_two_pow (n := m)) (uw_inv_pow2 m)
    have ih := uwSet_card_pow2 m
    rw [show 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) by ring]
    omega

/-! ### Section 4: Exact bijection between Rule 507 and Ulam-Warburton -/

lemma testBit_507_not (c a b d e : Bool) :
    (!((507 : ℕ).testBit (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat)))) =
      ((!c && decide (a.toNat + b.toNat + d.toNat + e.toNat = 1)) ||
       (c && a && b && d && e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

lemma testBit_507_of_not (dc da db dd de : Bool) :
    (507 : ℕ).testBit ((!dc).toNat + 2 * ((!da).toNat + (!db).toNat + (!dd).toNat + (!de).toNat)) =
      ((!dc && (da || db || dd || de)) ||
       (dc && !decide (da.toNat + db.toNat + dd.toNat + de.toNat = 3))) := by
  cases dc <;> cases da <;> cases db <;> cases dd <;> cases de <;> decide

lemma bool_four_or_ne_one (p q r s : Bool) :
    (p || r).toNat + (q || s).toNat + (p || q).toNat + (r || s).toNat ≠ 1 := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

def dOdd (k : ℕ) (i j : ℤ) : Bool :=
  if i = 0 ∧ j = 0 then decide (1 ≤ k)
  else if i.natAbs % 2 = 0 ∧ j.natAbs % 2 = 1 ∧ i.natAbs < j.natAbs then
    U (k + 1) (i.natAbs / 2 : ℕ) ((j.natAbs + 1) / 2 : ℕ)
  else if j.natAbs % 2 = 0 ∧ i.natAbs % 2 = 1 ∧ j.natAbs < i.natAbs then
    U (k + 1) (j.natAbs / 2 : ℕ) ((i.natAbs + 1) / 2 : ℕ)
  else false

def dEven (k : ℕ) (i j : ℤ) : Bool :=
  if (i.natAbs + j.natAbs) % 2 = 1 then dOdd k i j
  else decide (i = 0 ∧ j = 0) ||
    dOdd k (i + 1) j || dOdd k (i - 1) j || dOdd k i (j + 1) || dOdd k i (j - 1)

lemma dOdd_neg_x (k : ℕ) (i j : ℤ) : dOdd k (-i) j = dOdd k i j := by
  simp [dOdd]

lemma dOdd_neg_y (k : ℕ) (i j : ℤ) : dOdd k i (-j) = dOdd k i j := by
  simp [dOdd]

lemma dOdd_swap (k : ℕ) (i j : ℤ) : dOdd k j i = dOdd k i j := by
  unfold dOdd
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals try (exfalso; omega)
  all_goals rfl

lemma dEven_neg_x (k : ℕ) (i j : ℤ) : dEven k (-i) j = dEven k i j := by
  unfold dEven
  simp only [Int.natAbs_neg, neg_eq_zero]
  split_ifs
  · exact dOdd_neg_x k i j
  · rw [show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
      dOdd_neg_x, dOdd_neg_x, dOdd_neg_x, dOdd_neg_x]
    cases decide (i = 0 ∧ j = 0) <;> cases dOdd k (i + 1) j <;> cases dOdd k (i - 1) j <;>
      cases dOdd k i (j + 1) <;> cases dOdd k i (j - 1) <;> decide

lemma dEven_neg_y (k : ℕ) (i j : ℤ) : dEven k i (-j) = dEven k i j := by
  unfold dEven
  simp only [Int.natAbs_neg, neg_eq_zero]
  split_ifs
  · exact dOdd_neg_y k i j
  · rw [show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
      dOdd_neg_y, dOdd_neg_y, dOdd_neg_y, dOdd_neg_y]
    cases decide (i = 0 ∧ j = 0) <;> cases dOdd k (i + 1) j <;> cases dOdd k (i - 1) j <;>
      cases dOdd k i (j + 1) <;> cases dOdd k i (j - 1) <;> decide

lemma dEven_swap (k : ℕ) (i j : ℤ) : dEven k j i = dEven k i j := by
  unfold dEven
  rw [Nat.add_comm j.natAbs i.natAbs]
  split_ifs
  · exact dOdd_swap k i j
  · have h0 : decide (j = 0 ∧ i = 0) = decide (i = 0 ∧ j = 0) := by simp [and_comm]
    rw [h0, dOdd_swap k i (j + 1), dOdd_swap k i (j - 1),
      dOdd_swap k (i + 1) j, dOdd_swap k (i - 1) j]
    cases decide (i = 0 ∧ j = 0) <;> cases dOdd k (i + 1) j <;> cases dOdd k (i - 1) j <;>
      cases dOdd k i (j + 1) <;> cases dOdd k i (j - 1) <;> decide

lemma dOdd_axis_one (k : ℕ) :
    dOdd k 1 0 = true ∧ dOdd k (-1) 0 = true ∧ dOdd k 0 1 = true ∧ dOdd k 0 (-1) = true := by
  have h01 : dOdd k 0 1 = true := by
    simp only [dOdd]
    have : U (k + 1) 0 1 = true := U_zero_one (by omega)
    simpa using this
  refine ⟨?_, ?_, h01, ?_⟩
  · rw [dOdd_swap]; exact h01
  · rw [dOdd_neg_x, dOdd_swap]; exact h01
  · rw [dOdd_neg_y]; exact h01

lemma dOdd_even_parity_false (k : ℕ) {i j : ℤ}
    (he : (i.natAbs + j.natAbs) % 2 = 0) (hne : ¬(i = 0 ∧ j = 0)) :
    dOdd k i j = false := by
  unfold dOdd
  split_ifs <;> try (exfalso; omega)
  rfl

lemma dOdd_eval_nat (k a b : ℕ) (hab : a ≤ b) :
    dOdd k (2 * a : ℕ) (2 * b + 1 : ℕ) = U (k + 1) (a : ℤ) ((b + 1 : ℕ) : ℤ) := by
  unfold dOdd
  have h0 : ¬(((2 * a : ℕ) : ℤ) = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) = 0) := by omega
  have h1 : ((2 * a : ℕ) : ℤ).natAbs % 2 = 0 ∧ ((2 * b + 1 : ℕ) : ℤ).natAbs % 2 = 1 ∧
      ((2 * a : ℕ) : ℤ).natAbs < ((2 * b + 1 : ℕ) : ℤ).natAbs := by omega
  rw [if_neg h0, if_pos h1]
  have ha : ((2 * a : ℕ) : ℤ).natAbs / 2 = a := by omega
  have hb : (((2 * b + 1 : ℕ) : ℤ).natAbs + 1) / 2 = b + 1 := by omega
  rw [ha, hb]

lemma dOdd_eval_odd_even_false (k : ℕ) (i j : ℤ)
    (hi : i.natAbs % 2 = 1) (hj : j.natAbs % 2 = 0) (hlt : i.natAbs < j.natAbs) :
    dOdd k i j = false := by
  unfold dOdd
  split_ifs <;> try (exfalso; omega)
  rfl

lemma cell_507_one (i j : ℤ) : cell 507 1 i j = !dOdd 0 i j := by
  have h0 : cell 507 1 i j = !(!(cell 507 1 i j)) := by cases cell 507 1 i j <;> rfl
  rw [h0]
  congr 1
  simp only [cell]
  rw [testBit_507_not]
  by_cases h00 : i = 0 ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩; decide
  · by_cases h1 : (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := (dOdd_axis_one 0).1; rw [this]; decide
      · have := (dOdd_axis_one 0).2.1; rw [this]; decide
      · have := (dOdd_axis_one 0).2.2.1; rw [this]; decide
      · have := (dOdd_axis_one 0).2.2.2; rw [this]; decide
    · have hb1 : ¬(i + 1 = 0 ∧ j = 0) := by omega
      have hb2 : ¬(i - 1 = 0 ∧ j = 0) := by omega
      have hb3 : ¬(i = 0 ∧ j + 1 = 0) := by omega
      have hb4 : ¬(i = 0 ∧ j - 1 = 0) := by omega
      have hL : ((!decide (i = 0 ∧ j = 0) &&
          decide ((decide (i + 1 = 0 ∧ j = 0)).toNat + (decide (i - 1 = 0 ∧ j = 0)).toNat +
            (decide (i = 0 ∧ j + 1 = 0)).toNat + (decide (i = 0 ∧ j - 1 = 0)).toNat = 1)) ||
          (decide (i = 0 ∧ j = 0) && decide (i + 1 = 0 ∧ j = 0) && decide (i - 1 = 0 ∧ j = 0) &&
            decide (i = 0 ∧ j + 1 = 0) && decide (i = 0 ∧ j - 1 = 0))) = false := by
        simp [h00, hb1, hb2, hb3, hb4]
      rw [hL]
      symm
      unfold dOdd
      rw [if_neg h00]
      split_ifs with c1 c2
      · rw [U_one_iff]; simp only [decide_eq_false_iff_not]; omega
      · rw [U_one_iff]; simp only [decide_eq_false_iff_not]; omega
      · rfl

lemma cell_507_odd_to_even (k t : ℕ) (h : ∀ i j, cell 507 t i j = !dOdd k i j) (i j : ℤ) :
    cell 507 (t + 1) i j = dEven k i j := by
  simp only [cell, h]
  rw [testBit_507_of_not]
  have hax := dOdd_axis_one k
  by_cases hp : (i.natAbs + j.natAbs) % 2 = 1
  · simp only [dEven, hp, ↓reduceIte]
    have hpe1 : ((i + 1).natAbs + j.natAbs) % 2 = 0 := by omega
    have hpe2 : ((i - 1).natAbs + j.natAbs) % 2 = 0 := by omega
    have hpe3 : (i.natAbs + (j + 1).natAbs) % 2 = 0 := by omega
    have hpe4 : (i.natAbs + (j - 1).natAbs) % 2 = 0 := by omega
    by_cases h1 : (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hax.1, dOdd_even_parity_false k hpe1 (by omega),
          dOdd_even_parity_false k hpe3 (by omega), dOdd_even_parity_false k hpe4 (by omega)]
        cases dOdd k (1 - 1) 0 <;> decide
      · rw [hax.2.1, dOdd_even_parity_false k hpe2 (by omega),
          dOdd_even_parity_false k hpe3 (by omega), dOdd_even_parity_false k hpe4 (by omega)]
        cases dOdd k (-1 + 1) 0 <;> decide
      · rw [hax.2.2.1, dOdd_even_parity_false k hpe1 (by omega),
          dOdd_even_parity_false k hpe2 (by omega), dOdd_even_parity_false k hpe3 (by omega)]
        cases dOdd k 0 (1 - 1) <;> decide
      · rw [hax.2.2.2, dOdd_even_parity_false k hpe1 (by omega),
          dOdd_even_parity_false k hpe2 (by omega), dOdd_even_parity_false k hpe4 (by omega)]
        cases dOdd k 0 (-1 + 1) <;> decide
    · rw [dOdd_even_parity_false k hpe1 (by omega),
        dOdd_even_parity_false k hpe2 (by omega),
        dOdd_even_parity_false k hpe3 (by omega),
        dOdd_even_parity_false k hpe4 (by omega)]
      cases dOdd k i j <;> decide
  · have hpe : (i.natAbs + j.natAbs) % 2 = 0 := by omega
    simp only [dEven, hp, ↓reduceIte]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [zero_add, zero_sub, hax.1, hax.2.1, hax.2.2.1, hax.2.2.2, and_self, decide_true,
        Bool.true_or]
      cases dOdd k 0 0 <;> decide
    · rw [dOdd_even_parity_false k hpe h0]
      simp [h0]

lemma cell_507_even_to_odd (k t : ℕ) (h : ∀ i j, cell 507 t i j = dEven k i j) (i j : ℤ) :
    cell 507 (t + 1) i j = !dOdd (k + 1) i j := by
  have hnot : cell 507 (t + 1) i j = !(!(cell 507 (t + 1) i j)) := by
    cases cell 507 (t + 1) i j <;> rfl
  rw [hnot]
  congr 1
  simp only [cell, h]
  rw [testBit_507_not]
  -- Define the RHS expression and prove its D4 symmetry so we reduce to 0 <= i <= j
  let rhs (x y : ℤ) : Bool :=
    (!dEven k x y && decide ((dEven k (x + 1) y).toNat + (dEven k (x - 1) y).toNat +
      (dEven k x (y + 1)).toNat + (dEven k x (y - 1)).toNat = 1)) ||
    (dEven k x y && dEven k (x + 1) y && dEven k (x - 1) y && dEven k x (y + 1) && dEven k x (y - 1))
  change rhs i j = dOdd (k + 1) i j
  have hrhs_neg_x : ∀ x y, rhs (-x) y = rhs x y := fun x y => by
    simp only [rhs, dEven_neg_x]
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring,
      dEven_neg_x, dEven_neg_x]
    cases dEven k x y <;> cases dEven k (x + 1) y <;> cases dEven k (x - 1) y <;>
      cases dEven k x (y + 1) <;> cases dEven k x (y - 1) <;> decide
  have hrhs_neg_y : ∀ x y, rhs x (-y) = rhs x y := fun x y => by
    simp only [rhs, dEven_neg_y]
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring,
      dEven_neg_y, dEven_neg_y]
    cases dEven k x y <;> cases dEven k (x + 1) y <;> cases dEven k (x - 1) y <;>
      cases dEven k x (y + 1) <;> cases dEven k x (y - 1) <;> decide
  have hrhs_swap : ∀ x y, rhs y x = rhs x y := fun x y => by
    simp only [rhs]
    rw [dEven_swap k x y, dEven_swap k x (y + 1), dEven_swap k x (y - 1),
      dEven_swap k (x + 1) y, dEven_swap k (x - 1) y]
    cases dEven k x y <;> cases dEven k (x + 1) y <;> cases dEven k (x - 1) y <;>
      cases dEven k x (y + 1) <;> cases dEven k x (y - 1) <;> decide
  -- Main core for natural numbers m <= n
  have hcore : ∀ m n : ℕ, m ≤ n → rhs (m : ℤ) (n : ℤ) = dOdd (k + 1) (m : ℤ) (n : ℤ) := by
    intro m n hmn
    have hax := dOdd_axis_one k
    by_cases h0 : m = 0 ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [rhs, Nat.cast_zero, zero_add, zero_sub]
      have he0 : dEven k 0 0 = true := by simp [dEven]
      have he1 : dEven k 1 0 = true := by simp [dEven, hax.1]
      have he2 : dEven k (-1) 0 = true := by simp [dEven, hax.2.1]
      have he3 : dEven k 0 1 = true := by simp [dEven, hax.2.2.1]
      have he4 : dEven k 0 (-1) = true := by simp [dEven, hax.2.2.2]
      rw [he0, he1, he2, he3, he4]
      simp [dOdd]
    · by_cases hpar : (m + n) % 2 = 0
      · -- Case B: m + n even, (m, n) != (0, 0)
        have hodd_L : dOdd (k + 1) (m : ℤ) (n : ℤ) = false :=
          dOdd_even_parity_false (k + 1) (by omega) (by omega)
        rw [hodd_L]
        simp only [rhs]
        have hn1 : dEven k ((m : ℤ) + 1) (n : ℤ) = dOdd k ((m : ℤ) + 1) (n : ℤ) := by
          rw [dEven, if_pos (by omega)]
        have hn2 : dEven k ((m : ℤ) - 1) (n : ℤ) = dOdd k ((m : ℤ) - 1) (n : ℤ) := by
          rw [dEven, if_pos (by omega)]
        have hn3 : dEven k (m : ℤ) ((n : ℤ) + 1) = dOdd k (m : ℤ) ((n : ℤ) + 1) := by
          rw [dEven, if_pos (by omega)]
        have hn4 : dEven k (m : ℤ) ((n : ℤ) - 1) = dOdd k (m : ℤ) ((n : ℤ) - 1) := by
          rw [dEven, if_pos (by omega)]
        have hc : dEven k (m : ℤ) (n : ℤ) =
            (dOdd k ((m : ℤ) + 1) (n : ℤ) || dOdd k ((m : ℤ) - 1) (n : ℤ) ||
             dOdd k (m : ℤ) ((n : ℤ) + 1) || dOdd k (m : ℤ) ((n : ℤ) - 1)) := by
          rw [dEven, if_neg (by omega)]
          have hnz : ¬((m : ℤ) = 0 ∧ (n : ℤ) = 0) := by omega
          simp only [hnz, decide_false, Bool.false_or]
        rw [hn1, hn2, hn3, hn4, hc]
        -- Show at least one of the 4 neighbors is false in dOdd k
        have hex_false : dOdd k ((m : ℤ) + 1) (n : ℤ) = false ∨
            dOdd k ((m : ℤ) - 1) (n : ℤ) = false ∨
            dOdd k (m : ℤ) ((n : ℤ) + 1) = false := by
          by_cases hn_even : n % 2 = 0
          · by_cases hlt : m < n
            · left; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
            · right; left; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
          · right; right; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
        rcases hex_false with hf | hf | hf <;> rw [hf] <;>
          cases dOdd k ((m : ℤ) + 1) (n : ℤ) <;> cases dOdd k ((m : ℤ) - 1) (n : ℤ) <;>
          cases dOdd k (m : ℤ) ((n : ℤ) + 1) <;> cases dOdd k (m : ℤ) ((n : ℤ) - 1) <;> decide
      · -- m + n is odd
        by_cases hm_even : m % 2 = 0
        · -- Case C: m = 2a, n = 2b + 1, a <= b
          obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
          obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨n / 2, by omega⟩
          have hab : a ≤ b := by omega
          have hc_eq : dEven k (2 * a : ℕ) (2 * b + 1 : ℕ) = U (k + 1) (a : ℤ) ((b + 1 : ℕ) : ℤ) := by
            simp only [dEven, show (((2 * a : ℕ) : ℤ).natAbs + ((2 * b + 1 : ℕ) : ℤ).natAbs) % 2 = 1 by omega,
              ↓reduceIte]
            exact dOdd_eval_nat k a b hab
          have hL_eq : dOdd (k + 1) (2 * a : ℕ) (2 * b + 1 : ℕ) =
              (U (k + 1) (a : ℤ) ((b + 1 : ℕ) : ℤ) ||
              decide (uwNbrs (U (k + 1)) (a : ℤ) ((b + 1 : ℕ) : ℤ) = 1)) := by
            rw [dOdd_eval_nat (k + 1) a b hab]; rfl
          rw [hL_eq]
          simp only [rhs, hc_eq]
          cases hU : U (k + 1) (a : ℤ) ((b + 1 : ℕ) : ℤ)
          · -- Subcase C2: U (k + 1) a (b + 1) = false
            have hd_self : dOdd k ((2 * a : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) = false := by
              rw [dOdd_eval_nat k a b hab]; exact hU
            have hnot00 : ¬(a = 0 ∧ b = 0) := by
              rintro ⟨rfl, rfl⟩
              have := U_zero_one (t := k + 1) (by omega)
              simp at hU; rw [this] at hU; exact Bool.noConfusion hU
            -- Neighbor 1: (2a + 1, 2b + 1) -> U (k + 1) (a + 1) (b + 1)
            have hN1 : dEven k (((2 * a : ℕ) : ℤ) + 1) ((2 * b + 1 : ℕ) : ℤ) =
                U (k + 1) ((a : ℤ) + 1) ((b + 1 : ℕ) : ℤ) := by
              have hpe : ((((2 * a : ℕ) : ℤ) + 1).natAbs + ((2 * b + 1 : ℕ) : ℤ).natAbs) % 2 ≠ 1 := by omega
              have hnz : ¬(((2 * a : ℕ) : ℤ) + 1 = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) = 0) := by omega
              simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
              have hr2 : dOdd k (((2 * a : ℕ) : ℤ) + 1 - 1) ((2 * b + 1 : ℕ) : ℤ) = false := by
                rw [add_sub_cancel_right]; exact hd_self
              have hr3 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * b + 1 : ℕ) : ℤ) + 1) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              by_cases hlt : a < b
              · have hr1 : dOdd k (((2 * a : ℕ) : ℤ) + 1 + 1) ((2 * b + 1 : ℕ) : ℤ) =
                    U (k + 1) ((a : ℤ) + 1) ((b + 1 : ℕ) : ℤ) := by
                  rw [show ((2 * a : ℕ) : ℤ) + 1 + 1 = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring]
                  rw [dOdd_eval_nat k (a + 1) b (by omega)]
                  push_cast; rfl
                have hr4 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * b + 1 : ℕ) : ℤ) - 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                rw [hr1, hr2, hr3, hr4]; simp
              · have heq : a = b := by omega
                subst heq
                have hr1 : dOdd k (((2 * a : ℕ) : ℤ) + 1 + 1) ((2 * a + 1 : ℕ) : ℤ) = false := by
                  rw [dOdd_swap]; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                have hr4 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * a + 1 : ℕ) : ℤ) - 1) = false := by
                  rw [dOdd_swap, show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                    show ((2 * a : ℕ) : ℤ) + 1 = ((2 * a + 1 : ℕ) : ℤ) by push_cast; ring]
                  exact hd_self
                rw [hr1, hr2, hr3, hr4]
                symm
                have := U_diag_false (k + 1) ((a + 1 : ℕ) : ℤ) (by omega)
                simpa [Nat.cast_add, Nat.cast_one] using this
            -- Neighbor 2: (2a - 1, 2b + 1) -> U (k + 1) (a - 1) (b + 1)
            have hN2 : dEven k (((2 * a : ℕ) : ℤ) - 1) ((2 * b + 1 : ℕ) : ℤ) =
                U (k + 1) ((a : ℤ) - 1) ((b + 1 : ℕ) : ℤ) := by
              by_cases ha0 : a = 0
              · subst ha0
                have hb1 : 1 ≤ b := by omega
                rw [Nat.mul_zero, Nat.cast_zero, zero_sub, dEven_neg_x, U_neg_x]
                have hpe : ((1 : ℤ).natAbs + ((2 * b + 1 : ℕ) : ℤ).natAbs) % 2 ≠ 1 := by omega
                have hnz : ¬((1 : ℤ) = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) = 0) := by omega
                simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
                have hr1 : dOdd k ((1 : ℤ) + 1) ((2 * b + 1 : ℕ) : ℤ) = U (k + 1) 1 ((b + 1 : ℕ) : ℤ) := by
                  rw [show (1 : ℤ) + 1 = ((2 * 1 : ℕ) : ℤ) by norm_num]
                  exact dOdd_eval_nat k 1 b hb1
                have hr2 : dOdd k ((1 : ℤ) - 1) ((2 * b + 1 : ℕ) : ℤ) = false := by
                  rw [sub_self]; simpa using hd_self
                have hr3 : dOdd k 1 (((2 * b + 1 : ℕ) : ℤ) + 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                have hr4 : dOdd k 1 (((2 * b + 1 : ℕ) : ℤ) - 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                rw [hr1, hr2, hr3, hr4]; simp
              · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
                have hpe : ((((2 * (a' + 1) : ℕ) : ℤ) - 1).natAbs + ((2 * b + 1 : ℕ) : ℤ).natAbs) % 2 ≠ 1 := by omega
                have hnz : ¬(((2 * (a' + 1) : ℕ) : ℤ) - 1 = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) = 0) := by omega
                simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
                have hr1 : dOdd k (((2 * (a' + 1) : ℕ) : ℤ) - 1 + 1) ((2 * b + 1 : ℕ) : ℤ) = false := by
                  rw [sub_add_cancel]; exact hd_self
                have hr2 : dOdd k (((2 * (a' + 1) : ℕ) : ℤ) - 1 - 1) ((2 * b + 1 : ℕ) : ℤ) =
                    U (k + 1) (((a' + 1 : ℕ) : ℤ) - 1) ((b + 1 : ℕ) : ℤ) := by
                  rw [show ((2 * (a' + 1) : ℕ) : ℤ) - 1 - 1 = ((2 * a' : ℕ) : ℤ) by push_cast; ring,
                    show ((a' + 1 : ℕ) : ℤ) - 1 = (a' : ℤ) by push_cast; ring]
                  exact dOdd_eval_nat k a' b (by omega)
                have hr3 : dOdd k (((2 * (a' + 1) : ℕ) : ℤ) - 1) (((2 * b + 1 : ℕ) : ℤ) + 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                have hr4 : dOdd k (((2 * (a' + 1) : ℕ) : ℤ) - 1) (((2 * b + 1 : ℕ) : ℤ) - 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                rw [hr1, hr2, hr3, hr4]; simp
            -- Neighbor 3: (2a, 2b + 2) -> U (k + 1) a (b + 2)
            have hN3 : dEven k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) + 1) =
                U (k + 1) (a : ℤ) (((b + 1 : ℕ) : ℤ) + 1) := by
              have hpe : (((2 * a : ℕ) : ℤ).natAbs + (((2 * b + 1 : ℕ) : ℤ) + 1).natAbs) % 2 ≠ 1 := by omega
              have hnz : ¬(((2 * a : ℕ) : ℤ) = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) + 1 = 0) := by omega
              simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
              have hr1 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * b + 1 : ℕ) : ℤ) + 1) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              have hr2 : dOdd k (((2 * a : ℕ) : ℤ) - 1) (((2 * b + 1 : ℕ) : ℤ) + 1) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              have hr3 : dOdd k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) + 1 + 1) =
                  U (k + 1) (a : ℤ) (((b + 1 : ℕ) : ℤ) + 1) := by
                rw [show ((2 * b + 1 : ℕ) : ℤ) + 1 + 1 = ((2 * (b + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
                rw [dOdd_eval_nat k a (b + 1) (by omega)]
                push_cast; rfl
              have hr4 : dOdd k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) + 1 - 1) = false := by
                rw [add_sub_cancel_right]; exact hd_self
              rw [hr1, hr2, hr3, hr4]; simp
            -- Neighbor 4: (2a, 2b) -> U (k + 1) a b
            have hN4 : dEven k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) - 1) =
                U (k + 1) (a : ℤ) (((b + 1 : ℕ) : ℤ) - 1) := by
              have hb1 : 1 ≤ b := by omega
              have hpe : (((2 * a : ℕ) : ℤ).natAbs + (((2 * b + 1 : ℕ) : ℤ) - 1).natAbs) % 2 ≠ 1 := by omega
              have hnz : ¬(((2 * a : ℕ) : ℤ) = 0 ∧ ((2 * b + 1 : ℕ) : ℤ) - 1 = 0) := by omega
              simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
              have hr2 : dOdd k (((2 * a : ℕ) : ℤ) - 1) (((2 * b + 1 : ℕ) : ℤ) - 1) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              have hr3 : dOdd k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) - 1 + 1) = false := by
                rw [sub_add_cancel]; exact hd_self
              by_cases hlt : a < b
              · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
                have hr1 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * (b' + 1) + 1 : ℕ) : ℤ) - 1) = false :=
                  dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                have hr4 : dOdd k ((2 * a : ℕ) : ℤ) (((2 * (b' + 1) + 1 : ℕ) : ℤ) - 1 - 1) =
                    U (k + 1) (a : ℤ) (((b' + 1 + 1 : ℕ) : ℤ) - 1) := by
                  rw [show ((2 * (b' + 1) + 1 : ℕ) : ℤ) - 1 - 1 = ((2 * b' + 1 : ℕ) : ℤ) by push_cast; ring,
                    show ((b' + 1 + 1 : ℕ) : ℤ) - 1 = ((b' + 1 : ℕ) : ℤ) by push_cast; ring]
                  exact dOdd_eval_nat k a b' (by omega)
                rw [hr1, hr2, hr3, hr4]; simp
              · have heq : a = b := by omega
                subst heq
                have hr1 : dOdd k (((2 * a : ℕ) : ℤ) + 1) (((2 * a + 1 : ℕ) : ℤ) - 1) = false := by
                  rw [dOdd_swap, show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                    show ((2 * a : ℕ) : ℤ) + 1 = ((2 * a + 1 : ℕ) : ℤ) by push_cast; ring]
                  exact hd_self
                have hr4 : dOdd k ((2 * a : ℕ) : ℤ) (((2 * a + 1 : ℕ) : ℤ) - 1 - 1) = false := by
                  rw [dOdd_swap]; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
                rw [hr1, hr2, hr3, hr4]
                symm
                have := U_diag_false (k + 1) (a : ℤ) (by omega)
                simpa [show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring] using this
            rw [hN1, hN2, hN3, hN4]
            simp [uwNbrs]
          · -- Subcase C1: U (k + 1) a (b + 1) = true
            have hd_self : dOdd k ((2 * a : ℕ) : ℤ) ((2 * b + 1 : ℕ) : ℤ) = true := by
              rw [dOdd_eval_nat k a b hab]; exact hU
            have hN1 : dEven k (((2 * a : ℕ) : ℤ) + 1) ((2 * b + 1 : ℕ) : ℤ) = true := by
              rw [dEven, if_neg (by omega)]
              simp only [add_sub_cancel_right, hd_self, Bool.or_true, Bool.true_or]
            have hN2 : dEven k (((2 * a : ℕ) : ℤ) - 1) ((2 * b + 1 : ℕ) : ℤ) = true := by
              rw [dEven, if_neg (by omega)]
              simp only [sub_add_cancel, hd_self, Bool.or_true, Bool.true_or]
            have hN3 : dEven k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) + 1) = true := by
              rw [dEven, if_neg (by omega)]
              simp only [add_sub_cancel_right, hd_self, Bool.or_true]
            have hN4 : dEven k ((2 * a : ℕ) : ℤ) (((2 * b + 1 : ℕ) : ℤ) - 1) = true := by
              rw [dEven, if_neg (by omega)]
              simp only [sub_add_cancel, hd_self, Bool.or_true, Bool.true_or]
            rw [hN1, hN2, hN3, hN4]
            simp
        · -- Case D: m = 2a + 1, n = 2b, 0 <= a < b
          obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
          obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b := ⟨n / 2, by omega⟩
          have hab : a < b := by omega
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          have hself : dEven k ((2 * a + 1 : ℕ) : ℤ) ((2 * (b' + 1) : ℕ) : ℤ) = false := by
            simp only [dEven, show (((2 * a + 1 : ℕ) : ℤ).natAbs + ((2 * (b' + 1) : ℕ) : ℤ).natAbs) % 2 = 1 by omega,
              ↓reduceIte]
            exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
          have hL : dOdd (k + 1) ((2 * a + 1 : ℕ) : ℤ) ((2 * (b' + 1) : ℕ) : ℤ) = false :=
            dOdd_eval_odd_even_false (k + 1) _ _ (by omega) (by omega) (by omega)
          rw [hL]
          simp only [rhs, hself, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
            decide_eq_false_iff_not]
          let bp := U (k + 1) (a : ℤ) ((b' + 1 : ℕ) : ℤ)
          let bq := U (k + 1) (a : ℤ) ((b' + 2 : ℕ) : ℤ)
          let br := U (k + 1) ((a + 1 : ℕ) : ℤ) ((b' + 1 : ℕ) : ℤ)
          let bs := U (k + 1) ((a + 1 : ℕ) : ℤ) ((b' + 2 : ℕ) : ℤ)
          have hd_self : dOdd k ((2 * a + 1 : ℕ) : ℤ) ((2 * (b' + 1) : ℕ) : ℤ) = false :=
            dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
          -- Neighbor 1: (2a + 2, 2b) = br || bs
          have hN1 : dEven k (((2 * a + 1 : ℕ) : ℤ) + 1) ((2 * (b' + 1) : ℕ) : ℤ) = (br || bs) := by
            have hpe : ((((2 * a + 1 : ℕ) : ℤ) + 1).natAbs + ((2 * (b' + 1) : ℕ) : ℤ).natAbs) % 2 ≠ 1 := by omega
            have hnz : ¬(((2 * a + 1 : ℕ) : ℤ) + 1 = 0 ∧ ((2 * (b' + 1) : ℕ) : ℤ) = 0) := by omega
            simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
            have hr2 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1 - 1) ((2 * (b' + 1) : ℕ) : ℤ) = false := by
              rw [add_sub_cancel_right]; exact hd_self
            have hr3 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (b' + 1) : ℕ) : ℤ) + 1) = bs := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) + 1 = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) + 1 = ((2 * (b' + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k (a + 1) (b' + 1) (by omega)
            by_cases hlt : a + 1 < b' + 1
            · have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1 + 1) ((2 * (b' + 1) : ℕ) : ℤ) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              have hr4 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (b' + 1) : ℕ) : ℤ) - 1) = br := by
                rw [show ((2 * a + 1 : ℕ) : ℤ) + 1 = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring,
                  show ((2 * (b' + 1) : ℕ) : ℤ) - 1 = ((2 * b' + 1 : ℕ) : ℤ) by push_cast; ring]
                exact dOdd_eval_nat k (a + 1) b' (by omega)
              rw [hr1, hr2, hr3, hr4]; cases br <;> cases bs <;> decide
            · have heq : a = b' := by omega
              subst heq
              have hbr : br = false := U_diag_false (k + 1) ((a + 1 : ℕ) : ℤ) (by omega)
              have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1 + 1) ((2 * (a + 1) : ℕ) : ℤ) = bs := by
                rw [dOdd_swap, show ((2 * a + 1 : ℕ) : ℤ) + 1 + 1 = ((2 * (a + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
                exact dOdd_eval_nat k (a + 1) (a + 1) (le_refl _)
              have hr4 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (a + 1) : ℕ) : ℤ) - 1) = false := by
                rw [dOdd_swap]; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              rw [hr1, hr2, hr3, hr4, hbr]; cases bs <;> decide
          -- Neighbor 2: (2a, 2b) = bp || bq
          have hN2 : dEven k (((2 * a + 1 : ℕ) : ℤ) - 1) ((2 * (b' + 1) : ℕ) : ℤ) = (bp || bq) := by
            have hpe : ((((2 * a + 1 : ℕ) : ℤ) - 1).natAbs + ((2 * (b' + 1) : ℕ) : ℤ).natAbs) % 2 ≠ 1 := by omega
            have hnz : ¬(((2 * a + 1 : ℕ) : ℤ) - 1 = 0 ∧ ((2 * (b' + 1) : ℕ) : ℤ) = 0) := by omega
            simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
            have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1 + 1) ((2 * (b' + 1) : ℕ) : ℤ) = false := by
              rw [sub_add_cancel]; exact hd_self
            have hr2 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1 - 1) ((2 * (b' + 1) : ℕ) : ℤ) = false :=
              dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
            have hr3 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1) (((2 * (b' + 1) : ℕ) : ℤ) + 1) = bq := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) + 1 = ((2 * (b' + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k a (b' + 1) (by omega)
            have hr4 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1) (((2 * (b' + 1) : ℕ) : ℤ) - 1) = bp := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) - 1 = ((2 * b' + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k a b' (by omega)
            rw [hr1, hr2, hr3, hr4]; cases bp <;> cases bq <;> decide
          -- Neighbor 3: (2a + 1, 2b + 1) = bq || bs
          have hN3 : dEven k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) + 1) = (bq || bs) := by
            have hpe : (((2 * a + 1 : ℕ) : ℤ).natAbs + (((2 * (b' + 1) : ℕ) : ℤ) + 1).natAbs) % 2 ≠ 1 := by omega
            have hnz : ¬(((2 * a + 1 : ℕ) : ℤ) = 0 ∧ ((2 * (b' + 1) : ℕ) : ℤ) + 1 = 0) := by omega
            simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
            have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (b' + 1) : ℕ) : ℤ) + 1) = bs := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) + 1 = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) + 1 = ((2 * (b' + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k (a + 1) (b' + 1) (by omega)
            have hr2 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1) (((2 * (b' + 1) : ℕ) : ℤ) + 1) = bq := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) + 1 = ((2 * (b' + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k a (b' + 1) (by omega)
            have hr3 : dOdd k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) + 1 + 1) = false :=
              dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
            have hr4 : dOdd k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) + 1 - 1) = false := by
              rw [add_sub_cancel_right]; exact hd_self
            rw [hr1, hr2, hr3, hr4]; cases bq <;> cases bs <;> decide
          -- Neighbor 4: (2a + 1, 2b - 1) = bp || br
          have hN4 : dEven k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) - 1) = (bp || br) := by
            have hpe : (((2 * a + 1 : ℕ) : ℤ).natAbs + (((2 * (b' + 1) : ℕ) : ℤ) - 1).natAbs) % 2 ≠ 1 := by omega
            have hnz : ¬(((2 * a + 1 : ℕ) : ℤ) = 0 ∧ ((2 * (b' + 1) : ℕ) : ℤ) - 1 = 0) := by omega
            simp only [dEven, hpe, hnz, ↓reduceIte, decide_false, Bool.false_or]
            have hr2 : dOdd k (((2 * a + 1 : ℕ) : ℤ) - 1) (((2 * (b' + 1) : ℕ) : ℤ) - 1) = bp := by
              rw [show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring,
                show ((2 * (b' + 1) : ℕ) : ℤ) - 1 = ((2 * b' + 1 : ℕ) : ℤ) by push_cast; ring]
              exact dOdd_eval_nat k a b' (by omega)
            have hr3 : dOdd k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) - 1 + 1) = false := by
              rw [sub_add_cancel]; exact hd_self
            by_cases hlt : a + 1 < b' + 1
            · have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (b' + 1) : ℕ) : ℤ) - 1) = br := by
                rw [show ((2 * a + 1 : ℕ) : ℤ) + 1 = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring,
                  show ((2 * (b' + 1) : ℕ) : ℤ) - 1 = ((2 * b' + 1 : ℕ) : ℤ) by push_cast; ring]
                exact dOdd_eval_nat k (a + 1) b' (by omega)
              have hr4 : dOdd k ((2 * a + 1 : ℕ) : ℤ) (((2 * (b' + 1) : ℕ) : ℤ) - 1 - 1) = false :=
                dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              rw [hr1, hr2, hr3, hr4]; cases bp <;> cases br <;> decide
            · have heq : a = b' := by omega
              subst heq
              have hbr : br = false := U_diag_false (k + 1) ((a + 1 : ℕ) : ℤ) (by omega)
              have hr1 : dOdd k (((2 * a + 1 : ℕ) : ℤ) + 1) (((2 * (a + 1) : ℕ) : ℤ) - 1) = false := by
                rw [dOdd_swap]; exact dOdd_eval_odd_even_false k _ _ (by omega) (by omega) (by omega)
              have hr4 : dOdd k ((2 * a + 1 : ℕ) : ℤ) (((2 * (a + 1) : ℕ) : ℤ) - 1 - 1) = bp := by
                rw [dOdd_swap, show ((2 * (a + 1) : ℕ) : ℤ) - 1 - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring]
                exact dOdd_eval_nat k a a (le_refl _)
              rw [hr1, hr2, hr3, hr4, hbr]; cases bp <;> decide
          rw [hN1, hN2, hN3, hN4]
          have := bool_four_or_ne_one bp bq br bs
          omega
  -- Reduce arbitrary (i, j) to (i.natAbs, j.natAbs) and order them
  have hnat_rhs : rhs (i.natAbs : ℤ) (j.natAbs : ℤ) = rhs i j := by
    have hx : ∀ a b, rhs (a.natAbs : ℤ) b = rhs a b := fun a b => by
      rcases Int.natAbs_eq a with h | h
      · rw [← h]
      · conv_rhs => rw [h]
        rw [hrhs_neg_x]
    have hy : ∀ a b, rhs a (b.natAbs : ℤ) = rhs a b := fun a b => by
      rcases Int.natAbs_eq b with h | h
      · rw [← h]
      · conv_rhs => rw [h]
        rw [hrhs_neg_y]
    rw [hy, hx]
  have hnat_odd : dOdd (k + 1) (i.natAbs : ℤ) (j.natAbs : ℤ) = dOdd (k + 1) i j := by
    have hx : ∀ a b, dOdd (k + 1) (a.natAbs : ℤ) b = dOdd (k + 1) a b := fun a b => by
      rcases Int.natAbs_eq a with h | h
      · rw [← h]
      · conv_rhs => rw [h]
        rw [dOdd_neg_x]
    have hy : ∀ a b, dOdd (k + 1) a (b.natAbs : ℤ) = dOdd (k + 1) a b := fun a b => by
      rcases Int.natAbs_eq b with h | h
      · rw [← h]
      · conv_rhs => rw [h]
        rw [dOdd_neg_y]
    rw [hy, hx]
  rw [← hnat_rhs, ← hnat_odd]
  rcases le_total i.natAbs j.natAbs with hle | hle
  · exact hcore i.natAbs j.natAbs hle
  · rw [hrhs_swap, dOdd_swap]; exact hcore j.natAbs i.natAbs hle

theorem cell_507_odd : ∀ k : ℕ, ∀ i j : ℤ, cell 507 (2 * k + 1) i j = !dOdd k i j
  | 0, i, j => cell_507_one i j
  | k + 1, i, j => by
    have heven := cell_507_odd_to_even k (2 * k + 1) (cell_507_odd k)
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
    exact cell_507_even_to_odd k ((2 * k + 1) + 1) heven i j

lemma onCount_eq_card_box (code t : ℕ) :
    onCount code t = ((box t).filter (fun q => cell code t q.1 q.2)).card := by
  unfold onCount box
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_bij (fun i _ => (i : ℤ) - t) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro a _ b _ h; omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    refine ⟨(x + t).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · omega
  · intro i _
    refine Finset.sum_bij (fun j _ => (j : ℤ) - t) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro y hy
      simp only [Finset.mem_Icc] at hy
      refine ⟨(y + t).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro j _; rfl

lemma dOdd_card_eq_uwSet_card {k : ℕ} (hk : 1 ≤ k) :
    ((box (2 * k + 1)).filter (fun q => dOdd k q.1 q.2)).card = (uwSet (k + 1)).card := by
  symm
  let phi : ℤ × ℤ → ℤ × ℤ := fun q =>
    if q.1 = 0 ∧ q.2 = 0 then (0, 0)
    else if q.1.natAbs < q.2.natAbs then (2 * q.1, if 0 < q.2 then 2 * q.2 - 1 else 2 * q.2 + 1)
    else (if 0 < q.1 then 2 * q.1 - 1 else 2 * q.1 + 1, 2 * q.2)
  refine Finset.card_bij (fun q _ => phi q) ?_ ?_ ?_
  · intro q hq
    rw [mem_uwSet_iff] at hq
    have hsup := U_support (k + 1) q.1 q.2 hq
    simp only [Finset.mem_filter, mem_box_iff]
    dsimp only [phi]
    split_ifs with h0 hlt hy hx
    · refine ⟨by omega, ?_⟩
      simp [dOdd, hk]
    · refine ⟨by omega, ?_⟩
      unfold dOdd
      have ha : ¬(2 * q.1 = 0 ∧ 2 * q.2 - 1 = 0) := by omega
      have hb : (2 * q.1).natAbs % 2 = 0 ∧ (2 * q.2 - 1).natAbs % 2 = 1 ∧
          (2 * q.1).natAbs < (2 * q.2 - 1).natAbs := by omega
      simp only [ha, hb, ↓reduceIte]
      have h1 : (2 * q.1).natAbs / 2 = q.1.natAbs := by omega
      have h2 : ((2 * q.2 - 1).natAbs + 1) / 2 = q.2.natAbs := by omega
      rw [h1, h2, U_natAbs]; exact hq
    · refine ⟨by omega, ?_⟩
      unfold dOdd
      have ha : ¬(2 * q.1 = 0 ∧ 2 * q.2 + 1 = 0) := by omega
      have hb : (2 * q.1).natAbs % 2 = 0 ∧ (2 * q.2 + 1).natAbs % 2 = 1 ∧
          (2 * q.1).natAbs < (2 * q.2 + 1).natAbs := by omega
      simp only [ha, hb, ↓reduceIte]
      have h1 : (2 * q.1).natAbs / 2 = q.1.natAbs := by omega
      have h2 : ((2 * q.2 + 1).natAbs + 1) / 2 = q.2.natAbs := by omega
      rw [h1, h2, U_natAbs]; exact hq
    · have hgt : q.2.natAbs < q.1.natAbs := by
        by_contra hge
        have heq : q.1.natAbs = q.2.natAbs := by omega
        have hx0 : q.1 ≠ 0 := by omega
        have := U_abs_eq_false (k + 1) hx0 heq
        rw [this] at hq; exact Bool.false_ne_true hq
      refine ⟨by omega, ?_⟩
      unfold dOdd
      have ha : ¬(2 * q.1 - 1 = 0 ∧ 2 * q.2 = 0) := by omega
      have hb : ¬((2 * q.1 - 1).natAbs % 2 = 0 ∧ (2 * q.2).natAbs % 2 = 1 ∧
          (2 * q.1 - 1).natAbs < (2 * q.2).natAbs) := by omega
      have hc : (2 * q.2).natAbs % 2 = 0 ∧ (2 * q.1 - 1).natAbs % 2 = 1 ∧
          (2 * q.2).natAbs < (2 * q.1 - 1).natAbs := by omega
      rw [if_neg ha, if_neg hb, if_pos hc]
      have h1 : (2 * q.2).natAbs / 2 = q.2.natAbs := by omega
      have h2 : ((2 * q.1 - 1).natAbs + 1) / 2 = q.1.natAbs := by omega
      rw [h1, h2, U_natAbs, U_swap]; exact hq
    · have hgt : q.2.natAbs < q.1.natAbs := by
        by_contra hge
        have heq : q.1.natAbs = q.2.natAbs := by omega
        have hx0 : q.1 ≠ 0 := by omega
        have := U_abs_eq_false (k + 1) hx0 heq
        rw [this] at hq; exact Bool.false_ne_true hq
      refine ⟨by omega, ?_⟩
      unfold dOdd
      have ha : ¬(2 * q.1 + 1 = 0 ∧ 2 * q.2 = 0) := by omega
      have hb : ¬((2 * q.1 + 1).natAbs % 2 = 0 ∧ (2 * q.2).natAbs % 2 = 1 ∧
          (2 * q.1 + 1).natAbs < (2 * q.2).natAbs) := by omega
      have hc : (2 * q.2).natAbs % 2 = 0 ∧ (2 * q.1 + 1).natAbs % 2 = 1 ∧
          (2 * q.2).natAbs < (2 * q.1 + 1).natAbs := by omega
      rw [if_neg ha, if_neg hb, if_pos hc]
      have h1 : (2 * q.2).natAbs / 2 = q.2.natAbs := by omega
      have h2 : ((2 * q.1 + 1).natAbs + 1) / 2 = q.1.natAbs := by omega
      rw [h1, h2, U_natAbs, U_swap]; exact hq
  · intro a ha b hb heq
    rw [mem_uwSet_iff] at ha hb
    have hna : a.1 = 0 ∧ a.2 = 0 ∨ a.1.natAbs ≠ a.2.natAbs := by
      by_cases h0 : a.1 = 0 ∧ a.2 = 0
      · left; exact h0
      · right; intro h; have := U_abs_eq_false (k + 1) (by omega) h
        rw [this] at ha; exact Bool.false_ne_true ha
    have hnb : b.1 = 0 ∧ b.2 = 0 ∨ b.1.natAbs ≠ b.2.natAbs := by
      by_cases h0 : b.1 = 0 ∧ b.2 = 0
      · left; exact h0
      · right; intro h; have := U_abs_eq_false (k + 1) (by omega) h
        rw [this] at hb; exact Bool.false_ne_true hb
    dsimp only [phi] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> (ext <;> omega)
  · intro r hr
    simp only [Finset.mem_filter, mem_box_iff] at hr
    rcases hr with ⟨_, hd⟩
    unfold dOdd at hd
    split_ifs at hd with h0 h1 h2
    · refine ⟨(0, 0), ?_, ?_⟩
      · rw [mem_uwSet_iff]; exact U_zero_zero (k + 1)
      · dsimp only [phi]; simp only [and_self, ↓reduceIte]; ext <;> [exact h0.1.symm; exact h0.2.symm]
    · let x : ℤ := r.1 / 2
      let y : ℤ := if 0 < r.2 then (r.2 + 1) / 2 else (r.2 - 1) / 2
      have hxy : x.natAbs = r.1.natAbs / 2 ∧ y.natAbs = (r.2.natAbs + 1) / 2 := by
        dsimp only [x, y]; split_ifs <;> omega
      refine ⟨(x, y), ?_, ?_⟩
      · rw [mem_uwSet_iff, ← U_natAbs, hxy.1, hxy.2]; exact hd
      · dsimp only [phi, x, y]
        split_ifs <;> (ext <;> omega)
    · let x : ℤ := if 0 < r.1 then (r.1 + 1) / 2 else (r.1 - 1) / 2
      let y : ℤ := r.2 / 2
      have hxy : x.natAbs = (r.1.natAbs + 1) / 2 ∧ y.natAbs = r.2.natAbs / 2 := by
        dsimp only [x, y]; split_ifs <;> omega
      refine ⟨(x, y), ?_, ?_⟩
      · rw [mem_uwSet_iff, ← U_natAbs, hxy.1, hxy.2, U_swap]; exact hd
      · dsimp only [phi, x, y]
        split_ifs <;> (ext <;> omega)

theorem onCount_507_odd {k : ℕ} (hk : 1 ≤ k) :
    onCount 507 (2 * k + 1) + (uwSet (k + 1)).card = (4 * k + 3) ^ 2 := by
  rw [onCount_eq_card_box, ← dOdd_card_eq_uwSet_card hk]
  have hcompl : ((box (2 * k + 1)).filter (fun q => cell 507 (2 * k + 1) q.1 q.2)).card +
      ((box (2 * k + 1)).filter (fun q => dOdd k q.1 q.2)).card = (box (2 * k + 1)).card := by
    have h1 : (box (2 * k + 1)).filter (fun q => cell 507 (2 * k + 1) q.1 q.2) =
        (box (2 * k + 1)).filter (fun q => !dOdd k q.1 q.2) := by
      congr 1; ext q; rw [cell_507_odd]
    rw [h1]
    have hdisj : Disjoint ((box (2 * k + 1)).filter (fun q => !dOdd k q.1 q.2))
        ((box (2 * k + 1)).filter (fun q => dOdd k q.1 q.2)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_filter] at hq1 hq2
      rw [hq2.2] at hq1
      exact Bool.false_ne_true hq1.2
    have hunion : (box (2 * k + 1)).filter (fun q => !dOdd k q.1 q.2) ∪
        (box (2 * k + 1)).filter (fun q => dOdd k q.1 q.2) = box (2 * k + 1) := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      cases dOdd k q.1 q.2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcompl]
  unfold box
  rw [Finset.card_product, Int.card_Icc]
  have hlen : (((2 * k + 1 : ℕ) : ℤ) + 1 - -((2 * k + 1 : ℕ) : ℤ)).toNat = 4 * k + 3 := by omega
  rw [hlen, sq]

/-! ### Section 5: Closed form, recurrence, and generating function -/

lemma a_zero : a 0 = 1 := by
  unfold a onCount
  decide

lemma a_one : a 1 = 5 := by
  unfold a onCount
  decide

theorem part1 : ∀ n : ℕ, 2 ≤ n → (a n : ℚ) = (11 * (4 : ℚ) ^ n - 12 * (2 : ℚ) ^ n - 8) / 3 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let k : ℕ := 2 ^ m - 1
  have hk : 1 ≤ k := by omega
  have hk1 : k + 1 = 2 ^ m := by omega
  have h2k1 : 2 * k + 1 = 2 ^ (m + 1) - 1 := by
    rw [pow_succ']; omega
  have h4k3 : 4 * k + 3 = 2 * 2 ^ (m + 1) - 1 := by
    rw [pow_succ']; omega
  have hcount := onCount_507_odd hk
  rw [hk1, h2k1, h4k3] at hcount
  have huw := uwSet_card_pow2 m
  have h3a : 3 * onCount 507 (2 ^ (m + 1) - 1) + (4 ^ (m + 1) + 11) =
      3 * (2 * 2 ^ (m + 1) - 1) ^ 2 := by
    omega
  have h3aQ : (3 : ℚ) * (a (m + 1) : ℚ) + ((4 : ℚ) ^ (m + 1) + 11) =
      3 * (2 * (2 : ℚ) ^ (m + 1) - 1) ^ 2 := by
    unfold a
    have hge : 1 ≤ 2 * 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; omega
    have hcast : ((3 * onCount 507 (2 ^ (m + 1) - 1) + (4 ^ (m + 1) + 11) : ℕ) : ℚ) =
        ((3 * (2 * 2 ^ (m + 1) - 1) ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast h3a
    push_cast [Nat.cast_sub hge] at hcast ⊢
    linarith
  have h4pow : (4 : ℚ) ^ (m + 1) = ((2 : ℚ) ^ (m + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linarith [h3aQ, h4pow]

theorem part2 : ∀ n : ℕ, 5 ≤ n → (a n : ℚ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 2 ≤ m := by omega
  have h0 := part1 m hm
  have h1 := part1 (m + 1) (by omega)
  have h2 := part1 (m + 2) (by omega)
  have h3 := part1 (m + 3) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, h3, h2, h1, h0]
  ring

theorem part3 :
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X) : PowerSeries ℚ) =
      1 - 2 * PowerSeries.X + 19 * PowerSeries.X ^ 2 - 18 * PowerSeries.X ^ 3 -
        8 * PowerSeries.X ^ 4 := by
  open PowerSeries in
  have hfac : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3 := by ring
  rw [hfac]
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hF : ∀ n, coeff n F = (a n : ℚ) := fun n => coeff_mk n _
  have ha0 : (a 0 : ℚ) = 1 := by exact_mod_cast a_zero
  have ha1 : (a 1 : ℚ) = 5 := by exact_mod_cast a_one
  have ha2 : (a 2 : ℚ) = 40 := by rw [part1 2 (by omega)]; norm_num
  have ha3 : (a 3 : ℚ) = 200 := by rw [part1 3 (by omega)]; norm_num
  have ha4 : (a 4 : ℚ) = 872 := by rw [part1 4 (by omega)]; norm_num
  have hmulX : ∀ (k n : ℕ), coeff n (F * (X : PowerSeries ℚ) ^ k) =
      if k ≤ n then (a (n - k) : ℚ) else 0 := by
    intro k n
    rw [mul_comm, coeff_X_pow_mul']
    split_ifs <;> simp [hF]
  ext n
  have hL : coeff n (F * (1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3)) =
      coeff n F - 7 * coeff n (F * X ^ 1) + 14 * coeff n (F * X ^ 2) - 8 * coeff n (F * X ^ 3) := by
    have heq : F * (1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3) =
        F - (7 : ℚ) • (F * X ^ 1) + (14 : ℚ) • (F * X ^ 2) - (8 : ℚ) • (F * X ^ 3) := by
      simp only [Algebra.smul_def, map_ofNat, pow_one]; ring
    rw [heq, map_sub, map_add, map_sub, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  rw [hL, hF, hmulX 1 n, hmulX 2 n, hmulX 3 n]
  have hR : coeff n (1 - 2 * X + 19 * X ^ 2 - 18 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℚ) =
      coeff n (1 : PowerSeries ℚ) - 2 * coeff n (X ^ 1 : PowerSeries ℚ) +
      19 * coeff n (X ^ 2 : PowerSeries ℚ) - 18 * coeff n (X ^ 3 : PowerSeries ℚ) -
      8 * coeff n (X ^ 4 : PowerSeries ℚ) := by
    have heq : (1 - 2 * X + 19 * X ^ 2 - 18 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℚ) =
        1 - (2 : ℚ) • (X ^ 1) + (19 : ℚ) • (X ^ 2) - (18 : ℚ) • (X ^ 3) - (8 : ℚ) • (X ^ 4) := by
      simp only [Algebra.smul_def, map_ofNat, pow_one]
    rw [heq, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  rw [hR]
  match n with
  | 0 => simp [coeff_one, coeff_X, coeff_X_pow, ha0]
  | 1 => simp [coeff_one, coeff_X, coeff_X_pow, ha0, ha1]; norm_num
  | 2 => simp [coeff_one, coeff_X, coeff_X_pow, ha0, ha1, ha2]; norm_num
  | 3 => simp [coeff_one, coeff_X, coeff_X_pow, ha0, ha1, ha2, ha3]; norm_num
  | 4 => simp [coeff_one, coeff_X, coeff_X_pow, ha1, ha2, ha3, ha4]; norm_num
  | m + 5 =>
    have hrec := part2 (m + 5) (by omega)
    simp only [coeff_one, coeff_X_pow, show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega,
      show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega, show m + 5 ≠ 4 by omega,
      show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega, ↓reduceIte]
    linarith

end A272586Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a272586.main :=
  ⟨A272586Proof.part1, A272586Proof.part2, A272586Proof.part3⟩
