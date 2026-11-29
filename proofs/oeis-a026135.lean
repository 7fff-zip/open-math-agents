import OMAStatements.S_oeis_a026135
import Mathlib

open OMA.S_oeis_a026135 Polynomial

/-- Walks of length `n` from `x0` to `y` whose `j`-th step satisfies `R j`. -/
def OMA.a026135_WalkSet {α : Type} (R : ℕ → α → α → Prop) (x0 : α) (n : ℕ) (y : α) : Set (Fin (n + 1) → α) :=
  {s | s 0 = x0 ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, R (i.val + 1) (s i.castSucc) (s i.succ)}

noncomputable def OMA.a026135_walkEquiv {α : Type} (R : ℕ → α → α → Prop) (pred : ℕ → α → Finset α)
    (hpred : ∀ j x y, R j x y ↔ x ∈ pred j y) (x0 : α) (n : ℕ) (y : α) :
    (OMA.a026135_WalkSet R x0 (n + 1) y) ≃ (Σ x : {x // x ∈ pred (n + 1) y}, OMA.a026135_WalkSet R x0 n x.1) where
  toFun s := ⟨⟨s.1 (Fin.last n).castSucc, by
      have h := s.2.2.2 (Fin.last n)
      rw [Fin.succ_last, s.2.2.1] at h
      exact (hpred _ _ _).mp h⟩,
    ⟨Fin.init s.1, by
      refine ⟨?_, rfl, ?_⟩
      · exact s.2.1
      · intro i
        have h := s.2.2.2 i.castSucc
        exact h⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 y, by
      refine ⟨?_, ?_, ?_⟩
      · have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]
        exact p.2.2.1
      · exact Fin.snoc_last _ _
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.2.1]
          exact (hpred _ _ _).mpr p.1.2
        · have e : (i'.castSucc).succ = (i'.succ).castSucc := rfl
          rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact p.2.2.2.2 i'⟩
  left_inv s := by
    apply Subtype.ext
    show Fin.snoc (Fin.init s.1) y = s.1
    have h := Fin.snoc_init_self s.1
    have hy := s.2.2.1
    rw [hy] at h
    exact h
  right_inv p := by
    obtain ⟨⟨x, hx⟩, ⟨s', hs'⟩⟩ := p
    have h1 : (Fin.snoc s' y : Fin (n + 2) → α) (Fin.last n).castSucc = x := by
      rw [Fin.snoc_castSucc]; exact hs'.2.1
    subst h1
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    show Fin.init (Fin.snoc s' y : Fin (n + 2) → α) = s'
    exact Fin.init_snoc _ _

theorem OMA.a026135_walk_count {α : Type} [DecidableEq α] (R : ℕ → α → α → Prop) (pred : ℕ → α → Finset α)
    (hpred : ∀ j x y, R j x y ↔ x ∈ pred j y) (x0 : α) (g : ℕ → α → ℕ)
    (hg0 : ∀ y, g 0 y = if y = x0 then 1 else 0)
    (hg : ∀ n y, g (n + 1) y = ∑ x ∈ pred (n + 1) y, g n x) :
    ∀ n : ℕ, ∀ y : α, Finite (OMA.a026135_WalkSet R x0 n y) ∧ Nat.card (OMA.a026135_WalkSet R x0 n y) = g n y := by
  intro n
  induction n with
  | zero =>
    intro y
    by_cases hy : y = x0
    · have hS : OMA.a026135_WalkSet R x0 0 y = {fun _ => x0} := by
        ext s
        simp only [OMA.a026135_WalkSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h0, _, _⟩
          funext i
          rw [Fin.eq_zero i]; exact h0
        · rintro rfl
          exact ⟨rfl, hy.symm, fun i => i.elim0⟩
      rw [hS, hg0, if_pos hy]
      exact ⟨Finite.of_fintype _, by simp⟩
    · have hS : OMA.a026135_WalkSet R x0 0 y = ∅ := by
        ext s
        simp only [OMA.a026135_WalkSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, _⟩
        apply hy
        rw [← h1, ← h0]
        rfl
      rw [hS, hg0, if_neg hy]
      exact ⟨Finite.of_fintype _, by simp⟩
  | succ n ih =>
    intro y
    have e := OMA.a026135_walkEquiv R pred hpred x0 n y
    have : ∀ x : {x // x ∈ pred (n + 1) y}, Finite (OMA.a026135_WalkSet R x0 n x.1) := fun x => (ih x.1).1
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma, hg]
    rw [← Finset.sum_coe_sort (pred (n + 1) y) (fun x => g n x)]
    apply Finset.sum_congr rfl
    intro x _
    exact (ih x.1).2

def OMA.a026135_g : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | j + 1, y => if j + 1 ≤ 1 then OMA.a026135_g j (y - 1) + OMA.a026135_g j (y + 1)
      else OMA.a026135_g j (y - 1) + OMA.a026135_g j y + OMA.a026135_g j (y + 1)


theorem OMA.a026135_gz : ∀ n : ℕ, ∀ y : ℤ, y < -(n : ℤ) → OMA.a026135_g n y = 0 := by
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [OMA.a026135_g, if_neg (by push_cast at hy; omega)]
  | succ n ih =>
    intro y hy
    push_cast at hy
    rw [OMA.a026135_g, ih (y - 1) (by omega), ih y (by omega), ih (y + 1) (by omega)]
    simp

/-- During the first steps the walk counts are the coefficients of `(1 + x^2)^j`. -/
theorem OMA.a026135_G0 : ∀ j : ℕ, j ≤ 1 → ∀ k : ℕ,
    (OMA.a026135_g j ((k : ℤ) - (j : ℤ)) : ℤ) = ((1 + X ^ 2 : ℤ[X]) ^ j).coeff k := by
  intro j
  induction j with
  | zero =>
    intro _ k
    rw [OMA.a026135_g, pow_zero, coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg (by push_cast; omega), if_neg hk]; simp
  | succ j ih =>
    intro hj k
    have e : ((1 + X ^ 2 : ℤ[X]) ^ (j + 1)) = (1 + X ^ 2 : ℤ[X]) ^ j + (1 + X ^ 2 : ℤ[X]) ^ j * X ^ 2 := by
      rw [pow_succ]; ring
    rw [OMA.a026135_g, if_pos hj, e, coeff_add, coeff_mul_X_pow']
    have e1 : ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) = (k : ℤ) - (j : ℤ) := by push_cast; ring
    rw [Nat.cast_add, e1, ih (by omega) k]
    by_cases hk : 2 ≤ k
    · rw [if_pos hk]
      have e2 : ((k : ℤ) - ((j + 1 : ℕ) : ℤ) - 1) = ((k - 2 : ℕ) : ℤ) - (j : ℤ) := by push_cast; omega
      rw [e2, ih (by omega) (k - 2)]
      ring
    · rw [if_neg hk, OMA.a026135_gz j _ (by push_cast; omega)]
      simp

theorem OMA.a026135_G : ∀ m k : ℕ,
    (OMA.a026135_g (m + 1) ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) : ℤ) =
      ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k := by
  intro m
  induction m with
  | zero =>
    intro k
    rw [pow_zero, mul_one, Nat.zero_add]
    exact OMA.a026135_G0 1 (le_refl _) k
  | succ m ih =>
    intro k
    have e : ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ (m + 1)) =
        (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m + (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m * X ^ 1
          + (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m * X ^ 2 := by
      rw [pow_succ]; ring
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, OMA.a026135_g, if_neg (by omega), e, coeff_add, coeff_add,
      coeff_mul_X_pow', coeff_mul_X_pow']
    have e0 : ((k : ℤ) - ((m + 1 + 1 : ℕ) : ℤ) + 1) = (k : ℤ) - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Nat.cast_add, Nat.cast_add, e0, ih k]
    by_cases h1 : 1 ≤ k
    · have e1 : ((k : ℤ) - ((m + 1 + 1 : ℕ) : ℤ)) = ((k - 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [if_pos h1, e1, ih (k - 1)]
      by_cases h2 : 2 ≤ k
      · have e2 : (((k - 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = ((k - 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [if_pos h2, e2, ih (k - 2)]
        ring
      · rw [if_neg h2, OMA.a026135_gz (m + 1) _ (by push_cast; omega)]
        simp
        ring
    · rw [if_neg h1, if_neg (by omega), OMA.a026135_gz (m + 1) _ (by push_cast; omega),
        OMA.a026135_gz (m + 1) _ (by push_cast; omega)]
      simp



theorem OMA.a026135_gsym : ∀ n : ℕ, ∀ y : ℤ, OMA.a026135_g n (-y) = OMA.a026135_g n y := by
  intro n
  induction n with
  | zero =>
    intro y
    rw [OMA.a026135_g, OMA.a026135_g]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos (by omega)]
    · rw [if_neg hy, if_neg (by omega)]
  | succ n ih =>
    intro y
    rw [OMA.a026135_g, OMA.a026135_g]
    have e1 : -y - 1 = -(y + 1) := by ring
    have e2 : -y + 1 = -(y - 1) := by ring
    rw [e1, e2, ih (y + 1), ih (y - 1), ih y]
    split_ifs <;> ring

/-- The reflected difference of unrestricted walk counts. -/
def OMA.a026135_F (n : ℕ) (y : ℤ) : ℤ := (OMA.a026135_g n (y - 1) : ℤ) - (OMA.a026135_g n (y + 1 + 2) : ℤ)

theorem OMA.a026135_Fstep (n : ℕ) (y : ℤ) :
    OMA.a026135_F (n + 1) y = if n + 1 ≤ 1 then OMA.a026135_F n (y - 1) + OMA.a026135_F n (y + 1)
      else OMA.a026135_F n (y - 1) + OMA.a026135_F n y + OMA.a026135_F n (y + 1) := by
  unfold OMA.a026135_F
  rw [OMA.a026135_g, OMA.a026135_g]
  rw [show y - 1 - 1 = y - 1 - 1 by ring, show y - 1 + 1 + 2 = y + 1 + 2 - 1 by ring,
    show y + 1 - 1 = y - 1 + 1 by ring, show y + 1 + 1 + 2 = y + 1 + 2 + 1 by ring]
  split_ifs <;> push_cast <;> ring

theorem OMA.a026135_Fneg (n : ℕ) : OMA.a026135_F n (-1) = 0 := by
  unfold OMA.a026135_F
  have e : (-1 : ℤ) - 1 = -(-1 + 1 + 2) := by ring
  rw [e, OMA.a026135_gsym]
  ring

theorem OMA.a026135_Fzero (y : ℕ) : OMA.a026135_F 0 (y : ℤ) = if y = 1 then 1 else 0 := by
  unfold OMA.a026135_F
  rw [OMA.a026135_g, OMA.a026135_g, if_neg (show ¬ ((y : ℤ) + 1 + 2 = 0) by omega)]
  by_cases hy : y = 1
  · rw [if_pos hy, if_pos (show (y : ℤ) - 1 = 0 by omega)]; simp
  · rw [if_neg hy, if_neg (show ¬ ((y : ℤ) - 1 = 0) by omega)]; simp

def OMA.a026135_RN (j : ℕ) (x y : ℕ) : Prop :=
  (j ≤ 1 → |(y : ℤ) - (x : ℤ)| = 1) ∧ (1 < j → |(y : ℤ) - (x : ℤ)| ≤ 1)

def OMA.a026135_predN (j : ℕ) (y : ℕ) : Finset ℕ :=
  if j ≤ 1 then (if y = 0 then {1} else {y - 1, y + 1}) else (if y = 0 then {0, 1} else {y - 1, y, y + 1})

theorem OMA.a026135_hpredN (j x y : ℕ) : OMA.a026135_RN j x y ↔ x ∈ OMA.a026135_predN j y := by
  unfold OMA.a026135_RN OMA.a026135_predN
  by_cases h : j ≤ 1
  · rw [if_pos h]
    by_cases hy : y = 0
    · rw [if_pos hy]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        have h2 := h1 h
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2 with h3 | h3 <;> omega
      · intro h2
        refine ⟨fun _ => ?_, fun h3 => by omega⟩
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        omega
    · rw [if_neg hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        have h2 := h1 h
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2 with h3 | h3 <;> omega
      · intro h2
        refine ⟨fun _ => ?_, fun h3 => by omega⟩
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        omega
  · rw [if_neg h]
    by_cases hy : y = 0
    · rw [if_pos hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have h2 := abs_le.mp (h1 (by omega))
        omega
      · intro h2
        refine ⟨fun h3 => absurd h3 h, fun _ => ?_⟩
        rw [abs_le]
        omega
    · rw [if_neg hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have h2 := abs_le.mp (h1 (by omega))
        omega
      · intro h2
        refine ⟨fun h3 => absurd h3 h, fun _ => ?_⟩
        rw [abs_le]
        omega

def OMA.a026135_gN : ℕ → ℕ → ℕ
  | 0, y => if y = 1 then 1 else 0
  | j + 1, y => if j + 1 ≤ 1 then (if y = 0 then 0 else OMA.a026135_gN j (y - 1)) + OMA.a026135_gN j (y + 1)
      else (if y = 0 then 0 else OMA.a026135_gN j (y - 1)) + OMA.a026135_gN j y + OMA.a026135_gN j (y + 1)

theorem OMA.a026135_hgN (n y : ℕ) :
    OMA.a026135_gN (n + 1) y = ∑ x ∈ OMA.a026135_predN (n + 1) y, OMA.a026135_gN n x := by
  rw [OMA.a026135_gN]
  unfold OMA.a026135_predN
  by_cases h : n + 1 ≤ 1
  · rw [if_pos h, if_pos h]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos hy, Finset.sum_singleton]
      subst hy
      simp
    · rw [if_neg hy, if_neg hy, Finset.sum_pair (by omega)]
  · rw [if_neg h, if_neg h]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos hy, Finset.sum_pair (by omega)]
      subst hy
      simp
    · rw [if_neg hy, if_neg hy, Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      ring

theorem OMA.a026135_refl : ∀ n y : ℕ, (OMA.a026135_gN n y : ℤ) = OMA.a026135_F n (y : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro y
    rw [OMA.a026135_gN, OMA.a026135_Fzero]
    split_ifs <;> simp
  | succ n ih =>
    intro y
    rw [OMA.a026135_gN, OMA.a026135_Fstep]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have e0 : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      have e1 : ((0 : ℕ) : ℤ) + 1 = ((0 + 1 : ℕ) : ℤ) := by norm_num
      rw [e0, e1, OMA.a026135_Fneg, ← ih 0, ← ih (0 + 1)]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have e0 : ((z + 1 : ℕ) : ℤ) - 1 = (z : ℤ) := by push_cast; ring
      have e1 : ((z + 1 : ℕ) : ℤ) + 1 = ((z + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e0, e1, ← ih z, ← ih (z + 1), ← ih (z + 1 + 1)]
      simp only [show ¬ (z + 1 = 0) by omega, if_false, Nat.add_sub_cancel]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)


theorem OMA.a026135_bound (n : ℕ) (s : Fin (n + 1) → ℕ) (hs : s ∈ walks n) :
    ∀ k : ℕ, ∀ hk : k < n + 1, s ⟨k, hk⟩ ≤ 1 + k := by
  obtain ⟨h0, h1, h2⟩ := hs
  intro k
  induction k with
  | zero =>
    intro hk
    rw [h0 ⟨0, hk⟩ rfl]
  | succ k ih =>
    intro hk
    have h3 := ih (by omega)
    by_cases hj : k + 1 ≤ 1
    · have h4 := h1 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl hj
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h4 with h5 | h5 <;> omega
    · have h4 := abs_le.mp (h2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl (by simp only []; omega))
      omega

noncomputable def OMA.a026135_freeEquiv (n : ℕ) :
    (walks n) ≃ (Σ y : Fin (n + 1 + 1), OMA.a026135_WalkSet OMA.a026135_RN 1 n y.val) where
  toFun s := ⟨⟨s.1 (Fin.last n), by
      have h := OMA.a026135_bound n s.1 s.2 n (by omega)
      have e : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [e] at h
      omega⟩,
    ⟨s.1, by
      obtain ⟨h0, h1, h2⟩ := s.2
      refine ⟨h0 0 rfl, rfl, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · exact h1 i.castSucc i.succ (by simp) (by simpa using hi)
      · exact h2 i.castSucc i.succ (by simp) (by simpa using hi)⟩⟩
  invFun p := ⟨p.2.1, by
      obtain ⟨h0, _, hR⟩ := p.2.2
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i j hij hj => ?_⟩
      · have e : i = 0 := Fin.ext hi
        rw [e]; exact h0
      · have hi : i.val < n := by have := j.isLt; omega
        have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext (by simp [hij])
        rw [e1, e2]
        exact (hR ⟨i.val, hi⟩).1 (by simp only []; omega)
      · have hi : i.val < n := by have := j.isLt; omega
        have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext (by simp [hij])
        rw [e1, e2]
        exact (hR ⟨i.val, hi⟩).2 (by simp only []; omega)⟩
  left_inv s := rfl
  right_inv p := by
    obtain ⟨⟨y, hy⟩, ⟨s, hs⟩⟩ := p
    have h1 : s (Fin.last n) = y := hs.2.1
    subst h1
    rfl

theorem OMA.a026135_acount (n : ℕ) : a n = ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_gN n y : ℤ) := by
  unfold a
  have hW := OMA.a026135_walk_count OMA.a026135_RN OMA.a026135_predN OMA.a026135_hpredN 1 OMA.a026135_gN (fun y => by rw [OMA.a026135_gN])
    OMA.a026135_hgN n
  have hfin : ∀ y : Fin (n + 1 + 1), Finite (OMA.a026135_WalkSet OMA.a026135_RN 1 n y.val) := fun y => (hW y.val).1
  rw [← Nat.card_coe_set_eq, Nat.card_congr (OMA.a026135_freeEquiv n), Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun y _ => (hW y.val).2)]
  rw [Fin.sum_univ_eq_sum_range (fun y => OMA.a026135_gN n y) (n + 1 + 1)]
  push_cast
  rfl

theorem OMA.a026135_gzU (n : ℕ) (y : ℤ) (hy : (n : ℤ) < y) : OMA.a026135_g n y = 0 := by
  rw [← OMA.a026135_gsym]
  exact OMA.a026135_gz n (-y) (by omega)

/-- Reflection and telescoping: only a fixed window of end points of the unrestricted walk remains. -/
theorem OMA.a026135_asum (n : ℕ) : a n = ∑ y ∈ Finset.range 4, (OMA.a026135_g n ((y : ℤ) - 1) : ℤ) := by
  rw [OMA.a026135_acount]
  have h1 : ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_gN n y : ℤ) =
      ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)
        - ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) + 1 + 2) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [OMA.a026135_refl]
    rfl
  have h2 := Finset.sum_range_add (fun y : ℕ => (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)) (n + 1 + 1) 4
  have h3 := Finset.sum_range_add (fun y : ℕ => (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)) 4 (n + 1 + 1)
  rw [show 4 + (n + 1 + 1) = n + 1 + 1 + 4 by ring] at h3
  have h4 : ∑ x ∈ Finset.range 4, (OMA.a026135_g n (((n + 1 + 1 + x : ℕ) : ℤ) - 1) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [OMA.a026135_gzU n _ (by push_cast; omega)]
    rfl
  have h5 : ∑ x ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n (((4 + x : ℕ) : ℤ) - 1) : ℤ)
      = ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) + 1 + 2) : ℤ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [show (((4 + x : ℕ) : ℤ) - 1) = (x : ℤ) + 1 + 2 by push_cast; ring]
  beta_reduce at h2 h3
  rw [h1]
  linarith

theorem OMA.a026135_acoeff (m : ℕ) :
    a (m + 1) = ∑ y ∈ Finset.range 4, ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff (m + 0 + y) := by
  rw [OMA.a026135_asum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← OMA.a026135_G m (m + 0 + y)]
  congr 2
  push_cast
  ring

theorem OMA.a026135_acf (m n0 k0 k1 k2 k3 : ℕ) (hn : n0 = m + 1) (h0 : k0 = m) (h1 : k1 = m + 1) (h2 : k2 = m + 2) (h3 : k3 = m + 3) :
    a n0 = ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k0 + ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k1 + ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k2 + ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k3 := by
  subst hn h0 h1 h2 h3
  rw [OMA.a026135_acoeff]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]

theorem OMA.a026135_A (N N1 k k1 k2 : ℕ) (hN : N1 = N + 1) (h1 : k1 = k + 1) (h2 : k2 = k + 2) :
    ((1 + X + X ^ 2 : ℤ[X]) ^ N1).coeff k2 =
      ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k2 + ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k1 + ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k := by
  subst hN h1 h2
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X, coeff_mul_X_pow]

theorem OMA.a026135_D (N : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ N) =
      C (N : ℤ) * (1 + X + X ^ 2 : ℤ[X]) ^ N + C (2 * (N : ℤ)) * ((1 + X + X ^ 2 : ℤ[X]) ^ N * X) := by
  have hP : derivative (1 + X + X ^ 2 : ℤ[X]) = 1 + C 2 * X := by
    rw [derivative_add, derivative_add, derivative_one, derivative_X, derivative_X_pow]
    simp
  cases N with
  | zero => simp
  | succ N =>
    rw [derivative_pow, hP, Nat.add_sub_cancel, map_mul, pow_succ]
    ring

theorem OMA.a026135_B (N k k1 k2 k3 : ℕ) (h1 : k1 = k + 1) (h2 : k2 = k + 2) (h3 : k3 = k + 3) :
    ((k : ℤ) + 3) * ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k3 + ((k : ℤ) + 2 - N) * ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k2
      + ((k : ℤ) + 1 - 2 * N) * ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff k1 = 0 := by
  subst h1 h2 h3
  have hd := OMA.a026135_D N
  have e : (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ N) =
      derivative ((1 + X + X ^ 2 : ℤ[X]) ^ N) + X * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ N) + X ^ 2 * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ N) := by ring
  rw [e] at hd
  have h := congrArg (fun p : ℤ[X] => p.coeff (k + 2)) hd
  simp only [coeff_add, coeff_X_mul, coeff_X_pow_mul, coeff_derivative, coeff_C_mul, coeff_mul_X] at h
  push_cast at h
  linear_combination h

theorem OMA.a026135_Qc (p : ℤ[X]) (k k2 : ℕ) (h2 : k2 = k + 2) :
    ((1 + X ^ 2 : ℤ[X]) ^ 1 * p).coeff k2 = p.coeff k2 + p.coeff k := by
  subst h2
  have e : ((1 + X ^ 2 : ℤ[X]) ^ 1 * p) = p + p * X ^ 2 := by ring
  rw [e]
  simp only [coeff_add, coeff_mul_X_pow', show 2 ≤ k + 2 by omega, show k + 2 - 2 = k by omega, if_true]
  all_goals ring

set_option maxHeartbeats 4000000 in
theorem OMA.a026135_gen (m : ℕ) :
    ((m : ℤ) + 10) * a (m + 8) + (-3 * (m : ℤ) - 27) * a (m + 7) + (-(m : ℤ) - 10) * a (m + 6) + (3 * (m : ℤ) + 15) * a (m + 5) = 0 := by
  have a0 : a (m + 8) = (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 7) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 5)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 8) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 6)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 9) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 7)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 10) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 7)).coeff (m + 8)) := by
    have h := OMA.a026135_acf (m + 7) (m + 8) (m + 7) (m + 8) (m + 9) (m + 10) (by ring) (by ring) (by ring) (by ring) (by ring)
    rw [OMA.a026135_Qc _ (m + 5) (m + 7) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 6) (m + 8) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 7) (m + 9) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 8) (m + 10) (by ring)] at h
    linear_combination h
  have a1 : a (m + 7) = (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 6) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 4)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 7) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 5)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 8) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 6)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 9) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 6)).coeff (m + 7)) := by
    have h := OMA.a026135_acf (m + 6) (m + 7) (m + 6) (m + 7) (m + 8) (m + 9) (by ring) (by ring) (by ring) (by ring) (by ring)
    rw [OMA.a026135_Qc _ (m + 4) (m + 6) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 5) (m + 7) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 6) (m + 8) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 7) (m + 9) (by ring)] at h
    linear_combination h
  have a2 : a (m + 6) = (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 5) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 3)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 6) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 4)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 7) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 5)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 8) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 5)).coeff (m + 6)) := by
    have h := OMA.a026135_acf (m + 5) (m + 6) (m + 5) (m + 6) (m + 7) (m + 8) (by ring) (by ring) (by ring) (by ring) (by ring)
    rw [OMA.a026135_Qc _ (m + 3) (m + 5) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 4) (m + 6) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 5) (m + 7) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 6) (m + 8) (by ring)] at h
    linear_combination h
  have a3 : a (m + 5) = (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 4) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 2)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 5) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 3)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 6) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 4)) + (((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 7) + ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 4)).coeff (m + 5)) := by
    have h := OMA.a026135_acf (m + 4) (m + 5) (m + 4) (m + 5) (m + 6) (m + 7) (by ring) (by ring) (by ring) (by ring) (by ring)
    rw [OMA.a026135_Qc _ (m + 2) (m + 4) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 3) (m + 5) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 4) (m + 6) (by ring)] at h
    rw [OMA.a026135_Qc _ (m + 5) (m + 7) (by ring)] at h
    linear_combination h
  have c0 := OMA.a026135_B (m + 7) (m + 7) (m + 8) (m + 9) (m + 10) (by ring) (by ring) (by ring)
  push_cast at c0
  have c1 := OMA.a026135_B (m + 7) (m + 6) (m + 7) (m + 8) (m + 9) (by ring) (by ring) (by ring)
  push_cast at c1
  have c2 := OMA.a026135_B (m + 7) (m + 5) (m + 6) (m + 7) (m + 8) (by ring) (by ring) (by ring)
  push_cast at c2
  have c3 := OMA.a026135_B (m + 7) (m + 4) (m + 5) (m + 6) (m + 7) (by ring) (by ring) (by ring)
  push_cast at c3
  have c4 := OMA.a026135_A (m + 6) (m + 7) (m + 3) (m + 4) (m + 5) (by ring) (by ring) (by ring)
  have c5 := OMA.a026135_A (m + 6) (m + 7) (m + 4) (m + 5) (m + 6) (by ring) (by ring) (by ring)
  have c6 := OMA.a026135_B (m + 6) (m + 6) (m + 7) (m + 8) (m + 9) (by ring) (by ring) (by ring)
  push_cast at c6
  have c7 := OMA.a026135_B (m + 6) (m + 5) (m + 6) (m + 7) (m + 8) (by ring) (by ring) (by ring)
  push_cast at c7
  have c8 := OMA.a026135_B (m + 6) (m + 4) (m + 5) (m + 6) (m + 7) (by ring) (by ring) (by ring)
  push_cast at c8
  have c9 := OMA.a026135_B (m + 6) (m + 3) (m + 4) (m + 5) (m + 6) (by ring) (by ring) (by ring)
  push_cast at c9
  have c10 := OMA.a026135_B (m + 6) (m + 2) (m + 3) (m + 4) (m + 5) (by ring) (by ring) (by ring)
  push_cast at c10
  have c11 := OMA.a026135_A (m + 5) (m + 6) (m + 2) (m + 3) (m + 4) (by ring) (by ring) (by ring)
  have c12 := OMA.a026135_A (m + 5) (m + 6) (m + 3) (m + 4) (m + 5) (by ring) (by ring) (by ring)
  have c13 := OMA.a026135_B (m + 5) (m + 5) (m + 6) (m + 7) (m + 8) (by ring) (by ring) (by ring)
  push_cast at c13
  have c14 := OMA.a026135_B (m + 5) (m + 4) (m + 5) (m + 6) (m + 7) (by ring) (by ring) (by ring)
  push_cast at c14
  have c15 := OMA.a026135_B (m + 5) (m + 3) (m + 4) (m + 5) (m + 6) (by ring) (by ring) (by ring)
  push_cast at c15
  have c16 := OMA.a026135_B (m + 5) (m + 2) (m + 3) (m + 4) (m + 5) (by ring) (by ring) (by ring)
  push_cast at c16
  have c17 := OMA.a026135_B (m + 5) (m + 1) (m + 2) (m + 3) (m + 4) (by ring) (by ring) (by ring)
  push_cast at c17
  have c18 := OMA.a026135_A (m + 4) (m + 5) (m + 1) (m + 2) (m + 3) (by ring) (by ring) (by ring)
  have c19 := OMA.a026135_A (m + 4) (m + 5) (m + 2) (m + 3) (m + 4) (by ring) (by ring) (by ring)
  have c20 := OMA.a026135_B (m + 4) (m + 4) (m + 5) (m + 6) (m + 7) (by ring) (by ring) (by ring)
  push_cast at c20
  have c21 := OMA.a026135_B (m + 4) (m + 3) (m + 4) (m + 5) (m + 6) (by ring) (by ring) (by ring)
  push_cast at c21
  have c22 := OMA.a026135_B (m + 4) (m + 2) (m + 3) (m + 4) (m + 5) (by ring) (by ring) (by ring)
  push_cast at c22
  have c23 := OMA.a026135_B (m + 4) (m + 1) (m + 2) (m + 3) (m + 4) (by ring) (by ring) (by ring)
  push_cast at c23
  have c24 := OMA.a026135_B (m + 4) (m) (m + 1) (m + 2) (m + 3) (by ring) (by ring) (by ring)
  push_cast at c24
  have hF : (((m : ℤ) + 4) * ((m : ℤ) + 10) * ((m : ℤ) + 5) ^ 2 * ((m : ℤ) + 6) ^ 3 * ((m : ℤ) + 9) ^ 3 * ((m : ℤ) + 8) ^ 4 * ((m : ℤ) + 7) ^ 5 : ℤ) ≠ 0 := by positivity
  have key : (-1 * (((m : ℤ) + 4) * ((m : ℤ) + 10) * ((m : ℤ) + 5) ^ 2 * ((m : ℤ) + 6) ^ 3 * ((m : ℤ) + 9) ^ 3 * ((m : ℤ) + 8) ^ 4 * ((m : ℤ) + 7) ^ 5) : ℤ) * (((m : ℤ) + 10) * a (m + 8) + (-3 * (m : ℤ) - 27) * a (m + 7) + (-(m : ℤ) - 10) * a (m + 6) + (3 * (m : ℤ) + 15) * a (m + 5)) = 0 := by
    rw [a0, a1, a2, a3]
    linear_combination (-(m : ℤ) ^ 19 - 136 * (m : ℤ) ^ 18 - 8739 * (m : ℤ) ^ 17 - 352656 * (m : ℤ) ^ 16 - 10019370 * (m : ℤ) ^ 15 - 212932992 * (m : ℤ) ^ 14 - 3510242518 * (m : ℤ) ^ 13 - 45932373472 * (m : ℤ) ^ 12 - 484113964869 * (m : ℤ) ^ 11 - 4145883437448 * (m : ℤ) ^ 10 - 28966622323047 * (m : ℤ) ^ 9 - 165108055686288 * (m : ℤ) ^ 8 - 764564899812448 * (m : ℤ) ^ 7 - 2851009223988784 * (m : ℤ) ^ 6 - 8435628961503696 * (m : ℤ) ^ 5 - 19352182649131584 * (m : ℤ) ^ 4 - 33190357344141312 * (m : ℤ) ^ 3 - 40049993263472640 * (m : ℤ) ^ 2 - 30326340280320000 * (m : ℤ) - 10840053547008000) * c0 + (-(m : ℤ) ^ 19 - 135 * (m : ℤ) ^ 18 - 8612 * (m : ℤ) ^ 17 - 345060 * (m : ℤ) ^ 16 - 9735078 * (m : ℤ) ^ 15 - 205472250 * (m : ℤ) ^ 14 - 3364456204 * (m : ℤ) ^ 13 - 43734207780 * (m : ℤ) ^ 12 - 457965082625 * (m : ℤ) ^ 11 - 3897109412775 * (m : ℤ) ^ 10 - 27059705107656 * (m : ℤ) ^ 9 - 153303688301760 * (m : ℤ) ^ 8 - 705696150586912 * (m : ℤ) ^ 7 - 2616263067206160 * (m : ℤ) ^ 6 - 7697335148558528 * (m : ℤ) ^ 5 - 17561198004134400 * (m : ℤ) ^ 4 - 29957036499984384 * (m : ℤ) ^ 3 - 35959523516743680 * (m : ℤ) ^ 2 - 27090574737408000 * (m : ℤ) - 9635603152896000) * c1 + (-3 * (m : ℤ) ^ 19 - 409 * (m : ℤ) ^ 18 - 26346 * (m : ℤ) ^ 17 - 1065802 * (m : ℤ) ^ 16 - 30355690 * (m : ℤ) ^ 15 - 646721998 * (m : ℤ) ^ 14 - 10687737112 * (m : ℤ) ^ 13 - 140197072784 * (m : ℤ) ^ 12 - 1481272814827 * (m : ℤ) ^ 11 - 12716465797697 * (m : ℤ) ^ 10 - 89064000548438 * (m : ℤ) ^ 9 - 508884637962926 * (m : ℤ) ^ 8 - 2362123355275664 * (m : ℤ) ^ 7 - 8829032074297776 * (m : ℤ) ^ 6 - 26184607046631104 * (m : ℤ) ^ 5 - 60208709424883488 * (m : ℤ) ^ 4 - 103496947506642816 * (m : ℤ) ^ 3 - 125166654184965120 * (m : ℤ) ^ 2 - 94986088694784000 * (m : ℤ) - 34025723633664000) * c2 + (-3 * (m : ℤ) ^ 19 - 413 * (m : ℤ) ^ 18 - 26864 * (m : ℤ) ^ 17 - 1097388 * (m : ℤ) ^ 16 - 31560642 * (m : ℤ) ^ 15 - 678946686 * (m : ℤ) ^ 14 - 11329280028 * (m : ℤ) ^ 13 - 150050038316 * (m : ℤ) ^ 12 - 1600629668051 * (m : ℤ) ^ 11 - 13872503487069 * (m : ℤ) ^ 10 - 98082859982652 * (m : ℤ) ^ 9 - 565690162010304 * (m : ℤ) ^ 8 - 2650281747977760 * (m : ℤ) ^ 7 - 9997480329696752 * (m : ℤ) ^ 6 - 29920256713907456 * (m : ℤ) ^ 5 - 69417691575028992 * (m : ℤ) ^ 4 - 120385949174636544 * (m : ℤ) ^ 3 - 146864268203950080 * (m : ℤ) ^ 2 - 112409907757056000 * (m : ℤ) - 40607184715776000) * c3 + (-4 * (m : ℤ) ^ 20 - 586 * (m : ℤ) ^ 19 - 40680 * (m : ℤ) ^ 18 - 1779210 * (m : ℤ) ^ 17 - 54983064 * (m : ℤ) ^ 16 - 1276119156 * (m : ℤ) ^ 15 - 23079372640 * (m : ℤ) ^ 14 - 333048357220 * (m : ℤ) ^ 13 - 3894517712484 * (m : ℤ) ^ 12 - 37265193585666 * (m : ℤ) ^ 11 - 293360848063800 * (m : ℤ) ^ 10 - 1903210180770930 * (m : ℤ) ^ 9 - 10157138662745824 * (m : ℤ) ^ 8 - 44346674283609856 * (m : ℤ) ^ 7 - 156843300882569760 * (m : ℤ) ^ 6 - 442408474264364640 * (m : ℤ) ^ 5 - 971857357185354624 * (m : ℤ) ^ 4 - 1602291377480564736 * (m : ℤ) ^ 3 - 1865014594507653120 * (m : ℤ) ^ 2 - 1366399810879488000 * (m : ℤ) - 473865197912064000) * c4 + (-4 * (m : ℤ) ^ 20 - 582 * (m : ℤ) ^ 19 - 40130 * (m : ℤ) ^ 18 - 1743480 * (m : ℤ) ^ 17 - 53525424 * (m : ℤ) ^ 16 - 1234254852 * (m : ℤ) ^ 15 - 22180032220 * (m : ℤ) ^ 14 - 318063048360 * (m : ℤ) ^ 13 - 3696337135004 * (m : ℤ) ^ 12 - 35154301070502 * (m : ℤ) ^ 11 - 275093687114610 * (m : ℤ) ^ 10 - 1774253781249840 * (m : ℤ) ^ 9 - 9414536077664704 * (m : ℤ) ^ 8 - 40872958886594112 * (m : ℤ) ^ 7 - 143760065172101600 * (m : ℤ) ^ 6 - 403314294776008320 * (m : ℤ) ^ 5 - 881296498316196864 * (m : ℤ) ^ 4 - 1445481750117629952 * (m : ℤ) ^ 3 - 1674009863293501440 * (m : ℤ) ^ 2 - 1220427797299200000 * (m : ℤ) - 421213509255168000) * c5 + (3 * (m : ℤ) ^ 19 + 408 * (m : ℤ) ^ 18 + 26217 * (m : ℤ) ^ 17 + 1057968 * (m : ℤ) ^ 16 + 30058110 * (m : ℤ) ^ 15 + 638798976 * (m : ℤ) ^ 14 + 10530727554 * (m : ℤ) ^ 13 + 137797120416 * (m : ℤ) ^ 12 + 1452341894607 * (m : ℤ) ^ 11 + 12437650312344 * (m : ℤ) ^ 10 + 86899866969141 * (m : ℤ) ^ 9 + 495324167058864 * (m : ℤ) ^ 8 + 2293694699437344 * (m : ℤ) ^ 7 + 8553027671966352 * (m : ℤ) ^ 6 + 25306886884511088 * (m : ℤ) ^ 5 + 58056547947394752 * (m : ℤ) ^ 4 + 99571072032423936 * (m : ℤ) ^ 3 + 120149979790417920 * (m : ℤ) ^ 2 + 90979020840960000 * (m : ℤ) + 32520160641024000) * c6 + (3 * (m : ℤ) ^ 19 + 405 * (m : ℤ) ^ 18 + 25833 * (m : ℤ) ^ 17 + 1034823 * (m : ℤ) ^ 16 + 29185302 * (m : ℤ) ^ 15 + 615723330 * (m : ℤ) ^ 14 + 10076533746 * (m : ℤ) ^ 13 + 130899943326 * (m : ℤ) ^ 12 + 1369722190911 * (m : ℤ) ^ 11 + 11646266047305 * (m : ℤ) ^ 10 + 80793290777109 * (m : ℤ) ^ 9 + 457276909625979 * (m : ℤ) ^ 8 + 2102748591841560 * (m : ℤ) ^ 7 + 7786901833295280 * (m : ℤ) ^ 6 + 22882865921913312 * (m : ℤ) ^ 5 + 52141828763665872 * (m : ℤ) ^ 4 + 88832277554860224 * (m : ℤ) ^ 3 + 106489263578503680 * (m : ℤ) ^ 2 + 80114770745856000 * (m : ℤ) + 28455140560896000) * c7 + (9 * (m : ℤ) ^ 19 + 1227 * (m : ℤ) ^ 18 + 79041 * (m : ℤ) ^ 17 + 3197775 * (m : ℤ) ^ 16 + 91088346 * (m : ℤ) ^ 15 + 1940929734 * (m : ℤ) ^ 14 + 32082327642 * (m : ℤ) ^ 13 + 420945267750 * (m : ℤ) ^ 12 + 4448842635813 * (m : ℤ) ^ 11 + 38205193871391 * (m : ℤ) ^ 10 + 267682934944293 * (m : ℤ) ^ 9 + 1530095606079675 * (m : ℤ) ^ 8 + 7105593788482200 * (m : ℤ) ^ 7 + 26572155991741008 * (m : ℤ) ^ 6 + 78848303333277024 * (m : ℤ) ^ 5 + 181407052931086800 * (m : ℤ) ^ 4 + 312022619606077632 * (m : ℤ) ^ 3 + 377593981319600640 * (m : ℤ) ^ 2 + 286739464886784000 * (m : ℤ) + 102786936311808000) * c8 + (5 * (m : ℤ) ^ 19 + 681 * (m : ℤ) ^ 18 + 43825 * (m : ℤ) ^ 17 + 1771233 * (m : ℤ) ^ 16 + 50401062 * (m : ℤ) ^ 15 + 1072817850 * (m : ℤ) ^ 14 + 17713771082 * (m : ℤ) ^ 13 + 232160807754 * (m : ℤ) ^ 12 + 2450851826041 * (m : ℤ) ^ 11 + 21022641893637 * (m : ℤ) ^ 10 + 147118788144981 * (m : ℤ) ^ 9 + 839916083731173 * (m : ℤ) ^ 8 + 3895601875479932 * (m : ℤ) ^ 7 + 14549383178675832 * (m : ℤ) ^ 6 + 43116184541944912 * (m : ℤ) ^ 5 + 99064682083457040 * (m : ℤ) ^ 4 + 170158666437869760 * (m : ℤ) ^ 3 + 205628436327283200 * (m : ℤ) ^ 2 + 155927548869120000 * (m : ℤ) + 55813370941440000) * c9 + (4 * (m : ℤ) ^ 19 + 550 * (m : ℤ) ^ 18 + 35730 * (m : ℤ) ^ 17 + 1457640 * (m : ℤ) ^ 16 + 41864304 * (m : ℤ) ^ 15 + 899340420 * (m : ℤ) ^ 14 + 14985308860 * (m : ℤ) ^ 13 + 198180577480 * (m : ℤ) ^ 12 + 2110892515164 * (m : ℤ) ^ 11 + 18267160949190 * (m : ℤ) ^ 10 + 128956399521090 * (m : ℤ) ^ 9 + 742602585081120 * (m : ℤ) ^ 8 + 3473715397015744 * (m : ℤ) ^ 7 + 13083235710468160 * (m : ℤ) ^ 6 + 39094179488356320 * (m : ℤ) ^ 5 + 90560858869157760 * (m : ℤ) ^ 4 + 156809627362934784 * (m : ℤ) ^ 3 + 191004731214151680 * (m : ℤ) ^ 2 + 145972013580288000 * (m : ℤ) + 52651688656896000) * c10 + (-4 * (m : ℤ) ^ 19 - 548 * (m : ℤ) ^ 18 - 35476 * (m : ℤ) ^ 17 - 1442460 * (m : ℤ) ^ 16 - 41297088 * (m : ℤ) ^ 15 - 884491800 * (m : ℤ) ^ 14 - 14696143048 * (m : ℤ) ^ 13 - 193839426104 * (m : ℤ) ^ 12 - 2059525760068 * (m : ℤ) ^ 11 - 17781570205716 * (m : ℤ) ^ 10 - 125261804306436 * (m : ℤ) ^ 9 - 719926821951852 * (m : ℤ) ^ 8 - 3361724226754744 * (m : ℤ) ^ 7 - 12641508730175216 * (m : ℤ) ^ 6 - 37721721736649440 * (m : ℤ) ^ 5 - 87276011098733184 * (m : ℤ) ^ 4 - 150966476959850496 * (m : ℤ) ^ 3 - 183731116930744320 * (m : ℤ) ^ 2 - 140318470914048000 * (m : ℤ) - 50586916552704000) * c11 + (-8 * (m : ℤ) ^ 19 - 1090 * (m : ℤ) ^ 18 - 70172 * (m : ℤ) ^ 17 - 2837166 * (m : ℤ) ^ 16 - 80764764 * (m : ℤ) ^ 15 - 1719843852 * (m : ℤ) ^ 14 - 28409526632 * (m : ℤ) ^ 13 - 372513953884 * (m : ℤ) ^ 12 - 3934446669248 * (m : ℤ) ^ 11 - 33766085727546 * (m : ℤ) ^ 10 - 236430636091500 * (m : ℤ) ^ 9 - 1350611745093654 * (m : ℤ) ^ 8 - 6268251512252060 * (m : ℤ) ^ 7 - 23426809709020312 * (m : ℤ) ^ 6 - 69474634637346896 * (m : ℤ) ^ 5 - 159751101444156096 * (m : ℤ) ^ 4 - 274625382544773120 * (m : ℤ) ^ 3 - 332165518046208000 * (m : ℤ) ^ 2 - 252117277138944000 * (m : ℤ) - 90333779558400000) * c12 + ((m : ℤ) ^ 19 + 138 * (m : ℤ) ^ 18 + 8995 * (m : ℤ) ^ 17 + 368086 * (m : ℤ) ^ 16 + 10601242 * (m : ℤ) ^ 15 + 228316756 * (m : ℤ) ^ 14 + 3813038390 * (m : ℤ) ^ 13 + 50530491532 * (m : ℤ) ^ 12 + 539193767333 * (m : ℤ) ^ 11 + 4673472947474 * (m : ℤ) ^ 10 + 33037673117735 * (m : ℤ) ^ 9 + 190472893974878 * (m : ℤ) ^ 8 + 891862304876304 * (m : ℤ) ^ 7 + 3361759783102832 * (m : ℤ) ^ 6 + 10051642936568880 * (m : ℤ) ^ 5 + 23295328771617504 * (m : ℤ) ^ 4 + 40349553662517120 * (m : ℤ) ^ 3 + 49157137404748800 * (m : ℤ) ^ 2 + 37569173677056000 * (m : ℤ) + 13550066933760000) * c13 + ((m : ℤ) ^ 19 + 137 * (m : ℤ) ^ 18 + 8864 * (m : ℤ) ^ 17 + 360008 * (m : ℤ) ^ 16 + 10289702 * (m : ℤ) ^ 15 + 219896294 * (m : ℤ) ^ 14 + 3643664868 * (m : ℤ) ^ 13 + 47903067796 * (m : ℤ) ^ 12 + 507055241953 * (m : ℤ) ^ 11 + 4359248857801 * (m : ℤ) ^ 10 + 30563768797972 * (m : ℤ) ^ 9 + 174752551095484 * (m : ℤ) ^ 8 + 811431811057184 * (m : ℤ) ^ 7 + 3032910934960368 * (m : ℤ) ^ 6 + 8991825090463296 * (m : ℤ) ^ 5 + 20662410757787712 * (m : ℤ) ^ 4 + 35484650987708160 * (m : ℤ) ^ 3 + 42861902465894400 * (m : ℤ) ^ 2 + 32478680844288000 * (m : ℤ) + 11614343086080000) * c14 + (3 * (m : ℤ) ^ 19 + 415 * (m : ℤ) ^ 18 + 27118 * (m : ℤ) ^ 17 + 1112586 * (m : ℤ) ^ 16 + 32129922 * (m : ℤ) ^ 15 + 693905874 * (m : ℤ) ^ 14 + 11622118752 * (m : ℤ) ^ 13 + 154475865016 * (m : ℤ) ^ 12 + 1653432874747 * (m : ℤ) ^ 11 + 14376641698647 * (m : ℤ) ^ 10 + 101963379253002 * (m : ℤ) ^ 9 + 589828099963350 * (m : ℤ) ^ 8 + 2771323643250888 * (m : ℤ) ^ 7 + 10483151776272064 * (m : ℤ) ^ 6 + 31458302879170528 * (m : ℤ) ^ 5 + 73177202680743648 * (m : ℤ) ^ 4 + 127229609577651840 * (m : ℤ) ^ 3 + 155600177010969600 * (m : ℤ) ^ 2 + 119387304594432000 * (m : ℤ) + 43231165931520000) * c15 + (3 * (m : ℤ) ^ 19 + 411 * (m : ℤ) ^ 18 + 26602 * (m : ℤ) ^ 17 + 1081238 * (m : ℤ) ^ 16 + 30938246 * (m : ℤ) ^ 15 + 662142194 * (m : ℤ) ^ 14 + 10991736392 * (m : ℤ) ^ 13 + 144822780848 * (m : ℤ) ^ 12 + 1536818121987 * (m : ℤ) ^ 11 + 13250033960659 * (m : ℤ) ^ 10 + 93194670951190 * (m : ℤ) ^ 9 + 534715962071410 * (m : ℤ) ^ 8 + 2492293924434556 * (m : ℤ) ^ 7 + 9353665300047976 * (m : ℤ) ^ 6 + 27852685958788016 * (m : ℤ) ^ 5 + 64300416307154304 * (m : ℤ) ^ 4 + 110967889467633408 * (m : ℤ) ^ 3 + 134727460931266560 * (m : ℤ) ^ 2 + 102637916301312000 * (m : ℤ) + 36907801362432000) * c16 + (4 * (m : ℤ) ^ 18 + 516 * (m : ℤ) ^ 17 + 31348 * (m : ℤ) ^ 16 + 1191676 * (m : ℤ) ^ 15 + 31763680 * (m : ℤ) ^ 14 + 630382360 * (m : ℤ) ^ 13 + 9653084168 * (m : ℤ) ^ 12 + 116614752760 * (m : ℤ) ^ 11 + 1126607737988 * (m : ℤ) ^ 10 + 8768708301812 * (m : ℤ) ^ 9 + 55112137891940 * (m : ℤ) ^ 8 + 279029718816332 * (m : ℤ) ^ 7 + 1129486476224088 * (m : ℤ) ^ 6 + 3605616920382512 * (m : ℤ) ^ 5 + 8876786373589344 * (m : ℤ) ^ 4 + 16261720110018432 * (m : ℤ) ^ 3 + 20872716079703040 * (m : ℤ) ^ 2 + 16749388293120000 * (m : ℤ) + 6323364569088000) * c17 + (4 * (m : ℤ) ^ 20 + 566 * (m : ℤ) ^ 19 + 37948 * (m : ℤ) ^ 18 + 1602882 * (m : ℤ) ^ 17 + 47835912 * (m : ℤ) ^ 16 + 1072158108 * (m : ℤ) ^ 15 + 18725495896 * (m : ℤ) ^ 14 + 260954829284 * (m : ℤ) ^ 13 + 2946968075860 * (m : ℤ) ^ 12 + 27234040976910 * (m : ℤ) ^ 11 + 207075924916044 * (m : ℤ) ^ 10 + 1297697913852186 * (m : ℤ) ^ 9 + 6690636824348128 * (m : ℤ) ^ 8 + 28224464691828992 * (m : ℤ) ^ 7 + 96464718773768032 * (m : ℤ) ^ 6 + 262992567749607648 * (m : ℤ) ^ 5 + 558509447657460096 * (m : ℤ) ^ 4 + 890387834624999424 * (m : ℤ) ^ 3 + 1002405212917678080 * (m : ℤ) ^ 2 + 710539700355072000 * (m : ℤ) + 238481178034176000) * c18 + (4 * (m : ℤ) ^ 20 + 566 * (m : ℤ) ^ 19 + 37948 * (m : ℤ) ^ 18 + 1602882 * (m : ℤ) ^ 17 + 47835912 * (m : ℤ) ^ 16 + 1072158108 * (m : ℤ) ^ 15 + 18725495896 * (m : ℤ) ^ 14 + 260954829284 * (m : ℤ) ^ 13 + 2946968075860 * (m : ℤ) ^ 12 + 27234040976910 * (m : ℤ) ^ 11 + 207075924916044 * (m : ℤ) ^ 10 + 1297697913852186 * (m : ℤ) ^ 9 + 6690636824348128 * (m : ℤ) ^ 8 + 28224464691828992 * (m : ℤ) ^ 7 + 96464718773768032 * (m : ℤ) ^ 6 + 262992567749607648 * (m : ℤ) ^ 5 + 558509447657460096 * (m : ℤ) ^ 4 + 890387834624999424 * (m : ℤ) ^ 3 + 1002405212917678080 * (m : ℤ) ^ 2 + 710539700355072000 * (m : ℤ) + 238481178034176000) * c19 + (-3 * (m : ℤ) ^ 19 - 402 * (m : ℤ) ^ 18 - 25443 * (m : ℤ) ^ 17 - 1010952 * (m : ℤ) ^ 16 - 28271286 * (m : ℤ) ^ 15 - 591190524 * (m : ℤ) ^ 14 - 9586388766 * (m : ℤ) ^ 13 - 123346036824 * (m : ℤ) ^ 12 - 1277905238919 * (m : ℤ) ^ 11 - 10754023112946 * (m : ℤ) ^ 10 - 73809956740239 * (m : ℤ) ^ 9 - 413153804722896 * (m : ℤ) ^ 8 - 1878238901671392 * (m : ℤ) ^ 7 - 6873828857453328 * (m : ℤ) ^ 6 - 19955223242169552 * (m : ℤ) ^ 5 - 44904419674763328 * (m : ℤ) ^ 4 - 75522874046054400 * (m : ℤ) ^ 3 - 89345221630156800 * (m : ℤ) ^ 2 - 66312368381952000 * (m : ℤ) - 23228686172160000) * c20 + (-3 * (m : ℤ) ^ 19 - 399 * (m : ℤ) ^ 18 - 25059 * (m : ℤ) ^ 17 - 987813 * (m : ℤ) ^ 16 - 27399168 * (m : ℤ) ^ 15 - 568151946 * (m : ℤ) ^ 14 - 9133429710 * (m : ℤ) ^ 13 - 116477402394 * (m : ℤ) ^ 12 - 1195771008675 * (m : ℤ) ^ 11 - 9968923255491 * (m : ℤ) ^ 10 - 67766532772023 * (m : ℤ) ^ 9 - 375604391791953 * (m : ℤ) ^ 8 - 1690381574534154 * (m : ℤ) ^ 7 - 6122733918605364 * (m : ℤ) ^ 6 - 17587964017804008 * (m : ℤ) ^ 5 - 39152751778787040 * (m : ℤ) ^ 4 - 65128461747148800 * (m : ℤ) ^ 3 - 76188821377536000 * (m : ℤ) ^ 2 - 55905548267520000 * (m : ℤ) - 19357238476800000) * c21 + (-9 * (m : ℤ) ^ 19 - 1209 * (m : ℤ) ^ 18 - 76719 * (m : ℤ) ^ 17 - 3056733 * (m : ℤ) ^ 16 - 85728564 * (m : ℤ) ^ 15 - 1798141446 * (m : ℤ) ^ 14 - 29250546030 * (m : ℤ) ^ 13 - 377620559634 * (m : ℤ) ^ 12 - 3926018142201 * (m : ℤ) ^ 11 - 33160596680781 * (m : ℤ) ^ 10 - 228476356481403 * (m : ℤ) ^ 9 - 1284082363573713 * (m : ℤ) ^ 8 - 5862315175642890 * (m : ℤ) ^ 7 - 21549590448025044 * (m : ℤ) ^ 6 - 62850074144484648 * (m : ℤ) ^ 5 - 142113719400945120 * (m : ℤ) ^ 4 - 240222407825627136 * (m : ℤ) ^ 3 - 285684022798110720 * (m : ℤ) ^ 2 - 213196937490432000 * (m : ℤ) - 75106085289984000) * c22 + (-5 * (m : ℤ) ^ 19 - 671 * (m : ℤ) ^ 18 - 42537 * (m : ℤ) ^ 17 - 1693125 * (m : ℤ) ^ 16 - 47437908 * (m : ℤ) ^ 15 - 994017930 * (m : ℤ) ^ 14 - 16153914746 * (m : ℤ) ^ 13 - 208342149338 * (m : ℤ) ^ 12 - 2163998938413 * (m : ℤ) ^ 11 - 18260690130387 * (m : ℤ) ^ 10 - 125699777418117 * (m : ℤ) ^ 9 - 705820503164529 * (m : ℤ) ^ 8 - 3219511374159050 * (m : ℤ) ^ 7 - 11824752366582932 * (m : ℤ) ^ 6 - 34459221940811400 * (m : ℤ) ^ 5 - 77857117077050208 * (m : ℤ) ^ 4 - 131509176435431424 * (m : ℤ) ^ 3 - 156288807904481280 * (m : ℤ) ^ 2 - 116558228828160000 * (m : ℤ) - 41037345570816000) * c23 + (-4 * (m : ℤ) ^ 19 - 538 * (m : ℤ) ^ 18 - 34182 * (m : ℤ) ^ 17 - 1363608 * (m : ℤ) ^ 16 - 38290656 * (m : ℤ) ^ 15 - 804123516 * (m : ℤ) ^ 14 - 13096631284 * (m : ℤ) ^ 13 - 169278410296 * (m : ℤ) ^ 12 - 1762019203788 * (m : ℤ) ^ 11 - 14899906550394 * (m : ℤ) ^ 10 - 102776579063286 * (m : ℤ) ^ 9 - 578261860409184 * (m : ℤ) ^ 8 - 2642803801483840 * (m : ℤ) ^ 7 - 9724838081442112 * (m : ℤ) ^ 6 - 28390852203673248 * (m : ℤ) ^ 5 - 64256602323894912 * (m : ℤ) ^ 4 - 108713231390195712 * (m : ℤ) ^ 3 - 129395214893629440 * (m : ℤ) ^ 2 - 96638708662272000 * (m : ℤ) - 34068739719168000) * c24
  exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero (by norm_num) hF)

theorem OMA.a026135_t0_0 : OMA.a026135_gN 0 0 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_1 : OMA.a026135_gN 0 1 = 1 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_2 : OMA.a026135_gN 0 2 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_3 : OMA.a026135_gN 0 3 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_4 : OMA.a026135_gN 0 4 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_5 : OMA.a026135_gN 0 5 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_6 : OMA.a026135_gN 0 6 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_7 : OMA.a026135_gN 0 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_8 : OMA.a026135_gN 0 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_9 : OMA.a026135_gN 0 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_10 : OMA.a026135_gN 0 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_11 : OMA.a026135_gN 0 11 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_12 : OMA.a026135_gN 0 12 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_13 : OMA.a026135_gN 0 13 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_14 : OMA.a026135_gN 0 14 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t0_15 : OMA.a026135_gN 0 15 = 0 := by
  rw [OMA.a026135_gN]
  norm_num
theorem OMA.a026135_t1_0 : OMA.a026135_gN 1 0 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_1]
theorem OMA.a026135_t1_1 : OMA.a026135_gN 1 1 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_0, OMA.a026135_t0_2]
theorem OMA.a026135_t1_2 : OMA.a026135_gN 1 2 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_1, OMA.a026135_t0_3]
theorem OMA.a026135_t1_3 : OMA.a026135_gN 1 3 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_2, OMA.a026135_t0_4]
theorem OMA.a026135_t1_4 : OMA.a026135_gN 1 4 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_3, OMA.a026135_t0_5]
theorem OMA.a026135_t1_5 : OMA.a026135_gN 1 5 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_4, OMA.a026135_t0_6]
theorem OMA.a026135_t1_6 : OMA.a026135_gN 1 6 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_5, OMA.a026135_t0_7]
theorem OMA.a026135_t1_7 : OMA.a026135_gN 1 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_6, OMA.a026135_t0_8]
theorem OMA.a026135_t1_8 : OMA.a026135_gN 1 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_7, OMA.a026135_t0_9]
theorem OMA.a026135_t1_9 : OMA.a026135_gN 1 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_8, OMA.a026135_t0_10]
theorem OMA.a026135_t1_10 : OMA.a026135_gN 1 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_9, OMA.a026135_t0_11]
theorem OMA.a026135_t1_11 : OMA.a026135_gN 1 11 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_10, OMA.a026135_t0_12]
theorem OMA.a026135_t1_12 : OMA.a026135_gN 1 12 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_11, OMA.a026135_t0_13]
theorem OMA.a026135_t1_13 : OMA.a026135_gN 1 13 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_12, OMA.a026135_t0_14]
theorem OMA.a026135_t1_14 : OMA.a026135_gN 1 14 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t0_13, OMA.a026135_t0_15]
theorem OMA.a026135_t2_0 : OMA.a026135_gN 2 0 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_0, OMA.a026135_t1_1]
theorem OMA.a026135_t2_1 : OMA.a026135_gN 2 1 = 2 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_0, OMA.a026135_t1_1, OMA.a026135_t1_2]
theorem OMA.a026135_t2_2 : OMA.a026135_gN 2 2 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_1, OMA.a026135_t1_2, OMA.a026135_t1_3]
theorem OMA.a026135_t2_3 : OMA.a026135_gN 2 3 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_2, OMA.a026135_t1_3, OMA.a026135_t1_4]
theorem OMA.a026135_t2_4 : OMA.a026135_gN 2 4 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_3, OMA.a026135_t1_4, OMA.a026135_t1_5]
theorem OMA.a026135_t2_5 : OMA.a026135_gN 2 5 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_4, OMA.a026135_t1_5, OMA.a026135_t1_6]
theorem OMA.a026135_t2_6 : OMA.a026135_gN 2 6 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_5, OMA.a026135_t1_6, OMA.a026135_t1_7]
theorem OMA.a026135_t2_7 : OMA.a026135_gN 2 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_6, OMA.a026135_t1_7, OMA.a026135_t1_8]
theorem OMA.a026135_t2_8 : OMA.a026135_gN 2 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_7, OMA.a026135_t1_8, OMA.a026135_t1_9]
theorem OMA.a026135_t2_9 : OMA.a026135_gN 2 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_8, OMA.a026135_t1_9, OMA.a026135_t1_10]
theorem OMA.a026135_t2_10 : OMA.a026135_gN 2 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_9, OMA.a026135_t1_10, OMA.a026135_t1_11]
theorem OMA.a026135_t2_11 : OMA.a026135_gN 2 11 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_10, OMA.a026135_t1_11, OMA.a026135_t1_12]
theorem OMA.a026135_t2_12 : OMA.a026135_gN 2 12 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_11, OMA.a026135_t1_12, OMA.a026135_t1_13]
theorem OMA.a026135_t2_13 : OMA.a026135_gN 2 13 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t1_12, OMA.a026135_t1_13, OMA.a026135_t1_14]
theorem OMA.a026135_t3_0 : OMA.a026135_gN 3 0 = 3 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_0, OMA.a026135_t2_1]
theorem OMA.a026135_t3_1 : OMA.a026135_gN 3 1 = 4 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_0, OMA.a026135_t2_1, OMA.a026135_t2_2]
theorem OMA.a026135_t3_2 : OMA.a026135_gN 3 2 = 4 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_1, OMA.a026135_t2_2, OMA.a026135_t2_3]
theorem OMA.a026135_t3_3 : OMA.a026135_gN 3 3 = 2 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_2, OMA.a026135_t2_3, OMA.a026135_t2_4]
theorem OMA.a026135_t3_4 : OMA.a026135_gN 3 4 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_3, OMA.a026135_t2_4, OMA.a026135_t2_5]
theorem OMA.a026135_t3_5 : OMA.a026135_gN 3 5 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_4, OMA.a026135_t2_5, OMA.a026135_t2_6]
theorem OMA.a026135_t3_6 : OMA.a026135_gN 3 6 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_5, OMA.a026135_t2_6, OMA.a026135_t2_7]
theorem OMA.a026135_t3_7 : OMA.a026135_gN 3 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_6, OMA.a026135_t2_7, OMA.a026135_t2_8]
theorem OMA.a026135_t3_8 : OMA.a026135_gN 3 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_7, OMA.a026135_t2_8, OMA.a026135_t2_9]
theorem OMA.a026135_t3_9 : OMA.a026135_gN 3 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_8, OMA.a026135_t2_9, OMA.a026135_t2_10]
theorem OMA.a026135_t3_10 : OMA.a026135_gN 3 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_9, OMA.a026135_t2_10, OMA.a026135_t2_11]
theorem OMA.a026135_t3_11 : OMA.a026135_gN 3 11 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_10, OMA.a026135_t2_11, OMA.a026135_t2_12]
theorem OMA.a026135_t3_12 : OMA.a026135_gN 3 12 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t2_11, OMA.a026135_t2_12, OMA.a026135_t2_13]
theorem OMA.a026135_t4_0 : OMA.a026135_gN 4 0 = 7 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_0, OMA.a026135_t3_1]
theorem OMA.a026135_t4_1 : OMA.a026135_gN 4 1 = 11 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_0, OMA.a026135_t3_1, OMA.a026135_t3_2]
theorem OMA.a026135_t4_2 : OMA.a026135_gN 4 2 = 10 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_1, OMA.a026135_t3_2, OMA.a026135_t3_3]
theorem OMA.a026135_t4_3 : OMA.a026135_gN 4 3 = 7 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_2, OMA.a026135_t3_3, OMA.a026135_t3_4]
theorem OMA.a026135_t4_4 : OMA.a026135_gN 4 4 = 3 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_3, OMA.a026135_t3_4, OMA.a026135_t3_5]
theorem OMA.a026135_t4_5 : OMA.a026135_gN 4 5 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_4, OMA.a026135_t3_5, OMA.a026135_t3_6]
theorem OMA.a026135_t4_6 : OMA.a026135_gN 4 6 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_5, OMA.a026135_t3_6, OMA.a026135_t3_7]
theorem OMA.a026135_t4_7 : OMA.a026135_gN 4 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_6, OMA.a026135_t3_7, OMA.a026135_t3_8]
theorem OMA.a026135_t4_8 : OMA.a026135_gN 4 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_7, OMA.a026135_t3_8, OMA.a026135_t3_9]
theorem OMA.a026135_t4_9 : OMA.a026135_gN 4 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_8, OMA.a026135_t3_9, OMA.a026135_t3_10]
theorem OMA.a026135_t4_10 : OMA.a026135_gN 4 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_9, OMA.a026135_t3_10, OMA.a026135_t3_11]
theorem OMA.a026135_t4_11 : OMA.a026135_gN 4 11 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t3_10, OMA.a026135_t3_11, OMA.a026135_t3_12]
theorem OMA.a026135_t5_0 : OMA.a026135_gN 5 0 = 18 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_0, OMA.a026135_t4_1]
theorem OMA.a026135_t5_1 : OMA.a026135_gN 5 1 = 28 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_0, OMA.a026135_t4_1, OMA.a026135_t4_2]
theorem OMA.a026135_t5_2 : OMA.a026135_gN 5 2 = 28 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_1, OMA.a026135_t4_2, OMA.a026135_t4_3]
theorem OMA.a026135_t5_3 : OMA.a026135_gN 5 3 = 20 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_2, OMA.a026135_t4_3, OMA.a026135_t4_4]
theorem OMA.a026135_t5_4 : OMA.a026135_gN 5 4 = 11 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_3, OMA.a026135_t4_4, OMA.a026135_t4_5]
theorem OMA.a026135_t5_5 : OMA.a026135_gN 5 5 = 4 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_4, OMA.a026135_t4_5, OMA.a026135_t4_6]
theorem OMA.a026135_t5_6 : OMA.a026135_gN 5 6 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_5, OMA.a026135_t4_6, OMA.a026135_t4_7]
theorem OMA.a026135_t5_7 : OMA.a026135_gN 5 7 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_6, OMA.a026135_t4_7, OMA.a026135_t4_8]
theorem OMA.a026135_t5_8 : OMA.a026135_gN 5 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_7, OMA.a026135_t4_8, OMA.a026135_t4_9]
theorem OMA.a026135_t5_9 : OMA.a026135_gN 5 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_8, OMA.a026135_t4_9, OMA.a026135_t4_10]
theorem OMA.a026135_t5_10 : OMA.a026135_gN 5 10 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t4_9, OMA.a026135_t4_10, OMA.a026135_t4_11]
theorem OMA.a026135_t6_0 : OMA.a026135_gN 6 0 = 46 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_0, OMA.a026135_t5_1]
theorem OMA.a026135_t6_1 : OMA.a026135_gN 6 1 = 74 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_0, OMA.a026135_t5_1, OMA.a026135_t5_2]
theorem OMA.a026135_t6_2 : OMA.a026135_gN 6 2 = 76 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_1, OMA.a026135_t5_2, OMA.a026135_t5_3]
theorem OMA.a026135_t6_3 : OMA.a026135_gN 6 3 = 59 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_2, OMA.a026135_t5_3, OMA.a026135_t5_4]
theorem OMA.a026135_t6_4 : OMA.a026135_gN 6 4 = 35 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_3, OMA.a026135_t5_4, OMA.a026135_t5_5]
theorem OMA.a026135_t6_5 : OMA.a026135_gN 6 5 = 16 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_4, OMA.a026135_t5_5, OMA.a026135_t5_6]
theorem OMA.a026135_t6_6 : OMA.a026135_gN 6 6 = 5 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_5, OMA.a026135_t5_6, OMA.a026135_t5_7]
theorem OMA.a026135_t6_7 : OMA.a026135_gN 6 7 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_6, OMA.a026135_t5_7, OMA.a026135_t5_8]
theorem OMA.a026135_t6_8 : OMA.a026135_gN 6 8 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_7, OMA.a026135_t5_8, OMA.a026135_t5_9]
theorem OMA.a026135_t6_9 : OMA.a026135_gN 6 9 = 0 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t5_8, OMA.a026135_t5_9, OMA.a026135_t5_10]
theorem OMA.a026135_t7_0 : OMA.a026135_gN 7 0 = 120 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_0, OMA.a026135_t6_1]
theorem OMA.a026135_t7_1 : OMA.a026135_gN 7 1 = 196 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_0, OMA.a026135_t6_1, OMA.a026135_t6_2]
theorem OMA.a026135_t7_2 : OMA.a026135_gN 7 2 = 209 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_1, OMA.a026135_t6_2, OMA.a026135_t6_3]
theorem OMA.a026135_t7_3 : OMA.a026135_gN 7 3 = 170 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_2, OMA.a026135_t6_3, OMA.a026135_t6_4]
theorem OMA.a026135_t7_4 : OMA.a026135_gN 7 4 = 110 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_3, OMA.a026135_t6_4, OMA.a026135_t6_5]
theorem OMA.a026135_t7_5 : OMA.a026135_gN 7 5 = 56 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_4, OMA.a026135_t6_5, OMA.a026135_t6_6]
theorem OMA.a026135_t7_6 : OMA.a026135_gN 7 6 = 22 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_5, OMA.a026135_t6_6, OMA.a026135_t6_7]
theorem OMA.a026135_t7_7 : OMA.a026135_gN 7 7 = 6 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_6, OMA.a026135_t6_7, OMA.a026135_t6_8]
theorem OMA.a026135_t7_8 : OMA.a026135_gN 7 8 = 1 := by
  rw [OMA.a026135_gN]
  norm_num [OMA.a026135_t6_7, OMA.a026135_t6_8, OMA.a026135_t6_9]
theorem OMA.a026135_av0 : a 0 = 1 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t0_0, OMA.a026135_t0_1]
theorem OMA.a026135_av1 : a 1 = 2 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t1_0, OMA.a026135_t1_1, OMA.a026135_t1_2]
theorem OMA.a026135_av2 : a 2 = 5 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t2_0, OMA.a026135_t2_1, OMA.a026135_t2_2, OMA.a026135_t2_3]
theorem OMA.a026135_av3 : a 3 = 14 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t3_0, OMA.a026135_t3_1, OMA.a026135_t3_2, OMA.a026135_t3_3, OMA.a026135_t3_4]
theorem OMA.a026135_av4 : a 4 = 39 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t4_0, OMA.a026135_t4_1, OMA.a026135_t4_2, OMA.a026135_t4_3, OMA.a026135_t4_4, OMA.a026135_t4_5]
theorem OMA.a026135_av5 : a 5 = 110 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t5_0, OMA.a026135_t5_1, OMA.a026135_t5_2, OMA.a026135_t5_3, OMA.a026135_t5_4, OMA.a026135_t5_5, OMA.a026135_t5_6]
theorem OMA.a026135_av6 : a 6 = 312 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t6_0, OMA.a026135_t6_1, OMA.a026135_t6_2, OMA.a026135_t6_3, OMA.a026135_t6_4, OMA.a026135_t6_5, OMA.a026135_t6_6, OMA.a026135_t6_7]
theorem OMA.a026135_av7 : a 7 = 890 := by
  rw [OMA.a026135_acount]
  simp [Finset.sum_range_succ, OMA.a026135_t7_0, OMA.a026135_t7_1, OMA.a026135_t7_2, OMA.a026135_t7_3, OMA.a026135_t7_4, OMA.a026135_t7_5, OMA.a026135_t7_6, OMA.a026135_t7_7, OMA.a026135_t7_8]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026135.main := by
  intro n hn
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n
    · norm_num [OMA.a026135_av3, OMA.a026135_av2, OMA.a026135_av1, OMA.a026135_av0]
    · norm_num [OMA.a026135_av4, OMA.a026135_av3, OMA.a026135_av2, OMA.a026135_av1]
    · norm_num [OMA.a026135_av5, OMA.a026135_av4, OMA.a026135_av3, OMA.a026135_av2]
    · norm_num [OMA.a026135_av6, OMA.a026135_av5, OMA.a026135_av4, OMA.a026135_av3]
    · norm_num [OMA.a026135_av7, OMA.a026135_av6, OMA.a026135_av5, OMA.a026135_av4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := OMA.a026135_gen m
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    rw [e1, e2, e3]
    push_cast
    linear_combination h
