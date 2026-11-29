import OMAStatements.S_oeis_a363415
import Mathlib

open OMA.S_oeis_a363415

def xx (n : ℕ) : ZMod 139 := ((value ℤ n).re : ZMod 139)

def yy (n : ℕ) : ZMod 139 := ((value ℤ n).im : ZMod 139)

def go : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b => a == 2 && b == 0
  | m+1, k, a, b =>
    a % 139 != 0 && go m (k+1) ((a + 134*(k+1)*b) % 139) ((b + (k+1)*a) % 139)

lemma hx (n : ℕ) : xx (n+1) = xx n - 5 * ((n : ZMod 139) + 1) * yy n := by
  have h : value ℤ (n+1) = value ℤ n * factor ℤ ((n+1 : ℕ) : ℤ) := Finset.prod_range_succ _ _
  have e : (value ℤ (n+1)).re
      = (value ℤ n).re * 1 + (-5) * (value ℤ n).im * ((n+1 : ℕ) : ℤ) := by
    rw [h]
    rfl
  unfold xx yy
  rw [e]
  push_cast
  ring

lemma hy (n : ℕ) : yy (n+1) = yy n + ((n : ZMod 139) + 1) * xx n := by
  have h : value ℤ (n+1) = value ℤ n * factor ℤ ((n+1 : ℕ) : ℤ) := Finset.prod_range_succ _ _
  have e : (value ℤ (n+1)).im
      = (value ℤ n).re * ((n+1 : ℕ) : ℤ) + (value ℤ n).im * 1
        + 0 * (value ℤ n).im * ((n+1 : ℕ) : ℤ) := by
    rw [h]
    rfl
  unfold xx yy
  rw [e]
  push_cast
  ring

lemma x0 : xx 0 = 1 := by
  have h : value ℤ 0 = 1 := Finset.prod_range_zero _
  unfold xx
  rw [h]
  show ((1 : ℤ) : ZMod 139) = 1
  exact Int.cast_one

lemma y0 : yy 0 = 0 := by
  have h : value ℤ 0 = 1 := Finset.prod_range_zero _
  unfold yy
  rw [h]
  show ((0 : ℤ) : ZMod 139) = 0
  exact Int.cast_zero

lemma go_spec (m : ℕ) : ∀ k a b : ℕ, go m k a b = true → (a : ZMod 139) = xx k →
    (b : ZMod 139) = yy k →
    (∀ i < m, xx (k+i) ≠ 0) ∧ xx (k+m) = 2 ∧ yy (k+m) = 0 := by
  induction m with
  | zero =>
    intro k a b h ha hb
    simp only [go, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_, ?_⟩
    · simpa using ha.symm
    · simpa using hb.symm
  | succ m ih =>
    intro k a b h ha hb
    simp only [go, Bool.and_eq_true, bne_iff_ne] at h
    have h134 : (134 : ZMod 139) = -5 := by decide
    have H := ih (k+1) _ _ h.2
      (by
        rw [ZMod.natCast_mod, hx]
        push_cast
        rw [ha, hb, h134]
        ring)
      (by
        rw [ZMod.natCast_mod, hy]
        push_cast
        rw [ha, hb])
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero =>
        intro h0
        apply h.1
        have h1 : (a : ZMod 139) = 0 := ha.trans h0
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast, ZMod.val_zero] at this
      | succ j =>
        have := H.1 j (by omega)
        rwa [show k+(j+1) = k+1+j by omega]
    · rw [show k+(m+1) = k+1+m by omega]
      exact H.2

lemma per (h1 : xx 139 = 2) (h2 : yy 139 = 0) (n : ℕ) :
    xx (n+139) = 2 * xx n ∧ yy (n+139) = 2 * yy n := by
  induction n with
  | zero =>
    rw [Nat.zero_add, x0, y0, h1, h2]
    simp
  | succ n ih =>
    have hc : ((n+139 : ℕ) : ZMod 139) = (n : ZMod 139) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [show n+1+139 = n+139+1 by omega, hx (n+139), hy (n+139), hx n, hy n, ih.1, ih.2, hc]
    constructor <;> ring

lemma two139 : (2 : ZMod 139) ≠ 0 := by decide

lemma xne (n : ℕ) : xx n ≠ 0 := by
  have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  have hg : go 139 0 1 0 = true := by decide +kernel
  have H := go_spec 139 0 1 0 hg (by rw [x0]; exact Nat.cast_one) (by rw [y0]; exact Nat.cast_zero)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 139
    · have := H.1 n h
      rwa [Nat.zero_add] at this
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+139 := ⟨n-139, by omega⟩
      rw [(per H.2.1 H.2.2 m).1]
      exact mul_ne_zero two139 (ih m (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363415.main) := by
  intro h
  have p139 : Nat.Prime 139 := by norm_num
  have T : TypeOne 139 := by
    intro n hn
    apply xne n
    exact (CharP.intCast_eq_zero_iff (ZMod 139) 139 _).mpr hn
  have := (h 139 p139 (by norm_num)).mp T
  exact absurd this (by decide)
