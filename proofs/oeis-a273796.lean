import OMAStatements.S_oeis_a273796
import Mathlib

namespace OeisA273796

open OMA.S_oeis_a273796

/-- Number of ON cells among the four von Neumann neighbours of `(x, y)`. -/
def nc (P : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (P (x + 1) y).toNat + (P (x - 1) y).toNat + (P x (y + 1)).toNat + (P x (y - 1)).toNat

/-- Ulam–Warburton automaton (Wolfram rule 686). -/
def U : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | t + 1 => fun x y => U t x y || nc (U t) x y == 1

/-- `(x, y)` is a hole of `U t`: OFF, with all four neighbours ON. -/
def hole (t : ℕ) (x y : ℤ) : Bool := !U t x y && nc (U t) x y == 4

private def H : ℕ → ℤ → ℤ → Bool
  | 0 => fun _ _ => false
  | t + 1 => hole t

private lemma U_mono {t : ℕ} {x y : ℤ} (h : U t x y = true) : U (t + 1) x y = true := by
  simp [U, h]

private lemma U_mono_le {a b : ℕ} (hab : a ≤ b) {x y : ℤ} (h : U a x y = true) :
    U b x y = true := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact U_mono ih

private lemma nc_eq_four (P : ℤ → ℤ → Bool) (x y : ℤ) :
    (nc P x y == 4) = (P (x + 1) y && P (x - 1) y && P x (y + 1) && P x (y - 1)) := by
  unfold nc
  cases P (x + 1) y <;> cases P (x - 1) y <;> cases P x (y + 1) <;> cases P x (y - 1) <;> rfl

/-! ### Part A: rule 942 is Ulam–Warburton plus filled holes -/

private lemma H_spec (t : ℕ) (x y : ℤ) (h : H t x y = true) :
    U t x y = false ∧ U t (x + 1) y = true ∧ U t (x - 1) y = true ∧
      U t x (y + 1) = true ∧ U t x (y - 1) = true := by
  cases t with
  | zero => simp [H] at h
  | succ t =>
    simp only [H, hole, nc_eq_four, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h0, ⟨⟨⟨a, b⟩, c⟩, d⟩⟩ := h
    exact ⟨by simp [U, h0, nc, a, b, c, d], U_mono a, U_mono b, U_mono c, U_mono d⟩

private lemma cell_eq (t : ℕ) (x y : ℤ) : cell 942 t x y = (U t x y || H t x y) := by
  induction t generalizing x y with
  | zero => simp [cell, U, H]
  | succ t ih =>
    have hb1 : ∀ a b c d : Bool,
        Nat.testBit 942 (1 + 2 * (a.toNat + b.toNat + c.toNat + d.toNat)) = true := by decide
    have hb0 : ∀ a b c d : Bool, Nat.testBit 942 (0 + 2 * (a.toNat + b.toNat + c.toNat + d.toNat)) =
        ((a.toNat + b.toNat + c.toNat + d.toNat == 1) || (a.toNat + b.toNat + c.toNat + d.toNat == 4)) := by
      decide
    simp only [cell, ih]
    cases hu : U t x y <;> cases hh : H t x y
    · have hnb : ∀ dx dy : ℤ,
          (dx = 1 ∧ dy = 0 ∨ dx = -1 ∧ dy = 0 ∨ dx = 0 ∧ dy = 1 ∨ dx = 0 ∧ dy = -1) →
          H t (x + dx) (y + dy) = false := by
        intro dx dy hd
        cases h' : H t (x + dx) (y + dy)
        · rfl
        · have hs := H_spec t (x + dx) (y + dy) h'
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp_all [add_sub_cancel_right]
      have e1 : H t (x + 1) y = false := by simpa using hnb 1 0 (Or.inl ⟨rfl, rfl⟩)
      have e2 : H t (x - 1) y = false := by simpa [sub_eq_add_neg] using hnb (-1) 0 (Or.inr <| Or.inl ⟨rfl, rfl⟩)
      have e3 : H t x (y + 1) = false := by simpa using hnb 0 1 (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩)
      have e4 : H t x (y - 1) = false := by simpa [sub_eq_add_neg] using hnb 0 (-1) (Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl⟩)
      simp only [e1, e2, e3, e4, Bool.or_false, Bool.toNat_false]
      rw [hb0]
      simp [H, U, hole, nc, hu]
    · obtain ⟨a, b, c, d, e⟩ := H_spec t x y hh
      simp only [Bool.toNat_true, hb1, H, hole, nc, a, b, c, d, e, Bool.not_false,
        Bool.true_and, beq_self_eq_true, Bool.or_true]
    · simp only [Bool.true_or, Bool.toNat_true, hb1, U_mono hu]
    · simp only [Bool.true_or, Bool.toNat_true, hb1, U_mono hu]

/-! ### Part B: symmetry, light cone, parity, and halving for `U` -/

private lemma U_sym (t : ℕ) (x y : ℤ) : U t y x = U t x y := by
  induction t generalizing x y with
  | zero => simp [U, and_comm]
  | succ t ih =>
    have hnc : nc (U t) y x = nc (U t) x y := by
      simp only [nc, ih x (y + 1), ih x (y - 1), ih (x + 1) y, ih (x - 1) y]; omega
    simp only [U, ih x y, hnc]

private lemma U_cone {t : ℕ} {x y : ℤ} (h : U t x y = true) :
    -(t : ℤ) ≤ x + y ∧ x + y ≤ t ∧ -(t : ℤ) ≤ x - y ∧ x - y ≤ t := by
  induction t generalizing x y with
  | zero => simp only [U, decide_eq_true_eq] at h; omega
  | succ t ih =>
    simp only [U, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have := ih h; omega
    · have key : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 1 →
          a = true ∨ b = true ∨ c = true ∨ d = true := by decide
      rcases key _ _ _ _ h with h | h | h | h <;> (have := ih h; omega)

private lemma U_par (t : ℕ) :
    ∀ x y : ℤ, U (t + 1) x y = true → U t x y = false → (x + y + t + 1) % 2 = 0 := by
  have key1 : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 1 →
      a = true ∨ b = true ∨ c = true ∨ d = true := by decide
  have key0 : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 0 →
      a = false ∧ b = false ∧ c = false ∧ d = false := by decide
  have born : ∀ s x y, U (s + 1) x y = true → U s x y = false → nc (U s) x y = 1 := by
    intro s x y h1 h0
    change (U s x y || nc (U s) x y == 1) = true at h1
    rw [h0] at h1; simpa using h1
  induction t with
  | zero =>
    intro x y h1 h0
    rcases key1 _ _ _ _ (born 0 x y h1 h0) with h | h | h | h <;>
      (simp only [U, decide_eq_true_eq] at h; omega)
  | succ t ih =>
    intro x y h1 h0
    have hn1 := born (t + 1) x y h1 h0
    have h00 : U t x y = false := by
      cases h : U t x y
      · rfl
      · rw [U_mono h] at h0; exact h0
    have hne : nc (U t) x y ≠ 1 := fun h => by
      have : U (t + 1) x y = true := by change (U t x y || nc (U t) x y == 1) = true; simp [h]
      rw [this] at h0; exact Bool.noConfusion h0
    have tle : ∀ a b, (U t a b).toNat ≤ (U (t + 1) a b).toNat := fun a b => by
      cases h : U t a b
      · simp
      · simp [U_mono h]
    have hn0 : nc (U t) x y = 0 := by
      have := tle (x + 1) y; have := tle (x - 1) y; have := tle x (y + 1); have := tle x (y - 1)
      unfold nc at hn1 hne ⊢; omega
    obtain ⟨z1, z2, z3, z4⟩ := key0 _ _ _ _ hn0
    rcases key1 _ _ _ _ hn1 with h | h | h | h
    · have := ih _ _ h z1; omega
    · have := ih _ _ h z2; omega
    · have := ih _ _ h z3; omega
    · have := ih _ _ h z4; omega

private lemma U_adj {m : ℕ} {x y a b : ℤ} (hab : a + b = x + y + 1) (h1 : U m x y = true)
    (h2 : U m a b = true) : ∃ k, m = k + 1 ∧ (U k x y = true ∨ U k a b = true) := by
  cases m with
  | zero => simp only [U, decide_eq_true_eq] at h1 h2; omega
  | succ k =>
    refine ⟨k, rfl, ?_⟩
    by_contra h
    simp only [not_or, Bool.not_eq_true] at h
    have := U_par k x y h1 h.1; have := U_par k a b h2 h.2; omega

private lemma U_half (s : ℕ) :
    (∀ x y : ℤ, U s (2 * x) (2 * y) = U (s / 2) x y) ∧
    (∀ x y : ℤ, U s (2 * x + 1) (2 * y) =
      (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) (x + 1) y))) ∧
    (∀ x y : ℤ, U s (2 * x + 1) (2 * y + 1) = false) := by
  induction s with
  | zero => exact ⟨fun x y => by simp [U], fun x y => by simp [U]; omega, fun x y => by simp [U]; omega⟩
  | succ s ih =>
    obtain ⟨hee, hoe, hoo⟩ := ih
    have heo : ∀ x y : ℤ, U s (2 * x) (2 * y + 1) =
        (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) x (y + 1))) := fun x y => by
      rw [← U_sym s, hoe y x, U_sym _ x y, U_sym _ x (y + 1)]
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [U, nc]
      rw [show 2 * x - 1 = 2 * (x - 1) + 1 by ring, show 2 * y - 1 = 2 * (y - 1) + 1 by ring,
        hee, hoe, hoe, heo, heo, sub_add_cancel, sub_add_cancel]
      rcases s with _ | s
      · simp
      · have k1 : decide (1 ≤ s + 1) = true := decide_eq_true (by omega)
        simp only [k1, Bool.true_and]
        rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
        · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
            show (2 * j + 1 - 1) / 2 = j by omega]
          simp only [U, nc]
          exact (by decide : ∀ a0 a1 a2 a3 a4 : Bool,
            (a0 || ((a0 || a1).toNat + (a2 || a0).toNat + (a0 || a3).toNat + (a4 || a0).toNat == 1)) =
            (a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1))) _ _ _ _ _
        · rw [show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
            show (2 * j + 1 + 1 - 1) / 2 = j by omega]
          simp only [U, nc]
          exact (by decide : ∀ a0 a1 a2 a3 a4 : Bool,
            ((a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1)) ||
              ((a0 || a1).toNat + (a2 || a0).toNat + (a0 || a3).toNat + (a4 || a0).toNat == 1)) =
            (a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1))) _ _ _ _ _
    · simp only [show s + 1 - 1 = s by omega, decide_eq_true (show 1 ≤ s + 1 by omega),
        Bool.true_and, U, nc]
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, show 2 * x + 1 - 1 = 2 * x by ring,
        show 2 * y - 1 = 2 * (y - 1) + 1 by ring, hoe, hee, hee, hoo, hoo]
      refine (by decide : ∀ A B C D F : Bool, (C = true → A = true) → (D = true → B = true) →
          (A = true → B = true → F = true ∧ (C = true ∨ D = true)) →
          ((F && (C || D)) || (B.toNat + A.toNat + false.toNat + false.toNat == 1)) = (A || B))
        _ _ _ _ _ (U_mono_le (by omega)) (U_mono_le (by omega)) fun hA hB => ?_
      obtain ⟨k, hk, hk'⟩ := U_adj (by ring) hA hB
      exact ⟨decide_eq_true (by omega), hk'.imp (U_mono_le (by omega)) (U_mono_le (by omega))⟩
    · simp only [U, nc]
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, show 2 * x + 1 - 1 = 2 * x by ring,
        show 2 * y + 1 + 1 = 2 * (y + 1) by ring, show 2 * y + 1 - 1 = 2 * y by ring,
        hoo, heo, heo, hoe, hoe]
      exact (by decide : ∀ F a b c e : Bool, (false || ((F && (b || e)).toNat + (F && (a || c)).toNat +
        (F && (c || e)).toNat + (F && (a || b)).toNat == 1)) = false) _ _ _ _ _

private lemma U_half_ee (s : ℕ) (x y : ℤ) : U s (2 * x) (2 * y) = U (s / 2) x y := (U_half s).1 x y
private lemma U_half_oe (s : ℕ) (x y : ℤ) :
    U s (2 * x + 1) (2 * y) = (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) (x + 1) y)) :=
  (U_half s).2.1 x y
private lemma U_half_eo (s : ℕ) (x y : ℤ) :
    U s (2 * x) (2 * y + 1) = (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) x (y + 1))) := by
  rw [← U_sym s, U_half_oe, U_sym _ x y, U_sym _ x (y + 1)]
private lemma U_half_oo (s : ℕ) (x y : ℤ) : U s (2 * x + 1) (2 * y + 1) = false := (U_half s).2.2 x y

/-! ### Part C: finite-support sums on `ℤ × ℤ` -/

private noncomputable def box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

private lemma supp_fin {f : ℤ × ℤ → ℕ} (R : ℕ)
    (h : ∀ x y, f (x, y) ≠ 0 → -(R : ℤ) ≤ x ∧ x ≤ R ∧ -(R : ℤ) ≤ y ∧ y ≤ R) :
    f.support.Finite :=
  (box R).finite_toSet.subset fun ⟨x, y⟩ hp => by
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
    have := h x y hp; omega

private lemma fin_add {f g : ℤ × ℤ → ℕ} (hf : f.support.Finite) (hg : g.support.Finite) :
    (fun p => f p + g p).support.Finite :=
  (hf.union hg).subset fun p hp => by
    simp only [Function.mem_support, ne_eq, Nat.add_eq_zero_iff, not_and_or] at hp
    simpa [Set.mem_union, Function.mem_support] using hp

private lemma finsum_mul_left (c : ℕ) (f : ℤ × ℤ → ℕ) (hf : f.support.Finite) :
    ∑ᶠ p : ℤ × ℤ, c * f p = c * ∑ᶠ p : ℤ × ℤ, f p := by
  have h1 : (fun p : ℤ × ℤ => c * f p).support ⊆ hf.toFinset := fun p hp =>
    hf.mem_toFinset.mpr (right_ne_zero_of_mul hp)
  have h2 : f.support ⊆ hf.toFinset := fun p hp => hf.mem_toFinset.mpr hp
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2, Finset.mul_sum]

private lemma finsum_shift (f : ℤ × ℤ → ℕ) (a b : ℤ) :
    ∑ᶠ p : ℤ × ℤ, f (p.1 + a, p.2 + b) = ∑ᶠ p : ℤ × ℤ, f p :=
  finsum_comp_equiv (Equiv.addRight (a, b))

private lemma finsum_parity (f : ℤ × ℤ → ℕ) (hf : f.support.Finite) :
    ∑ᶠ p : ℤ × ℤ, f p = ∑ᶠ q : ℤ × ℤ,
      (f (2 * q.1, 2 * q.2) + f (2 * q.1 + 1, 2 * q.2) +
       f (2 * q.1, 2 * q.2 + 1) + f (2 * q.1 + 1, 2 * q.2 + 1)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ p ∈ f.support, -(2 * (R : ℤ)) ≤ p.1 ∧ p.1 ≤ 2 * R + 1 ∧
      -(2 * (R : ℤ)) ≤ p.2 ∧ p.2 ≤ 2 * R + 1 := by
    let S := hf.toFinset
    refine ⟨S.sup (fun p => p.1.natAbs + p.2.natAbs), fun p hp => ?_⟩
    have hle : p.1.natAbs + p.2.natAbs ≤ S.sup (fun p => p.1.natAbs + p.2.natAbs) :=
      Finset.le_sup (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs) (hf.mem_toFinset.mpr hp)
    omega
  let I := Finset.Icc (-(2 * (R : ℤ))) (2 * R + 1)
  have h1 : f.support ⊆ (I ×ˢ I : Finset (ℤ × ℤ)) := fun p hp => by
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, I]
    have := hR p hp; omega
  have h2 : (fun q : ℤ × ℤ => f (2 * q.1, 2 * q.2) + f (2 * q.1 + 1, 2 * q.2) +
      f (2 * q.1, 2 * q.2 + 1) + f (2 * q.1 + 1, 2 * q.2 + 1)).support ⊆ (box R : Finset (ℤ × ℤ)) := by
    intro ⟨x, y⟩ hq
    simp only [Function.mem_support, ne_eq, Nat.add_eq_zero_iff, not_and_or] at hq
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
    rcases hq with ((h | h) | h) | h <;> (have := hR _ h; omega)
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  have split1 : ∀ g : ℤ → ℕ, ∑ x ∈ I, g x = ∑ w ∈ Finset.Icc (-(R : ℤ)) R, (g (2 * w) + g (2 * w + 1)) := by
    intro g
    have e : ∀ w : ℤ, g (2 * w) + g (2 * w + 1) = ∑ i ∈ ({0, 1} : Finset ℤ), g (2 * w + i) :=
      fun w => by simp
    simp_rw [e, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun q => 2 * q.1 + q.2) (fun x => (x / 2, x % 2)) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro q hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, I] at hq ⊢; omega
    · intro x hx; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, I] at hx ⊢; omega
    · intro q hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hq; ext <;> simp <;> omega
    · intro x _; simp; omega
  simp only [Finset.sum_product, split1, box, Finset.sum_add_distrib]
  ring

/-! ### Part D: counting recurrences -/

private noncomputable def nU (t : ℕ) : ℕ := ∑ᶠ p : ℤ × ℤ, (U t p.1 p.2).toNat
private noncomputable def nH (t : ℕ) : ℕ := ∑ᶠ p : ℤ × ℤ, (hole t p.1 p.2).toNat
private noncomputable def nE (t : ℕ) : ℕ :=
  (∑ᶠ p : ℤ × ℤ, (U t p.1 p.2 && U t (p.1 + 1) p.2).toNat) +
  (∑ᶠ p : ℤ × ℤ, (U t p.1 p.2 && U t p.1 (p.2 + 1)).toNat)
private def diag (P : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (P (x + 1) y && P x (y + 1)) || (P x y && P (x + 1) (y + 1))
private noncomputable def nD (t : ℕ) : ℕ := ∑ᶠ p : ℤ × ℤ, (diag (U t) p.1 p.2).toNat
private def kval (P : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  if P x y then 0 else
    ((P (x + 1) y).toNat + (P (x - 1) y).toNat) * ((P x (y + 1)).toNat + (P x (y - 1)).toNat)
private noncomputable def nK (t : ℕ) : ℕ := ∑ᶠ p : ℤ × ℤ, kval (U t) p.1 p.2

private lemma fin_U (t : ℕ) : (fun p : ℤ × ℤ => (U t p.1 p.2).toNat).support.Finite :=
  supp_fin t fun x y h => by have := U_cone (by cases hu : U t x y <;> simp_all); omega

private lemma fin_hole (t : ℕ) : (fun p : ℤ × ℤ => (hole t p.1 p.2).toNat).support.Finite :=
  supp_fin (t + 1) fun x y h => by
    have hh : hole t x y = true := by cases hh' : hole t x y <;> simp_all
    simp only [hole, nc_eq_four, Bool.and_eq_true] at hh
    have := U_cone hh.2.1.1.1; omega

private lemma fin_diag (t : ℕ) : (fun p : ℤ × ℤ => (diag (U t) p.1 p.2).toNat).support.Finite :=
  supp_fin (t + 1) fun x y h => by
    have hd : diag (U t) x y = true := by cases hd' : diag (U t) x y <;> simp_all
    simp only [diag, Bool.or_eq_true, Bool.and_eq_true] at hd
    rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩ <;> (have := U_cone h1; omega)

private lemma fin_kval (t : ℕ) : (fun p : ℤ × ℤ => kval (U t) p.1 p.2).support.Finite :=
  supp_fin (t + 1) fun x y h => by
    unfold kval at h
    split_ifs at h with h0
    · exact absurd rfl h
    · have h1 := left_ne_zero_of_mul h
      have h2 : U t (x + 1) y = true ∨ U t (x - 1) y = true := by
        cases h3 : U t (x + 1) y <;> cases h4 : U t (x - 1) y <;> simp_all
      rcases h2 with h2 | h2 <;> (have := U_cone h2; omega)

private lemma fin_and (t : ℕ) (g : ℤ × ℤ → Bool) :
    (fun p : ℤ × ℤ => (U t p.1 p.2 && g p).toNat).support.Finite :=
  (fin_U t).subset fun p hp => by cases hu : U t p.1 p.2 <;> simp_all

private lemma nU_zero : nU 0 = 1 := by
  have hs : (fun p : ℤ × ℤ => (U 0 p.1 p.2).toNat).support ⊆ ({((0 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq]
    cases hu : U 0 x y <;> simp_all [U]
  rw [nU, finsum_eq_sum_of_support_subset _ hs]
  simp [U]

private lemma onCount_eq (t : ℕ) : onCount 942 (t + 1) = nU (t + 1) + nH t := by
  have sum_Icc : ∀ (T : ℕ) (f : ℤ → ℕ),
      ∑ i ∈ Finset.range (2 * T + 1), f ((i : ℤ) - T) = ∑ x ∈ Finset.Icc (-(T : ℤ)) T, f x := by
    intro T f
    refine Finset.sum_nbij' (fun i => (i : ℤ) - T) (fun x => (x + T).toNat) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  have h1 : onCount 942 (t + 1) = ∑ p ∈ box (t + 1), (cell 942 (t + 1) p.1 p.2).toNat := by
    rw [onCount, box, Finset.sum_product,
      sum_Icc (t + 1) (fun x => ∑ j ∈ Finset.range (2 * (t + 1) + 1),
        if cell 942 (t + 1) x ((j : ℤ) - ((t + 1 : ℕ) : ℤ)) = true then 1 else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_Icc (t + 1) (fun y => if cell 942 (t + 1) x y = true then 1 else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases cell 942 (t + 1) x y <;> rfl
  have h2 : ∀ x y, (cell 942 (t + 1) x y).toNat = (U (t + 1) x y).toNat + (hole t x y).toNat := by
    intro x y
    rw [cell_eq, show H (t + 1) x y = hole t x y from rfl]
    cases hu : U (t + 1) x y <;> cases hh : hole t x y
    · rfl
    · rfl
    · rfl
    · exfalso; have := (H_spec (t + 1) x y hh).1; rw [hu] at this; exact Bool.noConfusion this
  have sU : (fun p : ℤ × ℤ => (U (t + 1) p.1 p.2).toNat).support ⊆ box (t + 1) := fun ⟨x, y⟩ hp => by
    have := U_cone (by cases hu : U (t + 1) x y <;> simp_all)
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]; omega
  have sH : (fun p : ℤ × ℤ => (hole t p.1 p.2).toNat).support ⊆ box (t + 1) := fun ⟨x, y⟩ hp => by
    have hh : hole t x y = true := by cases hh' : hole t x y <;> simp_all
    simp only [hole, nc_eq_four, Bool.and_eq_true] at hh
    have := U_cone hh.2.1.1.1
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]; omega
  rw [h1, Finset.sum_congr rfl (fun p _ => h2 p.1 p.2), Finset.sum_add_distrib,
    ← finsum_eq_sum_of_support_subset _ sU, ← finsum_eq_sum_of_support_subset _ sH]
  rfl

private lemma nE_succ (t : ℕ) : nE t + 1 = nU t := by
  induction t with
  | zero =>
    have hE1 : ∑ᶠ p : ℤ × ℤ, (U 0 p.1 p.2 && U 0 (p.1 + 1) p.2).toNat = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun ⟨x, y⟩ => by simp [U]; omega
    have hE2 : ∑ᶠ p : ℤ × ℤ, (U 0 p.1 p.2 && U 0 p.1 (p.2 + 1)).toNat = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun ⟨x, y⟩ => by simp [U]; omega
    rw [nE, hE1, hE2, nU_zero]
  | succ t ih =>
    let N : ℤ → ℤ → Bool := fun x y => U (t + 1) x y && !U t x y
    have finN : ∀ g : ℤ × ℤ → Bool, (fun p : ℤ × ℤ => (N p.1 p.2 && g p).toNat).support.Finite :=
      fun g => (fin_U (t + 1)).subset fun p hp => by cases hu : U (t + 1) p.1 p.2 <;> simp_all [N]
    have finN0 : (fun p : ℤ × ℤ => (N p.1 p.2).toNat).support.Finite :=
      (fin_U (t + 1)).subset fun p hp => by cases hu : U (t + 1) p.1 p.2 <;> simp_all [N]
    have hU : nU (t + 1) = nU t + ∑ᶠ p : ℤ × ℤ, (N p.1 p.2).toNat := by
      rw [nU, nU, ← finsum_add_distrib (fin_U t) finN0]
      refine finsum_congr fun ⟨x, y⟩ => ?_
      have hm := @U_mono t x y
      revert hm; cases h1 : U t x y <;> cases h2 : U (t + 1) x y <;> simp [N, h1, h2]
    have stepE : ∀ dx dy : ℤ, (dx = 1 ∧ dy = 0 ∨ dx = 0 ∧ dy = 1) →
        ∑ᶠ p : ℤ × ℤ, (U (t + 1) p.1 p.2 && U (t + 1) (p.1 + dx) (p.2 + dy)).toNat =
          (∑ᶠ p : ℤ × ℤ, (U t p.1 p.2 && U t (p.1 + dx) (p.2 + dy)).toNat) +
          (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t (p.1 + dx) (p.2 + dy)).toNat) +
          (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t (p.1 - dx) (p.2 - dy)).toNat) := by
      intro dx dy hd
      have hsh : ∑ᶠ p : ℤ × ℤ, (U t p.1 p.2 && N (p.1 + dx) (p.2 + dy)).toNat =
          ∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t (p.1 - dx) (p.2 - dy)).toNat := by
        rw [← finsum_shift (fun p => (N p.1 p.2 && U t (p.1 - dx) (p.2 - dy)).toNat) dx dy]
        refine finsum_congr fun ⟨x, y⟩ => by simp [Bool.and_comm]
      rw [← hsh, ← finsum_add_distrib (fin_and t _) (finN _),
        ← finsum_add_distrib (fin_add (fin_and t _) (finN _)) (fin_and t _)]
      refine finsum_congr fun ⟨x, y⟩ => ?_
      have nadj : N x y = true → N (x + dx) (y + dy) = true → False := by
        intro h1 h2
        simp only [N, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        have := U_par t x y h1.1 h1.2; have := U_par t (x + dx) (y + dy) h2.1 h2.2
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have h1 := @U_mono t x y; have h2 := @U_mono t (x + dx) (y + dy)
      revert h1 h2 nadj
      cases a : U t x y <;> cases b : U (t + 1) x y <;> cases c : U t (x + dx) (y + dy) <;>
        cases d : U (t + 1) (x + dx) (y + dy) <;> simp [N, a, b, c, d]
    have hE1 := stepE 1 0 (Or.inl ⟨rfl, rfl⟩)
    have hE2 := stepE 0 1 (Or.inr ⟨rfl, rfl⟩)
    simp only [add_zero, sub_zero] at hE1 hE2
    have hnb : (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t (p.1 + 1) p.2).toNat) +
        (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t (p.1 - 1) p.2).toNat) +
        (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t p.1 (p.2 + 1)).toNat) +
        (∑ᶠ p : ℤ × ℤ, (N p.1 p.2 && U t p.1 (p.2 - 1)).toNat) =
        ∑ᶠ p : ℤ × ℤ, (N p.1 p.2).toNat := by
      rw [← finsum_add_distrib (finN _) (finN _),
        ← finsum_add_distrib (fin_add (finN _) (finN _)) (finN _),
        ← finsum_add_distrib (fin_add (fin_add (finN _) (finN _)) (finN _)) (finN _)]
      refine finsum_congr fun ⟨x, y⟩ => ?_
      cases hn : N x y
      · simp
      · simp only [N, Bool.and_eq_true, Bool.not_eq_true'] at hn
        have h1 : nc (U t) x y = 1 := by
          have := hn.1; change (U t x y || nc (U t) x y == 1) = true at this
          rw [hn.2] at this; simpa using this
        simpa [nc] using h1
    rw [nE] at ih ⊢
    omega

private lemma nU_rec (s t : ℕ) (h1 : (s - 1) / 2 = t) (h2 : 1 ≤ s) :
    nU s = nU (s / 2) + 3 * nU t + 1 := by
  have finOr : ∀ dx dy : ℤ,
      (fun q : ℤ × ℤ => (U t q.1 q.2 || U t (q.1 + dx) (q.2 + dy)).toNat).support.Finite := by
    intro dx dy
    refine ((fin_U t).union ((fin_U t).preimage (Equiv.addRight (dx, dy)).injective.injOn)).subset ?_
    intro q hq
    cases a : U t q.1 q.2 <;> cases b : U t (q.1 + dx) (q.2 + dy) <;> simp_all
  have hor : ∀ dx dy : ℤ,
      (∑ᶠ q : ℤ × ℤ, (U t q.1 q.2 || U t (q.1 + dx) (q.2 + dy)).toNat) +
      (∑ᶠ q : ℤ × ℤ, (U t q.1 q.2 && U t (q.1 + dx) (q.2 + dy)).toNat) = 2 * nU t := by
    intro dx dy
    have finS : (fun q : ℤ × ℤ => (U t (q.1 + dx) (q.2 + dy)).toNat).support.Finite :=
      (fin_U t).preimage (Equiv.addRight (dx, dy)).injective.injOn
    rw [← finsum_add_distrib (finOr dx dy) (fin_and t _)]
    trans (∑ᶠ q : ℤ × ℤ, ((U t q.1 q.2).toNat + (U t (q.1 + dx) (q.2 + dy)).toNat))
    · exact finsum_congr fun ⟨x, y⟩ => by cases U t x y <;> cases U t (x + dx) (y + dy) <;> rfl
    · rw [finsum_add_distrib (fin_U t) finS, finsum_shift (fun p => (U t p.1 p.2).toNat) dx dy]
      change nU t + nU t = 2 * nU t; omega
  have h10 := hor 1 0; have h01 := hor 0 1
  simp only [add_zero] at h10 h01
  have fO1 := finOr 1 0; have fO2 := finOr 0 1
  simp only [add_zero] at fO1 fO2
  have hpar := finsum_parity (fun p : ℤ × ℤ => (U s p.1 p.2).toNat) (fin_U s)
  simp only [U_half_ee, U_half_oe, U_half_eo, U_half_oo, h1, decide_eq_true h2, Bool.true_and,
    Bool.toNat_false, add_zero] at hpar
  rw [finsum_add_distrib (fin_add (fin_U _) fO1) fO2, finsum_add_distrib (fin_U _) fO1] at hpar
  have hE := nE_succ t; unfold nE at hE; unfold nU at h10 h01 hE ⊢; omega

private lemma nU_odd (t : ℕ) : nU (2 * t + 1) = 4 * nU t + 1 := by
  have := nU_rec (2 * t + 1) t (by omega) (by omega)
  rw [show (2 * t + 1) / 2 = t by omega] at this; omega

private lemma nU_even (t : ℕ) : nU (2 * t + 2) = nU (t + 1) + 3 * nU t + 1 := by
  have := nU_rec (2 * t + 2) t (by omega) (by omega)
  rw [show (2 * t + 2) / 2 = t + 1 by omega] at this; exact this

private lemma nH_even (t : ℕ) : nH (2 * t + 2) = nH t + nD t := by
  have k1 : (2 * t + 2) / 2 = t + 1 := by omega
  have k2 : (2 * t + 2 - 1) / 2 = t := by omega
  have k3 : decide (1 ≤ 2 * t + 2) = true := by simp
  have hee : ∀ x y : ℤ, hole (2 * t + 2) (2 * x) (2 * y) = hole t x y := fun x y => by
    simp only [hole, nc, show 2 * x - 1 = 2 * (x - 1) + 1 by ring,
      show 2 * y - 1 = 2 * (y - 1) + 1 by ring, U_half_ee, U_half_oe, U_half_eo, k1, k2, k3,
      Bool.true_and, sub_add_cancel]
    simp only [U, nc]
    cases U t x y <;> cases U t (x + 1) y <;> cases U t (x - 1) y <;> cases U t x (y + 1) <;>
      cases U t x (y - 1) <;> rfl
  have hoo : ∀ x y : ℤ, hole (2 * t + 2) (2 * x + 1) (2 * y + 1) = diag (U t) x y := fun x y => by
    simp only [hole, diag, nc, show 2 * x + 1 + 1 = 2 * (x + 1) by ring,
      show 2 * y + 1 + 1 = 2 * (y + 1) by ring, show 2 * x + 1 - 1 = 2 * x by ring,
      show 2 * y + 1 - 1 = 2 * y by ring, U_half_oo, U_half_oe, U_half_eo, k2, k3, Bool.true_and]
    cases U t x y <;> cases U t (x + 1) y <;> cases U t x (y + 1) <;> cases U t (x + 1) (y + 1) <;> rfl
  have hoe : ∀ x y : ℤ, hole (2 * t + 2) (2 * x + 1) (2 * y) = false := fun x y => by
    simp only [hole, nc_eq_four, show 2 * y - 1 = 2 * (y - 1) + 1 by ring, U_half_oo, Bool.and_false]
  have heo : ∀ x y : ℤ, hole (2 * t + 2) (2 * x) (2 * y + 1) = false := fun x y => by
    simp only [hole, nc_eq_four, show 2 * x - 1 = 2 * (x - 1) + 1 by ring, U_half_oo,
      Bool.and_false, Bool.false_and]
  rw [nH, finsum_parity _ (fin_hole _)]
  simp only [hee, hoe, heo, hoo, Bool.toNat_false, add_zero]
  exact finsum_add_distrib (fin_hole t) (fin_diag t)

private lemma nD_even (t : ℕ) : nD (2 * t + 2) = 4 * nU t + nK t := by
  have k2 : (2 * t + 2 - 1) / 2 = t := by omega
  have k3 : decide (1 ≤ 2 * t + 2) = true := by simp
  have hoe : ∀ x y : ℤ, U (2 * t + 2) (2 * x + 1) (2 * y) = (U t x y || U t (x + 1) y) := fun x y => by
    rw [U_half_oe, k2, k3, Bool.true_and]
  have heo : ∀ x y : ℤ, U (2 * t + 2) (2 * x) (2 * y + 1) = (U t x y || U t x (y + 1)) := fun x y => by
    rw [U_half_eo, k2, k3, Bool.true_and]
  have hsh : nD (2 * t + 2) = ∑ᶠ p : ℤ × ℤ, (diag (U (2 * t + 2)) (p.1 + (-1)) (p.2 + (-1))).toNat :=
    (finsum_shift (fun p => (diag (U (2 * t + 2)) p.1 p.2).toNat) (-1) (-1)).symm
  have hfin : (fun p : ℤ × ℤ => (diag (U (2 * t + 2)) (p.1 + (-1)) (p.2 + (-1))).toNat).support.Finite :=
    (fin_diag _).preimage (Equiv.addRight ((-1 : ℤ), (-1 : ℤ))).injective.injOn
  rw [hsh, finsum_parity _ hfin]
  have hpt : ∀ u v : ℤ,
      (diag (U (2 * t + 2)) (2 * u + -1) (2 * v + -1)).toNat +
      (diag (U (2 * t + 2)) (2 * u + 1 + -1) (2 * v + -1)).toNat +
      (diag (U (2 * t + 2)) (2 * u + -1) (2 * v + 1 + -1)).toNat +
      (diag (U (2 * t + 2)) (2 * u + 1 + -1) (2 * v + 1 + -1)).toNat =
      4 * (U t u v).toNat + kval (U t) u v := by
    intro u v
    simp only [diag, kval, show 2 * u + 1 + -1 = 2 * u by ring, show 2 * v + 1 + -1 = 2 * v by ring]
    rw [show 2 * u + -1 + 1 = 2 * u by ring, show 2 * v + -1 + 1 = 2 * v by ring]
    simp only [show 2 * u + -1 = 2 * (u - 1) + 1 by ring, show 2 * v + -1 = 2 * (v - 1) + 1 by ring,
      U_half_oo, hoe, heo, sub_add_cancel]
    generalize U t u v = A, U t (u + 1) v = B, U t (u - 1) v = C, U t u (v + 1) = E, U t u (v - 1) = F
    cases A <;> cases B <;> cases C <;> cases E <;> cases F <;> simp
  simp_rw [hpt]
  rw [finsum_add_distrib ((fin_U t).subset fun _ hp => by simp_all) (fin_kval t),
    finsum_mul_left 4 _ (fin_U t)]
  rfl

private lemma nK_even (t : ℕ) : nK (2 * t + 2) = nK t + nD (2 * t + 2) := by
  have k1 : (2 * t + 2) / 2 = t + 1 := by omega
  have k2 : (2 * t + 2 - 1) / 2 = t := by omega
  have k3 : decide (1 ≤ 2 * t + 2) = true := by simp
  have hee : ∀ w v : ℤ, kval (U (2 * t + 2)) (2 * w) (2 * v) = kval (U t) w v := fun w v => by
    simp only [kval, show 2 * w - 1 = 2 * (w - 1) + 1 by ring,
      show 2 * v - 1 = 2 * (v - 1) + 1 by ring, U_half_ee, U_half_oe, U_half_eo, k1, k2, k3,
      Bool.true_and, sub_add_cancel]
    simp only [U, nc]
    exact (by decide : ∀ A B C D E : Bool, (if (A || B.toNat + C.toNat + D.toNat + E.toNat == 1) = true then 0
        else ((A || B).toNat + (C || A).toNat) * ((A || D).toNat + (E || A).toNat)) =
        if A = true then 0 else (B.toNat + C.toNat) * (D.toNat + E.toNat)) _ _ _ _ _
  have hoe : ∀ w v : ℤ, kval (U (2 * t + 2)) (2 * w + 1) (2 * v) = 0 := fun w v => by
    simp only [kval, show 2 * v - 1 = 2 * (v - 1) + 1 by ring, U_half_oo]; simp
  have heo : ∀ w v : ℤ, kval (U (2 * t + 2)) (2 * w) (2 * v + 1) = 0 := fun w v => by
    simp only [kval, show 2 * w - 1 = 2 * (w - 1) + 1 by ring, U_half_oo]; simp
  have hoo : ∀ w v : ℤ, kval (U (2 * t + 2)) (2 * w + 1) (2 * v + 1) =
      (diag (U (2 * t + 2)) (2 * w) (2 * v)).toNat +
      (diag (U (2 * t + 2)) (2 * w + 1) (2 * v)).toNat +
      (diag (U (2 * t + 2)) (2 * w) (2 * v + 1)).toNat +
      (diag (U (2 * t + 2)) (2 * w + 1) (2 * v + 1)).toNat := fun w v => by
    simp only [kval, diag, U_half_oo, add_sub_cancel_right]
    generalize U (2 * t + 2) (2 * w + 1 + 1) (2 * v + 1) = a,
      U (2 * t + 2) (2 * w) (2 * v + 1) = b,
      U (2 * t + 2) (2 * w + 1) (2 * v + 1 + 1) = c,
      U (2 * t + 2) (2 * w + 1) (2 * v) = d
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  have hparK := finsum_parity (fun p : ℤ × ℤ => kval (U (2 * t + 2)) p.1 p.2) (fin_kval _)
  have hparD := finsum_parity (fun p : ℤ × ℤ => (diag (U (2 * t + 2)) p.1 p.2).toNat) (fin_diag _)
  have finD4 : (fun q : ℤ × ℤ =>
      (diag (U (2 * t + 2)) (2 * q.1) (2 * q.2)).toNat +
      (diag (U (2 * t + 2)) (2 * q.1 + 1) (2 * q.2)).toNat +
      (diag (U (2 * t + 2)) (2 * q.1) (2 * q.2 + 1)).toNat +
      (diag (U (2 * t + 2)) (2 * q.1 + 1) (2 * q.2 + 1)).toNat).support.Finite := by
    have hdiag : ∀ u v : ℤ, (diag (U (2 * t + 2)) u v).toNat ≠ 0 →
        -(2 * t + 3 : ℤ) ≤ u ∧ u ≤ 2 * t + 3 ∧ -(2 * t + 3 : ℤ) ≤ v ∧ v ≤ 2 * t + 3 := by
      intro u v h
      have hd : diag (U (2 * t + 2)) u v = true := by cases h' : diag (U (2 * t + 2)) u v <;> simp_all
      simp only [diag, Bool.or_eq_true, Bool.and_eq_true] at hd
      rcases hd with ⟨hu, -⟩ | ⟨hu, -⟩ <;> (have := U_cone hu; omega)
    refine supp_fin (2 * t + 3) fun x y h => ?_
    simp only [ne_eq, Nat.add_eq_zero_iff, not_and_or] at h
    rcases h with ((h | h) | h) | h <;> (have := hdiag _ _ h; omega)
  rw [nK, nD, hparK, hparD]
  simp only [hee, hoe, heo, hoo, add_zero]
  exact finsum_add_distrib (fin_kval t) finD4

private lemma n_base : nU 0 = 1 ∧ nH 0 = 0 ∧ nK 0 = 0 ∧ nD 0 = 0 := by
  have u0 : ∀ x y : ℤ, (U 0 x y).toNat = if x = 0 ∧ y = 0 then 1 else 0 := fun x y => by
    by_cases h : x = 0 ∧ y = 0 <;> simp [U, h]
  refine ⟨nU_zero, ?_, ?_, ?_⟩
  · exact finsum_eq_zero_of_forall_eq_zero fun ⟨x, y⟩ => by
      by_cases h : x + 1 = 0 ∧ y = 0 <;> simp [hole, nc_eq_four, U, h]
  · exact finsum_eq_zero_of_forall_eq_zero fun ⟨x, y⟩ => by
      simp only [kval, u0]; split_ifs <;> omega
  · exact finsum_eq_zero_of_forall_eq_zero fun ⟨x, y⟩ => by
      simp only [diag, U]; by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> simp [h1, h2]

private def T : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * T m + 2

private lemma T_pow (m : ℕ) : T m + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [T, pow_succ 2 (m + 1)]; omega

private lemma d7_closed (m : ℕ) :
    (3 : ℚ) * nU (T m + 1) = 4 ^ (m + 2) - 1 ∧
    (nU (T m) : ℚ) + 4 * 3 ^ m = nU (T m + 1) ∧
    nK (T m) = nH (T (m + 1)) ∧
    (3 : ℚ) * nH (T (m + 1)) = 2 * 4 ^ (m + 2) + 4 - 48 * 3 ^ m + 3 * 2 ^ (m + 2) := by
  obtain ⟨bU, bH, bK, bD⟩ := n_base
  induction m with
  | zero =>
    have hu1 : nU 1 = 5 := by have := nU_odd 0; simp only [Nat.mul_zero, Nat.zero_add] at this; omega
    have hh2 : nH 2 = 0 := by have := nH_even 0; simp only [Nat.mul_zero, Nat.zero_add] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [T, bU, bK, hu1, hh2] <;> norm_num
  | succ m ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have r1 : (nU (T (m + 1) + 1) : ℚ) = 4 * nU (T m + 1) + 1 := by
      have := nU_odd (T m + 1); rw [show 2 * (T m + 1) + 1 = T (m + 1) + 1 by simp [T]; omega] at this
      exact_mod_cast this
    have r2 : (nU (T (m + 1)) : ℚ) = nU (T m + 1) + 3 * nU (T m) + 1 := by
      exact_mod_cast nU_even (T m)
    have r3 : nK (T (m + 1)) = nK (T m) + nD (T (m + 1)) := nK_even (T m)
    have r4 : nD (T (m + 1)) = 4 * nU (T m) + nK (T m) := nD_even (T m)
    have r5 : nH (T (m + 2)) = nH (T (m + 1)) + nD (T (m + 1)) := nH_even (T (m + 1))
    refine ⟨by rw [r1]; linear_combination 4 * i1,
      by rw [r2, r1]; linear_combination 3 * i2, by rw [r3, r5, i3], ?_⟩
    have h4 : (nH (T (m + 2)) : ℚ) = 2 * nH (T (m + 1)) + 4 * nU (T m) := by
      exact_mod_cast (show nH (T (m + 2)) = 2 * nH (T (m + 1)) + 4 * nU (T m) by
        rw [r5, r4, i3]; ring)
    rw [h4]; linear_combination 2 * i4 + 12 * i2 + 4 * i1

lemma count_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 2 * (4 : ℚ) ^ n - 16 * (3 : ℚ) ^ (n - 2) + (2 : ℚ) ^ n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have ha : (a (m + 2) : ℚ) = nU (T (m + 1) + 1) + nH (T (m + 1)) := by
    have hT : T (m + 1) + 2 = 2 ^ (m + 2) := T_pow (m + 1)
    have e : 2 ^ (m + 2) - 1 = T (m + 1) + 1 := by omega
    simp only [a, e, onCount_eq]; push_cast; rfl
  obtain ⟨c1, -, -, -⟩ := d7_closed (m + 1)
  obtain ⟨-, -, -, c4⟩ := d7_closed m
  rw [ha, show m + 2 - 2 = m by omega]
  linear_combination (1 / 3 : ℚ) * c1 + (1 / 3 : ℚ) * c4

end OeisA273796

open OMA.S_oeis_a273796 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273796.main := by
  have h := OeisA273796.count_closed
  have h6 : ∀ n : ℕ, 6 ≤ n →
      (a n : ℚ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 := h (m + 6) (by omega); have e2 := h (m + 5) (by omega)
    have e3 := h (m + 4) (by omega); have e4 := h (m + 3) (by omega)
    have e5 := h (m + 2) (by omega)
    simp only [Nat.add_sub_cancel_right] at e1 e2 e3 e4 e5 ⊢
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, e1, e2, e3, e4, e5,
      show m + 6 - 2 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ring
  have a0 : (a 0 : ℚ) = 1 := by exact_mod_cast (by decide +kernel : a 0 = 1)
  have a1 : (a 1 : ℚ) = 5 := by exact_mod_cast (by decide +kernel : a 1 = 5)
  have a2 : (a 2 : ℚ) = 21 := by rw [h 2 le_rfl]; norm_num
  have a3 : (a 3 : ℚ) = 89 := by rw [h 3 (by norm_num)]; norm_num
  have a4 : (a 4 : ℚ) = 385 := by rw [h 4 (by norm_num)]; norm_num
  have a5 : (a 5 : ℚ) = 1649 := by rw [h 5 (by norm_num)]; norm_num
  refine ⟨h, h6, ?_⟩
  have lhs : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      PowerSeries.mk (fun n => (a n : ℚ)) - C (10 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
      + C (35 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
      - C (50 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3)
      + C (24 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) := by
    simp only [map_ofNat]; ring
  have rhs : (1 - 5 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 16 * X ^ 5 : PowerSeries ℚ) =
      1 - C (5 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 + C (4 : ℚ) * X ^ 4
      - C (16 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5] <;> norm_num
  · have := h6 n hn
    simp only [show ¬ n = 0 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega,
      show ¬ n - 1 = 0 by omega, show ¬ n - 2 = 0 by omega, show ¬ n - 3 = 0 by omega,
      show ¬ n - 4 = 0 by omega, show ¬ n - 5 = 0 by omega, if_false, if_true]
    linarith
