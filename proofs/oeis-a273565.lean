import OMAStatements.S_oeis_a273565

/-!
# Proof of OEIS A273565 (2D outer-totalistic von Neumann CA Rule 793)

We show that at every step `t = 4 * m + 1`, the cell grid of Rule 793 in rotated
coordinates `(u, v) = (i + j, i - j)` is a pure checkerboard inside the diamond
`-(4 * m + 1) ≤ u ≤ 4 * m + 1 ∧ -(4 * m + 1) ≤ v ≤ 4 * m + 1` (and all-ON outside),
XORed with isolated defects at `(u, v) = (4 * a, 4 * b)` governed by the 2D product
of 1D Rule 90: `rule90 m a && rule90 m b`.

For `m = 2 ^ (n - 2) - 1` (`n ≥ 2`), 1D Rule 90 is full on all valid parity sites
`-m ≤ a ≤ m`, so two steps later at `t = 4 * m + 3 = 2 ^ n - 1` the OFF cells tile
an `(m + 1) × (m + 1)` grid of identical rotated `8 × 8` blocks, each containing
exactly `21` OFF cells. Hence `onCount 793 (2 ^ n - 1) = (2 ^ (n + 1) - 1) ^ 2 - 21 * 4 ^ (n - 2)
= 43 * 4 ^ (n - 2) - 4 * 2 ^ n + 1`, from which the linear recurrence and generating
function follow algebraically.
-/

namespace OMA.Proof_oeis_a273565

open OMA.S_oeis_a273565

private def rule793 (c n1 n2 n3 n4 : Bool) : Bool :=
  (793 : ℕ).testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

private def wavePat (k : ℕ) (du dv : ℤ) : Bool :=
  match k with
  | 0 => decide (du = 0 ∧ dv = 0)
  | 1 => decide ((du = 0 ∧ dv = 0) ∨ ((du = 1 ∨ du = -1) ∧ (dv = 1 ∨ dv = -1)))
  | 2 => decide ((du = 0 ∧ dv = 0) ∨ ((du = 2 ∨ du = -2) ∧ (dv = 2 ∨ dv = -2)))
  | 3 => decide ((du = 0 ∧ dv = 0) ∨ ((du = 2 ∨ du = -2) ∧ (dv = 2 ∨ dv = -2)) ∨
      ((du = 3 ∨ du = -3) ∧ (dv = 1 ∨ dv = -1 ∨ dv = 3 ∨ dv = -3)) ∨
      ((du = 1 ∨ du = -1 ∨ du = 3 ∨ du = -3) ∧ (dv = 3 ∨ dv = -3)))
  | _ => false

private def site (m : ℕ) (u : ℤ) : ℤ :=
  (m : ℤ) + 2 * ((u - 4 * (m : ℤ) + 3) / 8)

private def offset (m : ℕ) (u : ℤ) : ℤ :=
  (u - 4 * (m : ℤ) + 3) % 8 - 3

private lemma site_offset_eq (m : ℕ) (u : ℤ) :
    4 * site m u + offset m u = u := by
  unfold site offset
  omega

private lemma wavePat_bound {k : ℕ} (hk : k ≤ 3) (du dv : ℤ)
    (h : wavePat k du dv = true) :
    -(k : ℤ) ≤ du ∧ du ≤ (k : ℤ) ∧ -(k : ℤ) ≤ dv ∧ dv ≤ (k : ℤ) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [wavePat] at h <;> omega

private def wave (k m : ℕ) (f : ℤ → ℤ → Bool) (u v : ℤ) : Bool :=
  f (site m u) (site m v) && wavePat k (offset m u) (offset m v)

private def H (k m : ℕ) (f : ℤ → ℤ → Bool) (u v : ℤ) : Bool :=
  !(decide ((u + (4 * (m : ℤ) + 1 + (k : ℤ))) % 2 = 0) ^^ wave k m f u v)

private def inDiamond (B u v : ℤ) : Prop :=
  -B ≤ u ∧ u ≤ B ∧ -B ≤ v ∧ v ≤ B

private instance (B u v : ℤ) : Decidable (inDiamond B u v) := by
  unfold inDiamond; infer_instance

private def G (k m : ℕ) (f : ℤ → ℤ → Bool) (u v : ℤ) : Bool :=
  if inDiamond (4 * (m : ℤ) + 1 + (k : ℤ)) u v then
    H k m f u v
  else
    true

private def ValidSupport (m : ℕ) (f : ℤ → ℤ → Bool) : Prop :=
  ∀ a b : ℤ, f a b = true → -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ) ∧ -(m : ℤ) ≤ b ∧ b ≤ (m : ℤ)

private def xorStep (f : ℤ → ℤ → Bool) (a b : ℤ) : Bool :=
  xor (xor (f (a - 1) (b - 1)) (f (a - 1) (b + 1)))
      (xor (f (a + 1) (b - 1)) (f (a + 1) (b + 1)))

private lemma validSupport_xorStep {m : ℕ} {f : ℤ → ℤ → Bool} (hf : ValidSupport m f) :
    ValidSupport (m + 1) (xorStep f) := by
  intro a b hab
  unfold xorStep at hab
  by_cases h1 : f (a - 1) (b - 1) = true
  · have := hf _ _ h1; push_cast; omega
  · by_cases h2 : f (a - 1) (b + 1) = true
    · have := hf _ _ h2; push_cast; omega
    · by_cases h3 : f (a + 1) (b - 1) = true
      · have := hf _ _ h3; push_cast; omega
      · by_cases h4 : f (a + 1) (b + 1) = true
        · have := hf _ _ h4; push_cast; omega
        · simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2,
            Bool.eq_false_iff.mpr h3, Bool.eq_false_iff.mpr h4] at hab

private lemma wave_eq_false_of_ge {k m : ℕ} (hk : k ≤ 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ}
    (huv : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) u v) :
    wave k m f u v = false := by
  by_contra h
  have ht : wave k m f u v = true := by cases hw : wave k m f u v <;> simp_all
  unfold wave at ht
  simp only [Bool.and_eq_true] at ht
  have hsup := hf _ _ ht.1
  have hpat := wavePat_bound hk _ _ ht.2
  have hu := site_offset_eq m u
  have hv := site_offset_eq m v
  unfold inDiamond at huv
  omega

private lemma G_eq_H_of_le {k m : ℕ} (hk : k ≤ 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ} (hpar : u % 2 = v % 2)
    (huv : inDiamond (4 * (m : ℤ) + 2 + (k : ℤ)) u v) :
    G k m f u v = H k m f u v := by
  unfold G
  split_ifs with hin
  · rfl
  · have hge : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) u v := by
      unfold inDiamond at hin huv ⊢; omega
    have hw : wave k m f u v = false := wave_eq_false_of_ge hk hf hge
    have hcb : (u + (4 * (m : ℤ) + 1 + (k : ℤ))) % 2 ≠ 0 := by
      unfold inDiamond at hin huv; omega
    unfold H
    simp [hw, hcb]

/-! ### Finite local verification of the unbounded evolution `H` -/

private def evalF4 (f00 f10 f01 f11 : Bool) (ix iy : Bool) : Bool :=
  match ix, iy with
  | false, false => f00
  | true, false => f10
  | false, true => f01
  | true, true => f11

private def H_fin (k : ℕ) (f00 f10 f01 f11 : Bool) (x y : ℤ) : Bool :=
  let ix := decide (x ≥ 5)
  let iy := decide (y ≥ 5)
  let ox := if x ≥ 5 then x - 8 else x
  let oy := if y ≥ 5 then y - 8 else y
  !(decide ((x + 1 + (k : ℤ)) % 2 = 0) ^^ (evalF4 f00 f10 f01 f11 ix iy && wavePat k ox oy))

private lemma site_shift (m : ℕ) (q x : ℤ) (hx1 : -1 ≤ x) (hx2 : x ≤ 8) :
    site m (4 * (m : ℤ) + 8 * q + x) =
      if x ≥ 5 then (m : ℤ) + 2 * q + 2 else (m : ℤ) + 2 * q := by
  unfold site
  split_ifs <;> omega

private lemma offset_shift (m : ℕ) (q x : ℤ) (hx1 : -1 ≤ x) (hx2 : x ≤ 8) :
    offset m (4 * (m : ℤ) + 8 * q + x) =
      if x ≥ 5 then x - 8 else x := by
  unfold offset
  split_ifs <;> omega

private lemma H_eq_H_fin (k m : ℕ) (f : ℤ → ℤ → Bool) (qu qv x y : ℤ)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 8) (hy1 : -1 ≤ y) (hy2 : y ≤ 8) :
    H k m f (4 * (m : ℤ) + 8 * qu + x) (4 * (m : ℤ) + 8 * qv + y) =
      H_fin k (f ((m : ℤ) + 2 * qu) ((m : ℤ) + 2 * qv))
              (f ((m : ℤ) + 2 * qu + 2) ((m : ℤ) + 2 * qv))
              (f ((m : ℤ) + 2 * qu) ((m : ℤ) + 2 * qv + 2))
              (f ((m : ℤ) + 2 * qu + 2) ((m : ℤ) + 2 * qv + 2)) x y := by
  unfold H H_fin wave
  have hmod : (4 * (m : ℤ) + 8 * qu + x + (4 * (m : ℤ) + 1 + (k : ℤ))) % 2 =
      (x + 1 + (k : ℤ)) % 2 := by omega
  rw [hmod, site_shift m qu x hx1 hx2, site_shift m qv y hy1 hy2,
      offset_shift m qu x hx1 hx2, offset_shift m qv y hy1 hy2]
  by_cases hx : x ≥ 5 <;> by_cases hy : y ≥ 5 <;> simp [hx, hy, evalF4]

private lemma H0_succ_eq_fin (m : ℕ) (f : ℤ → ℤ → Bool) (qu qv ru rv : ℤ)
    (hru1 : 0 ≤ ru) (hru2 : ru < 8) (hrv1 : 0 ≤ rv) (hrv2 : rv < 8) :
    H 0 (m + 1) (xorStep f) (4 * (m : ℤ) + 8 * qu + ru) (4 * (m : ℤ) + 8 * qv + rv) =
      !(decide ((ru + 1) % 2 = 0) ^^
        (decide (ru = 4 ∧ rv = 4) &&
          xor (xor (f ((m : ℤ) + 2 * qu) ((m : ℤ) + 2 * qv))
                   (f ((m : ℤ) + 2 * qu) ((m : ℤ) + 2 * qv + 2)))
              (xor (f ((m : ℤ) + 2 * qu + 2) ((m : ℤ) + 2 * qv))
                   (f ((m : ℤ) + 2 * qu + 2) ((m : ℤ) + 2 * qv + 2))))) := by
  unfold H wave
  have hmod : (4 * (m : ℤ) + 8 * qu + ru + (4 * ((m + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ))) % 2 =
      (ru + 1) % 2 := by push_cast; omega
  rw [hmod]
  have hoffu : offset (m + 1) (4 * (m : ℤ) + 8 * qu + ru) = 0 ↔ ru = 4 := by
    unfold offset; push_cast; omega
  have hoffv : offset (m + 1) (4 * (m : ℤ) + 8 * qv + rv) = 0 ↔ rv = 4 := by
    unfold offset; push_cast; omega
  by_cases h4 : ru = 4 ∧ rv = 4
  · rcases h4 with ⟨rfl, rfl⟩
    have hsu : site (m + 1) (4 * (m : ℤ) + 8 * qu + 4) = (m : ℤ) + 1 + 2 * qu := by
      unfold site; push_cast; omega
    have hsv : site (m + 1) (4 * (m : ℤ) + 8 * qv + 4) = (m : ℤ) + 1 + 2 * qv := by
      unfold site; push_cast; omega
    have hou : offset (m + 1) (4 * (m : ℤ) + 8 * qu + 4) = 0 := hoffu.mpr rfl
    have hov : offset (m + 1) (4 * (m : ℤ) + 8 * qv + 4) = 0 := hoffv.mpr rfl
    rw [hsu, hsv, hou, hov]
    have h1 : ((m : ℤ) + 1 + 2 * qu) - 1 = (m : ℤ) + 2 * qu := by omega
    have h2 : ((m : ℤ) + 1 + 2 * qu) + 1 = (m : ℤ) + 2 * qu + 2 := by omega
    have h3 : ((m : ℤ) + 1 + 2 * qv) - 1 = (m : ℤ) + 2 * qv := by omega
    have h4' : ((m : ℤ) + 1 + 2 * qv) + 1 = (m : ℤ) + 2 * qv + 2 := by omega
    simp [wavePat, xorStep, h1, h2, h3, h4']
  · have hpat : wavePat 0 (offset (m + 1) (4 * (m : ℤ) + 8 * qu + ru))
        (offset (m + 1) (4 * (m : ℤ) + 8 * qv + rv)) = false := by
      simp [wavePat, hoffu, hoffv, h4]
    rw [hpat]
    simp [h4]

private lemma step_H_fin (k : Fin 3) (ru rv : Fin 8) (hpar : ru.val % 2 = rv.val % 2)
    (f00 f10 f01 f11 : Bool) :
    rule793 (H_fin k.val f00 f10 f01 f11 ru.val rv.val)
            (H_fin k.val f00 f10 f01 f11 ((ru.val : ℤ) + 1) ((rv.val : ℤ) + 1))
            (H_fin k.val f00 f10 f01 f11 ((ru.val : ℤ) - 1) ((rv.val : ℤ) - 1))
            (H_fin k.val f00 f10 f01 f11 ((ru.val : ℤ) + 1) ((rv.val : ℤ) - 1))
            (H_fin k.val f00 f10 f01 f11 ((ru.val : ℤ) - 1) ((rv.val : ℤ) + 1)) =
    H_fin (k.val + 1) f00 f10 f01 f11 ru.val rv.val := by
  revert k ru rv hpar f00 f10 f01 f11; decide

private lemma step_H3_fin (ru rv : Fin 8) (hpar : ru.val % 2 = rv.val % 2)
    (f00 f10 f01 f11 : Bool) :
    rule793 (H_fin 3 f00 f10 f01 f11 ru.val rv.val)
            (H_fin 3 f00 f10 f01 f11 ((ru.val : ℤ) + 1) ((rv.val : ℤ) + 1))
            (H_fin 3 f00 f10 f01 f11 ((ru.val : ℤ) - 1) ((rv.val : ℤ) - 1))
            (H_fin 3 f00 f10 f01 f11 ((ru.val : ℤ) + 1) ((rv.val : ℤ) - 1))
            (H_fin 3 f00 f10 f01 f11 ((ru.val : ℤ) - 1) ((rv.val : ℤ) + 1)) =
    !(decide (((ru.val : ℤ) + 1) % 2 = 0) ^^
      (decide ((ru.val : ℤ) = 4 ∧ (rv.val : ℤ) = 4) && xor (xor f00 f01) (xor f10 f11))) := by
  revert ru rv hpar f00 f10 f01 f11; decide

private lemma step_H_lt3 {k : ℕ} (hk : k < 3) (m : ℕ) (f : ℤ → ℤ → Bool) (u v : ℤ)
    (hpar : u % 2 = v % 2) :
    rule793 (H k m f u v)
            (H k m f (u + 1) (v + 1))
            (H k m f (u - 1) (v - 1))
            (H k m f (u + 1) (v - 1))
            (H k m f (u - 1) (v + 1)) =
    H (k + 1) m f u v := by
  set qu : ℤ := (u - 4 * (m : ℤ)) / 8
  set ru : ℤ := (u - 4 * (m : ℤ)) % 8
  set qv : ℤ := (v - 4 * (m : ℤ)) / 8
  set rv : ℤ := (v - 4 * (m : ℤ)) % 8
  have hru0 : 0 ≤ ru := Int.emod_nonneg _ (by decide)
  have hru8 : ru < 8 := Int.emod_lt_of_pos _ (by decide)
  have hrv0 : 0 ≤ rv := Int.emod_nonneg _ (by decide)
  have hrv8 : rv < 8 := Int.emod_lt_of_pos _ (by decide)
  have hu : u = 4 * (m : ℤ) + 8 * qu + ru := by omega
  have hv : v = 4 * (m : ℤ) + 8 * qv + rv := by omega
  have hu1 : u + 1 = 4 * (m : ℤ) + 8 * qu + (ru + 1) := by omega
  have hu2 : u - 1 = 4 * (m : ℤ) + 8 * qu + (ru - 1) := by omega
  have hv1 : v + 1 = 4 * (m : ℤ) + 8 * qv + (rv + 1) := by omega
  have hv2 : v - 1 = 4 * (m : ℤ) + 8 * qv + (rv - 1) := by omega
  rw [hu1, hu2, hv1, hv2, hu, hv]
  rw [H_eq_H_fin k m f qu qv ru rv (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin k m f qu qv (ru + 1) (rv + 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin k m f qu qv (ru - 1) (rv - 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin k m f qu qv (ru + 1) (rv - 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin k m f qu qv (ru - 1) (rv + 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin (k + 1) m f qu qv ru rv (by omega) (by omega) (by omega) (by omega)]
  let ruF : Fin 8 := ⟨ru.toNat, by omega⟩
  let rvF : Fin 8 := ⟨rv.toNat, by omega⟩
  have hruF : (ruF.val : ℤ) = ru := by dsimp [ruF]; omega
  have hrvF : (rvF.val : ℤ) = rv := by dsimp [rvF]; omega
  have hparF : ruF.val % 2 = rvF.val % 2 := by dsimp [ruF, rvF]; omega
  rw [← hruF, ← hrvF]
  exact step_H_fin ⟨k, hk⟩ ruF rvF hparF _ _ _ _

private lemma step_H_3 (m : ℕ) (f : ℤ → ℤ → Bool) (u v : ℤ) (hpar : u % 2 = v % 2) :
    rule793 (H 3 m f u v)
            (H 3 m f (u + 1) (v + 1))
            (H 3 m f (u - 1) (v - 1))
            (H 3 m f (u + 1) (v - 1))
            (H 3 m f (u - 1) (v + 1)) =
    H 0 (m + 1) (xorStep f) u v := by
  set qu : ℤ := (u - 4 * (m : ℤ)) / 8
  set ru : ℤ := (u - 4 * (m : ℤ)) % 8
  set qv : ℤ := (v - 4 * (m : ℤ)) / 8
  set rv : ℤ := (v - 4 * (m : ℤ)) % 8
  have hru0 : 0 ≤ ru := Int.emod_nonneg _ (by decide)
  have hru8 : ru < 8 := Int.emod_lt_of_pos _ (by decide)
  have hrv0 : 0 ≤ rv := Int.emod_nonneg _ (by decide)
  have hrv8 : rv < 8 := Int.emod_lt_of_pos _ (by decide)
  have hu : u = 4 * (m : ℤ) + 8 * qu + ru := by omega
  have hv : v = 4 * (m : ℤ) + 8 * qv + rv := by omega
  have hu1 : u + 1 = 4 * (m : ℤ) + 8 * qu + (ru + 1) := by omega
  have hu2 : u - 1 = 4 * (m : ℤ) + 8 * qu + (ru - 1) := by omega
  have hv1 : v + 1 = 4 * (m : ℤ) + 8 * qv + (rv + 1) := by omega
  have hv2 : v - 1 = 4 * (m : ℤ) + 8 * qv + (rv - 1) := by omega
  rw [hu1, hu2, hv1, hv2, hu, hv]
  rw [H_eq_H_fin 3 m f qu qv ru rv (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin 3 m f qu qv (ru + 1) (rv + 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin 3 m f qu qv (ru - 1) (rv - 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin 3 m f qu qv (ru + 1) (rv - 1) (by omega) (by omega) (by omega) (by omega),
      H_eq_H_fin 3 m f qu qv (ru - 1) (rv + 1) (by omega) (by omega) (by omega) (by omega),
      H0_succ_eq_fin m f qu qv ru rv hru0 hru8 hrv0 hrv8]
  let ruF : Fin 8 := ⟨ru.toNat, by omega⟩
  let rvF : Fin 8 := ⟨rv.toNat, by omega⟩
  have hruF : (ruF.val : ℤ) = ru := by dsimp [ruF]; omega
  have hrvF : (rvF.val : ℤ) = rv := by dsimp [rvF]; omega
  have hparF : ruF.val % 2 = rvF.val % 2 := by dsimp [ruF, rvF]; omega
  rw [← hruF, ← hrvF]
  exact step_H3_fin ruF rvF hparF _ _ _ _

/-! ### Outer diamond boundary lemma and full `G` single-step theorems -/

private lemma G_outer_eq_cb {k m : ℕ} (hk : k ≤ 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ}
    (hge : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) u v) :
    G k m f u v =
      if inDiamond (4 * (m : ℤ) + 1 + (k : ℤ)) u v then
        !decide ((u + (4 * (m : ℤ) + 1 + (k : ℤ))) % 2 = 0)
      else
        true := by
  unfold G
  split_ifs with hin
  · unfold H
    rw [wave_eq_false_of_ge hk hf hge]
    simp
  · rfl

private lemma step_G_outer {k m : ℕ} (hk : k ≤ 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ} (hpar : u % 2 = v % 2)
    (hout : ¬inDiamond (4 * (m : ℤ) + 1 + (k : ℤ)) u v) :
    rule793 (G k m f u v)
            (G k m f (u + 1) (v + 1))
            (G k m f (u - 1) (v - 1))
            (G k m f (u + 1) (v - 1))
            (G k m f (u - 1) (v + 1)) =
      if inDiamond (4 * (m : ℤ) + 2 + (k : ℤ)) u v then
        false
      else
        true := by
  set B : ℤ := 4 * (m : ℤ) + 1 + (k : ℤ)
  have hB : 1 ≤ B := by omega
  have hB_def : 4 * (m : ℤ) + 1 + (k : ℤ) = B := rfl
  have hB2 : 4 * (m : ℤ) + 2 + (k : ℤ) = B + 1 := by omega
  rw [hB2]
  have h0 : G k m f u v = true := by unfold G; rw [hB_def, if_neg hout]
  rw [h0]
  have hge1 : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) (u + 1) (v + 1) := by
    unfold inDiamond at hout ⊢; omega
  have hge2 : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) (u - 1) (v - 1) := by
    unfold inDiamond at hout ⊢; omega
  have hge3 : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) (u + 1) (v - 1) := by
    unfold inDiamond at hout ⊢; omega
  have hge4 : ¬inDiamond (4 * (m : ℤ) + (k : ℤ)) (u - 1) (v + 1) := by
    unfold inDiamond at hout ⊢; omega
  rw [G_outer_eq_cb hk hf hge1, G_outer_eq_cb hk hf hge2,
      G_outer_eq_cb hk hf hge3, G_outer_eq_cb hk hf hge4]
  simp only [hB_def]
  by_cases hring : inDiamond (B + 1) u v
  · have hpar_plus : (u + 1 + B) % 2 = 0 := by unfold inDiamond at hout hring; omega
    have hpar_minus : (u - 1 + B) % 2 = 0 := by unfold inDiamond at hout hring; omega
    simp only [hpar_plus, hpar_minus, decide_true, Bool.not_true, hring, ite_true]
    have hcases :
        ((u = B + 1 ∨ u = -(B + 1)) ∧ (v = B + 1 ∨ v = -(B + 1))) ∨
        ((u = B + 1 ∨ u = -(B + 1)) ∧ -(B - 1) ≤ v ∧ v ≤ B - 1) ∨
        ((-(B - 1) ≤ u ∧ u ≤ B - 1) ∧ (v = B + 1 ∨ v = -(B + 1))) := by
      unfold inDiamond at hout hring; omega
    rcases hcases with ⟨hu | hu, hv | hv⟩ | ⟨hu | hu, hv1, hv2⟩ | ⟨⟨hu1, hu2⟩, hv | hv⟩
    · subst hu; subst hv
      have h1 : ¬inDiamond B (B + 1 + 1) (B + 1 + 1) := by unfold inDiamond; omega
      have h2 : inDiamond B (B + 1 - 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h3 : ¬inDiamond B (B + 1 + 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h4 : ¬inDiamond B (B + 1 - 1) (B + 1 + 1) := by unfold inDiamond; omega
      rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; rfl
    · subst hu; subst hv
      have h1 : ¬inDiamond B (B + 1 + 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      have h2 : ¬inDiamond B (B + 1 - 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h3 : ¬inDiamond B (B + 1 + 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h4 : inDiamond B (B + 1 - 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; rfl
    · subst hu; subst hv
      have h1 : ¬inDiamond B (-(B + 1) + 1) (B + 1 + 1) := by unfold inDiamond; omega
      have h2 : ¬inDiamond B (-(B + 1) - 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h3 : inDiamond B (-(B + 1) + 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h4 : ¬inDiamond B (-(B + 1) - 1) (B + 1 + 1) := by unfold inDiamond; omega
      rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]; rfl
    · subst hu; subst hv
      have h1 : inDiamond B (-(B + 1) + 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      have h2 : ¬inDiamond B (-(B + 1) - 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h3 : ¬inDiamond B (-(B + 1) + 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h4 : ¬inDiamond B (-(B + 1) - 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]; rfl
    · subst hu
      have h1 : ¬inDiamond B (B + 1 + 1) (v + 1) := by unfold inDiamond; omega
      have h2 : inDiamond B (B + 1 - 1) (v - 1) := by unfold inDiamond; omega
      have h3 : ¬inDiamond B (B + 1 + 1) (v - 1) := by unfold inDiamond; omega
      have h4 : inDiamond B (B + 1 - 1) (v + 1) := by unfold inDiamond; omega
      rw [if_neg h1, if_pos h2, if_neg h3, if_pos h4]; rfl
    · subst hu
      have h1 : inDiamond B (-(B + 1) + 1) (v + 1) := by unfold inDiamond; omega
      have h2 : ¬inDiamond B (-(B + 1) - 1) (v - 1) := by unfold inDiamond; omega
      have h3 : inDiamond B (-(B + 1) + 1) (v - 1) := by unfold inDiamond; omega
      have h4 : ¬inDiamond B (-(B + 1) - 1) (v + 1) := by unfold inDiamond; omega
      rw [if_pos h1, if_neg h2, if_pos h3, if_neg h4]; rfl
    · subst hv
      have h1 : ¬inDiamond B (u + 1) (B + 1 + 1) := by unfold inDiamond; omega
      have h2 : inDiamond B (u - 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h3 : inDiamond B (u + 1) (B + 1 - 1) := by unfold inDiamond; omega
      have h4 : ¬inDiamond B (u - 1) (B + 1 + 1) := by unfold inDiamond; omega
      rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4]; rfl
    · subst hv
      have h1 : inDiamond B (u + 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      have h2 : ¬inDiamond B (u - 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h3 : ¬inDiamond B (u + 1) (-(B + 1) - 1) := by unfold inDiamond; omega
      have h4 : inDiamond B (u - 1) (-(B + 1) + 1) := by unfold inDiamond; omega
      rw [if_pos h1, if_neg h2, if_neg h3, if_pos h4]; rfl
  · have h1 : ¬inDiamond B (u + 1) (v + 1) := by unfold inDiamond at hring ⊢; omega
    have h2 : ¬inDiamond B (u - 1) (v - 1) := by unfold inDiamond at hring ⊢; omega
    have h3 : ¬inDiamond B (u + 1) (v - 1) := by unfold inDiamond at hring ⊢; omega
    have h4 : ¬inDiamond B (u - 1) (v + 1) := by unfold inDiamond at hring ⊢; omega
    rw [if_neg hring, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; rfl

private lemma step_G_lt3 {k m : ℕ} (hk : k < 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ} (hpar : u % 2 = v % 2) :
    rule793 (G k m f u v)
            (G k m f (u + 1) (v + 1))
            (G k m f (u - 1) (v - 1))
            (G k m f (u + 1) (v - 1))
            (G k m f (u - 1) (v + 1)) =
    G (k + 1) m f u v := by
  have hk3 : k ≤ 3 := by omega
  by_cases hin : inDiamond (4 * (m : ℤ) + 1 + (k : ℤ)) u v
  · rw [G_eq_H_of_le hk3 hf hpar (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le hk3 hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le hk3 hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le hk3 hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le hk3 hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        step_H_lt3 hk m f u v hpar]
    unfold G
    have hin' : inDiamond (4 * (m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ)) u v := by
      unfold inDiamond at hin ⊢; push_cast; omega
    rw [if_pos hin']
  · rw [step_G_outer hk3 hf hpar hin]
    unfold G
    by_cases hring : inDiamond (4 * (m : ℤ) + 2 + (k : ℤ)) u v
    · have hring' : inDiamond (4 * (m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ)) u v := by
        unfold inDiamond at hring ⊢; push_cast; omega
      rw [if_pos hring, if_pos hring']
      have hw : wave (k + 1) m f u v = false :=
        wave_eq_false_of_ge (by omega) hf (by unfold inDiamond at hin ⊢; push_cast; omega)
      have hcb : (u + (4 * (m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ))) % 2 = 0 := by
        unfold inDiamond at hin hring; push_cast; omega
      unfold H
      rw [hw, hcb]
      rfl
    · have hring' : ¬inDiamond (4 * (m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ)) u v := by
        unfold inDiamond at hring ⊢; push_cast; omega
      rw [if_neg hring, if_neg hring']

private lemma step_G_3 {m : ℕ} {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f) {u v : ℤ} (hpar : u % 2 = v % 2) :
    rule793 (G 3 m f u v)
            (G 3 m f (u + 1) (v + 1))
            (G 3 m f (u - 1) (v - 1))
            (G 3 m f (u + 1) (v - 1))
            (G 3 m f (u - 1) (v + 1)) =
    G 0 (m + 1) (xorStep f) u v := by
  by_cases hin : inDiamond (4 * (m : ℤ) + 1 + ((3 : ℕ) : ℤ)) u v
  · rw [G_eq_H_of_le (le_refl 3) hf hpar (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le (le_refl 3) hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le (le_refl 3) hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le (le_refl 3) hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        G_eq_H_of_le (le_refl 3) hf (by omega) (by unfold inDiamond at hin ⊢; omega),
        step_H_3 m f u v hpar]
    unfold G
    have hin' : inDiamond (4 * ((m + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) u v := by
      unfold inDiamond at hin ⊢; push_cast; omega
    rw [if_pos hin']
  · rw [step_G_outer (le_refl 3) hf hpar hin]
    unfold G
    by_cases hring : inDiamond (4 * (m : ℤ) + 2 + ((3 : ℕ) : ℤ)) u v
    · have hring' : inDiamond (4 * ((m + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) u v := by
        unfold inDiamond at hring ⊢; push_cast; omega
      rw [if_pos hring, if_pos hring']
      have hw : wave 0 (m + 1) (xorStep f) u v = false :=
        wave_eq_false_of_ge (by decide) (validSupport_xorStep hf)
          (by unfold inDiamond at hin ⊢; push_cast; omega)
      have hcb : (u + (4 * ((m + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ))) % 2 = 0 := by
        unfold inDiamond at hin hring; push_cast; omega
      unfold H
      rw [hw, hcb]
      rfl
    · have hring' : ¬inDiamond (4 * ((m + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) u v := by
        unfold inDiamond at hring ⊢; push_cast; omega
      rw [if_neg hring, if_neg hring']

/-! ### 1D Rule 90 and exact characterization of `cell 793 (4 * m + 1 + k)` -/

private def rule90 : ℕ → ℤ → Bool
  | 0, a => decide (a = 0)
  | m + 1, a => xor (rule90 m (a - 1)) (rule90 m (a + 1))

private def prod90 (m : ℕ) (a b : ℤ) : Bool :=
  rule90 m a && rule90 m b

private lemma xorStep_prod90 (m : ℕ) (a b : ℤ) :
    xorStep (prod90 m) a b = prod90 (m + 1) a b := by
  dsimp only [xorStep, prod90]
  have ha : rule90 (m + 1) a = xor (rule90 m (a - 1)) (rule90 m (a + 1)) := rfl
  have hb : rule90 (m + 1) b = xor (rule90 m (b - 1)) (rule90 m (b + 1)) := rfl
  rw [ha, hb]
  cases rule90 m (a - 1) <;> cases rule90 m (a + 1) <;>
    cases rule90 m (b - 1) <;> cases rule90 m (b + 1) <;> rfl

private lemma rule90_support (m : ℕ) (a : ℤ) (h : rule90 m a = true) :
    -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ) := by
  induction m generalizing a with
  | zero => simp [rule90] at h; omega
  | succ m ih =>
    unfold rule90 at h
    by_cases h1 : rule90 m (a - 1) = true
    · have := ih (a - 1) h1; push_cast; omega
    · by_cases h2 : rule90 m (a + 1) = true
      · have := ih (a + 1) h2; push_cast; omega
      · simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2] at h

private lemma validSupport_prod90 (m : ℕ) : ValidSupport m (prod90 m) := by
  intro a b hab
  unfold prod90 at hab
  simp only [Bool.and_eq_true] at hab
  have ha := rule90_support m a hab.1
  have hb := rule90_support m b hab.2
  exact ⟨ha.1, ha.2, hb.1, hb.2⟩

private lemma cell_one (i j : ℤ) :
    cell 793 1 i j = G 0 0 (prod90 0) (i + j) (i - j) := by
  by_cases h : -1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1
  · have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  · have h0 : cell 793 0 i j = false := by simp [cell]; omega
    have h1 : cell 793 0 (i + 1) j = false := by simp [cell]; omega
    have h2 : cell 793 0 (i - 1) j = false := by simp [cell]; omega
    have h3 : cell 793 0 i (j + 1) = false := by simp [cell]; omega
    have h4 : cell 793 0 i (j - 1) = false := by simp [cell]; omega
    have hout : ¬inDiamond (4 * ((0 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) (i + j) (i - j) := by
      unfold inDiamond; omega
    change rule793 (cell 793 0 i j) (cell 793 0 (i + 1) j) (cell 793 0 (i - 1) j)
      (cell 793 0 i (j + 1)) (cell 793 0 i (j - 1)) = G 0 0 (prod90 0) (i + j) (i - j)
    rw [h0, h1, h2, h3, h4]
    unfold G
    rw [if_neg hout]
    rfl

private lemma cell_step_from_G {t k m : ℕ} (hk : k < 3) {f : ℤ → ℤ → Bool}
    (hf : ValidSupport m f)
    (ht : ∀ i j : ℤ, cell 793 t i j = G k m f (i + j) (i - j)) :
    ∀ i j : ℤ, cell 793 (t + 1) i j = G (k + 1) m f (i + j) (i - j) := by
  intro i j
  change rule793 (cell 793 t i j) (cell 793 t (i + 1) j) (cell 793 t (i - 1) j)
    (cell 793 t i (j + 1)) (cell 793 t i (j - 1)) = _
  rw [ht i j, ht (i + 1) j, ht (i - 1) j, ht i (j + 1), ht i (j - 1)]
  have e1 : (i + 1) + j = (i + j) + 1 := by omega
  have e2 : (i + 1) - j = (i - j) + 1 := by omega
  have e3 : (i - 1) + j = (i + j) - 1 := by omega
  have e4 : (i - 1) - j = (i - j) - 1 := by omega
  have e5 : i + (j + 1) = (i + j) + 1 := by omega
  have e6 : i - (j + 1) = (i - j) - 1 := by omega
  have e7 : i + (j - 1) = (i + j) - 1 := by omega
  have e8 : i - (j - 1) = (i - j) + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact step_G_lt3 hk hf (by omega)

private lemma cell_4m_add_1 (m : ℕ) :
    ∀ i j : ℤ, cell 793 (4 * m + 1) i j = G 0 m (prod90 m) (i + j) (i - j) := by
  induction m with
  | zero => exact cell_one
  | succ m ih =>
    have h1 := cell_step_from_G (k := 0) (by decide) (validSupport_prod90 m) ih
    have h2 := cell_step_from_G (k := 1) (by decide) (validSupport_prod90 m) h1
    have h3 := cell_step_from_G (k := 2) (by decide) (validSupport_prod90 m) h2
    intro i j
    have heq : 4 * (m + 1) + 1 = ((4 * m + 1 + 1 + 1 + 1) + 1) := by omega
    rw [heq]
    change rule793 (cell 793 (4 * m + 1 + 1 + 1 + 1) i j)
      (cell 793 (4 * m + 1 + 1 + 1 + 1) (i + 1) j)
      (cell 793 (4 * m + 1 + 1 + 1 + 1) (i - 1) j)
      (cell 793 (4 * m + 1 + 1 + 1 + 1) i (j + 1))
      (cell 793 (4 * m + 1 + 1 + 1 + 1) i (j - 1)) = _
    rw [h3 i j, h3 (i + 1) j, h3 (i - 1) j, h3 i (j + 1), h3 i (j - 1)]
    have e1 : (i + 1) + j = (i + j) + 1 := by omega
    have e2 : (i + 1) - j = (i - j) + 1 := by omega
    have e3 : (i - 1) + j = (i + j) - 1 := by omega
    have e4 : (i - 1) - j = (i - j) - 1 := by omega
    have e5 : i + (j + 1) = (i + j) + 1 := by omega
    have e6 : i - (j + 1) = (i - j) - 1 := by omega
    have e7 : i + (j - 1) = (i + j) - 1 := by omega
    have e8 : i - (j - 1) = (i - j) + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    rw [step_G_3 (validSupport_prod90 m) (by omega)]
    have hfun : xorStep (prod90 m) = prod90 (m + 1) := by
      funext a b; exact xorStep_prod90 m a b
    rw [hfun]

private lemma cell_4m_add_3 (m : ℕ) :
    ∀ i j : ℤ, cell 793 (4 * m + 3) i j = G 2 m (prod90 m) (i + j) (i - j) := by
  have h1 := cell_step_from_G (k := 0) (by decide) (validSupport_prod90 m) (cell_4m_add_1 m)
  have h2 := cell_step_from_G (k := 1) (by decide) (validSupport_prod90 m) h1
  exact h2

/-! ### Exact Rule 90 profile at `m = 2 ^ k - 1` -/

private def iter90 : ℕ → (ℤ → Bool) → ℤ → Bool
  | 0, g, a => g a
  | n + 1, g, a => xor (iter90 n g (a - 1)) (iter90 n g (a + 1))

private lemma iter90_add (m n : ℕ) (g : ℤ → Bool) (a : ℤ) :
    iter90 (m + n) g a = iter90 m (iter90 n g) a := by
  induction m generalizing a with
  | zero => simp [iter90]
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [heq]
    simp [iter90, ih]

private lemma iter90_rule90 (m n : ℕ) (a : ℤ) :
    iter90 m (rule90 n) a = rule90 (m + n) a := by
  induction m generalizing a with
  | zero => simp [iter90]
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [heq]
    simp [iter90, rule90, ih]

private lemma iter90_pow2 (k : ℕ) (g : ℤ → Bool) (a : ℤ) :
    iter90 (2 ^ k) g a = xor (g (a - (2 ^ k : ℕ))) (g (a + (2 ^ k : ℕ))) := by
  induction k generalizing g a with
  | zero => simp [iter90]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, iter90_add, ih, ih, ih]
    have h1 : a - ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) = a := by omega
    have h2 : a + ((2 ^ k : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) = a := by omega
    have h3 : a - ((2 ^ k : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) = a - ((2 ^ k + 2 ^ k : ℕ) : ℤ) := by
      push_cast; omega
    have h4 : a + ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) = a + ((2 ^ k + 2 ^ k : ℕ) : ℤ) := by
      push_cast; omega
    rw [h1, h2, h3, h4]
    cases g (a - ((2 ^ k + 2 ^ k : ℕ) : ℤ)) <;> cases g a <;>
      cases g (a + ((2 ^ k + 2 ^ k : ℕ) : ℤ)) <;> rfl

private lemma rule90_pow2_sub_one (k : ℕ) (a : ℤ) :
    rule90 (2 ^ k - 1) a =
      decide (-((2 ^ k - 1 : ℕ) : ℤ) ≤ a ∧ a ≤ ((2 ^ k - 1 : ℕ) : ℤ) ∧
        (a - ((2 ^ k - 1 : ℕ) : ℤ)) % 2 = 0) := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, Nat.sub_self, rule90, Nat.cast_zero, neg_zero, sub_zero]
    by_cases ha : a = 0
    · subst ha; simp
    · have hnot : ¬(0 ≤ a ∧ a ≤ 0 ∧ a % 2 = 0) := by omega
      rw [decide_eq_false ha, decide_eq_false hnot]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [hsplit, ← iter90_rule90, iter90_pow2, ih, ih]
    set M : ℤ := ((2 ^ k : ℕ) : ℤ)
    have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast hpos
    have hcast1 : ((2 ^ k - 1 : ℕ) : ℤ) = M - 1 := by omega
    have hcast2 : ((2 ^ k + (2 ^ k - 1) : ℕ) : ℤ) = 2 * M - 1 := by omega
    rw [hcast1, hcast2]
    by_cases hpos_a : 1 ≤ a ∧ a ≤ 2 * M - 1 ∧ (a - (2 * M - 1)) % 2 = 0
    · have hL : -(M - 1) ≤ a - M ∧ a - M ≤ M - 1 ∧ (a - M - (M - 1)) % 2 = 0 := by omega
      have hR : ¬(-(M - 1) ≤ a + M ∧ a + M ≤ M - 1 ∧ (a + M - (M - 1)) % 2 = 0) := by omega
      have hT : -(2 * M - 1) ≤ a ∧ a ≤ 2 * M - 1 ∧ (a - (2 * M - 1)) % 2 = 0 := by omega
      rw [decide_eq_true hL, decide_eq_false hR, decide_eq_true hT]; rfl
    · by_cases hneg_a : -(2 * M - 1) ≤ a ∧ a ≤ -1 ∧ (a - (2 * M - 1)) % 2 = 0
      · have hL : ¬(-(M - 1) ≤ a - M ∧ a - M ≤ M - 1 ∧ (a - M - (M - 1)) % 2 = 0) := by omega
        have hR : -(M - 1) ≤ a + M ∧ a + M ≤ M - 1 ∧ (a + M - (M - 1)) % 2 = 0 := by omega
        have hT : -(2 * M - 1) ≤ a ∧ a ≤ 2 * M - 1 ∧ (a - (2 * M - 1)) % 2 = 0 := by omega
        rw [decide_eq_false hL, decide_eq_true hR, decide_eq_true hT]; rfl
      · have hL : ¬(-(M - 1) ≤ a - M ∧ a - M ≤ M - 1 ∧ (a - M - (M - 1)) % 2 = 0) := by omega
        have hR : ¬(-(M - 1) ≤ a + M ∧ a + M ≤ M - 1 ∧ (a + M - (M - 1)) % 2 = 0) := by omega
        have hT : ¬(-(2 * M - 1) ≤ a ∧ a ≤ 2 * M - 1 ∧ (a - (2 * M - 1)) % 2 = 0) := by omega
        rw [decide_eq_false hL, decide_eq_false hR, decide_eq_false hT]; rfl

/-! ### Exact OFF-cell count at `t = 4 * m + 3` for `m = 2 ^ k - 1` -/

private def tile2 (ru rv : ℕ) : Bool :=
  decide (ru < 7 ∧ rv < 7 ∧ ru % 2 = rv % 2) &&
    (decide (ru % 2 = 0) ^^ wavePat 2 ((ru : ℤ) - 3) ((rv : ℤ) - 3))

private def tile2Set : Finset (ℕ × ℕ) :=
  (Finset.range 8 ×ˢ Finset.range 8).filter (fun r => tile2 r.1 r.2)

private lemma tile2Set_card : tile2Set.card = 21 := by
  decide

private lemma G2_full_eq_not_tile2 (k : ℕ) (qu qv ru rv : ℕ)
    (hqu : qu < 2 ^ k) (hqv : qv < 2 ^ k)
    (hru : ru < 8) (hrv : rv < 8) (hpar : ru % 2 = rv % 2) :
    let m : ℕ := 2 ^ k - 1
    let t : ℤ := 4 * (m : ℤ) + 3
    G 2 m (prod90 m) ((8 * qu + ru : ℕ) - t) ((8 * qv + rv : ℕ) - t) =
      !tile2 ru rv := by
  intro m t
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hqu_m : qu ≤ m := by dsimp [m]; omega
  have hqv_m : qv ≤ m := by dsimp [m]; omega
  have hm : (m : ℤ) = ((2 ^ k : ℕ) : ℤ) - 1 := by
    dsimp [m]; exact Int.ofNat_sub hpos
  by_cases h7 : ru < 7 ∧ rv < 7
  · have hin : inDiamond (4 * (m : ℤ) + 1 + ((2 : ℕ) : ℤ))
        (((8 * qu + ru : ℕ) : ℤ) - t) (((8 * qv + rv : ℕ) : ℤ) - t) := by
      unfold inDiamond; dsimp [t]; omega
    unfold G
    rw [if_pos hin]
    unfold H wave
    have hmod : (((8 * qu + ru : ℕ) : ℤ) - t + (4 * (m : ℤ) + 1 + ((2 : ℕ) : ℤ))) % 2 =
        (ru : ℤ) % 2 := by dsimp [t]; omega
    have hsu : site m (((8 * qu + ru : ℕ) : ℤ) - t) = 2 * (qu : ℤ) - (m : ℤ) := by
      unfold site; dsimp [t]; omega
    have hsv : site m (((8 * qv + rv : ℕ) : ℤ) - t) = 2 * (qv : ℤ) - (m : ℤ) := by
      unfold site; dsimp [t]; omega
    have hou : offset m (((8 * qu + ru : ℕ) : ℤ) - t) = (ru : ℤ) - 3 := by
      unfold offset; dsimp [t]; omega
    have hov : offset m (((8 * qv + rv : ℕ) : ℤ) - t) = (rv : ℤ) - 3 := by
      unfold offset; dsimp [t]; omega
    have hp1 : rule90 m (2 * (qu : ℤ) - (m : ℤ)) = true := by
      dsimp [m]
      rw [rule90_pow2_sub_one]
      simp only [decide_eq_true_eq]
      omega
    have hp2 : rule90 m (2 * (qv : ℤ) - (m : ℤ)) = true := by
      dsimp [m]
      rw [rule90_pow2_sub_one]
      simp only [decide_eq_true_eq]
      omega
    have hprod : prod90 m (2 * (qu : ℤ) - (m : ℤ)) (2 * (qv : ℤ) - (m : ℤ)) = true := by
      simp [prod90, hp1, hp2]
    have hmodNat : ((ru : ℤ) % 2 = 0) ↔ (ru % 2 = 0) := by omega
    rw [hmod, hsu, hsv, hou, hov, hprod]
    simp [tile2, h7, hpar, hmodNat]
  · have htile : tile2 ru rv = false := by
      unfold tile2
      have : ¬(ru < 7 ∧ rv < 7 ∧ ru % 2 = rv % 2) := fun hc => h7 ⟨hc.1, hc.2.1⟩
      simp [this]
    rw [htile]
    simp only [Bool.not_false]
    unfold G
    split_ifs with hin
    · unfold H wave
      have hru7_or : ru = 7 ∨ rv = 7 := by omega
      have hmod1 : (((8 * qu + ru : ℕ) : ℤ) - t + (4 * (m : ℤ) + 1 + ((2 : ℕ) : ℤ))) % 2 = 1 := by
        dsimp [t]; omega
      have hou : offset m (((8 * qu + ru : ℕ) : ℤ) - t) = (ru : ℤ) - 3 := by
        unfold offset; dsimp [t]; omega
      have hov : offset m (((8 * qv + rv : ℕ) : ℤ) - t) = (rv : ℤ) - 3 := by
        unfold offset; dsimp [t]; omega
      have hpat : wavePat 2 ((ru : ℤ) - 3) ((rv : ℤ) - 3) = false := by
        simp only [wavePat, decide_eq_false_iff_not]
        omega
      rw [hmod1, hou, hov, hpat]
      simp
    · rfl

private lemma offCount_pow2_sub_one (k : ℕ) :
    let t := 4 * (2 ^ k - 1) + 3
    (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 0 else 1) =
    21 * (2 ^ k * 2 ^ k) := by
  intro t
  set m : ℕ := 2 ^ k - 1
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ht_eq : t = 4 * m + 3 := rfl
  have h2t : 2 * t = 8 * (2 ^ k) - 2 := by dsimp [t]; omega
  let sq := (Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter
    (fun p => !cell 793 t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t))
  have hsum_card :
      (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 0 else 1) = sq.card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) <;> rfl
  rw [hsum_card]
  let dom := (Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)) ×ˢ tile2Set
  have hdom_card : dom.card = 21 * (2 ^ k * 2 ^ k) := by
    dsimp [dom]
    rw [Finset.card_product, Finset.card_product, Finset.card_range, tile2Set_card]
    ring
  rw [← hdom_card]
  symm
  refine Finset.card_bij
    (fun x _ => ((8 * x.1.1 + x.2.1 + (8 * x.1.2 + x.2.2)) / 2,
                 (8 * x.1.1 + x.2.1 + 2 * t - (8 * x.1.2 + x.2.2)) / 2))
    ?_ ?_ ?_
  · rintro ⟨⟨qu, qv⟩, ⟨ru, rv⟩⟩ hx
    simp only [dom, tile2Set, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hx
    rcases hx with ⟨⟨hqu, hqv⟩, ⟨⟨hru, hrv⟩, htile⟩⟩
    have htile_parts : ru < 7 ∧ rv < 7 ∧ ru % 2 = rv % 2 := by
      unfold tile2 at htile
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htile
      exact htile.1
    rcases htile_parts with ⟨hru7, hrv7, hpar⟩
    set U := 8 * qu + ru
    set V := 8 * qv + rv
    have hU : U ≤ 2 * t := by omega
    have hV : V ≤ 2 * t := by omega
    have hUVpar : U % 2 = V % 2 := by omega
    set pi := (U + V) / 2
    set pj := (U + 2 * t - V) / 2
    have hpi : pi < 2 * t + 1 := by omega
    have hpj : pj < 2 * t + 1 := by omega
    have hcell := cell_4m_add_3 m ((pi : ℤ) - t) ((pj : ℤ) - t)
    have hadd : ((pi : ℤ) - t) + ((pj : ℤ) - t) = (U : ℤ) - t := by omega
    have hsub : ((pi : ℤ) - t) - ((pj : ℤ) - t) = (V : ℤ) - t := by omega
    have hG := G2_full_eq_not_tile2 k qu qv ru rv hqu hqv hru hrv hpar
    simp only [sq, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hpi, hpj⟩, ?_⟩
    rw [ht_eq, hcell, hadd, hsub]
    dsimp only [U, V]
    have htcast : (t : ℤ) = 4 * (m : ℤ) + 3 := by omega
    rw [htcast]
    dsimp only at hG
    rw [hG, htile]
    rfl
  · rintro ⟨⟨qu1, qv1⟩, ⟨ru1, rv1⟩⟩ hx1 ⟨⟨qu2, qv2⟩, ⟨ru2, rv2⟩⟩ hx2 heq
    simp only [dom, tile2Set, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨⟨hqu1, hqv1⟩, ⟨⟨hru1, hrv1⟩, htile1⟩⟩
    rcases hx2 with ⟨⟨hqu2, hqv2⟩, ⟨⟨hru2, hrv2⟩, htile2⟩⟩
    have hp1 : ru1 < 7 ∧ rv1 < 7 ∧ ru1 % 2 = rv1 % 2 := by
      unfold tile2 at htile1; simp only [Bool.and_eq_true, decide_eq_true_eq] at htile1; exact htile1.1
    have hp2 : ru2 < 7 ∧ rv2 < 7 ∧ ru2 % 2 = rv2 % 2 := by
      unfold tile2 at htile2; simp only [Bool.and_eq_true, decide_eq_true_eq] at htile2; exact htile2.1
    simp only [Prod.mk.injEq] at heq
    have hqu_eq : qu1 = qu2 := by omega
    have hqv_eq : qv1 = qv2 := by omega
    have hru_eq : ru1 = ru2 := by omega
    have hrv_eq : rv1 = rv2 := by omega
    subst hqu_eq; subst hqv_eq; subst hru_eq; subst hrv_eq; rfl
  · rintro ⟨pi, pj⟩ hp
    simp only [sq, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hpi, hpj⟩, hfalse⟩
    have hcell := cell_4m_add_3 m ((pi : ℤ) - t) ((pj : ℤ) - t)
    rw [ht_eq, hcell] at hfalse
    set u : ℤ := ((pi : ℤ) - t) + ((pj : ℤ) - t)
    set v : ℤ := ((pi : ℤ) - t) - ((pj : ℤ) - t)
    have hin : inDiamond (4 * (m : ℤ) + 1 + ((2 : ℕ) : ℤ)) u v := by
      by_contra hnot
      unfold G at hfalse
      rw [if_neg hnot] at hfalse
      simp at hfalse
    have htcast : (t : ℤ) = 4 * (m : ℤ) + 3 := by omega
    have hU_nn : 0 ≤ u + t := by unfold inDiamond at hin; omega
    have hV_nn : 0 ≤ v + t := by unfold inDiamond at hin; omega
    set U : ℕ := (u + t).toNat
    set V : ℕ := (v + t).toNat
    have hU_eq : (U : ℤ) = u + t := by omega
    have hV_eq : (V : ℤ) = v + t := by omega
    have hU_le : U ≤ 2 * t := by unfold inDiamond at hin; omega
    have hV_le : V ≤ 2 * t := by unfold inDiamond at hin; omega
    have hUVpar : U % 2 = V % 2 := by omega
    refine ⟨((U / 8, V / 8), (U % 8, V % 8)), ?_, ?_⟩
    · have hqu : U / 8 < 2 ^ k := by omega
      have hqv : V / 8 < 2 ^ k := by omega
      have hru : U % 8 < 8 := Nat.mod_lt _ (by decide)
      have hrv : V % 8 < 8 := Nat.mod_lt _ (by decide)
      have hpar : (U % 8) % 2 = (V % 8) % 2 := by omega
      have hG := G2_full_eq_not_tile2 k (U / 8) (V / 8) (U % 8) (V % 8) hqu hqv hru hrv hpar
      dsimp only at hG
      have hU_rec : 8 * (U / 8) + U % 8 = U := by omega
      have hV_rec : 8 * (V / 8) + V % 8 = V := by omega
      rw [hU_rec, hV_rec, hU_eq, hV_eq] at hG
      have hsub1 : u + (t : ℤ) - (4 * (m : ℤ) + 3) = u := by omega
      have hsub2 : v + (t : ℤ) - (4 * (m : ℤ) + 3) = v := by omega
      rw [hsub1, hsub2] at hG
      rw [hG, Bool.not_not] at hfalse
      simp only [dom, tile2Set, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      exact ⟨⟨hqu, hqv⟩, ⟨⟨hru, hrv⟩, hfalse⟩⟩
    · simp only [Prod.mk.injEq]
      constructor <;> omega

private lemma onCount_pow2_sub_one (k : ℕ) :
    onCount 793 (4 * (2 ^ k - 1) + 3) + 21 * (2 ^ k * 2 ^ k) =
      (2 * (4 * (2 ^ k - 1) + 3) + 1) * (2 * (4 * (2 ^ k - 1) + 3) + 1) := by
  set t := 4 * (2 ^ k - 1) + 3
  rw [← offCount_pow2_sub_one k]
  unfold onCount
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i ∈ Finset.range (2 * t + 1),
      (∑ j ∈ Finset.range (2 * t + 1), if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0) +
      (∑ j ∈ Finset.range (2 * t + 1), if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 0 else 1) =
      2 * t + 1 := by
    intro i _
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ Finset.range (2 * t + 1),
        (if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0) +
        (if cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) then 0 else 1) = 1 := by
      intro j _
      cases cell 793 t ((i : ℤ) - t) ((j : ℤ) - t) <;> rfl
    rw [Finset.sum_congr rfl h1]
    simp
  rw [Finset.sum_congr rfl hrow]
  simp

/-! ### Parts 1, 2, 3 of the main theorem -/

private lemma a_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 43 * (4 : ℚ) ^ (n - 2) - 4 * (2 : ℚ) ^ n + 1 := by
  set k := n - 2
  have hn_eq : n = k + 2 := by omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ht_eq : 2 ^ n - 1 = 4 * (2 ^ k - 1) + 3 := by
    rw [hn_eq]
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega
  have hon := onCount_pow2_sub_one k
  have h2t : 2 * (4 * (2 ^ k - 1) + 3) + 1 = 8 * 2 ^ k - 1 := by omega
  rw [h2t] at hon
  have hhon_q : (onCount 793 (4 * (2 ^ k - 1) + 3) : ℚ) + 21 * ((2 ^ k : ℚ) * (2 ^ k : ℚ)) =
      (8 * (2 ^ k : ℚ) - 1) * (8 * (2 ^ k : ℚ) - 1) := by
    have hcast : ((8 * 2 ^ k - 1 : ℕ) : ℚ) = 8 * (2 ^ k : ℚ) - 1 := by
      have h8 : 1 ≤ 8 * 2 ^ k := by omega
      rw [Nat.cast_sub h8]
      push_cast
      rfl
    have hq := congrArg (fun x : ℕ => (x : ℚ)) hon
    push_cast at hq
    rw [hcast] at hq
    exact hq
  have ha_eq : (a n : ℚ) = (onCount 793 (4 * (2 ^ k - 1) + 3) : ℚ) := by
    unfold a
    rw [ht_eq]
    push_cast
    rfl
  rw [ha_eq]
  have h4 : (4 : ℚ) ^ k = (2 ^ k : ℚ) * (2 ^ k : ℚ) := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2n : (2 : ℚ) ^ n = 4 * (2 ^ k : ℚ) := by
    rw [hn_eq, pow_add]
    ring
  rw [h4, h2n]
  linarith

private lemma a_recurrence (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℚ) = 7 * (a (n - 1) : ℚ) - 14 * (a (n - 2) : ℚ) + 8 * (a (n - 3) : ℚ) := by
  have h0 := a_closed n (by omega)
  have h1 := a_closed (n - 1) (by omega)
  have h2 := a_closed (n - 2) (by omega)
  have h3 := a_closed (n - 3) (by omega)
  rw [h0, h1, h2, h3]
  set k := n - 5
  have f00 : n - 2 = k + 3 := by omega
  have f0 : n - 1 - 2 = k + 2 := by omega
  have f1 : n - 2 - 2 = k + 1 := by omega
  have f2 : n - 3 - 2 = k := by omega
  have e0 : n = k + 5 := by omega
  have e1 : n - 1 = k + 4 := by omega
  have e3 : n - 3 = k + 2 := by omega
  rw [f0, f1, f2, f00, e1, e3, e0]
  ring

private lemma a_zero : (a 0 : ℚ) = 1 := by
  have h : a 0 = 1 := by decide
  exact_mod_cast h

private lemma a_one : (a 1 : ℚ) = 4 := by
  have h : a 1 = 4 := by decide
  exact_mod_cast h

private lemma a_two : (a 2 : ℚ) = 28 := by
  rw [a_closed 2 (by decide)]; norm_num

private lemma a_three : (a 3 : ℚ) = 141 := by
  rw [a_closed 3 (by decide)]; norm_num

private lemma a_four : (a 4 : ℚ) = 625 := by
  rw [a_closed 4 (by decide)]; norm_num

open PowerSeries in
private lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 3 * X + 14 * X ^ 2 - 7 * X ^ 3 - 2 * X ^ 4 := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun m => (a m : ℚ))
  have hdist :
      F * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      F - C 7 * (X ^ 1 * F) + C 14 * (X ^ 2 * F) - C 8 * (X ^ 3 * F) := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs :
      (1 - 3 * X + 14 * X ^ 2 - 7 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℚ) =
      C 1 - C 3 * X ^ 1 + C 14 * X ^ 2 - C 7 * X ^ 3 - C 2 * X ^ 4 := by
    simp only [map_one, map_ofNat, pow_one]
  change F * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = _
  rw [hdist, hrhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C, F, coeff_mk]
  match n with
  | 0 => simp [a_zero]
  | 1 => simp [a_zero, a_one]; norm_num
  | 2 => simp [a_zero, a_one, a_two]; norm_num
  | 3 => simp [a_zero, a_one, a_two, a_three]; norm_num
  | 4 => simp [a_one, a_two, a_three, a_four]; norm_num
  | k + 5 =>
    have hrec := a_recurrence (k + 5) (by omega)
    have h1 : k + 5 - 1 = k + 4 := by omega
    have h2 : k + 5 - 2 = k + 3 := by omega
    have h3 : k + 5 - 3 = k + 2 := by omega
    rw [h1, h2, h3] at hrec
    simp [h1, h2, h3]
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a273565.main :=
  ⟨a_closed, a_recurrence, a_gf⟩

end OMA.Proof_oeis_a273565

theorem OMA.solution : type_of% @OMA.S_oeis_a273565.main :=
  OMA.Proof_oeis_a273565.main_proof
