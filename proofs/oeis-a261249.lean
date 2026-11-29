import OMAStatements.S_oeis_a261249
import Mathlib

namespace OMA.A261249Proof

open OMA.S_oeis_a261249

lemma y0_mem (r : ℕ) (hr : 2 ≤ r) (hns : ¬ IsSquare r) :
    0 < y0 r ∧ ∃ x : ℕ, x ^ 2 = r * y0 r ^ 2 + 1 := by
  have hns' : ¬ IsSquare (r : ℤ) := fun h => hns (Int.isSquare_natCast_iff.mp h)
  obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (d := (r : ℤ)) (by omega) hns'
  have hne : ({y : ℕ | 0 < y ∧ ∃ x : ℕ, x ^ 2 = r * y ^ 2 + 1} : Set ℕ).Nonempty := by
    refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, x.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith
  exact Nat.sInf_mem hne

/-- Parity of the powers of a solution with odd `y`. -/
lemma pow_parity {d : ℤ} (a : Pell.Solution₁ d) (hy : ((a.y : ℤ) : ZMod 2) = 1) :
    ∀ n : ℕ, (((a ^ n).x : ℤ) : ZMod 2) = 1 + (d : ZMod 2) * n ∧
      (((a ^ n).y : ℤ) : ZMod 2) = n := by
  have hx : ((a.x : ℤ) : ZMod 2) = 1 + (d : ZMod 2) := by
    have h := congrArg (Int.cast : ℤ → ZMod 2) a.prop_x
    push_cast at h
    rw [hy] at h
    generalize ((a.x : ℤ) : ZMod 2) = X at h ⊢
    generalize ((d : ℤ) : ZMod 2) = D at h ⊢
    revert X D
    decide
  intro n
  induction n with
  | zero => simp [Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    push_cast
    rw [ih.1, ih.2, hx, hy]
    generalize ((d : ℤ) : ZMod 2) = D
    generalize ((n : ℕ) : ZMod 2) = N
    revert D N
    decide

theorem main' (r : ℕ) (hr : 2 ≤ r) (hns : ¬ IsSquare r) :
    Even (y0 r) ↔ IsRectangular r := by
  obtain ⟨hy0pos, x0, hx0⟩ := y0_mem r hr hns
  have hmin : ∀ y x : ℕ, 0 < y → x ^ 2 = r * y ^ 2 + 1 → y0 r ≤ y :=
    fun y x hy hx => Nat.sInf_le ⟨hy, x, hx⟩
  generalize y0 r = y at hy0pos hx0 hmin ⊢
  constructor
  · rintro ⟨m, hm⟩
    have e : x0 ^ 2 = 4 * (r * m ^ 2) + 1 := by rw [hx0, hm]; ring
    have hm1 : 1 ≤ m := by omega
    have hrm : 2 ≤ r * m ^ 2 := by nlinarith
    obtain ⟨k, hk⟩ : ∃ k, x0 = 2 * k + 1 := by
      rcases Nat.even_or_odd' x0 with ⟨k, rfl | rfl⟩
      · have : 4 * k ^ 2 = 4 * (r * m ^ 2) + 1 := by rw [← e]; ring
        omega
      · exact ⟨k, rfl⟩
    subst hk
    have ekk : (k + 1) * k = r * m ^ 2 := by
      have : 4 * ((k + 1) * k) = 4 * (r * m ^ 2) := by nlinarith
      omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    set g := Nat.gcd (k + 1) r with hgdef
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have cop : Nat.Coprime ((k + 1) / g) (r / g) := Nat.coprime_div_gcd_div_gcd hg
    set u := (k + 1) / g with hu
    set h := r / g with hh
    have hu' : k + 1 = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hr' : r = g * h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · rw [h0] at hr'; omega
      · exact h0
    have e2 : u * k = h * m ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [← mul_assoc, ← hu', ← mul_assoc, ← hr', ekk]
    have hdv : h ∣ k := cop.symm.dvd_of_dvd_mul_left ⟨m ^ 2, by rw [← e2]⟩
    obtain ⟨v, hv⟩ := hdv
    have e3 : u * v = m ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← e2, hv]; ring
    have cuv : Nat.Coprime u v := by
      have c0 : Nat.Coprime (k + 1) k := by simp
      exact (c0.coprime_dvd_left ⟨g, by rw [hu']; ring⟩).coprime_dvd_right ⟨h, by rw [hv]; ring⟩
    have hunit : IsUnit (gcd u v) := by
      rw [Nat.isUnit_iff]; exact cuv
    obtain ⟨S, hS⟩ := exists_eq_pow_of_mul_eq_pow hunit e3
    obtain ⟨R, hR⟩ := exists_eq_pow_of_mul_eq_pow (a := v) (b := u) (c := m) (k := 2)
      (by rw [gcd_comm]; exact hunit)
      (by rw [mul_comm]; exact e3)
    have hmSR : m = S * R := by
      have : m ^ 2 = (S * R) ^ 2 := by rw [← e3, hS, hR]; ring
      exact Nat.pow_left_injective (by norm_num) this
    have hg2 : 2 ≤ g := by
      by_contra hlt
      have hg1 : g = 1 := by omega
      rw [hg1, one_mul] at hr' hu'
      have hR0 : 0 < R := by
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · rw [h0] at hR; rw [hR] at hv; simp at hv; omega
        · exact h0
      have hSR2 : S ^ 2 = r * R ^ 2 + 1 := by
        rw [← hS, ← hR, hr', ← hv]; omega
      have := hmin R S hR0 hSR2
      have hS1 : 1 ≤ S := by
        rcases Nat.eq_zero_or_pos S with h0 | h0
        · rw [h0] at hmSR; omega
        · exact h0
      nlinarith
    refine ⟨h, g, hpos, hg2, hr'.symm, (S : ℤ), (R : ℤ), ?_⟩
    have : (g : ℤ) * S ^ 2 = (h : ℤ) * R ^ 2 + 1 := by
      have h1 : (k : ℤ) + 1 = g * S ^ 2 := by exact_mod_cast (show k + 1 = g * S ^ 2 by rw [hu', hS])
      have h2 : (k : ℤ) = h * R ^ 2 := by exact_mod_cast (show k = h * R ^ 2 by rw [hv, hR])
      linarith
    linarith
  · rintro ⟨B, C, hB, hC, hCB, S, R, hSR⟩
    by_contra hev
    have hodd : Odd y := Nat.not_even_iff_odd.mp hev
    have hns' : ¬ IsSquare (r : ℤ) := fun h => hns (Int.isSquare_natCast_iff.mp h)
    obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (d := (r : ℤ)) (by omega) hns'
    have hx1 : (1 : ℤ) < x0 := by
      have : 1 < x0 := by nlinarith
      exact_mod_cast this
    have hprop : (x0 : ℤ) ^ 2 - r * (y : ℤ) ^ 2 = 1 := by
      have : ((x0 ^ 2 : ℕ) : ℤ) = ((r * y ^ 2 + 1 : ℕ) : ℤ) := by rw [hx0]
      push_cast at this; linarith
    have hle1 : a₁.y ≤ y := by
      have := ha₁.y_le_y (a := Pell.Solution₁.mk (x0 : ℤ) (y : ℤ) hprop) (by simpa using hx1)
        (by simpa using hy0pos)
      simpa using this
    have hle2 : y ≤ a₁.y.natAbs := by
      apply hmin _ a₁.x.natAbs (Int.natAbs_pos.mpr ha₁.2.1.ne')
      zify
      rw [sq_abs, sq_abs]
      linarith [a₁.prop]
    have hya : a₁.y = y := by
      have : (a₁.y.natAbs : ℤ) = a₁.y := Int.natAbs_of_nonneg ha₁.2.1.le
      omega
    have hy1 : ((a₁.y : ℤ) : ZMod 2) = 1 := by
      obtain ⟨l, hl⟩ := hodd
      rw [hya, hl]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      ring
    have hrCB : (r : ℤ) = C * B := by exact_mod_cast hCB.symm
    have hη : (C * S ^ 2 + B * R ^ 2 : ℤ) ^ 2 - r * (2 * |S| * |R|) ^ 2 = 1 := by
      have : (2 * |S| * |R|) ^ 2 = 4 * S ^ 2 * R ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      rw [this, hrCB]
      linear_combination ((C : ℤ) * S ^ 2 - B * R ^ 2 + 1) * hSR
    set η := Pell.Solution₁.mk _ _ hη with hηdef
    have hηx : 0 < η.x := by
      rw [hηdef, Pell.Solution₁.x_mk]
      nlinarith [sq_nonneg R, sq_nonneg S]
    have hηy : 0 ≤ η.y := by
      rw [hηdef, Pell.Solution₁.y_mk]; positivity
    obtain ⟨n, hn⟩ := ha₁.eq_pow_of_nonneg hηx hηy
    have hpar := (pow_parity a₁ hy1 n).2
    rw [← hn, hηdef, Pell.Solution₁.y_mk] at hpar
    push_cast at hpar
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul] at hpar
    have h2n : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hpar.symm
    obtain ⟨j, rfl⟩ := h2n
    set b := a₁ ^ j with hb
    have hηb : η = b * b := by rw [hn, pow_mul', sq]
    have hx := congrArg Pell.Solution₁.x hηb
    rw [hηdef, Pell.Solution₁.x_mk, Pell.Solution₁.x_mul] at hx
    have hbp := b.prop
    have key : (C : ℤ) * (S ^ 2 - B * b.y ^ 2) = 1 := by
      generalize b.x = X at hx hbp
      generalize b.y = Y at hx hbp ⊢
      rw [hrCB] at hx hbp
      have h2 : 2 * ((C : ℤ) * (S ^ 2 - B * Y ^ 2)) = 2 := by linear_combination hx + hSR + hbp
      linarith
    have hC1 : (C : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) ⟨_, key.symm⟩
    omega

end OMA.A261249Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261249.main :=
  fun r hr hns => OMA.A261249Proof.main' r hr hns
