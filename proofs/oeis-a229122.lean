import OMAStatements.S_oeis_a229122
import Mathlib

/-!
Unboundedness, by a backward chain. Every odd `y` with `3 ∤ y` has predecessors
`x_i = g^i(x_0)` with `g(x) = 4x + 1` and `3 x_0 + 1 = 2^e y`: always `3 x_i + 1 = 2^(e+2i) y`, so
`f(x_i) = y`; appending `01` in binary raises the digit sum by one, and `x_{i+1} ≡ x_i + 1 (mod 3)`.
Among `i < 6` one `x_i` is evil with `3 ∤ x_i`. Starting from the odious number `1`, this gives
odd `m` with `f^K(m) = 1` and `f^j(m)` evil for all `j < K`, for every `K`.
-/

namespace OMA.A229122Proof

open OMA.S_oeis_a229122

/-- Appending the binary digits `01`. -/
def g (x : ℕ) : ℕ := 4 * x + 1

theorem dsum_g (x : ℕ) : (Nat.digits 2 (4 * x + 1)).sum = (Nat.digits 2 x).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega), show (4 * x + 1) % 2 = 1 by omega,
    show (4 * x + 1) / 2 = 2 * x by omega]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega), show 2 * x % 2 = 0 by omega,
      show 2 * x / 2 = x by omega]
    simp only [List.sum_cons]
    omega

theorem oddPart_two_pow_mul (e y : ℕ) (hy : Odd y) : oddPart (2 ^ e * y) = y := by
  unfold oddPart
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero) hy
  have hnd : ¬ 2 ∣ y := by
    rw [Nat.two_dvd_ne_zero]
    exact Nat.odd_iff.mp hy
  have hfac : (2 ^ e * y).factorization 2 = e := by
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hy0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hfac, Nat.mul_div_cancel_left _ (pow_pos two_pos e)]

theorem f_of (x e y : ℕ) (hy : Odd y) (h : 3 * x + 1 = 2 ^ e * y) : f x = y := by
  unfold f
  rw [h]
  exact oddPart_two_pow_mul e y hy

theorem pred (y : ℕ) (hy : Odd y) (h3 : y % 3 ≠ 0) :
    ∃ x, Odd x ∧ x % 3 ≠ 0 ∧ ¬ Odd (Nat.digits 2 x).sum ∧ f x = y := by
  obtain ⟨x0, e0, he0, hx0⟩ : ∃ x0 e0, 1 ≤ e0 ∧ 3 * x0 + 1 = 2 ^ e0 * y := by
    rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with h | h
    · refine ⟨(4 * y - 1) / 3, 2, by norm_num, ?_⟩
      norm_num
      omega
    · refine ⟨(2 * y - 1) / 3, 1, le_refl _, ?_⟩
      norm_num
      omega
  have key : ∀ i : ℕ, 3 * (g^[i] x0) + 1 = 2 ^ (e0 + 2 * i) * y ∧
      (Nat.digits 2 (g^[i] x0)).sum = (Nat.digits 2 x0).sum + i ∧
      g^[i] x0 % 3 = (x0 + i) % 3 := by
    intro i
    induction i with
    | zero => simpa using hx0
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3'⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [g]
        rw [show e0 + 2 * (i + 1) = (e0 + 2 * i) + 2 by ring, pow_add]
        zify at h1 ⊢
        linear_combination 4 * h1
      · simp only [g]
        rw [dsum_g, h2]
        ring
      · simp only [g]
        omega
  have hpick : ∃ i, ¬ Odd ((Nat.digits 2 x0).sum + i) ∧ (x0 + i) % 3 ≠ 0 := by
    have hs : (Nat.digits 2 x0).sum % 2 = 0 ∨ (Nat.digits 2 x0).sum % 2 = 1 := by omega
    have hr : x0 % 3 = 0 ∨ x0 % 3 = 1 ∨ x0 % 3 = 2 := by omega
    rcases hs with hs | hs <;> rcases hr with hr | hr | hr
    · exact ⟨2, by rw [Nat.odd_iff]; omega, by omega⟩
    · exact ⟨0, by rw [Nat.odd_iff]; omega, by omega⟩
    · exact ⟨0, by rw [Nat.odd_iff]; omega, by omega⟩
    · exact ⟨1, by rw [Nat.odd_iff]; omega, by omega⟩
    · exact ⟨1, by rw [Nat.odd_iff]; omega, by omega⟩
    · exact ⟨3, by rw [Nat.odd_iff]; omega, by omega⟩
  obtain ⟨i, hi1, hi2⟩ := hpick
  obtain ⟨k1, k2, k3⟩ := key i
  refine ⟨g^[i] x0, ?_, ?_, ?_, f_of _ _ _ hy k1⟩
  · have h2 : 2 ∣ 2 ^ (e0 + 2 * i) * y :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y
    rw [← k1] at h2
    rw [Nat.odd_iff]
    omega
  · rw [k3]; exact hi2
  · rw [k2]; exact hi1

theorem chain (K : ℕ) : ∃ m, Odd m ∧ m % 3 ≠ 0 ∧ f^[K] m = 1 ∧
    ∀ j < K, ¬ Odd (Nat.digits 2 (f^[j] m)).sum := by
  induction K with
  | zero => exact ⟨1, odd_one, by norm_num, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨m, hmo, hm3, hmK, hmj⟩ := ih
    obtain ⟨x, hxo, hx3, hxe, hfx⟩ := pred m hmo hm3
    refine ⟨x, hxo, hx3, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hfx, hmK]
    · intro j hj
      rcases j with _ | j
      · simpa using hxe
      · rw [Function.iterate_succ_apply, hfx]
        exact hmj j (by omega)

end OMA.A229122Proof

open OMA.S_oeis_a229122 OMA.A229122Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a229122.main := by
  intro M
  obtain ⟨m, hmo, -, hmK, hmj⟩ := chain (M + 1)
  obtain ⟨t, rfl⟩ := hmo
  refine ⟨t + 1, M + 1, by omega, by omega, ?_, ?_⟩
  · rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, hmK]
    show Odd (Nat.digits 2 1).sum
    rw [Nat.digits_def' (by norm_num) (by norm_num)]
    norm_num
  · intro j _ hj2
    rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
    exact hmj j hj2
