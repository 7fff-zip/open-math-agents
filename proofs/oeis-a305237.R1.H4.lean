import OMAReductions.R_oeis_a305237_R1
import Mathlib

-- Step H4 of reduction oeis-a305237.R1: the equation x^2 + 2 = 3^j.
-- Credit: @7fff-zip

/-!
# `x^2 + 2 = 3^j` only for `j = 1, 3`

Classical. Proof:

1. Descent in `Z[sqrt(-2)]` (`descent`): if `a^2 + 2 b^2 = 3^n` with `n >= 1` and `3` not
   dividing `b`, then `a + b sqrt(-2) = ±(1 ± sqrt(-2))^n`. Since `a = ±b (mod 3)`, one of
   `1 ± sqrt(-2)` divides `a + b sqrt(-2)`; the quotient represents `3^(n-1)` and again has
   second coordinate prime to 3, and a change of sign between two steps would make `3` divide
   `b`, because `Re (1 + sqrt(-2))^(m+1) - Im (1 + sqrt(-2))^(m+1) = -3 Im (1 + sqrt(-2))^m`.
2. With `b = 1` this gives `Im (1 + sqrt(-2))^j = ±1`. The imaginary part has the parity of `j`,
   so `j` is odd, `j = j0 + 4t` with `j0` in `{1, 3}` and `Im (1 + sqrt(-2))^j0 = 1`.
3. 2-adic step (`Q_mult`, `im_shift`): `(1 + sqrt(-2))^4 = 1 + 4(-2 - sqrt(-2))`, and for
   `t = 2^v u` with `u` odd, `(1 + sqrt(-2))^(4t) = 1 + 2^(v+2) g` with `g = (even, odd)`. Hence
   `Im (1 + sqrt(-2))^j = 1 + 2^(v+2) * odd` for `t >= 1`, which is neither `1` nor `-1`.
-/

namespace OMA.P_oeis_a305237_R1_H4

/-- `1 + sqrt(-2)`. -/
def α : ℤ√(-2) := ⟨1, 1⟩

theorem re_mul' (z w : ℤ√(-2)) : (z * w).re = z.re * w.re - 2 * z.im * w.im := by
  simp [Zsqrtd.re_mul]; ring

theorem im_mul' (z w : ℤ√(-2)) : (z * w).im = z.re * w.im + z.im * w.re := by
  simp [Zsqrtd.im_mul]

theorem norm_pow_α (n : ℕ) : (α ^ n).re ^ 2 + 2 * (α ^ n).im ^ 2 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show α ^ (n + 1) = α ^ n * α from pow_succ α n, re_mul', im_mul',
      show α.re = 1 from rfl, show α.im = 1 from rfl, pow_succ 3 n, ← ih]
    ring

theorem re_succ (n : ℕ) : (α ^ (n + 1)).re = (α ^ n).re - 2 * (α ^ n).im := by
  rw [pow_succ, re_mul']; simp [α]

theorem im_succ (n : ℕ) : (α ^ (n + 1)).im = (α ^ n).re + (α ^ n).im := by
  rw [pow_succ, im_mul']; simp [α]

theorem re_sub_im (n : ℕ) : (α ^ (n + 1)).re - (α ^ (n + 1)).im = -3 * (α ^ n).im := by
  rw [re_succ, im_succ]; ring

/-- Descent in `Z[sqrt(-2)]`: a primitive representation of `3^n` comes from `(1 ± sqrt(-2))^n`. -/
theorem descent : ∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, a ^ 2 + 2 * b ^ 2 = 3 ^ n → ¬ (3 : ℤ) ∣ b →
    ∃ e s : ℤ, (e = 1 ∨ e = -1) ∧ (s = 1 ∨ s = -1) ∧ a = e * (α ^ n).re ∧
      b = e * s * (α ^ n).im := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro a b h _
    have ha : a ^ 2 ≤ 3 := by nlinarith [sq_nonneg b]
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have ha' : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (a - 2), sq_nonneg (a + 2)]
    have hb' : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (b - 1), sq_nonneg (b + 1)]
    have hαre : (α ^ 1).re = 1 := by simp [α]
    have hαim : (α ^ 1).im = 1 := by simp [α]
    rw [hαre, hαim]
    obtain ⟨ha1, ha2⟩ := ha'
    obtain ⟨hb1, hb2⟩ := hb'
    interval_cases a <;> interval_cases b <;> simp_all
  | succ n hn ih =>
    intro a b h hb3
    -- choose the sign `s` with `a ≡ s b (mod 3)`
    have hmod : (3 : ℤ) ∣ (a - b) * (a + b) := by
      have h3 : (3 : ℤ) ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
      rw [← h] at h3
      have : (a - b) * (a + b) = a ^ 2 + 2 * b ^ 2 - 3 * b ^ 2 := by ring
      rw [this]; exact dvd_sub h3 (dvd_mul_right 3 _)
    obtain ⟨s, hs, hsd⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (3 : ℤ) ∣ a - s * b := by
      rcases (Int.prime_three.dvd_or_dvd hmod) with hd | hd
      · exact ⟨1, Or.inl rfl, by simpa using hd⟩
      · exact ⟨-1, Or.inr rfl, by simpa using hd⟩
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨k, hk⟩ := hsd
    -- the quotient `(a + b sqrt(-2)) / (1 + s sqrt(-2))`
    set a' : ℤ := k + s * b with ha'
    set b' : ℤ := -s * k with hb'
    have hAa : a = a' - 2 * s * b' := by
      rw [ha', hb']; linear_combination hk - 2 * k * hs2
    have hBb : b = b' + s * a' := by
      rw [ha', hb']; linear_combination (-b) * hs2
    have ha3 : a = 3 * k + s * b := by linarith
    have key : a ^ 2 + 2 * b ^ 2 = 3 * (a' ^ 2 + 2 * b' ^ 2) := by
      rw [ha3, ha', hb']; linear_combination (-(6 * k ^ 2 + 2 * b ^ 2)) * hs2
    have h' : a' ^ 2 + 2 * b' ^ 2 = 3 ^ n := by
      have : (3 : ℤ) * (a' ^ 2 + 2 * b' ^ 2) = 3 * 3 ^ n := by rw [← key, h, pow_succ]; ring
      exact mul_left_cancel₀ (by norm_num) this
    have hb3' : ¬ (3 : ℤ) ∣ b' := by
      intro hd
      have h3n : (3 : ℤ) ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      have h3a2 : (3 : ℤ) ∣ a' ^ 2 := by
        have : a' ^ 2 = 3 ^ n - 2 * b' ^ 2 := by linarith
        rw [this]; exact dvd_sub h3n (Dvd.dvd.mul_left (dvd_pow hd (by norm_num)) 2)
      have h3a : (3 : ℤ) ∣ a' := Int.prime_three.dvd_of_dvd_pow h3a2
      exact hb3 (by rw [hBb]; exact dvd_add hd (Dvd.dvd.mul_left h3a s))
    obtain ⟨e, s', he, hs', hea, heb⟩ := ih a' b' h' hb3'
    by_cases hss : s' = s
    · subst hss
      refine ⟨e, s', he, hs', ?_, ?_⟩
      · rw [hAa, hea, heb, re_succ]; linear_combination (-2 * e * (α ^ n).im) * hs2
      · rw [hBb, hea, heb, im_succ]; ring
    · exfalso
      have hs'' : s' = -s := by
        rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | exact absurd rfl hss | norm_num
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      apply hb3
      rw [hBb, hea, heb, hs'']
      have := re_sub_im m
      exact ⟨e * s * -(α ^ m).im, by linear_combination (e * s) * this⟩

theorem α4 : α ^ 4 = ⟨-7, -4⟩ := by decide

theorem parity (n : ℕ) : Odd (α ^ n).re ∧ ((α ^ n).im % 2 = (n : ℤ) % 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [re_succ]
      obtain ⟨r, hr⟩ := h1
      exact ⟨r - (α ^ n).im, by rw [hr]; ring⟩
    · rw [im_succ]
      obtain ⟨r, hr⟩ := h1
      push_cast
      omega

/-- `z ≡ 1 + 2^k g (mod 2^(k+1))` with `g = (even, odd)`. -/
def Q (k : ℕ) (z : ℤ√(-2)) : Prop :=
  ∃ X Y : ℤ, z.re = 1 + 2 ^ k * X ∧ z.im = 2 ^ k * Y ∧ Even X ∧ Odd Y

/-- `z ≡ 1 (mod 2^k)` with real part `≡ 1 (mod 2^(k+1))`. -/
def Q' (k : ℕ) (z : ℤ√(-2)) : Prop :=
  ∃ X Y : ℤ, z.re = 1 + 2 ^ k * X ∧ z.im = 2 ^ k * Y ∧ Even X

theorem Q_α4 : Q 2 (α ^ 4) := by
  refine ⟨-2, -1, by rw [α4]; norm_num, by rw [α4]; norm_num, ⟨-1, by norm_num⟩,
    ⟨-1, by norm_num⟩⟩

theorem Q'_of_Q {k : ℕ} {z : ℤ√(-2)} (h : Q k z) : Q' k z := by
  obtain ⟨X, Y, h1, h2, h3, -⟩ := h
  exact ⟨X, Y, h1, h2, h3⟩

theorem Q'_one (k : ℕ) : Q' k 1 := ⟨0, 0, by simp, by simp, ⟨0, by simp⟩⟩

theorem Q'_mul {k : ℕ} (hk : 1 ≤ k) {z w : ℤ√(-2)} (hz : Q' k z) (hw : Q' k w) :
    Q' k (z * w) := by
  obtain ⟨X1, Y1, h1, h2, ⟨a, ha⟩⟩ := hz
  obtain ⟨X2, Y2, h3, h4, ⟨b, hb⟩⟩ := hw
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨X1 + X2 + 2 ^ (j + 1) * (X1 * X2 - 2 * Y1 * Y2),
    Y1 + Y2 + 2 ^ (j + 1) * (X1 * Y2 + Y1 * X2), ?_, ?_, ?_⟩
  · rw [re_mul', h1, h2, h3, h4]; ring
  · rw [im_mul', h1, h2, h3, h4]; ring
  · refine ⟨a + b + 2 ^ j * (X1 * X2 - 2 * Y1 * Y2), ?_⟩
    rw [ha, hb, pow_succ]; ring

theorem Q'_pow {k : ℕ} (hk : 1 ≤ k) {z : ℤ√(-2)} (hz : Q' k z) (m : ℕ) : Q' k (z ^ m) := by
  induction m with
  | zero => simpa using Q'_one k
  | succ m ih => rw [pow_succ]; exact Q'_mul hk ih hz

theorem Q_mul_Q' {k : ℕ} (hk : 1 ≤ k) {z w : ℤ√(-2)} (hz : Q k z) (hw : Q' (k + 1) w) :
    Q k (z * w) := by
  obtain ⟨X1, Y1, h1, h2, ⟨a, ha⟩, ⟨c, hc⟩⟩ := hz
  obtain ⟨X2, Y2, h3, h4, ⟨b, hb⟩⟩ := hw
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨X1 + 2 * X2 + 2 ^ (j + 2) * (X1 * X2 - 2 * Y1 * Y2),
    Y1 + 2 * Y2 + 2 ^ (j + 2) * (X1 * Y2 + Y1 * X2), ?_, ?_, ?_, ?_⟩
  · rw [re_mul', h1, h2, h3, h4]; ring
  · rw [im_mul', h1, h2, h3, h4]; ring
  · refine ⟨a + 2 * b + 2 ^ (j + 1) * (X1 * X2 - 2 * Y1 * Y2), ?_⟩
    rw [ha, hb, pow_succ]; ring
  · refine ⟨c + Y2 + 2 ^ (j + 1) * (X1 * Y2 + Y1 * X2), ?_⟩
    rw [hc, pow_succ]; ring

theorem Q_sq {k : ℕ} (hk : 2 ≤ k) {z : ℤ√(-2)} (hz : Q k z) : Q (k + 1) (z ^ 2) := by
  obtain ⟨X, Y, h1, h2, ⟨a, ha⟩, ⟨c, hc⟩⟩ := hz
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨X + 2 ^ (j + 1) * X ^ 2 - 2 ^ (j + 2) * Y ^ 2, Y + 2 ^ (j + 2) * X * Y, ?_, ?_, ?_, ?_⟩
  · rw [pow_two, re_mul', h1, h2]; ring
  · rw [pow_two, im_mul', h1, h2]; ring
  · refine ⟨a + 2 ^ j * X ^ 2 - 2 ^ (j + 1) * Y ^ 2, ?_⟩
    rw [ha]; ring
  · refine ⟨c + 2 ^ (j + 2) * a * Y, ?_⟩
    rw [hc, ha]; ring

theorem Q_odd_pow {k : ℕ} (hk : 2 ≤ k) {z : ℤ√(-2)} (hz : Q k z) (m : ℕ) :
    Q k (z ^ (2 * m + 1)) := by
  rw [pow_succ', pow_mul]
  exact Q_mul_Q' (by omega) hz (Q'_pow (by omega) (Q'_of_Q (Q_sq hk hz)) m)

theorem Q_two_pow (v : ℕ) : Q (v + 2) (α ^ (4 * 2 ^ v)) := by
  induction v with
  | zero => simpa using Q_α4
  | succ v ih =>
    have := Q_sq (by omega) ih
    rw [← pow_mul] at this
    rw [show 4 * 2 ^ (v + 1) = 4 * 2 ^ v * 2 by ring]
    exact this

theorem Q_mult (t : ℕ) (ht : 1 ≤ t) : ∃ k, 2 ≤ k ∧ Q k (α ^ (4 * t)) := by
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t ≠ 0)
  obtain ⟨m, rfl⟩ := hu
  refine ⟨v + 2, by omega, ?_⟩
  have := Q_odd_pow (by omega) (Q_two_pow v) m
  rw [← pow_mul] at this
  rw [show 4 * (2 ^ v * (2 * m + 1)) = 4 * 2 ^ v * (2 * m + 1) by ring]
  exact this

theorem im_shift (j0 t : ℕ) (ht : 1 ≤ t) (hj0 : Odd (α ^ j0).re) :
    ∃ k W, 2 ≤ k ∧ Odd W ∧ (α ^ (j0 + 4 * t)).im = (α ^ j0).im + 2 ^ k * W := by
  obtain ⟨k, hk, X, Y, h1, h2, ⟨a, ha⟩, hY⟩ := Q_mult t ht
  refine ⟨k, (α ^ j0).re * Y + (α ^ j0).im * X, hk, ?_, ?_⟩
  · rw [ha]
    have : Odd ((α ^ j0).re * Y) := hj0.mul hY
    obtain ⟨r, hr⟩ := this
    exact ⟨r + (α ^ j0).im * a, by rw [hr]; ring⟩
  · rw [pow_add, im_mul', h1, h2]; ring

theorem nagell (x j : ℕ) (h : x ^ 2 + 2 = 3 ^ j) : j ≤ 3 := by
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at h
    · exact h0
  have hz : (x : ℤ) ^ 2 + 2 * 1 ^ 2 = 3 ^ j := by exact_mod_cast (by simpa using h)
  obtain ⟨e, s, he, hs, -, hb⟩ := descent j hj (x : ℤ) 1 hz (by norm_num)
  have hB : (α ^ j).im = 1 ∨ (α ^ j).im = -1 := by
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
  have hjodd : j % 2 = 1 := by
    have := (parity j).2
    rcases hB with hB | hB <;> rw [hB] at this <;> omega
  by_contra hj3
  have hj4 : 4 < j := by omega
  -- j = j0 + 4 t with j0 ∈ {1, 3} and t ≥ 1
  obtain ⟨j0, t, hj0, ht, rfl⟩ : ∃ j0 t, (j0 = 1 ∨ j0 = 3) ∧ 1 ≤ t ∧ j = j0 + 4 * t :=
    ⟨j % 4, j / 4, by omega, by omega, by omega⟩
  obtain ⟨k, W, hk, ⟨w, hw⟩, hshift⟩ := im_shift j0 t ht (parity j0).1
  have him0 : (α ^ j0).im = 1 := by
    rcases hj0 with rfl | rfl
    · simp [α]
    · rw [im_succ, re_succ, im_succ, re_succ, im_succ]; simp [α]
  rw [him0] at hshift
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  rw [pow_add (2 : ℤ) i 2] at hshift
  rcases hB with hB | hB <;> rw [hB, hw] at hshift
  · have : (2 : ℤ) ^ i * 4 * (2 * w + 1) = 0 := by linarith
    have h2i : (0 : ℤ) < 2 ^ i := by positivity
    rcases mul_eq_zero.mp this with h0 | h0
    · nlinarith
    · omega
  · have : (2 : ℤ) ^ i * 4 * (2 * w + 1) = -2 := by linarith
    have h4 : (4 : ℤ) ∣ -2 := ⟨2 ^ i * (2 * w + 1), by linarith⟩
    omega

end OMA.P_oeis_a305237_R1_H4

theorem OMA.solution : OMA.R_oeis_a305237_R1.H4 :=
  fun x j h => OMA.P_oeis_a305237_R1_H4.nagell x j h
