import OMAStatements.S_oeis_a127824
import Mathlib

-- Problem: A127824: the second highest cluster of row n of the Collatz total stopping time triangle.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write `n = 2D + 1 + p` with `p ≤ 1`. By induction along the trajectory, every `m` with total
stopping time `n` is `2^n`, or has exactly one odd step (`3m + 2^a = 2^a 4^f`, `a + 1 + 2f = n`,
`f ≥ 2`), or satisfies `36 m ≤ 2^n` (two or more odd steps). The one-odd-step elements are
`el i = 2^(p+2i) (4^(D-i) - 1)/3`, `i ≤ D - 2`, with `3 el i + 2^p 4^i = 2^p 4^D`; they are all in
row `n` and strictly decrease in `i`. The claimed `x` is `el (r-1)`, and the elements of row `n`
above it are `2^n` and `el i` for `i < r - 1`: `r` elements. -/

namespace A127824Aux

open OMA.S_oeis_a127824

theorem coll_even (x : ℕ) : collatz (2 * x) = x := by
  unfold collatz
  simp

theorem halve (i w : ℕ) : collatz^[i] (2 ^ i * w) = w := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, show 2 ^ (i + 1) * w = 2 * (2 ^ i * w) by ring, coll_even, ih]

theorem step {n m : ℕ} (h : InRow (n + 1) m) : m ≠ 1 ∧ InRow n (collatz m) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hm => h3 0 (by omega) hm, ?_, ?_, ?_⟩
  · unfold collatz
    split_ifs <;> omega
  · rwa [Function.iterate_succ_apply] at h2
  · intro j hj
    have := h3 (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem odd_pow_mod (f : ℕ) : (2 : ℕ) ^ (2 * f + 1) % 3 = 2 := by
  induction f with
  | zero => norm_num
  | succ f ih =>
    rw [show 2 * (f + 1) + 1 = (2 * f + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

theorem four_pow (f : ℕ) : (4 : ℕ) ^ f = 2 ^ (2 * f) := by
  rw [pow_mul]
  norm_num

theorem classify (n : ℕ) : ∀ m, InRow n m → m = 2 ^ n ∨
    (∃ a f, 2 ≤ f ∧ a + 1 + 2 * f = n ∧ 3 * m + 2 ^ a = 2 ^ a * 4 ^ f) ∨ 36 * m ≤ 2 ^ n := by
  induction n with
  | zero =>
    intro m h
    left
    have := h.2.1
    simpa using this
  | succ n ih =>
    intro m h
    obtain ⟨hm1, hc⟩ := step h
    have hm0 : 1 ≤ m := h.1
    rcases Nat.even_or_odd m with ⟨c, hc'⟩ | ⟨c, hc'⟩
    · have hcol : collatz m = c := by rw [hc', ← two_mul, coll_even]
      rw [hcol] at hc
      rcases ih c hc with h1 | ⟨a, f, hf, ha, h3⟩ | h1
      · left
        rw [hc', h1, pow_succ]
        ring
      · right; left
        refine ⟨a + 1, f, hf, by omega, ?_⟩
        rw [hc', pow_succ]
        calc 3 * (c + c) + 2 ^ a * 2 = 2 * (3 * c + 2 ^ a) := by ring
          _ = 2 * (2 ^ a * 4 ^ f) := by rw [h3]
          _ = 2 ^ a * 2 * 4 ^ f := by ring
      · right; right
        rw [hc', pow_succ]
        omega
    · have hcol : collatz m = 3 * m + 1 := by
        unfold collatz
        rw [if_neg (by omega)]
      rw [hcol] at hc
      rcases ih (3 * m + 1) hc with h1 | ⟨a, f, hf, ha, h3⟩ | h1
      · right; left
        have hm3 : 3 ≤ m := by omega
        rcases Nat.even_or_odd n with ⟨f, hf⟩ | ⟨f, hf⟩
        · have hn : n = 2 * f := by omega
          refine ⟨0, f, ?_, by omega, ?_⟩
          · by_contra hlt
            have h2 : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · rw [pow_zero, one_mul, four_pow, ← hn]
            omega
        · exfalso
          have hn : n = 2 * f + 1 := by omega
          have := odd_pow_mod f
          rw [← hn] at this
          omega
      · right; right
        have hpow : 2 ^ (n + 1) = 4 * (2 ^ a * 4 ^ f) := by
          rw [← ha, four_pow]
          ring
        rw [hpow]
        have hle : 3 * (3 * m + 1) ≤ 2 ^ a * 4 ^ f := by
          rw [← h3]
          exact Nat.le_add_right _ _
        calc 36 * m ≤ 4 * (3 * (3 * m + 1)) := by omega
          _ ≤ 4 * (2 ^ a * 4 ^ f) := Nat.mul_le_mul_left 4 hle
      · right; right
        rw [pow_succ]
        omega

theorem inrow_pow (n : ℕ) : InRow n (2 ^ n) := by
  refine ⟨Nat.one_le_two_pow, by simpa using halve n 1, ?_⟩
  intro j hj
  have e : collatz^[j] (2 ^ n) = 2 ^ (n - j) := by
    have := halve j (2 ^ (n - j))
    rwa [← pow_add, Nat.add_sub_of_le hj.le] at this
  rw [e]
  have : 2 ^ 1 ≤ 2 ^ (n - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem inrow_odd (a f : ℕ) (hf : 2 ≤ f) (y : ℕ) (hy : 3 * y + 1 = 4 ^ f) :
    InRow (a + 1 + 2 * f) (2 ^ a * y) := by
  have h4 : 4 ^ 2 ≤ 4 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hy5 : 5 ≤ y := by omega
  have h2d : 2 ∣ 4 ^ f := dvd_pow (by norm_num : (2 : ℕ) ∣ 4) (by omega : f ≠ 0)
  have hcy : collatz y = 2 ^ (2 * f) := by
    unfold collatz
    rw [if_neg (by omega), ← four_pow]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_pos (by positivity) (by omega)
  · rw [show a + 1 + 2 * f = 2 * f + (1 + a) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, halve, Function.iterate_one, hcy]
    simpa using halve (2 * f) 1
  · intro j hj
    rcases le_or_gt j a with hja | hja
    · have e : collatz^[j] (2 ^ a * y) = 2 ^ (a - j) * y := by
        have := halve j (2 ^ (a - j) * y)
        rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hja] at this
      rw [e]
      have := Nat.mul_le_mul (Nat.one_le_two_pow : 1 ≤ 2 ^ (a - j)) hy5
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + (1 + a) := ⟨j - (1 + a), by omega⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, halve, Function.iterate_one, hcy]
      have e : collatz^[i] (2 ^ (2 * f)) = 2 ^ (2 * f - i) := by
        have := halve i (2 ^ (2 * f - i))
        rwa [← pow_add, Nat.add_sub_of_le (by omega)] at this
      rw [e]
      have : 2 ^ 1 ≤ 2 ^ (2 * f - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem three_q (k : ℕ) : 3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k := by
  have : ∃ q, 3 * q + 1 = 4 ^ k := by
    induction k with
    | zero => exact ⟨0, by norm_num⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨4 * q + 1, by rw [pow_succ, ← hq]; ring⟩
  obtain ⟨q, hq⟩ := this
  rw [← hq]
  omega

/-- The one-odd-step elements of row `2D + 1 + p`. -/
def el (p D i : ℕ) : ℕ := 2 ^ (p + 2 * i) * ((4 ^ (D - i) - 1) / 3)

theorem el_key (p D i : ℕ) (hi : i ≤ D) : 3 * el p D i + 2 ^ p * 4 ^ i = 2 ^ p * 4 ^ D := by
  unfold el
  have h := three_q (D - i)
  have e1 : (2 : ℕ) ^ (p + 2 * i) = 2 ^ p * 4 ^ i := by
    rw [pow_add, four_pow]
  have e2 : (4 : ℕ) ^ i * 4 ^ (D - i) = 4 ^ D := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [e1]
  calc 3 * (2 ^ p * 4 ^ i * ((4 ^ (D - i) - 1) / 3)) + 2 ^ p * 4 ^ i
      = 2 ^ p * (4 ^ i * (3 * ((4 ^ (D - i) - 1) / 3) + 1)) := by ring
    _ = 2 ^ p * 4 ^ D := by rw [h, e2]

theorem el_row (p D i : ℕ) (hi : i + 2 ≤ D) : InRow (2 * D + 1 + p) (el p D i) := by
  have := inrow_odd (p + 2 * i) (D - i) (by omega) _ (three_q (D - i))
  rwa [show p + 2 * i + 1 + 2 * (D - i) = 2 * D + 1 + p by omega] at this

theorem p4lt {i j : ℕ} (h : i < j) : 4 ^ i < 4 ^ j := by
  have h1 := Nat.pow_le_pow_right (by norm_num : 4 > 0) (show i + 1 ≤ j from h)
  rw [pow_succ] at h1
  have : 0 < 4 ^ i := by positivity
  omega

end A127824Aux

open A127824Aux OMA.S_oeis_a127824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a127824.main := by
  intro n r hr hrn
  obtain ⟨D, p, hp, rfl⟩ : ∃ D p, p ≤ 1 ∧ n = 2 * D + 1 + p :=
    ⟨(n - 1) / 2, (n - 1) % 2, by omega, by omega⟩
  have hrD : r + 1 ≤ D := by omega
  have hP : 0 < 2 ^ p := by positivity
  have hkey := el_key p D (r - 1) (by omega)
  -- the bound 36 x > 2^n
  have hn2 : 2 ^ (2 * D + 1 + p) = 2 * (2 ^ p * 4 ^ D) := by
    rw [four_pow]
    ring
  refine ⟨el p D (r - 1), ?_, el_row p D (r - 1) (by omega), ?_⟩
  · -- the closed form
    obtain ⟨y, hy⟩ : ∃ y, y = (4 ^ (D - (r - 1)) - 1) / 3 := ⟨_, rfl⟩
    have hq := three_q (D - (r - 1))
    rw [← hy] at hq
    have hz : (3 : ℤ) * (y : ℤ) + 1 = 4 ^ (D - (r - 1)) := by exact_mod_cast hq
    have hel : el p D (r - 1) = 2 ^ (p + 2 * (r - 1)) * y := by
      unfold el
      rw [← hy]
    have ht : t (2 * D + 1 + p - 2 * r + 2) = 2 ^ p * (y : ℤ) := by
      unfold t
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · rw [show 2 * D + 1 + 0 - 2 * r + 2 = 2 * (D - (r - 1)) + 1 by omega]
        have e1 : (2 : ℤ) ^ (2 * (D - (r - 1)) + 1) = 2 * 4 ^ (D - (r - 1)) := by
          rw [pow_succ, pow_mul, mul_comm]; norm_num
        have e2 : ((-1) : ℤ) ^ (2 * (D - (r - 1)) + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [e1, e2, ← hz]
        ring
      · rw [show 2 * D + 1 + 1 - 2 * r + 2 = 2 * (D - (r - 1)) + 2 by omega]
        have e1 : (2 : ℤ) ^ (2 * (D - (r - 1)) + 2) = 4 * 4 ^ (D - (r - 1)) := by
          rw [pow_add, pow_mul, mul_comm]; norm_num
        have e2 : ((-1) : ℤ) ^ (2 * (D - (r - 1)) + 2) = 1 := by
          rw [pow_add, pow_mul]; norm_num
        rw [e1, e2, ← hz]
        ring
    rw [ht, hel]
    push_cast
    rw [pow_add, pow_mul]
    norm_num
    ring
  · have hB : 0 < 2 ^ p * 4 ^ D := by positivity
    set x := el p D (r - 1) with hx
    have hset : {m : ℕ | InRow (2 * D + 1 + p) m ∧ x < m} =
        ↑(insert (2 ^ (2 * D + 1 + p)) ((Finset.range (r - 1)).image (el p D))) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨hrow, hxm⟩
        rcases classify _ m hrow with h1 | ⟨a, f, hf, ha, h3⟩ | h1
        · exact Or.inl h1
        · right
          have hfD : f ≤ D := by omega
          have ha' : a = p + 2 * (D - f) := by omega
          have hk2 := el_key p D (D - f) (by omega)
          have e2 : (2 : ℕ) ^ a = 2 ^ p * 4 ^ (D - f) := by
            rw [ha', pow_add, four_pow]
          have e1 : (2 : ℕ) ^ a * 4 ^ f = 2 ^ p * 4 ^ D := by
            rw [e2, mul_assoc, ← pow_add, Nat.sub_add_cancel hfD]
          refine ⟨D - f, ?_, ?_⟩
          · by_contra hge
            push Not at hge
            have h5 := Nat.pow_le_pow_right (by norm_num : 4 > 0) hge
            have h6 := Nat.mul_le_mul_left (2 ^ p) h5
            omega
          · omega
        · exfalso
          have hle : 4 ^ (r - 1) ≤ 4 ^ (D - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hle2 := Nat.mul_le_mul_left (2 ^ p) hle
          have h16 : 2 ^ p * 4 ^ D = 16 * (2 ^ p * 4 ^ (D - 2)) := by
            have e : (4 : ℕ) ^ D = 4 ^ (D - 2) * 4 ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ D)]
            rw [e]
            ring
          have hQ : 0 < 2 ^ p * 4 ^ (D - 2) := by positivity
          omega
      · rintro (h1 | ⟨i, hi, rfl⟩)
        · subst h1
          refine ⟨inrow_pow _, ?_⟩
          omega
        · refine ⟨el_row p D i (by omega), ?_⟩
          have hk2 := el_key p D i (by omega)
          have h7 := Nat.mul_lt_mul_of_pos_left (p4lt (show i < r - 1 from hi)) hP
          omega
    have hinj : Set.InjOn (el p D) ↑(Finset.range (r - 1)) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have k1 := el_key p D i (by omega)
      have k2 := el_key p D j (by omega)
      have hij' : el p D i = el p D j := hij
      rcases lt_trichotomy i j with h | h | h
      · have := Nat.mul_lt_mul_of_pos_left (p4lt h) hP
        omega
      · exact h
      · have := Nat.mul_lt_mul_of_pos_left (p4lt h) hP
        omega
    have hnot : 2 ^ (2 * D + 1 + p) ∉ (Finset.range (r - 1)).image (el p D) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi heq
      have k1 := el_key p D i (by omega)
      omega
    rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
