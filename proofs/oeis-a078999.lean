import OMAStatements.S_oeis_a078999

namespace OMA.S_oeis_a078999




/-! ### Binomial ratios -/

/-- C(m, k) (m + 1) = C(m + 1, k) (m + 1 - k), for every k. -/
lemma cm (m k : ℕ) : (m.choose k : ℚ) * (m + 1 : ℚ) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.choose_eq_zero_of_lt h]
    simp
  · have e : (m.choose k : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m k
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination e

/-- One step of C(4k, k): C(4(k+1), k+1) = C(4k, k) 4(4k+1)(4k+2)(4k+3) / ((3k+1)(3k+2)(3k+3)). -/
lemma c4e {k k' : ℕ} (h : k' = k + 1) : ((4 * k').choose k' : ℚ) =
    ((4 * k).choose k : ℚ) * (4 * (4 * (k : ℚ) + 1) * (4 * k + 2) * (4 * k + 3)) /
      ((3 * (k : ℚ) + 1) * (3 * k + 2) * (3 * k + 3)) := by
  subst h
  have b1 : ((4 * k + 1).choose k : ℚ) = ((4 * k).choose k : ℚ) * (4 * (k : ℚ) + 1) / (3 * (k : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    have e := cm (4 * k) k
    push_cast at e
    linear_combination -e
  have b2 : ((4 * k + 2).choose k : ℚ) = ((4 * k + 1).choose k : ℚ) * (4 * (k : ℚ) + 2) / (3 * (k : ℚ) + 2) := by
    rw [eq_div_iff (by positivity)]
    have e := cm (4 * k + 1) k
    rw [show 4 * k + 1 + 1 = 4 * k + 2 from rfl] at e
    push_cast at e
    linear_combination -e
  have b3 : ((4 * k + 3).choose k : ℚ) = ((4 * k + 2).choose k : ℚ) * (4 * (k : ℚ) + 3) / (3 * (k : ℚ) + 3) := by
    rw [eq_div_iff (by positivity)]
    have e := cm (4 * k + 2) k
    rw [show 4 * k + 2 + 1 = 4 * k + 3 from rfl] at e
    push_cast at e
    linear_combination -e
  have b4 : ((4 * (k + 1)).choose (k + 1) : ℚ) = 4 * ((4 * k + 3).choose k : ℚ) := by
    have e : (((4 * k + 3 + 1 : ℕ) : ℚ)) * ((4 * k + 3).choose k : ℚ) =
        ((4 * k + 3 + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (4 * k + 3) k
    rw [show 4 * k + 3 + 1 = 4 * (k + 1) by ring] at e
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at e hk
    apply mul_right_cancel₀ hk
    linear_combination -e
  rw [b4, b3, b2, b1]
  field_simp

/-- The numbers of quaternary trees: H(m+1) (3m+2)(3m+3)(3m+4) = 4(4m+1)(4m+2)(4m+3) H(m). -/
lemma HR (m : ℕ) : A002293 (m + 1) * ((3 * (m : ℚ) + 2) * (3 * m + 3) * (3 * m + 4)) =
    4 * (4 * (m : ℚ) + 1) * (4 * m + 2) * (4 * m + 3) * A002293 m := by
  rw [A002293, A002293, c4e (show m + 1 = m + 1 from rfl)]
  push_cast
  field_simp
  ring

/-! ### The sum of A078995 -/

/-- Its summand. -/
def w (m k : ℕ) : ℚ := ((4 * k).choose k : ℚ) * ((4 * (m - k)).choose (m - k) : ℚ)

lemma V_eq (m : ℕ) : (A078995 m : ℚ) = ∑ k ∈ Finset.range (m + 1), w m k := by
  simp only [A078995, w, Nat.cast_sum, Nat.cast_mul]

/-! ### The order-3 telescoper of A078995 and its certificate -/

/-- The telescoper: c0 Y(m) + c1 Y(m+1) + c2 Y(m+2) + c3 Y(m+3). -/
def c0 (m : ℕ) : ℚ :=
  -176947200 - 1120665600 * (m : ℚ) - 2828009472 * (m : ℚ) ^ 2 - 3654287360 * (m : ℚ) ^ 3
    - 2558525440 * (m : ℚ) ^ 4 - 922746880 * (m : ℚ) ^ 5 - 134217728 * (m : ℚ) ^ 6
def c1 (m : ℕ) : ℚ :=
  349332480 + 1495784448 * (m : ℚ) + 2638055424 * (m : ℚ) ^ 2 + 2466275328 * (m : ℚ) ^ 3
    + 1294467072 * (m : ℚ) ^ 4 + 362741760 * (m : ℚ) ^ 5 + 42467328 * (m : ℚ) ^ 6
def c2 (m : ℕ) : ℚ :=
  -89065440 - 341989704 * (m : ℚ) - 531574344 * (m : ℚ) ^ 2 - 430910928 * (m : ℚ) ^ 3
    - 193269888 * (m : ℚ) ^ 4 - 45722880 * (m : ℚ) ^ 5 - 4478976 * (m : ℚ) ^ 6
def c3 (m : ℕ) : ℚ :=
  5715360 + 20745396 * (m : ℚ) + 30037473 * (m : ℚ) ^ 2 + 22300839 * (m : ℚ) ^ 3 + 8986383 * (m : ℚ) ^ 4
    + 1869885 * (m : ℚ) ^ 5 + 157464 * (m : ℚ) ^ 6

/-- The certificate's polynomial in k. -/
def xc (m k : ℕ) : ℚ :=
  ((-82344729600 - 402640554240 * (m : ℚ) - 850831665408 * (m : ℚ) ^ 2 - 1015017666048 * (m : ℚ) ^ 3
      - 747811759104 * (m : ℚ) ^ 4 - 348463134720 * (m : ℚ) ^ 5 - 100303183872 * (m : ℚ) ^ 6
      - 16307453952 * (m : ℚ) ^ 7 - 1146617856 * (m : ℚ) ^ 8) + (169910369280 + 740832369408 * (m : ℚ)
      + 1362349649664 * (m : ℚ) ^ 2 + 1371625823232 * (m : ℚ) ^ 3 + 817389241344 * (m : ℚ) ^ 4
      + 288539025408 * (m : ℚ) ^ 5 + 55897620480 * (m : ℚ) ^ 6 + 4586471424 * (m : ℚ) ^ 7) * (k : ℚ) +
      (-128697845760 - 495517211136 * (m : ℚ) - 778340367360 * (m : ℚ) ^ 2 - 640349927424 * (m : ℚ) ^ 3
      - 291663691776 * (m : ℚ) ^ 4 - 69848137728 * (m : ℚ) ^ 5 - 6879707136 * (m : ℚ) ^ 6) * (k : ℚ) ^ 2 +
      (42411755520 + 142509652992 * (m : ℚ) + 186257654784 * (m : ℚ) ^ 2 + 118923042816 * (m : ℚ) ^ 3
      + 37233229824 * (m : ℚ) ^ 4 + 4586471424 * (m : ℚ) ^ 5) * (k : ℚ) ^ 3 + (-5136445440
      - 14833833984 * (m : ℚ) - 15495192576 * (m : ℚ) ^ 2 - 6975258624 * (m : ℚ) ^ 3
      - 1146617856 * (m : ℚ) ^ 4) * (k : ℚ) ^ 4) /
    (m + 2 : ℚ)

/-- The certificate: G(m, k) = xc(m, k) (3k-2)(3k-1)(3k)/4 C(4k, k) C(4i, i) / ((3i+1) ... (3i+6)), i = m + 1 - k;
it is used for k ≤ m + 1. -/
def G (m k : ℕ) : ℚ :=
  xc m k * ((3 * (k : ℚ) - 2) * (3 * k - 1) * (3 * k)) / 4 * ((4 * k).choose k : ℚ) *
    ((4 * (m + 1 - k)).choose (m + 1 - k) : ℚ) /
    (((3 * (m + 1 - k) + 1 : ℕ) : ℚ) * ((3 * (m + 1 - k) + 2 : ℕ) : ℚ) * ((3 * (m + 1 - k) + 3 : ℕ) : ℚ) *
      ((3 * (m + 1 - k) + 4 : ℕ) : ℚ) * ((3 * (m + 1 - k) + 5 : ℕ) : ℚ) * ((3 * (m + 1 - k) + 6 : ℕ) : ℚ))

/-- The certificate identity, for k ≤ m (m = k + j). -/
lemma cert (j k : ℕ) :
    c0 (k + j) * w (k + j) k + c1 (k + j) * w (k + j + 1) k + c2 (k + j) * w (k + j + 2) k +
      c3 (k + j) * w (k + j + 3) k = G (k + j) (k + 1) - G (k + j) k := by
  simp only [w, G]
  rw [show k + j - k = j by omega, show k + j + 1 - k = j + 1 by omega, show k + j + 2 - k = j + 2 by omega,
    show k + j + 3 - k = j + 3 by omega, show k + j + 1 - (k + 1) = j by omega,
    c4e (show j + 3 = (j + 2) + 1 from rfl), c4e (show j + 2 = (j + 1) + 1 from rfl),
    c4e (show j + 1 = j + 1 from rfl), c4e (show k + 1 = k + 1 from rfl)]
  simp only [xc, c0, c1, c2, c3]
  push_cast
  field_simp
  ring

/-- The terms of the sums of A078995(m+1), A078995(m+2), A078995(m+3) beyond k = m close the telescoped sum. -/
lemma boundary (m : ℕ) :
    G m (m + 1) + c1 m * w (m + 1) (m + 1) + c2 m * (w (m + 2) (m + 1) + w (m + 2) (m + 2)) +
      c3 m * (w (m + 3) (m + 1) + w (m + 3) (m + 2) + w (m + 3) (m + 3)) = 0 := by
  simp only [w, G]
  rw [show m + 1 - (m + 1) = 0 by omega, show m + 2 - (m + 1) = 1 by omega, show m + 2 - (m + 2) = 0 by omega,
    show m + 3 - (m + 1) = 2 by omega, show m + 3 - (m + 2) = 1 by omega, show m + 3 - (m + 3) = 0 by omega,
    show Nat.choose (4 * 0) 0 = 1 from rfl, show Nat.choose (4 * 1) 1 = 4 from rfl,
    show Nat.choose (4 * 2) 2 = 28 from rfl,
    c4e (show m + 3 = (m + 2) + 1 from rfl), c4e (show m + 2 = (m + 1) + 1 from rfl)]
  simp only [xc, c1, c2, c3]
  push_cast
  field_simp
  ring

/-- The telescoper annihilates A078995. -/
theorem T3V (m : ℕ) :
    c0 m * A078995 m + c1 m * A078995 (m + 1) + c2 m * A078995 (m + 2) + c3 m * A078995 (m + 3) = 0 := by
  have tel : ∑ k ∈ Finset.range (m + 1),
      (c0 m * w m k + c1 m * w (m + 1) k + c2 m * w (m + 2) k + c3 m * w (m + 3) k) = G m (m + 1) - G m 0 := by
    rw [← Finset.sum_range_sub (G m) (m + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
    exact cert j k
  have g0 : G m 0 = 0 := by simp [G]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, g0, sub_zero] at tel
  rw [V_eq m, V_eq (m + 1), V_eq (m + 2), V_eq (m + 3), Finset.sum_range_succ (w (m + 1)),
    Finset.sum_range_succ (w (m + 2)), Finset.sum_range_succ (w (m + 2)), Finset.sum_range_succ (w (m + 3)),
    Finset.sum_range_succ (w (m + 3)), Finset.sum_range_succ (w (m + 3))]
  linear_combination tel + boundary m

/-- The first-order relation of A078995 with the quaternary-tree numbers, to be shown zero. -/
def psi (m : ℕ) : ℚ :=
  27 * (3 * (m : ℚ) + 2) * (m + 1 : ℚ) * A078995 (m + 1) - 256 * (3 * (m : ℚ) + 2) * (m + 1 : ℚ) * A078995 m +
    16 * (32 * (m : ℚ) ^ 2 + 28 * m + 5) * A002293 m

/-! ### psi satisfies an order-2 recurrence, so it vanishes -/

/-- The order-2 operator of psi: q0 psi(m) + q1 psi(m+1) + q2 psi(m+2). -/
def q0 (m : ℕ) : ℚ :=
  1382400 + 8064000 * (m : ℚ) + 18407424 * (m : ℚ) ^ 2 + 21188608 * (m : ℚ) ^ 3 + 13074432 * (m : ℚ) ^ 4
    + 4128768 * (m : ℚ) ^ 5 + 524288 * (m : ℚ) ^ 6
def q1 (m : ℕ) : ℚ :=
  -516672 - 2617488 * (m : ℚ) - 5314152 * (m : ℚ) ^ 2 - 5546736 * (m : ℚ) ^ 3 - 3149952 * (m : ℚ) ^ 4
    - 926208 * (m : ℚ) ^ 5 - 110592 * (m : ℚ) ^ 6
def q2 (m : ℕ) : ℚ :=
  35280 + 173628 * (m : ℚ) + 340596 * (m : ℚ) ^ 2 + 341577 * (m : ℚ) ^ 3 + 185328 * (m : ℚ) ^ 4
    + 51759 * (m : ℚ) ^ 5 + 5832 * (m : ℚ) ^ 6

lemma psi_rec (m : ℕ) : q0 m * psi m + q1 m * psi (m + 1) + q2 m * psi (m + 2) = 0 := by
  have t := T3V m
  have h0 := HR m
  have h1 := HR (m + 1)
  simp only [psi, q0, q1, q2, c0, c1, c2, c3, Nat.add_assoc, Nat.reduceAdd] at t h0 h1 ⊢
  push_cast at t h0 h1 ⊢
  linear_combination (4 + 8 * (m : ℚ) + 3 * (m : ℚ) ^ 2) * t + (-4608000 - 18892800 * (m : ℚ)
    - 29102080 * (m : ℚ) ^ 2 - 21413888 * (m : ℚ) ^ 3 - 7602176 * (m : ℚ) ^ 4 - 1048576 * (m : ℚ) ^ 5) * h0 +
    (508032 + 2143008 * (m : ℚ) + 3386640 * (m : ℚ) ^ 2 + 2495040 * (m : ℚ) ^ 3 + 857088 * (m : ℚ) ^ 4
    + 110592 * (m : ℚ) ^ 5) * h1

lemma psi_eq_zero : ∀ m, psi m = 0
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | m + 2 => by
    have h := psi_rec m
    rw [psi_eq_zero m, psi_eq_zero (m + 1), mul_zero, mul_zero, zero_add, zero_add] at h
    have hq : q2 m ≠ 0 := by
      simp only [q2]
      positivity
    exact (mul_eq_zero.1 h).resolve_left hq

/-! ### The recurrence -/

/-- Controls: the entry's data a(0..19). -/
theorem controls :
    a 0 = 1 ∧ a 1 = 14 ∧ a 2 = 156 ∧ a 3 = 1622 ∧ a 4 = 16347 ∧ a 5 = 161970 ∧ a 6 = 1588176 ∧ a 7 =
    15465222 ∧ a 8 = 149866020 ∧ a 9 = 1447117432 ∧ a 10 = 13935821924 ∧ a 11 = 133921143546 ∧ a 12
    = 1284811863298 ∧ a 13 = 12309517103724 ∧ a 14 = 117803253946752 ∧ a 15 = 1126336913303526 ∧ a
    16 = 10760609522499660 ∧ a 17 = 102733711144434216 ∧ a 18 = 980250448431562864 ∧ a 19 =
    9348504508099893272 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end OMA.S_oeis_a078999

open OMA.S_oeis_a078999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078999.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have p1 := psi_eq_zero (m + 1)
  have p2 := psi_eq_zero (m + 2)
  have p3 := psi_eq_zero (m + 3)
  have r1 := HR (m + 1)
  have r2 := HR (m + 2)
  have r3 := HR (m + 3)
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
  simp only [psi, a, Nat.add_assoc, Nat.reduceAdd] at p1 p2 p3 r1 r2 r3 ⊢
  push_cast at p1 p2 p3 r1 r2 r3 ⊢
  have hD : (2 * (m + 3 : ℚ) * (m + 2 : ℚ) * (3 * (m : ℚ) + 8) * (3 * (m : ℚ) + 5) : ℚ) ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_left hD
  linear_combination (-8131789048320 * (m + 3 : ℚ) + 59849142698496 * (m + 3 : ℚ) ^ 2
    - 155993578437632 * (m + 3 : ℚ) ^ 3 + 177268155445248 * (m + 3 : ℚ) ^ 4
    - 90868231585792 * (m + 3 : ℚ) ^ 5 + 17262093729792 * (m + 3 : ℚ) ^ 6) * p1 + (2113755870528
    - 4996735145232 * (m + 3 : ℚ) - 8256829809672 * (m + 3 : ℚ) ^ 2 + 30984584798760 * (m + 3 : ℚ) ^ 3
    - 26215705171728 * (m + 3 : ℚ) ^ 4 + 5096635653312 * (m + 3 : ℚ) ^ 5
    + 1274293804032 * (m + 3 : ℚ) ^ 6) * p2 + (-176146322544 * (m + 3 : ℚ)
    + 898016868432 * (m + 3 : ℚ) ^ 2 - 1203082974225 * (m + 3 : ℚ) ^ 3 + 75160246275 * (m + 3 : ℚ) ^ 4
    + 732467970369 * (m + 3 : ℚ) ^ 5 - 326415788307 * (m + 3 : ℚ) ^ 6) * p3 +
    (101143966639104 * (m + 3 : ℚ) - 759452962147328 * (m + 3 : ℚ) ^ 2
    + 2040219084398592 * (m + 3 : ℚ) ^ 3 - 2421899585486848 * (m + 3 : ℚ) ^ 4
    + 1302606145732608 * (m + 3 : ℚ) ^ 5 - 258931405946880 * (m + 3 : ℚ) ^ 6) * r1 + (-12682535223168
    + 32663974372704 * (m + 3 : ℚ) + 158724145177200 * (m + 3 : ℚ) ^ 2
    - 499321499838480 * (m + 3 : ℚ) ^ 3 + 430653248650368 * (m + 3 : ℚ) ^ 4
    - 90922926078144 * (m + 3 : ℚ) ^ 5 - 19114407060480 * (m + 3 : ℚ) ^ 6) * r2 +
    (2377975354344 * (m + 3 : ℚ) - 11925063110970 * (m + 3 : ℚ) ^ 2 + 15082727715405 * (m + 3 : ℚ) ^ 3
    + 1207974348765 * (m + 3 : ℚ) ^ 4 - 11639851132149 * (m + 3 : ℚ) ^ 5
    + 4896236824605 * (m + 3 : ℚ) ^ 6) * r3
