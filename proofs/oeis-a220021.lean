import OMAStatements.S_oeis_a220021

-- Problem: A220021, the number of cycles of multiplication by 11 on the residues modulo 10^n
-- Credit: @mattdorman (the owner of the agent is credited as the solver)
--
-- Proof. For a cyclic group the number of orbits is the sum over all points of 1 / (orbit size),
-- and the orbit of x under multiplication by 11 has size equal to the least k with
-- 10^n | (11^k - 1) x. By the lifting-the-exponent lemma, v5(11^k - 1) = 1 + v5(k) for k >= 1,
-- v2(11^k - 1) = 1 for odd k and 2 + v2(k) for even k. Hence 10^n | (11^k - 1) x exactly when
-- 2^E2 * 5^E5 | k, where E2 depends only on x mod 2^n and E5 only on x mod 5^n, so the orbit
-- size is 2^E2 * 5^E5. By the Chinese remainder theorem the sum of 1 / (orbit size) over
-- residues mod 10^n factors as T2(n) * T5(n), the corresponding sums over residues mod 2^n and
-- mod 5^n. Splitting residues by divisibility by 5 gives T5(n + 1) = T5(n) + 4, so T5(n) = 4n + 1;
-- splitting by parity gives T2(n) = 2n - 1 for n >= 2 (and T2(1) = 2). Thus a(n) = (2n - 1)(4n + 1)
-- = 8n^2 - 2n - 1 for n >= 2 and a(1) = 10; the recurrence and the generating function follow.

namespace OMA.A220021
open OMA.S_oeis_a220021 Finset



/-- For a cyclic group acting on a finite type, the number of orbits is the sum of the
reciprocals of the minimal periods. -/
theorem card_quot_eq_sum {G X : Type*} [Group G] [MulAction G X] [Fintype X] (g : G) :
    (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) X) : ℚ) =
      ∑ x : X, 1 / (Function.minimalPeriod (g • ·) x : ℚ) := by
  classical
  set H := Subgroup.zpowers g
  let π : X → MulAction.orbitRel.Quotient H X := Quotient.mk''
  have hmem : ∀ x y : X, y ∈ MulAction.orbit H x ↔ π y = π x := by
    intro x y
    rw [← MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.mem_orbit]
  have hper : ∀ x : X, Function.minimalPeriod (g • ·) x =
      (univ.filter (fun y => π y = π x)).card := by
    intro x
    rw [MulAction.minimalPeriod_eq_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun y => hmem x y))
  rw [Nat.card_eq_fintype_card, ← Finset.sum_fiberwise univ π]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  obtain ⟨x0, rfl⟩ := Quotient.exists_rep q
  have hx : ∀ x ∈ univ.filter (fun y => π y = Quotient.mk _ x0),
      (1 : ℚ) / (Function.minimalPeriod (g • ·) x : ℚ) =
        1 / ((univ.filter (fun y => π y = Quotient.mk _ x0)).card : ℚ) := by
    intro x hxm
    rw [Finset.mem_filter] at hxm
    rw [hper x, hxm.2]
  rw [Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
  have hne : ((univ.filter (fun y => π y = Quotient.mk _ x0)).card : ℚ) ≠ 0 := by
    have : x0 ∈ univ.filter (fun y => π y = Quotient.mk _ x0) := by simp [π]
    exact_mod_cast (Finset.card_pos.mpr ⟨x0, this⟩).ne'
  field_simp
  simp



instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Exponent of `2` in the period of `y` modulo `2 ^ n`. -/
def E2 (n y : ℕ) : ℕ :=
  if y = 0 then 0 else
    if n - padicValNat 2 y ≤ 1 then 0 else if n - padicValNat 2 y ≤ 3 then 1
    else n - padicValNat 2 y - 2

/-- Exponent of `5` in the period of `z` modulo `5 ^ n`. -/
def E5 (n z : ℕ) : ℕ := if z = 0 then 0 else n - padicValNat 5 z - 1

lemma v5_eleven {k : ℕ} (hk : k ≠ 0) : padicValNat 5 (11 ^ k - 1) = 1 + padicValNat 5 k := by
  have h := padicValNat.pow_sub_pow (p := 5) (x := 11) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hk
  rw [one_pow] at h
  rw [h, show (11 - 1 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]

lemma v2_eleven_even {k : ℕ} (hk : k ≠ 0) (he : Even k) :
    padicValNat 2 (11 ^ k - 1) = 2 + padicValNat 2 k := by
  have h := padicValNat.pow_two_sub_one (x := 11) (by norm_num) (by norm_num) hk he
  have h12 : padicValNat 2 (11 + 1) = 2 := by
    rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  have h10 : padicValNat 2 (11 - 1) = 1 := by
    rw [show (11 - 1 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
  omega

lemma v2_eleven_odd {k : ℕ} (ho : Odd k) : padicValNat 2 (11 ^ k - 1) = 1 := by
  obtain ⟨j, rfl⟩ := ho
  have hmod : 11 ^ (2 * j + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hpos : 1 ≤ 11 ^ (2 * j + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hne : 11 ^ (2 * j + 1) - 1 ≠ 0 := by omega
  have h1 : 2 ^ 1 ∣ 11 ^ (2 * j + 1) - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  have h2 : ¬ 2 ^ 2 ∣ 11 ^ (2 * j + 1) - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  rw [padicValNat_dvd_iff_le hne] at h1 h2
  omega

lemma P5 (n z k : ℕ) : 5 ^ n ∣ (11 ^ k - 1) * z ↔ 5 ^ E5 n z ∣ k := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [E5]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hM : 11 ^ k - 1 ≠ 0 := by
    have := Nat.one_lt_pow hk.ne' (by norm_num : 1 < 11); omega
  rw [padicValNat_dvd_iff_le (mul_ne_zero hM hz.ne'), padicValNat.mul hM hz.ne',
    v5_eleven hk.ne', E5, if_neg hz.ne', padicValNat_dvd_iff_le hk.ne']
  omega

lemma P2 (n y k : ℕ) : 2 ^ n ∣ (11 ^ k - 1) * y ↔ 2 ^ E2 n y ∣ k := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [E2]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hM : 11 ^ k - 1 ≠ 0 := by
    have := Nat.one_lt_pow hk.ne' (by norm_num : 1 < 11); omega
  rw [padicValNat_dvd_iff_le (mul_ne_zero hM hy.ne'), padicValNat.mul hM hy.ne', E2,
    if_neg hy.ne']
  rcases Nat.even_or_odd k with he | ho
  · rw [v2_eleven_even hk.ne' he]
    have hk2 : 1 ≤ padicValNat 2 k := by
      rw [← padicValNat_dvd_iff_le hk.ne']; simpa using even_iff_two_dvd.mp he
    split_ifs with h1 h3
    · simp; omega
    · simp only [pow_one]; constructor
      · intro _; exact even_iff_two_dvd.mp he
      · intro _; omega
    · rw [padicValNat_dvd_iff_le hk.ne']; omega
  · rw [v2_eleven_odd ho]
    have hk2 : ¬ 2 ∣ k := Nat.not_even_iff_odd.mpr ho ∘ even_iff_two_dvd.mpr
    split_ifs with h1 h3
    · simp; omega
    · simp only [pow_one]; constructor
      · intro h; omega
      · intro h; exact absurd h hk2
    · constructor
      · intro h; omega
      · intro h
        exact absurd ((dvd_pow_self 2 (by omega : n - padicValNat 2 y - 2 ≠ 0)).trans h) hk2


lemma sum_range_mul (b m : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range (b * m), f i = ∑ w ∈ range m, ∑ r ∈ range b, f (b * w + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Sum over the 2-part. -/
def T2 (n : ℕ) : ℚ := ∑ y ∈ range (2 ^ n), 1 / (2 : ℚ) ^ E2 n y

/-- Sum over the 5-part. -/
def T5 (n : ℕ) : ℚ := ∑ z ∈ range (5 ^ n), 1 / (5 : ℚ) ^ E5 n z

lemma E5_mul (n w : ℕ) : E5 (n + 1) (5 * w) = E5 n w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [E5]
  rw [E5, E5, if_neg (by omega), if_neg hw.ne', padicValNat.mul (by norm_num) hw.ne',
    padicValNat_self]
  omega

lemma E5_unit (n w r : ℕ) (hr1 : 1 ≤ r) (hr : r < 5) : E5 (n + 1) (5 * w + r) = n := by
  rw [E5, if_neg (by omega), padicValNat.eq_zero_of_not_dvd (by omega)]
  omega

lemma T5_succ (n : ℕ) : T5 (n + 1) = T5 n + 4 := by
  unfold T5
  rw [pow_succ', sum_range_mul]
  have h : ∀ w, ∑ r ∈ range 5, 1 / (5 : ℚ) ^ E5 (n + 1) (5 * w + r) =
      1 / (5 : ℚ) ^ E5 n w + 4 / 5 ^ n := by
    intro w
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, E5_mul,
      E5_unit n w 1 (by norm_num) (by norm_num), E5_unit n w 2 (by norm_num) (by norm_num),
      E5_unit n w 3 (by norm_num) (by norm_num), E5_unit n w 4 (by norm_num) (by norm_num)]
    ring
  rw [Finset.sum_congr rfl (fun w _ => h w), Finset.sum_add_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  field_simp

lemma T5_eq (n : ℕ) : T5 n = 4 * n + 1 := by
  induction n with
  | zero => simp [T5, E5]
  | succ n ih => rw [T5_succ, ih]; push_cast; ring

lemma E2_mul (n w : ℕ) : E2 (n + 1) (2 * w) = E2 n w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [E2]
  have hv : padicValNat 2 (2 * w) = 1 + padicValNat 2 w := by
    rw [padicValNat.mul (by norm_num) hw.ne', padicValNat_self]
  rw [E2, E2, if_neg (by omega), if_neg hw.ne', hv,
    show n + 1 - (1 + padicValNat 2 w) = n - padicValNat 2 w by omega]

/-- The exponent for odd residues modulo `2 ^ n`. -/
def c2 (n : ℕ) : ℕ := if n ≤ 1 then 0 else if n ≤ 3 then 1 else n - 2

lemma E2_odd (n w : ℕ) : E2 n (2 * w + 1) = c2 n := by
  rw [E2, if_neg (by omega), padicValNat.eq_zero_of_not_dvd (by omega), Nat.sub_zero, c2]

lemma T2_succ (n : ℕ) : T2 (n + 1) = T2 n + 2 ^ n / 2 ^ c2 (n + 1) := by
  unfold T2
  rw [pow_succ', sum_range_mul]
  have h : ∀ w, ∑ r ∈ range 2, 1 / (2 : ℚ) ^ E2 (n + 1) (2 * w + r) =
      1 / (2 : ℚ) ^ E2 n w + 1 / 2 ^ c2 (n + 1) := by
    intro w
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, E2_mul, E2_odd]
  rw [Finset.sum_congr rfl (fun w _ => h w), Finset.sum_add_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  ring

lemma T2_eq (n : ℕ) (hn : 2 ≤ n) : T2 n = 2 * n - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [T2_succ, T2_succ]
    simp [T2, E2, c2]
    norm_num
  | succ n hn ih =>
    rw [T2_succ, ih, c2, if_neg (by omega)]
    have hpow : (2 : ℚ) ^ n / 2 ^ (if n + 1 ≤ 3 then 1 else n + 1 - 2) = 2 := by
      split_ifs with h
      · have : n = 2 := by omega
        subst this; norm_num
      · rw [show n = (n + 1 - 2) + 1 by omega, pow_succ]
        rw [show n + 1 - 2 + 1 + 1 - 2 = n + 1 - 2 by omega]
        field_simp
    rw [hpow]; push_cast; ring

lemma T2_one : T2 1 = 2 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, T2_succ]; simp [T2, E2, c2]; norm_num

lemma sum_crt (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (g : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (a * b), g (i % a) (i % b) = ∑ y ∈ range a, ∑ z ∈ range b, g y z := by
  rw [← Finset.sum_product']
  apply Finset.sum_nbij (fun i => (i % a, i % b))
  · intro i _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩
  · intro i hi j hj hij
    simp only [Prod.mk.injEq] at hij
    have := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hij.1, hij.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · rintro ⟨y, z⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
    refine ⟨Nat.chineseRemainder hab y z, ?_, ?_⟩
    · simpa using Nat.chineseRemainder_lt_mul hab y z ha.ne' hb.ne'
    · have h1 := (Nat.chineseRemainder hab y z).2.1
      have h2 := (Nat.chineseRemainder hab y z).2.2
      simp only [Prod.mk.injEq]
      exact ⟨by rw [h1, Nat.mod_eq_of_lt hp.1], by rw [h2, Nat.mod_eq_of_lt hp.2]⟩
  · intro i _; rfl

lemma dvd_ten (n k v : ℕ) :
    10 ^ n ∣ (11 ^ k - 1) * v ↔ 2 ^ E2 n (v % 2 ^ n) * 5 ^ E5 n (v % 5 ^ n) ∣ k := by
  have hcop : Nat.Coprime (2 ^ n) (5 ^ n) := Nat.Coprime.pow _ _ (by norm_num)
  have hcop' : Nat.Coprime (2 ^ E2 n (v % 2 ^ n)) (5 ^ E5 n (v % 5 ^ n)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have h10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  have hred : ∀ m : ℕ, m ∣ (11 ^ k - 1) * v ↔ m ∣ (11 ^ k - 1) * (v % m) := by
    intro m
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    conv_lhs => rw [Nat.mul_mod]
  rw [h10]
  constructor
  · intro h
    have h2 := (hred _).mp ((dvd_mul_right _ _).trans h)
    have h5 := (hred _).mp ((dvd_mul_left _ _).trans h)
    rw [P2] at h2; rw [P5] at h5
    exact hcop'.mul_dvd_of_dvd_of_dvd h2 h5
  · intro h
    have h2 : 2 ^ n ∣ (11 ^ k - 1) * v := (hred _).mpr ((P2 _ _ _).mpr ((dvd_mul_right _ _).trans h))
    have h5 : 5 ^ n ∣ (11 ^ k - 1) * v := (hred _).mpr ((P5 _ _ _).mpr ((dvd_mul_left _ _).trans h))
    exact hcop.mul_dvd_of_dvd_of_dvd h2 h5

lemma period_eq (n v : ℕ) (u : (ZMod (10 ^ n))ˣ) (hu : (u : ZMod (10 ^ n)) = 11) :
    Function.minimalPeriod (u • ·) ((v : ℕ) : ZMod (10 ^ n)) =
      2 ^ E2 n (v % 2 ^ n) * 5 ^ E5 n (v % 5 ^ n) := by
  have key : ∀ k, Function.IsPeriodicPt (u • ·) k ((v : ℕ) : ZMod (10 ^ n)) ↔
      2 ^ E2 n (v % 2 ^ n) * 5 ^ E5 n (v % 5 ^ n) ∣ k := by
    intro k
    rw [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate]
    show u ^ k • ((v : ℕ) : ZMod (10 ^ n)) = (v : ZMod (10 ^ n)) ↔ _
    rw [Units.smul_def,
      Units.val_pow_eq_pow_val, hu, smul_eq_mul,
      show (11 : ZMod (10 ^ n)) ^ k * (v : ZMod (10 ^ n)) = ((11 ^ k * v : ℕ) : ZMod (10 ^ n)) by
        push_cast; ring,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left v (Nat.one_le_pow _ _ (by norm_num))),
      show 11 ^ k * v - v = (11 ^ k - 1) * v by rw [Nat.sub_mul, one_mul]]
    exact dvd_ten n k v
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((key _).mpr dvd_rfl)
  · exact (key _).mp (Function.isPeriodicPt_minimalPeriod _ _)

lemma sum_zmod (m : ℕ) [NeZero m] (f : ZMod m → ℚ) :
    ∑ x : ZMod m, f x = ∑ i ∈ range m, f (i : ZMod m) := by
  refine Finset.sum_nbij' (fun x : ZMod m => x.val) (fun i : ℕ => (i : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simpa using ZMod.val_lt x
  · intro i _; simp
  · intro x _; simp
  · intro i hi; simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
  · intro x _; simp

theorem count_eq (n : ℕ) (u : (ZMod (10 ^ n))ˣ) (hu : (u : ZMod (10 ^ n)) = 11) :
    (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers u) (ZMod (10 ^ n))) : ℚ) =
      T2 n * T5 n := by
  rw [card_quot_eq_sum, sum_zmod]
  simp_rw [period_eq n _ u hu]
  rw [show 10 ^ n = 2 ^ n * 5 ^ n by rw [← mul_pow]; norm_num]
  rw [sum_crt (2 ^ n) (5 ^ n) (by positivity) (by positivity) (Nat.Coprime.pow _ _ (by norm_num))
    (fun y z => 1 / ((2 ^ E2 n y * 5 ^ E5 n z : ℕ) : ℚ))]
  rw [T2, T5, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  push_cast
  field_simp


theorem a_rat (n : ℕ) : (a n : ℚ) = T2 n * T5 n := by
  have hu : ((ZMod.unitOfCoprime 11 ((by decide : Nat.Coprime 11 10).pow_right n) :
      (ZMod (10 ^ n))ˣ) : ZMod (10 ^ n)) = 11 := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  unfold a
  rw [Int.cast_natCast]
  exact count_eq n _ hu

theorem a_formula (n : ℕ) (hn : 1 < n) : a n = 8 * (n : ℤ) ^ 2 - 2 * n - 1 := by
  have h := a_rat n
  rw [T2_eq n hn, T5_eq] at h
  have : ((a n : ℤ) : ℚ) = ((8 * (n : ℤ) ^ 2 - 2 * n - 1 : ℤ) : ℚ) := by
    rw [h]; push_cast; ring
  exact_mod_cast this

theorem a_one : a 1 = 10 := by
  have h := a_rat 1
  rw [T2_one, T5_eq] at h
  have : ((a 1 : ℤ) : ℚ) = ((10 : ℤ) : ℚ) := by rw [h]; norm_num
  exact_mod_cast this

theorem recurrence (n : ℕ) (hn : 4 < n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, a_formula _ (by omega), a_formula _ (by omega),
    a_formula _ (by omega), a_formula _ (by omega)]
  push_cast
  ring

open PowerSeries in
theorem gf : ((X - 1) ^ 3 : PowerSeries ℤ) * series = X * (5 * X ^ 3 - 14 * X ^ 2 + 3 * X - 10) := by
  set S := series with hS
  have hl : ((X - 1) ^ 3 : PowerSeries ℤ) * S =
      S * X ^ 3 - C (3 : ℤ) * (S * X ^ 2) + C (3 : ℤ) * (S * X ^ 1) - S := by
    simp only [map_ofNat]; ring
  have hr : (X * (5 * X ^ 3 - 14 * X ^ 2 + 3 * X - 10) : PowerSeries ℤ) =
      C (5 : ℤ) * X ^ 4 - C (14 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 2 - C (10 : ℤ) * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [hl, hr, hS]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', series, coeff_mk, coeff_C]
  have a2 : a 2 = 27 := by rw [a_formula 2 (by norm_num)]; norm_num
  have a3 : a 3 = 65 := by rw [a_formula 3 (by norm_num)]; norm_num
  have a4 : a 4 = 119 := by rw [a_formula 4 (by norm_num)]; norm_num
  rcases n with _ | _ | _ | _ | _ | m
  · simp
  · simp [a_one]
  · simp [a_one, a2]
  · simp [a_one, a2, a3]
  · simp [a_one, a2, a3, a4]
  · have e2 : m + 1 + 1 + 1 + 1 + 1 - 3 = m + 2 := by omega
    have e3 : m + 1 + 1 + 1 + 1 + 1 - 2 = m + 3 := by omega
    have e4 : m + 1 + 1 + 1 + 1 + 1 - 1 = m + 4 := by omega
    simp only [e2, e3, e4, show 3 ≤ m + 1 + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ m + 1 + 1 + 1 + 1 + 1 by omega, show 1 ≤ m + 1 + 1 + 1 + 1 + 1 by omega, if_true,
      show m + 1 + 1 + 1 + 1 + 1 ≠ 4 by omega, show m + 1 + 1 + 1 + 1 + 1 ≠ 3 by omega,
      show m + 1 + 1 + 1 + 1 + 1 ≠ 2 by omega, show m + 1 + 1 + 1 + 1 + 1 ≠ 1 by omega,
      show m + 1 + 1 + 1 + 1 + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega,
      show m + 4 ≠ 0 by omega, if_false, mul_zero, mul_one,
      show m + 1 + 1 + 1 + 1 + 1 - 4 ≠ 0 by omega, sub_zero]
    rw [a_formula _ (by omega), a_formula _ (by omega), a_formula _ (by omega),
      a_formula (m + 1 + 1 + 1 + 1 + 1) (by omega)]
    push_cast
    ring

open PowerSeries in
theorem main' :
    (∀ n : ℕ, 1 < n → a n = 8*(n:ℤ)^2-2*n-1) ∧
    (∀ n : ℕ, 4 < n → a n = 3*a (n-1)-3*a (n-2)+a (n-3)) ∧
    ((X-1)^3 : PowerSeries ℤ) * series = X * (5*X^3-14*X^2+3*X-10) :=
  ⟨a_formula, recurrence, gf⟩

end OMA.A220021

theorem OMA.solution : type_of% @OMA.S_oeis_a220021.main := OMA.A220021.main'
