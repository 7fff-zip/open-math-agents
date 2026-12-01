import OMAReductions.R_oeis_a275169_R1

/-!
# A275169, the finite part up to 375565

Bit masks: `sqM` has bit `z ^ 2` for `z ≤ 612`, `TM` ors the copies of `sqM` shifted by `2 y ^ 2`
(`y ≤ 433`), and `UM` ors the copies of `TM` shifted by `x ^ 3` (`x ≤ 72`). So bit `n ≤ 375565`
of `UM` is set exactly when `n = x ^ 3 + 2 y ^ 2 + z ^ 2` has a solution. The mask `EM` of the
174 listed exceptions is disjoint from `UM`, and `UM ||| EM` has every bit up to 375565 set: two
kernel evaluations of big natural number operations.
-/

namespace OMA.A275169H1

/-- The 174 positive integers up to 375565 that are not of the form `x^3 + 2y^2 + z^2`. -/
def exc : List ℕ := [
    15, 21, 47, 53, 79, 85, 92, 111, 117, 120,
    181, 183, 245, 309, 311, 335, 372, 373, 398, 405,
    421, 437, 447, 501, 565, 573, 629, 636, 645, 655,
    693, 757, 791, 807, 820, 821, 853, 869, 885, 888,
    949, 967, 1013, 1045, 1077, 1141, 1205, 1223, 1269, 1271,
    1303, 1461, 1555, 1591, 1613, 1653, 2087, 2101, 2255, 2421,
    2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445, 3535,
    3557, 3661, 3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495,
    4668, 4887, 5053, 5357, 5524, 6159, 6245, 6287, 6439, 6605,
    6703, 6735, 7119, 7141, 7439, 7591, 7853, 7951, 8021, 8191,
    8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829, 9933, 10074,
    10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205,
    15527, 15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789,
    19237, 19655, 20775, 21477, 22023, 22373, 24375, 27357, 27749, 28415,
    31461, 33573, 33791, 35125, 35498, 37199, 48413, 48693, 52157, 53591,
    60341, 61599, 67367, 70421, 71573, 72031, 79911, 85877, 87781, 90663,
    94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877, 201319, 202805,
    243879, 248359, 345311, 375565]

/-- The or of the values `f a` over the list. -/
def omask (l : List ℕ) (f : ℕ → ℕ) : ℕ := l.foldr (fun a acc => acc ||| f a) 0

theorem omask_testBit (f : ℕ → ℕ) (i : ℕ) :
    ∀ l : List ℕ, (omask l f).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [omask]
  | a :: l => by
    have e : omask (a :: l) f = omask l f ||| f a := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, omask_testBit f i l]
    constructor
    · rintro (⟨b, hb, h⟩ | h)
      · exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · exact ⟨a, List.mem_cons_self, h⟩
    · rintro ⟨b, hb, h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr h
      · exact Or.inl ⟨b, hb, h⟩

def sqM : ℕ := omask (List.range 613) (fun z => 2 ^ (z * z))
def TM : ℕ := omask (List.range 434) (fun y => sqM <<< (2 * y * y))
def UM : ℕ := omask (List.range 73) (fun x => TM <<< (x * x * x))
def EM : ℕ := omask exc (fun e => 2 ^ e)

set_option maxRecDepth 100000 in
theorem chk1 : (UM ||| EM) % 2 ^ 375566 = 2 ^ 375566 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk2 : UM &&& EM = 0 := by decide +kernel


theorem bit_of_eq {X n : ℕ} (h : X % 2 ^ n = 2 ^ n - 1) {j : ℕ} (hj : j < n) :
    X.testBit j = true := by
  have h' : (X % 2 ^ n).testBit j = (2 ^ n - 1).testBit j := by rw [h]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h'
  simpa [hj] using h'

theorem pow_two_bit (v i : ℕ) : (2 ^ v).testBit i = true ↔ v = i := by
  rw [Nat.testBit_two_pow]; simp

theorem UM_iff (n : ℕ) : UM.testBit n = true ↔
    ∃ x < 73, ∃ y < 434, ∃ z < 613, x * x * x + 2 * y * y + z * z = n := by
  unfold UM TM sqM
  simp only [omask_testBit, List.mem_range, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, pow_two_bit]
  constructor
  · rintro ⟨x, hx, h1, y, hy, h2, z, hz, h3⟩
    exact ⟨x, hx, y, hy, z, hz, by omega⟩
  · rintro ⟨x, hx, y, hy, z, hz, h⟩
    exact ⟨x, hx, by omega, y, hy, by omega, z, hz, by omega⟩

theorem EM_iff (n : ℕ) : EM.testBit n = true ↔ n ∈ exc := by
  unfold EM
  simp only [omask_testBit, pow_two_bit]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro h; exact ⟨n, h, rfl⟩

theorem rep_iff {n : ℕ} (hn : n ≤ 375565) :
    (∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2) ↔ UM.testBit n = true := by
  rw [UM_iff]
  constructor
  · rintro ⟨x, y, z, rfl⟩
    have hx : x < 73 := by
      by_contra hc
      have : 73 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hy : y < 434 := by
      by_contra hc
      have : 434 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hz : z < 613 := by
      by_contra hc
      have : 613 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact ⟨x, hx, y, hy, z, hz, by ring⟩
  · rintro ⟨x, -, y, -, z, -, h⟩
    exact ⟨x, y, z, by rw [← h]; ring⟩

set_option maxRecDepth 100000 in
theorem exc_bounds : ∀ e ∈ exc, 0 < e ∧ e ≤ 375565 := by decide +kernel

theorem set_eq : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} =
    (exc.toFinset : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨h0, hn, hr⟩
    have hb := bit_of_eq chk1 (j := n) (by omega)
    rw [Nat.testBit_or, Bool.or_eq_true, ← rep_iff hn, EM_iff] at hb
    rcases hb with h | h
    · exact absurd h hr
    · exact h
  · intro he
    obtain ⟨h0, hn⟩ := exc_bounds n he
    refine ⟨h0, hn, fun hr => ?_⟩
    rw [rep_iff hn] at hr
    have hz : (UM &&& EM).testBit n = false := by rw [chk2]; exact Nat.zero_testBit n
    rw [Nat.testBit_and, hr, (EM_iff n).2 he] at hz
    exact absurd hz (by decide)

set_option maxRecDepth 100000 in
theorem card_exc : exc.toFinset.card = 174 := by decide +kernel

end OMA.A275169H1

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  refine ⟨?_, ?_⟩
  · rw [OMA.A275169H1.set_eq, Set.ncard_coe_finset]
    exact OMA.A275169H1.card_exc
  · intro hr
    have hz : (OMA.A275169H1.UM &&& OMA.A275169H1.EM).testBit 375565 = false := by
      rw [OMA.A275169H1.chk2]; exact Nat.zero_testBit 375565
    rw [Nat.testBit_and, (OMA.A275169H1.rep_iff (le_refl _)).1 hr,
      (OMA.A275169H1.EM_iff 375565).2 (by decide)] at hz
    exact absurd hz (by decide)
