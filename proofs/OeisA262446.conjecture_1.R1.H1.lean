import OMAReductions.R_OeisA262446_conjecture_1_R1

/-!
A complete certificate for 4 <= n <= 3000 in A262446.

The prime counts b(n) = pi(T(n)+1) are certified by a windowed bitmask sieve
and population count, all evaluated by the ordinary Lean kernel using decide +kernel.
The five windows cover all required counts through 4501501. Packed integers
then supply and verify a pair 0 < k < m < n for each of the 2997 inputs.

Credit: @Dolcruz

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the notice are written as single quotes, since this repository forbids the
double-quote character.) Changes in this certificate: one triangular point sequence shifted by two, a smaller
sieving-prime bound, five count windows, and explicit additive witness pairs for every
integer in the complete required range. The implementation is adapted from the accepted
proof proofs/oeis-a262999.lean in lefttosolve2/open-math-agents.
-/

namespace A262446Certificate


/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `2300` -/

/-- The prime bitmask of `[0, 2300)`, sieved by `2, ..., 47`. -/
def smallSieve : ℕ := sieveW 0 2300 (List.range' 2 46)

theorem testBit_smallSieve {i : ℕ} (hi : i < 2300) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 46, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 2300 → p ∈ List.range' 2 46 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 46, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 2300) _ hall h2, zero_add]


/-- The primes below `2300`. -/
def ds : List ℕ := (List.range 2300).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 2300).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 2300 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `2300 ^ 2`. -/
def NMax : ℕ := 2300 * 2300

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


def f (n : ℕ) : ℕ := n * (n + 1) / 2 + 2

theorem count_f (n : ℕ) : Nat.count Nat.Prime (f n) = OeisA262446.b n := rfl

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 10000 in
def L0 : List ℕ := [1,2,4,5,6,8,10,12,14,16,19,22,24,27,30,33,36,39,43,47,50,54,59,62,66,70,75,79,84,90,94,99,102,108,115,121,126,131,137,142,149,154,161,167,174,180,189,193,200,205,217,220,226,235,242,251,259,267,274,282,290,297,306,313,324,329,338,348,358,367,375,381,393,403,414,423,431,440,446,457,467,478,487,500,510,522,531,542,552,564,574,587,596,607,618,630,640,650,662,676,686,697,708,721,734,747,758,775,783,796,809,824,836,847,859,873,887,903,914,928,938,950,968,982,994,1007,1022,1035,1049,1061,1077,1094,1108,1124,1138,1152,1170,1184,1199,1218,1231,1246,1262,1277,1290,1308,1322,1337,1354,1369,1383,1398,1411,1430,1446,1463,1480,1500,1519,1532,1553,1570,1586,1602,1619,1637,1655,1670,1683,1701,1720,1743,1757,1776,1800,1816,1837,1857,1876,1891,1908,1926,1943,1962,1981,2000,2021,2039,2057,2080,2101,2122,2137,2152,2169,2188,2213,2230,2250,2272,2293,2313,2331,2352,2373,2394,2417,2438,2460,2484,2503,2524,2547,2565,2591,2609,2631,2654,2680,2700,2721,2738,2760,2781,2803,2825,2847,2869,2893,2915,2939,2963,2984,3004,3022,3053,3074,3095,3124,3148,3169,3195,3217,3238,3259,3282,3302,3330,3352,3380,3402,3424,3447,3476,3503,3525,3553,3578,3607,3633,3653,3679,3707,3732,3754,3780,3801,3829,3854,3879,3908,3935,3960,3990,4010,4034,4059,4086,4112,4141,4166,4196,4221,4242,4266,4295,4324,4353,4381,4411,4445,4473,4502,4522,4550,4572,4604,4632,4661,4687,4714,4739,4765,4794,4822,4849,4874,4905,4935,4963,4990,5022,5051,5081,5110,5142,5172,5197,5224,5255,5289,5319,5349,5375,5406,5437,5466,5497,5521,5557,5585,5615,5641,5679,5709,5741,5776,5811,5836,5870,5903,5933,5963,5997,6033,6060,6091,6121,6152,6179,6214,6244,6273,6304,6333,6369,6407,6434,6463,6492,6526,6563,6596,6624,6656,6691,6727,6762,6794,6822,6855,6886,6914,6949,6986,7017,7053,7091,7128,7164,7197,7232,7260,7295,7330,7363,7400,7434,7472,7503,7537,7571,7606,7649,7681,7714,7746,7782,7814,7852,7885,7926,7965,8000,8038,8078,8109,8146,8178,8214,8250,8283,8321,8357,8393,8429,8464,8502,8543,8570,8605,8644,8686,8726,8763,8798,8835,8870,8908,8949,8992,9033,9065,9102,9143,9185,9222,9261,9300,9340,9373,9410,9444,9482,9526,9563,9601,9641,9675,9716,9759,9804,9841,9872,9911,9952,9989,10031,10073,10109,10151,10193,10229,10265,10306,10344,10389,10430,10465,10508,10549,10586,10627,10668,10709,10752,10790,10828,10868,10909,10958,10995,11033,11077,11121,11159,11200,11243,11282,11326,11367,11411,11458,11501,11544,11583,11630,11671,11712,11756,11800,11843,11886,11921,11969,12007,12055,12101,12146,12186,12233,12271,12314,12355,12403,12449,12488,12535,12572,12618,12665,12714,12761,12805,12846,12896,12934,12978,13022,13071,13117,13166,13210,13252,13289,13337,13378,13422,13467,13516,13559,13603,13651,13693,13738,13789,13838,13887,13930,13979,14031,14077,14123,14168,14215,14260,14307,14357,14396,14442,14493,14535,14582,14623,14677,14721,14770,14817,14862,14909,14956,15005,15057,15094,15144,15185,15233,15287,15333,15374,15418,15465,15517,15570,15615,15665,15716,15765,15812,15864,15912,15952,16002,16062,16108,16151,16202,16257,16313,16366,16410,16451,16504,16559,16604,16656,16706,16758,16810,16869,16915,16970,17014,17064,17116,17172,17216,17267,17318,17369,17424,17475,17526,17573,17625,17678,17727,17779,17832,17884,17932,17989,18035,18084,18141,18189,18236,18289,18342,18391,18446,18502,18552,18611,18664,18716,18774,18835,18887,18940,18993,19036,19090,19145,19202,19250,19299,19349,19406,19455,19508,19563,19624,19675,19729,19787,19836,19899,19947,20003,20058,20114,20167,20220,20271,20330,20389,20452,20510,20563,20618,20669,20715,20770,20827,20880,20929,20983,21032,21093,21149,21203,21258,21314,21376,21435,21488,21542,21605,21659,21716,21773,21830,21891,21953,22011,22065,22114,22179,22235,22288,22347,22400,22466,22522,22578,22630,22685,22749,22801,22858,22914,22970,23024,23080,23141,23197,23259,23319,23375,23442,23508,23564,23626,23683,23744,23801,23862,23918,23973,24031,24093,24156,24213,24270,24330,24384,24443,24504,24567,24632,24693,24747,24809,24871,24930,24986,25039,25093,25160,25218,25286,25346,25402,25463,25516,25580,25639,25696,25762,25815,25877,25932,25990,26054,26120,26178,26242,26308,26373,26438,26500,26566,26630,26682,26747,26805,26870,26924,26990,27051,27122,27185,27245,27307,27373,27442,27506,27577,27645,27703,27768,27834,27894,27951,28026,28092,28150,28219,28286,28344,28412,28478,28542,28607,28666,28729,28792,28858,28922,28991,29056,29118,29178,29241,29307,29377,29435,29502,29568,29630,29702,29770,29831,29896,29964,30024,30098,30165,30232,30299,30369,30436,30497,30555,30623,30695,30755,30810,30877,30949,31012,31079,31147,31216,31284,31356,31421,31483,31542,31599,31664,31734,31801,31864,31943,32009,32079,32141,32207,32280,32346,32412,32473,32542,32613,32682,32752,32826,32884,32949,33016,33089,33163,33230,33308,33385,33450,33522,33585,33653,33722,33794,33864,33928,33988,34057,34125,34200,34257,34328,34389,34463,34537,34610,34681,34754,34826,34885,34956,35031,35101,35169,35242,35320,35389,35459,35529,35593,35672,35746,35819,35882,35951,36025,36086,36172,36243,36316,36394,36471,36541,36625,36694,36764,36826,36894,36971,37047,37119,37197,37278,37356,37418,37483,37552,37618,37694,37773,37851,37918,37979,38053,38129,38196,38278,38343,38418,38483,38555,38620,38686,38769,38853,38925,38987,39070,39151,39220,39304,39381,39453,39523,39604,39686,39765,39829,39907,39983,40060,40135,40212,40288,40364,40422,40494,40570,40653,40731,40808,40886,40955,41031,41107,41192,41273,41343,41418,41497,41580,41658,41724,41795,41871,41957,42029,42106,42181,42251,42334,42413,42479,42562,42640,42708,42794,42885,42956,43038,43114,43194,43276,43351,43420,43507,43592,43667,43740,43817,43901,43973,44055,44134,44203,44279,44371,44441,44521,44592,44668,44753,44835,44908,44980,45058,45136,45215,45298,45379,45461,45535,45618,45700,45765,45858,45928,46004,46093,46177,46241,46329,46409,46490,46566,46636,46720,46801,46891,46972,47060,47137,47213,47296,47379,47458,47539,47620,47708,47785,47872,47948,48037,48123,48215,48291,48368,48445,48522,48613,48694,48779,48860,48946,49020,49101,49185,49268,49352,49437,49521,49599,49684,49768,49857,49938,50022,50105,50185,50268,50360,50450,50525,50607,50695,50775,50850,50940,51022,51098,51179,51258,51341,51413,51508,51589,51676,51766,51850,51939,52004,52088,52169,52250,52326,52419,52508,52590,52683,52764,52852,52933,53020,53104,53195,53275,53358,53444,53526,53621,53702,53790,53879,53972,54052,54139,54217,54301,54389,54480,54565,54649,54738,54820,54899,54994,55092,55181,55266,55350,55435,55527,55612,55702,55789,55871,55960,56047,56139,56229,56313,56405,56483,56569,56657,56748,56833,56936,57021,57107,57206,57290,57388,57474,57567,57642,57732,57824,57901,57985,58073,58172,58257,58355,58448,58533,58627,58716,58802,58889,58980,59068,59161,59257,59340,59429,59526,59614,59701,59785,59864,59945,60032,60121,60215,60301,60402,60487,60588,60679,60757,60846,60938,61036,61135,61220,61316,61411,61510,61596,61690,61786,61878,61967,62061,62146,62232,62329,62424,62507,62608,62697,62794,62891,62974,63070,63165,63258,63348,63445,63544,63634,63734,63828,63911,64019,64103,64189,64282,64386,64471,64558,64655,64752,64844,64940,65030,65121,65219,65308,65407,65503,65599,65697,65793,65894,65989,66080,66168,66263,66371,66465,66550,66645,66734,66829,66920,67015,67113,67209,67300,67391,67489,67585,67679,67775,67865,67959,68054,68156,68247,68344,68443,68551,68634,68739,68834,68937,69036,69138,69222,69321,69410,69518,69613,69707,69810,69912,70006,70106,70194,70296,70396,70496,70584,70683,70784,70885,70983,71073,71176,71262,71359,71454,71546,71649,71748,71856,71962,72061,72164,72254,72340,72436,72538,72641,72737,72835,72940,73043,73148,73249,73339,73441,73539,73633,73730,73840,73931,74028,74128,74223,74331,74433,74535,74627,74718,74816,74916,75023,75121,75218,75315,75405,75504,75603,75709,75812,75917,76019,76118,76214,76316,76417,76530,76625,76733,76832,76919,77026,77113,77217,77316,77412,77517,77617,77712,77818,77918,78018,78118,78219,78326,78433,78531,78639,78747,78844,78944,79055,79168,79268,79372,79478,79581,79685,79791,79884,79995,80105,80206,80306,80414,80518,80619,80726,80826,80923,81032,81133,81237,81339,81433,81542,81644,81752,81856,81958,82062]

set_option maxRecDepth 10000 in
def L1 : List ℕ := [82171,82266,82364,82469,82573,82672,82781,82886,82980,83080,83194,83294,83398,83504,83616,83718,83820,83932,84045,84143,84246,84366,84472,84573,84672,84780,84885,84980,85095,85202,85320,85432,85535,85633,85747,85849,85962,86071,86181,86288,86401,86506,86623,86731,86838,86944,87056,87151,87268,87365,87469,87573,87679,87793,87899,88011,88125,88233,88343,88447,88553,88654,88765,88869,88979,89079,89186,89292,89412,89514,89624,89732,89849,89963,90071,90183,90307,90419,90529,90635,90747,90856,90961,91065,91177,91288,91404,91524,91638,91751,91865,91972,92089,92201,92311,92420,92533,92642,92755,92858,92968,93073,93180,93286,93391,93495,93601,93712,93832,93951,94062,94181,94285,94394,94505,94612,94724,94842,94944,95056,95173,95275,95376,95477,95594,95711,95821,95930,96045,96152,96272,96392,96510,96615,96716,96844,96951,97075,97188,97296,97413,97519,97651,97763,97878,97996,98105,98225,98325,98436,98551,98661,98778,98892,99005,99125,99244,99358,99465,99579,99687,99803,99916,100026,100144,100261,100373,100489,100595,100712,100836,100949,101058,101165,101286,101403,101504,101643,101756,101868,101984,102095,102204,102324,102442,102546,102668,102784,102904,103028,103145,103254,103364,103479,103587,103706,103819,103938,104067,104171,104291,104407,104523,104647,104758,104877,104993,105108,105222,105339,105458,105586,105710,105830,105934,106051,106175,106289,106402,106524,106632,106756,106885,107021,107146,107254,107369,107484,107591,107713,107832,107952,108081,108179,108288,108402,108518,108638,108757,108879,109007,109121,109236,109366,109492,109625,109741,109864,109978,110097,110213,110334,110464,110573,110702,110817,110934,111073,111180,111298,111418,111553,111669,111800,111913,112028,112139,112268,112386,112491,112627,112756,112873,113001,113121,113237,113355,113491,113612,113742,113863,113987,114097,114216,114340,114464,114602,114725,114848,114975,115094,115226,115340,115465,115582,115698,115813,115947,116061,116181,116304,116416,116531,116655,116780,116905,117033,117152,117261,117386,117515,117643,117759,117888,118002,118139,118260,118398,118505,118628,118757,118885,118994,119120,119255,119378,119498,119623,119741,119866,119985,120111,120228,120343,120483,120591,120709,120846,120965,121088,121208,121352,121493,121608,121732,121854,121987,122100,122224,122347,122476,122602,122728,122854,122986,123118,123245,123367,123499,123640,123765,123872,123995,124114,124247,124374,124502,124625,124752,124882,125017,125151,125263,125391,125510,125631,125759,125907,126042,126166,126284,126421,126548,126685,126814,126941,127050,127189,127315,127430,127564,127693,127817,127946,128084,128218,128357,128470,128599,128728,128860,128987,129106,129240,129366,129490,129620,129744,129874,130005,130131,130257,130385,130514,130640,130764,130903,131034,131158,131282,131425,131567,131698,131838,131965,132088,132215,132329,132447,132583,132711,132841,132972,133099,133232,133368,133498,133634,133768,133902,134036,134161,134290,134419,134556,134683,134821,134949,135089,135222,135344,135480,135618,135754,135889,136014,136152,136278,136399,136538,136664,136814,136952,137088,137222,137361,137489,137614,137735,137860,137991,138135,138266,138406,138540,138670,138805,138948,139083,139221,139351,139484,139624,139772,139907,140033,140165,140293,140431,140573,140697,140838,140967,141104,141239,141382,141513,141657,141789,141920,142049,142177,142311,142438,142580,142720,142858,142995,143137,143280,143404,143542,143670,143804,143958,144098,144233,144363,144496,144629,144767,144910,145048,145183,145329,145459,145591,145721,145872,146003,146130,146269,146411,146537,146677,146804,146930,147063,147189,147328,147460,147609,147755,147890,148019,148162,148296,148436,148573,148719,148867,149002,149139,149277,149414,149570,149699,149835,149988,150131,150266,150404,150545,150672,150810,150958,151093,151242,151389,151524,151652,151793,151935,152067,152210,152336,152478,152609,152754,152891,153035,153176,153310,153459,153599,153737,153880,154021,154149,154279,154431,154564,154704,154839,154989,155131,155270,155411,155546,155681]

set_option maxRecDepth 10000 in
def L2 : List ℕ := [155821,155968,156112,156257,156396,156539,156674,156814,156962,157109,157239,157380,157516,157667,157808,157949,158094,158225,158377,158512,158655,158802,158961,159094,159233,159370,159513,159659,159814,159967,160103,160249,160382,160517,160664,160807,160953,161099,161249,161381,161516,161662,161802,161949,162094,162239,162378,162524,162647,162792,162934,163076,163234,163383,163529,163653,163798,163938,164073,164215,164360,164509,164663,164803,164946,165099,165247,165387,165529,165668,165817,165964,166098,166236,166386,166546,166701,166849,166983,167134,167287,167438,167594,167748,167899,168037,168177,168314,168447,168590,168738,168886,169034,169178,169317,169468,169630,169773,169907,170057,170210,170356,170492,170640,170778,170919,171064,171204,171356,171505,171641,171796,171946,172091,172232,172386,172530,172663,172815,172963,173098,173258,173395,173555,173697,173858,174006,174159,174308,174449,174586,174738,174882,175040,175189,175331,175492,175649,175798,175936,176076,176243,176386,176537,176684,176833,176965,177113,177272,177422,177581,177726,177882,178024,178175,178321,178466,178613,178763,178906,179058,179206,179362,179511,179661,179817,179977,180124,180274,180433,180578,180740,180882,181021,181176,181320,181473,181621,181769,181922,182068,182230,182383,182531,182673,182829,182984,183133,183289,183450,183591,183742,183899,184057,184203,184341,184498,184653,184828,184968,185134,185290,185435,185588,185738,185878,186032,186189,186326,186487,186640,186798,186942,187094,187253,187415,187558,187720,187871,188026,188181,188346,188503,188671,188826,188975,189128,189282,189430,189594,189747,189902,190051,190200,190348,190502,190654,190806,190975,191132,191274,191427,191586,191735,191887,192060,192220,192368,192514,192676,192832,193003,193155,193308,193464,193621,193795,193950,194100,194256,194414,194560,194697,194857,195015,195170,195329,195481,195643,195799,195963,196118,196283,196436,196596,196757,196903,197073,197231,197390,197547,197707,197868,198035,198177,198337,198483,198642,198798,198954,199095,199246,199414,199579,199731,199894,200038,200202,200351,200510,200670,200839,200992,201156,201320,201472,201629,201782,201943,202099,202255,202424,202577,202724,202888,203047,203196,203373,203527,203701,203859,204024,204197,204365,204519,204683,204852,205022,205177,205316,205486,205652,205827,205999,206155,206313,206464,206625,206795,206951,207112,207261,207419,207583,207744,207913,208069,208218,208392,208534,208690,208852,209016,209175,209341,209504,209656,209817,209972,210143,210300,210464,210626,210795,210949,211103,211267,211438,211600,211768,211931,212081,212247,212399,212568,212741,212895,213047,213214,213366,213539,213700,213863,214009,214179,214346,214516,214679,214851,215006,215169,215326,215490,215666,215834,215996,216146,216313,216478,216643,216817,216979,217150,217312,217473,217650,217811,217963,218121,218293,218443,218619,218781,218939,219105,219259,219430,219588,219766,219924,220085,220242,220415,220574,220741,220908,221063,221212,221387,221562,221729,221918,222083,222254,222411,222581,222757,222927,223097,223262,223422,223562,223744,223916,224085,224252,224409,224583,224766,224932,225097,225256,225422,225600,225761,225927,226082,226256,226419,226586]

set_option maxRecDepth 10000 in
def L3 : List ℕ := [226755,226918,227102,227272,227434,227602,227762,227946,228102,228276,228457,228617,228788,228944,229131,229292,229465,229638,229810,229979,230156,230331,230510,230669,230852,231030,231187,231368,231538,231705,231875,232042,232219,232381,232554,232740,232918,233073,233235,233411,233574,233747,233907,234081,234259,234428,234595,234774,234940,235108,235278,235467,235628,235794,235963,236133,236320,236484,236645,236820,236975,237142,237316,237487,237665,237844,238017,238181,238346,238519,238701,238872,239036,239199,239367,239541,239728,239898,240061,240239,240399,240569,240734,240889,241051,241239,241424,241603,241769,241936,242130,242294,242463,242635,242821,242995,243155,243334,243506,243683,243879,244044,244214,244403,244573,244742,244914,245084,245264,245443,245606,245793,245961,246155,246329,246509,246684,246854,247036,247198,247374,247542,247713,247873,248048,248235,248393,248569,248732,248903,249064,249232,249402,249579,249759,249930,250099,250263,250454,250619,250796,250977,251160,251315,251496,251667,251832,252003,252173,252355,252537,252700,252872,253041,253226,253400,253570,253747,253927,254107,254281,254464,254648,254825,254995,255173,255341,255515,255698,255875,256050,256213,256404,256586,256768,256945,257131,257315,257504,257694,257871,258048,258233,258427,258605,258782,258964,259137,259311,259487,259663,259838,260008,260166,260336,260527,260708,260871,261064,261237,261419,261613,261791,261988,262168,262340,262518,262696,262884,263062,263246,263435,263617,263796,263972,264139,264331,264507,264690,264881,265062,265251,265446,265632,265807,265990,266157,266336,266513,266698,266887,267070,267251,267426,267578,267762,267942,268113,268292,268474,268668,268852,269029,269214,269380,269568,269737,269934,270116,270299,270475,270658,270846,271038,271231,271413,271606,271778,271962,272151,272319,272502,272688,272884,273060,273251,273422,273608,273788,273975,274159,274338,274522,274695,274875,275055,275231,275418,275599,275795,275980,276175,276366,276543,276723,276894,277085,277283,277461,277640,277820,278009,278196,278382,278583,278759,278939,279129,279324,279506,279690,279892,280073,280241,280429,280605,280781,280961,281140,281331,281526,281720,281900,282079,282246,282433,282612,282799,282974,283159,283357,283520,283727,283913,284095,284283,284467,284658,284846,285035,285226,285416,285611,285805,286000,286191,286385,286573,286760,286928,287124,287310,287492,287680,287863,288064,288247,288446,288623,288803,289010,289189,289384,289575,289764,289937,290125,290321,290521,290699,290886,291055,291243,291433,291619,291802,291970,292160,292350,292535,292728,292912,293115,293295,293496,293684,293895,294081,294269,294450,294640,294822,295018,295214,295414,295602,295797,295985]

set_option maxRecDepth 10000 in
def L4 : List ℕ := [296172,296361,296552,296754,296940,297136,297319,297507,297697,297895,298086,298266,298450,298645,298821,299015,299210,299391,299590,299788,299979,300168,300359,300552,300735,300919,301119,301304,301490,301691,301863,302058,302236,302432,302617,302810,303002,303202,303393,303580,303780,303966,304168,304338,304534,304741,304927,305112,305313,305508,305693,305878,306073,306255,306453,306638,306828,307021,307213,307401,307621,307808,307990,308195,308395,308585,308773,308962,309156,309339,309535,309728,309911,310108,310313,310507,310713,310912,311110,311320,311509,311698,311907,312114,312310,312505,312707,312902,313096,313291,313494,313685,313881,314075,314270,314473,314664,314859,315077,315278,315473,315660,315854,316050]

def T4 : List ℕ := L4

def T3 : List ℕ := L3 ++ T4

def T2 : List ℕ := L2 ++ T3

def T1 : List ℕ := L1 ++ T2

def T0 : List ℕ := L0 ++ T1

def table : List ℕ := 0 :: T0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1052672 ds) 0 1052672 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0
      hc0
  have ck1 : chk f (sieveW 1048576 1052672 ds) 1048576 1052672 1448 82062 L1 = true := by decide +kernel
  have g1 : Good f 1449 L1 :=
    chk_sound f _ 1048576 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L1 1448 82062 ck1
      (g0.count_eq (i := 1447) (by decide +kernel) (by decide +kernel))
  have ck2 : chk f (sieveW 2097152 1052672 ds) 2097152 1052672 2048 155681 L2 = true := by decide +kernel
  have g2 : Good f 2049 L2 :=
    chk_sound f _ 2097152 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L2 2048 155681 ck2
      (g1.count_eq (i := 599) (by decide +kernel) (by decide +kernel))
  have ck3 : chk f (sieveW 3145728 1052672 ds) 3145728 1052672 2508 226586 L3 = true := by decide +kernel
  have g3 : Good f 2509 L3 :=
    chk_sound f _ 3145728 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L3 2508 226586 ck3
      (g2.count_eq (i := 459) (by decide +kernel) (by decide +kernel))
  have ck4 : chk f (sieveW 4194304 307198 ds) 4194304 307198 2896 295985 L4 = true := by decide +kernel
  have g4 : Good f 2897 L4 :=
    chk_sound f _ 4194304 307198 (testBit_sieveW_ds (by norm_num [NMax])) L4 2896 295985 ck4
      (g3.count_eq (i := 387) (by decide +kernel) (by decide +kernel))
  have gt4 : Good f 2897 T4 := g4
  have gt3 : Good f 2509 T3 := Good.append g3 gt4 (by decide +kernel)
  have gt2 : Good f 2049 T2 := Good.append g2 gt3 (by decide +kernel)
  have gt1 : Good f 1449 T1 := Good.append g1 gt2 (by decide +kernel)
  have gt0 : Good f 1 T0 := Good.append g0 gt1 (by decide +kernel)
  exact Good.append base0 gt0 rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 3001 := by decide +kernel

theorem b_eq (n : ℕ) (hn : n ≤ 3000) : OeisA262446.b n = table.getD n 0 := by
  rw [← count_f]
  have h := good_table n (by rw [table_length]; omega)
  rwa [zero_add] at h

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => p % 2 ^ w :: unpack w n (p >>> w)

theorem unpack_getD (w n : ℕ) : ∀ p i : ℕ, i < n →
    (unpack w n p).getD i 0 = (p >>> (w * i)) % 2 ^ w := by
  induction n with
  | zero => intro p i hi; omega
  | succ n ih =>
    intro p i hi
    cases i with
    | zero => simp [unpack]
    | succ i =>
      rw [unpack, List.getD_cons_succ, ih (p >>> w) i (by omega)]
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * i) w]

def packedCounts : ℕ := 0x4d2929a39d344326828ccf8e99d8b337ae66944cc699973d32b6e650ccc9559912d31f2e63844c64698b07312e661fb4c332984c73064a606acc01897e8d2fa025edccbceb978532ed725d4bcb9e09723f2e16e5bd24b6e296c4b2d5a65a55cb3e39662d2c98258d2cb0c99601b2bd3657464adce95a2b2b13e55cccaad69543b2a5925450ca7d894e3f2999652cb4a4d29485128d7a51524a1dc942432818a4fcd49eda93c33275824e4e49bea9364f269ee4cd9498f89307f25dde4b5fc960892a8f2522249e5c930c9248d245fe48654900791e8b23a5646e948d1a918cd22e9e4570c8a23912cf222c243f64873290cd1216a6427648431906eb20aca40fb4812e900d51fe9a3f7847e328fafb1f3063e03c7b348f4f11e6be3c7dc78308eef11dade3aff475408e9051cf6a3991c72698e3571c3be382346f8b8ddb31b84636a6c6c918d7c91ac9e3534469a58d1e51a08e33b7c66be8cbef19502323bc63c08c6091893a30ca460d08c05117db62f58c5def8ba61171b62dd5c5ae88b455165ae2c57457f28ae67159ee2adfc55098a89f14e02296ec52178a2bd142be27fa44f4189d0d1377e269644c788976d12bce251a449818919b1207623b6c46b188c13115522245443d2886391096620cdc40e78806f0fdba1f5a43df987a790f2221deac3b23874bb0e67a1c79c383f86f1d0db3e1b06435538691f0cf6a198fc326f863770c41e182d42fa285ddf0b8de16be42cc88581d0ad8e1552429f4852610a1da13dfc271784cb50968a127b42435846ff08afa10ff421428411707f6e0f9241e6e83b53074020e2241b9e835cb068d20cbe418ba8300905d460b53415f282a750528a09f9c133e8250f0472a0888c106081f5b03c1a0727c0da0819cd0308e05b340ab1813e5024ee0445c07cb80e49019d202e0c050b8089d00e5a017240228802ed00312000c3ff647fd3eff7b5fe95bfc757f790fec1dfd323f9af7f1e0fe119fbd43f6fe7ec9efd67dfa77bf4417e728fcb79f916bf17b7e172fc001f7a7bee9e7dbc0fb48df635bebb17d600fa929f4ca3e8d57d064f9e0df3693e61b7cadaf9315f209be3697c570f8801f0a4be09b7bfcef7ccdef413ddd87ba54f71c5ede43db1c7b4f2f670dec86bd8637af70f5c4deb343d5b37aa30f5185e9d63d2fb7a4acf465de879bd04a79f3ef3bade71d3cd90799d0f311de5ce3caf979492f26ade4783c84178f42f1bd9e3273c59e789f8f1119e1ce3c2ed78472f062de064bc02177eccefb0ddf083bd5c77964ef019ddaebbab3773ecee531dc53bb7e376e64eda19dae9bb5337690aecf2dd98fbb276763a4ec441d834bafc375e20eb95dd6cdbacf9758bceaee5d587baa6f7537aea469d4383a7b574e0ee997dd2de3a518748dae8eddd1853a26574382e8451d030b9faf73e08e7959ced7b9d14738cae6f11cd9039a6573376e6449cc36397cb72e1ce5991cade39516728c6e4ef1c989b926172366e444dc83338fc371e26e39c5c6eb38d24718d4e2ef5c58db8a6a71386e2465c439387c870e26e19d9c2e23850d708dce0eedc1863825b70364e0419c02cb7fac6fe16df941beda37d096f8d2deed1bd8337a6a6f364de449bc35377c86ee3cdd999bae1b751a6e8e6dcf41b991372876e3c2dc501b84736fe86de92dba91b6ff36d476d932daff1b5aab6aac6d400da529b45f3681e6cef2d9b3db312b65756c996d90b9b1c1b62de6c442d85e9b065b601c6bf0ed7bb1af22b5d9e6b9fed7149addab5b146b4ecd6711ac933587b6afc2d5cedab4eb55fb6aa96d52d5aa04b536b6a5a6d48c9a8c0b50e06a07cd3e4da778b4e4369b3cd33e5a62934bbc69634d29c9a4e13491e69102d1f79a3a1b469768be8d1529a251b43f9686ced0b11a111b4176681bcd00dd9fcfb3f0567cb0cf6bd9e8bb3c71677b6cece19d48339ee67286ce27d9c02b376b66d84cd8819abe334df66868cce65997c332606637acc45d983c32fd465e64cba59970432d5a6598acb0a595c032adf65476ca67594843286764f96c9c859340325e964a96c92bd9201b23546455cc881190bcb20de64068c7e2d8f73b1e4d63b4ac73e18e29b1bb56360ec69b58cde3192763110c5f918ba8b16b862c1ec55cd8a6bb14366273ac4c018934311c462240c421d87ef30f3e61d3ec382986b330cd661866c2e6d857b30a4e6136ec24a98447307f260ea6c1b058310b0593609d8c112d81d5b030e604dec07458093b00955ffe8bfd517f5dafe165faf6bf35d7e1dafb995f602be9897ce3af9295f112be0017bb72f6d05ec68bd6797a81af4555e770bcc717941af1eb5e280bc29178012ef705ddb8bb8f176c7aecf75d8c4baf0d75952ea9c5d3feba559745f2e8265cf18b9be17331ae5ce5ca66b926971fb2e3625c590b88bd70cd2e0ff5c0aeb7ee96f8aade7a5bbbeb75216e532dc175b6eab6b596d1f2d9ae5b220b61dd6beb2d74d5ad60b58596ac52d4f45a8b6b4f2969972d2885a3f8b453568592d01559f16b3be5672dacdbe59a4eb326965fcacb5d59590b28b564c8ac903590deb1f59639a2c6a258c12b15d56270ac44858770b0c7561492c204582c4b034560192bf9c57e12af9a55ee6abd3757944af0195db92bada57496ae6d55c912b89156ffeadda15b6d2b63e56b5aad4395a3c2b3d95668aacb0559162b19956204ac1cd57e62af4055d6cab88556c22ace3558aaaaf0155912aa92553f4aa5c554722a84f54f6ca9c895340aa5f354aa6a932952152a3a35461ea89dd50f92a16254190a80ed4fd529f1453cf2a77c54eae29cc453870a6e9d4d8d29a90533f8a65d14c712984952f66a5cb54b4f295fc52acaa53694a25293b652644a4a3948ffa917a521e2a419547eda8f4451d54a383946bba8cde5188ea2f054596a8a92513e4a257144692884c50f72a1c91434ca860b50afea13ad4229283c35066ea0a75410428177501d2a01893feb27f454fd929f8dd3ed127d044f8ec9efa13daba7adc4f4949e6fd3c972789d4f0149ddf93b76276654ebc29d52d3a5ca74274e7309cc15393f271f94e2ce9c37d382326fab4de329ba293700a6d764d9e29b14935dfa6b304d5529a84534c7268fd4d0e099f8d33a6266c44cc6e996d532912648e4c80498ded3176262614c3a0985013056a60214bf3497c4d2f4325dfb4bada9735d2e2825bc44b67e96a9d2d12a59a54b230962252bffa57734adbc959612ae5a553b4a9649508529cf253104a5249480d28bfa50f14a0c893f9127aea4eca49c6a936b9268d24c904982292e11257d24a73493c89252d2461a484248f4c91c752349a460a48b06913bd222ea43d44869090b092119a41b24825690265200223f8047dea8f9dd1ef923d74479ea8f1a51df5a3b5d475a48e94d1ce8239394716e8e0cd1bd8a371f46d308d8391abfa34f5468e08cfad19b4a32e2464ac8c6f1189b230b6460588bec11790a2e9345c148b601167a22c66457ce8ad851570a2a60453ba8a5651464a284644f6e89cc11353a262644b32894751247a24054470a88c051141a21fc442d088371102ba1fd543e9687b110f1aa1dae43a58872990e0d21b974360e86a110d03a198e43222862450c032178042df0859b90aec2155a4299e8515909ec2134e425a28492908e12113842160840d907d8a0f2541d4a8386d06ce20d13419248304505ca20b0e415108280904bd208f8410e081fad03b6206e940cce8179d02afa04e9408ee80fe101bea02fe404e4807bd00b0a00d2400ac7ff68ffab9fecc3fca07f748fea89fcd13f8a67ef54fda91fad03f4a87e748fcab1f8d83f0a47df6cfbae1f6d83ecae7d758fab29f4da3e8a87cf28f9a49f2cd3e4987c718f8a99f0d53e0947bf74f7af1eedd3dca87b754f6a61ecd63d8b47af4cf59f9eabf3d48c7a73cf4a79e8df3d0b279f48f3a81e6d13ccac79758f2ab9e4d23c8b678f80f1ba9e2f83c4d67879cf0b69e0ee3c0d477f98efb41deea3bcd8777aceeb81dcf43b90676ff8edc21db083b52a76820ecbc1d9003b10a76038ebc29d70f3ad467585cead21d52f3a962750e8e9de9d3473a59474948e8eb9d1503a1a474194e7f29cf6439dd2739f8e6fa1cd7b399e473200e5ff9cb8b3961672a28e5069c9a039252722a4e4161c7af38e6671b00e3281c5d538aba713ace2329c3f2386fc70c24e1461c21a3832c7047ce0501c02537f546fc80df521be2837b626f50cde639bc4e377986ed4cdd659ba55373c26e5a4dc749b87436fe66ddacdb811b68c36c166d670da949b4b83686a6cf04d99d1b2c2364986c784d8ab1b0e1360dc6bfb4d7c01aefe35d0a6b844d6cd1ad283595a6b0e4d5da1ab36355686a904d4e79a94f351aa6a178d3f31a77234e0069a4cd3189a5b034a7069304d2239a3dc346d268bd8d1451a20d3430a68410d0441a01c33f4467cc4cf5f99e4333b9c67598ce7719c72337e466deccd8319a9433442666b4cc9b198c73309665f5ccbb1996eb32d0665808cac59951a32946650dcc9e219356325d2649d0c8fc191803221864248c81518fb431e7863b3cc73018dec31af86342cc64018c1b3174c62cb4c56118a55313c8625a0c479988893102a61e94c398186ba30c986176cc2b3984fb3091261078c1d6183353057a60930c0ed18165301ee60210c00a97fb12fe725fb30bf2b17de32fae65f3bcbe4297c102f7485ecccbd5b97a4c2f3985e59cbc7f178882f0205de60bb96976ba2ec9a5d77cbab5174f52e9205d0acb9e2973502e5c05c9e8b902171942e2525c2e8b82696fe52dedc5bbfcb74416e102db425b4dcb66796c662d7f85ae44b59416aba2d4a65a788b4ba969042d12e5a0a4b3dc967442cdb25999cb2fb165842ca1859260b214963b92c6a258ba0b13d9620b2c342584ccb061960472bfae57dacaf7c95e842bc30576a8aea215ccc2b8c456fdcadc995b252b57a56938acf49597f2b22e562a4ac1e957cb2aeb655bc4ab3f956152ab5a55514aa721546f2a82054e80a99b152cb2a4be547a8a8c0951102a14a540dca7e514f5929de653a04a70f94db829a9053348a63394bf42972a52cb0a56014a5d293f052638a48b148af2909a51f70a3b61470628d40518c0a2e31455e289f451220a212143c6286ba50bc0a146942252837850568a07d9408e2804c4ff009fac13eec27d0c4f8649edd93d55279da4f2209e0d93bba276ac4ebac9d4313a1e273644e5389c749387b270184debc9ba2936dd26cec4d8309ad2135402699e4d18099fe1339b2665e4cb0c9930931f6263164c49898611305e25ff44be40979892ecd25cc84b81096d092d39259c44b1dc961012bbd256a24abc8954092a1c2536c4a55894799288d2504849ef493a9926f024d1a498cc92e91257124a1e492909220123de2470648c9c91609225b243de486409096120cb240e0480088fd091f4323dc2479ec8f1091dbc23aa6473b08e4191c212378246d688d7a11a942347c467908cbe9191a23160461108bf09177a22e3c45afc8b2f1160822b424551c8a72914802283644ee089b0112fc22530448c888ed1117622230442c8882590fed21f1c43c88876490e6621c24436b086a490ce2219064306885e390b5b215f042a5c851e109d6212ee42464845f9085f2100241e84839f906e420d12418a482e39056820a1a412b8822a903f62074240d0c816b90278204404071480b31010120142400fc7fef8ff7f1fe383fb0c7f308fe061fb583f5307e780fc8f1f85c3ef5c7dc10fb1a1f57a3e99c7d098f9a71f2a83e3d87c490f8381efaa3ddd07b8d0f6bd1ecbc3d7f87ad58f54a1e9d23d2407a158f3d81e6f23cc6079610f26d1e41e3c6d878ad0f0fa1e1383c11877f18ef841de483bb3c77360ee0a1db5c3b55476838ecac1d88e3afc875c68eb371d5b23aa0075148e9d81d3123a4d4746f0e8861d04a39f3073bc8e7191cd783999073048e5b21cab83940c72528e4501c7e638e44719e0e2d91c502388b470f00e1841c2543837c70410e02c1bf9437dd86f898debd1bcd0378046ed60dd511b9f23728c6e2a8dbf91b74a36d2c6d778da981b47e367b46ccb0d93c1b1ce3622c6c1b0d7e21af1a35cd06b690d6731ac48357486abc8d5251a9a0351d46a0e8d3c91a6f634c90696a0d2771a43c3471868ba8d1161a188341b8680d8cfcb19ee033c7067628ce7419c383372c66b70cd1c1998633198660d0cbc9196f032c9065718ca8a1946c3277064c28c934191aa32234641d0c7eb18f3431d38637e0c6a218cae3181c62d78c55d18a24312e0622e0c4091877230d9861890c2c1184d03085060df8c1711823a30320603a0c02117f9a2fdf05f990bedc17d162f8d85ef28bd8a17a7a2f3c05e518bc57177f62ee945da60bb00175522e9705d020b9b3172c42e44c5c600b86d170422df505bbe0b72b16da22da005b160b5e616b342d5245a7c8b4a1168c22d03459da0b368166442cb1459420b232163be2c65458a18b0f21613e2c14058010afb415ed82bc8c57688ae7c15c602b7a456cc8ad53159ee2b2ac56330ac171578a2adf455948aadc155262a92054f98a99c152ae2a430545d0a86a1503c29f3053c28a72a14da829a4053210a5ef14b5a2957852858a4c5148f4290b451f28a38f1468628bf0515d0a26c144322872850bf8a139141d02824c502389ffb13f6c27da04f8d89ecd13cf4278b84ef309dac13ac0274504e6389c7c1385e26f8c4dca89b551360c26ad04d3189a1d133aa266204c9a098ef1313c2612c4c06897c512ee225c784b6e0969b12ca6258484ae38958612a68253c44a528945b1283c24f6c49c68933e125e424ac049358922a123d82467848a6890ff1216e241ac480f08fda11f3823d58478888ebd11cee238a846ee08d9311a98233d8465c88c6f1185422fac45d108b581161222b24454188a3d113f0226a844b08891d111ae2223044228880a10f8421de44399086e910d3e21954430c085d110b30215344284884c410910211204201083ba106ea20cc44179082aa104d22087040e70818b10282203e0405a88074100741ffc03fd507f650fe3c1fb643f4e07e5a0fc301f73c3ec687d4f0fa121f31c3e3c07c390f7ec1eec03db787b360f5f61eaf43d3e07a340f3e01e6ac3cb3879240f1ca1e2743c2d078230efce1de7c3bad877210edc81da843b2d876180ebaa1d6483aa40750c0e9901d21c3a25074060e77c1ce00399f072fb0e5821c9ec391c871fa0e37c1c600389f870fa0e1741c1e0381c86ffa0df7e1bdf8379f06efc0dd701b9f8371d86df60db781b5e8369786cf60d9741b1e0361b86bfd0d7721adc8359906aed0d5561a9b43518869f20d3561a5b83496068f60d16a1a1ec341d068060cf8c19e1033a3067050cd8819a083321066080cb8c1961832a6065150c9ae192883230064270c7d818eb031bb8633a0c60418b183141062480c40a1873c30cd061620c24e183a43055860750c07017fdc2fdc05f7b0be8017c282f6705e950bcb8178742eef85da50badc174d82e7c85cc00b906171282e0605bd40b72416d3c2d8b85adb0b53a169942d14059f00b374166082ca5059110b1ba162742c33058320aff415f082bc00574b0ae2015b6c2b51856620ac62157ec2ae0855830aa8c154342a6a0549b0a8ca1509829f8053bb0a70014d082985052d30a53a149942914051f70a3821464028ad851220a1d6142f42845050530a03c13f9027d284f6a09e5e13bf0276384e9209cb41388c26f584dbb09af81352c268884cdb09950131ac261a04bff0979c12e5425b184b320960412b24254904a5c09462127f024e384993092ac124702474048b3090f0121182407047d708f4c11dc4239e0470d08dba11a9023398464508c181177022d40457308a7e11438226c844a5088ec1110c2208043d90874c10dcc21a004314085b810aa0213b0424a084261079420d5041760828410440206e040af080f01010c200d03fee07f720fe041fa503f1707dd80faf81f4103e5007c500f7e01ee203d9507ac80f4c41e7f83cd20793a0f1a41e1d03c0e077ca0eedc1dc083b51076500ebd81d6883a9d074d80e8f41d07039e1073640e6041caa8391f071ec0e31c1c4e8386a070780e0541bf1837b406f0e0dd601b95836fd06d9e0da6c1b350363f06c1c0d7741ad50357d06aa60d48c1a7b834cc069360d1b81a2103419067d20cf1019cd0336e0667a0cc3c196f032b20650c0c980191703205063b20c6a818bc8314a062380c3dc1864030a1060e60c10c180d02fef05f920be6817b902f4505e2e0bb9c176082e9105cdc0b90c170c02dec05b800b65c16b702d3f05a300b3b4166102c93058ce0b0f8160902beb057800ae5c15b882b45056320abcc156702a9d054e80a930151302a00053aa0a6b014c18295a0526a0a4301470828be0512a0a1a014210281904fea09f4413d38277d04eb209cbc1382826e004d6e09a4013388264c04c3e097d012e5825a904b020956c129b0250a049c809308124e8247c048a8090b41203023e10476e08e3811b4823490464008bd41166022a60450608978111d82216043dc0871010ce8217a042be084d81088020ed041920829410408205b04074080580ff901fd203f5a07e380fb301f4003e3a07bd80f6681eac03d0c079980f2101e2203c02077840edb01d9303ae20753c0e9801d0a039d00730c0e5101c7f038b8071000e0e81bfc037b006ecc0dc681b690369406c940d8101ae60358e06a980d4501a6a0348e0688c0d00019e0033880668c0cbf0195c0327e064880c83818e10317a062800c40818640308c0608c0c04017e902f9605eb00bc88176d02e9605cb40b87816ee02d9805acc0b480166d02c9a058bc0b04815ef02ba2056d40ac88157902ab4054f40a8f014ff029ca0531c0a5481487028d0051340a1a01416027ec04f6409dd8139e026fc04d8c09a3813290261404bc4096b012ba0253a04a0c09350124f0246a0486008fe011dc0238c046a808cb01179022ba044ec088e81101021c80431c085501092020fa0419008230102d0202003fd807ed80fc201f5403e5807bc00f5f01e8803c9c078700ef501db203b10075500e9401cf60397c072280e3101c2e037e806f080dc501b5e0365006bb80d6001a94034d0068c00d02019cc03348065d80ca601922031ec063080c4c018680305c060100bed0179c02ef005d400b93016f602d8c05a680b350163e02c24057980add0159002ac8055080a8c014f002978052380a310143e0281404f9809dc0138e026d004ce00986012e20256804a2809300123602424047a808e001194022d804528088c010f2021a0042c8084a0106a020800404807f700fca01f4003de807aa00f2e01e1803ba0076300ea801d0403968071800e1001bc0036e806cf00d7001a9403498068600cee0199403298064200c64018880308805fc00bde0177002e4005b700b4c0165802c18057600ace0156402a50053900a54014700285004fd009dc013780267804c20095e01280024900480008e401190022a004460086a01094020c8040b007fc00fbc01f1003d60079000ed801d5003a00072400e1c01bb80369006b600d3c01a2003380065200c70018780307005ec00bac016f002d10058800ae40157002a40052c00a28014000276004d40097c012a0024b0047c008d001140021e004260082800ff001f4003ce0077800e9801c90037c006e000d7801a70033c0064c00c48017d002ee005bc00b30015c002a40052400a20013900264004a400910011a002240042c0081800fb001e4003ac0071000dc001b2003340064000c10017a002d00057000a70014200268004a8008e001120020c003f00079000e6001b0003300063000bc00168002a0004f000960011800210003e00076000d800190002f000560009c0012000210003c0006c000c00016000260004000070000c00014000200003000050000800008000080000

def countValue (n : ℕ) : ℕ := (packedCounts >>> (19 * n)) % 524288

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 19 3001 packedCounts := by decide +kernel

theorem b_lookup (n : ℕ) (hn : n ≤ 3000) : OeisA262446.b n = countValue n := by
  rw [b_eq n hn, table_packed, unpack_getD 19 3001 packedCounts n (by omega)]
  rfl

def packedWitnesses : ℕ := 0xbad0c3bb5048b9f127bb106fb7220dba90b9ba70c2bad06db8b17fb93148ba60a2b89179ba806dba508ab990faba407cb60224b9b0ceb93108ba304ab6b1e2ba005cba102fba002fb9d05eb9908bb9808ab7d15eb9905db9a032b691b9b93087b97030b9207ab52210b8b0b7b9302fb8f06db8c08ab90031b8f032b1d2bbb88089b8c034b561d0b800bfb89030b87047b69155b6d136b8206ab790c9b152b1b481e8b7c089b740d3b780a0b7d049b7c04ab750a0b7806bb7706cb700b5b78031b63112b5f128b75031b50178b73030b71048b5c119b4d172b6e046b59119b630bfb68079b59103b6a031b68046b600abb67030b6207bb6502fb4c12fade2f7b4b128b331acb5b086b520dab59086b58087b38178b5b02eb5607ab4e0c9b02258b4c0c9b480e4b5206cadf2c3b52049b4e07ab5102fb4f047afb24fb3d0fdb48088b4c031b4905bb3013ab44087b35109aee261b2a147b350f2b0020fb27146b41048b4102eb26139b360b2b3e030b3c047afd1f8b3a045b2c0e0b3606ab3605ab34069b250fab32069b2b0b3b3105bb32031b18134b2a093ac429eb2e02fad026db28079b19102b2805ab2902eaba2a7b21093b1310ab0c134b1e091b140ebb2005aac3270b1b086b1b078b1d047b0e0ecaec1b2b1806cb07109ad3213ae21ceb16048b01116b1502fade1cdb12047b0c092b0c086afc10db0e049b0a078b0a068b040a6af8105aa4288ae616ca5436dad51b9b0602ca822e5b0402eaf60d7af10f8a73306af70b0aff02eafb067ac91c3af40a8adc155ae7107aec0d8af2092af406aae80e0af206aaf402e9cd46aaf005ba9b24eae60bbaef02faee02eadc0f7ae10c6ae6085ae8058ae5077ae802eadd0bbac1177ade09dae3048ae105aadd083ac9128abd16aadf02eade02eacc0f6ad9069a9221baaa1adad8046ad802eaaa19ead3069ad4046a7925eab3158ac70c5ab314cac10e7acf02fac20cea79244acc030aca047aca030aac145a7a22cac5058abf09bab70ddab010aa9619dabf067abc084a5d276a9e15dab20cba8e1a7aa1139ab20aea98162aa3118ab802eaa90dca6b21faad0a5aaf084ab0069ab202faae067aaa08fa731e2aae02caac045a8e14daaa048a8f13baa902fa9f0b0aa009ba751afa741afa312a6aa302ca8912ba9e069a9a090a9f02fa8d0f4a4c231a2d299a98067a8e0cca5f1d6a9802ea96047a880daa8f090a8d099a890b6a92030a6e165a8e058a571cba8808ba6916ba89066a84099a8309aa571b0a8802da4f1cba5c18aa82069a810699fe2d9a710f4a710eca7f046a7a085a7e02fa740afa31216a7409aa700b7a6e0c0a7208da76043a6e0a3a6e099a70074a7302da2e1faa70044a6e057a371c7a6d046a57113a6c02da6b02ea6a02ea5e0bea41174a6702da560e8a62065a560d8a60066a550d0a5d073a4b10aa4f0e7a241cfa530b5a291b0a5a043a55082a58045a55066a41110a3c12ba4f08ba51066a480bda5202ea4e064a4f043a4e042a4e02ba4b055a48073a3b0e8a34112a47056a2e12da3c0bea42073a1918fa43043a330e9a3b09aa3c082a2911ba3f02ea3e02d9ca29ca39066a290f8a38056a1e133a3802ea260f0a31080a220ff94f3bea3302fa30057a2c081a260b7a270a1a260a2a260989b729fa2b02da29045a0b142a1a0d6a26045a1c0b4a2502ca1f080a21059a170bda110e59d3217a1c062a1a0719f6172a1b043a120ab9fb147a170579bc24da1702da080d5a0a0bda0b0ab9bc23ba030dea10043a0f0429de1a39e0195a0708ba040a0a04095a0a02da0902c9fa0d5a05054a0602b95d3279f10fb9e812f97b2cf9fe065a0002b9ff02f9fd0439812af9f80739f20aa9fa02c9dd1369f009f9f702d9e40f49f007e9ec0a09f20439d414195a2f89e00e79ea0809ba1af9ea0649ca1579eb02c9cc1419e902c9e50659e60439782819ce1179e00749e20439e005799c1f39d30ce9da0809d907f9d30b39d409f9db02b9d30969d70539d50659c50f29c21009d502d9d20549c50d49cd07e9cf0549aa1699cc0659a51789ca0639c707d9cb02c9c30939c902d9af12099f1729c602b9b70d39be0899c20419b70ba9bd0729bb07f9bf02d9bd0419bd02c9ab0eb98a19b99d1369b209294f26a9a70e39b306599414c9a20f19ac0969ac08b9a50c399d0f79af02f9ae02c99d0e09ab0419ab02997e1829a902c9a802c9a406299a0c09651d89a402b9671c89950c99a00429970a599f02a99d0419910c099b0439621bb9900af9890e199406f99604099602b99404399402b93723d9870b997712299002d98b06f98808898d02c9820af98309d9810a79022bd95918d97f09c97a0c09770d097b0a69810549441cd98102c97d06196512097d04197d02b9700bf96d0cf97a02c97803f97802a94d17597405394f16097006f97204096d07c9431889251fe96908796808696d02a96c02a9600b796606f9550f996406e96505394614196502b9610619620429560be95d06d8f027695b06d9241bb95d02895c02d95b0299570629111f195802b92b17e9191c695502995402b95105394f06195102b91c1a09151ba93910294509d94906294806093111993e0b793d0b992415194405394107094402a9320e59410439261239330c693f02d93e02a93906e93c0299300b48f71da92b0cd93605291514993206d9230ea93402b9210e98fe19d8c825b92d06292808f91b0ef92c04291a0e891a0e192a02990116591e0aa91f09990813390e10a91e0839110e892103e8d32019100db91c05e91d03f91a06091c02891b02c91a02b91407a9030fd9150538c720390d09a91205191302b9110409060b390d0618ff0da8eb14c8e51648f410f8c61de8fe0bb9080408e514b90603e9060278f40e28ff07a90203f8f90a390004290002d8fe0408f907a8ed0da8c61a28f706d8f308e8ef0aa8f30788f10848e90c38f00788e60c98f30298e10df8da1078f00288ed0528ea06c8de0d18eb03f8eb02a8e903e8e90298e80298e008d8db0b38991f38592b08e302a8e00508e10298d809988a2118da06d8c01298d70788da03f8d90408d70518d00968d306c8b01568d205e8cc0958951bd8b51288d102b8d002786125c8ce02a8cc03d89a18c8b90e68c80518ac1278c703f8b60de8c40538c205d89118f8aa10f8bd0778be05e88a19b8bb06b8bb05e8bd02b8b806b8bb02989f11b8b704f8b80288a30f188f15887b1ab88418189811a8ad0758711c18af03e8aa0758a708b8a906a8ac02889b0d688d12589f0a88a703e8a008c8571f58a403f89a0a68a302989909d89809d8551e689d04e89d03e89807588f0be89a03e8950768990288920818132928880c78930508551b98721388870ae89102988a0808850a78830af88d02c88707588706a88a02986c12388802b8870288860298740da88105b87a09d88202788003d88002987908281b23187d02b87c02887a03e87a02785713a87207e86f09381123687304d87006987302a8660b386c0758630bc86d04e84b14086d02985f0bc86805a86606785f0a48640687ff23e86503c85d0938491178580ac85d07485c07585f04085e03d85c04d85b04e85905c85408784b0cc8520888381308570278480c585007683014485302a8460b682a1518460a584808984d03c8430a48420a48400ac83b0ca84109184108883b0b484602983d09284402882e0f083d07583809b83b07481814f83e02a83d02982410183b0287f31ce80418b83505a8290c182e09183502983105c83302883202882f04b8270987f31a680415c82c03d82309a80f11882308780f10d82703a82603c80b11381b0a38190ab82203d82103c81f04b7d11e881e03c8051078190698110ab8040fb81705981902781604d7e019081503f81403d80f0727f312a80b0878110268040b180e03c80807d7f90e87d618b7d518b80407c7e214b80604c7fc0a97e911a80403c7622c67f90a180004d7d216e7fa07c7f50a07f807c7f80727fa04d7fb0287f407b7ea0c67f30707dd1097f503c7f20587e10df7db0fe7e70a87e60a87ee04c7ef0297de0cc7e40977e607b7eb0277bb16c7e90267e80287e70257e20657e403b7e40287d10da7c91047e003c7de04d7df0297d20b07c90e77cf0b77d00a87d804b7961b77d604d7c40e17d305b7cf07b7d00667d104d7d20277ab1427d00277bd0d77cc04d7cb04c7cc0277ca03b7c507176022c7a612e7b80c37be08c7c50297bf06d7ad0ee7c20257c00397c00257be03a7b608c7bd0257bc02877a1ad7a90d17b90267b307079c10b7b10707aa0a77ac08d7ad07a7af0597af04b7ab06f7ac0577a20ae7970ef79c0ca7921007aa02a7a406f7a207a79f08d7a503a79d08d7a40287a302779d06f7a003c7a002879708b79b05679707978a0d679b0267890d076e15579802679206f79305879502777810e78a0957631657910287830b478a06f78c04978d02578a04c78607078804a78108c78604a76014275d14b78205875c14676f0e078103b77908a7800267720b277e02677409377c02477706377903a77506676a0ba77603b77404b7710637740257431657720247710257600c775a0e675210b76c03b76b03b7680577610927620827620787650497630577630497640277520cb75f05676003973714675808275906e75906374f0af74f0a875407674e0a075802674b0a975007475105f74d07f73d0e87460aa71618c74f03a73310974e02674d02874b03a7420907330ed74902671516d73d09874602574106173a09874302574202574102673a07572a0e172310273906073c02573407f73307f7380397320777340557350376bc24171f0e372d07673103a72709870d1286e81b172c04772d02372c0257290477150e172704972604972702770511f72502772303772203971909170a0ec71907e71f02471906b71409071a0486c71d77140767130756ff0f571603871206071006971204771203770709f6e31546ff0c870c05670c04870b04870b0396fa0c87070557090257080257070256fe0866c319b6dd1366ff05e6fb07f6f40ac6eb0de6ff0236ec0cd6f50866a31e26fa0376ea0be6f90276f70356f70226da1026f50236f10536f30256ef0536ab1a76eb06a6a31ba5df35d6e70746d40ed6eb0256e605d6e60536e405f6cc0fb6c810a6e40396e40246e30276df0536d90856dc05e6cc0cf6a118767c1f56ac1576cf0a26b412f6c90bd6a81576d20676d60236d40366a315b6b01216ce05d6cd05e6d00236cd0456cd0376c10a46c40866ca0386c60606b60d269715b6a810f69d13b6c30466162a56b20c46a51046bf0476c00246be0386be0246b905f6ac0bd6ab0bd6b60606b60556b50536aa0a96a40c96ae0796b204564e1fa6b10356b10236a20b06af0266ad0386960e669d0b66a705d6a70526a60546a30686a702369e08369b0946a30386a30246a103669808c68b0d867e11469c04769c03969c02569805369a0236980376870c067d0f169106469006568f0656830ba68d0666840a76481a267e0c068c04461721f66e10568b02368a02368902266511c66312068205d6820516840226820366680f067a07a67a07165b11e67c0445d728766d0b46780526670ca64415f66a0ac67702367503666b0916730366660a56650a566a0786491296171cc6600ac66905b6640806500f366a02266902362818466603565c09065f0706620456560a566103565a07665c05b62e14f65d03465706f65408063911264f09765605265504f65007765602465304264d07764908f62e11b64c06562f10e64a06564b05064c03664905063d0aa64108764704364802264305b63f0776400666320c363f05b6370956290e36230fb63906d63e02363a04e63b03463705b63406f6300886380236340516250bd60c12b63204363302262c06e6220af62f03662807762c04162408762a0456140db61e09a6081086280235dc19e60c0e860211161f0626130b361a07c6210215f413761a06361e0215f013b61706361804d6190346100856040ca61206560d0846010ca60b08361203360709160708a60d04c60b0575ff0ae60a04d5dd1415fe0a260406d5fe0955e610e5f70b460304f5f10cc6020435f80945f609b5fd05b5e60e957922d5db1105ed0b35f80585f506b5f60585f107e5f504e5f305a57b2135f30445d210b5f20345f20225e80845da0d25ef0225e70735ed0215eb0355e90405e10825ae1655e007b59a19b5e10615d50b05e00585cb0dc5d30ab5e10225df0355db0585dd0345dc0345891ab5d307a5ce0985d20735d60415d50405cd0845ce0745c50ac5d30225ce0595ca0745cf0345ce0335b70d65cb0415ca0425cb0215392395c70405c504e5c00735c006a5be0715c40235c20315ae0c55c10225c00205ad0ba5bd0355b507b5b70605ad0a25a50c95ac09c5b80215b70215931085b005f5980e95ad0685ae05653b1fa5b001f5ad0405881145ad02058f0ee59b0ac5a903057314d5980ad57d1235a60215a204c5a40225a302159e0555a101f5a002159e03259408759b03f59407859506858e09559803258b09c59702258c08758d07956d11659004b5730f558f04058e04058d04058b04c58109558a04158904158307158405f58703258702258602258403257e06857c06f57a07658003157f0315700a45660d357706557b03254913a5680b557902054713656d08456d07e5650aa57402057302256c06751e19c56c05456f02156c03e56d02056c02156406e56008456803256802056702056601e5540ae56005456203254d0c455e04855f02f55309055507d55d02155c02155b02250a1905430c855305c55006d54b08b4e31e355401f55203155202155101e54d04b54d04054c03f54706554a03e54506454903254902154504751b12154601e54005f54402054104054202254102053e03d5250d853b04853706453b02f53a03053a01e5350534ea18753603153602053105253303153103d53202152f03c52707b52f01f52e02152507452c01f52506452a02252107352802052701d5260215250205140a65220314f512051f03d52002251f02051c03d51c03051c02151a02f51a01f51901e51206351701f50c08051402f4fa0d55020aa50d05a5100305080724fe0aa4f40d550108d50b02e4df11b50a01f50902250603b50503b4f30b44fb08150005350103d50003d4fd05244a2544ff0204ef09d4fc02f4f60624fb01e4b51654f802f4c21394f20594ee0704f402f4f10464e60924be1324f101d4f00224ec0464ee01f4a11774ec01e4eb0204e70474e901e4e50464e503b4ce0ca4e402e4e00514d50974d807e4d00a84dc04f4db0504c00e14d904f49d1504db01f4d60504d703c4d50474d701f4b40f04d50204d10474ca0774d003c4d10204b50d34cd0394cd02c4c80584c50694c70514c50584c50504c702e4c701f4a60e64bd06c4ac0c54c301c4c201d4ba0684be03b4b109547c1554980fa4bb02f4ad09449210448a11c4aa0934b10604781494b501f4a00b34b00474b003c4a906d4b00204ab04d4ae01d4ab0394a605f4ab01e4aa01b4a20694a50464a40464a601d4a50204a203b49c06749f04649807449109849e02d49905647e0e049904549b01d49a01e49007449106649404449403948e06649401e48f04d48608748a06649001d48e02d48c03c48c03048b02d48b01c48604d48206548801d48404447d07348005548401d48004348102c47d04d47c04f47706c4770654730794720794790384540f547604347404c47304d47601d46808946e05e4031b447102d46607e46707042515e3fe1b346606246605b46704a46a01d46802a46404d46701d46601e44f0b545907c46202c45309245906946001c45c04245a04a45606345c01e45b01b44f07e45405544b08945701b45601e45204344f0544380ca45102c45101d43e0a241213844e01d44407044804b44b01d44107044901d44702c44701d41211d41c0fb44302c44004343c05a43d04a42e0a143e02a43d02a42f08d42e08d43903a4380384360424250a543304b4200b243204243104142907643201c42f03742d0414110d141c09f42b03942107b42b01e42803642901d42801a41f06742502b3d715c41e05a42004042201d41f0363f410041f01a41307a41805141605a41704a40d08441504a40d07941006041601c3d912d39d1b040707e40d05141002c40f02b40c03e40b04040b03740c01a3db10b40703f40006d40801c40602a40303f40501d3c113e3a817540201b3fc0523fd0403fd0353fe01b3ef0893e60ae3f50593df0c23f006c3ed0783f602a3f10503f402b3f30293f30193f201c3e90643f001a3ef01b3ed0293e50653da09c3dc08c3e90273e90193e702b3cd0bd3e601c3e501b3e401a3e10373e102b3d30863d20863ab10f3d80563d605d3db02b3d10703d703c3d603c3ba0c93d30483d20483c80823d401b3cc05e3d102a3d00283cd03f3cf01c37b1593c00813cc01a3ca0293c902b3c901d3c40463c50353c40333c50183ba06e3c301d3c10293c10193bf0273be0273bc0323bd01b3b903d3ba0293b803338510b3af0663a50953b00543920d83b401c3b20283b20193ae03b3ae0323af0183a60633a00803aa03539d08439d07f3a30543a60313a70183a601a39f0563a401d3a301a39d04f39208833617f39706239b03d39a03a39206d39903239504c39703539603339701c38d06739501a39401a39103438806d3850773730be38f01a38e01b38007b38c01736f0ba38803337d07538503c37708838204338302f34f10438103138201b38002737e03037a04a37805237d01a37505a37a0273790263770313770273760283580bf34a0e736e05236507f37003236c04a36d03a35a09c36904b36d01a35b08b36803a35509c36703036801936701935a07336501936401836301a36201936101c35e03135e02735e01a3400b835405c35b01735a01835802734c07335602735502734c06235004134d05034906233b09e34f02334d03134b03934c02534605031c0ef34902734901a34304a30e1083230cb34203a34203033b05c34102533d04233b04933d03133e01833d0193380413190c733a01a33901932907f3260883360183200993000f933103033201933002532d03832f01732805032306732c01932a02532504930f0ab32603031d06732601932501b32003f32202532201931008731f02531b04331605c31107030809331b01931a01831404730d06a31204730a06f31501931401630507930d04630008530a04e30805530e01930d01830206430a02630a0192ff0632fe0633070193010452e90ab2f30823030182ff0363010192fe02e2ff0172f70532f704c2de0b12f80372ec0762f80252ec06c2f60242f60162ec05d2f30232f30172f20182f10182f00162ee0252ec02f2e903e2ea02d2eb0172ea0162e702d2e403e2de05c2b80dd2e50182df0442df03d2e002d2da0532d80582dd02e2d60582dd0182da02f2db0192bb0b12d005b2c20922d70182ba0a72a70d929f0eb2d30162a90cc2c20762c20722960f42c106e2c80432cb0222c703d2c30502c90192a80b12c70172c402d2c40242c10352c102b2c20162b60662c00182b904a2b00722b80432ba02d2bb0162af0642b90162b602d2b70172b60182b103c2b10352b30162af0342a20742ad0322af0162ad02127e0d72a60472a50482a70322a60332a70222a502d2a50242a00432a40172a301729d04129e03329d03429d02c29904229b02c29006628f06629802b29304829801629502c2640da29402229302129003227d08929101528e02a28007328804628a03228c01628b0132850422840422740852770762680a426b09827e04728301728201527c04027805027e02127505527a03227c01427902a27304b27603126009026707427303227103927202a27102a27102126406726f02026f01426d0212690392420c126a02126902126403e25f05526602226502126501526302025107b25e03926101725e02a25e02125e01525a03225205825a02225901f24e05c25403925004b25303225302925301f25301324406924c03e25001524605324903e24c02024c01424205224603824901524303c23906724502024501424202624002f23f02f24101623a04123c02e23e01523704123205623703623a01423901422108623701423203622d04b23401622905423201422a0461fb0d022a03b22e01222d01522c01422902722a01422702722503020d08d22303020b08c22401322102921e03621a04620209721e01e20109421504921c01321a01f20c06320a06721602521303421501c21003b19513d1c010020a04a20f02720e02520b03320a03420d01520703b1f907120a0142070282080141f806620501d20501420401220201f1fe03320001d2000131dc09f1fe0141fb0261e80761fa01f1e307f1f70241f60251f50241f60131f50131f00331f10251ce09f1e20641f00141ef0121ee0131ed0131ec0141e503d1e702c1e70251e80121e70131e501c1e30251e20251cc07b1e101b1de02c1df01e1db0311da0311d80371d603c1db0131d104a1d20411ca05d1d50241d501d1d50131d20241c80521ca0451d001c1bc0701cf0111ce0111cc01d1c00551cb0111c901d1c801c1c00441c30301c60121b50621c00311b904d1c20131c001b1bd0291bd0231bd01b1a20821b70351b80281b40391b801a1b80101b601c1b60121b50121b301c1af0301ad0361ab03a1aa03a1ae01d1ae0131ac01c1a40431a60351a70291a602a1a40301a502419e0421a50121a30181a300e1a101c19904118f06219f01119e01119d01118c05e19b01019a01119901118805e1950221630ae19103018c04119102319201218d02e19001018e01a18304b18d01118503b18b01018901b18901317b05218502018302717d03f18102817f02d18101a18101017f01a17c02617703b16207817c01017b01117901b17602817801117402617302617301f17301716b03d17201016e02615a06916404916e01116304516703016702b16a01016203916303015e04016401f16500e15f03016301115e02a15f01e15f01715f00f15d01815d00e15702f15b00f15801f15900e15801115501f15600f15500f15401015201714b03815001a14c02b14e01814e00f14b01f14a01d14b00f13506214901114800d14003713f03714401811109b13904114200f14100f13803a13a02d13e00e13204413c00f13004413901713900f12206113601713600e12205913400f12504a12a03713100e12d02211c05912902b12802c12c00e12802311b04e12103812701612700c11f03511804812102412201811f02412100f11d02311603a11403d11a02011c00d11103c10f04011900f11701611302611302111500e11102011300d11101511100f10c02610f00e10d01610c01510004210901b1090140f705210800c10501c10501610102510201b1000221010160ff01b0ff0150ff00c0fe00e0f702d0dc06a0fb00c0fa00c0f80150f800c0f102b0f50130e60460f101e0f20130f200c0f00140de04d0ef00d0ed0150e602e0ea01a0e801e0e80170db0410e40230e700d0e600d0e500c0e400d0e300c0e200c0e100c0e000c0de0130de00c0da01d0d901e0ce03f0d60230be05b0d800c0d50180d10260d30180cd02d0cb0300d200b0d100d0d000c0be0450c702c0c20370c00380ca0120c80170c202b0c70130c700c0c40180c00220bc02d0c300b0c00140c000f0bf0110b003f0bc0180bb0170bb0110ba0120b80170b900b0b800b0b700b0ae02c0b30150af0220b10160b200b0ab0270ac01f0af00a0ae00d0ad00b0ac00909b03e0aa00b0a402009c0340a60100a50110a101d0a30100a300a0a200a09e01a09c01e09a02109e00b09b01609a01509a01009a00a09900b09102409201e09600909301408e02209101409200908e01808d01708c01708e00a08b01408a01408b00b08801408900908501808700908600908500a08400908201008200a08100808000907702407b01607b01207c00807b00907900f07900807800707700907500e07500a07400907300907200806802507000806b01906a01806901806c00606801606900d06701206201d06600d06500c06201406400706300906200806100706000705f00805d00c05b01005b00c04603405a00705900805800705101b04c02205500805400705200c05000f04d01405000704b01304e00504901404c00604900f04801004900704800804700504600604400b04400704300704100904100403e00e03e00a03d00a03a00f03c00603b00603601203900603800603600a03500a03200f03400503000e03200803100402c01002f00302c00c02d00502601302b00502900802900402700802700402600502500402400402300502000a02100501f00601f00401e00301d00501c00401b00301a00401900301800301600601600401500301100901300301200301000500f00500e00500d00500c00400c00200a005009004009002008002007002006002005002004001003001

def pair (n : ℕ) : ℕ × ℕ :=
  let v := (packedWitnesses >>> (24 * (n - 4))) % 16777216
  (v % 4096, v / 4096)

def checkPair (n : ℕ) : Bool :=
  decide (0 < (pair n).1 ∧ (pair n).1 < (pair n).2 ∧ (pair n).2 < n ∧
    countValue n = countValue (pair n).1 + countValue (pair n).2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem pair_checked (n : ℕ) (hn : 3 < n) (hN : n ≤ 3000) : checkPair n = true := by
  have checked00 : (List.range' 4 50).all checkPair = true := by decide +kernel
  have checked01 : (List.range' 54 50).all checkPair = true := by decide +kernel
  have checked02 : (List.range' 104 50).all checkPair = true := by decide +kernel
  have checked03 : (List.range' 154 50).all checkPair = true := by decide +kernel
  have checked04 : (List.range' 204 50).all checkPair = true := by decide +kernel
  have checked05 : (List.range' 254 50).all checkPair = true := by decide +kernel
  have checked06 : (List.range' 304 50).all checkPair = true := by decide +kernel
  have checked07 : (List.range' 354 50).all checkPair = true := by decide +kernel
  have checked08 : (List.range' 404 50).all checkPair = true := by decide +kernel
  have checked09 : (List.range' 454 50).all checkPair = true := by decide +kernel
  have checked10 : (List.range' 504 50).all checkPair = true := by decide +kernel
  have checked11 : (List.range' 554 50).all checkPair = true := by decide +kernel
  have checked12 : (List.range' 604 50).all checkPair = true := by decide +kernel
  have checked13 : (List.range' 654 50).all checkPair = true := by decide +kernel
  have checked14 : (List.range' 704 50).all checkPair = true := by decide +kernel
  have checked15 : (List.range' 754 50).all checkPair = true := by decide +kernel
  have checked16 : (List.range' 804 50).all checkPair = true := by decide +kernel
  have checked17 : (List.range' 854 50).all checkPair = true := by decide +kernel
  have checked18 : (List.range' 904 50).all checkPair = true := by decide +kernel
  have checked19 : (List.range' 954 50).all checkPair = true := by decide +kernel
  have checked20 : (List.range' 1004 50).all checkPair = true := by decide +kernel
  have checked21 : (List.range' 1054 50).all checkPair = true := by decide +kernel
  have checked22 : (List.range' 1104 50).all checkPair = true := by decide +kernel
  have checked23 : (List.range' 1154 50).all checkPair = true := by decide +kernel
  have checked24 : (List.range' 1204 50).all checkPair = true := by decide +kernel
  have checked25 : (List.range' 1254 50).all checkPair = true := by decide +kernel
  have checked26 : (List.range' 1304 50).all checkPair = true := by decide +kernel
  have checked27 : (List.range' 1354 50).all checkPair = true := by decide +kernel
  have checked28 : (List.range' 1404 50).all checkPair = true := by decide +kernel
  have checked29 : (List.range' 1454 50).all checkPair = true := by decide +kernel
  have checked30 : (List.range' 1504 50).all checkPair = true := by decide +kernel
  have checked31 : (List.range' 1554 50).all checkPair = true := by decide +kernel
  have checked32 : (List.range' 1604 50).all checkPair = true := by decide +kernel
  have checked33 : (List.range' 1654 50).all checkPair = true := by decide +kernel
  have checked34 : (List.range' 1704 50).all checkPair = true := by decide +kernel
  have checked35 : (List.range' 1754 50).all checkPair = true := by decide +kernel
  have checked36 : (List.range' 1804 50).all checkPair = true := by decide +kernel
  have checked37 : (List.range' 1854 50).all checkPair = true := by decide +kernel
  have checked38 : (List.range' 1904 50).all checkPair = true := by decide +kernel
  have checked39 : (List.range' 1954 50).all checkPair = true := by decide +kernel
  have checked40 : (List.range' 2004 50).all checkPair = true := by decide +kernel
  have checked41 : (List.range' 2054 50).all checkPair = true := by decide +kernel
  have checked42 : (List.range' 2104 50).all checkPair = true := by decide +kernel
  have checked43 : (List.range' 2154 50).all checkPair = true := by decide +kernel
  have checked44 : (List.range' 2204 50).all checkPair = true := by decide +kernel
  have checked45 : (List.range' 2254 50).all checkPair = true := by decide +kernel
  have checked46 : (List.range' 2304 50).all checkPair = true := by decide +kernel
  have checked47 : (List.range' 2354 50).all checkPair = true := by decide +kernel
  have checked48 : (List.range' 2404 50).all checkPair = true := by decide +kernel
  have checked49 : (List.range' 2454 50).all checkPair = true := by decide +kernel
  have checked50 : (List.range' 2504 50).all checkPair = true := by decide +kernel
  have checked51 : (List.range' 2554 50).all checkPair = true := by decide +kernel
  have checked52 : (List.range' 2604 50).all checkPair = true := by decide +kernel
  have checked53 : (List.range' 2654 50).all checkPair = true := by decide +kernel
  have checked54 : (List.range' 2704 50).all checkPair = true := by decide +kernel
  have checked55 : (List.range' 2754 50).all checkPair = true := by decide +kernel
  have checked56 : (List.range' 2804 50).all checkPair = true := by decide +kernel
  have checked57 : (List.range' 2854 50).all checkPair = true := by decide +kernel
  have checked58 : (List.range' 2904 50).all checkPair = true := by decide +kernel
  have checked59 : (List.range' 2954 47).all checkPair = true := by decide +kernel
  have hi : (n - 4) / 50 ≤ 59 := by omega
  generalize hq : (n - 4) / 50 = q at hi
  interval_cases q
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked20 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked21 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked22 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked23 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked24 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked25 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked26 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked27 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked28 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked29 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked30 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked31 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked32 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked33 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked34 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked35 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked36 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked37 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked38 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked39 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked40 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked41 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked42 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked43 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked44 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked45 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked46 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked47 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked48 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked49 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked50 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked51 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked52 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked53 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked54 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked55 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked56 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked57 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked58 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked59 n (by rw [List.mem_range'_1]; omega)

theorem positive_of_pair (n k m : ℕ)
    (hk : 0 < k) (hkm : k < m) (hm : m < n)
    (he : OeisA262446.b n = OeisA262446.b k + OeisA262446.b m) :
    0 < OeisA262446.a n := by
  unfold OeisA262446.a
  apply Finset.sum_pos'
  · intro i hi
    exact Nat.zero_le _
  · refine ⟨k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    apply Finset.card_pos.2
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hm⟩, he⟩⟩

theorem positive (n : ℕ) (hn : 3 < n) (hN : n ≤ 3000) : 0 < OeisA262446.a n := by
  have hc : checkPair n = true := pair_checked n hn hN
  have hp : 0 < (pair n).1 ∧ (pair n).1 < (pair n).2 ∧ (pair n).2 < n ∧
      countValue n = countValue (pair n).1 + countValue (pair n).2 :=
    of_decide_eq_true hc
  apply positive_of_pair n (pair n).1 (pair n).2 hp.1 hp.2.1 hp.2.2.1
  rw [b_lookup n hN, b_lookup (pair n).1 (by omega), b_lookup (pair n).2 (by omega)]
  exact hp.2.2.2

end A262446Certificate

theorem OMA.solution : OMA.R_OeisA262446_conjecture_1_R1.H1 :=
  A262446Certificate.positive
