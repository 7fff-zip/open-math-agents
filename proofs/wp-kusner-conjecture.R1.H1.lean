import OMAReductions.R_wp_kusner_conjecture_R1

/-!
# Kusner's conjecture for the Manhattan distance in dimension 3

An equilateral set in `ℝ^3` with the `L^1` distance has at most 6 points
(Bandelt, Chepoi, Laurent 1998). The proof below is self-contained.

1. For `x ∈ ℝ^3` put `g0 = x0 + x1 + x2`, `g1 = -x0 - x1 + x2`, `g2 = -x0 + x1 - x2`,
   `g3 = x0 - x1 - x2`. Then `g0 + g1 + g2 + g3 = 0` and
   `l1dist x y = max_k |g_k x - g_k y|` (`g_le`, `g_eq`).
2. Let `r > 0` be the common distance, `m_k` the least value of `g_k` on the set and
   `w_k = (g_k - m_k) / r`. Then `w_k ∈ [0, 1]`, the sum `w_0 + w_1 + w_2 + w_3` is a constant `C`,
   and two distinct points have, in some coordinate `k`, the values `0` and `1` (`norm1`).
3. Each point gets a type `(s0, s1, s2, s3)`: `s_k = 0` if `w_k = 0`, `1` if `w_k = 1`, `2` if
   `0 < w_k < 1`. A vertex `v` of the cube `{0,1}^4` is a completion of the type when it agrees with
   it at all coordinates where `s_k ≠ 2`. Distinct points have no common completion.
4. Depending on the position of `C` (code `q = 2n` if `C = n`, `q = 2n + 1` if `n < C < n + 1`)
   there are weights `om q v` on the 16 vertices, of total at most `24`, such that the completions
   of every type that can occur at that `C` have total weight at least `4` (a finite check,
   `fin_ok`). Double counting gives `4 * card ≤ 24` (`core2`).
-/

namespace OMA.Kusner3

open OMA.S_wp_kusner_conjecture OMA.R_wp_kusner_conjecture_R1

/-! ### The finite part -/

/-- Level of a vertex `v < 16` of the cube `{0,1}^4`: the number of binary digits equal to one. -/
def lev (v : ℕ) : ℕ := v % 2 + v / 2 % 2 + v / 4 % 2 + v / 8 % 2

/-- Weights (scaled by 4) on the vertices of the cube, for the region code `q`. -/
def om (q v : ℕ) : ℕ :=
  if q % 2 = 0 then (if 2 * lev v = q then 4 else 0)
  else 1 + (if lev v = (if q / 2 < 2 then q / 2 else q / 2 + 1) then 2 else 0)

/-- Weight of the vertex `v` if it is a completion of the type `(s0, s1, s2, s3)`, else `0`. -/
def cw (q s0 s1 s2 s3 v : ℕ) : ℕ :=
  if (s0 = 2 ∨ s0 = v % 2) ∧ (s1 = 2 ∨ s1 = v / 2 % 2) ∧ (s2 = 2 ∨ s2 = v / 4 % 2) ∧
      (s3 = 2 ∨ s3 = v / 8 % 2) then om q v else 0

/-- Least value of a coordinate of type `s`. -/
def lo1 (s : ℕ) : ℕ := if s = 1 then 1 else 0

/-- Largest value of a coordinate of type `s`. -/
def hi1 (s : ℕ) : ℕ := if s = 0 then 0 else 1

/-- The type `(s0, s1, s2, s3)` can occur when the coordinate sum has region code `q`. -/
def adm (q s0 s1 s2 s3 : ℕ) : Prop :=
  (lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 = hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 ∧
      q = 2 * (lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3)) ∨
    (2 * (lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3) < q ∧ q < 2 * (hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3))

instance admDec (q s0 s1 s2 s3 : ℕ) : Decidable (adm q s0 s1 s2 s3) := by
  unfold adm
  infer_instance

/-- The finite check for the types with given first two coordinates. -/
def okP (q s0 s1 : ℕ) : Prop :=
  ∀ s2 < 3, ∀ s3 < 3, adm q s0 s1 s2 s3 → 4 ≤ ∑ v ∈ Finset.range 16, cw q s0 s1 s2 s3 v

instance okPDec (q s0 s1 : ℕ) : Decidable (okP q s0 s1) := by
  unfold okP
  infer_instance

lemma fin_total : ∀ q < 9, ∑ v ∈ Finset.range 16, om q v ≤ 24 := by decide +kernel

lemma fin_ok : ∀ q < 9, ∀ s0 < 3, ∀ s1 < 3, okP q s0 s1 := by decide +kernel

lemma fin_cover {q s0 s1 s2 s3 : ℕ} (hq : q < 9) (h0 : s0 < 3) (h1 : s1 < 3) (h2 : s2 < 3)
    (h3 : s3 < 3) (h : adm q s0 s1 s2 s3) :
    4 ≤ ∑ v ∈ Finset.range 16, cw q s0 s1 s2 s3 v :=
  fin_ok q hq s0 h0 s1 h1 s2 h2 s3 h3 h

lemma cw_le (q s0 s1 s2 s3 v : ℕ) : cw q s0 s1 s2 s3 v ≤ om q v := by
  unfold cw
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

lemma compat_of_cw {q s0 s1 s2 s3 v : ℕ} (h : cw q s0 s1 s2 s3 v ≠ 0) :
    (s0 = 2 ∨ s0 = v % 2) ∧ (s1 = 2 ∨ s1 = v / 2 % 2) ∧ (s2 = 2 ∨ s2 = v / 4 % 2) ∧
      (s3 = 2 ∨ s3 = v / 8 % 2) := by
  by_contra hc
  apply h
  unfold cw
  exact if_neg hc

/-- Two types that conflict in some coordinate have no common completion. -/
lemma cw_conflict {q s0 s1 s2 s3 r0 r1 r2 r3 v : ℕ}
    (h : cw q s0 s1 s2 s3 v ≠ 0) (h' : cw q r0 r1 r2 r3 v ≠ 0)
    (hc : ((s0 = 0 ∧ r0 = 1) ∨ (s0 = 1 ∧ r0 = 0)) ∨ ((s1 = 0 ∧ r1 = 1) ∨ (s1 = 1 ∧ r1 = 0)) ∨
      ((s2 = 0 ∧ r2 = 1) ∨ (s2 = 1 ∧ r2 = 0)) ∨ ((s3 = 0 ∧ r3 = 1) ∨ (s3 = 1 ∧ r3 = 0))) :
    False := by
  have a := compat_of_cw h
  have b := compat_of_cw h'
  omega

/-! ### Types of real numbers in `[0, 1]` -/

/-- One of `a`, `b` is `0` and the other is `1`. -/
def Opp (a b : ℝ) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

/-- `s` is the type of the real number `t ∈ [0, 1]`. -/
def IsTy (t : ℝ) (s : ℕ) : Prop :=
  (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨ (s = 2 ∧ 0 < t ∧ t < 1)

lemma exists_ty (t : ℝ) : ∃ s : ℕ, 0 ≤ t → t ≤ 1 → IsTy t s := by
  by_cases h0 : t = 0
  · exact ⟨0, fun _ _ => Or.inl ⟨rfl, h0⟩⟩
  · by_cases h1 : t = 1
    · exact ⟨1, fun _ _ => Or.inr (Or.inl ⟨rfl, h1⟩)⟩
    · exact ⟨2, fun h h' =>
        Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne h (Ne.symm h0), lt_of_le_of_ne h' h1⟩)⟩

lemma isTy_lt {t : ℝ} {s : ℕ} (h : IsTy t s) : s < 3 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

lemma isTy_bounds {t : ℝ} {s : ℕ} (h : IsTy t s) :
    (lo1 s : ℝ) ≤ t ∧ t ≤ (hi1 s : ℝ) ∧ lo1 s ≤ hi1 s ∧ hi1 s ≤ 1 ∧
      (lo1 s < hi1 s → (lo1 s : ℝ) < t ∧ t < (hi1 s : ℝ)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
  · norm_num [lo1, hi1]
  · norm_num [lo1, hi1]
  · norm_num [lo1, hi1]
    exact ⟨h1.le, h2.le, h1, h2⟩

lemma isTy_conflict {a b : ℝ} {s r : ℕ} (ha : IsTy a s) (hb : IsTy b r) (h : Opp a b) :
    (s = 0 ∧ r = 1) ∨ (s = 1 ∧ r = 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    constructor
    · rcases ha with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
      · norm_num at h
    · rcases hb with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · norm_num at h
      · exact h
      · norm_num at h
  · right
    constructor
    · rcases ha with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · norm_num at h
      · exact h
      · norm_num at h
    · rcases hb with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
      · norm_num at h

/-! ### The position of the coordinate sum -/

/-- `q` is the region code of `C`: `q = 2 n` if `C = n`, and `q = 2 n + 1` if `n < C < n + 1`. -/
def Reg (C : ℝ) (q : ℕ) : Prop :=
  (∃ n : ℕ, q = 2 * n ∧ C = n) ∨ (∃ n : ℕ, q = 2 * n + 1 ∧ (n : ℝ) < C ∧ C < n + 1)

lemma exists_reg (C : ℝ) (hC : 0 ≤ C) : ∃ q, Reg C q := by
  by_cases h : C = (⌊C⌋₊ : ℝ)
  · exact ⟨2 * ⌊C⌋₊, Or.inl ⟨_, rfl, h⟩⟩
  · exact ⟨2 * ⌊C⌋₊ + 1, Or.inr ⟨_, rfl, lt_of_le_of_ne (Nat.floor_le hC) (Ne.symm h),
      Nat.lt_floor_add_one C⟩⟩

/-- The type of a real point whose coordinate sum is `C` is admissible for the code of `C`. -/
lemma adm_of_real {t0 t1 t2 t3 C : ℝ} {s0 s1 s2 s3 q : ℕ}
    (h0 : IsTy t0 s0) (h1 : IsTy t1 s1) (h2 : IsTy t2 s2) (h3 : IsTy t3 s3)
    (hC : t0 + t1 + t2 + t3 = C) (hq : Reg C q) : q < 9 ∧ adm q s0 s1 s2 s3 := by
  obtain ⟨a0, b0, c0, d0, e0⟩ := isTy_bounds h0
  obtain ⟨a1, b1, c1, d1, e1⟩ := isTy_bounds h1
  obtain ⟨a2, b2, c2, d2, e2⟩ := isTy_bounds h2
  obtain ⟨a3, b3, c3, d3, e3⟩ := isTy_bounds h3
  have hL : ((lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 : ℕ) : ℝ) ≤ C := by
    push_cast
    linarith
  have hU : C ≤ ((hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hS : lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 < hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 →
      ((lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 : ℕ) : ℝ) < C ∧
        C < ((hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 : ℕ) : ℝ) := by
    intro hlt
    have hk : lo1 s0 < hi1 s0 ∨ lo1 s1 < hi1 s1 ∨ lo1 s2 < hi1 s2 ∨ lo1 s3 < hi1 s3 := by omega
    push_cast
    rcases hk with h | h | h | h
    · have := e0 h
      constructor <;> linarith
    · have := e1 h
      constructor <;> linarith
    · have := e2 h
      constructor <;> linarith
    · have := e3 h
      constructor <;> linarith
  have hU4 : hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 ≤ 4 := by omega
  have hLU : lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 ≤ hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 := by omega
  unfold adm
  generalize lo1 s0 + lo1 s1 + lo1 s2 + lo1 s3 = L at *
  generalize hi1 s0 + hi1 s1 + hi1 s2 + hi1 s3 = U at *
  rcases hq with ⟨n, rfl, rfl⟩ | ⟨n, rfl, hn1, hn2⟩
  · have k1 : L ≤ n := by exact_mod_cast hL
    have k2 : n ≤ U := by exact_mod_cast hU
    have k3 : L < U → L < n ∧ n < U := by
      intro h
      exact_mod_cast hS h
    constructor
    · omega
    · by_cases h : L < U
      · right
        have := k3 h
        omega
      · left
        omega
  · have k1 : L < n + 1 := by exact_mod_cast lt_of_le_of_lt hL hn2
    have k2 : n < U := by exact_mod_cast lt_of_lt_of_le hn1 hU
    constructor
    · omega
    · right
      omega

/-! ### The normalized statement -/

/-- At most 6 points of `[0,1]^4` with a constant coordinate sum can be pairwise opposite in some
coordinate. -/
lemma core2 {α : Type*} (S : Finset α) (w0 w1 w2 w3 : α → ℝ) (C : ℝ)
    (h0 : ∀ x ∈ S, 0 ≤ w0 x ∧ w0 x ≤ 1) (h1 : ∀ x ∈ S, 0 ≤ w1 x ∧ w1 x ≤ 1)
    (h2 : ∀ x ∈ S, 0 ≤ w2 x ∧ w2 x ≤ 1) (h3 : ∀ x ∈ S, 0 ≤ w3 x ∧ w3 x ≤ 1)
    (hsum : ∀ x ∈ S, w0 x + w1 x + w2 x + w3 x = C)
    (hopp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Opp (w0 x) (w0 y) ∨ Opp (w1 x) (w1 y) ∨ Opp (w2 x) (w2 y) ∨ Opp (w3 x) (w3 y)) :
    S.card ≤ 6 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have hC0 : 0 ≤ C := by
    have := hsum p hp
    linarith [(h0 p hp).1, (h1 p hp).1, (h2 p hp).1, (h3 p hp).1]
  obtain ⟨q, hq⟩ := exists_reg C hC0
  choose ty hty using exists_ty
  have T0 : ∀ x ∈ S, IsTy (w0 x) (ty (w0 x)) := fun x hx => hty _ (h0 x hx).1 (h0 x hx).2
  have T1 : ∀ x ∈ S, IsTy (w1 x) (ty (w1 x)) := fun x hx => hty _ (h1 x hx).1 (h1 x hx).2
  have T2 : ∀ x ∈ S, IsTy (w2 x) (ty (w2 x)) := fun x hx => hty _ (h2 x hx).1 (h2 x hx).2
  have T3 : ∀ x ∈ S, IsTy (w3 x) (ty (w3 x)) := fun x hx => hty _ (h3 x hx).1 (h3 x hx).2
  have hadm : ∀ x ∈ S, q < 9 ∧ adm q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) :=
    fun x hx => adm_of_real (T0 x hx) (T1 x hx) (T2 x hx) (T3 x hx) (hsum x hx) hq
  have hq9 : q < 9 := (hadm p hp).1
  have hlow : ∀ x ∈ S,
      4 ≤ ∑ v ∈ Finset.range 16, cw q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) v :=
    fun x hx => fin_cover hq9 (isTy_lt (T0 x hx)) (isTy_lt (T1 x hx)) (isTy_lt (T2 x hx))
      (isTy_lt (T3 x hx)) (hadm x hx).2
  have hup : ∀ v ∈ Finset.range 16,
      ∑ x ∈ S, cw q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) v ≤ om q v := by
    intro v _
    by_cases hex : ∃ x ∈ S, cw q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) v ≠ 0
    · obtain ⟨x, hx, hxne⟩ := hex
      rw [Finset.sum_eq_single_of_mem x hx]
      · exact cw_le _ _ _ _ _ _
      · intro y hy hyx
        by_contra hyne
        apply cw_conflict hyne hxne
        rcases hopp y hy x hx hyx with h | h | h | h
        · exact Or.inl (isTy_conflict (T0 y hy) (T0 x hx) h)
        · exact Or.inr (Or.inl (isTy_conflict (T1 y hy) (T1 x hx) h))
        · exact Or.inr (Or.inr (Or.inl (isTy_conflict (T2 y hy) (T2 x hx) h)))
        · exact Or.inr (Or.inr (Or.inr (isTy_conflict (T3 y hy) (T3 x hx) h)))
    · rw [Finset.sum_eq_zero (fun x hx => by_contra (fun h => hex ⟨x, hx, h⟩))]
      exact Nat.zero_le _
  have key : S.card * 4 ≤ 24 := by
    calc S.card * 4 = ∑ _x ∈ S, 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ v ∈ Finset.range 16,
            cw q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) v := Finset.sum_le_sum hlow
      _ = ∑ v ∈ Finset.range 16, ∑ x ∈ S,
            cw q (ty (w0 x)) (ty (w1 x)) (ty (w2 x)) (ty (w3 x)) v := Finset.sum_comm
      _ ≤ ∑ v ∈ Finset.range 16, om q v := Finset.sum_le_sum hup
      _ ≤ 24 := fin_total q hq9
  omega

/-! ### Normalizing one linear form -/

/-- If a real function `g` varies by at most `r > 0` on a nonempty finite set and `m` is its least
value, then `(g - m) / r` takes values in `[0, 1]`, and two points where `g` differs by exactly `r`
get the values `0` and `1`. -/
lemma norm1 {α : Type*} (S : Finset α) (hne : S.Nonempty) (g : α → ℝ) (r : ℝ) (hr : 0 < r)
    (hle : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ r) :
    ∃ m : ℝ, (∀ x ∈ S, 0 ≤ (g x - m) / r ∧ (g x - m) / r ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, |g x - g y| = r → Opp ((g x - m) / r) ((g y - m) / r)) := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S g hne
  refine ⟨g p, fun x hx => ⟨div_nonneg (by linarith [hmin x hx]) hr.le, ?_⟩, ?_⟩
  · rw [div_le_one hr]
    have := (abs_le.mp (hle x hx p hp)).2
    linarith
  · intro x hx y hy hxy
    have hxu := (abs_le.mp (hle x hx p hp)).2
    have hyu := (abs_le.mp (hle y hy p hp)).2
    have hxl := hmin x hx
    have hyl := hmin y hy
    rcases abs_cases (g x - g y) with ⟨k, -⟩ | ⟨k, -⟩
    · right
      have e1 : g x - g p = r := by linarith
      have e2 : g y - g p = 0 := by linarith
      rw [e1, e2]
      exact ⟨div_self hr.ne', zero_div r⟩
    · left
      have e1 : g x - g p = 0 := by linarith
      have e2 : g y - g p = r := by linarith
      rw [e1, e2]
      exact ⟨zero_div r, div_self hr.ne'⟩

/-! ### The four linear forms on `ℝ^3` -/

def g0 (x : Fin 3 → ℝ) : ℝ := x 0 + x 1 + x 2

def g1 (x : Fin 3 → ℝ) : ℝ := -x 0 - x 1 + x 2

def g2 (x : Fin 3 → ℝ) : ℝ := -x 0 + x 1 - x 2

def g3 (x : Fin 3 → ℝ) : ℝ := x 0 - x 1 - x 2

lemma l1dist_three (x y : Fin 3 → ℝ) :
    l1dist x y = |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by
  show ∑ i, |x i - y i| = _
  rw [Fin.sum_univ_three]

lemma g_le (x y : Fin 3 → ℝ) :
    |g0 x - g0 y| ≤ l1dist x y ∧ |g1 x - g1 y| ≤ l1dist x y ∧ |g2 x - g2 y| ≤ l1dist x y ∧
      |g3 x - g3 y| ≤ l1dist x y := by
  rw [l1dist_three]
  unfold g0 g1 g2 g3
  have a1 := le_abs_self (x 0 - y 0)
  have a2 := neg_abs_le (x 0 - y 0)
  have b1 := le_abs_self (x 1 - y 1)
  have b2 := neg_abs_le (x 1 - y 1)
  have c1 := le_abs_self (x 2 - y 2)
  have c2 := neg_abs_le (x 2 - y 2)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma g_eq (x y : Fin 3 → ℝ) :
    l1dist x y = |g0 x - g0 y| ∨ l1dist x y = |g1 x - g1 y| ∨ l1dist x y = |g2 x - g2 y| ∨
      l1dist x y = |g3 x - g3 y| := by
  rw [l1dist_three]
  unfold g0 g1 g2 g3
  have e0 : x 0 + x 1 + x 2 - (y 0 + y 1 + y 2) = (x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) := by
    ring
  have e1 : -x 0 - x 1 + x 2 - (-y 0 - y 1 + y 2) = -((x 0 - y 0) + (x 1 - y 1) - (x 2 - y 2)) := by
    ring
  have e2 : -x 0 + x 1 - x 2 - (-y 0 + y 1 - y 2) = -((x 0 - y 0) - (x 1 - y 1) + (x 2 - y 2)) := by
    ring
  have e3 : x 0 - x 1 - x 2 - (y 0 - y 1 - y 2) = (x 0 - y 0) - (x 1 - y 1) - (x 2 - y 2) := by
    ring
  rw [e0, e1, e2, e3, abs_neg, abs_neg]
  rcases abs_add_abs_eq (x 0 - y 0) (x 1 - y 1) with h | h
  · rcases abs_add_abs_eq ((x 0 - y 0) + (x 1 - y 1)) (x 2 - y 2) with k | k
    · left
      rw [h, k]
    · right
      left
      rw [h, k]
  · rcases abs_add_abs_eq ((x 0 - y 0) - (x 1 - y 1)) (x 2 - y 2) with k | k
    · right
      right
      left
      rw [h, k]
    · right
      right
      right
      rw [h, k]

lemma g_sum (x : Fin 3 → ℝ) : g0 x + g1 x + g2 x + g3 x = 0 := by
  unfold g0 g1 g2 g3
  ring

/-- Kusner's conjecture for the Manhattan distance in dimension 3. -/
lemma kusner_three (S : Finset (Fin 3 → ℝ)) (r : ℝ)
    (hr : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : S.card ≤ 6 := by
  rcases le_or_gt r 0 with h0 | h0
  · have h1 := card_le_one_of_nonpos S r h0 hr
    omega
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hle : ∀ g : (Fin 3 → ℝ) → ℝ, (∀ x y, |g x - g y| ≤ l1dist x y) →
      ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ r := by
    intro g hg x hx y hy
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]
      exact h0.le
    · rw [← hr x hx y hy hxy]
      exact hg x y
  obtain ⟨m0, hb0, ho0⟩ := norm1 S hne g0 r h0 (hle g0 (fun x y => (g_le x y).1))
  obtain ⟨m1, hb1, ho1⟩ := norm1 S hne g1 r h0 (hle g1 (fun x y => (g_le x y).2.1))
  obtain ⟨m2, hb2, ho2⟩ := norm1 S hne g2 r h0 (hle g2 (fun x y => (g_le x y).2.2.1))
  obtain ⟨m3, hb3, ho3⟩ := norm1 S hne g3 r h0 (hle g3 (fun x y => (g_le x y).2.2.2))
  apply core2 S (fun x => (g0 x - m0) / r) (fun x => (g1 x - m1) / r) (fun x => (g2 x - m2) / r)
    (fun x => (g3 x - m3) / r) (-(m0 + m1 + m2 + m3) / r) hb0 hb1 hb2 hb3
  · intro x hx
    have := g_sum x
    show (g0 x - m0) / r + (g1 x - m1) / r + (g2 x - m2) / r + (g3 x - m3) / r =
      -(m0 + m1 + m2 + m3) / r
    rw [← add_div, ← add_div, ← add_div]
    congr 1
    linarith
  · intro x hx y hy hxy
    have hd := hr x hx y hy hxy
    rcases g_eq x y with h | h | h | h
    · exact Or.inl (ho0 x hx y hy (by rw [← h]; exact hd))
    · exact Or.inr (Or.inl (ho1 x hx y hy (by rw [← h]; exact hd)))
    · exact Or.inr (Or.inr (Or.inl (ho2 x hx y hy (by rw [← h]; exact hd))))
    · exact Or.inr (Or.inr (Or.inr (ho3 x hx y hy (by rw [← h]; exact hd))))

end OMA.Kusner3

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R1.H1 := by
  intro S hS
  obtain ⟨r, hr⟩ := hS
  exact OMA.Kusner3.kusner_three S r hr
