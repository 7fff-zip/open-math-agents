import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unitary perfect numbers: no unitary perfect number has exactly seven distinct prime factors

The unitary parts `q = p ^ e` of a unitary perfect number are pairwise coprime, at least `2`,
and satisfy `∏ (1 + q) = 2 ∏ q`. A certified kernel enumeration of the sorted parts, pruned by
coprimality, by a valuation rule (a chosen part is coprime to the remaining ones, so the
reduced denominator of the running ratio must be coprime to the chosen parts), and by the fact
that the single even part is a power of `2`, shows that no solution exists.
-/

namespace OMA.Helpers

/-- Loop over `q, q + 1, ...` with fuel: stops with `true` once `(q + 1) ^ k * D < N * q ^ k`,
otherwise requires `f q`. -/
def upw1052_lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 1))) fuel

theorem upw1052_lp_succ (k N D : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    upw1052_lp k N D f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true
        (f q && upw1052_lp k N D f fuel (q + 1)) := rfl

theorem upw1052_ratio (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) k

theorem upw1052_lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    upw1052_lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [upw1052_lp])
  | succ fuel ih =>
    intro q h hq x hqx hx
    rw [upw1052_lp_succ] at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exfalso
      have h1 := upw1052_ratio k q x hqx
      have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
      have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
      have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
        calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
          _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
          _ = (q + 1) ^ k * D * x ^ k := by ring
      have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hxk
      have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
      omega
    · have hb : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
        cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
        · rfl
        · rw [Nat.blt_eq] at hh; exact absurd hh hc
      rw [hb, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 1) h.2 (by omega) x hlt hx

theorem upw1052_key (j x N D P Q : ℕ) (hQ : 0 < Q) (h : (1 + x) * P * D = N * x * Q)
    (hPQ : P * x ^ j ≤ (1 + x) ^ j * Q) : N * x ^ (j + 1) ≤ (x + 1) ^ (j + 1) * D := by
  apply Nat.le_of_mul_le_mul_right (c := Q) _ hQ
  calc N * x ^ (j + 1) * Q = (N * x * Q) * x ^ j := by ring
    _ = (1 + x) * P * D * x ^ j := by rw [h]
    _ = (1 + x) * D * (P * x ^ j) := by ring
    _ ≤ (1 + x) * D * ((1 + x) ^ j * Q) := Nat.mul_le_mul_left _ hPQ
    _ = (x + 1) ^ (j + 1) * D * Q := by ring

theorem upw1052_strict (x N D P Q : ℕ) (hD : 0 < D) (hQP : Q < P)
    (h : (1 + x) * P * D = N * x * Q) : (x + 1) * D < N * x := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : N * x * Q ≤ (x + 1) * D * Q := Nat.mul_le_mul_right _ hc
  have h2 : (x + 1) * D * Q < (x + 1) * D * P :=
    Nat.mul_lt_mul_of_pos_left hQP (Nat.mul_pos (by omega) hD)
  have h3 : (x + 1) * D * P = (1 + x) * P * D := by ring
  omega

theorem upw1052_one (x y : ℕ) (h : x ≤ y) : (1 + y) * x ^ 1 ≤ (1 + x) ^ 1 * y := by
  rw [pow_one, pow_one]; nlinarith

theorem upw1052_pm (x P1 Q1 P2 Q2 i j : ℕ) (h1 : P1 * x ^ i ≤ (1 + x) ^ i * Q1)
    (h2 : P2 * x ^ j ≤ (1 + x) ^ j * Q2) : P1 * P2 * x ^ (i + j) ≤ (1 + x) ^ (i + j) * (Q1 * Q2) := by
  calc P1 * P2 * x ^ (i + j) = (P1 * x ^ i) * (P2 * x ^ j) := by ring
    _ ≤ ((1 + x) ^ i * Q1) * ((1 + x) ^ j * Q2) := Nat.mul_le_mul h1 h2
    _ = (1 + x) ^ (i + j) * (Q1 * Q2) := by ring

theorem upw1052_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- Last part, from the linear equation `(1 + e) D = N e`: fails only for a part coprime to `P`. -/
def upw1052_L1 (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (!(Nat.beq (Nat.gcd (D / (N - D)) P) 1)) true

theorem upw1052_L1_sound (P m N D : ℕ) (hL : upw1052_L1 P m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (h : (1 + e) * D = N * e)
    (hc : Nat.Coprime e P) : False := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold upw1052_L1 at hL
  rw [hs, hdiv, hmod, upw1052_blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  simp at hL


/-- Valuation rule: if the remaining parts are coprime to `P` and satisfy `R1 * D = N * R0`,
then `D / gcd D N` is coprime to `P`. -/
theorem upw1052_gv (D N P R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0)
    (hc : Nat.Coprime R0 P) : Nat.gcd (D / Nat.gcd D N) P = 1 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  have h5 : a ∣ R0 := h1.dvd_of_dvd_mul_left h4
  exact Nat.Coprime.coprime_dvd_left h5 hc

theorem upw1052_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

/-- One level: loop over the next part `q`, skipping parts that share a factor with `P` and
parts that fail the valuation rule. -/
def upw1052_lev (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  upw1052_lp k N D (fun q => cond (Nat.beq (Nat.gcd q P) 1 && Nat.blt ((q + 1) * D) (N * q)
      && Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
    (g (P * q) (q + 1) (N * q) (D * (q + 1))) true) 100000 m

theorem upw1052_lev_sound (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hL : upw1052_lev k g P m N D = true) (hm : 1 ≤ m) (hD : 0 < D) (x : ℕ) (hmx : m ≤ x)
    (hb : N * x ^ k ≤ (x + 1) ^ k * D) (hc : Nat.Coprime x P) (hs : (x + 1) * D < N * x)
    (R0 R1 : ℕ) (hR : R1 * (D * (x + 1)) = N * x * R0) (hcR : Nat.Coprime R0 (P * x)) :
    g (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold upw1052_lev at hL
  have hf := upw1052_lp_sound k N D _ 100000 m hL hm x hmx hb
  have hc' : Nat.gcd x P = 1 := hc
  have hgv := upw1052_gv (D * (x + 1)) (N * x) (P * x) R0 R1 (Nat.mul_pos hD (by omega)) hR hcR
  simp only [hc', hgv, Nat.beq_refl, upw1052_blt_true hs, Bool.and_self, cond_true] at hf
  exact hf

/-- An even part is a power of two. -/
def upw1052_pt (x : ℕ) : Prop := x % 2 = 0 → ∃ j, x = 2 ^ j

/-- Two parts left, the even one being `T`: fails only if the other part `z` solving
`(1 + T) (1 + z) D = N T z` is admissible. -/
def upw1052_twc (P m N D T : ℕ) : Bool :=
  cond (Nat.blt (D * (1 + T)) (N * T) && Nat.beq (D * (1 + T) % (N * T - D * (1 + T))) 0)
    (!(!(Nat.beq (D * (1 + T) / (N * T - D * (1 + T))) T)
      && Nat.ble m (D * (1 + T) / (N * T - D * (1 + T))) && Nat.ble m T
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T))) T) 1
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T)) * T) P) 1)) true

theorem upw1052_twc_sound (P m N D T z : ℕ) (hT : upw1052_twc P m N D T = true) (hD : 0 < D)
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; omega
    · exact hz
  have hA : 0 < D * (1 + T) := Nat.mul_pos hD (by omega)
  have hlt : D * (1 + T) < N * T := by
    have h1 : D * (1 + T) * z < D * (1 + T) * (1 + z) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [h2] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have hsub : N * T - D * (1 + T) = s + 1 := by omega
  have hAz : D * (1 + T) = (s + 1) * z := by
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [hs] at h2
    nlinarith
  have hdiv : D * (1 + T) / (s + 1) = z := by
    rw [hAz]; exact Nat.mul_div_cancel_left z (by omega)
  have hmod : D * (1 + T) % (s + 1) = 0 := by rw [hAz]; exact Nat.mul_mod_right _ _
  have hc1' : Nat.gcd z T = 1 := hc1
  have hc2' : Nat.gcd (z * T) P = 1 := hc2
  have hne : Nat.beq z T = false := upw1052_beq_false hzT
  unfold upw1052_twc at hT
  rw [hsub, hdiv, hmod, upw1052_blt_true hlt, Nat.ble_eq_true_of_le hmz,
    Nat.ble_eq_true_of_le hmT, hc1', hc2', hne] at hT
  simp at hT

/-- Loop over `T = 2 ^ i` until `T` exceeds `LIM`. -/
def upw1052_twl (P m N D LIM : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt LIM T) true (upw1052_twc P m N D T && ih (2 * T))) fuel

theorem upw1052_twl_succ (P m N D LIM fuel T : ℕ) :
    upw1052_twl P m N D LIM (fuel + 1) T =
      cond (Nat.blt LIM T) true (upw1052_twc P m N D T && upw1052_twl P m N D LIM fuel (2 * T)) :=
  rfl

theorem upw1052_twl_sound (P m N D LIM : ℕ) : ∀ fuel i,
    upw1052_twl P m N D LIM fuel (2 ^ i) = true →
    ∀ j, i ≤ j → 2 ^ j ≤ LIM → upw1052_twc P m N D (2 ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upw1052_twl])
  | succ fuel ih =>
    intro i h j hij hj
    rw [upw1052_twl_succ] at h
    have hpow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij
    have hb : Nat.blt LIM (2 ^ i) = false := by
      cases hh : Nat.blt LIM (2 ^ i)
      · rfl
      · rw [Nat.blt_eq] at hh; omega
    rw [hb, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact h.1
    · rw [← pow_succ'] at h
      exact ih (i + 1) h.2 j hlt hj

def upw1052_tw (P m N D : ℕ) : Bool :=
  upw1052_twl P m N D (D * (1 + 3 * D / (N - D))) 400 2

theorem upw1052_tw_bound (x y N D : ℕ) (hD : 0 < D) (hx : 1 ≤ x) (hxy : x < y)
    (h : (1 + x) * (1 + y) * D = N * x * y) :
    x ≤ D * (1 + 3 * D / (N - D)) ∧ y ≤ D * (1 + 3 * D / (N - D)) := by
  have hb : N * x ^ 2 ≤ (x + 1) ^ 2 * D :=
    upw1052_key 1 x N D (1 + y) y (by omega) h (upw1052_one x y hxy.le)
  have hs := upw1052_strict x N D (1 + y) y hD (by omega) h
  have hND : D < N := by
    rcases Nat.lt_or_ge D N with hc | hc
    · exact hc
    · nlinarith [Nat.mul_le_mul_right x hc]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hsub : D + s + 1 - D = s + 1 := by omega
  rw [hsub]
  have hx3 : x * (s + 1) ≤ 3 * D := by
    have h1 : (s + 1) * x * x ≤ 3 * D * x := by nlinarith [Nat.mul_le_mul_left D hx]
    have h2 : (s + 1) * x ≤ 3 * D := Nat.le_of_mul_le_mul_right h1 (by omega)
    linarith
  have hxd : x ≤ 3 * D / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).2 hx3
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hs
  have hy : (1 + x) * D = (t + 1) * y := by
    have h2 : (1 + x) * D * (1 + y) = ((x + 1) * D + t + 1) * y := by
      rw [← ht]; rw [← h]; ring
    nlinarith
  have hy1 : y ≤ (1 + x) * D := by
    rw [hy]; nlinarith
  have hD1 : D * (1 + x) ≤ D * (1 + 3 * D / (s + 1)) := Nat.mul_le_mul_left _ (by omega)
  constructor
  · nlinarith
  · nlinarith

/-- Two parts left: if no even part was chosen yet (`N % 4 = 2`), the even remaining part is a
power of two; otherwise the ordinary loop. -/
def upw1052_L2 (P m N D : ℕ) : Bool :=
  cond (Nat.beq (N % 4) 2) (upw1052_tw P m N D) (upw1052_lev 2 upw1052_L1 P m N D)

theorem upw1052_tw_sound (P m N D : ℕ) (hL : upw1052_tw P m N D = true) (hD : 0 < D)
    (T z : ℕ) (hT : 1 ≤ T) (j : ℕ) (hTj : T = 2 ^ j) (hj : 1 ≤ j)
    (hlim : T ≤ D * (1 + 3 * D / (N - D)))
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  unfold upw1052_tw at hL
  rw [show (2 : ℕ) = 2 ^ 1 from rfl] at hL
  have hw := upw1052_twl_sound P m N D _ 400 1 hL j hj (hTj ▸ hlim)
  rw [← hTj] at hw
  exact upw1052_twc_sound P m N D T z hw hD h hzT hmz hmT hc1 hc2

theorem upw1052_L2_sound (P m N D : ℕ) (hL : upw1052_L2 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2)
    (heq : (1 + a1) * (1 + a2) * D = N * a1 * a2) : False := by
  unfold upw1052_L2 at hL
  have c21 : Nat.Coprime a2 a1 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left P rfl) c2
  have c2P : Nat.Coprime a2 P := Nat.Coprime.coprime_dvd_right (Dvd.intro a1 rfl) c2
  have cP : Nat.Coprime (a1 * a2) P := Nat.Coprime.mul_left c1 c2P
  have cP' : Nat.Coprime (a2 * a1) P := Nat.Coprime.mul_left c2P c1
  have hbd := upw1052_tw_bound a1 a2 N D hD (by omega) o1 heq
  by_cases hN : N % 4 = 2
  · have hb : Nat.beq (N % 4) 2 = true := by rw [hN]; rfl
    rw [hb, cond_true] at hL
    by_cases h1 : a1 % 2 = 0
    · obtain ⟨j, hj⟩ := w1 h1
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a1 a2 (by omega) j hj hj1 hbd.1 heq (by omega)
        (by omega) hm1 c21 cP'
    · have h2 : a2 % 2 = 0 := by
        by_contra h2
        obtain ⟨u, hu⟩ : ∃ u, a1 = 2 * u + 1 := ⟨a1 / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, a2 = 2 * v + 1 := ⟨a2 / 2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, N = 4 * c + 2 := ⟨N / 4, by omega⟩
        subst hu hv hc
        have h3 : (2 * c + 1) * (2 * u + 1) * (2 * v + 1) = 2 * ((u + 1) * (v + 1) * D) := by
          nlinarith
        have h4 := congrArg (· % 2) h3
        simp [Nat.mul_mod, Nat.add_mod] at h4
      obtain ⟨j, hj⟩ := w2 h2
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a2 a1 (by omega) j hj hj1 hbd.2
        (by rw [show N * a2 * a1 = N * a1 * a2 by ring, ← heq]; ring) (by omega) hm1 (by omega) c21.symm cP
  · have hb : Nat.beq (N % 4) 2 = false := upw1052_beq_false hN
    rw [hb, cond_false] at hL
    have hb2 : N * a1 ^ 2 ≤ (a1 + 1) ^ 2 * D :=
      upw1052_key 1 a1 N D (1 + a2) a2 (by omega) heq (upw1052_one a1 a2 o1.le)
    have hs := upw1052_strict a1 N D (1 + a2) a2 hD (by omega) heq
    have hf := upw1052_lev_sound 2 upw1052_L1 P m N D hL hm hD a1 hm1 hb2 c1 hs a2 (1 + a2)
      (by rw [← heq]; ring) c2
    exact upw1052_L1_sound _ _ _ _ hf (Nat.mul_pos hD (by omega)) a2 o1 (by rw [← heq]; ring) c2

def upw1052_L3 (P m N D : ℕ) : Bool := upw1052_lev 3 upw1052_L2 P m N D
theorem upw1052_L3_sound (P m N D : ℕ) (hL : upw1052_L3 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3)) * D = N * a1 * (a2 * a3)) : False := by
  have hQ : 0 < a2 * a3 := Nat.mul_pos (by omega) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * a1 ^ 2 ≤ (1 + a1) ^ 2 * (a2 * a3) :=
    upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))
  have hb : N * a1 ^ 3 ≤ (a1 + 1) ^ 3 * D := upw1052_key 2 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 < (1 + a2) * (1 + a3) := Nat.mul_lt_mul'' (by omega) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3) (P * a1) := (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3))
  have hf := upw1052_lev_sound 3 upw1052_L2 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3) ((1 + a2) * (1 + a3))
    (by rw [← heq]; ring) hcR
  exact upw1052_L2_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 o1 o2
    c2 c3 w2 w3
    (by rw [show N * a1 * a2 * (a3) = N * a1 * (a2 * a3) by ring, ← heq]; ring)

def upw1052_L4 (P m N D : ℕ) : Bool := upw1052_lev 4 upw1052_L3 P m N D
theorem upw1052_L4_sound (P m N D : ℕ) (hL : upw1052_L4 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4)) * D = N * a1 * (a2 * a3 * a4)) : False := by
  have hQ : 0 < a2 * a3 * a4 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * a1 ^ 3 ≤ (1 + a1) ^ 3 * (a2 * a3 * a4) :=
    upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))
  have hb : N * a1 ^ 4 ≤ (a1 + 1) ^ 4 * D := upw1052_key 3 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 < (1 + a2) * (1 + a3) * (1 + a4) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4))
  have hf := upw1052_lev_sound 4 upw1052_L3 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4) ((1 + a2) * (1 + a3) * (1 + a4))
    (by rw [← heq]; ring) hcR
  exact upw1052_L3_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 o1 o2 o3
    c2 c3 c4 w2 w3 w4
    (by rw [show N * a1 * a2 * (a3 * a4) = N * a1 * (a2 * a3 * a4) by ring, ← heq]; ring)

def upw1052_L5 (P m N D : ℕ) : Bool := upw1052_lev 5 upw1052_L4 P m N D
theorem upw1052_L5_sound (P m N D : ℕ) (hL : upw1052_L5 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5)) * D = N * a1 * (a2 * a3 * a4 * a5)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * a1 ^ 4 ≤ (1 + a1) ^ 4 * (a2 * a3 * a4 * a5) :=
    upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))
  have hb : N * a1 ^ 5 ≤ (a1 + 1) ^ 5 * D := upw1052_key 4 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5))
  have hf := upw1052_lev_sound 5 upw1052_L4 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5))
    (by rw [← heq]; ring) hcR
  exact upw1052_L4_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 o1 o2 o3 o4
    c2 c3 c4 c5 w2 w3 w4 w5
    (by rw [show N * a1 * a2 * (a3 * a4 * a5) = N * a1 * (a2 * a3 * a4 * a5) by ring, ← heq]; ring)

def upw1052_L6 (P m N D : ℕ) : Bool := upw1052_lev 6 upw1052_L5 P m N D
theorem upw1052_L6_sound (P m N D : ℕ) (hL : upw1052_L6 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 a6 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4)) (c6 : Nat.Coprime a6 (P * a1 * a2 * a3 * a4 * a5))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6)) * D = N * a1 * (a2 * a3 * a4 * a5 * a6)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 * a6 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * a1 ^ 5 ≤ (1 + a1) ^ 5 * (a2 * a3 * a4 * a5 * a6) :=
    upw1052_pm a1 _ _ _ _ 4 1 (upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))) (upw1052_one a1 a6 (by omega))
  have hb : N * a1 ^ 6 ≤ (a1 + 1) ^ 6 * D := upw1052_key 5 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 * a6 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5 * a6) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5) c6))
  have hf := upw1052_lev_sound 6 upw1052_L5 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5 * a6) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6))
    (by rw [← heq]; ring) hcR
  exact upw1052_L5_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 a6 o1 o2 o3 o4 o5
    c2 c3 c4 c5 c6 w2 w3 w4 w5 w6
    (by rw [show N * a1 * a2 * (a3 * a4 * a5 * a6) = N * a1 * (a2 * a3 * a4 * a5 * a6) by ring, ← heq]; ring)

def upw1052_L7 (P m N D : ℕ) : Bool := upw1052_lev 7 upw1052_L6 P m N D
theorem upw1052_L7_sound (P m N D : ℕ) (hL : upw1052_L7 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 a6 a7 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4)) (c6 : Nat.Coprime a6 (P * a1 * a2 * a3 * a4 * a5)) (c7 : Nat.Coprime a7 (P * a1 * a2 * a3 * a4 * a5 * a6))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7)) * D = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 * a6 * a7 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * a1 ^ 6 ≤ (1 + a1) ^ 6 * (a2 * a3 * a4 * a5 * a6 * a7) :=
    upw1052_pm a1 _ _ _ _ 5 1 (upw1052_pm a1 _ _ _ _ 4 1 (upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))) (upw1052_one a1 a6 (by omega))) (upw1052_one a1 a7 (by omega))
  have hb : N * a1 ^ 7 ≤ (a1 + 1) ^ 7 * D := upw1052_key 6 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 * a6 * a7 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5 * a6 * a7) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5) c6)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5 * a6, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5 * a6) c7))
  have hf := upw1052_lev_sound 7 upw1052_L6 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5 * a6 * a7) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7))
    (by rw [← heq]; ring) hcR
  exact upw1052_L6_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 a6 a7 o1 o2 o3 o4 o5 o6
    c2 c3 c4 c5 c6 c7 w2 w3 w4 w5 w6 w7
    (by rw [show N * a1 * a2 * (a3 * a4 * a5 * a6 * a7) = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7) by ring, ← heq]; ring)

theorem upw1052_L7_true : upw1052_L7 1 2 2 1 = true := by decide +kernel

theorem upw1052_sorted7 (a1 a2 a3 a4 a5 a6 a7 : ℕ) (ha : 2 ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7)
    (c1_2 : Nat.Coprime a2 a1) (c1_3 : Nat.Coprime a3 a1) (c1_4 : Nat.Coprime a4 a1) (c1_5 : Nat.Coprime a5 a1) (c1_6 : Nat.Coprime a6 a1) (c1_7 : Nat.Coprime a7 a1) (c2_3 : Nat.Coprime a3 a2) (c2_4 : Nat.Coprime a4 a2) (c2_5 : Nat.Coprime a5 a2) (c2_6 : Nat.Coprime a6 a2) (c2_7 : Nat.Coprime a7 a2) (c3_4 : Nat.Coprime a4 a3) (c3_5 : Nat.Coprime a5 a3) (c3_6 : Nat.Coprime a6 a3) (c3_7 : Nat.Coprime a7 a3) (c4_5 : Nat.Coprime a5 a4) (c4_6 : Nat.Coprime a6 a4) (c4_7 : Nat.Coprime a7 a4) (c5_6 : Nat.Coprime a6 a5) (c5_7 : Nat.Coprime a7 a5) (c6_7 : Nat.Coprime a7 a6)
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7)
    (h : (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7)) : False :=
  upw1052_L7_sound 1 2 2 1 upw1052_L7_true (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 ha o1 o2 o3 o4 o5 o6
    (Nat.coprime_one_right a1)
    ((Nat.coprime_one_right a2).mul_right c1_2)
    (((Nat.coprime_one_right a3).mul_right c1_3).mul_right c2_3)
    ((((Nat.coprime_one_right a4).mul_right c1_4).mul_right c2_4).mul_right c3_4)
    (((((Nat.coprime_one_right a5).mul_right c1_5).mul_right c2_5).mul_right c3_5).mul_right c4_5)
    ((((((Nat.coprime_one_right a6).mul_right c1_6).mul_right c2_6).mul_right c3_6).mul_right c4_6).mul_right c5_6)
    (((((((Nat.coprime_one_right a7).mul_right c1_7).mul_right c2_7).mul_right c3_7).mul_right c4_7).mul_right c5_7).mul_right c6_7)
    w1 w2 w3 w4 w5 w6 w7
    (by rw [show 2 * a1 * (a2 * a3 * a4 * a5 * a6 * a7) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7) by ring, ← h]; ring)

theorem upw1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upw1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upw1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upw1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upw1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upw1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upw1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upw1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upw1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upw1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_pf_prod n T hT
  · intro d hd
    exact upw1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upw1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upw1052_sum_eq_prod n h.2, upw1052_sum_all n h.2, h.1]
  ring

theorem upw1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upw1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upw1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

theorem upw1052_part_pt (n p : ℕ) (hp : p ∈ n.primeFactors) :
    upw1052_pt (p ^ n.factorization p) := by
  intro h2
  have hpp := (Nat.mem_primeFactors.1 hp).1
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h2)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h2p).symm
  exact ⟨n.factorization p, by rw [hp2]⟩

theorem upw1052_parts (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (k : ℕ)
    (hc : n.primeFactors.card = k) :
    ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 2 ≤ f i) ∧ (∀ i j, i ≠ j → Nat.Coprime (f i) (f j)) ∧
      (∀ i, upw1052_pt (f i)) ∧ ∏ i, (1 + f i) = 2 * ∏ i, f i := by
  have hf := upw1052_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upw1052_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upw1052_part_ge n q hq
    omega
  have hS : (n.primeFactors.image (fun p => p ^ n.factorization p)).card = k := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have hge : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_ge n p hp
  have hpt : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), upw1052_pt x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_pt n p hp
  have hcop : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      ∀ y ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upw1052_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  have h1 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), (1 + x) = 2 * n := by
    rw [Finset.prod_image hinj]; exact hf
  have h2 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
    rw [Finset.prod_image hinj]; exact hnp
  set S := n.primeFactors.image (fun p => p ^ n.factorization p) with hSdef
  have hprod : ∀ F : ℕ → ℕ, ∏ x ∈ S, F x = ∏ i : Fin k, F (S.orderEmbOfFin hS i) := by
    intro F
    calc ∏ x ∈ S, F x = ∏ x ∈ Finset.univ.image (S.orderEmbOfFin hS), F x := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∏ i : Fin k, F (S.orderEmbOfFin hS i) :=
          Finset.prod_image (fun i _ j _ hij => (S.orderEmbOfFin hS).injective hij)
  rw [hprod] at h1 h2
  have hm : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  refine ⟨fun i => S.orderEmbOfFin hS i, (S.orderEmbOfFin hS).strictMono,
    fun i => hge _ (hm i), fun i j hij => hcop _ (hm i) _ (hm j) ?_, fun i => hpt _ (hm i), ?_⟩
  · exact fun h => hij ((S.orderEmbOfFin hS).injective h)
  · rw [h1, h2]

theorem upw1052_seven : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 7 := by
  intro n hn hc
  obtain ⟨f, hmono, hge, hcop, hpt, hprod⟩ := upw1052_parts n hn 7 hc
  rw [Fin.prod_univ_seven, Fin.prod_univ_seven] at hprod
  exact upw1052_sorted7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (hge 0)
    (hmono (by decide : (0 : Fin 7) < 1)) (hmono (by decide : (1 : Fin 7) < 2)) (hmono (by decide : (2 : Fin 7) < 3)) (hmono (by decide : (3 : Fin 7) < 4)) (hmono (by decide : (4 : Fin 7) < 5)) (hmono (by decide : (5 : Fin 7) < 6))
    (hcop 1 0 (by decide)) (hcop 2 0 (by decide)) (hcop 3 0 (by decide)) (hcop 4 0 (by decide)) (hcop 5 0 (by decide)) (hcop 6 0 (by decide)) (hcop 2 1 (by decide)) (hcop 3 1 (by decide)) (hcop 4 1 (by decide)) (hcop 5 1 (by decide)) (hcop 6 1 (by decide)) (hcop 3 2 (by decide)) (hcop 4 2 (by decide)) (hcop 5 2 (by decide)) (hcop 6 2 (by decide)) (hcop 4 3 (by decide)) (hcop 5 3 (by decide)) (hcop 6 3 (by decide)) (hcop 5 4 (by decide)) (hcop 6 4 (by decide)) (hcop 6 5 (by decide))
    (hpt 0) (hpt 1) (hpt 2) (hpt 3) (hpt 4) (hpt 5) (hpt 6)
    hprod

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H1 := OMA.Helpers.upw1052_seven
-- Re-run after the statement or reduction merged upstream.
