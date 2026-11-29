import OMAReductions.R_oeis_a397790_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas

namespace OMA.A397790

-- The sum and difference of the coordinates of a cube are given by
-- evaluating this polynomial at (u, v) and (u, -v).
def factor (u v : ℤ) := (u - v) * (u ^ 2 + 4 * u * v + v ^ 2)

def primePair (u v : ℤ) :=
  (factor u v).natAbs.Prime ∧ (factor u (-v)).natAbs.Prime

lemma reflectPair {u v : ℤ} (h : primePair u v) : primePair u (-v) := by
  simpa [primePair, and_comm] using h

lemma swapPair {u v : ℤ} (h : primePair u v) : primePair v u := by
  have h₁ : factor v u = -factor u v := by unfold factor; ring
  have h₂ : factor v (-u) = factor u (-v) := by unfold factor; ring
  simpa only [primePair, h₁, h₂, Int.natAbs_neg] using
    (show (factor u v).natAbs.Prime ∧ (factor u (-v)).natAbs.Prime from h)

lemma absPair {u v : ℤ} (h : primePair u v) : primePair u |v| := by
  rcases le_total 0 v with hv | hv
  · rwa [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv]
    exact reflectPair h

lemma noOrderedPair {u v : ℤ} (hv : 0 ≤ v) (hu : v ≤ u) (h : primePair u v) : False := by
  by_cases small : u ≤ 1
  · have : 0 ≤ u := by omega
    interval_cases u <;> interval_cases v <;> norm_num [primePair, factor] at h
  have ub : 2 ≤ u := by omega
  obtain ⟨h₁, h₂⟩ := h
  simp only [factor, Int.natAbs_mul, Nat.prime_mul_iff] at h₁ h₂
  have big : 1 < u ^ 2 + 4 * u * v + v ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ u - 2 by omega) (show 0 ≤ u + 2 by omega),
      mul_nonneg (show 0 ≤ u by omega) hv, sq_nonneg v]
  have diff : u - v = 1 := by rcases h₁ with ht | ht <;> omega
  have vb : 1 ≤ v := by omega
  have neg : u ^ 2 + 4 * u * (-v) + (-v) ^ 2 < -1 := by
    have eu : u = v + 1 := by omega
    rw [eu]
    nlinarith [sq_nonneg (v - 1)]
  rcases h₂ with ht | ht <;> omega

lemma noPair {u v : ℤ} (h : primePair u v) : False := by
  have hp := absPair (swapPair (absPair h))
  rcases le_total |u| |v| with hle | hle
  · exact noOrderedPair (abs_nonneg _) hle hp
  · exact noOrderedPair (abs_nonneg _) hle (swapPair hp)

lemma unitFourth (e : GaussianInt) (he : IsUnit e) : e ^ 4 = 1 := by
  obtain ⟨x, y⟩ := e
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr he
  change x * x - (-1) * y * y = 1 at hn
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra! hc <;> nlinarith [sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra! hc <;> nlinarith [sq_nonneg x, sq_nonneg (y + 1), sq_nonneg (y - 1)]
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at hn <;> decide

lemma conjugateCoprime (z : GaussianInt) {a b q : ℕ}
    (hm : z.re - z.im = a) (hp : z.re + z.im = b)
    (hab : a.Coprime b) (hq : Nat.Coprime 2 q)
    (hz : z * star z = (q : GaussianInt) ^ 3) : IsCoprime z (star z) := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hd hc
  -- The sum and a rotated difference give twice each coordinate.
  have ds := dvd_add hd hc
  have di := dvd_mul_of_dvd_left (dvd_sub hd hc) (Zsqrtd.sqrtd : GaussianInt)
  have da : d ∣ 2 * (a : GaussianInt) := by
    convert dvd_add ds di using 1
    ext <;> simp [sub_eq_add_neg]
    linarith
  have db : d ∣ 2 * (b : GaussianInt) := by
    convert dvd_sub ds di using 1
    ext <;> simp [sub_eq_add_neg]
    linarith
  obtain ⟨s, t, hst⟩ := hab.cast (R := GaussianInt)
  have dt : d ∣ 2 := by
    have eqt : (2 : GaussianInt) = (2 * a) * s + (2 * b) * t := by
      linear_combination -2 * hst
    rw [eqt]
    exact dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left db _)
  have cop : IsCoprime (2 : GaussianInt) (q : GaussianInt) := by
    simpa using hq.cast (R := GaussianInt)
  apply (cop.pow_right (n := 3)).isUnit_of_dvd' dt
  rw [← hz]
  exact dvd_mul_of_dvd_left hd _

lemma cubePair (z w : GaussianInt) (hw : w ^ 3 = z) {a b : ℕ}
    (ha : a.Prime) (hb : b.Prime)
    (hm : z.re - z.im = a) (hp : z.re + z.im = b) : primePair w.re w.im := by
  rw [← hw] at hm hp
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hm hp
  have fm : factor w.re w.im = b := by unfold factor; linarith only [hp]
  have fp : factor w.re (-w.im) = a := by unfold factor; linarith only [hm]
  simpa only [primePair, fm, fp, Int.natAbs_natCast] using And.intro hb ha

end OMA.A397790

open OMA.A397790

theorem OMA.solution : OMA.R_oeis_a397790_R1.H2 := by
  intro a b q ha hb hq hab _ eqn
  have al := ha.two_le
  have bo := hb.eq_two_or_odd.resolve_left (by omega)
  have ao := ha.eq_two_or_odd.resolve_left (by
    intro he
    have bm : b ^ 2 % 2 = 1 := by rw [Nat.pow_mod, bo]
    rw [he] at eqn
    omega)
  have ab : 3 ≤ a := by omega
  have bb : 4 ≤ b := by omega
  have qn : 2 ≠ q := by
    rintro rfl
    nlinarith [Nat.pow_le_pow_left ab 2, Nat.pow_le_pow_left bb 2]
  let z : GaussianInt := ⟨((a : ℤ) + b)/2, ((b : ℤ) - a)/2⟩
  have hm : z.re - z.im = a := by dsimp [z]; omega
  have hp : z.re + z.im = b := by dsimp [z]; omega
  have hi : 2 * (q : ℤ) ^ 3 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast eqn
  rw [← hm, ← hp] at hi
  have hn : z.norm = (q : ℤ) ^ 3 := by rw [Zsqrtd.norm_def]; nlinarith only [hi]
  have hz : z * star z = (q : GaussianInt) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]
    push_cast
    rfl
  have cop := conjugateCoprime z hm hp ((Nat.coprime_primes ha hb).mpr hab.ne)
    ((Nat.coprime_primes Nat.prime_two hq).mpr qn) hz
  obtain ⟨w, e, he⟩ := exists_associated_pow_of_mul_eq_pow' cop hz
  -- A Gaussian unit is itself the cube of its third power.
  have hu := unitFourth (e : GaussianInt) e.isUnit
  have cube : (w * (e : GaussianInt) ^ 3) ^ 3 = z := by
    calc
      _ = w ^ 3 * ((e : GaussianInt) ^ 4) ^ 2 * e := by ring
      _ = z := by simpa [hu] using he
  exact noPair (cubePair z _ cube ha hb hm hp)
