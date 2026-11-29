import OMAStatements.S_oeis_a363409
import Mathlib

/-!
# OEIS A363409: the type 1 primes up to 101

Outline. Write t = sqrt(-2) and P(n) = Product_{k=1..n} (1 + k*t) in Z[t], so a(n) = Re P(n).
Since 1 + (p+k)*t = (1 + k*t) + p*t, we get P(p+n) = P(p) * (P(n) + p*z) for some z, hence modulo p
Re P(p+n) = Re P(p) * Re P(n) - 2 * Im P(p) * Im P(n). If p divides 2 * Im P(p), then
Re P(p+n) = Re P(p) * Re P(n) mod p, and if moreover Re P(n) is nonzero mod p for all n <= p, an
induction shows that p divides no a(n). For the eleven listed primes these finitely many residues
are checked by a kernel computation; every other prime up to 101 divides an explicit term.
-/

open OMA.S_oeis_a363409

namespace OMA.A363409Proof

def P (n : ℕ) : Zsqrtd (-2) :=
  ∏ k ∈ Finset.Icc 1 n, (⟨1, k⟩ : Zsqrtd (-2))

lemma complex_root :
    ((Real.sqrt 2 : ℂ) * Complex.I) * ((Real.sqrt 2 : ℂ) * Complex.I) =
      ((-2 : ℤ) : ℂ) := by
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, hs]
  norm_num

lemma a_eq_re (n : ℕ) : a n = ((P n).re : ℝ) := by
  let φ : Zsqrtd (-2) →+* ℂ :=
    Zsqrtd.lift ⟨(Real.sqrt 2 : ℂ) * Complex.I, complex_root⟩
  have hprod : φ (P n) =
      ∏ k ∈ Finset.Icc 1 n, (1 + (k : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I) := by
    simp only [P, map_prod]
    apply Finset.prod_congr rfl
    intro k hk
    simp [φ, Zsqrtd.lift, mul_assoc]
  have hre : (φ (P n)).re = ((P n).re : ℝ) := by
    simp [φ, Zsqrtd.lift]
  unfold a
  rw [← hprod, hre]

lemma P_succ (n : ℕ) : P (n + 1) = P n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ := by
  unfold P
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma shift (p n : ℕ) :
    ∃ z : Zsqrtd (-2), P (p + n) = P p * (P n + (p : Zsqrtd (-2)) * z) := by
  induction n with
  | zero => exact ⟨0, by simp [P]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have hk : (⟨1, ((p + n + 1 : ℕ) : ℤ)⟩ : Zsqrtd (-2)) =
        ⟨1, ((n + 1 : ℕ) : ℤ)⟩ + (p : Zsqrtd (-2)) * ⟨0, 1⟩ := by
      ext <;> simp; ring
    refine ⟨z * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ + P n * ⟨0, 1⟩ + (p : Zsqrtd (-2)) * z * ⟨0, 1⟩, ?_⟩
    rw [show p + (n + 1) = (p + n) + 1 by ring, P_succ, P_succ, hz, hk]
    ring

lemma re_shift (p n : ℕ) : ((P (p + n)).re : ZMod p) =
    ((P p).re : ZMod p) * ((P n).re : ZMod p) -
      2 * ((P p).im : ZMod p) * ((P n).im : ZMod p) := by
  obtain ⟨z, hz⟩ := shift p n
  rw [hz]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  push_cast
  rw [ZMod.natCast_self]
  ring

lemma never_zero (p : ℕ) (hp : p.Prime)
    (h1 : ∀ n < p, ((P n).re : ZMod p) ≠ 0) (h2 : ((P p).re : ZMod p) ≠ 0)
    (h3 : 2 * ((P p).im : ZMod p) = 0) : ∀ n, ((P n).re : ZMod p) ≠ 0 := by
  have := Fact.mk hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < p
    · exact h1 n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = p + m := ⟨n - p, by omega⟩
      rw [re_shift, h3, zero_mul, sub_zero]
      exact mul_ne_zero h2 (ih m (by have := hp.pos; omega))

def step (p k : ℕ) (x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (x.1 - 2 * (k : ZMod p) * x.2, x.2 + (k : ZMod p) * x.1)

def S (p : ℕ) : ℕ → ZMod p × ZMod p
  | 0 => (1, 0)
  | n + 1 => step p (n + 1) (S p n)

lemma S_eq (p n : ℕ) : S p n = (((P n).re : ZMod p), ((P n).im : ZMod p)) := by
  induction n with
  | zero => simp [S, P]
  | succ n ih =>
    rw [S, ih, P_succ]
    simp only [step, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    ext <;> simp only <;> ring

lemma type_one_iff (p : ℕ) :
    TypeOne p ↔ p.Prime ∧ ∀ n, ((P n).re : ZMod p) ≠ 0 := by
  unfold TypeOne
  refine and_congr Iff.rfl (forall_congr' fun n => ?_)
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, not_iff_not]
  constructor
  · rintro ⟨q, hq⟩
    rw [a_eq_re] at hq
    exact ⟨q, by exact_mod_cast hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [a_eq_re, hq]; push_cast; rfl⟩

def L : List ℕ := [2, 5, 13, 23, 29, 31, 47, 53, 61, 71, 101]

def W : List (ℕ × ℕ) :=
  [(3, 2), (7, 3), (11, 7), (17, 12), (19, 16), (37, 13), (41, 26), (43, 6), (59, 41),
    (67, 57), (73, 67), (79, 8), (83, 46), (89, 69), (97, 16)]

lemma L_good : ∀ p ∈ L, p.Prime ∧ (∀ n < p, (S p n).1 ≠ 0) ∧ (S p p).1 ≠ 0 ∧
    2 * (S p p).2 = 0 := by
  decide +kernel

lemma W_good : ∀ q ∈ W, (S q.1 q.2).1 = 0 := by
  decide +kernel

lemma enum : ∀ p < 102, p.Prime → p ∈ L ∨ ∃ q ∈ W, q.1 = p := by
  decide +kernel

end OMA.A363409Proof

open OMA.A363409Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a363409.main := by
  ext p
  simp only [Set.mem_ofPred_eq, type_one_iff]
  constructor
  · rintro ⟨⟨hp, hall⟩, hle⟩
    rcases enum p (by omega) hp with hL | ⟨q, hq, rfl⟩
    · simpa [L] using hL
    · exact (hall q.2 (by simpa [S_eq] using W_good q hq)).elim
  · intro h
    have hle : p ≤ 101 := by simp at h; omega
    obtain ⟨hp, h1, h2, h3⟩ := L_good p (by simpa [L] using h)
    simp only [S_eq] at h1 h2 h3
    exact ⟨⟨hp, never_zero p hp h1 h2 h3⟩, hle⟩
