import OMAStatements.S_oeis_a053001

-- Credit: @anuragbhatnagar
namespace OMA.R_oeis_a053001_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-!
Use the identity λ * 1 = 1_square, where λ is the Liouville function.
On every nonsquare the difference of the two weighted divisor sums (H2 and H4)
is the square-cofactor von Mangoldt sum. Its nonprime contribution is H3.

H1 is inside the finite range checked by Sorenson and Webster (ANTS XVI).
For H2, cut the hyperbola at N and replace log(m/d)/2 by log(N/d).
Counting the eight residue classes prime to 30 has interval discrepancy at
most 28/15. The weighted mean is (4/15) times the sum over q dividing 30
and positive a of m₁(N/(qa²))/(qa²), with m₁(y) the logarithmically
smoothed sum of μ(v)/v. Ramaré, Math. Comp. 84 (2015), Cor. 1.6, gives
m₁(y) ≥ 0 and m₁(y) ≥ 1249/1250 for y ≥ 222. Keeping a ≤ 1000 gives a
lower bound exceeding 0.8023 times the interval length after discrepancy.

For H3, every surviving composite is p a² with weight (1+v_p(a)) log p.
For a ≤ N^(1/4), Brun–Titchmarsh on the p interval bounds the weight by
(2N/a²) times 14/3 when a ≤ N^(1/8), and times 6 otherwise. For larger a
count multiples of a² up to a = N^(2/3), then count at most one possible a
for each p. Restricting both coordinates to residues prime to 30 gives
less than 0.2764 times the interval length. These are routes to H1–H3.
H4 asks for a uniform one-sided estimate for λ on the larger factor.
-/

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N < 10 ^ 12 →
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop :=
  ∀ N : ℕ, 10 ^ 12 ≤ N →
    8 * (N : ℝ) / 5 ≤
      ∑ k ∈ (Ioo (N ^ 2) ((N + 1) ^ 2)).filter (fun k => k.Coprime 30),
        ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1 < a.2),
          (liouville a.1 : ℝ) * ((Real.log a.2 - Real.log a.1) / 2)

def H3 : Prop :=
  ∀ N : ℕ, 10 ^ 12 ≤ N →
    (∑ k ∈ (Ioo (N ^ 2) ((N + 1) ^ 2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal,
        if IsSquare a.1 ∧ (a.1 ≠ 1 ∨ ¬ a.2.Prime) then Λ a.2 else 0) ≤
      14 * (N : ℝ) / 25

def H4 : Prop :=
  ∀ N : ℕ, 10 ^ 12 ≤ N →
    (∑ k ∈ (Ioo (N ^ 2) ((N + 1) ^ 2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1 < a.2),
        (liouville a.2 : ℝ) * ((Real.log a.2 - Real.log a.1) / 2)) ≤ (N : ℝ)

theorem coprime_square {a b : ℕ} (hc : a.Coprime b) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  constructor
  · rintro ⟨t, ht⟩
    have left {a b : ℕ} (h : a.Coprime b) (ht : a * b = t * t) : IsSquare a := by
      have hunit : IsUnit (GCDMonoid.gcd a b) := by
        change IsUnit (Nat.gcd a b)
        rw [h.gcd_eq_one]
        exact isUnit_one
      obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hunit (k := 2) (by simpa [pow_two] using ht)
      exact ⟨u, by simpa [pow_two] using hu⟩
    exact ⟨left hc ht, left hc.symm (by rwa [mul_comm b a])⟩
  · rintro ⟨ha, hb⟩
    exact ha.mul hb

theorem prime_pow_square {p e : ℕ} (hp : p.Prime) :
    IsSquare (p ^ e) ↔ Even e := by
  constructor
  · rintro ⟨a, h⟩
    have he := congrArg (fun n : ℕ => n.factorization p) h
    have ha : a ≠ 0 := by
      rintro rfl
      simp [hp.ne_zero] at h
    simpa [Nat.factorization_mul ha ha, hp.factorization_pow] using
      (show Even ((p ^ e).factorization p) from ⟨a.factorization p, by
        simpa [Nat.factorization_mul ha ha] using he⟩)
  · rintro ⟨t, rfl⟩
    exact ⟨p ^ t, pow_add _ _ _⟩

theorem nonsquare_weight {k : ℕ} (hs : ¬ IsSquare k) :
    (∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1 < a.2),
      ((liouville a.1 : ℝ) - liouville a.2) * ((Real.log a.2 - Real.log a.1) / 2)) =
    ∑ a ∈ k.divisorsAntidiagonal, if IsSquare a.1 then Λ a.2 else 0 := by
  classical
  let sqIndicator : ArithmeticFunction ℝ :=
    ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩
  have liouville_zeta :
      (liouville : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = sqIndicator := by
    ext n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => simp [sqIndicator, liouville_apply_one]
    | prime_pow p e hp he =>
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      have hv (j : ℕ) : (liouville (p ^ j) : ℝ) = (-1 : ℝ) ^ j := by
        rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
        push_cast
        rfl
      simp_rw [intCoe_apply, hv]
      rw [neg_one_geom_sum]
      simp [sqIndicator, hp.ne_zero, Nat.even_add_one, prime_pow_square hp]
      rcases Nat.even_or_odd e with h | h
      · simp [h, Nat.not_odd_iff_even.mpr h]
      · simp [h, Nat.not_even_iff_odd.mpr h]
    | coprime a b ha hb hc ia ib =>
      have hm := isMultiplicative_liouville.intCast (R := ℝ) |>.mul isMultiplicative_zeta.natCast
      rw [hm.map_mul_of_coprime hc, ia, ib]
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      simp [sqIndicator, ha0, hb0, coprime_square hc]
      split_ifs <;> simp_all
  let w (a : ℕ × ℕ) : ℝ := (Real.log a.2 - Real.log a.1) / 2
  let detector (n : ℕ) : ℝ :=
    ∑ a ∈ n.divisorsAntidiagonal.filter (fun a => a.1 < a.2),
      ((liouville a.1 : ℝ) - liouville a.2) * w a
  have detector_full (k : ℕ) :
      detector k = ∑ a ∈ k.divisorsAntidiagonal, (liouville a.1 : ℝ) * w a := by
    let D := k.divisorsAntidiagonal
    let g (a : ℕ × ℕ) : ℝ := if a.1 < a.2 then (liouville a.2 : ℝ) * w a else 0
    have sw : ∑ a ∈ D, g a = ∑ a ∈ D, g a.swap := by
      refine sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ ?_ ?_ ?_
      all_goals simp [D]
    dsimp only [detector]
    rw [sum_filter]
    change (∑ a ∈ D, _) = _
    have splitSum : (∑ a ∈ D, (if a.1 < a.2 then
        ((liouville a.1 : ℝ) - liouville a.2) * w a else 0)) =
        (∑ a ∈ D, (if a.1 < a.2 then (liouville a.1 : ℝ) * w a else 0)) -
        ∑ a ∈ D, g a := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      by_cases h : a.1 < a.2 <;> simp [h, g, sub_mul]
    rw [splitSum, sw, ← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨d,m⟩ _
    rcases lt_trichotomy d m with h|rfl|h <;> simp [g, w, *, not_lt_of_ge, le_of_lt]
    ring
  change detector k = _
  have hk : k ≠ 0 := by rintro rfl; simp at hs
  have sum0 : (∑ a ∈ k.divisorsAntidiagonal, (liouville a.1 : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f k) liouville_zeta
    change ((liouville : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) k = sqIndicator k at h
    rw [coe_mul_zeta_apply] at h
    rw [Nat.sum_divisorsAntidiagonal (fun i _ => (liouville i : ℝ))]
    simpa [sqIndicator, hk, hs] using h
  calc
    detector k = ∑ a ∈ k.divisorsAntidiagonal, (liouville a.1 : ℝ) * w a := detector_full k
    _ = ∑ a ∈ k.divisorsAntidiagonal, ((liouville a.1 : ℝ) * Real.log a.2 -
        (liouville a.1 : ℝ) * (Real.log k / 2)) := by
      apply sum_congr rfl
      rintro ⟨d,m⟩ h
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp h
      have hdm : d * m ≠ 0 := hprod ▸ hk
      obtain ⟨hd, hm⟩ := mul_ne_zero_iff.mp hdm
      simp [w, ← hprod, Nat.cast_mul, Real.log_mul, hd, hm]
      ring
    _ = ((liouville : ArithmeticFunction ℝ) * log) k := by
      rw [sum_sub_distrib, ← sum_mul, sum0]
      simp [mul_apply, log_apply]
    _ = (sqIndicator * Λ) k := by rw [← zeta_mul_vonMangoldt, ← mul_assoc, liouville_zeta]
    _ = _ := by
      rw [mul_apply]
      apply sum_congr rfl
      rintro ⟨d,m⟩ h
      have hprod := (Nat.mem_divisorsAntidiagonal.mp h).1
      have hd : d ≠ 0 := by rintro rfl; simp_all
      by_cases hsq : IsSquare d <;> simp [sqIndicator, hd, hsq]

theorem large_interval (h2 : H2) (h3 : H3) (h4 : H4) (N : ℕ) (hN : 10 ^ 12 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  classical
  by_contra hnone
  let K := (Ioo (N ^ 2) ((N + 1) ^ 2)).filter (fun k => k.Coprime 30)
  let D (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1 < a.2)
  let w (a : ℕ × ℕ) : ℝ := (Real.log a.2 - Real.log a.1) / 2
  let err (a : ℕ × ℕ) : ℝ :=
    if IsSquare a.1 ∧ (a.1 ≠ 1 ∨ ¬ a.2.Prime) then Λ a.2 else 0
  have exactSum :
      (∑ k ∈ K, ∑ a ∈ D k, (liouville a.1 : ℝ) * w a) -
      (∑ k ∈ K, ∑ a ∈ D k, (liouville a.2 : ℝ) * w a) =
      ∑ k ∈ K, ∑ a ∈ k.divisorsAntidiagonal, err a := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl, hu⟩ := mem_Ioo.mp (mem_filter.mp hk).1
    have hs : ¬ IsSquare k := by
      rintro ⟨t, rfl⟩
      rcases le_or_gt t N with ht | ht
      · exact (not_le_of_gt hl) (by simpa [pow_two] using Nat.mul_le_mul ht ht)
      · have ht' : N + 1 ≤ t := ht
        exact (not_le_of_gt hu) (by simpa [pow_two] using Nat.mul_le_mul ht' ht')
    have hcomp : ¬ k.Prime := fun hp => hnone ⟨k, hp, hl, hu⟩
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul]
    apply (nonsquare_weight hs).trans
    apply sum_congr rfl
    rintro ⟨s, m⟩ hm
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hm).1
    by_cases he : s = 1
    · subst s
      have hmk : m = k := by simpa using hprod
      subst m
      simp [err, hcomp]
    · simp [err, he]
  have lower : 8 * (N : ℝ) / 5 ≤ ∑ k ∈ K, ∑ a ∈ D k, (liouville a.1 : ℝ) * w a := h2 N hN
  have upper : (∑ k ∈ K, ∑ a ∈ D k, (liouville a.2 : ℝ) * w a) ≤ (N : ℝ) := h4 N hN
  have error : (∑ k ∈ K, ∑ a ∈ k.divisorsAntidiagonal, err a) ≤ 14 * (N : ℝ) / 25 := h3 N hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a053001.main := by
  intro h1 h2 h3 h4 n hn
  let N := n - 1
  have hs : N + 1 = n := by dsimp [N]; omega
  have hw : ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
    by_cases small : N < 10 ^ 12
    · exact h1 N (by dsimp [N]; omega) small
    · exact large_interval h2 h3 h4 N (le_of_not_gt small)
  obtain ⟨p, hp, hl, hu⟩ := hw
  rw [hs] at hu
  let P : Set ℕ := {q | q.Prime ∧ q < n ^ 2}
  have hb : BddAbove P := ⟨n ^ 2, fun _ h => le_of_lt h.2⟩
  exact hl.trans_le (le_csSup hb (show p ∈ P from ⟨hp, hu⟩))

end OMA.R_oeis_a053001_R2
