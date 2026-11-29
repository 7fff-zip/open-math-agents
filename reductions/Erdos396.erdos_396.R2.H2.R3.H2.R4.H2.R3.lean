import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
import Mathlib

-- uses note #274748
-- uses note #274756
-- uses note #274767
-- uses note #274774
-- uses note #274780
-- uses note #274786
-- uses note #274795

/-!
# Radical compatibility above a power cutoff, in density form (`R2.H2.R3.H2.R4.H2.R3`)

The step asks, for every `k`, for a cutoff `B ≥ 2 k + 2` such that on every `B`-smooth
progression `n = M (t + 1) - 1` more than `(k + 1) (T / B + √(M T) + 1)` indices `t < T` have a
Legendre jump at some scale `j ≥ 2` at every prime `p > B` dividing a window entry `n - i`
(`i ≤ k`).

* `H1` (the middle primes, proved below as `middle_primes`): if `Q ^ (d + 1) ≤ T`, the indices
  `t < T` at which some prime `B < p ≤ Q` divides `n (n - 1) ⋯ (n - k)` but not `C(2n, n)` number
  at most `8 (k + 1) (2/3) ^ d T`, uniformly in the `B`-smooth multiplier `M`. This is the
  power-cutoff estimate of note 274748 by @Zziggurat (Lean certificate in notes 274756 to 274795),
  built on the residue-block injection of `R2.H2.R5`: the units digit is fixed by `p ∣ n - i`, the
  progression permutes residues modulo `p ^ (s + 1)`, a carry-free residue has every digit in the
  lower half, and the prime sum is weighted by `log p / p` through Legendre's formula for `Q!`.
* `H2` (the large primes, the remaining core): for every `k` there are an exponent `d` and a
  constant `C > 0` with `32 C (k + 1) 2 ^ d < 3 ^ d` such that for every multiplier `M > k + 1` and
  every bound `A`, some cutoff `Q ≥ A` and range `T ≥ Q ^ (d + 1)` have at least `T / C` indices
  `t < T` whose window is radically compatible above `Q`: every prime `p > Q` dividing
  `n (n - 1) ⋯ (n - k)` divides `C(2n, n)`.

`H2` is smaller than the step: it concerns only primes above a cutoff that may be a fixed power
`T ^ (1 / (d + 1))` of the range, so each window entry has at most `d + 2` of them; it has no
`B` and no square-root term (a prime `q ∣ M` with `q > k + 1` never divides a window entry, since
`n - i ≡ -(i + 1) (mod q)`); the middle primes `(B, Q]` are paid for unconditionally by `H1`; and
the density only has to beat the loss `32 (k + 1) (2/3) ^ d` of `H1` at one exponent `d`, so any
positive density that is uniform in the cutoff exponent implies `H2`. In `main` the cutoff is
`B = 8 C (k + 1) + 2 k + 2`, the bound is `A = 64 C ^ 2 (k + 1) ^ 2 M + B`, and Kummer's theorem
turns `p ∣ C(2n, n)` with `n ≡ i (mod p)`, `2 i < p`, into a jump at a scale `j ≥ 2`.
Heuristically the density in `H2` is about `c ^ (k + 1)` for an absolute `c > 0`; already its
necessary condition, a positive proportion of runs of `k + 1` consecutive `√(2n)`-smooth
integers, is beyond Hildebrand's stability threshold `(k - 1) / k` for runs of length `k + 1 ≥ 3`.
-/

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R3 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2
-- Credit: @usjpin
-- The middle-prime certificate below (from `split_remainder` to `power_cutoff`) is the code of
-- notes 274756 to 274795 by @Zziggurat, with its `endpoint` abbreviation written out.

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3

open Nat Finset
open scoped Classical BigOperators

private theorem split_remainder {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (n : ℕ) :
    n % (p * m) = n % m + (n / m % p) * m := by
  let x := n % m
  let u := n / m
  let a := u % p
  have hx : x < m := mod_lt _ hm
  have ha : a < p := mod_lt _ hp
  have he : n = x + a * m + (p * m) * (u / p) := calc
    n = x + m * u := (mod_add_div _ _).symm
    _ = x + m * (a + p * (u / p)) := congrArg (fun v => x + m * v) (mod_add_div u p).symm
    _ = _ := by ring
  have hlt : x + a * m < p * m := by
    have h := Nat.mul_le_mul_right m (show a + 1 ≤ p by omega)
    rw [add_mul, one_mul] at h
    omega
  change n % (p * m) = x + a * m
  rw [he, add_mul_mod_self_left, mod_eq_of_lt hlt]

-- Kummer's sufficiency direction is also used by the proof of R2.H2.R2.H1.
private theorem no_carry {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n.centralBinom) (j : ℕ) :
    2 * (n % p ^ (j + 1)) < p ^ (j + 1) := by
  by_contra! h
  apply hn
  rw [hp.dvd_iff_one_le_factorization (centralBinom_ne_zero n), centralBinom_eq_two_mul_choose,
    two_mul, factorization_choose' hp (by omega : log p (n + n) < j + 2 + log p (n + n))]
  apply card_pos.mpr
  exact ⟨j + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩

private theorem digit_bound (h n j : ℕ) (hn : ¬ (2 * h + 1) ∣ n.centralBinom)
    (hp : (2 * h + 1).Prime) : n / (2 * h + 1) ^ j % (2 * h + 1) < h + 1 := by
  let p := 2 * h + 1
  let m := p ^ j
  have hm : 0 < m := pow_pos (by dsimp [p]; omega) _
  have hlt := no_carry hp hn j
  change 2 * (n % p ^ (j + 1)) < p ^ (j + 1) at hlt
  rw [_root_.pow_succ', split_remainder (by dsimp [p]; omega) hm] at hlt
  by_contra! hf
  have hbig : p ≤ 2 * (n / m % p) := by dsimp [p, m] at *; omega
  have h := Nat.mul_le_mul_right m hbig
  rw [mul_assoc] at h
  change 2 * (n % m + (n / m % p) * m) < p * m at hlt
  omega

/-- The first digit is shared by every element, so it does not enter the encoding. -/
theorem fixed_digit_count (M T h s i : ℕ) (hM : 0 < M)
    (hp : (2 * h + 1).Prime) (hcop : (2 * h + 1).Coprime M) :
    ((range T).filter fun t => (M * (t + 1) - 1) % (2 * h + 1) = i ∧
      ¬ (2 * h + 1) ∣ ((M * (t + 1) - 1)).centralBinom).card ≤
        (T / (2 * h + 1) ^ (s + 1) + 1) * (h + 1) ^ s := by
  let p := 2 * h + 1
  let m := p ^ (s + 1)
  let F := (range T).filter fun t => (M * (t + 1) - 1) % p = i ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom
  let encode (t : ℕ) : ℕ × (Fin s → Fin (h + 1)) :=
    (t / m, fun j => ⟨((M * (t + 1) - 1) / p ^ (j.val + 1) % p) % (h + 1), mod_lt _ (by omega)⟩)
  have hm : 0 < m := pow_pos (by dsimp [p]; omega) _
  let target := (range (T / m + 1)) ×ˢ (univ : Finset (Fin s → Fin (h + 1)))
  change F.card ≤ _
  suffices hf : F.card ≤ target.card by simpa [target, m, p] using hf
  apply card_le_card_of_injOn encode
  · intro t ht
    have htT := mem_range.mp (mem_filter.mp ht).1
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)), mem_univ _⟩
  · intro t ht u hu hcode
    have hdiv : t / m = u / m := congrArg Prod.fst hcode
    obtain ⟨ht0, htd⟩ := (mem_filter.mp ht).2
    obtain ⟨hu0, hud⟩ := (mem_filter.mp hu).2
    have hPrefix (j : ℕ) (hj : j ≤ s) : (M * (t + 1) - 1) % p ^ (j + 1) = (M * (u + 1) - 1) % p ^ (j + 1) := by
      induction j with
      | zero => simpa using ht0.trans hu0.symm
      | succ j ih =>
          have hd := congrArg (fun e : ℕ × (Fin s → Fin (h + 1)) => (e.2 ⟨j, by omega⟩).val) hcode
          change ((M * (t + 1) - 1) / p ^ (j + 1) % p) % (h + 1) =
            ((M * (u + 1) - 1) / p ^ (j + 1) % p) % (h + 1) at hd
          rw [mod_eq_of_lt (digit_bound h _ (j + 1) htd hp),
            mod_eq_of_lt (digit_bound h _ (j + 1) hud hp)] at hd
          rw [_root_.pow_succ', split_remainder (by dsimp [p]; omega) (pow_pos (by dsimp [p]; omega) _),
            split_remainder (by dsimp [p]; omega) (pow_pos (by dsimp [p]; omega) _), ih (by omega), hd]
    have hres : (M * (t + 1) - 1) ≡ (M * (u + 1) - 1) [MOD m] := hPrefix s le_rfl
    have hplus (v : ℕ) : (M * (v + 1) - 1) + 1 = M * (v + 1) := by
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
    have heq := hres.add_right 1
    rw [hplus t, hplus u] at heq
    have hmod := Nat.ModEq.add_right_cancel' 1 (heq.cancel_left_of_coprime (hcop.pow_left (s + 1)))
    have ht' := mod_add_div t m
    have hu' := mod_add_div u m
    change t % m = u % m at hmod
    rw [hmod, hdiv] at ht'
    exact ht'.symm.trans hu'

/-- A prime only contributes failures at the shifts at which it divides a factor. -/
theorem one_prime_window (k M T p s : ℕ) (hM : k < M) (hp : p.Prime)
    (hodd : 2 < p) (hkp : k < p) (hcop : p.Coprime M) (hperiod : p ^ (s + 1) ≤ T) :
    p * 3 ^ s * ((range T).filter fun t =>
      p ∣ ((M * (t + 1) - 1)).descFactorial (k + 1) ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom).card ≤
        (k + 1) * (2 * 2 ^ s * T) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have he : p = 2 * h + 1 := by omega
  subst p
  let p := 2 * h + 1
  let m := p ^ (s + 1)
  let F := (range T).filter fun t =>
    p ∣ ((M * (t + 1) - 1)).descFactorial (k + 1) ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom
  let D (i : ℕ) := (range T).filter fun t => (M * (t + 1) - 1) % p = i ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom
  have hSub : F ⊆ (range (k + 1)).biUnion D := by
    intro t ht
    obtain ⟨htT, hd, hbad⟩ := mem_filter.mp ht
    rw [Nat.descFactorial_eq_prod_range] at hd
    obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hin : i ≤ (M * (t + 1) - 1) := by
      have hmle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
      have := mem_range.mp hi
      omega
    have hip : i < p := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans_lt hkp
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr
      ⟨htT, Nat.mod_eq_of_modEq (Nat.modEq_of_dvd' hin hdi).symm hip, hbad⟩⟩
  have hCard : F.card ≤ (k + 1) * ((T / m + 1) * (h + 1) ^ s) := by
    calc
      _ ≤ ((range (k + 1)).biUnion D).card := card_le_card hSub
      _ ≤ ∑ i ∈ range (k + 1), (D i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), (T / m + 1) * (h + 1) ^ s :=
        sum_le_sum (fun i _ => fixed_digit_count M T h s i (by omega) hp hcop)
      _ = _ := by simp
  have hRate : 3 ^ s * (h + 1) ^ s ≤ 2 ^ s * p ^ s := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by dsimp [p]; omega) _
  have hBlk : (T / m + 1) * m ≤ 2 * T := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self T m
    change m ≤ T at hperiod
    omega
  change p * 3 ^ s * F.card ≤ _
  calc
    _ ≤ p * 3 ^ s * ((k + 1) * ((T / m + 1) * (h + 1) ^ s)) := Nat.mul_le_mul_left _ hCard
    _ = (k + 1) * ((T / m + 1) * p) * (3 ^ s * (h + 1) ^ s) := by ring
    _ ≤ (k + 1) * ((T / m + 1) * p) * (2 ^ s * p ^ s) := Nat.mul_le_mul_left _ hRate
    _ = ((k + 1) * 2 ^ s) * ((T / m + 1) * m) := by dsimp [m]; rw [_root_.pow_succ]; ring
    _ ≤ ((k + 1) * 2 ^ s) * (2 * T) := Nat.mul_le_mul_left _ hBlk
    _ = _ := by ring

/-- A weighted prime sum bound from the first term of Legendre's formula. -/
theorem prime_log_weight (Q : ℕ) (hQ : 0 < Q) :
    (∑ p ∈ (Icc 1 Q).filter Nat.Prime, Real.log p / (p : ℝ)) ≤ 2 * Real.log Q := by
  let P := (Icc 1 Q).filter Nat.Prime
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hSum : ∑ p ∈ P, (Q : ℝ) / 2 * (Real.log p / (p : ℝ)) ≤ Real.log (Q.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    have hSubset : P ⊆ Q.factorial.factorization.support := by
      intro p hp
      obtain ⟨hr, hpr⟩ := mem_filter.mp hp
      change p ∈ Q.factorial.primeFactors
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_factorial.mpr (mem_Icc.mp hr).2, Nat.factorial_ne_zero Q⟩
    refine (sum_le_sum (fun p hp => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg hSubset (fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    have hle : p ≤ Q := (mem_Icc.mp hr).2
    have hpReal : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hf : Q / p ≤ Q.factorial.factorization p := by
      rw [Nat.factorization_factorial hpr (Nat.lt_add_one (Nat.log p Q))]
      have hlog : 1 ≤ Nat.log p Q := (Nat.le_log_iff_pow_le hpr.one_lt hQ.ne').2 (by simpa using hle)
      simpa only [_root_.pow_one] using (Finset.single_le_sum
        (s := Ico 1 (Nat.log p Q + 1)) (f := fun i => Q / p ^ i) (fun _ _ => Nat.zero_le _)
        (a := 1) (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog⟩))
    have hFloor : Q ≤ 2 * (Q / p) * p := by
      have hDiv : 1 ≤ Q / p := (Nat.le_div_iff_mul_le hpr.pos).2 (by simpa using hle)
      have hMod := Nat.mod_lt Q hpr.pos
      have hEq := Nat.mod_add_div Q p
      have hBase : p ≤ p * (Q / p) := Nat.le_mul_of_pos_right p hDiv
      rw [mul_assoc, mul_comm (Q / p) p, two_mul]
      omega
    have hfReal : (Q : ℝ) / (2 * p) ≤ ↑(Q.factorial.factorization p) := by
      apply (div_le_iff₀ (by positivity)).2
      have hr : (Q : ℝ) ≤ (2 * (Q.factorial.factorization p : ℝ)) * p := by
        exact_mod_cast hFloor.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hf))
      nlinarith
    calc
      _ = ((Q : ℝ) / (2 * p)) * Real.log p := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hfReal (Real.log_natCast_nonneg _)
  rw [← Finset.mul_sum] at hSum
  have hFact : Real.log (Q.factorial : ℝ) ≤ (Q : ℝ) * Real.log Q := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast Nat.factorial_pos Q) ?_
    exact_mod_cast Nat.factorial_le_pow Q
  have hScaled := hSum.trans hFact
  change ∑ p ∈ P, Real.log p / (p : ℝ) ≤ _
  apply (mul_le_mul_iff_of_pos_left hQreal).mp
  calc
    _ = 2 * ((Q : ℝ) / 2 * ∑ p ∈ P, Real.log p / (p : ℝ)) := by ring
    _ ≤ 2 * ((Q : ℝ) * Real.log Q) := mul_le_mul_of_nonneg_left hScaled (by norm_num)
    _ = _ := by ring

private theorem antitone_shift_exponential : Antitone (fun s : ℕ => ((s : ℝ) + 2) * (2 / 3 : ℝ) ^ s) := by
  apply antitone_nat_of_succ_le
  intro s
  push_cast
  rw [_root_.pow_succ]
  have hs : (0 : ℝ) ≤ s := by positivity
  have h : ((s : ℝ) + 1 + 2) * (2 / 3) ≤ (s : ℝ) + 2 := by linarith
  calc
    _ = ((s : ℝ) + 1 + 2) * (2 / 3) * (2 / 3 : ℝ) ^ s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- Control every prime up to a fixed power of the progression length. -/
theorem power_cutoff (k M B Q T d : ℕ) (hM : k < M) (hB : 2 ≤ B) (hk : k ≤ B)
    (hQ : 0 < Q) (hT : 1 < T) (hperiod : Q ^ (d + 1) ≤ T)
    (hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    (((range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
      p ∣ ((M * (t + 1) - 1)).descFactorial (k + 1) ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom).card : ℝ) ≤
        8 * (k + 1) * (2 / 3 : ℝ) ^ d * T := by
  let P := (Ioc B Q).filter Nat.Prime
  let F (p : ℕ) := (range T).filter fun t =>
    p ∣ ((M * (t + 1) - 1)).descFactorial (k + 1) ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom
  let E := (range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
    p ∣ ((M * (t + 1) - 1)).descFactorial (k + 1) ∧ ¬ p ∣ ((M * (t + 1) - 1)).centralBinom
  let C : ℝ := 2 * (k + 1) * T * (((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d) / Real.log T
  have hTreal : (1 : ℝ) < T := by exact_mod_cast hT
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos hTreal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSub : E ⊆ P.biUnion F := by
    intro t ht
    obtain ⟨htT, p, hpRange, hp, hd, hbad⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpRange, hp⟩, mem_filter.mpr ⟨htT, hd, hbad⟩⟩
  have hCard : (E.card : ℝ) ≤ ∑ p ∈ P, ((F p).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_biUnion_le (s := P) (t := F))
  have hEach (p : ℕ) (hp : p ∈ P) : ((F p).card : ℝ) ≤ C * (Real.log p / (p : ℝ)) := by
    obtain ⟨hRange, hPrime⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hRange
    let s := Nat.log p T - 1
    have hLogLower : d + 1 ≤ Nat.log p T := (Nat.le_log_iff_pow_le hPrime.one_lt (by omega)).2
      ((Nat.pow_le_pow_left hr _).trans hperiod)
    have hs : s + 1 = Nat.log p T := by dsimp [s]; omega
    have hd : d ≤ s := by omega
    have hnat := one_prime_window k M T p s hM hPrime (by omega) (by omega)
      ((hPrime.coprime_iff_not_dvd).mpr (fun hdvd => (not_le_of_gt hl) (hSmooth p hPrime hdvd)))
      (by rw [hs]; exact Nat.pow_log_le_self p (by omega))
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hPrime.pos
    have hLogP : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg _
    have hPower : Real.log (T : ℝ) ≤ ((s : ℝ) + 2) * Real.log p := by
      have hpow : T ≤ p ^ (s + 2) := by
        rw [show s + 2 = (Nat.log p T).succ by omega]
        exact (Nat.lt_pow_succ_log_self hPrime.one_lt T).le
      have hreal : (T : ℝ) ≤ (p : ℝ) ^ (s + 2) := by exact_mod_cast hpow
      simpa [Real.log_pow] using (Real.log_le_log (show (0 : ℝ) < T by linarith) hreal)
    have hDecay : (2 / 3 : ℝ) ^ s ≤ (((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d) * Real.log p / Real.log T := by
      apply (le_div_iff₀ hlogT).2
      calc
        _ ≤ (2 / 3 : ℝ) ^ s * (((s : ℝ) + 2) * Real.log p) :=
          mul_le_mul_of_nonneg_left hPower (by positivity)
        _ = (((s : ℝ) + 2) * (2 / 3 : ℝ) ^ s) * Real.log p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (antitone_shift_exponential hd) hLogP
    have hWindow : ((F p).card : ℝ) ≤ 2 * (k + 1) * T * ((2 / 3 : ℝ) ^ s / p) := by
      have hc : (p : ℝ) * (3 : ℝ) ^ s * ((F p).card : ℝ) ≤ (k + 1 : ℝ) * (2 * 2 ^ s * T) := by
        exact_mod_cast hnat
      apply (mul_le_mul_iff_of_pos_left (show 0 < (p : ℝ) * (3 : ℝ) ^ s by positivity)).mp
      refine hc.trans_eq ?_
      rw [div_pow]
      field_simp
    refine hWindow.trans ?_
    calc
      _ ≤ 2 * (k + 1) * T * (((((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d) * Real.log p / Real.log T) / p) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDecay hpPos.le) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hPL : (∑ p ∈ P, Real.log p / (p : ℝ)) ≤ 2 * Real.log Q := by
    refine (sum_le_sum_of_subset_of_nonneg (t := (Icc 1 Q).filter Nat.Prime) ?_ ?_).trans (prime_log_weight Q hQ)
    · intro p hp
      obtain ⟨hpr, hprime⟩ := mem_filter.mp hp
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hpr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hhi⟩, hprime⟩
    · intro p _ _
      exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hLogQ : ((d : ℝ) + 1) * Real.log Q ≤ Real.log T := by
    have hpow : (Q : ℝ) ^ (d + 1) ≤ T := by exact_mod_cast hperiod
    simpa [Real.log_pow] using Real.log_le_log (show 0 < (Q : ℝ) ^ (d + 1) by positivity) hpow
  have hFinal : C * (2 * Real.log Q) ≤ 8 * (k + 1) * (2 / 3 : ℝ) ^ d * T := by
    have hQlog := Real.log_natCast_nonneg Q
    have h : ((d : ℝ) + 2) * Real.log Q ≤ 2 * Real.log T := by
      have haux : ((d : ℝ) + 2) ≤ 2 * ((d : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [mul_le_mul_of_nonneg_right haux hQlog]
    dsimp [C]
    rw [div_mul_eq_mul_div, div_le_iff₀ hlogT]
    calc
      _ = (4 * (k + 1) * (2 / 3 : ℝ) ^ d * T) * (((d : ℝ) + 2) * Real.log Q) := by ring
      _ ≤ (4 * (k + 1) * (2 / 3 : ℝ) ^ d * T) * (2 * Real.log T) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  change (E.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, ((F p).card : ℝ) := hCard
    _ ≤ ∑ p ∈ P, C * (Real.log p / (p : ℝ)) := sum_le_sum hEach
    _ = C * ∑ p ∈ P, Real.log p / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * Real.log Q) := mul_le_mul_of_nonneg_left hPL hC
    _ ≤ _ := hFinal


/-- The middle-prime estimate of note 274748, for every set of failing indices. -/
theorem middle_primes_aux (k M B Q T d : ℕ) (hM : k < M) (hB : 2 ≤ B) (hk : k ≤ B)
    (hQ : 0 < Q) (hT : 1 < T) (hperiod : Q ^ (d + 1) ≤ T)
    (hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) (E : Finset ℕ) (hE : E ⊆ range T)
    (hbad : ∀ t ∈ E, ∃ p ∈ Ioc B Q, p.Prime ∧
      p ∣ (M * (t + 1) - 1).descFactorial (k + 1) ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) :
    3 ^ d * E.card ≤ 8 * (k + 1) * 2 ^ d * T := by
  have hreal := power_cutoff k M B Q T d hM hB hk hQ hT hperiod hSmooth
  have hcard : (E.card : ℝ) ≤ 8 * (k + 1) * (2 / 3 : ℝ) ^ d * T := by
    refine le_trans ?_ hreal
    exact Nat.cast_le.mpr (card_le_card (fun t ht => mem_filter.mpr ⟨hE ht, hbad t ht⟩))
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have key : ((3 ^ d * E.card : ℕ) : ℝ) ≤ ((8 * (k + 1) * 2 ^ d * T : ℕ) : ℝ) := by
    push_cast
    calc (3 : ℝ) ^ d * E.card ≤ 3 ^ d * (8 * (k + 1) * (2 / 3 : ℝ) ^ d * T) :=
          mul_le_mul_of_nonneg_left hcard h3.le
      _ = 8 * (k + 1) * ((3 : ℝ) ^ d * (2 / 3 : ℝ) ^ d) * T := by ring
      _ = 8 * (k + 1) * 2 ^ d * T := by rw [← mul_pow]; norm_num
  exact Nat.cast_le.mp key

/-- Kummer, read at a prime dividing a window entry: the carry sits at a scale `j ≥ 2`. -/
theorem kummer_jump {n p i : ℕ} (hp : p.Prime) (hi : 2 * i < p) (hin : i ≤ n)
    (hdvd : p ∣ n - i) (hcb : p ∣ n.centralBinom) :
    ∃ j : ℕ, 2 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j := by
  obtain ⟨c, hc⟩ := hdvd
  have hmod : n % p = i := by
    have hn : n = i + p * c := by omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hp.dvd_iff_one_le_factorization (centralBinom_ne_zero n), centralBinom_eq_two_mul_choose,
    two_mul, factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))] at hcb
  obtain ⟨j, hj⟩ := card_pos.mp hcb
  obtain ⟨hjI, hcarry⟩ := mem_filter.mp hj
  have hj1 := (mem_Ico.mp hjI).1
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj : j = 1 := by omega
    rw [hj, pow_one, hmod] at hcarry
    omega
  refine ⟨j, hj2, ?_⟩
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    calc 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) := by rw [Nat.mod_add_div]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  rw [h2n, Nat.add_mul_div_left _ _ hpj]
  have hge : 1 ≤ 2 * (n % p ^ j) / p ^ j := by
    rw [Nat.one_le_div_iff hpj]
    omega
  omega

def H1 : Prop :=
  ∀ k M B Q T d : ℕ, k < M → 2 ≤ B → k ≤ B → 0 < Q → 1 < T → Q ^ (d + 1) ≤ T →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ E : Finset ℕ, E ⊆ range T →
    (∀ t ∈ E, ∃ p ∈ Ioc B Q, p.Prime ∧ p ∣ (M * (t + 1) - 1).descFactorial (k + 1) ∧
      ¬ p ∣ (M * (t + 1) - 1).centralBinom) →
    3 ^ d * E.card ≤ 8 * (k + 1) * 2 ^ d * T

def H2 : Prop :=
  ∀ k : ℕ, ∃ d C : ℕ, 0 < C ∧ 32 * C * (k + 1) * 2 ^ d < 3 ^ d ∧ ∀ M : ℕ, k + 1 < M → ∀ A : ℕ,
    ∃ Q T : ℕ, A ≤ Q ∧ Q ^ (d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom

theorem middle_primes : H1 := by
  intro k M B Q T d hM hB hk hQ hT hperiod hSmooth E hE hbad
  exact middle_primes_aux k M B Q T d hM hB hk hQ hT hperiod hSmooth E hE hbad

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨d, C, hC, hdecay, hcore⟩ := h2 k
  refine ⟨8 * C * (k + 1) + 2 * k + 2, by omega, fun M hkM hsm => ?_⟩
  obtain ⟨Q, T, hAQ, hQT, G, hGT, hGcard, hG⟩ :=
    hcore M hkM (64 * C ^ 2 * (k + 1) ^ 2 * M + 8 * C * (k + 1) + 2 * k + 2)
  set B := 8 * C * (k + 1) + 2 * k + 2 with hB
  set a := 8 * C * (k + 1) with ha
  have hQpos : 0 < Q := by omega
  have hQle : Q ≤ T := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ (d + 1) := Nat.pow_le_pow_right hQpos (by omega)
      _ ≤ T := hQT
  let E := (range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
    p ∣ (M * (t + 1) - 1).descFactorial (k + 1) ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom
  have hE : 3 ^ d * E.card ≤ 8 * (k + 1) * 2 ^ d * T :=
    h1 k M B Q T d (by omega) (by omega) (by omega) hQpos (by omega) hQT hsm E
      (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2)
  refine ⟨T, G \ E, Finset.sdiff_subset.trans hGT, ?_, ?_⟩
  · -- the failing middle-prime indices cost less than a quarter of the density
    have h4CE : 4 * (C * E.card) < T := by
      have hA : 3 ^ d * (4 * (C * E.card)) ≤ 32 * C * (k + 1) * 2 ^ d * T := by
        calc 3 ^ d * (4 * (C * E.card)) = 4 * C * (3 ^ d * E.card) := by ring
          _ ≤ 4 * C * (8 * (k + 1) * 2 ^ d * T) := Nat.mul_le_mul_left _ hE
          _ = 32 * C * (k + 1) * 2 ^ d * T := by ring
      have hB' : 32 * C * (k + 1) * 2 ^ d * T < 3 ^ d * T :=
        Nat.mul_lt_mul_of_pos_right hdecay (by omega)
      exact lt_of_mul_lt_mul_left (hA.trans_lt hB') (Nat.zero_le _)
    have hsd : G.card ≤ (G \ E).card + E.card := card_le_card_sdiff_add_card
    have hCsd : C * G.card ≤ C * (G \ E).card + C * E.card := by
      have h := Nat.mul_le_mul_left C hsd
      rwa [Nat.mul_add] at h
    have hCG : 3 * T < 4 * (C * (G \ E).card) := by omega
    -- the budget of the target is at most three eighths of T / C
    have haB : a ≤ B := by omega
    have hAT : 64 * C ^ 2 * (k + 1) ^ 2 * M ≤ T := by omega
    have hpart1 : a * (T / B) ≤ T := (Nat.mul_le_mul_right _ haB).trans (Nat.mul_div_le T B)
    have hpart2 : a * Nat.sqrt (M * T) ≤ T := by
      have hs := Nat.sqrt_le (M * T)
      have haM : a * a * M ≤ T := by
        have : a * a * M = 64 * C ^ 2 * (k + 1) ^ 2 * M := by rw [ha]; ring
        omega
      have hsq : (a * Nat.sqrt (M * T)) * (a * Nat.sqrt (M * T)) ≤ T * T := by
        calc (a * Nat.sqrt (M * T)) * (a * Nat.sqrt (M * T))
            = a * a * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
          _ ≤ a * a * (M * T) := Nat.mul_le_mul_left _ hs
          _ = (a * a * M) * T := by ring
          _ ≤ T * T := Nat.mul_le_mul_right _ haM
      exact Nat.mul_self_le_mul_self_iff.mp hsq
    have hpart3 : a ≤ T := by omega
    have hX : C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) * 8 ≤ 3 * T := by
      have : C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) * 8 =
          a * (T / B) + a * Nat.sqrt (M * T) + a := by rw [ha]; ring
      omega
    by_contra hcon
    have hle := Nat.mul_le_mul_left C (not_lt.mp hcon)
    omega
  · intro t ht p hp hBp i hik hdvd
    obtain ⟨htG, htE⟩ := mem_sdiff.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hin : i ≤ M * (t + 1) - 1 := by omega
    have hdesc : p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_trans hdvd (Finset.dvd_prod_of_mem (fun i => M * (t + 1) - 1 - i)
        (mem_range.mpr (by omega)))
    have hcb : p ∣ (M * (t + 1) - 1).centralBinom := by
      by_cases hQp : Q < p
      · exact hG t htG p hp hQp hdesc
      · by_contra hnot
        exact htE (mem_filter.mpr ⟨hGT htG, p, mem_Ioc.mpr ⟨hBp, by omega⟩, hp, hdesc, hnot⟩)
    exact kummer_jump hp (by omega) hin hdvd hcb

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3
