import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1
import Mathlib

/-! Split the window sieve at a power of the interval length. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R2

open Finset Filter
open scoped Classical

/-- A finite sieve on the endpoint. For primes above the kth root of N,
the remainder locates the window hit and at most k quotient parities are
needed. The density bound must be uniform in k for each window length. -/
def H1 : Prop := ∀ L : ℕ, ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ M : ℕ, ∃ N ≥ M,
    N < C * ((range N).filter fun n => L ≤ n ∧ ∀ p ∈ range N,
      p.Prime → N < p^k → n % p < L →
        ∃ j < k, (2*n / p^(j+1)) % 2 = 1).card

/-- The single-integer small-prime estimate follows from Proposition 1
of Ford and Konyagin, Divisibility of the central binomial coefficient,
with exponent one and delta equal to the reciprocal of k. -/
def H2 : Prop := ∀ D : ℕ, ∃ k : ℕ, 0 < k ∧ ∃ K : ℕ, ∀ N ≥ K,
    ∃ E : Finset ℕ, D * E.card ≤ N ∧ ∀ m < N, 0 < m → m ∉ E →
      ∀ p : ℕ, p.Prime → 17 < p → p^k ≤ N → p ∣ m → p ∣ m.centralBinom

theorem carry_of_divisor {p m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hc : p ∣ m.centralBinom) :
    ∃ t : ℕ, p^t ≤ 2 * ((m/p) % p^t) := by
  have pos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero m) hc
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
    (Nat.lt_succ_self (Nat.log p (m+m)))] at pos
  obtain ⟨s, hs⟩ := card_pos.mp pos
  obtain ⟨hb, hcarry⟩ := mem_filter.mp hs
  cases s with
  | zero =>
    have low := (mem_Ico.mp hb).1
    omega
  | succ t =>
    obtain ⟨q, rfl⟩ := hd
    rw [pow_succ', Nat.mul_mod_mul_left, ← Nat.mul_add] at hcarry
    exact ⟨t, by simpa only [Nat.mul_div_cancel_left _ hp.pos, two_mul] using
      (Nat.le_of_mul_le_mul_left hcarry hp.pos)⟩

/-- If twice the low residue fits below the modulus, the quotient of the
doubled integer is even. -/
private theorem carry_of_parity {q d : ℕ} (hd : 0 < d)
    (h : (2*q/d) % 2 = 1) : d ≤ 2*(q % d) := by
  by_contra! small
  have decomp : 2*q = 2*(q%d) + d*(2*(q/d)) := by
    calc
      _ = 2*(q%d + d*(q/d)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [decomp, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt small, zero_add] at h
  omega

/- The digit count, factorial budget and geometric sum below adapt the proof of
Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H2 (PairedSmallPrimes).
That proof credits proposals 45569 and 44525 for the digit and factorial estimates. -/
/-- A high digit of the cofactor forces a carry one place further up in the multiple. -/
private theorem high_digit {p x : ℕ} (hp : p.Prime) (i : ℕ)
    (hi : p ≤ 2*((x/p/p^i)%p)) : p ∣ x.centralBinom := by
  have dig : p ≤ 2*((x/p^(i+1))%p) := by simpa [Nat.div_div_eq_div_mul, pow_succ'] using hi
  let k := i+1+1
  have carry : p^k ≤ 2*(x % p^k) := by
    dsimp [k]; rw [pow_succ p (i+1), Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p^(i+1)) dig, Nat.zero_le (x % p^(i+1))]
  have hk := Nat.le_log_of_pow_le hp.one_lt (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x _)))
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (x+x))), card_pos]
  rw [two_mul] at hk
  exact ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [k]; omega, by omega⟩, by simpa [two_mul] using carry⟩⟩

/-- The free quotient costs at most twice its average block count once `p^j ≤ X`. -/
private theorem digit_tail (X p j : ℕ) (hp : p.Prime) (hb : 17 < p) (hj : 2 ≤ j) (hc : p^j ≤ X) :
    ((((Finset.range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤
      (2*(X:ℝ)/(p:ℝ))*(10/19:ℝ)^(j-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  let box : ℕ → Finset ℕ := Nat.rec (range top) fun _ prev =>
    ((range ((p+1)/2)) ×ˢ prev).image fun z => z.1+p*z.2
  have box_size (a : ℕ) : (box a).card ≤ ((p+1)/2)^a * top := by
    induction a with
    | zero => simp [box]
    | succ a ih =>
      calc
        _ ≤ _ := card_image_le
        _ = _ := card_product _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
        _ = _ := by simp [card_range, pow_succ']; ring
  have in_box (a n : ℕ) (ht : n / p^a < top)
      (low : ∀ j : ℕ, 2*((n/p^j)%p) < p) : n ∈ box a := by
    induction a generalizing n with
    | zero => simpa [box] using ht
    | succ a ih =>
      have h0 := low 0
      simp only [pow_zero, Nat.div_one] at h0
      apply mem_image.mpr
      refine ⟨(n%p,n/p), mem_product.mpr ⟨mem_range.mpr (by omega), ih (n/p) ?_ ?_⟩,
        Nat.mod_add_div ..⟩
      · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht
      · intro k
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using low (k+1)
  have hnat : ((range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card ≤ ((p+1)/2)^s * top := by
    refine (card_le_card_of_injOn (t := box s) (fun x => x/p) ?_ ?_).trans (box_size s)
    · intro x hx
      obtain ⟨hr, hd, hn⟩ := mem_filter.mp hx
      apply in_box
      · rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hr).le)
      · intro k
        exact lt_of_not_ge fun hk => hn (high_digit hp k hk)
    · intro x hx y hy eq
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2.1
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2.1
      change x/p = y/p at eq
      rw [eq] at hx'
      exact hx'.symm.trans hy'
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have h19 : 19 ≤ p := by
    by_contra! h
    have : p = 18 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 18) hp
  have hbaseN : 19*((p+1)/2) ≤ 10*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (10/19:ℝ)*p := by
    have : (19:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 10*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((10/19:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((10/19:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((10/19:ℝ)^s / p) := by gcongr
    _ = _ := by ring

/-- First-power terms in Legendre's formula, weighted by `log p`.
Adapted from `prime_budget` in lefttosolve2/open-math-agents PR 45569. -/
private lemma factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

/-- The reciprocal mass of primes on one integer-logarithm level is bounded uniformly. -/
private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

/-- Sum the digit-box bound over disjoint logarithm levels. -/
private theorem small_tail_bound (X h : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    ((((range X).filter fun x => ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  let bad := (range X).filter fun x => ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j
  let M := fun p => (range X).filter fun x => p ∣ x ∧ ¬p ∣ x.centralBinom
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : bad ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 10/19
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := digit_tail X p j hp hb hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (prime_shell X j hX hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((bad).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

/-- The small-prime hypothesis holds independently of the endpoint sieve. -/
theorem small_prime_estimate : H2 := by
  intro D
  have hz : Tendsto (fun j : ℕ => ((D:ℝ)*(152/9))*(10/19:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 10/19)
      (by norm_num : (10/19:ℝ) < 1)).const_mul ((D:ℝ)*(152/9))
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hz.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  refine ⟨j+2, by omega, 2, fun X hX => ?_⟩
  let E := (range X).filter fun x => ∃ p : ℕ,
    p.Prime ∧ 17 < p ∧ p^(j+2) ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
  have small := small_tail_bound X (j+2) hX (by omega)
  have coef : ((D:ℝ)*(152/9))*(10/19:ℝ)^((j+2)-1) ≤ 1 := (hj (j+1) (by omega)).le
  refine ⟨E, ?_, ?_⟩
  · exact_mod_cast (show (D:ℝ)*E.card ≤ X by
      calc _ ≤ (D:ℝ)*((152/9:ℝ)*X*(10/19:ℝ)^((j+2)-1)) := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg D)
           _ = (((D:ℝ)*(152/9))*(10/19:ℝ)^((j+2)-1))*X := by ring
           _ ≤ 1*(X:ℝ) := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg X)
           _ = _ := one_mul _)
  · intro m hm _ clean p hp hb hpow hd
    by_contra h
    exact clean (mem_filter.mpr ⟨mem_range.mpr hm, p, hp, hb, hpow, hd, h⟩)

private theorem endpoint_test {n i p k : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hi : 2*i < p) (hd : p ∣ n-i)
    (test : n%p = i → ∃ j < k, (2*n / p^(j+1)) % 2 = 1) :
    ∃ t : ℕ, p^t ≤ 2 * (((n-i)/p) % p^t) := by
  obtain ⟨q, hq⟩ := hd
  have hn : n = p*q+i := by omega
  obtain ⟨j, _, h⟩ := test (by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
  have twice : 2*n = p*(2*q)+2*i := by rw [hn]; ring
  rw [pow_succ', ← Nat.div_div_eq_div_mul, twice, Nat.mul_add_div hp.pos,
    Nat.div_eq_of_lt hi, Nat.add_zero] at h
  exact ⟨j, by simpa only [hq, Nat.mul_div_cancel_left _ hp.pos] using
    carry_of_parity (pow_pos hp.pos j) h⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H1 := by
  intro sieve small
  refine ⟨17, fun L => ?_⟩
  obtain ⟨C, many⟩ := sieve L
  refine ⟨2*C, fun M => ?_⟩
  obtain ⟨k, hk, K, sparse⟩ := small (2*C*L)
  obtain ⟨N, hN, count⟩ := many k hk (max (max M K) ((2*L)^k))
  have hM := (le_max_left M K).trans ((le_max_left ..).trans hN)
  have hK := (le_max_right M K).trans ((le_max_left ..).trans hN)
  have hpow := (le_max_right ..).trans hN
  obtain ⟨E, cost, good⟩ := sparse N hK
  obtain ⟨F, sizeF, shifts⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.shift_cover E L
  let A := (range N).filter fun n => L ≤ n ∧ ∀ p ∈ range N,
    p.Prime → N < p^k → n % p < L → ∃ j < k, (2*n / p^(j+1)) % 2 = 1
  change N < C * A.card at count
  refine ⟨N, hM, A \ F, ?_, ?_⟩
  · have hF : (2*C)*F.card ≤ N := (Nat.mul_le_mul_left (2*C) sizeF).trans
      (by simpa only [Nat.mul_assoc] using cost)
    have cover : A.card ≤ (A \ F).card + F.card := by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have h := Nat.mul_le_mul_left C cover
    rw [Nat.mul_add] at h
    rw [Nat.mul_assoc] at hF ⊢
    omega
  · intro n hn
    obtain ⟨ha, hf⟩ := mem_sdiff.mp hn
    obtain ⟨hr, hL, test⟩ := mem_filter.mp ha
    have hnN := mem_range.mp hr
    refine ⟨hL, hnN, fun i hi p hp h17 hd => ?_⟩
    by_cases cut : p^k ≤ N
    · have clean : n-i ∉ E := fun he => hf (shifts n i hi (by omega) he)
      exact carry_of_divisor hp hd (good (n-i) (by omega) (by omega) clean p hp h17 cut hd)
    · have big : 2*L < p := by
        by_contra! h
        exact cut ((Nat.pow_le_pow_left h k).trans hpow)
      have pbound := Nat.le_of_dvd (by omega : 0 < n-i) hd
      exact endpoint_test hp (by omega) (by omega) hd (fun eqi =>
        test p (mem_range.mpr (by omega)) hp (by omega) (eqi ▸ hi))

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R2
