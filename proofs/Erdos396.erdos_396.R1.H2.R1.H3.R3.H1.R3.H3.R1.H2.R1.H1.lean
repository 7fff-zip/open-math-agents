import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1
import Mathlib

/-!
# Uniform error for a moving one-copy prime test

A failure of the squared large-prime test at the anchor gives a deficient
prime at its unique shifted multiple. If the moving one-copy test passed,
that site has a deficient bounded prime, a deficient repeated prime, or a
small prime giving no carry. Bound these three exceptional sets once at
height N+L and translate them to the L possible offsets.

Keeping the geometric tail explicit yields one fixed cutoff exponent at each
seeded width. A denominator d for one-copy survivors suffices if r ≥ 2 and
12dL · (152/9) · (10/19)^(r−1) ≤ 1. For L=19 and d=10^12, the first
admissible r is 57. The criterion on the surviving proportion remains open.

The single-site digit estimates, prime harmonic shells, bounded-prime
rarity and repeated-prime square sieve are from the merged proof #52639.
That proof credits Ford and Konyagin, Proposition 1 with ℓ=1, #45569,
#44525, the block count of the ancestor reduction R2 and the square
telescope from the sibling R3. Four elementary block lemmas come
from Erdos396.erdos_396.R1.H2.R1.H2.R2 and the square sieve comes from
Erdos396.erdos_396.R1.H2.R1.H2.R3. The last part specializes the
fixed-offset transfer of #52826 (compare the direct proof in #57180)
to the one prime witnessing failure. The parent reduction credits
Pomerance for single shifts and Plasma AI's L23 for the product comparison.
-/

namespace OMA.SeededMovingPrime
open Finset Filter
open scoped Classical

/-- Reducing one less than a multiple gives the largest available residue. -/
private theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

private theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

private theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

private theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm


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

-- Adapted from the smallDigitBox recursion in public proposal 45569:
-- allow an arbitrary final quotient, while each successive low digit is small.
private def box (p top : ℕ) : ℕ → Finset ℕ
  | 0 => range top
  | s+1 => ((range ((p+1)/2)) ×ˢ box p top s).image fun z => z.1+p*z.2

private lemma box_size (p top s : ℕ) : (box p top s).card ≤ ((p+1)/2)^s * top := by
  induction s with
  | zero => simp [box]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by simp [card_range, pow_succ']; ring

private lemma in_box (p n top s : ℕ) (ht : n / p^s < top)
    (h : ∀ k : ℕ, 2*((n/p^k)%p) < p) : n ∈ box p top s := by
  induction s generalizing n with
  | zero => simpa [box] using ht
  | succ s ih =>
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    refine mem_image.mpr ⟨(n%p,n/p), mem_product.mpr ⟨mem_range.mpr (by omega), ih (n/p) ?_ ?_⟩,
      Nat.mod_add_div ..⟩
    · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht
    · intro k
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (k+1)

/-- The free quotient costs at most twice its average block count once `p^j ≤ X`. -/
private theorem digit_tail (X p j : ℕ) (hp : p.Prime) (hb : 17 < p) (hj : 2 ≤ j) (hc : p^j ≤ X) :
    ((((Finset.range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤
      (2*(X:ℝ)/(p:ℝ))*(10/19:ℝ)^(j-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat : ((range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card ≤ ((p+1)/2)^s * top := by
    refine (card_le_card_of_injOn (t := box p top s) (fun x => x/p) ?_ ?_).trans (box_size ..)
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
Adapted from `prime_budget` in lefttosolve2/open-math-agents PR #45569. -/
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

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
private theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

private theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Specialized to a single positive site: the large-square tail costs at most X/T. -/
private theorem square_sites (X T : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ X/T ∧ ∀ x < X, 0 < x → ∀ p > T, p^2 ∣ x → x ∈ E := by
  let line := fun j : ℕ => (Icc 1 (X/(T+j+1)^2)).image ((T+j+1)^2 * ·)
  refine ⟨(range X).biUnion line, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ range X, (line j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range X, X/(T+j+1)^2 := sum_le_sum fun j _ => by
        simpa [line, Nat.card_Icc] using
          (card_image_le (s := Icc 1 (X/(T+j+1)^2)) (f := ((T+j+1)^2 * ·)))
      _ ≤ X/T := (Nat.le_add_right _ _).trans (square_telescope X T X hT)
  · intro x hx hpos p hp hd
    have pp := Nat.le_of_dvd hpos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
    let j := p-(T+1)
    have ej : T+j+1 = p := by dsimp [j]; omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by dsimp [j]; omega), ?_⟩
    dsimp [line]; rw [ej]
    exact mem_image.mpr ⟨x/p^2, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos (by omega : 0 < p) 2),
      Nat.div_le_div_right hx.le⟩, (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)⟩

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

private theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

private def Failure (p x : ℕ) : Prop :=
  0 < x ∧ p.Prime ∧ x.centralBinom.factorization p < x.factorization p

private theorem fixed_rare (p C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (Failure p)).card ≤ X := by
  by_cases hp : p.Prime
  · let k := 2*C+1
    let q := p^k
    have hq : 2*C ≤ q := (show 2*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    obtain ⟨L,low⟩ := few_carries hp k (2*C) (by dsimp [k]; omega)
    refine ⟨L, fun X hX => ?_⟩
    let high := (Icc 1 (X/q)).image (q*·)
    have budget : 2*C*high.card ≤ X := calc
      _ ≤ 2*C*(X/q) := Nat.mul_le_mul_left _ (by simpa [high, Nat.card_Icc] using
            (card_image_le (s := Icc 1 (X/q)) (f := (q*·))))
      _ ≤ q*(X/q) := Nat.mul_le_mul_right _ hq
      _ ≤ X := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self X q
    apply double_bound _ budget (low X hX)
    apply (card_le_card ?_).trans (card_union_le high _)
    intro x hx
    obtain ⟨hr,hpos,_,hfail⟩ := mem_filter.mp hx
    by_cases hv : k ≤ x.factorization p
    · have hd : q ∣ x := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hv
      have hm := Nat.div_mul_cancel hd
      apply mem_union_left _ (mem_image.mpr ⟨x/q,mem_Icc.mpr ⟨?_,?_⟩,?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos hp.pos k)
      · exact Nat.div_le_div_right (mem_range.mp hr).le
      · exact (Nat.mul_comm ..).trans hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega⟩)
  · refine ⟨0,fun X _ => ?_⟩
    have he : (range X).filter (Failure p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hp (mem_filter.mp hx).2.2.1
    simp [he]

private theorem bounded_rare (b C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (fun x => ∃ p < b, Failure p x)).card ≤ X := by
  induction b generalizing C with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨L,hL⟩ := ih (2*C)
    obtain ⟨M,hM⟩ := fixed_rare b (2*C)
    refine ⟨max L M, fun X hX => ?_⟩
    apply double_bound _ (hL X ((le_max_left ..).trans hX)) (hM X ((le_max_right ..).trans hX))
    apply (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hr,p,hp,h⟩ := mem_filter.mp hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,hlt,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

/-- Endpoints with a deficient repeated prime above 17 have upper density zero. -/
private theorem repeated_rare (C : ℕ) : ∃ L : ℕ, ∀ X ≥ L,
    C * ((range X).filter (fun x => 0 < x ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p^2 ∣ x ∧
      x.centralBinom.factorization p < x.factorization p)).card ≤ X := by
  let T := 2*C+1
  obtain ⟨L,bounded⟩ := bounded_rare (T+1) (2*C)
  refine ⟨L,fun X hX => ?_⟩
  obtain ⟨E,hcard,cover⟩ := square_sites X T (by dsimp [T]; omega)
  have budget : 2*C*E.card ≤ X := calc
    _ ≤ 2*C*(X/T) := Nat.mul_le_mul_left _ hcard
    _ ≤ T*(X/T) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    _ ≤ X := by simpa only [Nat.mul_comm T] using Nat.div_mul_le_self X T
  apply double_bound _ (bounded X hX) budget
  apply (card_le_card ?_).trans (card_union_le _ E)
  intro x hx
  obtain ⟨hr,hpos,p,hp,_,hsq,hfail⟩ := mem_filter.mp hx
  by_cases hcut : p ≤ T
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,by omega,hpos,hp,hfail⟩)
  · exact mem_union_right _ (cover x (mem_range.mp hr) hpos p (by omega) hsq)

private noncomputable def smallTail (X h : ℕ) := (range X).filter fun x => ∃ p : ℕ,
  p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
private noncomputable def repeatTail (X : ℕ) := (range X).filter fun x => 0 < x ∧ ∃ p : ℕ,
  p.Prime ∧ 17 < p ∧ p^2 ∣ x ∧ x.centralBinom.factorization p < x.factorization p

/-- Sum the digit-box bound over disjoint logarithm levels. -/
private theorem small_tail_bound (X h : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    ((smallTail X h).card : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j
  let M := fun p => (range X).filter fun x => p ∣ x ∧ ¬p ∣ x.centralBinom
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : smallTail X h ⊆ K.biUnion U := by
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
  calc ((smallTail X h).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring


private def Fixed (x : ℕ) : Prop := ∃ p < 18, Failure p x

private noncomputable def exceptions (X k : ℕ) :=
  (smallTail X k ∪ repeatTail X) ∪ (range X).filter Fixed

private theorem cutoff_exists (C : ℕ) : ∃ k ≥ 2,
    ((C:ℝ)*(152/9))*(10/19:ℝ)^(k-1) ≤ 1 := by
  have hz : Tendsto (fun j : ℕ => ((C:ℝ)*(152/9))*(10/19:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 10/19)
      (by norm_num : (10/19:ℝ) < 1)).const_mul ((C:ℝ)*(152/9))
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hz.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  exact ⟨j+2,by omega,(hj (j+1) (by omega)).le⟩

private theorem exception_budget_at (C k : ℕ) (hk : 2 ≤ k)
    (coef : ((C:ℝ)*(152/9))*(10/19:ℝ)^(k-1) ≤ 1) :
    ∃ M : ℕ, ∀ X ≥ M, C*(exceptions X k).card ≤ 3*X := by
  obtain ⟨M1,h1⟩ := repeated_rare C
  obtain ⟨M2,h2⟩ := bounded_rare 18 C
  refine ⟨max 2 (max M1 M2),fun X hX => ?_⟩
  have small := small_tail_bound X (k) (by omega) (by omega)
  have sm : C*(smallTail X (k)).card ≤ X := by
    exact_mod_cast (show (C:ℝ)*(smallTail X (k)).card ≤ X by
      calc _ ≤ (C:ℝ)*((152/9:ℝ)*X*(10/19:ℝ)^((k)-1)) :=
                mul_le_mul_of_nonneg_left small (Nat.cast_nonneg C)
           _ = (((C:ℝ)*(152/9))*(10/19:ℝ)^((k)-1))*X := by ring
           _ ≤ 1*(X:ℝ) := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg X)
           _ = _ := one_mul _)
  have rp : C*(repeatTail X).card ≤ X := h1 _ (by omega)
  let F := (range X).filter Fixed
  have fx : C*F.card ≤ X := by
    refine (Nat.mul_le_mul_left C (card_le_card ?_)).trans (h2 X (by omega))
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have incl : (exceptions X (k)).card ≤
      (smallTail X (k)).card + (repeatTail X).card + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h := Nat.mul_le_mul_left C incl
  simp only [Nat.mul_add] at h
  omega

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
private def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
private def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem newFactors_pos (n h : ℕ) : 0 < newFactors n h :=
  Nat.descFactorial_pos.mpr (by omega)

private theorem advance_central (n h : ℕ) :
    newFactors n h * (n+h).centralBinom = 2^h * oddProduct n h * n.centralBinom := by
  induction h with
  | zero => simp [newFactors, oddProduct]
  | succ h ih =>
    rw [newFactors_succ]
    change ((n+h+1)*newFactors n h)*(n+h+1).centralBinom = _
    rw [show ((n+h+1)*newFactors n h)*(n+h+1).centralBinom =
      newFactors n h * ((n+h+1)*(n+h+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
      show newFactors n h * (2 * (2*(n+h)+1) * (n+h).centralBinom) =
        2*(2*(n+h)+1) * (newFactors n h * (n+h).centralBinom) by ring, ih]
    simp only [oddProduct, Finset.prod_range_succ, pow_succ]
    ring

private theorem hit_new_factor {p n h : ℕ} (hp : p.Prime) (hd : p ∣ newFactors n h) :
    ∃ j < h, p ∣ n+j+1 := by
  induction h with
  | zero => simp [newFactors, hp.not_dvd_one] at hd
  | succ h ih =>
    rw [newFactors_succ, hp.dvd_mul] at hd
    rcases hd with h0 | h0
    · exact ⟨h, by omega, h0⟩
    · obtain ⟨j,hj,hj'⟩ := ih h0
      exact ⟨j, by omega, hj'⟩

/-- Any prime common to the new window and its odd numerator is at most `2*h-1`. -/
private theorem common_prime_small {p n h : ℕ} (hp : p.Prime)
    (hd : p ∣ newFactors n h) (ho : p ∣ oddProduct n h) : p < 2*h := by
  obtain ⟨j,hj,hpj⟩ := hit_new_factor hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => 2*(n+i)+1)).mp ho
  have hi' : i < h := Finset.mem_range.mp hi
  have hdbl : p ∣ 2*(n+j+1) := dvd_mul_of_dvd_right hpj _
  have he : 2*(n+j+1) ≠ 2*(n+i)+1 := by omega
  rcases lt_or_gt_of_ne he with hl | hl
  · have hz := Nat.le_of_dvd (show 0 < (2*(n+i)+1) - 2*(n+j+1) by omega)
      (Nat.dvd_sub hpi hdbl)
    omega
  · have hz := Nat.le_of_dvd (show 0 < 2*(n+j+1) - (2*(n+i)+1) by omega)
      (Nat.dvd_sub hdbl hpi)
    omega

private theorem newFactors_eq_product (a L : ℕ) :
    newFactors a L = ∏ i ∈ Finset.range L, (a+i+1) := by
  induction L with
  | zero => simp [newFactors]
  | succ L ih => rw [newFactors_succ, Finset.prod_range_succ, ih, mul_comm]

private theorem unique_hit {a L p i j : ℕ} (hcut : L < p) (hi : i < L) (hj : j < L)
    (hit : p ∣ a+i+1) (hpj : p ∣ a+j+1) : j = i := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (show 0 < (a+i+1)-(a+j+1) by omega) (Nat.dvd_sub hit hpj)
    omega
  · have := Nat.le_of_dvd (show 0 < (a+j+1)-(a+i+1) by omega) (Nat.dvd_sub hpj hit)
    omega

private theorem weighted_at_hit {a L p i : ℕ} (w : ℕ → ℕ) (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (∑ j ∈ Finset.range L, w j * (a+j+1).factorization p) =
      w i * (a+i+1).factorization p := by
  apply Finset.sum_eq_single i
  · intro j hj hne
    have no : ¬p ∣ a+j+1 := fun h =>
      hne (unique_hit hcut hi (Finset.mem_range.mp hj) hit h)
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  · simp [hi]

/-- The unique multiple of a large prime supplies its entire exponent in the run. -/
private theorem valuation_at_hit {a L p i : ℕ} (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (newFactors a L).factorization p = (a+i+1).factorization p := by
  rw [newFactors_eq_product, Nat.factorization_prod (show ∀ j ∈ Finset.range L, a+j+1 ≠ 0 by intro j _; omega)]
  rw [Finsupp.finsetSum_apply]
  simpa only [one_mul] using weighted_at_hit (fun _ => 1) hcut hi hit

/-- Crossing the multiple costs its exact exponent. No odd numerator can repay it. -/
private theorem at_crossing {a i p L : ℕ} (hp : p.Prime) (hcut : 2*L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (a+i+1).factorization p + (a+i+1).centralBinom.factorization p =
      a.centralBinom.factorization p := by
  have hr : p ∣ newFactors a (i+1) := by rw [newFactors_succ]; exact dvd_mul_of_dvd_left hit _
  have no : ¬p ∣ oddProduct a (i+1) := fun h => by
    have := common_prime_small hp hr h
    omega
  have no2 : ¬p ∣ 2^(i+1) := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  have hmul : ¬p ∣ 2^(i+1)*oddProduct a (i+1) := by
    simpa only [hp.dvd_mul, not_or] using And.intro no2 no
  have ho : oddProduct a (i+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro _ _; omega)
  have eq := congrArg (fun x : ℕ => x.factorization p) (advance_central a (i+1))
  change (newFactors a (i+1) * (a+i+1).centralBinom).factorization p =
    ((2^(i+1)*oddProduct a (i+1)) * a.centralBinom).factorization p at eq
  rw [Nat.factorization_mul (newFactors_pos _ _).ne' (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (by positivity) ho) (Nat.centralBinom_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hmul,
    zero_add, valuation_at_hit (i := i) (by omega) (by omega) hit] at eq
  exact eq


def Moving (L r N a : ℕ) : Prop := ∀ i ∈ range L, ∀ p : ℕ, p.Prime →
  p ∣ a+i+1 → N < p^r → p ∣ (a+i+1).centralBinom

def Anchor (L a : ℕ) : Prop := ∀ p : ℕ, p.Prime → 2*L < p →
  2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p

def FullRun (L a : ℕ) : Prop := ∀ i ∈ range L, a+i+1 ∣ (a+i+1).centralBinom

private theorem deficient_site {a L N k r i p : ℕ} (ha : a<N) (hk : k≤r)
    (hi : i<L) (hp : p.Prime) (hd : p ∣ a+i+1)
    (hv : (a+i+1).centralBinom.factorization p < (a+i+1).factorization p)
    (hpass : Moving L r N a) : a+i+1 ∈ exceptions (N+L) k := by
  let t := a+i+1
  have ht : 0<t := by dsimp [t]; omega
  have htN : t ∈ range (N+L) := mem_range.mpr (by dsimp [t]; omega)
  change t.centralBinom.factorization p < t.factorization p at hv

  change t ∈ (_ ∪ _) ∪ _
  by_cases h17 : p ≤ 17
  · exact mem_union_right _ (mem_filter.mpr ⟨htN,p,by omega,ht,hp,hv⟩)
  by_cases hsq : p^2 ∣ t
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨htN,ht,p,hp,by omega,hsq,hv⟩))
  have hval : t.factorization p < 2 :=
    lt_of_not_ge (fun h => hsq ((hp.pow_dvd_iff_le_factorization ht.ne').mpr h))
  have hno : ¬p ∣ t.centralBinom := fun h => by
    have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) h
    omega
  have small : p^r ≤ N := le_of_not_gt (fun h => hno (hpass i (mem_range.mpr hi) p hp hd h))
  have cutoff : p^k ≤ N+L := (Nat.pow_le_pow_right hp.pos hk).trans (by omega)
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨htN,p,hp,by omega,cutoff,hd,hno⟩))


private theorem failed_full {a L N k r : ℕ} (ha : a<N) (hk : k≤r)
    (hpass : Moving L r N a) (hfail : ¬FullRun L a) :
    ∃ i ∈ range L, a+i+1 ∈ exceptions (N+L) k := by
  unfold FullRun at hfail
  push Not at hfail
  obtain ⟨i,hi,hdiv⟩ := hfail
  have hn : a+i+1 ≠ 0 := by omega
  have hval := mt (Nat.factorization_prime_le_iff_dvd hn (Nat.centralBinom_ne_zero _)).mp hdiv
  push Not at hval
  obtain ⟨p,hp,hv⟩ := hval
  have hd := (hp.dvd_iff_one_le_factorization hn).mpr (by omega : 1 ≤ (a+i+1).factorization p)
  exact ⟨i,hi,deficient_site ha hk (mem_range.mp hi) hp hd hv hpass⟩

private theorem failed_shift {a L N k r : ℕ} (ha : a<N) (hk : k≤r)
    (hpass : Moving L r N a) (hfail : ¬Anchor L a) :
    ∃ i ∈ range L, a+i+1 ∈ exceptions (N+L) k := by
  unfold Anchor at hfail
  push Not at hfail
  obtain ⟨p,hp,hcut,hdef⟩ := hfail
  change a.centralBinom.factorization p < 2*(newFactors a L).factorization p at hdef
  have hd : p ∣ newFactors a L := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_dvd hn] at hdef
  obtain ⟨i,hi,hd⟩ := hit_new_factor hp hd
  let t := a+i+1
  have hcross := at_crossing hp hcut hi hd
  rw [valuation_at_hit (i := i) (by omega) hi hd] at hdef
  have hv : t.centralBinom.factorization p < t.factorization p := by
    dsimp [t]
    omega
  exact ⟨i,mem_range.mpr hi,deficient_site ha hk hi hp hd hv hpass⟩

private theorem moving_loss_at (P : ℕ → ℕ → Prop) (L D k : ℕ)
    (map : ∀ {a N r}, a<N → k≤r → Moving L r N a → ¬P L a →
      ∃ i ∈ range L, a+i+1 ∈ exceptions (N+L) k)
    (hk : 2≤k) (coef : (((6*(D*L):ℕ):ℝ)*(152/9))*(10/19:ℝ)^(k-1) ≤ 1) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ r ≥ k,
    D*((range N).filter fun a => Moving L r N a ∧ ¬P L a).card ≤ N := by
  obtain ⟨M,hm⟩ := exception_budget_at _ _ hk coef
  refine ⟨max M L,fun N hN r hr => ?_⟩
  let E := exceptions (N+L) k
  let row (i : ℕ) := (range N).filter fun a => a+i+1 ∈ E
  have each (i : ℕ) : (row i).card ≤ E.card := by
    apply card_le_card_of_injOn (fun a => a+i+1)
    · intro a ha; exact (mem_filter.mp ha).2
    · intro a _ b _ he; dsimp only at he; omega
  have hcover : (range N).filter (fun a => Moving L r N a ∧ ¬P L a) ⊆ (range L).biUnion row := by
    intro a ha
    obtain ⟨haN,hpass,hfail⟩ := mem_filter.mp ha
    obtain ⟨i,hi,he⟩ := map (mem_range.mp haN) hr hpass hfail
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨haN,he⟩⟩
  have hbad := (card_le_card hcover).trans ((card_biUnion_le ..).trans (sum_le_sum fun i _ => each i))
  simp only [sum_const,card_range,nsmul_eq_mul] at hbad
  have hc : 6*(D*L)*E.card ≤ 3*(N+L) := hm _ (by omega)
  have hdl : D*(L*E.card) ≤ N := by rw [Nat.mul_assoc,Nat.mul_assoc] at hc; omega
  exact (Nat.mul_le_mul_left D hbad).trans hdl

private theorem moving_loss (L D : ℕ) : ∃ k ≥ 1, ∃ M : ℕ, ∀ N ≥ M, ∀ r ≥ k,
    D*((range N).filter fun a => Moving L r N a ∧ ¬Anchor L a).card ≤ N := by
  obtain ⟨k,hk,hc⟩ := cutoff_exists (6*(D*L))
  exact ⟨k,by omega,moving_loss_at Anchor L D k failed_shift hk hc⟩

/-- The explicit loss budget involves only the width, the claimed density
denominator and the fixed exponent. -/
def Fits (L d r : ℕ) : Prop :=
  12*(d:ℝ)*L*(152/9)*(10/19:ℝ)^(r-1) ≤ 1

/-- Integer arithmetic verifies each proposed cutoff, including large widths
and density denominators. -/
theorem fits_iff_integer (L d r : ℕ) : Fits L d r ↔
    12*d*L*152*10^(r-1) ≤ 9*19^(r-1) := by
  have he : 12*(d:ℝ)*L*(152/9)*(10/19:ℝ)^(r-1) =
      ((12*d*L*152*10^(r-1):ℕ):ℝ) / ((9*19^(r-1):ℕ):ℝ) := by
    push_cast
    rw [div_pow]
    ring
  rw [Fits, he, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Iff.rfl

/-- Positive upper density in integer counting form. -/
def Upper (P : ℕ → Prop) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M,
  N ≤ d*((range N).filter P).card

/-- The same pair (d,r) works at arbitrarily large heights N. -/
def FixedCutoff (L : ℕ) : Prop := ∃ d r : ℕ, 0 < d ∧ 2 ≤ r ∧ Fits L d r ∧
  ∀ M : ℕ, ∃ N ≥ M, N ≤ d*((range N).filter (Moving L r N)).card

private theorem upper_iff_fixed (P : ℕ → ℕ → Prop) (L : ℕ)
    (back : ∀ {a N k r}, a<N → k≤r → Moving L r N a → ¬P L a →
      ∃ i ∈ range L, a+i+1 ∈ exceptions (N+L) k)
    (forward : ∀ r, ∃ X, ∀ N ≥ X, ∀ a, P L a → Moving L r N a) :
    Upper (P L) ↔ FixedCutoff L := by
  constructor
  · rintro ⟨d,hd,hm⟩
    obtain ⟨r,hr,hc⟩ := cutoff_exists (6*((2*d)*L))
    have cf : Fits L d r := by
      unfold Fits
      push_cast at hc
      convert hc using 1; ring
    obtain ⟨X,hX⟩ := forward r
    refine ⟨d,r,hd,hr,cf,fun M => ?_⟩
    obtain ⟨N,hN,hn⟩ := hm (max M X)
    refine ⟨N,by omega,hn.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro a ha
    obtain ⟨haN,hP⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haN,hX N (by omega) a hP⟩
  · rintro ⟨d,r,hd,hr,cf,hm⟩
    have hc : (((6*((2*d)*L):ℕ):ℝ)*(152/9))*(10/19:ℝ)^(r-1) ≤ 1 := by
      unfold Fits at cf
      push_cast
      convert cf using 1; ring
    obtain ⟨X,hX⟩ := moving_loss_at P L (2*d) r back hr hc
    refine ⟨2*d,by omega,fun M => ?_⟩
    obtain ⟨N,hN,hn⟩ := hm (max M X)
    let G := (range N).filter (P L)
    let B := (range N).filter (fun a => Moving L r N a ∧ ¬P L a)
    have cover : (range N).filter (Moving L r N) ⊆ G ∪ B := by
      intro a ha
      obtain ⟨haN,ha⟩ := mem_filter.mp ha
      by_cases h : P L a
      · exact mem_union_left _ (mem_filter.mpr ⟨haN,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨haN,ha,h⟩)
    have hsum := hn.trans (Nat.mul_le_mul_left d ((card_le_card cover).trans (card_union_le _ _)))
    have hb : 2*d*B.card ≤ N := hX N (by omega) r le_rfl
    rw [Nat.mul_assoc] at hb
    rw [Nat.mul_add] at hsum
    refine ⟨N,by omega,?_⟩
    change N ≤ 2*d*G.card
    rw [Nat.mul_assoc]
    omega

/-- At a fixed width, a single sufficiently deep cutoff is equivalent to
positive upper density of the whole anchored large-prime square inequalities. -/
theorem anchor_iff_fixed_cutoff (L : ℕ) : Upper (Anchor L) ↔ FixedCutoff L := by
  apply upper_iff_fixed Anchor L failed_shift
  intro r
  refine ⟨(2*L)^r,fun N hN a hA i hi p hp hit hpow => ?_⟩
  have hcut : 2*L < p := by
    by_contra! h
    exact (Nat.not_le_of_gt hpow) ((Nat.pow_le_pow_left h _).trans hN)
  have hval := hA p hp hcut
  change 2*(newFactors a L).factorization p ≤ a.centralBinom.factorization p at hval
  rw [valuation_at_hit (i:=i) (by omega) (mem_range.mp hi) hit] at hval
  have hcross := at_crossing hp hcut (mem_range.mp hi) hit
  have hpos := hp.factorization_pos_of_dvd (by omega : a+i+1 ≠ 0) hit
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr (by omega)

/-- The same single fixed cutoff characterizes positive upper density of
ordinary runs in which each term divides its own central binomial coefficient. -/
theorem fullRun_iff_fixed_cutoff (L : ℕ) : Upper (FullRun L) ↔ FixedCutoff L := by
  apply upper_iff_fixed FullRun L failed_full
  exact fun _ => ⟨0,fun _ _ _ h i hi _ _ hit _ => hit.trans (h i hi)⟩

/-- The registered seeded sibling is equivalent to finding just one pair
(d,r) at each seeded next width. -/
theorem seeded_iff_fixed_cutoff :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H2 ↔
    ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
      FixedCutoff (k+2) := by
  have h (L N : ℕ) : (range N).filter (Anchor L) =
      (range N).filter (fun a => ∀ p : ℕ, p.Prime → 2*L < p →
        2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p) := by
    ext a; simp [Anchor]
  constructor
  · intro hyp k hk seed
    apply (anchor_iff_fixed_cutoff _).mp
    obtain ⟨d,hd,hm⟩ := hyp k hk seed
    refine ⟨d,hd,fun M => ?_⟩
    obtain ⟨N,hN,hn⟩ := hm M
    exact ⟨N,hN,(h (k+2) N).symm ▸ hn⟩
  · intro hyp k hk seed
    obtain ⟨d,hd,hm⟩ := (anchor_iff_fixed_cutoff _).mpr (hyp k hk seed)
    refine ⟨d,hd,fun M => ?_⟩
    obtain ⟨N,hN,hn⟩ := hm M
    exact ⟨N,hN,(h (k+2) N) ▸ hn⟩

/-- At width 19 and density denominator one trillion, r=57 works and 56
fails the displayed numerical budget. -/
theorem cutoff_at_nineteen : Fits 19 (10^12) 57 ∧ ¬ Fits 19 (10^12) 56 := by
  norm_num [Fits]

/-- Even at the last shifted sites up to twice the height, at most r distinct
prime divisors can remain to be tested at a fixed exponent r. -/
theorem remaining_prime_count {t N r : ℕ} (ht : 0 < t) (hN : 0 < N)
    (hr : 0 < r) (htN : t ≤ 2*N) :
    (t.primeFactors.filter (fun p => N<p^r)).card ≤ r := by
  let S := t.primeFactors.filter (fun p => N<p^r)
  change S.card ≤ r
  by_contra! hcard
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hcard.le
  obtain ⟨q,hq,hqs⟩ := exists_mem_notMem_of_card_lt_card (s:=s) (t:=S) (by omega)
  have hnon : s.Nonempty := card_pos.mp (by omega)
  have hprod : N^r < (∏ p ∈ s,p)^r := by
    have hh := prod_lt_prod_of_nonempty (f:=fun _ : ℕ => N) (g:=fun p : ℕ => p^r)
      (fun _ _ => hN) (fun p hp => (mem_filter.mp (hs hp)).2) hnon
    simpa only [prod_const,he,prod_pow] using hh
  have large := (Nat.pow_lt_pow_iff_left hr.ne').mp hprod
  have incl : insert q s ⊆ t.primeFactors := by
    intro p hp
    exact (mem_filter.mp ((mem_insert.mp hp).elim (fun e => e ▸ hq) (fun h => hs h))).1
  have hd := (prod_dvd_prod_of_subset (insert q s) t.primeFactors id incl).trans (Nat.prod_primeFactors_dvd t)
  rw [prod_insert hqs] at hd
  have hle := Nat.le_of_dvd ht hd
  have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le
  have hb := Nat.mul_le_mul_right (∏ p ∈ s,p) hp
  dsimp only [id_eq] at hle
  omega

end OMA.SeededMovingPrime

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1.H1 := by
  classical
  intro L D _
  obtain ⟨k,hk,M,hm⟩ := OMA.SeededMovingPrime.moving_loss L D
  refine ⟨k,hk,M,fun N hN r hr => ?_⟩
  refine (Nat.mul_le_mul_left D (Finset.card_le_card ?_)).trans (hm N hN r hr)
  intro a ha
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
