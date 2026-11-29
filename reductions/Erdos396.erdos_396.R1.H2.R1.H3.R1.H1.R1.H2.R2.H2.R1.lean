import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2
import Mathlib

/-!
Reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R2.H2.R1 of the monomial sieve in #66316.
Credit: @pmaster. The aligned powers come from @sobrien032's #52168.
Ford and Konyagin, Section 2, give a small-prime digit sieve in
https://arxiv.org/abs/1909.03903. The explicit polynomial-progression
loss used here is from #66316. Zziggurat's #58043 and #64165 give
related estimates on affine progressions. The simple/repeated split has
precedents for ordinary intervals in #69034 (novnski) and #73161 (Katsurado).
The integer telescope in the square-divisor estimate is from #68912.

We bound the entire explicit small-prime loss, uniformly over monomial
families. Weighting the binomial tail by powers of two makes the block cost
exponentially small in the number of digits. The remaining prime sum is
bounded by the valuations of a factorial. We also remove all repeated
prime divisors between the cutoff and the parameter length at a density
cost tending to zero. The two open hypotheses concern simple prime divisors
above the cutoff and repeated prime divisors above the parameter length.
-/


namespace LossPrimeSum
open Finset

private theorem valuation {Q p : ℕ} (hp : p.Prime) :
    Q / p ≤ Q.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p Q + 2) (by omega)]
  simpa using (Finset.single_le_sum (s:=Ico 1 (Nat.log p Q + 2))
    (f:=fun i => Q / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p Q + 2) by simp))

private theorem quotient {Q p : ℕ} (hp : 0 < p) (hpQ : p ≤ Q) :
    Q ≤ 2 * (Q / p) * p := by
  have hone : 1 ≤ Q/p := Nat.div_pos hpQ hp
  have hmult := Nat.mul_le_mul_left p hone
  have hrem := Nat.mod_lt Q hp
  have hwhole := Nat.mod_add_div Q p
  nlinarith

theorem bound {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Q) :
    (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (Q : ℝ) := by
  let f (p : ℕ) := (Q.factorial.factorization p : ℝ) * Real.log (p : ℝ)
  have hsub : P ⊆ Q.factorial.factorization.support := by
    intro p h
    apply Finsupp.mem_support_iff.mpr
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.div_pos (hp p h).2 (hp p h).1.pos) (valuation (hp p h).1))
  have hprod : ∑ p ∈ P, f p ≤ Real.log (Q.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hfact : Real.log (Q.factorial : ℝ) ≤ Q * Real.log (Q : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos Q)
    exact_mod_cast Nat.factorial_le_pow Q
  have hentry (p : ℕ) (h : p ∈ P) :
      (Q : ℝ) * (Real.log p / p) ≤ 2 * f p := by
    have pp := hp p h
    have hpos : 0 < (p : ℝ) := by exact_mod_cast pp.1.pos
    have hsize : (Q : ℝ) ≤ 2 * (Q.factorial.factorization p : ℝ) * p := by
      exact_mod_cast (quotient pp.1.pos pp.2).trans
        (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (valuation pp.1)))
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    dsimp [f]
    nlinarith [mul_le_mul_of_nonneg_right hsize (Real.log_natCast_nonneg p)]
  have hsum := Finset.sum_le_sum (s:=P) hentry
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hfinal : (Q : ℝ) * (∑ p ∈ P, Real.log p / p) ≤ Q * (2 * Real.log Q) := by
    linarith
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < Q by exact_mod_cast hQ)).mp hfinal

end LossPrimeSum

namespace MonomialRootReview

open Finset

theorem single_fiber {A R d p : ℕ} (hp : p.Prime) (hR : 0 < R)
    (hd : 0 < d) (hdp : d < p) :
    ((range p).filter fun x => A * x ^ R % p = d).card ≤ R.gcd (p-1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let B := (range p).filter fun x => A * x ^ R % p = d
  change B.card ≤ _
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb⟩ := hB
    have hdz : (d : ZMod p) ≠ 0 := by
      intro eq
      have h := congrArg ZMod.val eq
      simp only [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at h
      omega
    have valEq {x : ℕ} (hx : x ∈ B) : (A : ZMod p) * (x : ZMod p)^R = d := by
      have he := (mem_filter.mp hx).2
      have h := congrArg (fun n : ℕ => (n : ZMod p)) he
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using h
    have nz {x : ℕ} (hx : x ∈ B) : (x : ZMod p) ≠ 0 := by
      intro hx0
      have := valEq hx
      simp only [hx0, zero_pow hR.ne', mul_zero] at this
      exact hdz this.symm
    have hA : (A : ZMod p) ≠ 0 := by
      intro hA0
      have := valEq hb
      simp only [hA0, zero_mul] at this
      exact hdz this.symm
    let g := R.gcd (p-1)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hR
    let roots := Polynomial.nthRoots g ((b : ZMod p)^g)
    have hits : Set.MapsTo (fun x : ℕ => (x : ZMod p)) (B : Set ℕ)
        (roots.toFinset : Set (ZMod p)) := by
      intro x hx
      have same : (x : ZMod p)^R = (b : ZMod p)^R :=
        mul_left_cancel₀ hA ((valEq hx).trans (valEq hb).symm)
      let z := (x : ZMod p) / b
      have hz0 : z ≠ 0 := div_ne_zero (nz hx) (nz hb)
      have hzR : z^R = 1 := by
        dsimp [z]
        rw [div_pow, same, div_self (pow_ne_zero _ (nz hb))]
      have hzp : z^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
      have hzg : z^g = 1 := orderOf_dvd_iff_pow_eq_one.mp
        (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hzR)
          (orderOf_dvd_iff_pow_eq_one.mpr hzp))
      change (x : ZMod p) ∈ roots.toFinset
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots hg).mpr
      dsimp [z] at hzg
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (nz hb))] at hzg
      exact hzg
    have inj : (B : Set ℕ).InjOn (fun x : ℕ => (x : ZMod p)) := by
      intro x hx y hy he
      have hc := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] using hc
    exact ((card_le_card_of_injOn _ hits inj).trans roots.toFinset_card_le).trans
      (Polynomial.card_nthRoots _ _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hB]

theorem canonical_roots {A R L p : ℕ} (hp : p.Prime) (hR : 0 < R) (hL : L < p) :
    ((range p).filter fun a => A*a^R%p ∈ Icc 1 L).card ≤ L * R.gcd (p-1) := by
  classical
  let B := fun d : ℕ => (range p).filter fun a => A*a^R%p = d
  have sub : (range p).filter (fun a => A*a^R%p ∈ Icc 1 L) ⊆ (Icc 1 L).biUnion B := by
    intro a ha
    obtain ⟨hap,hd⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨hap,rfl⟩⟩
  calc
    _ ≤ ((Icc 1 L).biUnion B).card := card_le_card sub
    _ ≤ ∑ d ∈ Icc 1 L, (B d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ Icc 1 L, R.gcd (p-1) := by
      exact sum_le_sum (fun d hd => single_fiber hp hR (mem_Icc.mp hd).1
        ((mem_Icc.mp hd).2.trans_lt hL))
    _ = _ := by simp [Nat.card_Icc]

end MonomialRootReview

namespace LossSquareBand
open Finset

theorem one_prime {A R T L p : ℕ} (hp : p.Prime) (hA : ¬ p ∣ A) (hR : ¬ p ∣ R)
    (hr : 0 < R) (hL : L < p) :
    ((range T).filter fun t => A*t^R % p^2 ∈ Icc 1 L).card ≤ (T/p^2+1)*(L*R) := by
  classical
  let good := (range T).filter fun t => A*t^R % p^2 ∈ Icc 1 L
  let C := (range p).filter fun a => A*a^R % p ∈ Icc 1 L
  have hm (t) (h : t ∈ good) : A*t^R % p^2 = A*t^R % p := by
    have hs := (mem_Icc.mp (mem_filter.mp h).2).2
    simpa only [Nat.mod_eq_of_lt (lt_of_le_of_lt hs hL)] using
      (Nat.mod_mod_of_dvd (A*t^R) (dvd_pow_self p (by decide : 2 ≠ 0)))
  let f (t : ℕ) := (t/p^2,t%p)
  have maps : Set.MapsTo f (good : Set ℕ) ((range (T/p^2+1) ×ˢ C : Finset _) : Set _) := by
    intro t ht
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩⟩
    have e : A*(t%p)^R ≡ A*t^R [MOD p] := ((Nat.mod_modEq t p).pow R).mul_left A
    change A*(t%p)^R % p ∈ Icc 1 L
    rw [show A*(t%p)^R % p = A*t^R % p from e, ← hm t ht]
    exact (mem_filter.mp ht).2
  have inject : (good : Set ℕ).InjOn f := by
    intro t ht u hu htu
    have ht₁ : t/p^2 = u/p^2 := congrArg Prod.fst htu
    have ht₂ : t ≡ u [MOD p] := congrArg Prod.snd htu
    have hval : A*t^R ≡ A*u^R [MOD p^2] := by
      change A*t^R % p^2 = A*u^R % p^2
      rw [hm t ht, hm u hu]
      exact (ht₂.pow R).mul_left A
    have hunit : ¬ p ∣ u := by
      intro hpu
      have hd : p ∣ A*u^R := dvd_mul_of_dvd_right (hpu.trans (dvd_pow_self u hr.ne')) A
      have hlow := (mem_Icc.mp (mem_filter.mp hu).2).1
      rw [hm u hu, Nat.mod_eq_zero_of_dvd hd] at hlow
      omega
    have he := (Erdos396PowerLift.cancel_power hp hA hR hunit ht₂).mp hval
    calc
      t = t%p^2 + p^2*(t/p^2) := (Nat.mod_add_div ..).symm
      _ = u%p^2 + p^2*(u/p^2) := by rw [show t%p^2=u%p^2 from he, ht₁]
      _ = u := Nat.mod_add_div .. 
  have hc := MonomialRootReview.canonical_roots (A:=A) hp hr hL
  have hx : C.card ≤ L*R := hc.trans (Nat.mul_le_mul_left L (Nat.gcd_le_left _ hr))
  exact (card_le_card_of_injOn _ maps inject).trans (by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ hx)

-- The interval count telescopes as in upstream PR 68912.
private theorem tail_step (n j : ℕ) (hj : 0 < j) :
    n/(j+1) + n/(j+1)^2 ≤ n/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h := Nat.div_mul_le_self (n/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self n (j+1)
  nlinarith only [h,h',Nat.zero_le (n/(j+1)^2)]

theorem tail {Q U : ℕ} (hQ : 0<Q) (hQU : Q≤U) (T : ℕ) :
    (∑ n ∈ Ioc Q U, T/n^2) + T/U ≤ T/Q := by
  induction U, hQU using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    have e : Ioc Q (u+1) = insert (u+1) (Ioc Q u) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    rw [e, sum_insert (by simp)]
    have := tail_step T u (lt_of_lt_of_le hQ hu)
    omega

theorem band {A R L Q T U : ℕ} (hR : 0<R) (hA : 0<A) (hQ : 0<Q)
    (hLQ : L ≤ Q) (hAQ : A ≤ Q) (hRQ : R ≤ Q) (hQU : Q ≤ U) :
    ((range T).filter fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
      ∃ p ∈ (Ioc Q U).filter Nat.Prime, p^2 ∣ A*t^R-d).card
      ≤ (L*R) * (T/Q + U.primeCounting) := by
  classical
  let P := (Ioc Q U).filter Nat.Prime
  let E (p : ℕ) := (range T).filter fun t => A*t^R % p^2 ∈ Icc 1 L
  have inc : ((range T).filter fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
      ∃ p ∈ P, p^2 ∣ A*t^R-d) ⊆ P.biUnion E := by
    intro t ht
    obtain ⟨htT,d,hd,hdt,p,hp,hsq⟩ := mem_filter.mp ht
    have hp' := mem_filter.mp hp
    have hQp := (mem_Ioc.mp hp'.1).1
    have hd' : d < p^2 := lt_of_lt_of_le (lt_of_le_of_lt (mem_Icc.mp hd).2 (lt_of_le_of_lt hLQ hQp))
      (Nat.le_self_pow (by decide : 2 ≠ 0) p)
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨htT,?_⟩⟩
    have he := (Nat.modEq_iff_dvd' hdt.le).mpr hsq
    rw [show A*t^R % p^2 = d from
      (show A*t^R % p^2 = d%p^2 from he.symm).trans (Nat.mod_eq_of_lt hd')]
    exact hd
  have psub : P ⊆ U.primesLE := by
    intro p hp
    obtain ⟨h, prime⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp h).2, prime⟩
  have sqsum : ∑ p ∈ P, T/p^2 ≤ T/Q := by
    have hh := Finset.sum_le_sum_of_subset (f:=fun p => T/p^2) (Finset.filter_subset Nat.Prime (Ioc Q U))
    exact hh.trans ((Nat.le_add_right _ _).trans (tail hQ hQU T))
  calc
    _ ≤ (P.biUnion E).card := card_le_card inc
    _ ≤ ∑ p ∈ P, (E p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (T/p^2+1)*(L*R) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h, prime⟩ := mem_filter.mp hp
      have hh := (mem_Ioc.mp h).1
      apply one_prime prime _ _ hR (lt_of_le_of_lt hLQ hh)
      · exact fun hd => (not_lt_of_ge (Nat.le_of_dvd hA hd)) (lt_of_le_of_lt hAQ hh)
      · exact fun hd => (not_lt_of_ge (Nat.le_of_dvd hR hd)) (lt_of_le_of_lt hRQ hh)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [sum_const, smul_eq_mul, mul_one]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add sqsum
        ((card_le_card psub).trans_eq (Nat.primesLE_card_eq_primeCounting U)))

end LossSquareBand

namespace LossSquareBand
open Filter

theorem sparsity (w : ℕ) : ∃ B : ℕ, ∀ T ≥ B, w*T.primeCounting ≤ T := by
  have hπ := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hπ, hlog.eventually_ge_atTop ((w:ℝ)*(Real.log 4+1)), eventually_ge_atTop 2]
    with n hn hbound hn₂
  simp only [Nat.floor_natCast] at hn
  have hpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn₂)
  have h := (le_div_iff₀ hpos).mp hn
  have hcmp : (w:ℝ) * (n.primeCounting:ℝ) * Real.log n ≤
      (n:ℝ) * Real.log n := by
    have h₁ := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ w by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hbound (show (0:ℝ) ≤ n by positivity)
    linarith
  exact_mod_cast (mul_le_mul_iff_left₀ hpos).mp hcmp

end LossSquareBand

namespace LossSquareBand
open Finset

theorem small_squares {A R L v w : ℕ} (hA : 0<A) (hR : 0<R) :
    ∃ B : ℕ, ∀ Q T : ℕ, B ≤ T → T ≤ Q^v →
      w * ((range T).filter fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
        ∃ p ∈ (Ioc Q T).filter Nat.Prime, p^2 ∣ A*t^R-d).card ≤ T := by
  let c := 2 * w * (L*R)
  obtain ⟨B,hB⟩ := sparsity c
  let M := max (max (max A R) L) (max 1 c)
  refine ⟨max B (M^v+1),?_⟩
  intro Q T hb ht
  have hQ : M < Q := by
    by_contra! hh
    have h₁ := Nat.pow_le_pow_left hh v
    have h₂ := le_trans (le_max_right B (M^v+1)) hb
    omega
  have hMt : max (max A R) L ≤ M := le_max_left _ _
  have hMc : max 1 c ≤ M := le_max_right _ _
  have hQpos : 0<Q := by omega
  have hLQ : L≤Q := (le_max_right _ _).trans (hMt.trans hQ.le)
  have hAQ : A≤Q := (le_max_left A R).trans ((le_max_left _ _).trans (hMt.trans hQ.le))
  have hRQ : R≤Q := (le_max_right A R).trans ((le_max_left _ _).trans (hMt.trans hQ.le))
  have hcQ : c≤Q := (le_max_right 1 c).trans (hMc.trans hQ.le)
  by_cases hQT : Q≤T
  · have main := Nat.mul_le_mul_left w (band (T:=T) hR hA hQpos hLQ hAQ hRQ hQT)
    have hp := hB T ((le_max_left _ _).trans hb)
    have hd : c * (T/Q) ≤ T :=
      (Nat.mul_le_mul_right (T/Q) hcQ).trans (by simpa [mul_comm] using Nat.div_mul_le_self T Q)
    have scale : w*(L*R*(T/Q+T.primeCounting)) ≤ T := by
      dsimp [c] at hp hd
      nlinarith only [hp,hd]
    exact main.trans scale
  · have he : Ioc Q T = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    simp [he]

end LossSquareBand

namespace MonomialLoss
open Finset



private theorem tilted (a b h : ℕ) :
    2 ^ (7*h) * (∑ j ∈ range h, (8*h).choose j * a^j * b^(8*h-j)) ≤
      (a+2*b)^(8*h) := by
  rw [Finset.mul_sum, add_pow]
  calc
    _ ≤ ∑ j ∈ range h, a^j * (2*b)^(8*h-j) * (8*h).choose j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hp : (2:ℕ)^(7*h) ≤ 2^(8*h-j) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [mul_pow]
      nlinarith only [Nat.mul_le_mul_right ((8*h).choose j * a^j * b^(8*h-j)) hp]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (show h ≤ 8*h+1 by omega))

private theorem octet (p : ℕ) (hp : 5 ≤ p) :
    ((p-1)/2 + 2*((p+1)/2))^8 ≤ 64*p^8 := by
  have hb : 5*((p-1)/2+2*((p+1)/2)) ≤ 8*p := by omega
  have he := Nat.pow_le_pow_left hb 8
  rw [mul_pow, mul_pow] at he
  norm_num at he
  omega

theorem digit_error (p h : ℕ) (hp : 5 ≤ p) :
    let error (p m h : ℕ) : ℕ :=
      p ^ (m - h) + ∑ j ∈ range h,
        m.choose j * ((p - 1) / 2) ^ j * ((p + 1) / 2) ^ (m-j)
    2^h * error p (8*h) h ≤ 2*p^(8*h) := by
  intro error
  let a := (p-1)/2
  let b := (p+1)/2
  let s := ∑ j ∈ range h, (8*h).choose j * a^j * b^(8*h-j)
  have ht : 2^(7*h)*s ≤ (a+2*b)^(8*h) := tilted a b h
  have he : (a+2*b)^(8*h) ≤ 2^(6*h)*p^(8*h) := by
    have h₁ := Nat.pow_le_pow_left (octet p hp) h
    simpa only [a,b,pow_mul,mul_pow,show (2:ℕ)^6=64 by decide] using h₁
  have hc : 2^(6*h)*(2^h*s) ≤ 2^(6*h)*p^(8*h) := by
    rw [← mul_assoc, ← pow_add]
    simpa only [show 6*h+h = 7*h by omega] using ht.trans he
  have hs : 2^h*s ≤ p^(8*h) := (Nat.le_of_mul_le_mul_left hc (by positivity))
  have hm : (2:ℕ)^h * p^(8*h-h) ≤ p^(8*h) := by
    calc
      _ ≤ p^h * p^(8*h-h) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) h)
      _ = _ := by rw [← pow_add]; congr 1; omega
  change 2^h * (p^(8*h-h)+s) ≤ _
  rw [Nat.mul_add]
  omega

end MonomialLoss

namespace MonomialLoss
open Finset



theorem block_weighted (p T s : ℕ) (hp : 5 ≤ p) (hpT : p ≤ T)
    (hw : s = 0 ∨ 2*s+1 ≤ ((Nat.log p T-1)/8)) :
    let error (p m h : ℕ) : ℕ :=
      p ^ (m - h) + ∑ j ∈ range h,
        m.choose j * ((p - 1) / 2) ^ j * ((p + 1) / 2) ^ (m-j)
    let h := ((Nat.log p T-1)/8)
    ((2^s*((T/p/p^(8*h)+1)*error p (8*h) h) : ℕ) : ℝ) * Real.log (T:ℝ) ≤
       36 * (T:ℝ) * (Real.log (p:ℝ) / (p:ℝ)) := by
  intro error h
  have hp₀ : (0:ℝ) < p := by positivity
  have hp₁ : 1 < p := by omega
  have hT : T ≠ 0 := by omega
  have he₁ : 1 ≤ Nat.log p T := (Nat.le_log_iff_pow_le hp₁ hT).mpr (by simpa using hpT)
  have he₂ : 8*h+1 ≤ Nat.log p T := by dsimp [h]; omega
  have he₃ : Nat.log p T+1 ≤ 9*(h+1) := by dsimp [h]; omega
  have hpow : p*p^(8*h) ≤ T := by
    rw [← pow_succ']
    exact (Nat.le_log_iff_pow_le hp₁ hT).mp he₂
  let D := T/p/p^(8*h)+1
  have hD : D*(p*p^(8*h)) ≤ 2*T := by
    dsimp [D]
    rw [Nat.div_div_eq_div_mul, Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self T (p*p^(8*h))
    omega
  have unit : (h+1)*2^s ≤ 2^h := by
    rcases hw with rfl | hs
    · simpa using (Nat.lt_two_pow_self : h+1 ≤ 2^h)
    · change 2*s+1 ≤ h at hs
      have ht : h-s ≤ 2^(h-s-1) := by
        calc
          _ = (h-s-1)+1 := by omega
          _ ≤ 2^(h-s-1) := Nat.lt_two_pow_self
      calc
        _ ≤ (2*2^(h-s-1))*2^s := Nat.mul_le_mul_right _ (by omega)
        _ = 2^h := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have weighted : (h+1)*2^s*error p (8*h) h ≤ 2*p^(8*h) :=
    (Nat.mul_le_mul_right _ unit).trans (digit_error p h hp)
  have hab : (2^s*(D*error p (8*h) h))*(h+1)*p ≤ 4*T := by
    calc
      _ = (D*p)*((h+1)*2^s*error p (8*h) h) := by ring
      _ ≤ (D*p)*(2*p^(8*h)) := Nat.mul_le_mul_left _ weighted
      _ = 2*(D*(p*p^(8*h))) := by ring
      _ ≤ 4*T := by omega
  have hlogp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hlogT : Real.log (T:ℝ) ≤ (9*((h:ℝ)+1))*Real.log (p:ℝ) := by
    have hpt := Nat.lt_pow_succ_log_self hp₁ T
    have hr : (T:ℝ) ≤ (p:ℝ)^(Nat.log p T+1) := by exact_mod_cast hpt.le
    have hlt := Real.log_le_log (by exact_mod_cast (show 0<T by omega)) hr
    rw [Real.log_pow] at hlt
    exact hlt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he₃) hlogp)
  change ((2^s * (D * error p (8*h) h) : ℕ) : ℝ) * _ ≤ _
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp₀).mpr
  let U : ℝ := (2^s * (D * error p (8*h) h) : ℕ)
  change U * Real.log (T:ℝ) * p ≤ _
  have hab' : U * ((h:ℝ)+1) * p ≤ 4*(T:ℝ) := by dsimp [U]; exact_mod_cast hab
  have hU : 0 ≤ U := by dsimp [U]; positivity
  calc
    _ ≤ U * (9*((h:ℝ)+1)*Real.log (p:ℝ)) * p := by gcongr
    _ = (9*Real.log (p:ℝ))*(U*((h:ℝ)+1)*p) := by ring
    _ ≤ (9*Real.log (p:ℝ))*(4*(T:ℝ)) :=
      mul_le_mul_of_nonneg_left hab' (by positivity)
    _ = _ := by ring

end MonomialLoss

namespace MonomialLoss
open Finset



theorem total_bound {A R L Q T s : ℕ} (hR : 0<R) (hL : 3 ≤ L) (hQ : L ≤ Q)
    (hQT : Q ≤ T) (hscale : s=0 ∨ Q^(16*s+9) ≤ T) :
    let error (p m h : ℕ) : ℕ :=
      p ^ (m - h) + ∑ j ∈ range h,
        m.choose j * ((p - 1) / 2) ^ j * ((p + 1) / 2) ^ (m-j)
    let depth (T p : ℕ) := (Nat.log p T - 1) / 8
    let total (A R L Q T : ℕ) : ℕ :=
      ∑ p ∈ (Ioc L Q).filter Nat.Prime,
        ((range p).filter fun a => A*a^R%p ∈ Icc 1 L).card *
          ((T/p/p^(8*depth T p)+1)*error p (8*depth T p) (depth T p))
    (2:ℝ)^s * total A R L Q T * Real.log T ≤ 72*(L:ℝ)*R*T*Real.log Q := by
  intro error depth total
  classical
  let P := (Ioc L Q).filter Nat.Prime
  let roots (p : ℕ) := ((range p).filter fun a => A*a^R%p ∈ Icc 1 L).card
  let cost (p : ℕ) := (T/p/p^(8*depth T p)+1)*error p (8*depth T p) (depth T p)
  have hs (p) (hp : p ∈ P) : Nat.Prime p ∧ L < p ∧ p ≤ Q := by
    obtain ⟨hI,hp⟩ := mem_filter.mp hp
    exact ⟨hp,mem_Ioc.mp hI⟩
  have term (p) (hp : p ∈ P) :
      (2:ℝ)^s * ((roots p:ℝ)*cost p) * Real.log T ≤
        (36*(L:ℝ)*R*T)*(Real.log p/(p:ℝ)) := by
    obtain ⟨hprime,hl,hq⟩ := hs p hp
    have hfive : 5 ≤ p := by
      by_contra! hc
      have he : p=4 := by omega
      exact (by decide : ¬Nat.Prime 4) (he ▸ hprime)
    have hdepth : s=0 ∨ 2*s+1 ≤ depth T p := by
      rcases hscale with hz | hx
      · exact Or.inl hz
      · right
        have hpow : p^(16*s+9) ≤ T := (Nat.pow_le_pow_left hq _).trans hx
        have hh := (Nat.le_log_iff_pow_le hprime.one_lt (by omega : T≠0)).mpr hpow
        dsimp [depth]; omega
    have hh := block_weighted p T s hfive (hq.trans hQT) hdepth
    change ((2^s * cost p : ℕ) : ℝ) * Real.log T ≤ _ at hh
    push_cast at hh
    have hr : roots p ≤ L*R :=
      (MonomialRootReview.canonical_roots hprime hR hl).trans
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd hR (Nat.gcd_dvd_left _ _)))
    have hr' : (roots p:ℝ) ≤ (L:ℝ)*R := by exact_mod_cast hr
    calc
      _ = (roots p:ℝ) * (2^s * (cost p:ℝ) * Real.log T) := by ring
      _ ≤ (roots p:ℝ) * (36*(T:ℝ)*(Real.log p/(p:ℝ))) := by gcongr
      _ ≤ ((L:ℝ)*R) * (36*(T:ℝ)*(Real.log p/(p:ℝ))) := by
        apply mul_le_mul_of_nonneg_right hr'
        have := Real.log_natCast_nonneg p
        positivity
      _ = _ := by ring
  have hpSum := LossPrimeSum.bound (by omega : 0<Q) P (fun p h => ⟨(hs p h).1,(hs p h).2.2⟩)
  change (2:ℝ)^s * ((∑ p ∈ P, roots p * cost p : ℕ) : ℝ) * Real.log T ≤ _
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ P, (36*(L:ℝ)*R*T)*(Real.log p/(p:ℝ)) := Finset.sum_le_sum term
    _ = (36*(L:ℝ)*R*T)*(∑ p ∈ P, Real.log p/(p:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ (36*(L:ℝ)*R*T)*(2*Real.log Q) := mul_le_mul_of_nonneg_left hpSum (by positivity)
    _ = _ := by ring

theorem power_bound {A R L Q T s : ℕ} (hR : 0<R) (hL : 3 ≤ L) (hQ : L ≤ Q)
    (hscale : Q^(16*s+9) ≤ T) :
    let error (p m h : ℕ) : ℕ :=
      p ^ (m - h) + ∑ j ∈ range h,
        m.choose j * ((p - 1) / 2) ^ j * ((p + 1) / 2) ^ (m-j)
    let depth (T p : ℕ) := (Nat.log p T - 1) / 8
    let total (A R L Q T : ℕ) : ℕ :=
      ∑ p ∈ (Ioc L Q).filter Nat.Prime,
        ((range p).filter fun a => A*a^R%p ∈ Icc 1 L).card *
          ((T/p/p^(8*depth T p)+1)*error p (8*depth T p) (depth T p))
    (16*s+9)*2^s*total A R L Q T ≤ 72*L*R*T := by
  intro error depth total
  have hQT : Q ≤ T := (show Q ≤ Q^(16*s+9) by
    simpa using (Nat.pow_le_pow_right (by omega : 0<Q) (by omega : 1 ≤ 16*s+9))).trans hscale
  have hb := total_bound (A:=A) hR hL hQ hQT (Or.inr hscale)
  have hlog : 0 < Real.log (Q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Q by omega))
  have hQpos : 0 < (Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  have hscale' : (Q:ℝ)^(16*s+9) ≤ T := by exact_mod_cast hscale
  have hlogs := Real.log_le_log (pow_pos hQpos _) hscale'
  rw [Real.log_pow] at hlogs
  have he : ((16*s+9:ℕ):ℝ) * 2^s * (total A R L Q T:ℝ) ≤
      72*(L:ℝ)*R*T := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    calc
      _ = (2^s * (total A R L Q T:ℝ)) * (((16*s+9:ℕ):ℝ)*Real.log Q) := by ring
      _ ≤ (2^s * (total A R L Q T:ℝ)) * Real.log T :=
        mul_le_mul_of_nonneg_left hlogs (by positivity)
      _ ≤ _ := hb
  exact_mod_cast he

end MonomialLoss

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R1
open Finset
open scoped Classical

/-- Uniform bound for the small-prime loss on every monomial family. -/
private theorem small_prime_estimate : ∀ A R L Q T s : ℕ, 0 < R → 3 ≤ L → L ≤ Q → Q^(16*s+9) ≤ T →
  let h := fun p => (Nat.log p T - 1)/8
  let m := fun p => 8*h p
  let P := (Ioc L Q).filter Nat.Prime
  let C := fun p : ℕ => (range p).filter fun a => A*a^R%p ∈ Icc 1 L
  let E := fun p : ℕ => p^(m p-h p) + ∑ j ∈ range (h p),
    (m p).choose j*((p-1)/2)^j*((p+1)/2)^(m p-j)
  let loss := ∑ p ∈ P, ∑ _a ∈ C p, ∑ _b ∈ range (T/p/p^(m p)+1), E p
  (16*s+9)*2^s*loss ≤ 72*L*R*T := by
  intro A R L Q T s hR hL hQ hscale
  simpa only [Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_id] using
    MonomialLoss.power_bound (A:=A) hR hL hQ hscale
/-- A density condition involving only primes above the cutoff. -/
def H1 : Prop := ∀ k : ℕ, 17 ≤ k →
  (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
  let L := k+2
  ∃ A R v s : ℕ, 0<R ∧ R ∣ A ∧ 0<v ∧
    (∀ t : ℕ, 0<t → L+1 ≤ A*t^R ∧ L.factorial^2 ∣ A*t^R ∧
      ∀ d ∈ Icc 1 L, ∃ r y : ℕ, 0<r ∧ 2 ≤ y ∧ r ∣ A*t^R ∧
        6*r.totient ≤ r ∧ A*t^R=d*y^r) ∧
    ∀ B : ℕ, ∃ Q T : ℕ, B ≤ T ∧ L ≤ Q ∧ T ≤ Q^v ∧ Q^(16*s+9) ≤ T ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧ (∀ t ∈ G, 0<t) ∧
      (72*L*R+1)*T < (16*s+9)*2^s*G.card ∧
      ∀ t ∈ G, ∀ d ∈ Icc 1 L, ∀ p : ℕ, p.Prime → Q<p → ¬p^2 ∣ A*t^R-d →
        padicValNat p (A*t^R-d) ≤ (A*t^R-d).centralBinom.factorization p

/-- Among parameters of a fixed monomial, large repeated prime divisors for
which the full carry test fails have density zero as the cutoff increases. -/
def H2 : Prop := ∀ A R L v w : ℕ, 0<A → 0<R → 0<v → 0<w → ∃ B : ℕ,
  ∀ Q T : ℕ, B ≤ T → T ≤ Q^v →
    w * ((range T).filter (fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
      ∃ p : ℕ, p.Prime ∧ max Q T<p ∧ p^2 ∣ A*t^R-d ∧
        (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d))).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2.H2 := by
  classical
  intro simple repeated k hk prior
  let L := k+2
  obtain ⟨A,R,v,s,hR,hRA,hv,pattern,one⟩ := simple k hk prior
  have hA : 0 < A := by
    have ht := (pattern 1 (by decide)).1
    simp only [one_pow,mul_one] at ht
    omega
  let K := (16*s+9)*2^s
  obtain ⟨B₀,rep⟩ := repeated A R L v (2*K) hA hR hv (by dsimp [K]; positivity)
  obtain ⟨B₁,mid⟩ := LossSquareBand.small_squares (L:=L) (v:=v) (w:=2*K) hA hR
  refine ⟨A,R,v,hR,hRA,hv,pattern,?_⟩
  intro B
  obtain ⟨Q,T,hBT,hQ,hvT,hscale,G,hG,hpos,hdensity,hfirst⟩ := one (max B (max B₀ B₁))
  let high :=  (range T).filter (fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
    ∃ p : ℕ, p.Prime ∧ max Q T<p ∧ p^2 ∣ A*t^R-d ∧
      (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d))
  let medium := (range T).filter (fun t => ∃ d ∈ Icc 1 L, d < A*t^R ∧
    ∃ p ∈ (Ioc Q T).filter Nat.Prime, p^2 ∣ A*t^R-d)
  let bad := high ∪ medium
  have hBboth : max B₀ B₁ ≤ T := (le_max_right ..).trans hBT
  have hh : 2*K*high.card ≤ T := rep Q T ((le_max_left ..).trans hBboth) hvT
  have hm : 2*K*medium.card ≤ T := mid Q T ((le_max_right ..).trans hBboth) hvT
  have hbad : K*bad.card ≤ T := by
    have hle := Nat.mul_le_mul_left K (Finset.card_union_le high medium)
    change K*bad.card ≤ K*(high.card+medium.card) at hle
    rw [Nat.mul_add] at hle
    rw [Nat.mul_assoc] at hh hm
    omega
  have hcount := Nat.mul_le_mul_left K (Finset.card_le_card_sdiff_add_card (s:=G) (t:=bad))
  rw [Nat.mul_add] at hcount
  have hmargin : 72*L*R*T < K*(G\bad).card := by
    change (72*L*R+1)*T < K*G.card at hdensity
    rw [Nat.add_mul,one_mul] at hdensity
    omega
  let h := fun p => (Nat.log p T-1)/8
  let m := fun p => 8*h p
  refine ⟨Q,T,(le_max_left ..).trans hBT,hQ,hvT,m,h,G\bad,
    (Finset.sdiff_subset).trans hG,fun t ht => hpos t (mem_sdiff.mp ht).1,fun p _ => ?_,?_,?_⟩
  · dsimp [m]; omega
  · have hbound := small_prime_estimate A R L Q T s hR (by dsimp [L]; omega) hQ hscale
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hbound hmargin)
  · intro t ht d hd p hp hqp
    obtain ⟨htG,htnot⟩ := mem_sdiff.mp ht
    by_cases hsq : p^2 ∣ A*t^R-d
    · by_contra! hfail
      have hx := (pattern t (hpos t htG)).1
      have hdL : d ≤ L := (mem_Icc.mp hd).2
      change L+1 ≤ A*t^R at hx
      have hdx : d < A*t^R := by omega
      apply htnot
      apply Finset.mem_union.mpr
      by_cases hpt : p ≤ T
      · right
        exact mem_filter.mpr ⟨hG htG,d,hd,hdx,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqp,hpt⟩,hp⟩,hsq⟩
      · left
        exact mem_filter.mpr ⟨hG htG,d,hd,hdx,p,hp,max_lt hqp (by omega),hsq,hfail⟩
    · exact hfirst t htG d hd p hp hqp hsq
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R1
