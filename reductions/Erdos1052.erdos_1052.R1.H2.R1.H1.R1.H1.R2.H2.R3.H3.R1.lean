import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-!
For a bounded exponent of 3, split according to whether the odd part of
the exponent of 2 has at most one or at least two distinct prime divisors.
Each divisor with exactly two distinct prime factors contributes a
cyclotomic factor that lies strictly above a power of two. Once the
compulsory factor 5 is assigned to the core of 3, the reciprocal product
of the remaining binary part is strictly below 5/3. The cyclotomic
factors and the initial binary factor therefore bound the divisor count
by the remaining ternary valuation. The proof includes prime powers.

The seed splitting and complement proofs are from intellicoins1's
merged reduction #62945. The bounds below use that split at each factor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R1

open Polynomial
open scoped BigOperators Pointwise
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one two_dvd_of_isUnitaryPerfect)

/-- A divisor of a seed inherits a whole subproduct, with no increase in either budget. -/
lemma split_seed (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r) (D K k b : ℕ)
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    ∃ U⊆T, ∃ a ≤ k, ∃ j ≤ b, D*(∏r∈U,(r+1))=2^a*3^j*(∏r∈U,r) := by
  classical
  induction T using Finset.strongInductionOn generalizing D K with
  | _ T ih =>
    by_cases empty : T=∅
    · subst T
      simp only [Finset.prod_empty,mul_one] at eq
      have dv : D∣2^k*3^b := ⟨K,eq.symm⟩
      obtain ⟨x,y,dx,dy,form⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      obtain ⟨i,ik,hx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
      obtain ⟨j,jb,hy⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dy
      exact ⟨∅,by simp,i,ik,j,jb,by simpa [hx,hy] using form⟩
    have ne := Finset.nonempty_iff_ne_empty.mpr empty
    let p := T.max' ne
    have hp : p∈T := T.max'_mem ne
    have pp := (pr p hp).1
    have large := (pr p hp).2
    have d : p∣D*K*(∏r∈T,(r+1)) := by
      rw [eq]; exact (Finset.dvd_prod_of_mem id hp).mul_left _
    have notSupply : ¬p∣∏r∈T,(r+1) := by
      intro dvd
      obtain ⟨r,hr,dr⟩ := (pp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp dvd
      have mx : r ≤ p := T.le_max' r hr
      have gr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pp (by omega) (pr r hr).1
        (by have := (pr r hr).2; omega) dr
      omega
    let S := T.erase p
    have smaller : S⊂T := Finset.erase_ssubset hp
    have ps (r : ℕ) (hr : r∈S) := pr r (Finset.mem_erase.mp hr).2
    have succs : (∏r∈T,(r+1))=(p+1)*(∏r∈S,(r+1)) := (Finset.mul_prod_erase _ _ hp).symm
    have vals : (∏r∈T,r)=p*(∏r∈S,r) := (Finset.mul_prod_erase T id hp).symm
    rw [succs,vals] at eq
    rcases pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_right notSupply) with dp|kp
    · obtain ⟨z,hz⟩ := dp
      have e : (z*(p+1))*K*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      have minus : p∉U := fun h => Finset.notMem_erase _ _ (sub h)
      refine ⟨insert p U,Finset.insert_subset hp (sub.trans (Finset.erase_subset _ _)),a,ha,j,hj,?_⟩
      rw [Finset.prod_insert minus,Finset.prod_insert minus,hz]
      linear_combination p*bal
    · obtain ⟨z,hz⟩ := kp
      have e : D*(z*(p+1))*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      exact ⟨U,sub.trans (Finset.erase_subset _ _),a,ha,j,hj,bal⟩

/-- The complementary seed inherits exactly the unused exponents. -/
lemma complementary {D K a b k h : ℕ} {U T : Finset ℕ} (sub : U⊆T)
    (pr : ∀r∈T, 0 < r) (ak : a≤k) (bh : b≤h)
    (sm : D*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r))
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^h*(∏r∈T,r)) :
    K*(∏r∈T \ U,(r+1))=2^(k-a)*3^(h-b)*(∏r∈T \ U,r) := by
  classical
  have two : 2^k=2^a*2^(k-a) := by rw [←pow_add]; congr 1; omega
  have tri : 3^h=3^b*3^(h-b) := by rw [←pow_add]; congr 1; omega
  rw [←Finset.prod_sdiff sub (f:=fun r => r+1),←Finset.prod_sdiff sub (f:=fun r : ℕ => r),two,tri] at eq
  have pos : 0 < 2^a*3^b*(∏r∈U,r) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun r hr => pr r (sub hr)))
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = D*K*((∏r∈T \ U,(r+1))*(∏r∈U,(r+1))) := by rw [←sm]; ring
    _ = _ := eq.trans (by ring)

private lemma cyclotomic_cast {X d : ℕ} (hd : 2 < d) :
    ((eval (-(X : ℤ)) (cyclotomic d ℤ)).toNat : ℤ) = eval (- (X : ℤ)) (cyclotomic d ℤ) :=
  Int.toNat_of_nonneg (cyclotomic_pos hd _).le

lemma seed_factorization (X s : ℕ) (hs : Odd s) :
    X^s+1 = (X+1) * ∏ d ∈ s.divisors.erase 1, (eval (-(X : ℤ)) (cyclotomic d ℤ)).toNat := by
  classical
  have sp : 0 < s := hs.pos
  have one : 1 ∈ s.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, sp.ne'⟩
  have factors := congrArg (eval (- (X : ℤ)))
    (prod_cyclotomic_eq_X_pow_sub_one sp ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, hs.neg_pow] at factors
  rw [← Finset.mul_prod_erase _ _ one, cyclotomic_one, eval_sub, eval_X, eval_one] at factors
  have castFactor :
      ∏ d ∈ s.divisors.erase 1, eval (- (X : ℤ)) (cyclotomic d ℤ) =
        ∏ d ∈ s.divisors.erase 1, ((eval (-(X : ℤ)) (cyclotomic d ℤ)).toNat : ℤ) := by
    apply Finset.prod_congr rfl
    intro d hd
    have odd := hs.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2)
    have ne := (Finset.mem_erase.mp hd).1
    obtain ⟨j, hj⟩ := odd
    exact (cyclotomic_cast (by omega)).symm
  rw [castFactor] at factors
  have h : (X : ℤ)^s+1 =
      ((X : ℤ)+1) * ∏ d ∈ s.divisors.erase 1, ((eval (-(X : ℤ)) (cyclotomic d ℤ)).toNat : ℤ) := by
    linear_combination factors
  exact_mod_cast h

private lemma prime_factorization {X p : ℕ} (hp : p.Prime) (ho : Odd p) :
    X^p+1 = (X+1) * (eval (-(X : ℤ)) (cyclotomic p ℤ)).toNat := by
  have h := seed_factorization X p ho
  have erase : ({1, p} : Finset ℕ).erase 1 = {p} := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  simpa [hp.divisors, erase] using h

lemma pair_factorization (X : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpOdd : Odd p) (hqOdd : Odd q) (hpq : p ≠ q) :
    (X^p+1)*(X^q+1)*(eval (-(X : ℤ)) (cyclotomic (p*q) ℤ)).toNat = (X^(p*q)+1)*(X+1) := by
  classical
  have ht : (p*q).divisors = {1, p, q, p*q} := by
    ext d
    have nz : p*q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro dvd
      obtain ⟨a, b, da, db, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors dvd)
      rcases (Nat.dvd_prime hp).mp da with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp db with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, nz⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, nz⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, nz⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, nz⟩
  have pqLtP : p < p*q := by nlinarith [hp.pos, hq.two_le, Nat.mul_le_mul_left p hq.two_le]
  have pqLtQ : q < p*q := by nlinarith [hq.pos, hp.two_le, Nat.mul_le_mul_right q hp.two_le]
  have lpq : 1 < p*q := hp.one_lt.trans pqLtP
  have right := seed_factorization X (p*q) (hpOdd.mul hqOdd)
  have erase : ({1, p, q, p*q} : Finset ℕ).erase 1 = {p, q, p*q} := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  rw [ht, erase] at right
  have pn : p ∉ ({q, p*q} : Finset ℕ) := by simp [hpq, pqLtP.ne]
  have qn : q ∉ ({p*q} : Finset ℕ) := by simp [pqLtQ.ne]
  rw [Finset.prod_insert pn, Finset.prod_insert qn, Finset.prod_singleton] at right
  rw [prime_factorization hp hpOdd, prime_factorization hq hqOdd, right]
  ring

private lemma four_powers {X p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    X^(p*q) = X * X^(p-1) * X^(q-1) * X^((p-1)*(q-1)) := by
  have exp : p*q = 1+(p-1)+(q-1)+(p-1)*(q-1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [exp, pow_add, pow_add, pow_add, pow_one]

private lemma pair_bounds_aux {X Y Z W C : ℚ} (hx : 2 ≤ X) (hy : 4 ≤ Y)
    (hz : 4 ≤ Z) (hw : 1 ≤ W)
    (identity : (X*Y+1)*(X*Z+1)*C = (X*Y*Z*W+1)*(X+1)) :
    W < C ∧ X*C < (X+1)*W := by
  have denom : 0 < (X*Y+1)*(X*Z+1) := by positivity
  have delta : 1 ≤ Y*Z-Y-Z := by
    nlinarith [mul_nonneg (show 0 ≤ Y-2 by linarith) (show 0 ≤ Z-2 by linarith)]
  have decay : 1 ≤ X*(Y*Z-Y-Z) := by
    nlinarith [mul_nonneg (show 0 ≤ X-1 by linarith) (show 0 ≤ Y*Z-Y-Z-1 by linarith)]
  have increment : 0 < (X*Y*Z*W+1)*(X+1) - (X*Y+1)*(X*Z+1)*W := by
    have nonneg := mul_nonneg (show 0 ≤ X*(Y*Z-Y-Z)-1 by linarith) (show 0 ≤ W by linarith)
    nlinarith only [nonneg,hx]
  have reduction : 0 < (X*Y+1)*(X*Z+1)*((X+1)*W) - X*((X*Y*Z*W+1)*(X+1)) := by
    have left : 0 < X*(Y+Z)*W-X := by
      have step := mul_nonneg (show 0 ≤ Y+Z-2 by linarith) (show 0 ≤ W by linarith)
      have more := mul_pos (show 0 < X by linarith) (show 0 < (Y+Z)*W-1 by nlinarith)
      nlinarith only [more]
    have middle := mul_pos (show 0 < X+1 by linarith) (show 0 < X*(Y+Z)*W-X+W by linarith)
    nlinarith only [middle]
  constructor
  · exact (mul_lt_mul_iff_of_pos_left denom).mp (by linarith only [increment, identity])
  · apply (mul_lt_mul_iff_of_pos_left denom).mp
    calc
      _ = X*((X*Y*Z*W+1)*(X+1)) := by linear_combination X*identity
      _ < _ := by linarith only [reduction]

/-- A two-prime factor lies strictly above its leading power, with relative excess below 1/X. -/
theorem pair_bounds {X p q : ℕ} (hx : 2 ≤ X)
    (hp : p.Prime) (hq : q.Prime) (hpOdd : Odd p) (hqOdd : Odd q) (hpq : p ≠ q) :
    let W := (X : ℚ)^((p-1)*(q-1))
    W < (eval (-(X : ℤ)) (cyclotomic (p*q) ℤ)).toNat ∧ (X : ℚ)*(eval (-(X : ℤ)) (cyclotomic (p*q) ℤ)).toNat < (X+1)*W := by
  dsimp only
  have p3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpOdd; omega
  have q3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hqOdd; omega
  have id := congrArg (Nat.cast : ℕ → ℚ) (pair_factorization X hp hq hpOdd hqOdd hpq)
  push_cast at id
  have same (j : ℕ) (hj : 1 ≤ j) : (X : ℚ)^j = X * (X : ℚ)^(j-1) := by
    calc
      _ = (X : ℚ)^(1+(j-1)) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [pow_add, pow_one]
  have casts := congrArg (Nat.cast : ℕ → ℚ) (four_powers (X := X) (p := p) (q := q) (by omega) (by omega))
  push_cast at casts
  rw [casts, same p (by omega), same q (by omega)] at id
  have base : (2 : ℚ) ≤ X := by exact_mod_cast hx
  have floor (j : ℕ) (hj : 2 ≤ j) : (4 : ℚ) ≤ (X : ℚ)^j := by
    calc
      _ = (2 : ℚ)^2 := by norm_num
      _ ≤ (X : ℚ)^2 := pow_le_pow_left₀ (by norm_num) base _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hj
  exact pair_bounds_aux base (floor (p-1) (by omega)) (floor (q-1) (by omega))
    (one_le_pow₀ (by linarith)) id

private lemma evaluate_expand {X d p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ d) :
    (eval (-(X : ℤ)) (cyclotomic (d*p) ℤ)).toNat = (eval (-(((X^p) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat := by
  rw [← cyclotomic_expand_eq_cyclotomic hp hd, expand_eval, ho.neg_pow, Nat.cast_pow]

private lemma evaluate_expansion {d p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ d)
    (a X : ℕ) : (eval (-(X : ℤ)) (cyclotomic (d*p^a) ℤ)).toNat = (eval (-(((X^(p^a)) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat := by
  induction a generalizing X with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc]
    rw [evaluate_expand hp ho (hd.trans (dvd_mul_right d (p^a))), ih, ← pow_mul,
      mul_comm p (p^a)]

/-- A factor for two prime powers is a pair factor evaluated at a power of the base. -/
theorem pair_power_eval (X : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpOdd : Odd p) (hqOdd : Odd q) (i j : ℕ) :
    (eval (-(X : ℤ)) (cyclotomic (p^(i+1)*q^(j+1)) ℤ)).toNat =
      (eval (-(((X^(q^j*p^i)) : ℕ) : ℤ)) (cyclotomic (p*q) ℤ)).toNat := by
  have index : p^(i+1)*q^(j+1) = (p*q)*p^i*q^j := by simp only [pow_succ]; ring
  rw [index, evaluate_expansion hq hqOdd
    ((dvd_mul_left q p).trans (dvd_mul_right (p*q) (p^i))),
    evaluate_expansion hp hpOdd (dvd_mul_right p q), ← pow_mul]

/-- For odd indices with two distinct prime factors, the evaluated factor lies
above a power of two and has a controlled relative excess. -/
theorem two_factor_gap {k d : ℕ} (hk : 1 ≤ k) (ho : Odd d) (hd : d.primeFactors.card = 2) :
    ∃ w : ℕ, (2 : ℚ)^w < (eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat ∧
      (2 : ℚ)^k * ((eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat : ℚ) <
        ((2 : ℚ)^k+1) * (2 : ℚ)^w := by
  obtain ⟨p, q, hne, support⟩ := Finset.card_eq_two.mp hd
  have pm : p ∈ d.primeFactors := by simp [support]
  have qm : q ∈ d.primeFactors := by simp [support]
  obtain ⟨hp, pd, dn⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨hq, qd, _⟩ := Nat.mem_primeFactors.mp qm
  have pi := hp.factorization_pos_of_dvd dn pd
  have qj := hq.factorization_pos_of_dvd dn qd
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.factorization p ≠ 0)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.factorization q ≠ 0)
  have shape := Nat.prod_factorization_pow_eq_self dn
  rw [Finsupp.prod, Nat.support_factorization, support, Finset.prod_pair hne, hi, hj] at shape
  have pair := pair_power_eval (2^k) hp hq (ho.of_dvd_nat pd) (ho.of_dvd_nat qd) i j
  rw [shape] at pair
  let l := k*(q^j*p^i)
  have kl : k ≤ l := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hp.pos))
  have two : 2 ≤ (2 : ℕ)^l := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (hk.trans kl)
  have br := pair_bounds two hp hq (ho.of_dvd_nat pd) (ho.of_dvd_nat qd) hne
  rw [← pow_mul] at pair
  change (eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat = (eval (-(((2^l) : ℕ) : ℤ)) (cyclotomic (p*q) ℤ)).toNat at pair
  rw [← pair] at br
  push_cast at br
  rw [← pow_mul] at br
  let w := l*((p-1)*(q-1))
  have feet : (2 : ℚ)^k ≤ 2^l := pow_le_pow_right₀ (by norm_num) kl
  refine ⟨w, br.1, ?_⟩
  have h : (2 : ℚ)^l * ((eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat : ℚ) <
      ((2 : ℚ)^l+1)*(2 : ℚ)^w := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using br.2
  have c : ((eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat : ℚ)-(2 : ℚ)^w > 0 := by
    apply sub_pos.mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using br.1
  have order := mul_le_mul_of_nonneg_right feet c.le
  nlinarith only [order,h]

lemma abundance_ge_one {P : Finset ℕ} (pos : ∀ r ∈ P, 0 < r) : 1 ≤ (∏ r ∈ P, ((r : ℚ)+1)/r) := by
  apply Finset.one_le_prod
  intro r hr
  exact (le_div_iff₀ (by exact_mod_cast pos r hr)).mpr (by simp)

lemma abundance_split {U P : Finset ℕ} (sub : U ⊆ P) :
    (∏ r ∈ U, ((r : ℚ)+1)/r) * (∏ r ∈ (P \ U), ((r : ℚ)+1)/r) = (∏ r ∈ P, ((r : ℚ)+1)/r) := by
  classical
  rw [mul_comm]
  exact Finset.prod_sdiff sub

lemma balance_abundance {D a b : ℕ} {P : Finset ℕ} (pos : ∀ r ∈ P, 0 < r)
    (bal : D*(∏ r ∈ P, (r+1)) = 2^a*3^b*(∏ r ∈ P, r)) :
    (D : ℚ)*(∏ r ∈ P, ((r : ℚ)+1)/r) = 2^a*3^b := by
  have h := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at h
  have p : 0 < (∏ r ∈ P, (r : ℚ)) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff (ne_of_gt p)]
  exact h

private lemma zero_charge_weight {D a w : ℕ} {P : Finset ℕ} {ρ : ℚ}
    (pos : ∀ r ∈ P, 0 < r) (lo : (2 : ℚ)^w < D) (hi : ρ*D ≤ (2 : ℚ)^(w+1))
    (bal : D*(∏ r ∈ P, (r+1)) = 2^a*3^0*(∏ r ∈ P, r)) : ρ ≤ (∏ r ∈ P, ((r : ℚ)+1)/r) := by
  have dp : (0 : ℚ) < D := (by positivity : (0 : ℚ) < 2^w).trans lo
  have hb := balance_abundance pos bal
  simp only [pow_zero, mul_one] at hb
  have hd : (D : ℚ) ≤ (2 : ℚ)^a := by
    simpa only [mul_one, hb] using mul_le_mul_of_nonneg_left (abundance_ge_one pos) dp.le
  have aw : w+1 ≤ a := by
    by_contra! not_le
    exact (not_lt_of_ge (hd.trans (pow_le_pow_right₀ (by norm_num) (by omega : a ≤ w)))) lo
  apply (mul_le_mul_iff_of_pos_right dp).mp
  calc
    _ ≤ (2 : ℚ)^(w+1) := hi
    _ ≤ (2 : ℚ)^a := pow_le_pow_right₀ (by norm_num) aw
    _ = _ := by rw [mul_comm, hb]

/-- Every factor consumes a factor of three or contributes at least ρ to the abundance. -/
theorem weighted_seed_count {ι : Type*} (I : Finset ι) (C : ι → ℕ) {ρ : ℚ}
    (ρone : 1 ≤ ρ)
    (gap : ∀ d ∈ I, ∃ w : ℕ, (2 : ℚ)^w < C d ∧ ρ*C d ≤ (2 : ℚ)^(w+1))
    {P : Finset ℕ} (pr : ∀ r ∈ P, r.Prime ∧ 3 < r) {K a b : ℕ}
    (eq : (∏ d ∈ I, C d)*K*(∏ r ∈ P, (r+1)) = 2^a*3^b*(∏ r ∈ P, r)) :
    ρ^I.card ≤ ρ^b*(∏ r ∈ P, ((r : ℚ)+1)/r) := by
  classical
  induction I using Finset.induction_on generalizing P K a b with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ρone)
      (abundance_ge_one (fun r hr => (pr r hr).1.pos))
  | @insert d J not_in ih =>
    have factor : C d*((∏ t ∈ J, C t)*K)*(∏ r ∈ P, (r+1)) = 2^a*3^b*(∏ r ∈ P, r) := by
      simpa only [Finset.prod_insert not_in, mul_assoc] using eq
    obtain ⟨U, sub, i, ia, j, jb, small⟩ :=
      split_seed P pr (C d) ((∏ t ∈ J, C t)*K) a b factor
    have upos (r : ℕ) (hr : r ∈ U) := (pr r (sub hr)).1.pos
    have rU := abundance_ge_one upos
    have first : ρ ≤ ρ^j*(∏ r ∈ U, ((r : ℚ)+1)/r) := by
      by_cases z : j = 0
      · obtain ⟨w, low, high⟩ := gap d (Finset.mem_insert_self d J)
        rw [z] at small
        simpa only [z, pow_zero, one_mul] using zero_charge_weight upos low high small
      · have jp : 1 ≤ j := by omega
        have power := pow_le_pow_right₀ ρone jp
        rw [pow_one] at power
        exact power.trans (le_mul_of_one_le_right (by positivity) rU)
    have tail := complementary sub (fun r hr => (pr r hr).1.pos) ia jb small factor
    have rest := ih (fun t ht => gap t (Finset.mem_insert_of_mem ht))
      (fun r hr => pr r (Finset.mem_sdiff.mp hr).1) tail
    rw [Finset.card_insert_of_notMem not_in, pow_succ']
    calc
      _ ≤ (ρ^j*(∏ r ∈ U, ((r : ℚ)+1)/r))*(ρ^(b-j)*(∏ r ∈ (P \ U), ((r : ℚ)+1)/r)) :=
        mul_le_mul first rest (by positivity) (ρone.trans' (by norm_num) |>.trans first)
      _ = ρ^(j+(b-j))*((∏ r ∈ U, ((r : ℚ)+1)/r)*(∏ r ∈ (P \ U), ((r : ℚ)+1)/r)) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.add_sub_of_le jb, abundance_split sub]

lemma index_weight {k s a b : ℕ} {P : Finset ℕ}
    (kp : 1 ≤ k) (ho : Odd s) (pr : ∀ r ∈ P, r.Prime ∧ 3 < r)
    (eq : (2^(k*s)+1)*(∏ r ∈ P, (r+1)) = 2^a*3^b*(∏ r ∈ P, r))
    {ρ : ℚ} (ρone : 1 ≤ ρ) (hρ : ρ*((2 : ℚ)^k+1) ≤ 2*2^k) :
    ρ^((s.divisors.filter (fun d => d.primeFactors.card = 2)).card+1) ≤ ρ^b*(∏ r ∈ P, ((r : ℚ)+1)/r) := by
  classical
  let L := s.divisors.filter (fun d => d.primeFactors.card = 2)
  let U := s.divisors.erase 1
  let C (d : ℕ) := if d = 1 then 2^k+1 else (eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat
  have not_one : 1 ∉ L := by simp [L]
  have sub : L ⊆ U := by
    intro d hd
    exact Finset.mem_erase.mpr ⟨fun h => not_one (h ▸ hd), (Finset.mem_filter.mp hd).1⟩
  have div_eq := seed_factorization (2^k) s ho
  rw [← pow_mul, ← Finset.prod_sdiff sub] at div_eq
  have prod_eq :
      (∏ d ∈ insert 1 L, C d) * (∏ d ∈ U \ L, (eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat) = 2^(k*s)+1 := by
    have part : (∏ d ∈ L, C d) = ∏ d ∈ L, (eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat := by
      apply Finset.prod_congr rfl
      intro d hd
      have dne : d ≠ 1 := fun h => not_one (h ▸ hd)
      simp only [C, if_neg dne]
    rw [Finset.prod_insert not_one, part]
    simp only [C, if_pos rfl]
    exact (div_eq.trans (by ring)).symm
  have power_gap (d : ℕ) (hd : d ∈ insert 1 L) :
      ∃ w : ℕ, (2 : ℚ)^w < C d ∧ ρ*C d ≤ (2 : ℚ)^(w+1) := by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · refine ⟨k, ?_, ?_⟩
      · simp [C]
      · simpa [C, pow_succ, mul_comm] using hρ
    · have dne : d ≠ 1 := fun h => not_one (h ▸ hd)
      obtain ⟨member, count⟩ := Finset.mem_filter.mp hd
      have o := ho.of_dvd_nat (Nat.dvd_of_mem_divisors member)
      obtain ⟨w, low, high⟩ := two_factor_gap kp o count
      simp only [C, if_neg dne]
      refine ⟨w, low, ?_⟩
      have rp : 0 ≤ ρ := by linarith
      apply (mul_le_mul_iff_of_pos_left (show (0 : ℚ) < 2^k by positivity)).mp
      calc
        _ = ρ*((2 : ℚ)^k*((eval (-(((2^k) : ℕ) : ℤ)) (cyclotomic d ℤ)).toNat : ℚ)) := by ring
        _ ≤ ρ*(((2 : ℚ)^k+1)*2^w) := mul_le_mul_of_nonneg_left high.le rp
        _ ≤ (2*2^k)*(2^w) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have bound := weighted_seed_count (insert 1 L) C ρone power_gap pr (prod_eq.symm ▸ eq)
  simpa only [Finset.card_insert_of_notMem not_one, L] using bound

private lemma abundance_cap {m e : ℕ} {P : Finset ℕ} (pr : ∀ r ∈ P, r.Prime ∧ 3 < r)
    (eq : (2^m+1)*(1+3^e)*(∏ r ∈ P, (r+1)) = 2^(m+1)*3^e*(∏ r ∈ P, r)) :
    (∏ r ∈ P, ((r : ℚ)+1)/r) < 2 := by
  have bal := balance_abundance (fun r hr => (pr r hr).1.pos) eq
  push_cast at bal
  let D : ℚ := (2^m+1)*(1+3^e)
  change D*(∏ r ∈ P, ((r : ℚ)+1)/r) = (2 : ℚ)^(m+1)*3^e at bal
  rw [pow_succ] at bal
  have dp : 0 < D := by dsimp [D]; positivity
  apply (mul_lt_mul_iff_of_pos_left dp).mp
  rw [bal]
  dsimp only [D]
  nlinarith only [show (0 : ℚ) < 2^m by positivity, show (0 : ℚ) < 3^e by positivity]

/-- Removing the fixed core leaves a binary balance with one fewer ternary unit
and abundance strictly below 5/3. -/
lemma peel_core {m e : ℕ} {P : Finset ℕ} (pr : ∀ r ∈ P, r.Prime ∧ 3 < r)
    (five : 5 ∣ 1+3^e)
    (eq : (2^m+1)*(1+3^e)*(∏ r ∈ P, (r+1)) = 2^(m+1)*3^e*(∏ r ∈ P, r)) :
    ∃ V ⊆ P, ∃ a b : ℕ, b+1 ≤ e ∧ (∏ r ∈ V, ((r : ℚ)+1)/r) < 5/3 ∧
      (2^m+1)*(∏ r ∈ V, (r+1)) = 2^a*3^b*(∏ r ∈ V, r) := by
  classical
  have alt : (1+3^e)*(2^m+1)*(∏ r ∈ P, (r+1)) = 2^(m+1)*3^e*(∏ r ∈ P, r) := by
    rw [mul_comm (1+3^e)]; exact eq
  obtain ⟨U, sub, x, xm, y, ye, small⟩ := split_seed P pr (1+3^e) (2^m+1) (m+1) e alt
  have mem : 5 ∈ U := by
    have d : 5 ∣ 2^x*3^y*(∏ r ∈ U, r) := by rw [← small]; exact five.mul_right _
    rcases Nat.prime_five.dvd_mul.mp d with d | d
    · rcases Nat.prime_five.dvd_mul.mp d with d | d
      · exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow d))
      · exact False.elim ((by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow d))
    · obtain ⟨p, hp, pd⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff id).mp d
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (pr p (sub hp)).1).mp pd) ▸ hp
  have pos : 0 < y := by
    by_contra! no
    have z : y = 0 := by omega
    have d : 3 ∣ 2^x*3^y*(∏ r ∈ U, r) := by
      rw [← small]
      exact (((by decide : 3 ∣ 5+1).trans (Finset.dvd_prod_of_mem (fun r => r+1) mem))).mul_left _
    rw [z, pow_zero, mul_one] at d
    rcases Nat.prime_three.dvd_mul.mp d with d | d
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
    · obtain ⟨p, hp, pd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp d
      have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p (sub hp)).1).mp pd
      have large := (pr p (sub hp)).2
      omega
  let V := P \ U
  have vp : V ⊆ P := Finset.sdiff_subset
  have u5 := abundance_split (Finset.singleton_subset_iff.mpr mem)
  have single : (∏ r ∈ ({5} : Finset ℕ), ((r : ℚ)+1)/r) = 6/5 := by norm_num
  rw [single] at u5
  have one := abundance_ge_one (P := U \ {5})
    (fun r hr => (pr r (sub (Finset.mem_sdiff.mp hr).1)).1.pos)
  have lower : 6/5 ≤ (∏ r ∈ U, ((r : ℚ)+1)/r) := by linarith only [u5, one]
  have vpos : 0 ≤ (∏ r ∈ V, ((r : ℚ)+1)/r) :=
    (by norm_num : (0 : ℚ) ≤ 1).trans
      (abundance_ge_one (fun r hr => (pr r (vp hr)).1.pos))
  have split := abundance_split sub
  have cap := abundance_cap pr eq
  have w := mul_le_mul_of_nonneg_right lower vpos
  refine ⟨V, vp, m+1-x, e-y, by omega, ?_, ?_⟩
  · nlinarith only [w,split,cap]
  · exact complementary sub (fun r hr => (pr r hr).1.pos) xm ye small alt

/-- Bounds the number of two-prime divisors of the odd index, with an additional
charge once the binary base is at least eight. -/
theorem pure_core_index_bound {k s e : ℕ} {P : Finset ℕ} (kp : 1 ≤ k) (ho : Odd s)
    (pr : ∀ r ∈ P, r.Prime ∧ 3 < r) (five : 5 ∣ 1+3^e)
    (eq : (2^(k*s)+1)*(1+3^e)*(∏ r ∈ P, (r+1)) =
      2^(k*s+1)*3^e*(∏ r ∈ P, r)) :
    let N := (s.divisors.filter (fun d => d.primeFactors.card = 2)).card
    N+1 ≤ e ∧ (3 ≤ k → N+2 ≤ e) := by
  dsimp only
  let N := (s.divisors.filter (fun d => d.primeFactors.card = 2)).card
  obtain ⟨V, sub, a, b, be, cap, small⟩ := peel_core pr five eq
  have vp (r : ℕ) (hr : r ∈ V) := pr r (sub hr)
  have x2 : (2 : ℚ) ≤ 2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) kp
  have count (ρ : ℚ) (ρone : 1 ≤ ρ) (gap : ρ*((2 : ℚ)^k+1) ≤ 2*2^k)
      (d : ℕ) (capr : (∏ r ∈ V, ((r : ℚ)+1)/r) < ρ^d) : N+1 < b+d := by
    have h := index_weight kp ho vp small ρone gap
    have upper : ρ^(N+1) < ρ^(b+d) := calc
      _ ≤ ρ^b*(∏ r ∈ V, ((r : ℚ)+1)/r) := h
      _ < ρ^b*ρ^d := mul_lt_mul_of_pos_left capr (by positivity)
      _ = _ := (pow_add _ _ _).symm
    by_contra! opposite
    exact (not_lt_of_ge (pow_le_pow_right₀ ρone opposite)) upper
  have w := count (4/3) (by norm_num) (by linarith only [x2]) 2
    (cap.trans (by norm_num))
  refine ⟨by omega, fun k3 => ?_⟩
  have x8 : (8 : ℚ) ≤ 2^k := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) k3
    norm_num at h
    exact h
  have w' := count (16/9) (by norm_num) (by linarith only [x8]) 1
    (cap.trans (by norm_num))
  omega

theorem registered_index_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (five : 5 ∣ 1+3^n.factorization 3) :
    let m := padicValNat 2 n
    let s := ordCompl[2] m
    let N := (s.divisors.filter (fun d => d.primeFactors.card = 2)).card
    N+1 ≤ n.factorization 3 ∧ (4 ∣ m → N+2 ≤ n.factorization 3) := by
  dsimp only
  let m := padicValNat 2 n
  let k := ordProj[2] m
  let s := ordCompl[2] m
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have mp : 1 ≤ m := (padicValNat_dvd_iff_le hn.2.ne').mp
    (by simpa using two_dvd_of_isUnitaryPerfect hn)
  have ho : Odd s := Nat.not_even_iff_odd.mp
    (fun ev => Nat.not_dvd_ordCompl Nat.prime_two (by omega : m ≠ 0) ev.two_dvd)
  have kform : k = 2^m.factorization 2 := rfl
  have ks : k*s = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have kp : 1 ≤ k := Nat.ordProj_pos m 2
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp p2 p3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      p3 ((only3 p).mp ⟨pr, p2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      (by decide : 3 ∣ 3^2).trans ((only3 3).mpr rfl).2.2, hn.2.ne'⟩
  obtain ⟨pr, equation⟩ := kernel_balance_one hn three (by decide) hs
  have pr' (r : ℕ) (hr : r ∈ (n.primeFactors.erase 2).filter
      (fun p => p ∉ ({3} : Finset ℕ))) : r.Prime ∧ 3 < r := by
    obtain ⟨p, two⟩ := pr r hr
    have three := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_singleton] at three
    exact ⟨p, by have := p.two_le; omega⟩
  have ks' : k*s = padicValNat 2 n := ks
  rw [Nat.factorization_def n Nat.prime_two, ← ks'] at equation
  have result := pure_core_index_bound kp ho pr' five equation
  refine ⟨result.1, fun d => result.2 ?_⟩
  have two : 2 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp (by simpa using d)
  rw [kform]
  have h := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) two
  norm_num at h
  omega

/-- The odd part of the binary exponent is one or a prime power. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 42 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    let s := ordCompl[2] (padicValNat 2 n)
    s.primeFactors.card ≤ 1 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

/-- The odd part has at least two distinct prime factors and a bounded
number of divisors with exactly two distinct prime factors. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 42 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    let s := ordCompl[2] (padicValNat 2 n)
    let D := s.divisors.filter (fun d => d.primeFactors.card = 2)
    2 ≤ s.primeFactors.card →
    D.card + 1 ≤ n.factorization 3 →
    (4 ∣ padicValNat 2 n → D.card + 2 ≤ n.factorization 3) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.H3 := by
  intro small large E
  obtain ⟨K1, h1⟩ := small E
  obtain ⟨K2, h2⟩ := large E
  refine ⟨max K1 K2, ?_⟩
  intro n hn only3 e4 e42 eE fiveD fiveN core binary
  by_cases count : (ordCompl[2] (padicValNat 2 n)).primeFactors.card ≤ 1
  · exact (h1 n hn only3 e4 e42 eE fiveD fiveN core binary count).trans (le_max_left _ _)
  · have hd := registered_index_bound hn only3 fiveD
    exact (h2 n hn only3 e4 e42 eE fiveD fiveN core binary (by omega) hd.1 hd.2).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R1
