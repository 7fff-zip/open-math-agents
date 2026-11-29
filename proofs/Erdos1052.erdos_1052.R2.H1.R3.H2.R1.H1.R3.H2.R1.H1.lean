import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1
import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-!
Jared Whalen (@CodeWhale44) initiated this AI-assisted research. Codex derived and
formalized this direct proof of the uniform shifted-prime reciprocal-tail bound.
The statement comes from @jaredsaintaubin's reduction #62051, which cites Kevin
Ford's Poisson approximation theorem. Our proof uses a finite sieve, the Chinese
remainder theorem and estimates for sums of reciprocals of primes. Both
estimates proposed in #72896 are proved within this file.
-/

/-
Jared Whalen (@CodeWhale44) initiated the AI-assisted work. Codex derived
the elementary sieve argument and formalized the reduction. The registered
parent by @jaredsaintaubin points to Kevin Ford's *Poisson Approximation of
Prime Divisors of Shifted Primes* (IMRN 2025, doi:10.1093/imrn/rnaf079)
as an existing analytic route. Here H1 uses a direct two-residue sieve on
ordinary integers and H2 asks for a uniform bound for its explicit Euler
product and numerical errors. The argument from these two estimates to the
rational reciprocal tail is proved below.
-/

namespace CodeWhale44.ShiftedPrimeTransfer
open scoped BigOperators Topology

/-- Finite Bonferroni and Chinese remainder bounds for marked integer residues. -/
def H1 : Prop :=
  let singles (n : ℕ) := ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let marked (j : ℕ) (E : Finset ℕ) (n : ℕ) :=
    (sieve j E).filter (fun q => q ∣ n ∨ q ∈ singles n)
  let weight (j : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ := 1 / (4:ℝ)^(marked j E n).card
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  ∀ (j : ℕ) (E : Finset ℕ),
    ∑ n ∈ Finset.Ico (2^j) (2^(j+1)), weight j E n ≤ upper j E

/-- Uniform upper bound for the independent Euler product and its numerical errors. -/
def H2 : Prop :=
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  ∀ (H : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ E : Finset ℕ,
    (∀ q ∈ E, q.Prime) → (∑ q ∈ E, 1/(q:ℚ)) ≤ H →
      upper j E ≤ (2:ℝ)^j * (C * (j:ℝ)^(-(6/5:ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1.H1 := by
  classical
  let singles (n : ℕ) := ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let marked (j : ℕ) (E : Finset ℕ) (n : ℕ) :=
    (sieve j E).filter (fun q => q ∣ n ∨ q ∈ singles n)
  let weight (j : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ := 1 / (4:ℝ)^(marked j E n).card
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  have eligible_marks {j K p : ℕ} {E : Finset ℕ} (hp : p.Prime)
      (hk : (singles p \ E).card ≤ K) : (marked j E p).card ≤ K+1 := by
    have sub : marked j E p ⊆ insert p (singles p \ E) := by
      intro q hq
      obtain ⟨hs,hd|hd⟩ := Finset.mem_filter.mp hq
      · have hpr := Nat.prime_of_mem_primesBelow (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).2
        exact Finset.mem_insert.mpr (Or.inl <| (Nat.dvd_prime hp).mp hd |>.resolve_left hpr.ne_one)
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hd,(Finset.mem_sdiff.mp hs).2⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))

  have layer {E W : Finset ℕ} {j K : ℕ}
      (conditions : ∀ p ∈ W, p.Prime ∧ (singles p \ E).card ≤ K ∧ Nat.log 2 p = j) :
      ∑ p ∈ W, 1 / ((p:ℝ) + 1) ≤
        ((4:ℝ)^(K+1) / (2:ℝ)^j) * ∑ n ∈ Finset.Ico (2^j) (2^(j+1)), weight j E n := by
    have sub : W ⊆ Finset.Ico (2^j) (2^(j+1)) := by
      intro p hp
      obtain ⟨prime,_,rfl⟩:=conditions p hp
      exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 prime.ne_zero,Nat.lt_pow_succ_log_self (by decide) p⟩
    have coeff : 0 ≤ (4:ℝ)^(K+1)/(2:ℝ)^j := by positivity
    calc
      _ ≤ ∑ p ∈ W, ((4:ℝ)^(K+1)/(2:ℝ)^j)*weight j E p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨pr,hk,_⟩ := conditions p hp
        have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (eligible_marks (j:=j) pr hk)
        have hdenN := (Finset.mem_Ico.mp (sub hp)).1
        have hden : (2:ℝ)^j ≤ (p:ℝ)+1 := by exact_mod_cast (show 2^j ≤ p+1 by omega)
        dsimp only [weight]
        have x : (0:ℝ)<2^j := by positivity
        have y : (0:ℝ)<4^(marked j E p).card := by positivity
        have z : 0<(p:ℝ)+1 := by positivity
        rw [div_mul_div_comm,mul_one]
        apply (div_le_div_iff₀ z (mul_pos x y)).mpr
        linarith only [mul_le_mul hden hpow (le_of_lt y) (le_of_lt z)]
      _ = ((4:ℝ)^(K+1)/(2:ℝ)^j) * ∑ p ∈ W,weight j E p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun n _ _ => by dsimp [weight]; positivity)) coeff
  intro finite analytic H K D hD
  obtain ⟨C,hC,J,hJ⟩:=analytic H
  let F (j : ℕ) := ((4:ℝ)^(K+1)*C)*(j:ℝ)^(-(6/5:ℝ))
  have hsum : Summable F := (Real.summable_nat_rpow.mpr (by norm_num : -(6/5:ℝ) < -1)).mul_left _
  have hpos : (0:ℝ) < 1 / D := by positivity
  obtain ⟨T,hT⟩ := hsum.nat_tsum_vanishing (Iio_mem_nhds hpos)
  refine ⟨2^(max T J),?_⟩
  intro E hE hM W hW
  let S := W.image (Nat.log 2)
  have ge (j : ℕ) (hj : j∈S) : max T J ≤ j := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.le_log_of_pow_le (by decide) (hW p hp).2.1.le
  have summableTail := hT (S : Set ℕ) (fun j hj => (le_max_left T J).trans (ge j hj))
  rw [Finset.tsum_subtype'] at summableTail
  have rwgt : (∑p∈W,1/((p:ℝ)+1)) ≤ 1/(D:ℝ) := by
    calc
      _ = ∑ j∈S, ∑ p∈W with Nat.log 2 p = j, 1/((p:ℝ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
      _ ≤ ∑ j ∈ S, F j := by
        apply Finset.sum_le_sum
        intro j hj
        have b := layer (E:=E) (j:=j) (K:=K) (W:=W.filter (fun p=>Nat.log 2 p=j)) (by
          intro p hp
          obtain ⟨pw,pj⟩:=Finset.mem_filter.mp hp
          exact ⟨(hW p pw).1,(hW p pw).2.2,pj⟩)
        have hi := (finite j E).trans (hJ j ((le_max_right T J).trans (ge j hj)) E hE hM)
        have nn : 0 ≤ (4:ℝ)^(K+1)/(2:ℝ)^j := by positivity
        refine b.trans ((mul_le_mul_of_nonneg_left hi nn).trans_eq ?_)
        unfold F
        field_simp
      _ ≤ _ := le_of_lt summableTail
  let L : ℚ := ∑ p ∈ W, 1/((p:ℚ)+1)
  let R : ℚ := 1/(D:ℚ)
  have realBound : (L:ℝ) ≤ (R:ℝ) := by simpa [L,R,one_div] using rwgt
  change L ≤ R
  exact_mod_cast realBound


end CodeWhale44.ShiftedPrimeTransfer

/- Finite weighted inclusion-exclusion with an explicit next-term error. -/
namespace ShiftedPrimeBonferroni
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]

def coeff (S : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ q ∈ T, w q

def trunc (S : Finset α) (w : α → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), (-1:ℝ)^k * coeff S w k

omit [DecidableEq α] in
@[simp] theorem coeff_zero (S : Finset α) (w : α → ℝ) : coeff S w 0 = 1 := by
  simp [coeff,powersetCard_zero]

omit [DecidableEq α] in
@[simp] theorem coeff_empty_succ (w : α → ℝ) (k : ℕ) : coeff ∅ w (k+1)=0 := by
  simp [coeff,powersetCard_eq_empty.mpr (show (∅:Finset α).card < k+1 by simp)]

theorem coeff_succ_insert {a : α} {S : Finset α} (ha : a ∉ S) (w : α → ℝ) (k : ℕ) :
    coeff (insert a S) w (k+1) = coeff S w (k+1) + w a * coeff S w k := by
  classical
  unfold coeff
  rw [powersetCard_succ_insert ha, sum_union, Finset.mul_sum]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro T hT
      exact prod_insert (fun ht => ha ((mem_powersetCard.mp hT).1 ht))
    · intro T hT U hU eq
      have nt : a ∉ T := fun ht => ha ((mem_powersetCard.mp hT).1 ht)
      have nu : a ∉ U := fun hu => ha ((mem_powersetCard.mp hU).1 hu)
      simpa [nt,nu] using congrArg (fun V : Finset α => V.erase a) eq
  · apply disjoint_left.mpr
    intro T hT hin
    obtain ⟨U,_,rfl⟩:= mem_image.mp hin
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self ..))

omit [DecidableEq α] in
@[simp] theorem trunc_zero (S : Finset α) (w : α → ℝ) : trunc S w 0 = 1 := by
  simp [trunc]

omit [DecidableEq α] in
theorem trunc_succ (S : Finset α) (w : α → ℝ) (m : ℕ) :
    trunc S w (m+1) = trunc S w m + (-1:ℝ)^(m+1) * coeff S w (m+1) := by
  exact sum_range_succ _ _

omit [DecidableEq α] in
@[simp] theorem trunc_empty (w : α → ℝ) (m : ℕ) : trunc ∅ w m = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [trunc_succ, ih]

theorem trunc_insert {a : α} {S : Finset α} (ha : a ∉ S) (w : α → ℝ) (m : ℕ) :
    trunc (insert a S) w (m+1) = trunc S w (m+1) - w a * trunc S w m := by
  induction m with
  | zero => simp [trunc_succ,coeff_succ_insert ha]; ring
  | succ m ih =>
    rw [trunc_succ (insert a S), ih, coeff_succ_insert ha, trunc_succ S w (m+1),trunc_succ S w m]
    rw [pow_succ _ (m+1)]
    ring

theorem remainder_bound (S : Finset α) (w : α → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1) (m : ℕ) :
    let rem := (-1:ℝ)^m * (trunc S w m - ∏ q∈S, (1 - w q))
    0 ≤ rem ∧ rem ≤ coeff S w (m+1) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1 := fun q hq => hw q (mem_insert_of_mem hq)
    obtain ⟨a0,a1⟩ := hw a (mem_insert_self ..)
    cases m with
    | zero =>
      have bound:=ih hS 0
      simp only [pow_zero,one_mul,trunc_zero] at bound ⊢
      rw [prod_insert ha,coeff_succ_insert ha,coeff_zero,mul_one]
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr a1) bound.1, a0]
      · nlinarith only [mul_nonneg a0 bound.1, bound.2]
    | succ m =>
      obtain ⟨lo,hi⟩:=ih hS (m+1)
      obtain ⟨lo',hi'⟩:=ih hS m
      dsimp only
      rw [trunc_insert ha, prod_insert ha, coeff_succ_insert ha]
      have eq : (-1:ℝ)^(m+1) *
          (trunc S w (m+1) - w a * trunc S w m - (1-w a) * ∏q∈S,(1-w q)) =
          (-1:ℝ)^(m+1)*(trunc S w (m+1)-∏q∈S,(1-w q)) +
          w a*((-1:ℝ)^m*(trunc S w m-∏q∈S,(1-w q))) := by rw [pow_succ]; ring
      rw [eq]
      exact ⟨add_nonneg lo (mul_nonneg a0 lo'),add_le_add hi (mul_le_mul_of_nonneg_left hi' a0)⟩

/-- The next omitted elementary coefficient is bounded by a scalar exponential-series term. -/
theorem coeff_factorial (S : Finset α) (w : α → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q) (k : ℕ) :
    coeff S w k * (k.factorial : ℝ) ≤ (∑q ∈ S, w q)^k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp
  | @insert a S ha ih =>
    have hS : ∀ q ∈ S, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    have a0 := hw a (mem_insert_self ..)
    cases k with
    | zero => simp
    | succ k =>
      let s := ∑ q ∈ S, w q
      have hs : 0 ≤ s := sum_nonneg hS
      have prev := ih hS k
      have next := ih hS (k+1)
      change coeff S w k * (k.factorial:ℝ) ≤ s^k at prev
      change coeff S w (k+1) * ((k+1).factorial:ℝ) ≤ s^(k+1) at next
      have tangent := (Commute.all s (w a)).pow_add_mul_le_add_pow_of_sq_nonneg hs
        (sq_nonneg (w a)) (sq_nonneg (s+w a)) (by linarith) (k+1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at tangent
      rw [coeff_succ_insert ha, Finset.sum_insert ha]
      change _ ≤ (w a + s) ^ (k+1)
      calc
        _ = (coeff S w (k+1))*((k+1).factorial:ℝ) +
              (((k:ℝ)+1)*w a)*(coeff S w k*(k.factorial:ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring
        _ ≤ s^(k+1) + (((k:ℝ)+1)*w a)*s^k :=
          add_le_add next (mul_le_mul_of_nonneg_left prev (by positivity))
        _ ≤ _ := by nlinarith only [tangent,show (w a+s)^(k+1)=(s+w a)^(k+1) by rw [add_comm]]

/-- Comparison of two finite sieve expansions with per-degree discrepancy bounds. -/
theorem finite_sieve {β : Type*} (I : Finset β) (S : Finset α)
    (v : β → α → ℝ) (w : α → ℝ) (e : ℕ → ℝ) (m : ℕ)
    (hm : Even m)
    (hv : ∀ n ∈ I, ∀q∈S, 0 ≤ v n q ∧ v n q ≤ 1)
    (hw : ∀q∈S, 0 ≤ w q ∧ w q ≤ 1)
    (he : ∀ k ≤ m, |(∑n∈I, coeff S (v n) k) - (I.card:ℝ)*coeff S w k| ≤ e k) :
    (∑n∈I, ∏q∈S, (1 - v n q)) ≤
      (I.card:ℝ)*((∏q∈S, (1-w q)) + (∑q∈S,w q)^(m+1)/(m+1).factorial) +
      ∑ k∈range (m+1), e k := by
  classical
  have evenPow : (-1:ℝ)^m = 1 := hm.neg_one_pow
  have shifted (k : ℕ) (hk : k ∈ range (m+1)) :
      (-1:ℝ)^k * (∑n∈I, coeff S (v n) k) ≤
      (I.card:ℝ) * ((-1:ℝ)^k*coeff S w k) + e k := by
    have eq : |(-1:ℝ)^k| = 1 := by simp
    have del := he k (by simpa using Finset.mem_range.mp hk)
    have bound := le_abs_self ((-1:ℝ)^k*((∑n∈I, coeff S (v n) k) - (I.card:ℝ)*coeff S w k))
    rw [abs_mul,eq,one_mul] at bound
    linarith only [bound,del]
  have ind := (remainder_bound S w hw m).2
  simp only [evenPow,one_mul] at ind
  have cf := coeff_factorial S w (fun q hq=>(hw q hq).1) (m+1)
  have pos : 0 < ((m+1).factorial:ℝ) := by positivity
  have ef := (le_div_iff₀ pos).mpr cf
  have approx : trunc S w m ≤ (∏q∈S, (1-w q)) + (∑q∈S,w q)^(m+1)/(m+1).factorial := by
    linarith only [ind,ef]
  calc
    _ ≤ ∑n∈I, trunc S (v n) m := by
      apply sum_le_sum
      intro n hn
      have lo := (remainder_bound S (v n) (hv n hn) m).1
      simpa [evenPow] using lo
    _ = ∑ k∈range (m+1), (-1:ℝ)^k*(∑n∈I, coeff S (v n) k) := by
      unfold trunc
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ k∈range (m+1), ((I.card:ℝ)*((-1:ℝ)^k*coeff S w k)+e k) := sum_le_sum shifted
    _ = (I.card:ℝ)*trunc S w m + ∑ k∈range (m+1),e k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ ≤ _ := by gcongr

end
end ShiftedPrimeBonferroni

/- Discrepancy of finite intervals for periodic bounded weights, and exact CRT densities. -/
namespace ShiftedPrimeCRT
open Finset
noncomputable section

theorem cycle_sum {M : ℕ} [NeZero M] (A : ℕ) (f : ZMod M → ℝ) :
    ∑ i ∈ range M, f (((A+i:ℕ):ZMod M)) = ∑ r, f r := by
  classical
  let equiv : Fin M ≃ ZMod M :=
    {toFun := fun i => (i.val:ZMod M)
     invFun := fun r => ⟨r.val, r.val_lt⟩
     left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
     right_inv := ZMod.natCast_zmod_val}
  calc
    _ = ∑ i : Fin M, f ((A:ZMod M)+equiv i) := by
      change _ = ∑ i : Fin M, (fun n : ℕ => f ((A:ZMod M)+(n:ZMod M))) i.val
      simpa [Nat.cast_add] using
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => f ((A:ZMod M)+(n:ZMod M))) M).symm
    _ = ∑ r : ZMod M, f ((A:ZMod M)+r) := Equiv.sum_comp equiv (fun z => f ((A:ZMod M)+z))
    _ = _ := Equiv.sum_comp (Equiv.addLeft (A:ZMod M)) f

theorem complete_blocks {M : ℕ} [NeZero M] (A t : ℕ) (f : ZMod M → ℝ) :
    ∑ i ∈ range (t*M), f (((A+i:ℕ):ZMod M)) = t * ∑ r, f r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ,add_mul,one_mul]
    congr 1
    simpa [Nat.add_assoc] using cycle_sum (A+t*M) f

theorem periodic_discrepancy {M : ℕ} [NeZero M] (A L : ℕ) (f : ZMod M → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    |(∑ i ∈ range L, f (((A+i:ℕ):ZMod M))) -
      (L:ℝ) * ((∑r,f r)/(M:ℝ))| ≤ M := by
  classical
  let t := L/M
  let r := L%M
  have mp : 0<M := NeZero.pos M
  have divId : t*M+r=L := by simpa [t,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div L M
  have rle : r ≤ M := (Nat.mod_lt L mp).le
  let F := ∑ x,f x
  have F0 : 0≤F := sum_nonneg (fun q _ => (hf q).1)
  have FM : F≤M := by
    calc
      _ ≤ ∑ _ : ZMod M, (1:ℝ) := sum_le_sum (fun q _ => (hf q).2)
      _ = _ := by simp [ZMod.card M]
  let Q := ∑ i∈range r, f (((A+(t*M+i):ℕ):ZMod M))
  have Q0 : 0 ≤ Q := sum_nonneg (fun i _ => (hf _).1)
  have Qr : Q ≤ r := by
    calc
      _ ≤ ∑ _ ∈ range r,(1:ℝ) := sum_le_sum (fun i _ => (hf _).2)
      _ = _ := by simp
  have eqBlock : (∑ i∈range L, f (((A+i:ℕ):ZMod M))) = t*F+Q := by
    rw [←divId,sum_range_add,complete_blocks]
  change |(∑i∈range L,_) - (L:ℝ)*(F/(M:ℝ))|≤M
  rw [eqBlock]
  have mpR : 0<(M:ℝ) := by exact_mod_cast mp
  have mu0 : 0 ≤ F/(M:ℝ) := by positivity
  have mu1 : F/(M:ℝ) ≤ 1 := (div_le_one mpR).mpr FM
  have Lcalc : (L:ℝ) = t*M+r := by exact_mod_cast divId.symm
  have period : (M:ℝ)*(F/(M:ℝ))=F := by field_simp
  have eq : (t:ℝ)*F+Q-L*(F/(M:ℝ))=Q-r*(F/(M:ℝ)) := by
    rw [Lcalc,add_mul,mul_assoc,period];ring
  rw [eq,abs_le]
  have rR : (r:ℝ) ≤ M := by exact_mod_cast rle
  have r0 : (0:ℝ) ≤ r := by positivity
  have h0 := mul_nonneg r0 mu0
  have h1 := mul_le_mul_of_nonneg_left mu1 r0
  constructor <;> linarith only [rR,Q0,Qr,h0,h1]

/-- Products of bounded local weights in coprime moduli have the product of their densities. -/
theorem joint_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    [∀ i, NeZero (d i)] [NeZero (∏i,d i)] (cop : Pairwise (fun i j => Nat.Coprime (d i) (d j)))
    (g : ∀ i, ZMod (d i) → ℝ) (hg : ∀ i r, 0 ≤ g i r ∧ g i r ≤ 1) (A L : ℕ) :
    |(∑ n∈range L, ∏ i, g i (((A+n:ℕ):ZMod (d i)))) -
      (L:ℝ) * (∏ i, (∑ r, g i r) / (d i:ℝ))| ≤ (∏ i,d i:ℕ) := by
  classical
  let e := ZMod.prodEquivPi d cop
  let f (z : ZMod (∏i,d i)) := ∏i, g i ((e z) i)
  have hf (z : ZMod (∏i,d i)) : 0≤f z ∧ f z≤1 := by
    refine ⟨prod_nonneg (fun i _ => (hg _ _).1),?_⟩
    exact (prod_le_prod (fun i _ => (hg i _).1) (fun i _ => (hg i _).2)).trans_eq (by simp)
  have hnat (n : ℕ) : f (n:ZMod (∏i,d i)) = ∏ i, g i (n:ZMod (d i)) := by
    simp only [f,e,ZMod.prodEquivPi_apply,map_natCast]
  have hsum : (∑ z, f z) = ∏ i, ∑ r, g i r := by
    calc
      _ = ∑ z : (∀ i, ZMod (d i)), ∏i, g i (z i) :=
        Equiv.sum_comp e.toEquiv (fun z => ∏i, g i (z i))
      _ = _ := (Fintype.prod_sum g).symm
  have h := periodic_discrepancy A L f hf
  simpa only [hnat,hsum,Finset.prod_div_distrib,Nat.cast_prod] using h

end
end ShiftedPrimeCRT

/- Counts the two marked local residue families of the shifted-prime sieve. -/
namespace ShiftedPrimeResidue
open Finset
def residues (q : ℕ) : Finset ℕ :=
  (range q).image (q * ·) ∪ (Ico 1 q).image (fun k => q*k-1)

theorem mem_residues {q n : ℕ} (hq : 1<q) (hn : n<q^2) :
    n∈residues q ↔ q ∣ n ∨ (q ∣ n+1 ∧ ¬ q^2 ∣ n+1) := by
  have qp : 0<q := by omega
  have q2 : 0<q^2 := pow_pos qp _
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨k,_,rfl⟩:=mem_image.mp h
      exact Or.inl ⟨k,rfl⟩
    · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
      obtain ⟨k1,kq⟩:=mem_Ico.mp hk
      have qk:=Nat.mul_pos qp (show 0<k by omega)
      have eq : q*k-1+1=q*k := by omega
      rw [eq]
      refine Or.inr ⟨⟨k,rfl⟩,fun hd => ?_⟩
      have lower:=Nat.le_of_dvd qk hd
      have upper : q*k<q^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left kq qp
      omega
  · rintro (⟨k,rfl⟩|⟨⟨k,hk⟩,nh⟩)
    · apply mem_union_left
      apply mem_image.mpr
      refine ⟨k,mem_range.mpr ?_,rfl⟩
      rw [pow_two] at hn
      exact Nat.lt_of_mul_lt_mul_left hn
    · have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk
      have n1 : n+1<q^2 := by
        have ne : n+1≠q^2 := fun he=>nh (he ▸ dvd_rfl)
        omega
      have lt : q*k<q*q := by simpa [pow_two,←hk] using n1
      have kq := Nat.lt_of_mul_lt_mul_left lt
      apply mem_union_right
      exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨kpos,kq⟩,by omega⟩

theorem residue_card {q : ℕ} (hq : 1<q) : (residues q).card=2*q-1 := by
  have qp : 0<q := by omega
  let A := (range q).image (q*·)
  let B := (Ico 1 q).image (fun k=>q*k-1)
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨i,_,hi⟩:=mem_image.mp hn
    obtain ⟨k,hk,he⟩:=mem_image.mp hn'
    have kpos := (mem_Ico.mp hk).1
    have qk:=Nat.mul_pos qp (show 0<k by omega)
    have dn : q∣n := ⟨i,hi.symm⟩
    have dn' : q∣n+1 := ⟨k,by omega⟩
    have one : q ∣ 1 := (Nat.dvd_add_iff_right dn).mpr dn'
    exact (by have:=Nat.dvd_one.mp one; omega)
  have ac : A.card=q := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left qp h)]
    simp
  have bc : B.card=q-1 := by
    rw [Finset.card_image_iff.mpr]
    · simp
    · intro k hk i hi eq
      have kpos := (mem_Ico.mp hk).1
      have ipos := (mem_Ico.mp hi).1
      have hk' := Nat.mul_pos qp (show 0<k by omega)
      have hi' := Nat.mul_pos qp (show 0 < i by omega)
      change q*k-1=q*i-1 at eq
      apply Nat.eq_of_mul_eq_mul_left qp
      omega
  change (A∪B).card=2*q-1
  rw [card_union_of_disjoint d,ac,bc];omega

theorem mod_mark {q : ℕ} (hq : 1<q) (n : ℕ) :
    n%(q^2)∈residues q ↔ q∣n ∨ (q∣n+1 ∧ ¬q^2∣n+1) := by
  have p2 : 0<q^2 := by positivity
  have d : q ∣ q^2 := by exact dvd_pow_self _ (by decide)
  have eq := Nat.mod_modEq n (q^2)
  rw [mem_residues hq (Nat.mod_lt _ p2),eq.dvd_iff d,(eq.add_right 1).dvd_iff d,
      (eq.add_right 1).dvd_iff (dvd_refl _)]

theorem prime_mark {q : ℕ} (hp : q.Prime) (neq : q≠2) (n : ℕ) :
    n%(q^2)∈residues q ↔ q ∣ n ∨
      q ∈ ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1) := by
  rw [mod_mark hp.one_lt]
  have n1 : n+1≠0 := by omega
  have p1:=hp.pow_dvd_iff_le_factorization (k:=1) n1
  have p2:=hp.pow_dvd_iff_le_factorization (k:=2) n1
  rw [pow_one] at p1
  apply or_congr_right
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨hd,nh⟩
    exact ⟨⟨neq,hp.mem_primeFactors hd n1⟩,by have:=p1.mp hd; have:=mt p2.mpr nh;omega⟩
  · rintro ⟨_,eq⟩
    exact ⟨p1.mpr (by omega),fun hd=>by have:=p2.mp hd;omega⟩

end ShiftedPrimeResidue

/- The CRT mean of the concrete shifted-prime mark is 3/4 times (2/q - 1/q²). -/
namespace ShiftedPrimeLocal
open Finset ShiftedPrimeCRT ShiftedPrimeResidue
noncomputable section
def localWeight (q : ℕ) (r : ZMod (q^2)) : ℝ :=
  if r.val ∈ residues q then 3/4 else 0

def mean (q : ℕ) : ℝ := (3/4)*(2/q-1/(q:ℝ)^2)

theorem residue_subset (q : ℕ) (hq : 1<q) : residues q ⊆ range (q^2) := by
  intro n hn
  have qp : 0<q := by omega
  rcases mem_union.mp hn with h|h
  · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
    exact mem_range.mpr (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) qp)
  · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
    have lt:= Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp hk).2 qp
    apply mem_range.mpr
    rw [pow_two];omega

theorem local_mean {q : ℕ} [NeZero (q^2)] (hq : 1<q) :
    (∑r : ZMod (q^2),localWeight q r)/((q^2:ℕ):ℝ)=mean q := by
  have qpos : 0<q := by omega
  have fsum := (cycle_sum (M:=q^2) 0 (localWeight q)).symm
  simp only [Nat.zero_add] at fsum
  have point (n : ℕ) (hn : n∈range (q^2)) :
      localWeight q (n:ZMod (q^2)) = if n∈residues q then (3/4:ℝ) else 0 := by
    simp [localWeight,ZMod.val_natCast_of_lt (mem_range.mp hn)]
  rw [fsum,Finset.sum_congr rfl point,←Finset.sum_filter]
  have eq : (range (q^2)).filter (fun x=>x∈residues q)=residues q := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨residue_subset q hq h,h⟩⟩
  rw [eq,Finset.sum_const,residue_card hq]
  have nn : 1 ≤ 2*q := by omega
  have nz : (q:ℝ) ≠ 0 := by positivity
  rw [nsmul_eq_mul,Nat.cast_sub nn]
  push_cast
  unfold mean
  field_simp

theorem nat_weight {q n : ℕ} (hp : q.Prime) (hq : q≠2) :
    localWeight q (n:ZMod (q^2)) =
      if q ∣ n ∨ q ∈ ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
      then (3/4:ℝ) else 0 := by
  simp only [localWeight,ZMod.val_natCast,prime_mark hp hq]

theorem product_discrepancy (T : Finset ℕ) (hT : ∀q∈T,q.Prime ∧ q≠2) (A L : ℕ) :
    |(∑n∈range L,∏q∈T,localWeight q (((A+n:ℕ):ZMod (q^2)))) -
      (L:ℝ)*(∏q∈T,mean q)| ≤ (∏ q∈T,q^2:ℕ) := by
  classical
  let d (i : T) := (i.val)^2
  have dp (i : T) : 0 < d i := pow_pos (hT _ i.property).1.pos _
  let inst : ∀i,NeZero (d i) := fun i => ⟨(dp i).ne'⟩
  let instProd : NeZero (∏i,d i) := ⟨(prod_pos (fun i _=>dp i)).ne'⟩
  have cop : Pairwise (fun i j=>Nat.Coprime (d i) (d j)) := by
    intro i j hn
    exact (((Nat.coprime_primes (hT _ i.property).1 (hT _ j.property).1).mpr
      (fun eq=> hn (Subtype.ext eq))).pow_left 2).pow_right 2
  have j := joint_discrepancy d cop (fun i=>localWeight i.val)
    (fun i r=>by dsimp [localWeight];split <;> norm_num) A L
  have eq (i : T) : (∑r : ZMod (d i), localWeight i.val r)/(d i:ℝ) = mean i.val :=
    local_mean (hT _ i.property).1.one_lt
  have wp (n : ℕ) : (∏ i : T, localWeight i.val (((A+n:ℕ):ZMod (d i)))) =
      ∏ q∈T,localWeight q (((A+n:ℕ):ZMod (q^2))) :=
    Finset.prod_coe_sort T (fun q => localWeight q (((A+n:ℕ):ZMod (q^2))))
  have period : (∏ i : T, d i)=∏q∈T,q^2 := Finset.prod_coe_sort T (fun q => q^2)
  simpa only [eq,wp,period,Finset.prod_coe_sort] using j

end
end ShiftedPrimeLocal

/- Finite weighted sieve for shifted primes, with an explicit total discrepancy. -/
namespace ShiftedPrimeEstimate
open Finset ShiftedPrimeBonferroni ShiftedPrimeLocal
noncomputable section

theorem bounded_mean {q : ℕ} (hq : 1<q) : 0 ≤ mean q ∧ mean q ≤ 1 := by
  have hr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have p : 0<(q:ℝ) := by linarith
  have h2 : 0<(q:ℝ)^2 := sq_pos_of_pos p
  have hdiv : 1/(q:ℝ)^2 ≤ 2/q := (div_le_div_iff₀ h2 p).mpr (by nlinarith only [hr, sq_nonneg ((q:ℝ)-1)])
  have hle : (2:ℝ)/q ≤ 1 := (div_le_one p).mpr hr
  have hn : (0:ℝ) ≤ 1/(q:ℝ)^2 := by positivity
  unfold mean
  constructor <;> linarith only [hdiv,hle,hn]

theorem degree_discrepancy {y : ℕ} (S : Finset ℕ) (hS : ∀q∈S, q.Prime ∧ q≠2 ∧ q≤y)
    (A L k : ℕ) :
    |(∑n∈range L, coeff S (fun q=>localWeight q (((A+n:ℕ):ZMod (q^2)))) k) -
      (L:ℝ)*coeff S mean k| ≤ (y:ℝ)^(3*k) := by
  classical
  have cardS : S.card ≤ y := by
    have sub : S⊆Icc 1 y := fun q hq=> mem_Icc.mpr ⟨(hS q hq).1.one_le,(hS q hq).2.2⟩
    simpa using card_le_card sub
  have cc : (S.powersetCard k).card ≤ y^k := by
    rw [card_powersetCard]
    calc
      _ ≤ k.factorial * S.card.choose k := Nat.le_mul_of_pos_left _ k.factorial_pos
      _ = S.card.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose ..).symm
      _ ≤ S.card^k := S.card.descFactorial_le_pow k
      _ ≤ y^k := Nat.pow_le_pow_left cardS _
  let delta (T : Finset ℕ) :=
    (∑n∈range L,∏q∈T, localWeight q (((A+n:ℕ):ZMod (q^2)))) - (L:ℝ)*∏q∈T,mean q
  have each (T : Finset ℕ) (hT : T∈S.powersetCard k) : |delta T|≤(y:ℝ)^(2*k) := by
    obtain ⟨sub,card⟩:=mem_powersetCard.mp hT
    have per := product_discrepancy T (fun q hq=>⟨(hS q (sub hq)).1,(hS q (sub hq)).2.1⟩) A L
    have cap : (∏q∈T,q^2) ≤ (y^2)^T.card :=
      prod_le_pow_card T (fun q=>q^2) (y^2) (fun q hq => Nat.pow_le_pow_left (hS q (sub hq)).2.2 _)
    rw [card,←pow_mul] at cap
    exact per.trans (by exact_mod_cast cap)
  calc
    _ = |∑T∈S.powersetCard k,delta T| := by
      unfold coeff delta
      rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_sub_distrib]
    _ ≤ ∑T∈S.powersetCard k,|delta T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑_∈S.powersetCard k,(y:ℝ)^(2*k) := sum_le_sum each
    _ ≤ (y:ℝ)^k * y^(2*k) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (by positivity)
    _ = _ := by rw [←pow_add]; congr 1;omega

theorem estimate {y : ℕ} (hy : 1≤y) (S : Finset ℕ) (hS : ∀q∈S, q.Prime ∧ q≠2 ∧ q≤y)
    (A L m : ℕ) (hm : Even m) :
    let marks (n : ℕ) := S.filter (fun q=>q ∣ n ∨
      q ∈ ((n+1).primeFactors.erase 2).filter (fun q=>(n+1).factorization q=1))
    (∑n∈Ico A (A+L), 1 / (4:ℝ)^(marks n).card) ≤
      (L:ℝ)*((∏q∈S,(1-mean q))+(∑q∈S,mean q)^(m+1)/(m+1).factorial) +
      (m+1:ℕ)*(y:ℝ)^(3*m) := by
  classical
  intro marks
  let v (n q : ℕ) := localWeight q (((A+n:ℕ):ZMod (q^2)))
  have vv (n q : ℕ) : 0 ≤ v n q ∧ v n q ≤ 1 := by dsimp [v,localWeight]; split <;> norm_num
  have yd : (1:ℝ)≤y := by exact_mod_cast hy
  have errors (k : ℕ) (hk : k ≤ m) :
      |(∑n∈range L, coeff S (v n) k) - ((range L).card:ℝ)*coeff S mean k| ≤ (y:ℝ)^(3*m) := by
    have bd := (degree_discrepancy S hS A L k).trans
      (pow_le_pow_right₀ yd (show 3*k ≤ 3*m by omega))
    simpa only [v,card_range] using bd
  have h := finite_sieve (range L) S v mean (fun _=>(y:ℝ)^(3*m)) m hm
    (fun n _ q _=>vv n q) (fun q hq=>bounded_mean (hS q hq).1.one_lt)
    errors
  have eq (n : ℕ) : (∏q∈S,(1-v n q))=1/(4:ℝ)^(marks (A+n)).card := by
    let P (q : ℕ) := q ∣ A+n ∨
      q ∈ ((A+n+1).primeFactors.erase 2).filter (fun q=>(A+n+1).factorization q=1)
    have localEq (q : ℕ) (hq : q∈S) : 1-v n q =
        if P q then (4:ℝ)⁻¹ else 1 := by
      dsimp only [v,P]
      rw [nat_weight (hS q hq).1 (hS q hq).2.1]
      split <;> norm_num
    rw [prod_congr rfl localEq,←Finset.prod_filter]
    simp [marks,P,one_div]
  simp only [eq,card_range,sum_const,nsmul_eq_mul] at h
  simpa [Finset.sum_Ico_eq_sum_range,Nat.add_comm] using h

end
end ShiftedPrimeEstimate

/- First obligation of the shifted-prime sieve transfer. -/
theorem CodeWhale44.ShiftedPrimeTransfer.finiteEstimate :
    CodeWhale44.ShiftedPrimeTransfer.H1 := by
  classical
  intro j E
  let y : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let S := (((y+1).primesBelow.erase 2) \ E)
  let m := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  have hy : 1≤y := by
    apply (Nat.one_le_floor_iff _).mpr
    apply Real.one_le_exp
    positivity
  have hs (q : ℕ) (hq : q∈S) : q.Prime ∧ q≠2 ∧ q≤y := by
    obtain ⟨ne,h⟩:=Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primesBelow h,ne,Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow h)⟩
  have hm : Even m := ⟨_,two_mul _⟩
  have est := ShiftedPrimeEstimate.estimate hy S hs (2^j) (2^j) m hm
  dsimp only at est
  have bounds : (2:ℕ)^j+2^j=2^(j+1) := by rw [Nat.pow_succ,Nat.mul_two]
  rw [bounds] at est
  simp only [Nat.cast_pow,Nat.cast_ofNat] at est
  exact est

/- Euler's finite product bounds the harmonic sum without using a prime number theorem. -/
namespace ShiftedPrimeMertens
open Finset
noncomputable section

theorem harmonic_euler (y : ℕ) :
    (harmonic y:ℝ) ≤ ∏ q ∈ (y+1).primesBelow, (1-(q:ℝ)⁻¹)⁻¹ := by
  classical
  let f (n : ℕ) : ℝ := (n:ℝ)⁻¹
  let P := (y+1).primesBelow
  have one : f 1 = 1 := by simp [f]
  have mul {m n : ℕ} (_ : m.Coprime n) : f (m*n) = f m * f n := by simp [f,mul_comm]
  have geom {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hlt : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ hp1
    have hge : 0≤(p:ℝ)⁻¹ := by positivity
    simpa [f,inv_pow,Real.norm_eq_abs,abs_of_nonneg, hge] using
      summable_geometric_of_lt_one hge hlt
  obtain ⟨_,total⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum one
    (fun h=>mul h) (fun h=>geom h) P
  let t := (Icc 1 y).attach.map ⟨fun (n : ↥(Icc 1 y)) => (⟨n.val,by
    apply Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
    refine ⟨by have:=(mem_Icc.mp n.property).1;omega,?_⟩
    intro p hp
    have hle := (Nat.le_of_dvd (mem_Icc.mp n.property).1 (Nat.dvd_of_mem_primeFactors hp)).trans
      (mem_Icc.mp n.property).2
    exact Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hp⟩⟩ : Nat.factoredNumbers P),
    fun a b h=>Subtype.ext (congrArg (fun z : Nat.factoredNumbers P => z.val) h)⟩
  have bound := total.summable.sum_le_tsum t (fun i _=>show 0≤(i.val:ℝ)⁻¹ by positivity)
  change (∑n∈t,f n.val) ≤ _ at bound
  rw [total.tsum_eq] at bound
  have hleft : (∑n∈t, f n.val)=(harmonic y:ℝ) := by
    simp [t,f,harmonic_eq_sum_Icc]
    exact Finset.sum_attach (Icc 1 y) (fun n : ℕ => (n:ℝ)⁻¹)
  have hfilter : P.filter Nat.Prime=P := filter_true_of_mem (fun _ h=>Nat.prime_of_mem_primesBelow h)
  simp only [hleft,hfilter] at bound
  refine bound.trans_eq (prod_congr rfl (fun p hp=>?_))
  have prime := Nat.prime_of_mem_primesBelow hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have hlt := inv_lt_one_of_one_lt₀ hp1
  have hge : 0≤(p:ℝ)⁻¹ := by positivity
  simpa [f,inv_pow] using tsum_geometric_of_lt_one hge hlt

theorem prime_reciprocal_lower : ∃ B : ℝ, ∀ y : ℕ, 2 ≤ y →
    Real.log (Real.log (y+1:ℕ)) ≤ (∑p∈(y+1).primesBelow,(p:ℝ)⁻¹) + B := by
  let f (n : ℕ) := ((n:ℝ)^2)⁻¹
  have summ : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨2*∑' n, f n,?_⟩
  intro y hy
  let P := (y+1).primesBelow
  have hp (p : ℕ) (h : p∈P) : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow h).two_le
  have hsmall (p : ℕ) (h : p∈P) : (p:ℝ)⁻¹ ≤ 1/2 :=
    by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (hp p h)
  have factorPos (p : ℕ) (h : p∈P) : 0 < (1-(p:ℝ)⁻¹)⁻¹ := by
    apply inv_pos.mpr; linarith only [hsmall p h]
  have localBound (p : ℕ) (h : p∈P) :
      Real.log (1-(p:ℝ)⁻¹)⁻¹ ≤ (p:ℝ)⁻¹ + 2*f p := by
    let t := (p:ℝ)⁻¹
    have small : t ≤ 1/2 := hsmall p h
    have tpos : 0≤t := by dsimp [t];positivity
    have zpos : 0<1-t := by linarith only [small]
    have loc := Real.log_le_sub_one_of_pos (inv_pos.mpr zpos)
    have sq : f p=t^2 := by simp [f,t,inv_pow]
    rw [sq]
    change Real.log (1-t)⁻¹ ≤ t+2*t^2
    refine loc.trans ?_
    rw [sub_le_iff_le_add,←one_div,div_le_iff₀ zpos]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]
  have y1 : (1:ℝ)<(y+1:ℕ) := by exact_mod_cast (show 1<y+1 by omega)
  have lelog := Real.log_le_log (Real.log_pos y1) ((log_add_one_le_harmonic y).trans (harmonic_euler y))
  change _ ≤ Real.log (∏p∈P,(1-(p:ℝ)⁻¹)⁻¹) at lelog
  rw [Real.log_prod (fun p h => (factorPos p h).ne')] at lelog
  have cmp := sum_le_sum localBound
  rw [sum_add_distrib,←mul_sum] at cmp
  have total := summ.sum_le_tsum P (fun n _=>show 0≤((n:ℝ)^2)⁻¹ by positivity)
  exact (lelog.trans cmp).trans (by linarith only [total])

end
end ShiftedPrimeMertens

/- Quantitative independent Euler-product estimate for all exceptional prime sets. -/
namespace ShiftedPrimeProduct
open Finset ShiftedPrimeMertens ShiftedPrimeLocal
noncomputable section

theorem uniform_product : ∃ B : ℝ, ∀ H : ℝ, ∀ y : ℕ, 2 ≤ y → ∀ E : Finset ℕ,
    (∑ q∈E,(q:ℝ)⁻¹) ≤ H →
    let S := ((y+1).primesBelow.erase 2)\E
    (∏q∈S,(1-mean q)) ≤ Real.exp (B + (3/2)*H) * (Real.log (y+1:ℕ))^(-(3/2:ℝ)) := by
  classical
  let t (q : ℕ) := (q:ℝ)⁻¹
  let f (q : ℕ) := ((q:ℝ)^2)⁻¹
  have summ : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  obtain ⟨C,lower⟩ := prime_reciprocal_lower
  refine ⟨(3/2)*(C+1/2)+(3/4)*∑' n,f n,?_⟩
  intro H y hy E he S
  let P := (y+1).primesBelow
  have sub : S ⊆ P := fun _ h => (mem_erase.mp (mem_sdiff.mp h).1).2
  have rem : P\S ⊆ insert 2 E := by
    intro p hp
    by_cases h2 : p=2
    · simp [h2]
    by_cases inE : p∈E
    · exact mem_insert_of_mem inE
    exact False.elim ((mem_sdiff.mp hp).2 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2,(mem_sdiff.mp hp).1⟩,inE⟩))
  have exc : (∑q∈insert 2 E,t q) ≤ H+1/2 := by
    by_cases h : 2∈E
    · rw [insert_eq_of_mem h];change (∑q∈E,(q:ℝ)⁻¹)≤_; linarith only [he]
    · rw [sum_insert h];change (2:ℝ)⁻¹+(∑q∈E,(q:ℝ)⁻¹)≤_;linarith only [he]
  have d := (sum_le_sum_of_subset_of_nonneg rem (fun q _ _ => show 0 ≤ t q by dsimp [t]; positivity)).trans exc
  have split := sum_sdiff sub (f:=t)
  have low := lower y hy
  change Real.log (Real.log (y+1:ℕ)) ≤ (∑p∈P,t p)+C at low
  have squares := summ.sum_le_tsum S (fun n _ => show 0 ≤ f n by dsimp [f];positivity)
  have mass : (∑q∈S,mean q)=(3/2)*(∑q∈S,t q)-(3/4)*(∑q∈S,f q) := by
    simp only [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    dsimp [mean,t,f]
    ring
  have bounded : -(∑q∈S,mean q) ≤
      ((3/2)*(C+1/2)+(3/4)*∑' n,f n)+(3/2)*H + Real.log (Real.log (y+1:ℕ))*(-(3/2)) := by
    linarith only [low,d,split,mass,squares]
  have y1 : (1:ℝ)<(y+1:ℕ) := by exact_mod_cast (show 1<y+1 by omega)
  calc
    _ ≤ ∏q∈S, Real.exp (-mean q) := by
      apply prod_le_prod
      · intro q hq
        have prime := Nat.prime_of_mem_primesBelow (sub hq)
        exact sub_nonneg.mpr (ShiftedPrimeEstimate.bounded_mean prime.one_lt).2
      · intro q _
        linarith only [Real.add_one_le_exp (-mean q)]
    _ = Real.exp (-(∑q∈S,mean q)) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := (Real.exp_le_exp.mpr bounded).trans_eq (by
      rw [Real.exp_add,Real.rpow_def_of_pos (Real.log_pos y1)])

end
end ShiftedPrimeProduct

/- The cutoff scale and conversion of the Euler product to a dyadic power. -/
namespace ShiftedPrimeScale
open Finset ShiftedPrimeLocal ShiftedPrimeProduct
noncomputable section

def y (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
def m (j : ℕ) : ℕ := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
def P (j : ℕ) (E : Finset ℕ) : Finset ℕ := (((y j+1).primesBelow.erase 2)\E)
def exponent (j : ℕ) : ℝ := ((j:ℝ)*Real.log 2)^(4/5:ℝ)

theorem cutoff_bounds {j : ℕ} (hj : 2 ≤ j) :
    2 ≤ y j ∧ y j ≤ 2^j ∧ exponent j ≤ Real.log (y j+1:ℕ) := by
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have l2 : 1/2 ≤ Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢;linarith
  have base : 1 ≤ (j:ℝ)*Real.log 2 := by nlinarith only [l2,j2,mul_nonneg (sub_nonneg.mpr j2) (sub_nonneg.mpr l2)]
  have ex1 : 1 ≤ exponent j := Real.one_le_rpow base (by norm_num)
  have exbase : exponent j ≤ (j:ℝ)*Real.log 2 := by
    simpa [exponent] using Real.rpow_le_rpow_of_exponent_le base (by norm_num : (4/5:ℝ) ≤ 1)
  have ea : (2:ℝ) ≤ Real.exp (exponent j) := by linarith only [Real.add_one_le_exp (exponent j),ex1]
  have eb : Real.exp (exponent j) ≤ (2:ℝ)^j := by
    calc
      _ ≤ Real.exp ((j:ℝ)*Real.log 2) := Real.exp_le_exp.mpr exbase
      _ = _ := by rw [←Real.log_pow,Real.exp_log (by positivity)]
  have ec : Real.exp (exponent j) < (y j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨(Nat.le_floor_iff' (by decide)).mpr (by exact_mod_cast ea),?_,?_⟩
  · apply Nat.floor_le_of_le
    exact_mod_cast eb
  · have := Real.log_le_log (Real.exp_pos _) ec.le
    simpa only [Real.log_exp,Nat.cast_add,Nat.cast_one] using this

theorem dyadic_product : ∀ H : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ 2, ∀ E : Finset ℕ,
    (∑q∈E,(q:ℝ)⁻¹) ≤ H →
    (∏q∈P j E,(1-mean q)) ≤ C * (j:ℝ)^(-(6/5:ℝ)) := by
  obtain ⟨B,hB⟩:=uniform_product
  intro H
  let l := Real.log 2
  have lp : 0<l := Real.log_pos (by norm_num)
  refine ⟨Real.exp (B+(3/2)*H) * l^(-(6/5:ℝ)),by positivity,?_⟩
  intro j hj E he
  obtain ⟨y2,_,logy⟩:=cutoff_bounds hj
  have jp : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have ex : 0<exponent j := Real.rpow_pos_of_pos (mul_pos jp lp) _
  have powBound := Real.rpow_le_rpow_of_nonpos ex logy (by norm_num : -(3/2:ℝ)≤0)
  have ep : (exponent j)^(-(3/2:ℝ))=l^(-(6/5:ℝ))*(j:ℝ)^(-(6/5:ℝ)) := by
    rw [exponent,←Real.rpow_mul (mul_pos jp lp).le]
    norm_num
    rw [Real.mul_rpow jp.le lp.le,mul_comm]
  have prodBound := hB H (y j) y2 E he
  exact prodBound.trans ((mul_le_mul_of_nonneg_left powBound (Real.exp_pos _).le).trans_eq (by rw [ep,mul_assoc]))

end
end ShiftedPrimeScale

/- A numerical upper bound of harmonic order for the mass of dyadic primes. -/
namespace ShiftedPrimeUpper
open Finset Filter
noncomputable section

def mass (k : ℕ) := ∑ p ∈ Nat.primesLE (2^k), (p:ℝ)⁻¹

theorem mass_mono : Monotone mass := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (Nat.pow_le_pow_right (by decide) hab),pr⟩
  · intros;positivity

theorem mass_increment : ∃ K : ℕ, ∀ k ≥ K,
    mass (k+1) ≤ mass k + 16 / ((k:ℝ)+1) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ)<2)
  refine ⟨K,?_⟩
  intro k hk
  have kp : 0 < (k:ℝ)+1 := by positivity
  have two : 0<(2:ℝ)^k := by positivity
  have log2pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have xle : X ≤ ((2^(k+1):ℕ):ℝ) := by
    push_cast
    exact hK.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have b := hX _ xle
  rw [Nat.floor_natCast] at b
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at b
  let A := Nat.primesLE (2^k)
  let B := Nat.primesLE (2^(k+1))
  have inc : A ⊆ B := by
    intro p hp
    obtain ⟨lo,pr⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨lo.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),pr⟩
  have weight (p : ℕ) (hp : p∈B\A) : (p:ℝ)⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
    obtain ⟨inn,out⟩:=mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesLE inn
    have lt : 2^k<p := by
      by_contra! le;exact out (Nat.mem_primesLE.mpr ⟨le,pr⟩)
    apply inv_anti₀ two
    exact_mod_cast lt.le
  have sm : (∑p∈B\A,(p:ℝ)⁻¹) ≤ (Nat.primeCounting (2^(k+1)):ℝ)/(2:ℝ)^k := by
    calc
      _ ≤ ∑_∈B\A, ((2:ℝ)^k)⁻¹ := sum_le_sum weight
      _ = ((B\A).card:ℝ)*((2:ℝ)^k)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (B.card:ℝ)*((2:ℝ)^k)⁻¹ := by
        have nc : (B\A).card ≤ B.card := card_le_card sdiff_subset
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast nc) (by positivity)
      _ = _ := by simp [B,Nat.primesLE_card_eq_primeCounting,div_eq_mul_inv]
  have split := sum_sdiff inc (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  change (∑p∈B\A,(p:ℝ)⁻¹)+mass k=mass (k+1) at split
  have log2low : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have log4high : Real.log 4≤3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have c : 2*(Real.log 4+1)/Real.log 2 ≤ 16 := (div_le_iff₀ log2pos).mpr (by linarith)
  have mm : (Nat.primeCounting (2^(k+1)):ℝ)/(2:ℝ)^k ≤ 16 / ((k:ℝ)+1) := by
    calc
      _ ≤ ((Real.log 4 + 1)*2^(k+1)/(((k:ℝ)+1)*Real.log 2)) / (2:ℝ)^k :=
        div_le_div_of_nonneg_right b two.le
      _ = (2*(Real.log 4+1)/Real.log 2)/((k:ℝ)+1) := by rw [pow_succ];field_simp
      _ ≤ _ := div_le_div_of_nonneg_right c kp.le
  linarith only [split,sm,mm]

theorem dyadic_harmonic_upper : ∃ C : ℝ, ∀ k : ℕ,
    mass k ≤ C + 16*Real.log (k+2:ℕ) := by
  obtain ⟨K,hK⟩ := mass_increment
  have nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg (fun x _=>by positivity)
  have step (n : ℕ) (hn : K ≤ n) : mass n ≤ mass K + 16*(harmonic n:ℝ) := by
    induction n,hn using Nat.le_induction with
    | base =>
      have nn := nonneg K
      linarith
    | succ n hn ih =>
      have inc := hK n hn
      rw [div_eq_mul_inv] at inc
      rw [harmonic_succ]
      push_cast
      linarith only [inc,ih]
  have all (n : ℕ) : mass n ≤ mass K + 16*(harmonic n:ℝ) := by
    by_cases hn : K ≤ n
    · exact step n hn
    have mono := mass_mono (show n ≤ K by omega)
    have nn := nonneg n
    linarith
  refine ⟨mass K+16,fun k=>?_⟩
  have inc := mass_mono (show k ≤ k+2 by omega)
  have hh := harmonic_le_one_add_log (k+2)
  linarith only [inc,all (k+2),hh]

end
end ShiftedPrimeUpper

/- The first omitted symmetric term is uniformly small at the chosen truncation degree. -/
namespace ShiftedPrimeFactorial
open Finset ShiftedPrimeLocal ShiftedPrimeScale ShiftedPrimeUpper

noncomputable section
theorem mass_upper : ∃ C : ℝ, ∀ j ≥ 2, ∀ E : Finset ℕ,
    (∑q∈P j E, mean q) ≤ C + 24*Real.log (j+2:ℕ) := by
  obtain ⟨C,hC⟩:=dyadic_harmonic_upper
  refine ⟨(3/2)*C,?_⟩
  intro j hj E
  obtain ⟨_,yj,_⟩:=cutoff_bounds hj
  have sub : P j E ⊆ Nat.primesLE (2^j) := by
    intro q hq
    have inc:= (mem_erase.mp (mem_sdiff.mp hq).1).2
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow inc)).trans yj,
      Nat.prime_of_mem_primesBelow inc⟩
  have recip := sum_le_sum_of_subset_of_nonneg sub
    (fun q _ _ => show 0≤(q:ℝ)⁻¹ by positivity)
  change (∑ q ∈ P j E,(q:ℝ)⁻¹) ≤ mass j at recip
  have cmp : (∑q∈P j E, mean q) ≤ (3/2)*(∑q∈P j E,(q:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    dsimp [mean]
    rw [div_eq_mul_inv 2 (q:ℝ)]
    have nn : 0 ≤ 1/(q:ℝ)^2 := by positivity
    linarith only [nn]
  linarith only [cmp,recip,hC j]

theorem factorial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ 2, ∀ E : Finset ℕ,
    (∑q∈P j E,mean q)^(m j+1) / (m j+1).factorial ≤ C*(j:ℝ)^(-(6/5:ℝ)) := by
  obtain ⟨B,hB⟩:=mass_upper
  refine ⟨Real.exp (2*B), (Real.exp_pos _).le,?_⟩
  intro j hj E
  let M := ∑q∈P j E,mean q
  let n := m j+1
  let ℓ := Real.log (j+2:ℕ)
  have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have plog : 0≤ℓ := Real.log_nonneg (by exact_mod_cast (show 1≤j+2 by omega))
  have nu : (2000:ℝ)*ℓ ≤ n := by
    have ceil := Nat.le_ceil (1000*ℓ)
    change (2000:ℝ)*ℓ ≤ ((2*⌈1000*ℓ⌉₊+1:ℕ):ℝ)
    push_cast
    linarith
  have ln2 : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢;linarith
  have mpos : 0 ≤ M := by
    apply sum_nonneg
    intro q hq
    have inc := (mem_erase.mp (mem_sdiff.mp hq).1).2
    exact (ShiftedPrimeEstimate.bounded_mean (Nat.prime_of_mem_primesBelow inc).one_lt).1
  have size : M ≤ B + 24*ℓ := hB j hj E
  have rbound : 2*M-(n:ℝ)*Real.log 2 ≤ 2*B + ℓ*(-(6/5:ℝ)) := by
    have lo := mul_le_mul_of_nonneg_left ln2 (by positivity : 0 ≤ (n:ℝ))
    linarith only [lo,nu,size,plog]
  have tay := Real.pow_div_factorial_le_exp (2*M) (mul_nonneg (by norm_num : (0:ℝ)≤2) mpos) n
  have x : 0 < (2:ℝ)^n := by positivity
  calc
    _ ≤ Real.exp (2*M)/(2:ℝ)^n := by
      apply (le_div_iff₀ x).mpr
      rw [mul_pow] at tay
      change M^n/(n.factorial:ℝ)*(2:ℝ)^n ≤ Real.exp (2*M)
      calc
        _ = (2:ℝ)^n * M^n/(n.factorial:ℝ) := by ring
        _ ≤ _ := tay
    _ = Real.exp (2*M-(n:ℝ)*Real.log 2) := by
      rw [Real.exp_sub,←Real.log_pow,Real.exp_log x]
    _ ≤ Real.exp (2*B+ℓ*(-(6/5:ℝ))) := Real.exp_le_exp.mpr rbound
    _ = Real.exp (2*B)*((j+2:ℕ):ℝ)^(-(6/5:ℝ)) := by
      rw [Real.exp_add,Real.rpow_def_of_pos (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_rpow_of_nonpos jpos (by exact_mod_cast (show j≤j+2 by omega)) (by norm_num)

end
end ShiftedPrimeFactorial

/- The CRT interval error is eventually smaller than the required dyadic majorant. -/
namespace CodeWhale44.CRTScale
open Real Filter
open scoped Topology

theorem crt_error_eventually :
    ∀ᶠ j : ℕ in atTop,
      let y := ⌊Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))⌋₊
      let m := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
      ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤ (2:ℝ)^j*(j:ℝ)^(-(6/5:ℝ)) := by
  have hg : Tendsto (fun j : ℕ => (j:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hg.eventually_ge_atTop (150000 / Real.log 2),eventually_ge_atTop 2] with j hscale hj
  let x : ℝ := j
  let U := x^(1/10:ℝ)
  let V := x^(4/5:ℝ)
  let W := x^(9/10:ℝ)
  let m := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
  let y := ⌊Real.exp ((x*Real.log 2)^(4/5:ℝ))⌋₊
  change ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤ (2:ℝ)^j*x^(-(6/5:ℝ))
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hj
  have hx : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hu : 1≤U := Real.one_le_rpow hx1 (by norm_num)
  have huv : U*V=W := by dsimp [U,V,W]; rw [← Real.rpow_add hx]; norm_num
  have hwu : W*U=x := by dsimp [W,U]; rw [←Real.rpow_add hx]; norm_num
  have huw : U≤W := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hu0 : 0<U := by linarith
  have hv0 : 0<V := Real.rpow_pos_of_pos hx _
  have hw0 : 0<W := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x ≤ 10*U := by
    have h := Real.log_le_sub_one_of_pos hu0
    change Real.log (x^(1/10:ℝ)) ≤ U-1 at h
    rw [Real.log_rpow hx] at h
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlshift : Real.log (j+2:ℕ) ≤ 11*U := by
    push_cast
    change Real.log (x+2) ≤ _
    calc
      _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2+Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ _ := by linarith
  have hnon : 0 ≤ 1000*Real.log (j+2:ℕ) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ j+2)
  have hm : (m:ℝ) ≤ 22002*U := by
    have hceil := Nat.ceil_lt_add_one hnon
    dsimp [m]
    push_cast at hceil hlshift ⊢
    linarith only [hceil,hlshift,hu]
  have hy : (y:ℝ) ≤ Real.exp V := by
    apply (Nat.floor_le (Real.exp_pos _).le).trans
    apply Real.exp_le_exp.mpr
    exact Real.rpow_le_rpow (mul_nonneg hx.le hlog2.le) (by nlinarith) (by norm_num)
  have hpoly : ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤
      Real.exp ((m:ℝ)+1 + ((3*m:ℕ):ℝ)*V) := by
    rw [Real.exp_add,Real.exp_nat_mul]
    apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg y) hy _) (by positivity) (Real.exp_pos _).le
    push_cast
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  have hter : ((3*m:ℕ):ℝ)*V ≤ 66006*W := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hm hv0.le,huv]
  have hs : 150000 ≤ U * Real.log 2 := (div_le_iff₀ hlog2).mp hscale
  have hall : 150000*W ≤ (j:ℝ)*Real.log 2 := by
    change 150000*W ≤ x*Real.log 2
    nlinarith only [mul_le_mul_of_nonneg_left hs hw0.le,hwu,
      show W*(U*Real.log 2) = x*Real.log 2 by rw [←mul_assoc,hwu]]
  calc
    _ ≤ Real.exp ((m:ℝ)+1 + ((3*m:ℕ):ℝ)*V) := hpoly
    _ ≤ Real.exp ((j:ℝ)*Real.log 2 + Real.log x * (-(6/5:ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith only [hm,hu,huw,hlog,hter,hall]
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hx]

end CodeWhale44.CRTScale

/- Analytic obligation for the direct shifted-prime sieve. -/
open ShiftedPrimeScale ShiftedPrimeLocal ShiftedPrimeFactorial

theorem CodeWhale44.ShiftedPrimeTransfer.analyticEstimate :
    CodeWhale44.ShiftedPrimeTransfer.H2 := by
  classical
  intro H
  obtain ⟨C₁,c₁,h₁⟩ := dyadic_product (H:ℝ)
  obtain ⟨C₂,c₂,h₂⟩ := factorial_bound
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp CodeWhale44.CRTScale.crt_error_eventually
  refine ⟨C₁+C₂+1,by positivity,max 2 J,?_⟩
  intro j hj E _ he
  have j2 := (le_max_left 2 J).trans hj
  have hrat : (∑q∈E,(q:ℝ)⁻¹) ≤ (H:ℝ) := by
    have c : (((∑q∈E,1/(q:ℚ)):ℚ):ℝ) ≤ (((H:ℚ):ℝ)) := by exact_mod_cast he
    simpa [one_div] using c
  have pr := h₁ j j2 E hrat
  have fac := h₂ j j2 E
  have disc := hJ j ((le_max_right 2 J).trans hj)
  change ((m j+1:ℕ):ℝ)*(y j:ℝ)^(3*m j) ≤ (2:ℝ)^j*(j:ℝ)^(-(6/5:ℝ)) at disc
  change (2:ℝ)^j*((∏q∈P j E,(1-mean q))+
    (∑q∈P j E,mean q)^(m j+1)/(m j+1).factorial) +
    (m j+1:ℕ)*(y j:ℝ)^(3*m j) ≤ (2:ℝ)^j*((C₁+C₂+1)*(j:ℝ)^(-(6/5:ℝ)))
  have sc := mul_le_mul_of_nonneg_left (add_le_add pr fac) (show 0≤(2:ℝ)^j by positivity)
  linarith only [sc,disc]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1.H1 :=
  CodeWhale44.ShiftedPrimeTransfer.main CodeWhale44.ShiftedPrimeTransfer.finiteEstimate CodeWhale44.ShiftedPrimeTransfer.analyticEstimate
