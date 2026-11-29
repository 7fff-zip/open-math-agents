import OMAStatements.S_oeis_a272295
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace A272295Cert

def ps : Finset ℕ := (Finset.range 2001).filter Nat.Prime

noncomputable def weight (p : ℕ) : ℝ :=
  if p ≤ 3 then 0 else
    1 / (((if p % 4 = 1 then (p+1)/2 else (p-1)/2 : ℕ) : ℝ)^2)

noncomputable def P : ℝ := ∏ p ∈ ps, (1 + weight p)

noncomputable def Z : ℝ := (∑ i ∈ Finset.range 500, 1 / ((i:ℝ)+1)^2) + 2/1001

noncomputable def R : ℝ := Z * ∏ p ∈ ps, (1 - 1/(p:ℝ)^2)

noncomputable def q : ℝ := (4*(1+1/(2000:ℝ))^2)*(R-1)

private def weightRat (p : ℕ) : ℚ :=
  if p ≤ 3 then 0 else 1 / (((if p % 4 = 1 then (p+1)/2 else (p-1)/2 : ℕ) : ℚ)^2)

private def finiteProductRat : ℚ := ∏ p ∈ ps, (1 + weightRat p)
private def baselRat : ℚ := (∑ i ∈ Finset.range 500, 1 / ((i : ℚ)+1)^2) + 2/1001
private def roughRat : ℚ := baselRat * ∏ p ∈ ps, (1 - 1/(p : ℚ)^2)
private def tailRat : ℚ := (4*(1+1/(2000 : ℚ))^2)*(roughRat-1)

private theorem castWeight (p : ℕ) : (weightRat p : ℝ) = weight p := by
  unfold weightRat weight
  by_cases h : p ≤ 3 <;> by_cases h₄ : p % 4 = 1 <;> simp [h, h₄]

private theorem castProduct : (finiteProductRat : ℝ) = P := by
  unfold finiteProductRat P
  push_cast
  simp only [castWeight]

private theorem castTail : (tailRat : ℝ) = q := by
  unfold tailRat q R roughRat Z baselRat
  push_cast
  rfl

private def primeScan : Finset ℕ :=
  (Finset.range 2001).filter fun p => 2 ≤ p ∧ p.minFac = p

private theorem ps_eq_scan : ps = primeScan := by
  ext p
  simp [ps, primeScan, Nat.prime_def_minFac]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem arithmetic : tailRat < 1 ∧ finiteProductRat/(1-tailRat) < 7/5 := by
  unfold tailRat roughRat finiteProductRat
  rw [ps_eq_scan]
  decide +kernel

theorem certificate : q < 1 ∧ P/(1-q) < 7/5 := by
  rw [← castTail, ← castProduct]
  constructor
  · exact_mod_cast arithmetic.1
  · have h := (Rat.cast_lt (K := ℝ)).2 arithmetic.2
    push_cast at h
    exact h

end A272295Cert

open scoped BigOperators
open Finset A272295Cert
namespace A272295Proof

private def invSq (n : ℕ) : ℝ := 1 / (n : ℝ)^2
private lemma invSq_nonneg (n : ℕ) : 0 ≤ invSq n := by unfold invSq; positivity

private lemma invSq_lt {p : ℕ} (h : p.Prime) : invSq p < 1 := by
  have hp : (1:ℝ) < p := by exact_mod_cast h.one_lt
  unfold invSq
  exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)

private lemma invSq_summable : Summable invSq :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- The remainder past 500 is bounded by telescoping the reciprocals at half-integers. -/
private lemma basel : (∑' n, invSq n) ≤ Z := by
  let t (i : ℕ) : ℝ := 2/(2*(i:ℝ)+1001)
  have step (i : ℕ) : invSq (i+501) ≤ t i - t (i+1) := by
    dsimp [invSq,t]
    push_cast
    field_simp
    nlinarith
  have partial_bound (N : ℕ) : ∑ i ∈ range N, invSq (i+501) ≤ t 0 - t N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      linarith [step N]
  have ser := (summable_nat_add_iff 501).2 invSq_summable
  have tail : (∑' i, invSq (i+501)) ≤ t 0 := by
    apply le_of_tendsto ser.hasSum.tendsto_sum_nat
    filter_upwards with N
    exact (partial_bound N).trans (sub_le_self _ (by dsimp [t]; positivity))
  have head : (∑ i ∈ range 501, invSq i) = ∑ i ∈ range 500, 1 / ((i:ℝ)+1)^2 := by
    rw [sum_range_succ']
    simp only [invSq, Nat.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      div_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [← invSq_summable.sum_add_tsum_nat_add 501, head, Z]
  apply add_le_add_right
  simpa only [t,Nat.cast_zero,mul_zero,zero_add] using tail

private def invSqHom : ℕ →* ℝ where
  toFun := invSq
  map_one' := by simp [invSq]
  map_mul' a b := by simp [invSq, mul_pow, one_div,mul_comm]

private lemma geom_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 - invSq p)⁻¹) ≤ Z := by
  have heq := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
    (f := invSqHom) (show Summable invSqHom from invSq_summable) s
  have hf : s.filter Nat.Prime = s := by ext; simp +contextual [hs]
  rw [hf] at heq
  change (∏ p ∈ s, (1 - invSqHom p)⁻¹) ≤ Z
  rw [heq]
  exact (invSq_summable.tsum_subtype_le invSq (Nat.factoredNumbers s) invSq_nonneg).trans basel

private lemma sum_one_le_geom (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 + ∑ p ∈ s, invSq p ≤ ∏ p ∈ s, (1-invSq p)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hap := hs a (by simp)
    have h := ih (fun p hp => hs p (mem_insert_of_mem hp))
    rw [sum_insert ha, prod_insert ha]
    have hi := invSq_lt hap
    have hz := invSq_nonneg a
    have sumZ : 0 ≤ ∑ p ∈ s, invSq p := sum_nonneg (fun p _ => invSq_nonneg p)
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hz sumZ, sq_nonneg (invSq a)]

private lemma primes_mem {p : ℕ} (h : p ∈ ps) : p.Prime := (mem_filter.mp h).2

/-- Removing the small-prime Euler factors retains 1 and every individual large prime. -/
private lemma rough_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2000 < p) :
    ∑ p ∈ s, invSq p ≤ R-1 := by
  have dis : Disjoint ps s := disjoint_left.mpr (by
    intro p hp h
    have hsmall := mem_range.mp (mem_filter.mp hp).1
    have hbig := (hs p h).2
    omega)
  have all := geom_bound (ps ∪ s) (by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact primes_mem h
    · exact (hs p h).1)
  rw [prod_union dis, prod_inv_distrib, inv_mul_eq_div] at all
  have hpos : 0 < ∏ p ∈ ps, (1-invSq p) := prod_pos (fun p hp => sub_pos.mpr (invSq_lt (primes_mem hp)))
  have H := (div_le_iff₀ hpos).mp all
  have L := sum_one_le_geom s (fun p hp => (hs p hp).1)
  change _ ≤ Z * (∏ p ∈ ps, (1-invSq p)) - 1
  linarith

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  split_ifs <;> positivity

private lemma weight_bound (p : ℕ) (hp : p.Prime) (hb : 2000 < p) :
    weight p ≤ (4*(1+1/(2000:ℝ))^2)*invSq p := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hle : ¬ p ≤ 3 := by omega
  rw [weight, if_neg hle]
  let d := (if p % 4 = 1 then (p+1)/2 else (p-1)/2)
  have hd : p ≤ 2*d+1 := by dsimp [d]; split <;> omega
  have hdz : 0 < d := by omega
  have hdb : 1000 ≤ d := by omega
  have hreal : (p:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast hd
  have hb' : (1000:ℝ) ≤ d := by exact_mod_cast hdb
  have hcmp : (p:ℝ) ≤ 2*(1+1/(2000:ℝ))*d := by linarith
  change 1 / (d:ℝ)^2 ≤ _ * (1 / (p:ℝ)^2)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hd' : (0:ℝ)<d := by exact_mod_cast hdz
  field_simp
  nlinarith [sq_le_sq' (by linarith : -(2*(1+1/(2000:ℝ))*(d:ℝ)) ≤ p) hcmp]

private lemma tail_budget (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2000 < p) :
    ∑ p ∈ s, weight p ≤ q := by
  calc
    _ ≤ ∑ p ∈ s, (4*(1+1/(2000:ℝ))^2)*invSq p := sum_le_sum fun p hp => weight_bound p (hs p hp).1 (hs p hp).2
    _ = _ := (mul_sum ..).symm
    _ ≤ q := mul_le_mul_of_nonneg_left (rough_sum s hs) (by positivity)

end A272295Proof

open scoped BigOperators
open Finset A272295Cert OMA.S_oeis_a272295
namespace A272295Proof

private def term (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n then
    ((ArithmeticFunction.moebius n : ℝ) / (v n : ℝ)) ^ 2 else 0

private lemma term_pos (n : ℕ) : 0 ≤ term n := by
  unfold term
  split <;> positivity

private def good (n : ℕ) : Prop := 1 ≤ n ∧ ¬2∣n ∧ ¬3∣n ∧ Squarefree n
private instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance

private lemma term_bad {n : ℕ} (hn : ¬good n) : term n = 0 := by
  unfold term
  split
  · rename_i h
    have hns : ¬Squarefree n := fun hf => hn ⟨h.1,h.2.1,h.2.2,hf⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  · rfl

private lemma prime_weight {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    1 / (vPrime p : ℝ)^2 = weight p := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hd : ¬ p ≤ 3 := by omega
  unfold vPrime weight
  rw [if_neg (by omega : p ≠ 2), if_neg hd]
  split_ifs with h
  · have H : ((p:ℤ)+1)/2 = (↑((p+1)/2):ℤ) := by omega
    rw [H]
    simp only [Int.cast_natCast]
  · have H : (1-(p:ℤ))/2 = -(↑((p-1)/2):ℤ) := by omega
    rw [H]
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]

private lemma term_good {n : ℕ} (hn : good n) :
    term n = ∏ p ∈ n.primeFactors, weight p := by
  obtain ⟨hpos,h2,h3,hs⟩ := hn
  rw [term, if_pos ⟨hpos,h2,h3⟩, div_pow]
  have hmu : (ArithmeticFunction.moebius n : ℝ)^2=1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
  rw [hmu]
  have hv : v n = ∏ p ∈ n.primeFactors, vPrime p := by
    rw [v, if_neg (by omega)]
    rw [← Nat.toFinset_factors, List.prod_toFinset _ hs.nodup_primeFactorsList]
  rw [hv, Int.cast_prod, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
  have hsmall : 3 < p := by
    by_contra! h
    have hpp := hprime.two_le
    have : p=2 ∨ p=3 := by omega
    rcases this with rfl|rfl
    · exact h2 hdvd
    · exact h3 hdvd
  simpa only [one_div] using prime_weight hprime hsmall

/-- For nonnegative weights of mass below 1, their product of one plus the weights
is bounded by the reciprocal of one minus that mass. -/
private lemma product_budget (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2000 < p)
    (hq : q < 1) : (∏ p ∈ s, (1+weight p)) ≤ 1/(1-q) := by
  let pref (t : Finset ℕ) := ∏ p ∈ t, (1+weight p)
  let mass (t : Finset ℕ) := ∑ p ∈ t, weight p
  have bound (t : Finset ℕ) : pref t * (1 - mass t) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp [pref,mass]
    | @insert a t ha ih =>
      have hf : pref (insert a t) = (1+weight a)*pref t := by simp [pref,ha]
      have hm : mass (insert a t) = weight a + mass t := by simp [mass,ha]
      have ht : 0 ≤ mass t := sum_nonneg (fun _ _ => weight_nonneg _)
      have hp : 0 ≤ pref t := prod_nonneg (fun p _ => by linarith [weight_nonneg p])
      have hw := weight_nonneg a
      rw [hf,hm]
      nlinarith [mul_nonneg hp (mul_nonneg hw ht), mul_nonneg hp (sq_nonneg (weight a))]
  have hmass : mass s ≤ q := tail_budget s hs
  have hprod : 0 ≤ pref s := prod_nonneg (fun p _ => by linarith [weight_nonneg p])
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hmass 1) hprod).trans (bound s)

/-- Every nonzero summand maps injectively to the subset of primes in its squarefree
factorization. Expanding the product over all those primes bounds any finite subsum. -/
private lemma finite_bound (u : Finset ℕ) (hq : q < 1) :
    ∑ n ∈ u, term n ≤ P/(1-q) := by
  classical
  let g := u.filter good
  let factors := g.biUnion Nat.primeFactors
  let tail := factors \ ps
  have primeF {p : ℕ} (hp : p ∈ factors) : p.Prime := by
    obtain ⟨n,_,hm⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hm).1
  have tail_ok (p) (hp : p ∈ tail) : p.Prime ∧ 2000<p := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hp
    have hpr := primeF hf
    refine ⟨hpr,?_⟩
    by_contra! hle
    exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩)
  let allP := ps ∪ tail
  have memfac {n p : ℕ} (hn : n∈g) (hp : p∈n.primeFactors) : p∈allP := by
    by_cases h : p∈ps
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨n,hn,hp⟩,h⟩)
  have hsub : g.image Nat.primeFactors ⊆ allP.powerset := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (fun _ hp => memfac hn hp)
  have inj : Set.InjOn Nat.primeFactors (g: Set ℕ) := by
    intro n hn m hm heq
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    simpa only [Nat.prod_primeFactors_of_squarefree hn'.2.2.2, Nat.prod_primeFactors_of_squarefree hm'.2.2.2] using congrArg (fun (t:Finset ℕ) => ∏ p ∈ t, p) heq
  have hdis : Disjoint ps tail := disjoint_left.mpr (fun _ hp ht => (mem_sdiff.mp ht).2 hp)
  calc
    _ = ∑ n ∈ g, term n := by
      symm
      exact sum_subset (filter_subset ..) fun n hn hng => term_bad (by simpa [g,hn] using hng)
    _ = ∑ n ∈ g, ∏ p ∈ n.primeFactors, weight p := sum_congr rfl fun n hn => term_good (mem_filter.mp hn).2
    _ = ∑ t ∈ g.image Nat.primeFactors, ∏ p ∈ t, weight p := (sum_image (f := fun t : Finset ℕ => ∏ p ∈ t, weight p) inj).symm
    _ ≤ ∑ t ∈ allP.powerset, ∏ p ∈ t, weight p := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => weight_nonneg _)
    _ = ∏ p ∈ allP, (1+weight p) := (prod_one_add allP).symm
    _ = P * (∏ p ∈ tail, (1+weight p)) := prod_union hdis
    _ ≤ P/(1-q) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (product_budget tail tail_ok hq) (prod_nonneg fun p _ => by linarith [weight_nonneg p])

theorem main_bound (hq : q < 1) : (∑' n, term n) ≤ P/(1-q) :=
  Real.tsum_le_of_sum_le term_pos (fun u => finite_bound u hq)

end A272295Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272295.main) := by
  intro h
  have hb := A272295Proof.main_bound A272295Cert.certificate.1
  have hsum : (∑' n, A272295Proof.term n) = 7/5 := h
  exact (ne_of_lt (hb.trans_lt A272295Cert.certificate.2)) hsum
