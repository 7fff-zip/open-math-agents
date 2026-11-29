import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The product identity forces a ratio of two. We bound the contribution
from primes at most 5000 by enumeration, using downward closure and
unique suppliers. The remaining factor chains end either at a supplier
of a small prime or at a successor supported on 2 and 257. There are
at most five terminal suppliers of the first kind. A geometric sum
bounds the second kind, and the resulting product is strictly below two.
-/

open Finset
open scoped BigOperators

namespace Core257Interval

private def cutoff : ℕ := 5000

private def required : Finset ℕ := {3, 5, 7, 31, 61}

private def optional : List ℕ :=
  [79, 127, 139, 157, 223, 277, 313, 487, 631, 853, 1279, 1579, 1777, 1783, 1951,
   2239, 2503, 2539, 2557, 3121, 3583, 3877, 4111, 4423, 4447]

private def allowed : Finset ℕ := required ∪ optional.toFinset

private def ordinaryChildren (p : ℕ) : List ℕ :=
  (p + 1).primeFactorsList.filter (fun q => q != 2 && q != 257)

private theorem mem_ordinaryChildren {p q : ℕ} :
    q ∈ ordinaryChildren p ↔ q.Prime ∧ q ∣ p + 1 ∧ q ≠ 2 ∧ q ≠ 257 := by
  simp only [ordinaryChildren, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    Nat.mem_primeFactorsList (Nat.succ_ne_zero p)]
  tauto

private def badSmall (p : ℕ) : Prop :=
  p = 13 ∨ p = 19 ∨ p = 257 ∨
  ((ordinaryChildren p).any (fun q => q ∉ allowed)) = true ∨
  ((ordinaryChildren p).any (fun q => q * q ∣ p + 1)) = true ∨
  (p ≠ 5 ∧ 3 ∣ p + 1) ∨ (p ≠ 61 ∧ 31 ∣ p + 1)

private instance (p : ℕ) : Decidable (badSmall p) := by unfold badSmall; infer_instance

private def trialDivisors : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

private def hasTrialDivisor (p : ℕ) : Bool :=
  trialDivisors.any (fun q => decide (q < p) && p % q == 0)

private theorem prime_noTrial {p : ℕ} (hp : p.Prime) : hasTrialDivisor p ≠ true := by
  intro h
  obtain ⟨q, mem, test⟩ := List.any_eq_true.mp h
  have q2 : ∀ k ∈ trialDivisors, 2 ≤ k := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  have disj := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero test.2)
  rcases disj with rfl | eq
  · have := q2 1 mem
    omega
  · omega

private def brick (start q : ℕ) : Prop :=
  let p := 6 * (start + q) + 1
  p < 5001 → p = 1 ∨ hasTrialDivisor p = true ∨ p ∈ allowed ∨ badSmall p

private instance (start q : ℕ) : Decidable (brick start q) := by unfold brick; infer_instance

set_option maxRecDepth 6000 in
private theorem checkFrom0 : ∀ k : Fin 32, brick 0 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom32 : ∀ k : Fin 32, brick 32 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom64 : ∀ k : Fin 32, brick 64 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom96 : ∀ k : Fin 32, brick 96 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom128 : ∀ k : Fin 32, brick 128 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom160 : ∀ k : Fin 32, brick 160 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom192 : ∀ k : Fin 32, brick 192 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom224 : ∀ k : Fin 32, brick 224 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom256 : ∀ k : Fin 32, brick 256 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom288 : ∀ k : Fin 32, brick 288 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom320 : ∀ k : Fin 32, brick 320 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom352 : ∀ k : Fin 32, brick 352 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom384 : ∀ k : Fin 32, brick 384 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom416 : ∀ k : Fin 32, brick 416 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom448 : ∀ k : Fin 32, brick 448 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom480 : ∀ k : Fin 32, brick 480 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom512 : ∀ k : Fin 32, brick 512 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom544 : ∀ k : Fin 32, brick 544 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom576 : ∀ k : Fin 32, brick 576 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom608 : ∀ k : Fin 32, brick 608 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom640 : ∀ k : Fin 32, brick 640 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom672 : ∀ k : Fin 32, brick 672 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom704 : ∀ k : Fin 32, brick 704 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom736 : ∀ k : Fin 32, brick 736 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom768 : ∀ k : Fin 32, brick 768 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom800 : ∀ k : Fin 32, brick 800 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem checkFrom832 : ∀ k : Fin 32, brick 832 k.val := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem allowed_or_bad (p : ℕ) (hp : p < 5001) :
    p.Prime → p ≠ 2 → p ∈ allowed ∨ badSmall p := by
  intro prime not2
  by_cases eq3 : p = 3
  · exact Or.inl (eq3.symm ▸ (by decide : 3 ∈ allowed))
  by_cases eq5 : p = 5
  · exact Or.inl (eq5.symm ▸ (by decide : 5 ∈ allowed))
  by_cases has3 : 3 ∣ p + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eq5,has3⟩)))) ))
  have no3 : ¬ 3 ∣ p := fun hd => eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd).symm
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two not2)
  have pmod : p % 3 ≠ 0 := fun h => no3 (Nat.dvd_of_mod_eq_zero h)
  have nmod : (p + 1) % 3 ≠ 0 := fun h => has3 (Nat.dvd_of_mod_eq_zero h)
  have notTwoModThree : p % 3 ≠ 2 := by
    intro h
    apply nmod
    rw [Nat.add_mod, h]
  have modThree : p % 3 = 1 := by omega
  have residues : ∀ r : Fin 6, r.val % 2 = 1 → r.val % 3 = 1 → r.val = 1 := by decide
  have mod : p % 6 = 1 := residues ⟨p % 6, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] using odd)
    (by simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using modThree)
  let b := p / 6 / 32
  let q : Fin 32 := ⟨p / 6 % 32, Nat.mod_lt _ (by decide)⟩
  have h : 6 * (32 * b + q.val) + 1 = p := by dsimp [b,q]; omega
  have hb : b < 27 := by dsimp [b]; omega
  have check : ∀ j : ℕ, j < 27 → ∀ k : Fin 32, brick (32 * j) k.val := by
    intro j hj
    interval_cases j
    · exact checkFrom0
    · exact checkFrom32
    · exact checkFrom64
    · exact checkFrom96
    · exact checkFrom128
    · exact checkFrom160
    · exact checkFrom192
    · exact checkFrom224
    · exact checkFrom256
    · exact checkFrom288
    · exact checkFrom320
    · exact checkFrom352
    · exact checkFrom384
    · exact checkFrom416
    · exact checkFrom448
    · exact checkFrom480
    · exact checkFrom512
    · exact checkFrom544
    · exact checkFrom576
    · exact checkFrom608
    · exact checkFrom640
    · exact checkFrom672
    · exact checkFrom704
    · exact checkFrom736
    · exact checkFrom768
    · exact checkFrom800
    · exact checkFrom832
  have cell : p < 5001 → p = 1 ∨ hasTrialDivisor p = true ∨ p ∈ allowed ∨ badSmall p := by
    simpa only [brick, h] using check b hb q
  exact ((cell hp).resolve_left prime.ne_one).resolve_left (prime_noTrial prime)

private theorem child_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q ∈ ordinaryChildren p) : q < p := by
  obtain ⟨qp,qd,q2,_⟩ := mem_ordinaryChildren.mp hq
  have cuts : q < p + 1 := by
    apply Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) qd)
    intro heq
    have odd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have oddq := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    omega
  have notsame : q ≠ p := by
    intro eq
    subst q
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub qd (dvd_refl p))
  omega

private theorem smallSupport_subset (P : Finset ℕ)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (absent : 13 ∉ P ∧ 19 ∉ P ∧ 257 ∉ P)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p + 1 → q ∣ r + 1 → p = r)
    (square : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q * q ∣ p + 1)
    (have5 : 5 ∈ P) (have61 : 61 ∈ P) :
    ∀ p ∈ P, p ≤ cutoff → p ∈ allowed := by
  have solve : ∀ p : ℕ, p ∈ P → p ≤ cutoff → p ∈ allowed := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hcut
      have hbound : p < 5001 := Nat.lt_succ_of_le hcut
      rcases allowed_or_bad p hbound (prime p hp).1 (prime p hp).2 with ok | bad
      · exact ok
      · rcases bad with h | h | h | h | h | h | h
        · exact (absent.1 (h ▸ hp)).elim
        · exact (absent.2.1 (h ▸ hp)).elim
        · exact (absent.2.2 (h ▸ hp)).elim
        · obtain ⟨q,mem,neq⟩ := List.any_eq_true.mp h
          simp only [decide_eq_true_eq] at neq
          obtain ⟨qp,qd,q2,qcore⟩ := mem_ordinaryChildren.mp mem
          have qm := closed q qp q2 qcore p hp qd
          have qlt := child_lt (prime p hp).1 (prime p hp).2 mem
          exact (neq (ih q qlt qm (qlt.le.trans hcut))).elim
        · obtain ⟨q,mem,qd⟩ := List.any_eq_true.mp h
          simp only [decide_eq_true_eq] at qd
          obtain ⟨qp,_,q2,qcore⟩ := mem_ordinaryChildren.mp mem
          exact (square q qp q2 qcore p hp qd).elim
        · exact (h.1 (unique 3 (by decide) (by decide) (by decide) p hp 5 have5 h.2 (by decide))).elim
        · exact (h.1 (unique 31 (by decide) (by decide) (by decide) p hp 61 have61 h.2 (by decide))).elim
  exact solve

private def weight (p : ℕ) : ℚ := 1 + 1 / p

private def tailWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def roots (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ∀ p ∈ S, ¬ q ∣ p + 1

private def canInsert (p : ℕ) (chosen : List ℕ) : Prop :=
  ∀ q ∈ (ordinaryChildren p).toFinset,
    q ∈ chosen.toFinset ∧ ∀ r ∈ chosen.toFinset, ¬ q ∣ r + 1

private instance (p : ℕ) (chosen : List ℕ) : Decidable (canInsert p chosen) := by
  unfold canInsert
  infer_instance

private def prefixes : List ℕ → List ℕ → List (List ℕ)
  | [], chosen => [chosen]
  | p :: candidates, chosen =>
      prefixes candidates chosen ++
        if canInsert p chosen then prefixes candidates (p :: chosen) else []

private theorem prefixes_complete (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p + 1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p + 1 → q ∣ r + 1 → p = r)
    (candidates chosen : List ℕ)
    (order : candidates.Pairwise (· < ·))
    (new : ∀ p ∈ candidates, p ∉ chosen)
    (contains : chosen.toFinset ⊆ S)
    (subset : S ⊆ chosen.toFinset ∪ candidates.toFinset) :
    ∃ result ∈ prefixes candidates chosen, result.toFinset = S := by
  induction candidates generalizing chosen with
  | nil =>
    exact ⟨chosen, by simp [prefixes], le_antisymm contains (by simpa using subset)⟩
  | cons p rest ih =>
    obtain ⟨smaller, ordered⟩ := List.pairwise_cons.mp order
    have pnew : p ∉ chosen := new p (by simp)
    have rnew : ∀ q ∈ rest, q ∉ chosen := fun q h => new q (by simp [h])
    by_cases hp : p ∈ S
    · have ok : canInsert p chosen := by
        intro q hq
        have qchild := List.mem_toFinset.mp hq
        obtain ⟨qp,qd,q2,qcore⟩ := mem_ordinaryChildren.mp qchild
        have qS := closed _ qp q2 qcore p hp qd
        have qlt := child_lt (prime _ hp).1 (prime _ hp).2 qchild
        have qo : q ∈ chosen.toFinset := by
          have c := Finset.mem_union.mp (subset qS)
          rcases c with hc | hr
          · exact hc
          · rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hr
            rcases hr with rfl | hr
            · omega
            · have := smaller _ hr
              omega
        refine ⟨qo, fun r hr hd => ?_⟩
        have eq := unique q qp q2 qcore p hp r (contains hr) qd hd
        exact pnew (List.mem_toFinset.mp (eq ▸ hr))
      have rnew' : ∀ q ∈ rest, q ∉ p :: chosen := by
        intro q hq hmem
        rcases List.mem_cons.mp hmem with eq | old
        · exact (Nat.ne_of_gt (smaller q hq)) eq
        · exact rnew q hq old
      have pc : (p :: chosen).toFinset ⊆ S := by
        simpa only [List.toFinset_cons, Finset.insert_subset_iff] using And.intro hp contains
      have ps : S ⊆ (p :: chosen).toFinset ∪ rest.toFinset := by
        intro v hv
        have := subset hv
        simpa only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, or_left_comm, or_assoc] using this
      obtain ⟨u,hu,ueq⟩ := ih (p :: chosen) ordered rnew' pc ps
      exact ⟨u, by simp only [prefixes, ok, if_true, List.mem_append]; exact Or.inr hu, ueq⟩
    · have ps : S ⊆ chosen.toFinset ∪ rest.toFinset := by
        intro v hv
        rcases Finset.mem_union.mp (subset hv) with hc | hr
        · exact Finset.mem_union_left _ hc
        · rw [List.toFinset_cons, Finset.mem_insert] at hr
          rcases hr with rfl | hr
          · exact (hp hv).elim
          · exact Finset.mem_union_right _ hr
      obtain ⟨u,hu,ueq⟩ := ih chosen ordered rnew contains ps
      exact ⟨u, by simp only [prefixes, List.mem_append]; exact Or.inl hu, ueq⟩

private def smallBound (S : Finset ℕ) : Prop :=
  (∏ p ∈ S, weight p) ≤ 2 → (∏ p ∈ S, weight p) ≤ (1993 : ℚ) / 1000 ∧
    (roots S).card ≤ 5

private instance (S : Finset ℕ) : Decidable (smallBound S) := by unfold smallBound; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem computedPrefixBound :
    ((prefixes optional [3, 5, 7, 31, 61]).all (fun f => decide (smallBound f.toFinset))) = true := by
  decide +kernel

private theorem prefixBound (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p + 1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p + 1 → q ∣ r + 1 → p = r)
    (requiredSubset : required ⊆ S) (allowedSubset : S ⊆ allowed) : smallBound S := by
  obtain ⟨f,hf,eq⟩ := prefixes_complete S prime closed unique optional [3,5,7,31,61]
    (by decide) (by decide) requiredSubset allowedSubset
  have h := List.all_eq_true.mp computedPrefixBound f hf
  rw [eq] at h
  exact of_decide_eq_true h

private theorem geom_bound {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x ^ i ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hx n]

private def pairWeight (ij : ℕ × ℕ) : ℚ := (1 / 2 : ℚ)^ij.1 * (1 / 257 : ℚ)^ij.2

private theorem pairGeom_bound (U : Finset (ℕ × ℕ)) :
    ∑ ij ∈ U, pairWeight ij ≤ (257 : ℚ) / 128 := by
  let a := (U.image Prod.fst).sup id + 1
  let b := (U.image Prod.snd).sup id + 1
  have subset : U ⊆ (Finset.range a).product (Finset.range b) := by
    intro q hq
    have hf : q.1 ≤ (U.image Prod.fst).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hq)
    have hs : q.2 ≤ (U.image Prod.snd).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hq)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [a]; omega),
      Finset.mem_range.mpr (by dsimp [b]; omega)⟩
  calc
    _ ≤ ∑ ij ∈ (range a).product (range b), pairWeight ij :=
      sum_le_sum_of_subset_of_nonneg subset fun p _ _ => by unfold pairWeight; positivity
    _ = (∑ i ∈ range a, (1 / 2 : ℚ)^i) * ∑ j ∈ range b, (1 / 257 : ℚ)^j := by
      change ∑ ij ∈ (range a ×ˢ range b), pairWeight ij = _
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      rfl
    _ ≤ (1 / (1 - 1 / 2) : ℚ) * (1 / (1 - 1 / 257)) :=
      mul_le_mul (geom_bound (by norm_num) (by norm_num) _) (geom_bound (by norm_num) (by norm_num) _)
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = _ := by norm_num

private theorem product_complement {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ p ∈ S, 0 ≤ f p) (hSum : ∑ p ∈ S, f p ≤ 1) :
    (∏ p ∈ S, (1 + f p)) * (1 - ∑ p ∈ S, f p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha] at hSum ⊢
    rw [Finset.prod_insert ha, mul_comm (1+f a), mul_assoc]
    have hfa := hf a (mem_insert_self _ _)
    have hft : ∀ p ∈ T, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
    have tnonneg : 0 ≤ ∑ p ∈ T, f p := sum_nonneg hft
    have pnonneg : 0 ≤ ∏ p ∈ T, (1 + f p) := prod_nonneg fun p hp => by linarith [hft p hp]
    have step : (1 + f a) * (1 - (f a + ∑ p ∈ T, f p)) ≤ 1 - ∑ p ∈ T, f p := by
      nlinarith [mul_nonneg hfa (add_nonneg hfa tnonneg)]
    exact (mul_le_mul_of_nonneg_left step pnonneg).trans (ih hft (by linarith))

private theorem pure_shape {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (core : ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 257) :
    ∃ a b : ℕ, 1 ≤ a ∧ p + 1 = 2^a * 257^b := by
  let v := (p+1).factorization
  have hOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2 : 2 ∣ p+1 := by omega
  have h2pos : 1 ≤ v 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) h2
  have hsub : (p+1).primeFactors ⊆ ({2, 257} : Finset ℕ) := by
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases hr2 : r=2
    · simp [hr2]
    · simp [core r rp hr2 rd]
  refine ⟨v 2, v 257,h2pos,?_⟩
  have result : (∏ r ∈ (p+1).primeFactors, r^v r) = p+1 :=
    (Nat.prod_primeFactors_pow_factorization (by omega : p+1 ≠ 0)).symm
  have eq : (∏ r ∈ (p+1).primeFactors, r^v r) = ∏ r ∈ ({2,257} : Finset ℕ), r^v r := by
    apply prod_subset hsub
    intro r _ hr
    have hn : r ∉ v.support := by
      change r ∉ (p+1).factorization.support
      rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp hn, pow_zero]
  rw [eq, Finset.prod_pair (by decide : (2:ℕ) ≠ 257)] at result
  exact result.symm

private theorem pureTail_bound (L : Finset ℕ) (hl : ∀ p ∈ L, 5000 < p ∧ p.Prime ∧ p ≠ 2)
    (core : ∀ p ∈ L, ∀ r, r.Prime → r ≠ 2 → r ∣ p+1 → r=257) :
    ∏ p ∈ L, tailWeight p ≤ (2503 : ℚ) / 2500 := by
  classical
  have shape (p : ℕ) (hp : p ∈ L) := pure_shape (hl p hp).2.1 (hl p hp).2.2 (core p hp)
  let exps : ℕ → ℕ × ℕ := fun p =>
    if h : p ∈ L then
      ⟨(shape p h).choose, (shape p h).choose_spec.choose⟩
    else (0,0)
  have spec (p : ℕ) (hp : p ∈ L) : 1 ≤ (exps p).1 ∧ p+1 = 2^(exps p).1 * 257^(exps p).2 := by
    simpa only [exps, dif_pos hp] using (shape p hp).choose_spec.choose_spec
  let e := L.image exps
  have injective : (L : Set ℕ).InjOn exps := by
    intro x hx y hy eq
    have hx' := (spec x hx).2
    have hy' := (spec y hy).2
    rw [eq] at hx'
    omega
  have rangeSpec (q : ℕ × ℕ) (hq : q ∈ e) : 1 ≤ q.1 ∧ 5001 < 2^q.1 * 257^q.2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have large := (hl p hp).1
    have h := spec p hp
    exact ⟨h.1, by omega⟩
  let e0 := e.filter fun q => q.2 = 0
  let e1 := e.filter fun q => q.2 = 1
  let e2 := e.filter fun q => 2 ≤ q.2
  have lower0 (q : ℕ × ℕ) (hq : q ∈ e0) : 13 ≤ q.1 := by
    obtain ⟨he,hz⟩ := mem_filter.mp hq
    have he' := (rangeSpec q he).2
    rw [hz,pow_zero,mul_one] at he'
    by_contra! small
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q.1 ≤ 12)
    omega
  have lower1 (q : ℕ × ℕ) (hq : q ∈ e1) : 5 ≤ q.1 := by
    obtain ⟨he,hz⟩ := mem_filter.mp hq
    have he' := (rangeSpec q he).2
    rw [hz,pow_one] at he'
    by_contra! small
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q.1 ≤ 4)
    omega
  have translate (s : Finset (ℕ × ℕ)) (a b : ℕ)
      (large : ∀ q ∈ s, a ≤ q.1 ∧ b ≤ q.2) :
      ∑ q ∈ s, pairWeight q ≤ ((1/2 : ℚ)^a * (1/257 : ℚ)^b) * (257 / 128) := by
    let move : (ℕ × ℕ) → (ℕ × ℕ) := fun q => (q.1-a, q.2-b)
    have inj : (s : Set (ℕ × ℕ)).InjOn move := by
      intro p hp q hq eq
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      have hp' := large p hp
      have hq' := large q hq
      dsimp [move] at fst snd
      exact Prod.ext (by omega) (by omega)
    have key : ∑ q ∈ s, pairWeight q =
        ((1/2 : ℚ)^a * (1/257 : ℚ)^b) * ∑ k ∈ s.image move, pairWeight k := by
      rw [sum_image inj, mul_sum]
      apply sum_congr rfl
      intro q hq
      obtain ⟨hqa,hqb⟩ := large q hq
      dsimp [pairWeight, move]
      rw [← mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hqa, Nat.add_sub_of_le hqb]
    rw [key]
    exact mul_le_mul_of_nonneg_left (pairGeom_bound _) (by positivity)
  have s0 := translate e0 13 0 fun p hp => ⟨lower0 p hp, Nat.zero_le _⟩
  have s1 := translate e1 5 1 fun p hp => ⟨lower1 p hp, (mem_filter.mp hp).2.ge⟩
  have s2 := translate e2 1 2 fun p hp => ⟨(rangeSpec p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have split : ∑ q ∈ e, pairWeight q =
      (∑ q ∈ e0, pairWeight q) + (∑ q ∈ e1, pairWeight q) + ∑ q ∈ e2, pairWeight q := by
    have partition : e0 ∪ e1 ∪ e2 = e := by
      ext q
      by_cases hq : q ∈ e <;> simp [e0, e1, e2, hq] <;> omega
    have disjoint01 : Disjoint e0 e1 := by
      apply disjoint_left.mpr
      intro q hq0 hq1
      have := (mem_filter.mp hq0).2
      have := (mem_filter.mp hq1).2
      omega
    have disjoint2 : Disjoint (e0 ∪ e1) e2 := by
      apply disjoint_left.mpr
      intro q hq hq2
      have high := (mem_filter.mp hq2).2
      rcases mem_union.mp hq with hq0|hq1
      · have := (mem_filter.mp hq0).2; omega
      · have := (mem_filter.mp hq1).2; omega
    rw [← partition, sum_union disjoint2, sum_union disjoint01]
  let f : ℕ → ℚ := fun p => 2 / ((p : ℚ) - 1)
  have bound (p : ℕ) (hp : p ∈ L) : f p ≤ (201/100 : ℚ) * pairWeight (exps p) := by
    have key := congrArg (fun i : ℕ => (i : ℚ)) (spec p hp).2
    push_cast at key
    have large : (5000 : ℚ) < p := by exact_mod_cast (hl p hp).1
    dsimp [pairWeight,f]
    rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm, ← key]
    simp only [one_mul]
    rw [mul_one_div]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have fsum : ∑ p ∈ L, f p ≤ (11/10000 : ℚ) := by
    calc
      _ ≤ ∑ p ∈ L, (201/100 : ℚ) * pairWeight (exps p) := sum_le_sum bound
      _ = (201/100 : ℚ) * ∑ q ∈ e, pairWeight q := by rw [mul_sum, sum_image injective]
      _ ≤ (11/10000 : ℚ) := by
        rw [split]
        norm_num at s0 s1 s2 ⊢
        linarith
  have fpos : ∀ p ∈ L, 0 ≤ f p := by
    intro p hp
    have large : (5000 : ℚ) < p := by exact_mod_cast (hl p hp).1
    exact div_nonneg (by norm_num) (by linarith)
  have perturbed := product_complement fpos (show ∑ p ∈ L, f p ≤ 1 by linarith)
  have upper : (∏ p ∈ L, (1 + f p)) ≤ (2503 : ℚ) / 2500 := by
    have abs : 0 < 1 - ∑ p ∈ L, f p := by linarith
    apply ((le_div_iff₀ abs).mpr perturbed).trans
    apply (div_le_iff₀ abs).mpr
    nlinarith
  refine (Finset.prod_congr rfl fun p hp => ?_).le.trans upper
  have large : (5000 : ℚ) < p := by exact_mod_cast (hl p hp).1
  dsimp [tailWeight,f]
  field_simp [show (p : ℚ) - 1 ≠ 0 by linarith]
  <;> ring


private theorem productWeights {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, weight p) = (∏ p ∈ S, ((p : ℚ)+1)) / ∏ p ∈ S, (p : ℚ) := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne'
  unfold weight
  field_simp

private theorem weight_at_least_one (p : ℕ) : 1 ≤ weight p := by
  unfold weight
  have h : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

private theorem tail_at_least_weight {p : ℕ} (h : 2 ≤ p) : weight p ≤ tailWeight p := by
  have p2 : (2 : ℚ) ≤ p := by exact_mod_cast h
  unfold weight tailWeight
  have pos : (0 : ℚ) < p := by linarith
  have pos' : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  calc
    (1 : ℚ) + 1 / p = ((p : ℚ)+1) / p := by field_simp
    _ ≤ ((p : ℚ)+1) / ((p : ℚ)-1) := by
      apply (div_le_div_iff₀ pos pos').mpr
      linarith

private theorem tailWeight_large {p : ℕ} (h : 5000 < p) :
    tailWeight p ≤ (2501 : ℚ) / 2500 := by
  have big : (5000 : ℚ) < p := by exact_mod_cast h
  unfold tailWeight
  apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
  have p' : (5001 : ℚ) ≤ p := by exact_mod_cast (show 5001 ≤ p from h)
  linarith

private theorem forestTail
    {P S L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hs : S ⊆ P) (hsCap : ∀ p ∈ S, p ≤ 5000) (coreAbsent : 257 ∉ P)
    (hL : L ⊆ P) (hLarge : ∀ p ∈ L, 5000 < p)
    (leaf : ∀ p ∈ L, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q = 257 ∨ q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p + 1 → q ∣ r + 1 → p = r)
    (hRoots : (roots S).card ≤ 5) :
    ∏ p ∈ L, tailWeight p ≤ (2503 : ℚ) / 2500 * ((2501 : ℚ) / 2500)^5 := by
  classical
  let pure := L.filter fun p => ¬ ∃ q ∈ S, q ∣ p+1
  let mixed := L.filter fun p => ∃ q ∈ S, q ∣ p+1
  have hpure : ∏ p ∈ pure, tailWeight p ≤ (2503 : ℚ) / 2500 := by
    apply pureTail_bound
    · intro p hp
      have h := (mem_filter.mp hp).1
      exact ⟨hLarge p h, hP p (hL h)⟩
    · intro p hp q qp q2 qd
      obtain ⟨h, no⟩ := mem_filter.mp hp
      rcases leaf p h q qp q2 qd with rfl | incl
      · rfl
      · exact (no ⟨q,incl,qd⟩).elim
  have has (p : ℕ) (hp : p ∈ mixed) : ∃ q ∈ S, q ∣ p+1 := (mem_filter.mp hp).2
  let source (p : ℕ) : ℕ := if h : p ∈ mixed then (has p h).choose else 0
  have source_spec (p : ℕ) (hp : p ∈ mixed) : source p ∈ S ∧ source p ∣ p+1 := by
    simpa only [source,dif_pos hp] using (has p hp).choose_spec
  have toRoots : Set.MapsTo source (mixed : Set ℕ) (roots S : Set ℕ) := by
    intro p hp
    have mp := (mem_filter.mp (show p ∈ mixed from hp)).1
    obtain ⟨sm,sd⟩ := source_spec p hp
    apply mem_filter.mpr
    refine ⟨sm, fun r hr hd => ?_⟩
    have hprime := hP (source p) (hs sm)
    have ncore : source p ≠ 257 := fun he => coreAbsent (he ▸ hs sm)
    have eq := unique _ hprime.1 hprime.2 ncore p (hL mp) r (hs hr) sd hd
    have large := hLarge p mp
    have small := hsCap r hr
    omega
  have source_inj : Set.InjOn source (mixed : Set ℕ) := by
    intro p hp r hr eq
    obtain ⟨sm,sd⟩ := source_spec p hp
    have rd := (source_spec r hr).2
    have hprime := hP _ (hs sm)
    have ncore : source p ≠ 257 := fun he => coreAbsent (he ▸ hs sm)
    exact unique _ hprime.1 hprime.2 ncore p (hL (mem_filter.mp hp).1)
      r (hL (mem_filter.mp hr).1) sd (eq ▸ rd)
  have card : mixed.card ≤ 5 := (Finset.card_le_card_of_injOn source toRoots source_inj).trans hRoots
  have hmixed : ∏ p ∈ mixed, tailWeight p ≤ ((2501 : ℚ)/2500)^5 := by
    calc
      _ ≤ ∏ _p ∈ mixed, (2501 : ℚ)/2500 := by
        apply Finset.prod_le_prod
        · intro p hp
          have big : (5000 : ℚ) < p := by exact_mod_cast hLarge p (mem_filter.mp hp).1
          exact div_nonneg (by linarith) (by linarith)
        · intro p hp
          exact tailWeight_large (hLarge p (mem_filter.mp hp).1)
      _ = ((2501 : ℚ)/2500)^mixed.card := by rw [Finset.prod_const]
      _ ≤ ((2501 : ℚ)/2500)^5 := pow_le_pow_right₀ (by norm_num) card
  have prodEq : ∏ p ∈ L, tailWeight p = (∏ p ∈ pure, tailWeight p) * ∏ p ∈ mixed, tailWeight p := by
    exact (Finset.prod_filter_mul_prod_filter_not L (fun p => ¬ ∃ q ∈ S, q ∣ p+1) _).symm.trans (by
      congr 1
      congr 1
      ext p
      simp only [Finset.mem_filter, mixed, not_not])
  rw [prodEq]
  apply mul_le_mul hpure hmixed
  · apply Finset.prod_nonneg
    intro p hp
    have big : (5000 : ℚ) < p := by exact_mod_cast hLarge p (mem_filter.mp hp).1
    exact div_nonneg (by linarith) (by linarith)
  · norm_num

private theorem correction {a e : ℕ} (ha : 24 ≤ a) (he : 2 ≤ e) :
    ((1 : ℚ) + 1 / (2 : ℚ)^a) * (1 + 1 / (257 : ℚ)^e) ≤
      (1 + 1 / (2 : ℚ)^24) * (1 + 1 / (257 : ℚ)^2) := by
  have h2 : (2 : ℚ)^24 ≤ (2 : ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have he' : (257 : ℚ)^2 ≤ (257 : ℚ)^e := pow_le_pow_right₀ (by norm_num) he
  have b2 := one_div_le_one_div_of_le (show (0 : ℚ) < 2^24 by positivity) h2
  have be := one_div_le_one_div_of_le (show (0 : ℚ) < 257^2 by positivity) he'
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

private theorem numericalContradiction :
    (1 + 1 / (2 : ℚ)^24) * (1 + 1 / (257 : ℚ)^2) * (1993/1000) *
      ((2503/2500) * (2501/2500)^5) < 2 := by norm_num

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen kernel_balance_one)
private theorem impossibleSupport
    {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (requiredP : required ⊆ P)
    (missing : 13 ∉ P ∧ 19 ∉ P ∧ 257 ∉ P)
    (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p)) :
    False := by
  classical
  let S := P.filter (fun p => p ≤ cutoff)
  let B := P.filter (fun p => ¬ p ≤ cutoff)
  let permitted := insert 257 S
  have subS : S ⊆ P := Finset.filter_subset _ _
  have subB : B ⊆ P := Finset.filter_subset _ _
  have capS : ∀ p ∈ S, p ≤ cutoff := fun p hp => (Finset.mem_filter.mp hp).2
  have capB : ∀ p ∈ B, cutoff < p := fun p hp => Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
  have permittedCore : ∀ p : ℕ, p.Prime → p ∣ 257^e → p ∈ ({257} : Finset ℕ) := by
    intro p pp dp
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 257)).mp (pp.dvd_of_dvd_pow dp))
  obtain ⟨closed, _, unique, _, _, square, _, _⟩ := facts prime permittedCore E
  have ordinaryClosed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P :=
    fun q qp q2 qc => closed q qp q2 (by simpa using qc)
  have ordinaryUnique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p + 1 → q ∣ r + 1 → p = r :=
    fun q qp q2 qc => unique q qp q2 (by simpa using qc)
  have ordinarySquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q * q ∣ p + 1 :=
    fun q qp q2 qc => square q qp q2 (by simpa using qc)
  have belongs (p : ℕ) (hp : p ∈ required) : p ∈ S := by
    have bound : ∀ p ∈ required, p ≤ cutoff := by decide
    exact Finset.mem_filter.mpr ⟨requiredP hp,bound p hp⟩
  have priS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => prime p (subS hp)
  have closedS : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S := by
    intro q qp q2 qc p hp qd
    have less : q < p :=
      child_lt (priS p hp).1 (priS p hp).2 (mem_ordinaryChildren.mpr ⟨qp,qd,q2,qc⟩)
    exact Finset.mem_filter.mpr ⟨ordinaryClosed q qp q2 qc p (subS hp) qd, less.le.trans (capS p hp)⟩
  have sup : S ⊆ allowed := fun p hp =>
    smallSupport_subset P prime missing ordinaryClosed ordinaryUnique ordinarySquare
      (requiredP (by decide : 5 ∈ required)) (requiredP (by decide : 61 ∈ required)) p (subS hp) (capS p hp)
  have threshold := prefixBound S priS closedS
    (fun q qp q2 qc p hp r hr => ordinaryUnique q qp q2 qc p (subS hp) r (subS hr)) belongs sup
  have splitProd (f : ℕ → ℕ) : ∏ p ∈ P, f p = (∏ p ∈ S, f p) * ∏ p ∈ B, f p :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ cutoff) f).symm
  let K := 257^e * ∏ p ∈ S, p
  let K' := (1+257^e) * ∏ p ∈ S, (p+1)
  have splitBalance : (2^a+1)*K'*(∏ p ∈ B, (p+1)) = 2^(a+1)*K*(∏ p ∈ B, p) := by
    rw [splitProd (fun p => p + 1), splitProd (fun p => p)] at E
    simpa only [K,K',id_eq,mul_assoc] using E
  have hK : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ permitted := by
    intro p pp pd
    rcases pp.dvd_mul.mp pd with core | product
    · have eq := Finset.mem_singleton.mp (permittedCore p pp core)
      simp [permitted,eq]
    · obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime (fun p : ℕ => p)).mp product
      have eq := (Nat.prime_dvd_prime_iff_eq pp (priS r hr).1).mp rd
      simp [permitted,eq,hr]
  have ppos (p : ℕ) (hp : p ∈ P) : 0 < p := (prime p hp).1.pos
  have hKpos : 0 < K := Nat.mul_pos (by positivity) (Finset.prod_pos fun p hp => ppos p (subS hp))
  have castBalance :
      ((2 : ℚ)^a+1)*(1+(257 : ℚ)^e)*(∏ p ∈ P, ((p:ℚ)+1)) =
        (2 : ℚ)^(a+1)*(257 : ℚ)^e*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) E
    push_cast at h
    exact h
  let C : ℚ := (1 + 1/(2:ℚ)^a) * (1 + 1/(257:ℚ)^e)
  have hFull : C * (∏ p ∈ P, weight p) = 2 := by
    rw [productWeights ppos]
    have hden : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp => by exact_mod_cast ppos p hp)
    have h2 : (2:ℚ)^a ≠ 0 := by positivity
    have he : (257:ℚ)^e ≠ 0 := by positivity
    dsimp only [C]
    field_simp [hden,h2,he]
    rw [pow_succ] at castBalance
    ring_nf at castBalance ⊢
    exact castBalance
  have Cge : 1 ≤ C := by
    apply one_le_mul_of_one_le_of_one_le
    · have h : (0 : ℚ) ≤ 1/(2:ℚ)^a := by positivity
      linarith
    · have h : (0 : ℚ) ≤ 1/(257:ℚ)^e := by positivity
      linarith
  have hSmall : (∏ p ∈ S, weight p) ≤ 2 := by
    calc
      _ ≤ ∏ p ∈ P, weight p :=
        Finset.prod_le_prod_of_subset_of_one_le subS
          (fun p _ => zero_le_one.trans (weight_at_least_one p))
          (fun p _ _ => weight_at_least_one p)
      _ ≤ C * (∏ p ∈ P, weight p) := by
        have hpos : 0 ≤ ∏ p ∈ P, weight p :=
          Finset.prod_nonneg fun p _ => (zero_le_one.trans (weight_at_least_one p))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right Cge hpos
      _ = 2 := hFull
  obtain ⟨smallRatio, smallRoots⟩ := threshold hSmall
  obtain ⟨L,Lsub,Lshape,lower⟩ := master_gen (fun p hp => prime p (subB hp)) hK hKpos splitBalance
    tailWeight
    (fun p hp => ⟨tail_at_least_weight (prime p (subB hp)).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ diff => (diff rfl).elim)
  have last : ∏ p ∈ L, tailWeight p ≤ (2503 : ℚ)/2500 * ((2501 : ℚ)/2500)^5 :=
    forestTail prime subS capS missing.2.2 (Lsub.trans subB) (fun p hp => capB p (Lsub hp))
      (fun p hp q qp q2 qd => Finset.mem_insert.mp (Lshape p hp q qp q2 qd))
      ordinaryUnique smallRoots
  have hquot : (K' : ℚ) / K = (1 + 1/(257:ℚ)^e) * ∏ p ∈ S, weight p := by
    have hprod : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp => by exact_mod_cast ppos p (subS hp))
    have hp : (257:ℚ)^e ≠ 0 := by positivity
    dsimp only [K,K']
    push_cast
    rw [productWeights (fun p hp => ppos p (subS hp))]
    field_simp [hp,hprod]
    ac_rfl
  rw [hquot, ← mul_assoc] at lower
  change 2 ≤ C * (∏ p ∈ S, weight p) * ∏ p ∈ L, tailWeight p at lower
  have sPos : 0 ≤ ∏ p ∈ S, weight p := Finset.prod_nonneg fun p _ =>
    zero_le_one.trans (weight_at_least_one p)
  have tailPos : 0 ≤ ∏ p ∈ L, tailWeight p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans ((weight_at_least_one p).trans
      (tail_at_least_weight (prime p (subB (Lsub hp))).1.two_le))
  have bound := mul_le_mul
    (mul_le_mul (correction ha he) smallRatio sPos (by positivity)) last tailPos (by positivity)
  exact (not_le_of_gt numericalContradiction) (lower.trans bound)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem unitaryImpossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (uniqueCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : 24 ≤ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h13 : ¬ 13 ∣ n) (h19 : ¬ 19 ∣ n) (h31 : 31 ∣ n) (h61 : 61 ∣ n) :
    False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have corePrime : Nat.Prime 257 := by norm_num
  obtain ⟨coreDiv, simple⟩ := simple_of_unique_repeated hn0 uniqueCore
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨corePrime,coreDiv,hn0⟩) (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({257} : Finset ℕ))
  have contains {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hc : p ≠ 257) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩,
      by simpa using hc⟩
  have divides {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have no257 : 257 ∉ P := by simp [P]
  have haveSmall : required ⊆ P := by
    intro p hp
    simp only [required,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact contains (by decide) (by decide) (by decide) h3
    · exact contains (by decide) (by decide) (by decide) h5
    · exact contains (by decide) (by decide) (by decide) h7
    · exact contains (by decide) (by decide) (by decide) h31
    · exact contains (by decide) (by decide) (by decide) h61
  have he : 2 ≤ n.factorization 257 :=
    (corePrime.pow_dvd_iff_le_factorization hn0).mp ((uniqueCore 257).mpr rfl).2.2
  have ha' : 24 ≤ n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two] using ha
  exact impossibleSupport hP haveSmall ⟨fun p => h13 (divides p), fun p => h19 (divides p), no257⟩ ha' he balance

end Core257Interval

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨23, ?_⟩
  intro n hn core _ ha h3 h5 h7 h13 h19 h31 h61 _ _
  exact (Core257Interval.unitaryImpossible hn core ha h3 h5 h7 h13 h19 h31 h61).elim
