import FormalConjectures.ErdosProblems.«413»
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The product of the prime exponents counts the squarefull divisors. -/

open Finset Filter Finsupp
open scoped Topology Classical

namespace OMA

def bv (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p, d.factorization p ≠ 1

theorem bp : bv 1 := by simp [bv]

theorem au {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    bv (a * b) ↔ bv a ∧ bv b := by
  unfold bv
  rw [and_iff_right ha, and_iff_right hb, and_iff_right (mul_ne_zero ha hb),
    Nat.factorization_mul_of_coprime h]
  simp only [Finsupp.add_apply]
  have hz (p : ℕ) : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra! hh
    have ha' : p ∈ a.primeFactors := by simpa [← Nat.support_factorization] using hh.1
    have hb' : p ∈ b.primeFactors := by simpa [← Nat.support_factorization] using hh.2
    exact Finset.disjoint_left.mp h.disjoint_primeFactors ha' hb'
  constructor
  · intro hh
    constructor <;> intro p hp
    · rcases hz p with hza | hzb
      · omega
      · exact hh p (by omega)
    · rcases hz p with hza | hzb
      · exact hh p (by omega)
      · omega
  · rintro ⟨h₁,h₂⟩ p
    rcases hz p with hza | hzb
    · simpa [hza] using h₂ p
    · simpa [hzb] using h₁ p

theorem ak {p k : ℕ} (hp : p.Prime) :
    bv (p ^ k) ↔ k ≠ 1 := by
  unfold bv
  rw [and_iff_right (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  constructor
  · intro h
    simpa using h p
  · intro hk q
    by_cases h : p = q
    · subst q
      simpa using hk
    · simp [h]

noncomputable def an : ArithmeticFunction ℕ := by
  classical
  exact ⟨fun d => if bv d then 1 else 0, by simp [bv]⟩

theorem ae (d : ℕ) :
    an d = (if bv d then 1 else 0) := by
  classical
  rfl

theorem af : an.IsMultiplicative := by
  classical
  refine ⟨by simp [ae, bp], ?_⟩
  intro a b hab
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hb : b = 0
  · subst b
    simp
  rw [ae, ae, ae,
    au hab ha hb]
  by_cases A : bv a <;> by_cases B : bv b <;> simp [A, B]

theorem ag {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (ArithmeticFunction.zeta * an) (p ^ k) = k := by
  classical
  rw [ArithmeticFunction.zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [ae, ak hp]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      decide
    · rw [Finset.sum_range_succ, ih (by omega)]
      simp [h]

theorem ab (m : ℕ) (hm : m ≠ 0) :
    Erdos413.expProd m = (m.divisors.filter bv).card := by
  classical
  let f : ArithmeticFunction ℕ := ArithmeticFunction.zeta * an
  have hf : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.mul af
  have hprod := Nat.multiplicative_factorization f
    (fun a b h => hf.map_mul_of_coprime h) hf.map_one hm
  have hcard : f m = (m.divisors.filter bv).card := by
    rw [ArithmeticFunction.zeta_mul_apply, Finset.card_filter]
    exact Finset.sum_congr rfl (fun d _ => ae d)
  rw [← hcard, hprod, Erdos413.expProd, Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact (ag (Nat.prime_of_mem_primeFactors (by simpa using hp))
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))).symm

theorem bj (d : ℕ) (hd : bv d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a ^ 2 * b ^ 3 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => exact (hd.1 rfl).elim
  | prime_pow p k hp =>
    have hk := (ak hp).mp hd
    by_cases h : k % 2 = 0
    · refine ⟨p ^ (k / 2), 1, pow_pos hp.pos _, by decide, ?_⟩
      rw [one_pow, mul_one, ← pow_mul]
      congr 1
      omega
    · refine ⟨p ^ ((k - 3) / 2), p, pow_pos hp.pos _, hp.pos, ?_⟩
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨ha', hb'⟩ := (au hab (by omega) (by omega)).mp hd
    obtain ⟨x, y, hx, hy, e⟩ := iha ha'
    obtain ⟨u, v, hu, hv, f⟩ := ihb hb'
    exact ⟨x * u, y * v, by positivity, by positivity, by rw [e, f]; ring⟩

end OMA

open Finset Filter
open scoped Topology

namespace OMA

noncomputable def bx (q n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ q

theorem bb (q n : ℕ) : 0 ≤ bx q n := by
  unfold bx
  positivity

theorem ar (q : ℕ) (hq : 1 < q) : Summable (bx q) := by
  unfold bx
  simpa [Nat.cast_add] using
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ q) 1).2
      (Real.summable_one_div_nat_pow.2 hq)

theorem ao {f g : ℕ → ℝ} (hf : Summable f)
    (hg : ∀ n, 0 ≤ g n) (h : ∀ n, f n ≤ g n - g (n + 1)) :
    (∑' n, f n) ≤ g 0 := by
  apply le_of_tendsto' hf.hasSum.tendsto_sum_nat
  intro n
  have hpartial (k : ℕ) : (∑ i ∈ range k, f i) ≤ g 0 - g k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [h k]
  linarith [hpartial n, hg n]

theorem bc (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  have hx' : 0 < x + 1 := by positivity
  calc
    1 / (x + 1)^2 ≤ 1 / (x * (x + 1)) := by
      gcongr
      nlinarith
    _ = 1 / x - 1 / (x + 1) := by field_simp; ring

theorem bl (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^3 ≤ (1 / 2) / x^2 - (1 / 2) / (x + 1)^2 := by
  have hx' : 0 < x + 1 := by positivity
  have heq : (1 / 2) / x^2 - (1 / 2) / (x + 1)^2 =
      (2*x + 1) / (2*x^2*(x + 1)^2) := by field_simp; ring
  rw [heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hf : 0 ≤ (x + 1)^2 * (3*x + 1) := by positivity
  nlinarith only [hf]

theorem am : (∑' n, bx 2 n) ≤ 33/20 := by
  have hs := ar 2 (by decide)
  rw [← hs.sum_add_tsum_nat_add 10]
  have ht := ao
    ((summable_nat_add_iff 10).2 hs)
    (g := fun n : ℕ => 1 / ((n : ℝ) + 10)) (by intro; positivity) (by
      intro n
      have h := bc ((n : ℝ) + 10) (by positivity)
      simpa [bx, Nat.cast_add, add_assoc, add_left_comm, add_comm] using h)
  have hb : (∑ i ∈ range 10, bx 2 i) + 1/10 ≤ (33/20 : ℝ) := by
    norm_num [Finset.sum_range_succ, bx]
  simp only [Nat.cast_zero, zero_add] at ht
  linarith

theorem ax : (∑' n, bx 3 n) ≤ 121/100 := by
  have hs := ar 3 (by decide)
  rw [← hs.sum_add_tsum_nat_add 4]
  have ht := ao
    ((summable_nat_add_iff 4).2 hs)
    (g := fun n : ℕ => (1 / 2) / ((n : ℝ) + 4)^2) (by intro; positivity) (by
      intro n
      have h := bl ((n : ℝ) + 4) (by positivity)
      simpa [bx, Nat.cast_add, add_assoc, add_left_comm, add_comm] using h)
  have hb : (∑ i ∈ range 4, bx 3 i) + 1/32 ≤ (121/100 : ℝ) := by
    norm_num [Finset.sum_range_succ, bx]
  norm_num at ht
  linarith

theorem ay : Summable (Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ))) ∧
    (∑' d, Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ)) d) ≤ 3993/2000 := by
  classical
  have hrepr (d : {d : ℕ // bv d}) :
      ∃ x : ℕ × ℕ, d.val = (x.1 + 1)^2 * (x.2 + 1)^3 := by
    obtain ⟨a,b,ha,hb,h⟩ := bj d.val d.property
    exact ⟨(a-1,b-1), by simp [Nat.sub_add_cancel (by omega : 1 ≤ a),
      Nat.sub_add_cancel (by omega : 1 ≤ b), h]⟩
  let e : {d : ℕ // bv d} → ℕ × ℕ := fun d => Classical.choose (hrepr d)
  have he (d : {d : ℕ // bv d}) := Classical.choose_spec (hrepr d)
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    exact (he a).trans ((congrArg (fun x : ℕ × ℕ => (x.1+1)^2 * (x.2+1)^3) hab).trans (he b).symm)
  let t : ℕ × ℕ → ℝ := fun x => bx 2 x.1 * bx 3 x.2
  have h₂ := ar 2 (by decide)
  have h₃ := ar 3 (by decide)
  have ht : Summable t := h₂.mul_of_nonneg h₃ (bb 2) (bb 3)
  have heq (d : {d : ℕ // bv d}) : t (e d) = 1 / (d.val : ℝ) := by
    have h : (d.val : ℝ) = ((e d).1 + 1 : ℝ)^2 * ((e d).2 + 1 : ℝ)^3 := by
      exact_mod_cast he d
    rw [h]
    simp [t, bx, mul_comm]
  have hsub : Summable (fun d : {d : ℕ // bv d} => 1 / (d.val : ℝ)) :=
    (ht.comp_injective hi).congr heq
  refine ⟨summable_subtype_iff_indicator.mp hsub, ?_⟩
  rw [← _root_.tsum_subtype]
  calc
    _ ≤ ∑' x, t x := hsub.tsum_le_tsum_of_inj e hi (fun x _ => by
      exact mul_nonneg (bb 2 _) (bb 3 _)) (fun d => (heq d).ge) ht
    _ = (∑' n, bx 2 n) * (∑' n, bx 3 n) :=
      (h₂.tsum_mul_tsum h₃ ht).symm
    _ ≤ 3993/2000 := by
      calc
        _ ≤ (33/20 : ℝ) * (121/100) := by
          exact mul_le_mul am ax (tsum_nonneg (bb 3))
            (by norm_num)
        _ = 3993/2000 := by norm_num

end OMA

open Finset Filter
open scoped Topology Classical

namespace OMA

noncomputable def bf (T m : ℕ) : ℕ :=
  ((Finset.Icc 1 T).filter fun d => bv d ∧ d ∣ m).card

theorem ap (T m : ℕ) (hm : 0 < m) :
    bf T m ≤ Erdos413.expProd m := by
  rw [ab m hm.ne']
  apply Finset.card_le_card
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2,hm.ne'⟩,h.1⟩

theorem al (m : ℕ) : bf 1 m = 1 := by
  unfold bf
  rw [Finset.Icc_self, Finset.filter_true_of_mem]
  · simp
  · intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    exact ⟨bp,one_dvd m⟩

theorem ac (T m : ℕ) : bf T m ≤ T := by
  exact (Finset.card_filter_le ..).trans (by simp)

theorem bq (T N m : ℕ) (hm : m ∈ Finset.Ico 1 N) :
    Erdos413.expProd m - bf T m =
      ((Finset.Ico (T+1) N).filter fun d => bv d ∧ d ∣ m).card := by
  have hm' := Finset.mem_Ico.mp hm
  have hm₀ : m ≠ 0 := by omega
  rw [ab m hm₀]
  let F := m.divisors.filter bv
  let G := (Finset.Icc 1 T).filter fun d => bv d ∧ d ∣ m
  have hsub : G ⊆ F := by
    intro d hd
    have h := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2,hm₀⟩,h.1⟩
  change F.card - G.card = _
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext d
  simp only [F,G,Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors,
    Finset.mem_Ico, Finset.mem_Icc]
  by_cases hg : bv d <;> by_cases hd : d ∣ m
  · have hp : 0 < d := Nat.pos_of_ne_zero hg.1
    have hle : d ≤ m := Nat.le_of_dvd (by omega) hd
    simp only [hg,hd,and_true,true_and]
    omega
  · simp [hd]
  · simp [hg]
  · simp [hg]

theorem aw (N d : ℕ) (hd : 0 < d) :
    (((Finset.Ico 1 N).filter fun m => d ∣ m).card : ℝ) ≤ N / (d : ℝ) := by
  have hc : ((Finset.Ico 1 N).filter fun m => d ∣ m).card ≤ N / d := by
    rw [← Finset.card_range (N / d)]
    refine Finset.card_le_card_of_injOn (fun m => m / d - 1) ?_ ?_
    · intro m hm
      have ⟨hr, hdvd⟩ := Finset.mem_filter.mp hm
      have ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hr
      have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
      have hq' : m / d ≤ N / d := Nat.div_le_div_right h₂.le
      apply Finset.mem_range.mpr
      change m / d - 1 < N / d
      omega
    · intro a ha b hb he
      have ⟨ha',hda⟩ := Finset.mem_filter.mp ha
      have ⟨hb',hdb⟩ := Finset.mem_filter.mp hb
      have ha₁ := (Finset.mem_Ico.mp ha').1
      have hb₁ := (Finset.mem_Ico.mp hb').1
      have ha₂ : 0 < a / d := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hd
      have hb₂ : 0 < b / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdb) hd
      have hf : a / d = b / d := by
        change a / d - 1 = b / d - 1 at he
        omega
      calc
        a = a / d * d := (Nat.div_mul_cancel hda).symm
        _ = b / d * d := by rw [hf]
        _ = b := Nat.div_mul_cancel hdb
  calc
    _ ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ N / (d : ℝ) := (le_div_iff₀ (by exact_mod_cast hd)).2 (by
      exact_mod_cast Nat.div_mul_le_self N d)

noncomputable abbrev bd (d : ℕ) : ℝ :=
  Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ)) d

theorem br (d : ℕ) : 0 ≤ bd d := by
  by_cases h : bv d <;> simp [bd, Set.indicator, h]

noncomputable def bw (T : ℕ) : ℝ :=
  ∑' d, bd (d + (T+1))

theorem az (T : ℕ) : 0 ≤ bw T :=
  tsum_nonneg (fun _ => br _)

theorem bm (T N : ℕ) :
    (∑ d ∈ Finset.Ico (T+1) N, bd d) ≤ bw T := by
  have hs := (summable_nat_add_iff (T+1)).2 ay.1
  calc
    _ = ∑ d ∈ range (N - (T+1)), bd (d + (T+1)) := by
      symm
      refine Finset.sum_bij (fun d _ => d + (T+1)) ?_ ?_ ?_ ?_
      · intro d hd
        have := Finset.mem_range.mp hd
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        omega
      · intro d hd
        have := Finset.mem_Ico.mp hd
        exact ⟨d-(T+1), Finset.mem_range.mpr (by omega), by omega⟩
      · simp
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => br _)

theorem bt (T N : ℕ) :
    (∑ m ∈ Finset.Ico 1 N, ((Erdos413.expProd m - bf T m : ℕ) : ℝ))
      ≤ (N : ℝ) * bw T := by
  calc
    _ = ∑ d ∈ Finset.Ico (T+1) N,
        (if bv d then (((Finset.Ico 1 N).filter fun m => d ∣ m).card : ℝ) else 0) := by
      calc
        _ = ∑ m ∈ Finset.Ico 1 N, ∑ d ∈ Finset.Ico (T+1) N,
            (if bv d ∧ d ∣ m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [bq T N m hm, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          split_ifs <;> simp
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d hd => ?_
          by_cases hg : bv d
          · simp only [hg, true_and, if_true, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            split_ifs <;> simp
          · simp [hg]
    _ ≤ ∑ d ∈ Finset.Ico (T+1) N, (N : ℝ) * bd d := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases h : bv d
      · simpa [h, bd, Set.indicator, div_eq_mul_inv] using
          aw N d (Nat.pos_of_ne_zero h.1)
      · simp [h, bd, Set.indicator]
    _ = (N : ℝ) * (∑ d ∈ Finset.Ico (T+1) N, bd d) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bm T N) (by positivity)

end OMA

open Finset Filter
open scoped Topology Classical

namespace OMA

noncomputable def bu (P : ℕ → Prop) (N : ℕ) : ℕ :=
  ((Finset.range N).filter P).card

theorem bo (P : ℕ → Prop) (N : ℕ) : bu P N ≤ N :=
  (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

theorem bh (P : ℕ → Prop) (a b : ℕ) :
    bu P (a + b) = bu P a + bu (fun n => P (n+a)) b := by
  simp only [bu, Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Nat.add_comm]

theorem bi (P : ℕ → Prop) {q : ℕ} (h : Function.Periodic P q) (k : ℕ) :
    bu P (k*q) = k * bu P q := by
  induction k with
  | zero => simp [bu]
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k*q), bh]
    rw [show (fun n => P (n+q)) = P from funext h, ih, Nat.succ_mul, add_comm]

theorem ai (P : ℕ → Prop) (B q : ℕ) (hq : 0 < q)
    (h : Function.Periodic (fun n => P (n+B)) q) :
    ∃ c : ℝ, Tendsto (fun n => (bu P n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  let Q : ℕ → Prop := fun n => P (n+B)
  let c : ℝ := (bu Q q : ℝ) / (q : ℝ)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast bo Q q)
  have hcq : (bu Q q : ℝ) = c * q := by
    dsimp [c]
    field_simp
  refine ⟨c, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, ((B : ℝ)+q) / (n : ℝ) < ε :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds hε)
  obtain ⟨L,hL⟩ := eventually_atTop.1 hsmall
  refine ⟨max L (B+1), fun n hn => ?_⟩
  have hnB : B ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := (n-B) / q
  let r := (n-B) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hk : k*q+r = n-B := by simpa [k,r,mul_comm] using Nat.div_add_mod (n-B) q
  have hsplit : B+(k*q+r) = n := by omega
  have hcount : bu P n = bu P B + k * bu Q q + bu Q r := by
    calc
      _ = bu P (B+(k*q+r)) := by rw [hsplit]
      _ = bu P B + bu Q (k*q+r) := bh _ _ _
      _ = _ := by
        rw [bh, bi Q h k, add_assoc]
        rw [show (fun n => Q (n + k*q)) = Q from funext (h.nat_mul k)]
  have hsplitR : (B : ℝ) + (k * q + r : ℝ) = n := by exact_mod_cast hsplit
  have hcountR : (bu P n : ℝ) =
      bu P B + (k : ℝ) * bu Q q + bu Q r := by
    exact_mod_cast hcount
  have herr : (bu P n : ℝ) - c * n =
      (bu P B : ℝ) + bu Q r - (c * B + c * r) := by
    rw [hcountR, hcq, ← hsplitR]
    ring
  have hBcnt : (bu P B : ℝ) ≤ B := by exact_mod_cast bo P B
  have hRcnt : (bu Q r : ℝ) ≤ r := by exact_mod_cast bo Q r
  have hr' : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  have hcb : c * (B : ℝ) ≤ B := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg B)
  have hcr : c * (r : ℝ) ≤ r := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg r)
  have habs : |(bu P n : ℝ) - c * n| ≤ B + q := by
    rw [herr, abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (bu P B),
      Nat.cast_nonneg (α := ℝ) (bu Q r), mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) B),
      mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) r)]
  rw [Real.dist_eq, show (bu P n : ℝ) / n - c = ((bu P n : ℝ) - c*n) / n by
    field_simp, abs_div, abs_of_pos hnR]
  exact (div_le_div_of_nonneg_right habs hnR.le).trans_lt (hL n (by omega))

def bs (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ m ∈ Finset.Ico 1 n, n < m + f m

theorem av (T : ℕ) :
    Function.Periodic (bf T) (Nat.factorial T) := by
  intro n
  unfold bf
  congr 1
  apply Finset.filter_congr
  intro d hd
  have ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
  have hdq : d ∣ Nat.factorial T := Nat.dvd_factorial (by omega) hd₂
  exact and_congr_right fun _ => (Nat.dvd_add_iff_left hdq).symm

theorem ad (T : ℕ) :
    Function.Periodic (fun n => bs (bf T) (n+(T+1))) (Nat.factorial T) := by
  let f := bf T
  let q := Nat.factorial T
  have hp : Function.Periodic f q := av T
  change ∀ i : ℕ, bs f (i+q+(T+1)) = bs f (i+(T+1))
  intro i
  set n := i+(T+1) with hn
  rw [show i+q+(T+1) = n+q by omega]
  apply propext
  constructor
  · rintro ⟨m, hm, hbad⟩
    have hm' := Finset.mem_Ico.mp hm
    have hmf := ac T m
    change f m ≤ T at hmf
    have hmq : q < m := by omega
    refine ⟨m-q, Finset.mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
    have he : m-q+q = m := by omega
    have hh := hp (m-q)
    rw [he] at hh
    omega
  · rintro ⟨m, hm, hbad⟩
    have hm' := Finset.mem_Ico.mp hm
    refine ⟨m+q, Finset.mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
    have hh := hp m
    omega

theorem bk (T : ℕ) :
    ∃ c : ℝ, Tendsto
      (fun n => (bu (bs (bf T)) n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  exact ai _ (T+1) (Nat.factorial T) (Nat.factorial_pos _) (ad T)

end OMA

open Finset Filter
open scoped Topology Classical

namespace OMA

theorem aj (T N : ℕ) :
    bu (bs (bf T)) N ≤ bu (bs Erdos413.expProd) N ∧
    ((bu (bs Erdos413.expProd) N -
      bu (bs (bf T)) N : ℕ) : ℝ) ≤ (N : ℝ) * bw T := by
  let a := (Finset.range N).filter (bs Erdos413.expProd)
  let b := (Finset.range N).filter (bs (bf T))
  have hab : b ⊆ a := by
    intro n hn
    obtain ⟨hN, m, hm, hmn⟩ := Finset.mem_filter.mp hn
    have hf := ap T m (by have := Finset.mem_Ico.mp hm; omega)
    exact Finset.mem_filter.mpr ⟨hN, m, hm, by omega⟩
  constructor
  · exact Finset.card_le_card hab
  change ((a.card - b.card : ℕ) : ℝ) ≤ _
  rw [← Finset.card_sdiff_of_subset hab]
  have hsub : a \ b ⊆ (Finset.Ico 1 N).biUnion (fun m =>
      Finset.Ico (m + bf T m) (m + Erdos413.expProd m)) := by
    intro n hn
    have ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN, m, hm, hmn⟩ := Finset.mem_filter.mp ha
    have hi := Finset.mem_Ico.mp hm
    have hN' := Finset.mem_range.mp hN
    have hn' : m + bf T m ≤ n := by
      by_contra! hh
      exact hb (Finset.mem_filter.mpr ⟨hN, m, hm, hh⟩)
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hi.1,hi.2.trans hN'⟩,
      Finset.mem_Ico.mpr ⟨hn',hmn⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ m ∈ Finset.Ico 1 N, ((Finset.Ico (m + bf T m) (m + Erdos413.expProd m)).card : ℝ) := by
      exact_mod_cast hcard
    _ = ∑ m ∈ Finset.Ico 1 N, ((Erdos413.expProd m - bf T m : ℕ) : ℝ) := by
      simp only [Nat.card_Ico, Nat.add_sub_add_left]
    _ ≤ _ := bt T N

noncomputable def bg (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  (bu (bs f) n : ℝ) / (n : ℝ)

theorem bn (T n : ℕ) :
    dist (bg Erdos413.expProd n) (bg (bf T) n) ≤
      bw T := by
  by_cases hn : n = 0
  · simp [hn, bg, az]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have ⟨h₁,h₂⟩ := aj T n
  have ha : (bu (bs (bf T)) n : ℝ) ≤
      (bu (bs Erdos413.expProd) n : ℝ) := by exact_mod_cast h₁
  rw [Nat.cast_sub h₁] at h₂
  unfold bg
  rw [Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ha) hn'.le)]
  exact (div_le_iff₀ hn').2 (by simpa [mul_comm] using h₂)

theorem be : Tendsto bw atTop (𝓝 0) := by
  let total : ℝ := ∑' d, bd d
  have ht : Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N+1), bd d)
      atTop (𝓝 total) :=
    (ay.1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h₀ : Tendsto (fun N : ℕ =>
      total - ∑ d ∈ Finset.range (N+1), bd d)
      atTop (𝓝 (total - total)) := tendsto_const_nhds.sub ht
  rw [sub_self] at h₀
  apply h₀.congr
  intro T
  have h := ay.1.sum_add_tsum_nat_add (T+1)
  dsimp [bw, total]
  linarith

theorem ba : ∃ c : ℝ, Tendsto (bg Erdos413.expProd) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  have h₄ : 0 < ε/4 := by linarith
  have hsmall := (be.eventually (gt_mem_nhds h₄)).exists
  obtain ⟨T,hT⟩ := hsmall
  obtain ⟨c,hc⟩ := bk T
  change Tendsto (bg (bf T)) atTop (𝓝 c) at hc
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hc (ε/4) h₄
  refine ⟨N, fun m hm n hn => ?_⟩
  let a := bg Erdos413.expProd
  let b := bg (bf T)
  change dist (a m) (a n) < ε
  have h₁ : dist (a m) (b m) < ε/4 := (bn T m).trans_lt hT
  have h₂ : dist (b n) (a n) < ε/4 := by rw [dist_comm]; exact (bn T n).trans_lt hT
  have h₃ : dist (b m) c < ε/4 := hN m hm
  have h₄' : dist c (b n) < ε/4 := by rw [dist_comm]; exact hN n hn
  linarith [dist_triangle (a m) (b m) (a n), dist_triangle (b m) c (a n),
    dist_triangle c (b n) (a n)]

theorem aq (n : ℕ) : bg Erdos413.expProd n ≤ 1993/2000 := by
  have htail : bw 1 ≤ 1993/2000 := by
    have he : (∑ d ∈ Finset.range (1+1), bd d) = 1 := by
      norm_num [Finset.sum_range_succ, bd, bv, Set.indicator]
    have h := ay.1.sum_add_tsum_nat_add (1+1)
    change (∑ d ∈ Finset.range (1+1), bd d) + bw 1 =
      (∑' d, bd d) at h
    rw [he] at h
    linarith [ay.2]
  have hzero : bg (bf 1) n = 0 := by
    have hh (x : ℕ) : ¬bs (bf 1) x := by
      rintro ⟨m,hm,hxm⟩
      rw [al] at hxm
      have := (Finset.mem_Ico.mp hm).2
      omega
    simp [bg, bu, hh]
  have h := (bn 1 n).trans htail
  rw [hzero, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h

theorem aa (n : ℕ) :
    Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n ↔
      ¬bs Erdos413.expProd n := by
  have hzero : Erdos413.expProd 0 = 1 := by simp [Erdos413.expProd]
  constructor
  · rintro h ⟨m,hm,hlt⟩
    have ha := h m (Finset.mem_Ico.mp hm).2
    change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n at ha
    exact (not_lt_of_ge (by exact_mod_cast ha : m + Erdos413.expProd m ≤ n)) hlt
  · intro h m hmn
    change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n
    by_cases hm : m = 0
    · subst m
      rw [hzero]
      exact_mod_cast (show 0 + 1 ≤ n by omega)
    · have ha : m + Erdos413.expProd m ≤ n := le_of_not_gt fun hlt =>
        h ⟨m,Finset.mem_Ico.mpr ⟨by omega,hmn⟩,hlt⟩
      exact_mod_cast ha

theorem ah (N : ℕ) (hN : 0 < N) :
    {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n}.partialDensity Set.univ N =
      1 - bg Erdos413.expProd N := by
  let b := (Finset.range N).filter (fun n => ¬ bs Erdos413.expProd n)
  have hB : ((b : Finset ℕ) : Set ℕ) =
      {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n} ∩ Set.Iio N := by
    ext n
    simp [b, aa, and_comm]
  have hb : b.card = N - bu (bs Erdos413.expProd) N := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.range N) (p := bs Erdos413.expProd)
    rw [Finset.card_range] at hsum
    unfold bu
    dsimp [b]
    omega
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← hB, Set.ncard_coe_finset,
    Nat.ncard_Iio, hb, Nat.cast_sub (bo _ _), sub_div, div_self (by exact_mod_cast hN.ne')]
  rfl

end OMA

open OMA

theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.hasPosDensity_barrier_expProd := by
  obtain ⟨c,hc⟩ := ba
  have hcb : c ≤ 1993/2000 :=
    le_of_tendsto' hc aq
  refine ⟨1-c, by linarith, ?_⟩
  have hlim : Tendsto (fun n => 1 - bg Erdos413.expProd n) atTop (𝓝 (1-c)) :=
    tendsto_const_nhds.sub hc
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  exact (ah n (by omega)).symm
