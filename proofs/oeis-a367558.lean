import OMAStatements.S_oeis_a367558
import Mathlib

namespace KnightPaths

open Finset Filter
open scoped Topology

abbrev Step := Fin 4
abbrev Point := ℤ × ℤ
abbrev Word (t : ℕ) := Fin t → Step

def vector : Step → Point := ![(-1,2), (2,-1), (1,2), (2,1)]

def height (i : Step) : ℕ := if i.val < 2 then 1 else 3

def level (z : Point) : ℤ := z.1+z.2

theorem vector_level (i : Step) : level (vector i) = (height i : ℤ) := by
  fin_cases i <;> decide

theorem height_bounds (i : Step) : 1 ≤ height i ∧ height i ≤ 3 := by
  fin_cases i <;> decide

def endpoint {t : ℕ} (word : Word t) : Point := ∑ i, vector (word i)

def wordHeight {t : ℕ} (word : Word t) : ℕ := ∑ i, height (word i)

theorem endpoint_level {t : ℕ} (word : Word t) : level (endpoint word) = wordHeight word := by
  simp only [level, endpoint, wordHeight, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  exact vector_level (word i)

theorem wordHeight_bounds {t : ℕ} (word : Word t) : t ≤ wordHeight word ∧ wordHeight word ≤ 3*t := by
  constructor
  · calc
      t = ∑ _ : Fin t, 1 := by simp
      _ ≤ wordHeight word := sum_le_sum fun i _ => (height_bounds (word i)).1
  · calc
      wordHeight word ≤ ∑ _ : Fin t, 3 := sum_le_sum fun i _ => (height_bounds (word i)).2
      _ = 3*t := by simp [mul_comm]

def diagonal (m : ℕ) : Point := (m,m)

def takeWord {t : ℕ} (word : Word t) (k : ℕ) (hk : k ≤ t) : Word k :=
  fun i => word ⟨i, i.isLt.trans_le hk⟩

def inBoard (m : ℕ) (z : Point) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ m ∧ z.2 ≤ m

instance (m : ℕ) (z : Point) : Decidable (inBoard m z) := by unfold inBoard; infer_instance

def onBoard {t : ℕ} (m : ℕ) (word : Word t) : Prop :=
  ∀ k : Fin (t+1), inBoard m (endpoint (takeWord word k.val (by omega)))

instance {t m : ℕ} (word : Word t) : Decidable (onBoard m word) := by unfold onBoard; infer_instance

def fixedBoardPaths (m t : ℕ) : Finset (Word t) :=
  univ.filter fun word => endpoint word = diagonal m ∧ onBoard m word

/-- Board width is `m+1`, and all paths have length at most `2*m`. -/
def count (m : ℕ) : ℕ := ∑ t ∈ range (2*m+1), (fixedBoardPaths m t).card

theorem path_length_bound {m t : ℕ} {word : Word t} (he : endpoint word = diagonal m) :
    t ≤ 2*m ∧ 2*m ≤ 3*t := by
  have hh := endpoint_level word
  rw [he] at hh
  have h : wordHeight word = 2*m := by
    simp only [level, diagonal] at hh
    omega
  exact h ▸ wordHeight_bounds word

noncomputable section

def probability (r : ℝ) (i : Step) : ℝ := r^height i

def weight {t : ℕ} (r : ℝ) (word : Word t) : ℝ := ∏ i, probability r (word i)

theorem weight_eq_pow {t : ℕ} (r : ℝ) (word : Word t) : weight r word = r^wordHeight word := by
  simp only [weight, wordHeight, probability, Finset.prod_pow_eq_pow_sum]

theorem weight_nonneg {t : ℕ} {r : ℝ} (hr : 0 ≤ r) (word : Word t) : 0 ≤ weight r word := by
  rw [weight_eq_pow]
  exact pow_nonneg hr _

theorem probability_sum {r : ℝ} (hr : 2*r+2*r^3 = 1) : ∑ i : Step, probability r i = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [probability, height]
  linarith

theorem total_weight {r : ℝ} (hr : 2*r+2*r^3 = 1) (t : ℕ) : ∑ word : Word t, weight r word = 1 := by
  have h := sum_prod_piFinset (ι := Fin t) (R := ℝ) (univ : Finset Step)
    (fun _ i => probability r i)
  simpa [weight, probability_sum hr] using h

def weightedBoard (r : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ range (2*m+1), ∑ word ∈ fixedBoardPaths m t, weight r word

theorem weightedBoard_eq (r : ℝ) (m : ℕ) : weightedBoard r m = r^(2*m)*(count m:ℝ) := by
  unfold weightedBoard count
  rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ _ ∈ fixedBoardPaths m t, r^(2*m) := by
      apply sum_congr rfl
      intro word hw
      have he := (mem_filter.mp hw).2.1
      have hh := endpoint_level word
      rw [he] at hh
      have h : wordHeight word = 2*m := by simp only [level, diagonal] at hh; omega
      rw [weight_eq_pow, h]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem exists_tilt : ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ 2*r+2*r^3=1 := by
  let f (x : ℝ) := 2*x+2*x^3
  have hc : Continuous f := by dsimp [f]; fun_prop
  have he : (1:ℝ) ∈ Set.Icc (f 0) (f (1/2)) := by norm_num [f]
  obtain ⟨r,⟨h0,h1⟩,hr⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    hc.continuousOn he
  refine ⟨r,lt_of_le_of_ne h0 ?_,lt_of_le_of_ne h1 ?_,hr⟩
  · intro h
    have hh : r=0 := h.symm
    norm_num [f,hh] at hr
  · intro h
    norm_num [f,h] at hr

theorem cubic_root {r : ℝ} (h0 : 0 < r) (hr : 2*r+2*r^3=1) :
    (r^2)⁻¹^3-4*(r^2)⁻¹^2-8*(r^2)⁻¹-4=0 := by
  have hs : 4*r^2*(1+r^2)^2=1 := by
    calc
      _ = (2*r+2*r^3)^2 := by ring
      _ = _ := by rw [hr]; norm_num
  apply (mul_right_inj' (show r^6 ≠ 0 by positivity)).mp
  field_simp [h0.ne']
  linear_combination -hs

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def fixedMass (r : ℝ) (t : ℕ) (z : Point) : ℝ :=
  ∑ word : Word t, if endpoint word = z then weight r word else 0

theorem fixedMass_nonneg {r : ℝ} (hr : 0 ≤ r) (t : ℕ) (z : Point) : 0 ≤ fixedMass r t z := by
  apply sum_nonneg
  intro w _
  split
  · exact weight_nonneg hr _
  · exact le_rfl

theorem fixedMass_zero_length (r : ℝ) (z : Point) : fixedMass r 0 z = if z=0 then 1 else 0 := by
  simp [fixedMass, endpoint, weight, eq_comm]

theorem fixedMass_zero_of_length (r : ℝ) {t : ℕ} {z : Point} (h : level z < t) : fixedMass r t z = 0 := by
  apply sum_eq_zero
  intro word _
  apply if_neg
  intro he
  have hlevel := endpoint_level word
  rw [he] at hlevel
  have hb := (wordHeight_bounds word).1
  omega

theorem endpoint_cons {t : ℕ} (i : Step) (word : Word t) :
    endpoint (Fin.cons i word) = vector i+endpoint word := by
  unfold endpoint
  rw [Fin.sum_univ_succ]
  simp

theorem weight_cons {t : ℕ} (r : ℝ) (i : Step) (word : Word t) :
    weight r (Fin.cons i word) = probability r i*weight r word := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp

theorem fixedMass_succ (r : ℝ) (t : ℕ) (z : Point) :
    fixedMass r (t+1) z = ∑ i : Step, probability r i*fixedMass r t (z-vector i) := by
  unfold fixedMass
  calc
    _ = ∑ c : Step × Word t,
        if endpoint (Fin.cons c.1 c.2) = z then weight r (Fin.cons c.1 c.2) else 0 := by
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t+1) => Step) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro word _
      simp only [endpoint_cons, weight_cons,
        show vector i+endpoint word = z ↔ endpoint word=z-vector i by rw [eq_sub_iff_add_eq, add_comm]]
      split <;> simp

def massThrough (r : ℝ) (z : Point) (T : ℕ) : ℝ := ∑ t ∈ range (T+1), fixedMass r t z

theorem massThrough_succ {r : ℝ} {z : Point} (hz : z ≠ 0) (T : ℕ) :
    massThrough r z (T+1) = ∑ i : Step, probability r i*massThrough r (z-vector i) T := by
  simp only [massThrough]
  rw [sum_range_succ', fixedMass_zero_length, if_neg hz, add_zero]
  simp only [fixedMass_succ]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

theorem massThrough_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (z : Point) (T : ℕ) :
    massThrough r z T ≤ 1 := by
  induction T generalizing z with
  | zero =>
    simp only [massThrough, zero_add, sum_range_one, fixedMass_zero_length]
    split <;> norm_num
  | succ T ih =>
    by_cases hz : z=0
    · subst z
      have hzero (t : ℕ) (_ : t ∈ range (T+1)) : fixedMass r (t+1) 0=0 :=
        fixedMass_zero_of_length r (by simp [level])
      rw [massThrough, sum_range_succ', sum_eq_zero hzero, fixedMass_zero_length]
      simp
    · rw [massThrough_succ hz]
      calc
        _ ≤ ∑ i : Step, probability r i := by
          apply sum_le_sum
          intro i _
          simpa only [mul_one, probability] using mul_le_mul_of_nonneg_left (ih (z-vector i))
            (pow_nonneg hr0 (height i))
        _ = _ := probability_sum hr

def walkMass (r : ℝ) (z : Point) : ℝ := massThrough r z (level z).toNat

theorem walkMass_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (z : Point) :
    walkMass r z ≤ 1 := massThrough_le_one hr0 hr _ _

theorem walkMass_padded {r : ℝ} (z : Point) (T : ℕ) (hT : (level z).toNat ≤ T) :
    walkMass r z = massThrough r z T := by
  unfold walkMass massThrough
  apply sum_subset (range_mono (by omega))
  intro t _ ht
  have ht' := Nat.le_of_not_lt (fun h => ht (mem_range.mpr h))
  apply fixedMass_zero_of_length
  omega

abbrev Symbol := AddMonoidAlgebra ℝ Point

def stepSymbol (r : ℝ) : Symbol := ∑ i : Step, AddMonoidAlgebra.single (vector i) (probability r i)

theorem fixedMass_coeff (r : ℝ) (t : ℕ) (z : Point) :
    (stepSymbol r ^ t).coeff z = fixedMass r t z := by
  simp only [stepSymbol, sum_pow', Fintype.piFinset_univ, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, fixedMass, endpoint, weight]
  apply sum_congr rfl
  intro word _
  split <;> simp_all

def countEndpoint (c : Step → ℕ) : Point := ∑ i, c i • vector i

def countMass (r : ℝ) (c : Step → ℕ) : ℝ :=
  (Nat.multinomial univ c:ℝ) * ∏ i, probability r i ^ c i

theorem fixedMass_counts (r : ℝ) (t : ℕ) (z : Point) :
    fixedMass r t z = ∑ c ∈ piAntidiag (univ : Finset Step) t,
      if countEndpoint c = z then countMass r c else 0 := by
  rw [← fixedMass_coeff, stepSymbol, sum_pow_eq_sum_piAntidiag]
  have hnsmul (n : ℕ) (f : Symbol) : (n • f).coeff = n • f.coeff :=
    map_nsmul AddMonoidAlgebra.coeffAddEquiv n f
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.prod_single, countEndpoint, countMass, ← nsmul_eq_mul,
    hnsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply sum_congr rfl
  intro c _
  split <;> simp_all [nsmul_eq_mul, eq_comm]

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Nat

noncomputable section

def lengthOf (c : Step → ℕ) : ℕ := ∑ i, c i

def countsThrough (T : ℕ) : Finset (Step → ℕ) :=
  (range (T+1)).biUnion (piAntidiag (univ : Finset Step))

theorem mem_countsThrough {T : ℕ} {c : Step → ℕ} : c ∈ countsThrough T ↔ lengthOf c ≤ T := by
  simp only [countsThrough, mem_biUnion, mem_range, mem_piAntidiag, mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨t,ht,hc⟩
    change lengthOf c = t at hc
    omega
  · intro h
    exact ⟨lengthOf c,by omega,rfl⟩

def endpointCounts (T : ℕ) (z : Point) : Finset (Step → ℕ) :=
  (countsThrough T).filter fun c => countEndpoint c = z

theorem level_countEndpoint (c : Step → ℕ) :
    level (countEndpoint c) = ∑ i, (c i:ℤ)*(height i:ℤ) := by
  simp only [level, countEndpoint, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change c i • (vector i).1 + c i • (vector i).2 = (c i:ℤ)*(height i:ℤ)
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_add]
  change (c i:ℤ)*level (vector i) = _
  rw [vector_level]

theorem length_bounds_counts (c : Step → ℕ) :
    (lengthOf c:ℤ) ≤ level (countEndpoint c) ∧ level (countEndpoint c) ≤ 3*(lengthOf c:ℤ) := by
  rw [level_countEndpoint]
  simp only [lengthOf, Nat.cast_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    have h : (1:ℤ) ≤ (height i:ℤ) := by exact_mod_cast (height_bounds i).1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (c i))
  · apply sum_le_sum
    intro i _
    have h : (height i:ℤ) ≤ 3 := by exact_mod_cast (height_bounds i).2
    simpa only [mul_comm (3:ℤ)] using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (c i))

theorem massThrough_counts (r : ℝ) (z : Point) (T : ℕ) :
    massThrough r z T = ∑ c ∈ endpointCounts T z, countMass r c := by
  simp only [massThrough, fixedMass_counts, endpointCounts, sum_filter, countsThrough]
  rw [sum_biUnion]
  intro t _ t' _ hne
  apply disjoint_left.mpr
  intro c h1 h2
  exact hne ((mem_piAntidiag.mp h1).1.symm.trans (mem_piAntidiag.mp h2).1)

theorem walkMass_counts (r : ℝ) (z : Point) (T : ℕ) (hT : (level z).toNat ≤ T) :
    walkMass r z = ∑ c ∈ endpointCounts T z, countMass r c := by
  rw [walkMass_padded z T hT, massThrough_counts]

theorem countMass_nonneg {r : ℝ} (hr : 0 ≤ r) (c : Step → ℕ) : 0 ≤ countMass r c := by
  unfold countMass probability
  positivity

theorem countMass_pos {r : ℝ} (hr : 0 < r) (c : Step → ℕ) : 0 < countMass r c := by
  unfold countMass probability
  exact mul_pos (by exact_mod_cast Nat.multinomial_pos (s:=univ) (f:=c))
    (prod_pos fun i _ => pow_pos (pow_pos hr _) _)

theorem countMass_total {r : ℝ} (hr : 2*r+2*r^3=1) (t : ℕ) :
    ∑ c ∈ piAntidiag (univ : Finset Step) t, countMass r c = 1 := by
  rw [show (∑ c ∈ piAntidiag (univ : Finset Step) t, countMass r c) =
    (∑ i : Step, probability r i)^t by symm; exact sum_pow_eq_sum_piAntidiag _ _ _]
  rw [probability_sum hr, one_pow]

def increment (c : Step → ℕ) (i : Step) : Step → ℕ := Function.update c i (c i+1)

theorem length_increment (c : Step → ℕ) (i : Step) : lengthOf (increment c i) = lengthOf c+1 := by
  unfold lengthOf increment
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have h := add_sum_erase (univ : Finset Step) c (mem_univ i)
  omega

theorem endpoint_increment (c : Step → ℕ) (i : Step) :
    countEndpoint (increment c i) = countEndpoint c+vector i := by
  unfold countEndpoint increment
  simp_rw [Function.apply_update (fun i n => n • vector i)]
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, add_nsmul, one_nsmul]
  rw [← add_sum_erase (univ : Finset Step) (fun j => c j • vector j) (mem_univ i)]
  abel

private theorem prod_factorial_increment (c : Step → ℕ) (i : Step) :
    (∏ j, (increment c i j)!) = (c i+1)*∏ j, (c j)! := by
  have hf : (fun j => (increment c i j)!) = Function.update (fun j => (c j)!) i ((c i+1)!) := by
    funext j
    exact Function.apply_update (fun _ : Step => Nat.factorial) c i (c i+1) j
  rw [hf]
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, Nat.factorial_succ]
  rw [mul_assoc, mul_prod_erase (univ : Finset Step) (fun j => (c j)!) (mem_univ i)]

private theorem probability_product_increment (r : ℝ) (c : Step → ℕ) (i : Step) :
    (∏ j, probability r j ^ increment c i j) = probability r i*∏ j, probability r j ^ c j := by
  unfold increment
  simp_rw [Function.apply_update (fun j n => probability r j ^ n)]
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, pow_succ', mul_assoc,
    mul_prod_erase (univ : Finset Step) (fun j => probability r j ^ c j) (mem_univ i)]

private theorem multinomial_increment (c : Step → ℕ) (i : Step) :
    (c i+1)*Nat.multinomial univ (increment c i) = (lengthOf c+1)*Nat.multinomial univ c := by
  let P := ∏ j, (c j)!
  have hP : 0 < P := by dsimp [P]; positivity
  have h₀ := Nat.multinomial_spec (s := (univ : Finset Step)) (f := c)
  have h₁ := Nat.multinomial_spec (s := (univ : Finset Step)) (f := increment c i)
  change P*Nat.multinomial univ c = (lengthOf c)! at h₀
  change _ = (lengthOf (increment c i))! at h₁
  rw [prod_factorial_increment, length_increment, Nat.factorial_succ, ← h₀] at h₁
  apply Nat.eq_of_mul_eq_mul_left hP
  dsimp [P] at h₁ ⊢
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h₁

theorem increment_identity (r : ℝ) (c : Step → ℕ) (i : Step) :
    ((c i:ℝ)+1)*countMass r (increment c i) =
      (((lengthOf c:ℝ)+1)*probability r i)*countMass r c := by
  have h : ((c i:ℝ)+1)*(Nat.multinomial univ (increment c i):ℝ) =
      ((lengthOf c:ℝ)+1)*(Nat.multinomial univ c:ℝ) := by
    exact_mod_cast multinomial_increment c i
  unfold countMass
  rw [probability_product_increment]
  linear_combination (probability r i*∏ j, probability r j^c j)*h

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Topology

noncomputable section

def moment (r : ℝ) (f : Step → ℝ) (u : ℝ) : ℝ := ∑ i, probability r i*Real.exp (u*f i)

theorem moment_pos {r : ℝ} (hr : 0 < r) (f : Step → ℝ) (u : ℝ) : 0 < moment r f u := by
  apply sum_pos
  · intro i _
    exact mul_pos (pow_pos hr _) (Real.exp_pos _)
  · exact ⟨0, mem_univ _⟩

theorem moment_lt_one {r : ℝ} (hr : 2*r+2*r^3=1) (f : Step → ℝ)
    (hmean : ∑ i, probability r i*f i < 0) : ∃ u : ℝ, 0 < u ∧ moment r f u < 1 := by
  have hd : HasDerivAt (moment r f) (∑ i, probability r i*f i) 0 := by
    unfold moment
    apply HasDerivAt.fun_sum
    intro i _
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (f i)).exp).const_mul (probability r i)
    simpa only [id_eq, zero_mul, Real.exp_zero, mul_one, one_mul] using h
  have hz : moment r f 0 = 1 := by simp [moment, probability_sum hr]
  have he := hd.tendsto_slope_zero_right.eventually_lt_const hmean
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨u,hu,hv⟩ := (hmem.and he).exists
  refine ⟨u,hu,?_⟩
  simp only [zero_add, hz, smul_eq_mul] at hv
  exact sub_neg.mp (neg_of_mul_neg_right hv (inv_pos.mpr hu).le)

def wordScore {t : ℕ} (f : Step → ℝ) (word : Word t) : ℝ := ∑ i, f (word i)

theorem word_exponential_sum (r : ℝ) (f : Step → ℝ) (u : ℝ) (t : ℕ) :
    ∑ word : Word t, weight r word*Real.exp (u*wordScore f word) = moment r f u ^ t := by
  simp only [wordScore, weight, mul_sum, Real.exp_sum, ← prod_mul_distrib]
  have h := sum_prod_piFinset (ι := Fin t) (R := ℝ) (univ : Finset Step)
    (fun _ i => probability r i*Real.exp (u*f i))
  simpa [moment] using h

theorem word_exponential_bound {r : ℝ} (hr : 0 ≤ r) {f : Step → ℝ} {u bound : ℝ}
    (hu : 0 ≤ u) {t : ℕ} (s : Finset (Word t)) (hs : ∀ w ∈ s, bound ≤ wordScore f w) :
    (∑ w ∈ s, weight r w) ≤ Real.exp (-u*bound)*moment r f u ^ t := by
  have he : 0 < Real.exp (u*bound) := Real.exp_pos _
  have hw : (∑ w ∈ s, weight r w)*Real.exp (u*bound) ≤ moment r f u ^ t := by
    rw [sum_mul, ← word_exponential_sum]
    calc
      _ ≤ ∑ w ∈ s, weight r w*Real.exp (u*wordScore f w) := by
        apply sum_le_sum
        intro w hw'
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs w hw') hu)) (weight_nonneg hr w)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro w _ _
        exact mul_nonneg (weight_nonneg hr w) (Real.exp_nonneg _)
  calc
    _ ≤ moment r f u ^ t / Real.exp (u*bound) := (le_div_iff₀ he).mpr hw
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

def countScore (f : Step → ℝ) (c : Step → ℕ) : ℝ := ∑ i, (c i:ℝ)*f i

theorem count_exponential_sum (r : ℝ) (f : Step → ℝ) (u : ℝ) (t : ℕ) :
    ∑ c ∈ piAntidiag (univ : Finset Step) t, countMass r c*Real.exp (u*countScore f c) =
      moment r f u ^ t := by
  rw [moment, sum_pow_eq_sum_piAntidiag]
  apply sum_congr rfl
  intro c _
  unfold countMass countScore
  rw [mul_sum, Real.exp_sum, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_pow, mul_left_comm u, Real.exp_nat_mul]

theorem count_tail_bound {r : ℝ} (hr : 0 ≤ r) {f : Step → ℝ} (u : ℝ) {t : ℕ}
    (s : Finset (Step → ℕ)) (hsubset : s ⊆ piAntidiag (univ : Finset Step) t)
    (hu : 0 ≤ u) (hs : ∀ c ∈ s, 0 ≤ countScore f c) :
    (∑ c ∈ s, countMass r c) ≤ moment r f u ^ t := by
  have hn (c : Step → ℕ) : 0 ≤ countMass r c := by
    unfold countMass probability
    positivity
  calc
    _ ≤ ∑ c ∈ s, countMass r c*Real.exp (u*countScore f c) := by
      apply sum_le_sum
      intro c hc
      exact le_mul_of_one_le_right (hn c) (Real.one_le_exp (mul_nonneg hu (hs c hc)))
    _ ≤ _ := by
      rw [← count_exponential_sum]
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro c _ _
      exact mul_nonneg (hn c) (Real.exp_nonneg _)

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def nearMean (r η : ℝ) (c : Step → ℕ) : Prop :=
  ∀ i, |(c i:ℝ)-probability r i*(lengthOf c:ℝ)| ≤ η*(lengthOf c:ℝ)

instance (r η : ℝ) (c : Step → ℕ) : Decidable (nearMean r η c) := by classical unfold nearMean; infer_instance

theorem probability_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (i : Step) :
    0 < probability r i ∧ r^3 ≤ probability r i ∧ probability r i ≤ 1 := by
  unfold probability
  refine ⟨pow_pos hr0 _,pow_le_pow_of_le_one hr0.le hr1 (height_bounds i).2,pow_le_one₀ hr0.le hr1⟩

theorem unit_compare {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hscale : 4*A*η ≤ (A-1)*r^3) (c : Step → ℕ) (hc : nearMean r η c)
    (hlarge : 1 ≤ η*(lengthOf c:ℝ)) (i : Step) :
    countMass r (increment c i) ≤ A*countMass r c ∧
      countMass r c ≤ A*countMass r (increment c i) := by
  let a : ℝ := (c i:ℝ)+1
  let b : ℝ := ((lengthOf c:ℝ)+1)*probability r i
  have hprob := probability_bounds hr0 hr1 i
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := mul_pos (by positivity) hprob.1
  have hdev : |a-b| ≤ 2*η*(lengthOf c:ℝ) := by
    have he : a-b=((c i:ℝ)-probability r i*(lengthOf c:ℝ))+(1-probability r i) := by
      dsimp [a,b]
      ring
    rw [he]
    have h := abs_add_le ((c i:ℝ)-probability r i*(lengthOf c:ℝ)) (1-probability r i)
    rw [abs_of_nonneg (sub_nonneg.mpr hprob.2.2)] at h
    linarith [hc i,hprob.1.le]
  have hy : r^3*(lengthOf c:ℝ) ≤ b := by
    calc
      _ ≤ probability r i*(lengthOf c:ℝ) := mul_le_mul_of_nonneg_right hprob.2.1 (Nat.cast_nonneg _)
      _ ≤ _ := by dsimp [b]; linarith [hprob.1.le]
  have hsafe : A*|a-b| ≤ (A-1)*b := by
    have h₁ := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α:=ℝ) (lengthOf c))
    have h₂ := mul_le_mul_of_nonneg_left hdev (lt_trans zero_lt_one hA).le
    have h₃ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hA.le)
    have h₄ : 0 ≤ A*|a-b| := mul_nonneg (lt_trans zero_lt_one hA).le (abs_nonneg _)
    linarith
  have hab : a ≤ A*b := by
    have h₁ := mul_le_mul_of_nonneg_right hA.le (abs_nonneg (a-b))
    linarith [(le_abs_self (a-b))]
  have hba : b ≤ A*a := by
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) (lt_trans zero_lt_one hA).le
    linarith
  have hstep : a*countMass r (increment c i) = b*countMass r c := increment_identity r c i
  constructor
  · apply le_of_mul_le_mul_left _ ha
    calc
      _ = b*countMass r c := hstep
      _ ≤ (A*a)*countMass r c := mul_le_mul_of_nonneg_right hba (countMass_nonneg hr0.le c)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hb
    calc
      _ = a*countMass r (increment c i) := hstep.symm
      _ ≤ (A*b)*countMass r (increment c i) :=
        mul_le_mul_of_nonneg_right hab (countMass_nonneg hr0.le _)
      _ = _ := by ring

theorem length_add (c extra : Step → ℕ) : lengthOf (c+extra) = lengthOf c+lengthOf extra := by
  simp [lengthOf,sum_add_distrib]

theorem coordinate_le_length (c : Step → ℕ) (i : Step) : c i ≤ lengthOf c := by
  exact single_le_sum (fun i _ => Nat.zero_le (c i)) (mem_univ i)

theorem nearMean_add {r η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hη : 0 ≤ η)
    {c extra : Step → ℕ} (hc : nearMean r (η/2) c)
    (he : (lengthOf extra:ℝ) ≤ η/4*(lengthOf c:ℝ)) : nearMean r η (c+extra) := by
  intro i
  rw [length_add]
  simp only [Pi.add_apply, Nat.cast_add]
  have hi : (extra i:ℝ) ≤ (lengthOf extra:ℝ) := by exact_mod_cast coordinate_le_length extra i
  have hp := probability_bounds hr0 hr1 i
  rw [show (c i:ℝ)+(extra i:ℝ)-probability r i*((lengthOf c:ℝ)+(lengthOf extra:ℝ)) =
    ((c i:ℝ)-probability r i*(lengthOf c:ℝ))+((extra i:ℝ)-probability r i*(lengthOf extra:ℝ)) by ring]
  have hb : |(extra i:ℝ)-probability r i*(lengthOf extra:ℝ)| ≤ 2*(lengthOf extra:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (extra i),
      mul_nonneg hp.1.le (Nat.cast_nonneg (α:=ℝ) (lengthOf extra)),
      mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (lengthOf extra)) hp.2.2]
  exact (abs_add_le _ _).trans (by linarith [hc i,mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (lengthOf extra))])

private def decrement (c : Step → ℕ) (i : Step) : Step → ℕ := Function.update c i (c i-1)

private theorem increment_decrement {c : Step → ℕ} {i : Step} (hi : 0 < c i) :
    increment (decrement c i) i = c := by
  funext j
  by_cases h : j=i
  · subst j
    simp [increment,decrement, Nat.sub_add_cancel hi]
  · simp [increment,decrement,Function.update_of_ne h]

theorem additions_compare {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hη : 0 ≤ η) (hscale : 4*A*η ≤ (A-1)*r^3)
    {c : Step → ℕ} (hc : nearMean r (η/2) c) (hlarge : 1 ≤ η*(lengthOf c:ℝ))
    {extra : Step → ℕ} (he : (lengthOf extra:ℝ) ≤ η/4*(lengthOf c:ℝ)) :
    countMass r (c+extra) ≤ A^(lengthOf extra)*countMass r c ∧
      countMass r c ≤ A^(lengthOf extra)*countMass r (c+extra) := by
  generalize hN : lengthOf extra = N
  induction N using Nat.strong_induction_on generalizing extra with
  | h N ih =>
    by_cases hN0 : N = 0
    · have heq : extra = 0 := by
        funext i
        have := coordinate_le_length extra i
        simp only [Pi.zero_apply]
        omega
      simp [heq,hN0]
    have hi : ∃ i, 0 < extra i := by
      by_contra! h
      have heq : extra = 0 := by funext i; exact Nat.eq_zero_of_le_zero (h i)
      exact hN0 (by simpa [heq,lengthOf] using hN.symm)
    obtain ⟨i,hi⟩ := hi
    let e := decrement extra i
    have hei : increment e i = extra := increment_decrement hi
    have hlen : lengthOf e+1=N := by rw [← length_increment, hei, hN]
    have he' : (lengthOf e:ℝ) ≤ η/4*(lengthOf c:ℝ) := by
      apply le_trans _ he
      exact_mod_cast (show lengthOf e ≤ lengthOf extra by omega)
    have hlarge' : 1 ≤ η*(lengthOf (c+e):ℝ) := by
      rw [length_add,Nat.cast_add]
      linarith [mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (lengthOf e))]
    have hstep : increment (c+e) i = c+extra := by
      rw [← hei]
      funext j
      by_cases hj : j=i
      · subst j
        simp [increment,Nat.add_assoc]
      · simp [increment,Function.update_of_ne hj]
    have hu := unit_compare hr0 hr1 hA hscale (c+e) (nearMean_add hr0 hr1 hη hc he') hlarge' i
    rw [hstep] at hu
    have hsmall := ih (lengthOf e) (by omega) he' rfl
    rw [← hlen,pow_succ]
    have hA0 : 0 ≤ A := by linarith
    constructor
    · exact hu.1.trans (by
        have h := mul_le_mul_of_nonneg_left hsmall.1 hA0
        simpa only [mul_assoc,mul_left_comm,mul_comm] using h)
    · refine hsmall.2.trans ?_
      have h := mul_le_mul_of_nonneg_left hu.2 (pow_nonneg hA0 (lengthOf e))
      simpa only [mul_assoc] using h

def countDistance (c d : Step → ℕ) : ℕ := ∑ i, ((c i-d i)+(d i-c i))

theorem coordinateDistance (c d : Step → ℕ) (i : Step) :
    (((c i-d i)+(d i-c i):ℕ):ℝ) = |(c i:ℝ)-(d i:ℝ)| := by
  rcases le_total (d i) (c i) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem countDistance_eq (c d : Step → ℕ) :
    (countDistance c d:ℝ) = ∑ i, |(c i:ℝ)-(d i:ℝ)| := by
  simp only [countDistance,Nat.cast_sum,coordinateDistance]

theorem countDistance_coordinate (c d : Step → ℕ) (i : Step) :
    |(c i:ℝ)-(d i:ℝ)| ≤ (countDistance c d:ℝ) := by
  rw [countDistance_eq]
  exact single_le_sum (fun j _ => abs_nonneg ((c j:ℝ)-(d j:ℝ))) (mem_univ i)

theorem countDistance_length (c d : Step → ℕ) :
    |(lengthOf c:ℝ)-(lengthOf d:ℝ)| ≤ (countDistance c d:ℝ) := by
  rw [countDistance_eq]
  simp only [lengthOf,Nat.cast_sum,← sum_sub_distrib]
  simpa only [Real.norm_eq_abs] using norm_sum_le (univ : Finset Step)
    (fun i => (c i:ℝ)-(d i:ℝ))

theorem nearby_compare {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hscale : 4*A*η ≤ (A-1)*r^3)
    {c d : Step → ℕ} (hc : nearMean r (η/4) c) (hlarge : 2 ≤ η*(lengthOf c:ℝ))
    (hdist : (countDistance c d:ℝ) ≤ η/32*(lengthOf c:ℝ)) :
    countMass r d ≤ A^countDistance c d*countMass r c ∧
      countMass r c ≤ A^countDistance c d*countMass r d := by
  have hl := abs_le.mp (countDistance_length c d)
  have hlower : (lengthOf c:ℝ)/2 ≤ (lengthOf d:ℝ) := by
    have hlt := mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α:=ℝ) (lengthOf c))
    linarith
  have hstrong : (15/16)*(lengthOf c:ℝ) ≤ (lengthOf d:ℝ) := by
    have hlt := mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α:=ℝ) (lengthOf c))
    linarith
  have hd : nearMean r (η/2) d := by
    intro i
    have hp := probability_bounds hr0 hr1 i
    have hcmp := countDistance_coordinate c d i
    have hmul : probability r i*|(lengthOf c:ℝ)-(lengthOf d:ℝ)| ≤ (countDistance c d:ℝ) :=
      (mul_le_of_le_one_left (abs_nonneg _) hp.2.2).trans (countDistance_length c d)
    have hdiff : (d i:ℝ)-probability r i*(lengthOf d:ℝ) =
        (-( (c i:ℝ)-(d i:ℝ)) + ((c i:ℝ)-probability r i*(lengthOf c:ℝ))) +
          probability r i*((lengthOf c:ℝ)-(lengthOf d:ℝ)) := by ring
    rw [hdiff]
    have H := abs_add_le (-( (c i:ℝ)-(d i:ℝ)) + ((c i:ℝ)-probability r i*(lengthOf c:ℝ)))
      (probability r i*((lengthOf c:ℝ)-(lengthOf d:ℝ)))
    rw [abs_mul,abs_of_nonneg hp.1.le] at H
    have H' := abs_add_le (-( (c i:ℝ)-(d i:ℝ))) ((c i:ℝ)-probability r i*(lengthOf c:ℝ))
    rw [abs_neg] at H'
    have hstrong' := mul_le_mul_of_nonneg_left hstrong hη
    linarith [hc i]
  let fromC := d-c
  let fromD := c-d
  have hLengths : lengthOf fromC+lengthOf fromD = countDistance c d := by
    simp [fromC,fromD,lengthOf,countDistance,sum_add_distrib,add_comm]
  have hSame : c+fromC = d+fromD := by
    funext i
    dsimp [fromC,fromD]
    omega
  have heC : (lengthOf fromC:ℝ) ≤ η/4*(lengthOf c:ℝ) := by
    have hLengthsR := congrArg (fun x : ℕ => (x:ℝ)) hLengths
    push_cast at hLengthsR
    linarith [Nat.cast_nonneg (α:=ℝ) (lengthOf fromD),
      mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (lengthOf c))]
  have heD : (lengthOf fromD:ℝ) ≤ η/4*(lengthOf d:ℝ) := by
    have hLengthsR := congrArg (fun x : ℕ => (x:ℝ)) hLengths
    push_cast at hLengthsR
    have h := mul_le_mul_of_nonneg_left hlower hη
    linarith [Nat.cast_nonneg (α:=ℝ) (lengthOf fromC),
      mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (lengthOf c))]
  have hc' : nearMean r (η/2) c := by
    intro i
    exact (hc i).trans (by linarith [mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (lengthOf c))])
  have hdlarge : 1 ≤ η*(lengthOf d:ℝ) := by
    have := mul_le_mul_of_nonneg_left hlower hη
    linarith
  have hcC := additions_compare hr0 hr1 hA hη hscale hc' (by linarith) heC
  have hcD := additions_compare hr0 hr1 hA hη hscale hd hdlarge heD
  rw [hSame] at hcC
  have hA0 : (0:ℝ) ≤ A := by linarith
  rw [← hLengths,pow_add]
  constructor
  · exact hcD.2.trans (by
      have h := mul_le_mul_of_nonneg_left hcC.1 (pow_nonneg hA0 (lengthOf fromD))
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h)
  · exact hcC.2.trans (by
      have h := mul_le_mul_of_nonneg_left hcD.1 (pow_nonneg hA0 (lengthOf fromC))
      simpa only [mul_assoc] using h)

end
end KnightPaths

namespace KnightPaths

open Finset Filter

noncomputable section

private theorem near_mode {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1)
    {t : ℕ} (ht : 0 < t) {c : Step → ℕ} (hc : lengthOf c=t)
    (hm : ∀ d : Step → ℕ, lengthOf d=t → countMass r d ≤ countMass r c) :
    ∀ j, |(c j:ℝ)-probability r j*(t:ℝ)| ≤ 3 := by
  have hprob (i : Step) : 0 < probability r i := pow_pos hr0 _
  have hi : ∃ i, probability r i*(t:ℝ) ≤ (c i:ℝ) := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (s:=(univ : Finset Step)) univ_nonempty (fun i _ => h i)
    rw [← sum_mul,probability_sum hr,one_mul,← Nat.cast_sum] at hs
    change (lengthOf c:ℝ) < t at hs
    rw [hc] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨i,hi⟩ := hi
  have hci : 0 < c i := by
    have h := (mul_pos (hprob i) (by exact_mod_cast ht)).trans_le hi
    exact_mod_cast h
  let e := Function.update c i (c i-1)
  have he : increment e i=c := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [increment,e,Nat.sub_add_cancel hci]
    · simp [increment,e,Function.update_of_ne hj]
  have ht' : lengthOf e+1=t := by rw [← length_increment,he,hc]
  have hlower (j : Step) : probability r j*(t:ℝ)-1 ≤ (c j:ℝ) := by
    by_cases hj : j=i
    · subst j
      linarith
    have hw := hm (increment e j) (by rw [length_increment,ht'])
    have hI := increment_identity r e i
    have hJ := increment_identity r e j
    have hcast : (lengthOf e:ℝ)+1=(t:ℝ) := by exact_mod_cast ht'
    have hcCast : (e i:ℝ)+1=(c i:ℝ) := by
      have hn : e i+1=c i := by simp [e,Nat.sub_add_cancel hci]
      exact_mod_cast hn
    have heJ : e j=c j := by simp [e,Function.update_of_ne hj]
    rw [he,hcast,hcCast] at hI
    rw [hcast,heJ] at hJ
    have hcross : ((c i:ℝ)*probability r j)*countMass r c =
        (((c j:ℝ)+1)*probability r i)*countMass r (increment e j) := by
      linear_combination probability r j*hI-probability r i*hJ
    have hmul := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by positivity : 0 ≤ (c j:ℝ)+1) (hprob i).le)
    rw [← hcross] at hmul
    have hjp := le_of_mul_le_mul_right hmul (countMass_pos hr0 c)
    have h := (mul_le_mul_of_nonneg_right hi (hprob j).le).trans hjp
    have h' : (probability r j*(t:ℝ))*probability r i ≤ ((c j:ℝ)+1)*probability r i := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    linarith [le_of_mul_le_mul_right h' (hprob i)]
  intro j
  apply abs_le.mpr
  refine ⟨by linarith [hlower j],?_⟩
  let S := (univ : Finset Step).erase j
  have hS : S.card = 3 := by simp [S,card_erase_of_mem]
  have hpSum := add_sum_erase (univ : Finset Step) (probability r) (mem_univ j)
  have hcSum : (c j:ℝ)+(∑ i ∈ S, (c i:ℝ)) = (t:ℝ) := by
    have h : c j+(∑ i ∈ S, c i) = t :=
      (add_sum_erase (univ : Finset Step) c (mem_univ j)).trans hc
    exact_mod_cast h
  rw [probability_sum hr] at hpSum
  have hlowerSum : (∑ i ∈ S, (probability r i*(t:ℝ)-1)) ≤ ∑ i ∈ S, (c i:ℝ) :=
    sum_le_sum (fun i _ => hlower i)
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, hS, Nat.cast_ofNat,mul_one] at hlowerSum
  change probability r j+∑ i ∈ S, probability r i = 1 at hpSum
  linarith [congrArg (fun v : ℝ => v*(t:ℝ)) hpSum]

private theorem a_mode {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) {t : ℕ} (ht : 0 < t) :
    ∃ c : Step → ℕ, lengthOf c=t ∧
      (∀ j, |(c j:ℝ)-probability r j*(t:ℝ)| ≤ 3) ∧
      1/((t:ℝ)+1)^4 ≤ countMass r c := by
  let S := piAntidiag (univ : Finset Step) t
  have hS : S.Nonempty := by
    refine ⟨fun i => if i=0 then t else 0,?_⟩
    simp [S,mem_piAntidiag,sum_ite_eq']
  obtain ⟨c,hc,hmax⟩ := exists_max_image S (countMass r) hS
  have hct : lengthOf c=t := (mem_piAntidiag.mp hc).1
  have hm (d : Step → ℕ) (hd : lengthOf d=t) : countMass r d ≤ countMass r c := by
    apply hmax d
    exact mem_piAntidiag.mpr ⟨hd,fun _ _ => mem_univ _⟩
  refine ⟨c,hct,near_mode hr0 hr ht hct hm,?_⟩
  let box := Fintype.piFinset (fun _ : Step => range (t+1))
  have hsub : S ⊆ box := by
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := (coordinate_le_length d i).trans_eq (mem_piAntidiag.mp hd).1
    exact mem_range.mpr (by omega)
  have hcard : S.card ≤ (t+1)^4 := by
    apply (card_le_card hsub).trans
    simp [box,Fintype.card_piFinset]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (1:ℝ) = ∑ d ∈ S, countMass r d := (countMass_total hr t).symm
    _ ≤ ∑ _d ∈ S, countMass r c := sum_le_sum (fun d hd => hmax d hd)
    _ = (S.card:ℝ)*countMass r c := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hd : (S.card:ℝ) ≤ ((t:ℝ)+1)^4 := by exact_mod_cast hcard
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (countMass_nonneg hr0.le c)

private theorem balanced_counts {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (m : ℕ) :
    ∃ c : Step → ℕ, countEndpoint c=diagonal m ∧
      (∀ i, |(c i:ℝ)-probability r i*(lengthOf c:ℝ)| ≤ 3) := by
  let s := r^3
  have hs0 : 0 < s := pow_pos hr0 _
  have hs1 : s < 1/2 := by have := pow_lt_pow_left₀ hr1 hr0.le (by decide : 3≠0); norm_num at this; linarith
  let x := s*(m:ℝ)/(r+3*s)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  let d := ⌊x⌋₊
  have hd : (d:ℝ) ≤ x := Nat.floor_le hx0
  have hdx : x < (d:ℝ)+1 := Nat.lt_floor_add_one x
  have hden : 0 < r+3*s := by positivity
  have hx : x*(r+3*s) = s*(m:ℝ) := by
    dsimp [x]
    field_simp [hden.ne']
  have hprod : (0:ℝ) ≤ r*x := mul_nonneg hr0.le hx0
  have hd3 : 3*d ≤ m := by
    have hd' : (3:ℝ)*(d:ℝ) ≤ m := by
      by_contra! h
      have H := mul_lt_mul_of_pos_left (h.trans_le (mul_le_mul_of_nonneg_left hd (by norm_num))) hs0
      nlinarith
    exact_mod_cast hd'
  let a := m-3*d
  let c : Step → ℕ := ![a,a,d,d]
  have he : a+3*d=m := Nat.sub_add_cancel hd3
  have hez : (a:ℤ)+3*(d:ℤ)=(m:ℤ) := by exact_mod_cast he
  have ht : lengthOf c=2*(a+d) := by simp [lengthOf,c,Fin.sum_univ_four]; omega
  have htm : (lengthOf c:ℝ)=2*((a:ℝ)+(d:ℝ)) := by exact_mod_cast ht
  have htm' : (lengthOf c:ℝ)=2*(m:ℝ)-4*(d:ℝ) := by
    have h : (a:ℝ)+3*(d:ℝ)=(m:ℝ) := by exact_mod_cast he
    linarith
  refine ⟨c,?_ ,?_⟩
  · apply Prod.ext <;> simp [countEndpoint,diagonal,c,vector,Fin.sum_univ_four] <;> omega
  · have hsDef : 2*r+2*s=1 := hr
    have hlong : (d:ℝ)-s*(lengthOf c:ℝ)=2*(r+3*s)*((d:ℝ)-x) := by
      rw [htm']
      linear_combination 2*hx-(d:ℝ)*hsDef
    have hld : |(d:ℝ)-s*(lengthOf c:ℝ)| ≤ 3 := by
      rw [hlong,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r+3*s))]
      have habs : |(d:ℝ)-x| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hd)]; linarith
      have H := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(r+3*s)) habs
      linarith
    have hshort : (a:ℝ)-r*(lengthOf c:ℝ)=-((d:ℝ)-s*(lengthOf c:ℝ)) := by
      rw [htm]
      linear_combination -((a:ℝ)+(d:ℝ))*hsDef
    have hsd : |(a:ℝ)-r*(lengthOf c:ℝ)| ≤ 3 := by rwa [hshort,abs_neg]
    intro i
    fin_cases i
    · simpa [c,probability,height] using hsd
    · simpa [c,probability,height] using hsd
    · simpa [c,probability,height,s] using hld
    · simpa [c,probability,height,s] using hld

theorem diagonal_lower {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∀ᶠ m : ℕ in atTop, 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4) ≤ walkMass r (diagonal m) := by
  let η := r^3/16
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    have := pow_le_one₀ hr0.le (by linarith : r ≤ 1) (n := 3)
    dsimp [η]
    linarith
  have hscale : 4*2*η ≤ (2-1)*r^3 := by dsimp [η]; linarith [pow_nonneg hr0.le 3]
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_ge_atTop (2400/η),eventually_ge_atTop (1:ℕ)] with m hm hm1
  obtain ⟨c,hc,hclose⟩ := balanced_counts hr0 hr1 hr m
  let t := lengthOf c
  have htBounds := length_bounds_counts c
  rw [hc] at htBounds
  have hlo : (m:ℝ) ≤ 3*(t:ℝ) := by
    simp only [level,diagonal] at htBounds
    have hh : m≤3*t := by dsimp [t]; omega
    exact_mod_cast hh
  have ht : 0 < t := by
    have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hz : 0 < (t:ℝ) := by linarith
    exact_mod_cast hz
  have htup : t ≤ 2*m := by
    simp only [level,diagonal] at htBounds
    dsimp [t]
    omega
  have hlarge : 800 ≤ η*(t:ℝ) := by
    have h := (div_le_iff₀ hη).mp hm
    have := mul_le_mul_of_nonneg_right hlo hη.le
    linarith
  obtain ⟨d,hdt,hmode,hmass⟩ := a_mode hr0 hr ht
  have hnear : nearMean r (η/4) c := by
    intro i
    exact (hclose i).trans (by linarith)
  have hdist : countDistance c d ≤ 24 := by
    have hpoint (i : Step) : |(c i:ℝ)-(d i:ℝ)| ≤ 6 := by
      have h := abs_sub_le (c i:ℝ) (probability r i*(t:ℝ)) (d i:ℝ)
      rw [abs_sub_comm (probability r i*(t:ℝ)) (d i:ℝ)] at h
      linarith [hmode i,hclose i]
    have h := sum_le_sum (s:=(univ : Finset Step)) (fun i _ => hpoint i)
    rw [← countDistance_eq] at h
    norm_num at h
    exact_mod_cast h
  have hdist' : (countDistance c d:ℝ) ≤ η/32*(t:ℝ) := by
    have h : (countDistance c d:ℝ) ≤ 24 := by exact_mod_cast hdist
    linarith
  have hC := (nearby_compare hr0 (by linarith) (by norm_num : (1:ℝ)<2)
    hη.le hη1 hscale hnear (by linarith) hdist').1
  have hbound : 1/((t:ℝ)+1)^4 ≤ (2:ℝ)^24*countMass r c := by
    refine hmass.trans (hC.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdist) (countMass_nonneg hr0.le c)
  have hMass : countMass r c ≤ walkMass r (diagonal m) := by
    rw [walkMass_counts r _ (2*m) (by simp [diagonal,level]; omega)]
    exact single_le_sum (fun x _ => countMass_nonneg hr0.le x)
      (mem_filter.mpr ⟨mem_countsThrough.mpr htup,hc⟩)
  have hpow : ((t:ℝ)+1)^4 ≤ (2*(m:ℝ)+1)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    have := (show (t:ℝ) ≤ 2*(m:ℝ) by exact_mod_cast htup)
    linarith
  have hden : 0 < (2:ℝ)^24 := by positivity
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^24*(2*(m:ℝ)+1)^4)).mpr
  have h₁ := (div_le_iff₀ (by positivity : 0 < ((t:ℝ)+1)^4)).mp hbound
  refine h₁.trans ?_
  have h₂ := mul_le_mul hMass hpow (by positivity : 0 ≤ ((t:ℝ)+1)^4)
    ((countMass_nonneg hr0.le c).trans hMass)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left h₂ hden.le

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

private def signed (b : Bool) : ℝ := if b then 1 else -1

private def countTest (r η : ℝ) (key : Step × Bool) (j : Step) : ℝ :=
  signed key.2*((if j=key.1 then (1:ℝ) else 0)-probability r key.1)-η

private theorem count_test_mean {r : ℝ} (hr : 2*r+2*r^3=1) (η : ℝ) (key : Step × Bool) :
    ∑ j, probability r j*countTest r η key j = -η := by
  have hterm (j : Step) : probability r j*countTest r η key j =
      signed key.2*(if j=key.1 then probability r j else 0)-
        (signed key.2*probability r key.1+η)*probability r j := by
    unfold countTest
    split <;> ring
  simp only [hterm,sum_sub_distrib,← mul_sum,probability_sum hr,mul_one]
  rw [sum_ite_eq']
  simp

private theorem count_test_value (r η : ℝ) (key : Step × Bool) (c : Step → ℕ) :
    countScore (countTest r η key) c =
      signed key.2*((c key.1:ℝ)-probability r key.1*(lengthOf c:ℝ))-η*(lengthOf c:ℝ) := by
  have hterm (j : Step) : (c j:ℝ)*countTest r η key j =
      signed key.2*(if j=key.1 then (c j:ℝ) else 0)-
        (signed key.2*probability r key.1+η)*(c j:ℝ) := by
    unfold countTest
    split <;> ring
  simp only [countScore,hterm,sum_sub_distrib,← mul_sum,lengthOf,Nat.cast_sum]
  rw [sum_ite_eq']
  simp
  ring

private theorem exists_positive_test {r η : ℝ} {c : Step → ℕ} (hc : ¬ nearMean r η c) :
    ∃ key : Step × Bool, 0 ≤ countScore (countTest r η key) c := by
  unfold nearMean at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  by_cases h : probability r i*(lengthOf c:ℝ) ≤ (c i:ℝ)
  · refine ⟨(i,true),?_⟩
    rw [count_test_value]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    change 0 ≤ (1:ℝ)*((c i:ℝ)-probability r i*(lengthOf c:ℝ))-η*(lengthOf c:ℝ)
    linarith
  · refine ⟨(i,false),?_⟩
    rw [count_test_value]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hi
    change 0 ≤ (-1:ℝ)*((c i:ℝ)-probability r i*(lengthOf c:ℝ))-η*(lengthOf c:ℝ)
    linarith

theorem bad_counts_bound {r η : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) (hη : 0 < η) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧ ∀ t : ℕ,
      (∑ c ∈ (piAntidiag (univ : Finset Step) t).filter (fun c => ¬nearMean r η c), countMass r c)
        ≤ 8*rate^t := by
  classical
  have hs (key : Step × Bool) : ∃ u : ℝ, 0 < u ∧ moment r (countTest r η key) u < 1 := by
    apply moment_lt_one hr
    rw [count_test_mean hr]
    linarith
  choose u hu hu1 using hs
  let M : Step × Bool → ℝ := fun key => moment r (countTest r η key) (u key)
  let rate := (univ : Finset (Step × Bool)).sup' univ_nonempty M
  have hM (key : Step × Bool) : M key ≤ rate := le_sup' M (mem_univ key)
  have hp (key : Step × Bool) : 0 < M key := moment_pos hr0 _ _
  have hrate0 : 0 < rate := (hp (0,false)).trans_le (hM _)
  have hrate1 : rate < 1 := (sup'_lt_iff univ_nonempty).mpr (fun key _ => hu1 key)
  refine ⟨rate,hrate0,hrate1,?_⟩
  intro t
  let S := piAntidiag (univ : Finset Step) t
  calc
    _ ≤ ∑ c ∈ S, ∑ key : Step × Bool,
          if 0 ≤ countScore (countTest r η key) c then countMass r c else 0 := by
      change (∑ c ∈ S.filter (fun c => ¬nearMean r η c), countMass r c) ≤ _
      rw [sum_filter]
      apply sum_le_sum
      intro c _
      by_cases hnear : nearMean r η c
      · rw [if_neg (not_not.mpr hnear)]
        apply sum_nonneg
        intro key _
        split <;> first | exact countMass_nonneg hr0.le c | exact le_rfl
      · rw [if_pos hnear]
        obtain ⟨key,hkey⟩ := exists_positive_test hnear
        have h := single_le_sum (s := (univ : Finset (Step × Bool)))
          (f := fun key => if 0 ≤ countScore (countTest r η key) c then countMass r c else 0)
          (fun j _ => by split <;> first | exact countMass_nonneg hr0.le c | exact le_rfl)
          (mem_univ key)
        simpa only [if_pos hkey] using h
    _ = ∑ key : Step × Bool, ∑ c ∈ S.filter (fun c => 0 ≤ countScore (countTest r η key) c),
          countMass r c := by simp only [sum_filter]; exact sum_comm
    _ ≤ ∑ key : Step × Bool, rate^t := by
      apply sum_le_sum
      intro key _
      apply le_trans (count_tail_bound hr0.le (u key) _ (filter_subset _ _) (hu key).le ?_)
        (pow_le_pow_left₀ (hp key).le (hM key) _)
      intro c hc
      exact (mem_filter.mp hc).2
    _ = _ := by simp [Fintype.card_prod]

end
end KnightPaths

namespace KnightPaths

open Finset Filter

noncomputable section

def countShift (u v : ℤ) : Step → ℤ := ![-(u+v),-(u+v),v,u]

def shiftCost (u v : ℤ) : ℕ := ∑ i, (countShift u v i).natAbs

theorem shiftCost_bound (u v : ℤ) : shiftCost u v ≤ 3*(u.natAbs+v.natAbs) := by
  simp [shiftCost,countShift,Fin.sum_univ_four]
  have := Int.natAbs_add_le u v
  omega

theorem shiftCost_neg (u v : ℤ) : shiftCost (-u) (-v) = shiftCost u v := by
  have h : -u + -v = -(u+v) := by ring
  simp [shiftCost,countShift,Fin.sum_univ_four,h]
  have h' : -v + -u = -(u+v) := by ring
  rw [h',Int.natAbs_neg]

def translateCounts (u v : ℤ) (c : Step → ℕ) : Step → ℕ :=
  fun i => ((c i:ℤ)+countShift u v i).toNat

theorem translateCounts_apply {u v : ℤ} {c : Step → ℕ} (i : Step)
    (h : 0 ≤ (c i:ℤ)+countShift u v i) :
    (translateCounts u v c i:ℤ)=(c i:ℤ)+countShift u v i := Int.toNat_of_nonneg h

theorem translateCounts_endpoint {u v : ℤ} {c : Step → ℕ}
    (h : ∀ i, 0 ≤ (c i:ℤ)+countShift u v i) :
    countEndpoint (translateCounts u v c) = countEndpoint c+(u,v) := by
  have he (i : Step) : translateCounts u v c i • vector i = c i • vector i+countShift u v i • vector i := by
    rw [← natCast_zsmul,translateCounts_apply i (h i),add_zsmul,natCast_zsmul]
  simp only [countEndpoint,he,sum_add_distrib]
  congr 1
  apply Prod.ext <;> simp [countShift, vector, Fin.sum_univ_four] <;> ring

theorem translateCounts_distance {u v : ℤ} {c : Step → ℕ}
    (h : ∀ i, 0 ≤ (c i:ℤ)+countShift u v i) :
    countDistance c (translateCounts u v c) = shiftCost u v := by
  unfold countDistance shiftCost
  apply sum_congr rfl
  intro i _
  let d := translateCounts u v c i
  have he : (d:ℤ)-(c i:ℤ)=countShift u v i := by
    dsimp [d]
    rw [translateCounts_apply i (h i)]
    ring
  change (c i-d)+(d-c i) = _
  rw [← he]
  rcases le_total (c i) d with h' | h'
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h',Nat.sub_eq_zero_of_le h',zero_add]
  · rw [Int.natAbs_natCast_sub_natCast_of_le h',Nat.sub_eq_zero_of_le h',add_zero]

private theorem bad_endpoint_bound {r η rate : ℝ} (hr0 : 0 ≤ r) (hrate0 : 0 < rate) (hrate1 : rate < 1)
    (hbad : ∀ t : ℕ,
      (∑ c ∈ (piAntidiag (univ : Finset Step) t).filter (fun c => ¬nearMean r η c), countMass r c) ≤ 8*rate^t)
    {z : Point} {m : ℕ} (hm : (m:ℤ) ≤ level z) (hmlarge : 12 ≤ m) :
    (∑ c ∈ (endpointCounts (4*m) z).filter (fun c => ¬nearMean r η c), countMass r c) ≤
      8*(((4*m:ℕ):ℝ)+1)*(rate^(1/4:ℝ))^m := by
  have hdisj : ((range (4*m+1)) : Set ℕ).PairwiseDisjoint (piAntidiag (univ : Finset Step)) := by
    intro t _ t' _ hne
    apply disjoint_left.mpr
    intro c hc hc'
    exact hne ((mem_piAntidiag.mp hc).1.symm.trans (mem_piAntidiag.mp hc').1)
  have hsum :
      (∑ c ∈ (endpointCounts (4*m) z).filter (fun c => ¬ nearMean r η c), countMass r c) =
        ∑ t ∈ range (4*m+1),
          ∑ c ∈ (piAntidiag (univ : Finset Step) t).filter
            (fun c => countEndpoint c=z ∧ ¬nearMean r η c), countMass r c := by
    rw [endpointCounts,filter_filter,countsThrough,filter_biUnion]
    rw [sum_biUnion]
    intro t ht t' ht' hne
    exact (hdisj ht ht' hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [hsum]
  have htp (t : ℕ) (ht : m/3≤t) : rate^t ≤ (rate^(1/4:ℝ))^m := by
    rw [← Real.rpow_natCast rate,← Real.rpow_natCast (rate^(1/4:ℝ)),← Real.rpow_mul hrate0.le]
    apply Real.rpow_le_rpow_of_exponent_ge hrate0 hrate1.le
    have h : m ≤ 4*t := by omega
    have h' : (m:ℝ) ≤ 4*(t:ℝ) := by exact_mod_cast h
    linarith
  calc
    _ ≤ ∑ _ ∈ range (4*m+1), 8*(rate^(1/4:ℝ))^m := by
      apply sum_le_sum
      intro t _
      by_cases ht : m/3≤t
      · apply le_trans _ (mul_le_mul_of_nonneg_left (htp t ht) (by norm_num))
        apply le_trans _ (hbad t)
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc
          have h := mem_filter.mp hc
          exact mem_filter.mpr ⟨h.1,h.2.2⟩
        · intro c _ _
          exact countMass_nonneg hr0 c
      · have hemp : ((piAntidiag (univ : Finset Step) t).filter
            (fun c => countEndpoint c=z ∧ ¬nearMean r η c)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro c hc
          have he := (mem_filter.mp hc).2.1
          have hl : lengthOf c=t := (mem_piAntidiag.mp (mem_filter.mp hc).1).1
          have hb := (length_bounds_counts c).2
          rw [he,hl] at hb
          omega
        rw [hemp,sum_empty]
        positivity
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem walk_transport {r A : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) :
    ∃ κ rate : ℝ, 0 < κ ∧ 0 < rate ∧ rate < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (z : Point) (u v : ℤ),
        (m:ℤ) ≤ level z → level z ≤ 4*(m:ℤ) → level (z+(u,v)) ≤ 4*(m:ℤ) →
          (shiftCost u v:ℝ) ≤ κ*(m:ℝ) →
        walkMass r z ≤ A^shiftCost u v*walkMass r (z+(u,v)) + 8*(4*(m:ℝ)+1)*rate^m := by
  let η := min ((r^3)/4) ((A-1)*r^3/(8*A))
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η ≤ r^3/4 := min_le_left _ _
  have hηA : η ≤ (A-1)*r^3/(8*A) := min_le_right _ _
  have hscale : 4*A*η ≤ (A-1)*r^3 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*A)).mp hηA
    nlinarith [mul_nonneg (mul_nonneg hA0.le hη.le) (by norm_num : (0:ℝ) ≤ 4)]
  have hη1 : η ≤ 1 := by
    have := pow_le_one₀ hr0.le (by linarith : r ≤ 1) (n := 3)
    linarith
  obtain ⟨ρ,hρ0,hρ1,hbad⟩ := bad_counts_bound hr0 hr (show 0 < η/4 by positivity)
  let rate := ρ^(1/4:ℝ)
  let κ := η/96
  refine ⟨κ,rate,by positivity,Real.rpow_pos_of_pos hρ0 _,Real.rpow_lt_one hρ0.le hρ1 (by norm_num),?_⟩
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (12:ℕ), hnat.eventually_ge_atTop (6/η)] with m hmlarge hm z u v hz hzup hzu hcost
  let T := 4*m
  let S := (endpointCounts T z).filter (nearMean r (η/4))
  let B := (endpointCounts T z).filter (fun c => ¬ nearMean r (η/4) c)
  let U := endpointCounts T (z+(u,v))
  have hpad : (level z).toNat ≤ T := by dsimp [T]; omega
  have hpad' : (level (z+(u,v))).toNat ≤ T := by dsimp [T]; omega
  have hbad' : (∑ c ∈ B, countMass r c) ≤ 8*(4*(m:ℝ)+1)*rate^m := by
    simpa only [B,T,rate,Nat.cast_mul,Nat.cast_ofNat] using
      bad_endpoint_bound hr0.le hρ0 hρ1 hbad hz hmlarge
  have hcentral (c : Step → ℕ) (hc : c∈S) :
      (∀ i, 0 ≤ (c i:ℤ)+countShift u v i) ∧
      countMass r c ≤ A^shiftCost u v*countMass r (translateCounts u v c) := by
    have hNear := (mem_filter.mp hc).2
    have hEq := (mem_filter.mp (mem_filter.mp hc).1).2
    have hL := (length_bounds_counts c).2
    rw [hEq] at hL
    have hLr : (m:ℝ) ≤ 3*(lengthOf c:ℝ) := by
      exact_mod_cast (show m ≤ 3*lengthOf c by omega)
    have hcost' : (shiftCost u v:ℝ) ≤ η/32*(lengthOf c:ℝ) := by
      dsimp [κ] at hcost
      have := mul_le_mul_of_nonneg_right hLr hη.le
      linarith
    have hnon (i : Step) : 0 ≤ (c i:ℤ)+countShift u v i := by
      have hi := (abs_le.mp (hNear i)).1
      have hp := (probability_bounds hr0 (by linarith) i).2.1
      have hL0 : (0:ℝ) ≤ lengthOf c := Nat.cast_nonneg _
      have hnat : (countShift u v i).natAbs ≤ shiftCost u v :=
        single_le_sum (fun j _ => Nat.zero_le (countShift u v j).natAbs) (mem_univ i)
      have habs : -((countShift u v i).natAbs:ℤ) ≤ countShift u v i := by
        have h := neg_le_abs (countShift u v i)
        rw [Int.abs_eq_natAbs] at h
        omega
      have habs' : -((countShift u v i).natAbs:ℝ) ≤ ((countShift u v i):ℝ) := by exact_mod_cast habs
      have hnat' : ((countShift u v i).natAbs:ℝ) ≤ shiftCost u v := by exact_mod_cast hnat
      have hcr : 0 ≤ (c i:ℝ)+((countShift u v i):ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hp hL0,mul_le_mul_of_nonneg_right hηr hL0]
      exact_mod_cast hcr
    refine ⟨hnon,?_⟩
    have hsize : 2 ≤ η*(lengthOf c:ℝ) := by
      have H := (div_le_iff₀ hη).mp hm
      have := mul_le_mul_of_nonneg_right hLr hη.le
      linarith
    have hh := (nearby_compare hr0 (by linarith) hA hη.le hη1 hscale hNear hsize
      (show (countDistance c (translateCounts u v c):ℝ) ≤ _ by
        rwa [translateCounts_distance hnon])).2
    rwa [translateCounts_distance hnon] at hh
  have hinj : Set.InjOn (translateCounts u v) (↑S : Set (Step → ℕ)) := by
    intro c hc d hd he
    funext i
    have h := congrArg (fun f : Step → ℕ => (f i:ℤ)) he
    rw [translateCounts_apply i ((hcentral c hc).1 i),
      translateCounts_apply i ((hcentral d hd).1 i)] at h
    omega
  have hsub : S.image (translateCounts u v) ⊆ U := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    have he : countEndpoint (translateCounts u v c)=z+(u,v) := by
      rw [translateCounts_endpoint (hcentral c hc).1, (mem_filter.mp (mem_filter.mp hc).1).2]
    have ht := (length_bounds_counts (translateCounts u v c)).1
    rw [he] at ht
    exact mem_filter.mpr ⟨mem_countsThrough.mpr (by dsimp [T]; omega),he⟩
  rw [walkMass_counts r _ T hpad, walkMass_counts r _ T hpad']
  calc
    _ = (∑ c ∈ S, countMass r c)+(∑ c ∈ B, countMass r c) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (∑ c ∈ S, A^shiftCost u v*countMass r (translateCounts u v c))+
        8*(4*(m:ℝ)+1)*rate^m := add_le_add (sum_le_sum (fun c hc => (hcentral c hc).2)) hbad'
    _ ≤ _ := by
      rw [← mul_sum,← sum_image hinj]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => countMass_nonneg hr0.le c))
        (pow_nonneg hA0.le _)) le_rfl

end
end KnightPaths

namespace KnightPaths

open Filter Set
open scoped Topology

noncomputable section

theorem transport_error_relative {r q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ => 8*(4*(m:ℝ)+1)*q^m/walkMass r (diagonal m)) atTop (𝓝 0) := by
  let C : ℝ := 8*5*2^24*3^4
  have hpoly : Tendsto (fun m : ℕ => C*((m:ℝ)^5*q^m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 (by rwa [abs_of_nonneg hq0])).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hpoly
  · filter_upwards [diagonal_lower hr0 hr1 hr] with m hm
    exact div_nonneg (by positivity) ((by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).le.trans hm)
  · filter_upwards [diagonal_lower hr0 hr1 hr,eventually_ge_atTop (1:ℕ)] with m hm hm1
    have hD : 0 < (2:ℝ)^24*(2*(m:ℝ)+1)^4 := by positivity
    have hG : 0 < walkMass r (diagonal m) := (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm
    have hI : 1 / walkMass r (diagonal m) ≤ (2:ℝ)^24*(2*(m:ℝ)+1)^4 := by
      rw [div_le_iff₀ hG]
      simpa only [mul_comm] using (div_le_iff₀ hD).mp hm
    have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm1
    calc
      _ = (8*(4*(m:ℝ)+1)*q^m)*(1/walkMass r (diagonal m)) := by ring
      _ ≤ (8*(5*(m:ℝ))*q^m)*((2:ℝ)^24*(3*(m:ℝ))^4) := by
        gcongr
        · linarith
        · exact hI.trans (by gcongr <;> linarith)
      _ = _ := by dsimp [C]; ring

private theorem eventually_transport_both {r A : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) (u v : ℤ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ᶠ m : ℕ in atTop,
        walkMass r (diagonal m+(u,v)) ≤ A^shiftCost u v*walkMass r (diagonal m)+8*(4*(m:ℝ)+1)*q^m ∧
        walkMass r (diagonal m) ≤ A^shiftCost u v*walkMass r (diagonal m+(u,v))+8*(4*(m:ℝ)+1)*q^m := by
  obtain ⟨κ,q,hκ,hq0,hq1,h⟩ := walk_transport hr0 hr1 hr hA
  refine ⟨q,hq0,hq1,?_⟩
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,hn.eventually_ge_atTop (shiftCost u v/κ),eventually_ge_atTop (u+v).natAbs]
    with m hm hcost hsize
  have hcost' : (shiftCost u v:ℝ) ≤ κ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hκ).mp hcost
  have hbounds : (m:ℤ) ≤ level (diagonal m+(u,v)) ∧ level (diagonal m+(u,v)) ≤ 4*(m:ℤ) := by
    change (m:ℤ) ≤ ((m:ℤ)+u)+((m:ℤ)+v) ∧ ((m:ℤ)+u)+((m:ℤ)+v) ≤ 4*(m:ℤ)
    omega
  have hsimple : (m:ℤ) ≤ level (diagonal m) ∧ level (diagonal m) ≤ 4*(m:ℤ) := by
    change (m:ℤ) ≤ (m:ℤ)+m ∧ (m:ℤ)+m ≤ 4*(m:ℤ)
    omega
  have he : diagonal m+(u,v)+(-u,-v) = diagonal m := by
    ext <;> simp
  refine ⟨?_,hm _ u v hsimple.1 hsimple.2 hbounds.2 hcost'⟩
  have htarget : level (diagonal m+(u,v)+(-u,-v)) ≤ 4*(m:ℤ) := by rw [he]; exact hsimple.2
  have hcost'' : (shiftCost (-u) (-v):ℝ) ≤ κ*(m:ℝ) := by rwa [shiftCost_neg]
  have h' := hm (diagonal m+(u,v)) (-u) (-v) hbounds.1 hbounds.2 htarget hcost''
  simpa only [he,shiftCost_neg] using h'

theorem walk_shift_ratio {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (u v : ℤ) :
    Tendsto (fun m : ℕ => walkMass r (diagonal m+(u,v))/walkMass r (diagonal m)) atTop (𝓝 1) := by
  have hG : ∀ᶠ m : ℕ in atTop, 0 < walkMass r (diagonal m) :=
    (diagonal_lower hr0 hr1 hr).mono fun m hm => (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm
  have hA (B : ℝ) (hB : 1 < B) : ∃ A : ℝ, 1 < A ∧ A^shiftCost u v < B := by
    have hc : Continuous (fun A : ℝ => A^shiftCost u v) := continuous_id.pow _
    have h' : ContinuousWithinAt (fun A : ℝ => A^shiftCost u v) (Ioi (1:ℝ)) 1 :=
      hc.continuousAt.continuousWithinAt
    have ht : Tendsto (fun A : ℝ => A^shiftCost u v) (𝓝[>] (1:ℝ)) (𝓝 1) := by
      simpa only [ContinuousWithinAt,one_pow] using h'
    have hm : ∀ᶠ A : ℝ in 𝓝[>] (1:ℝ), 1<A := self_mem_nhdsWithin
    exact (hm.and (ht.eventually_lt_const hB)).exists
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    let B := (1+max b 0)/2
    have hB0 : 0 < B := by dsimp [B]; linarith [le_max_right b 0]
    have hB1 : B < 1 := by dsimp [B]; linarith [max_lt hb (zero_lt_one : (0:ℝ)<1)]
    obtain ⟨A,hA1,hAB⟩ := hA (1/B) ((one_lt_div hB0).2 hB1)
    have hmargin : 0 < 1-A^shiftCost u v*B := by
      have hh := (lt_div_iff₀ hB0).mp hAB
      linarith
    obtain ⟨q,hq0,hq1,ht⟩ := eventually_transport_both hr0 hr1 hr hA1 u v
    filter_upwards [hG,ht,(transport_error_relative hr0 hr1 hr hq0.le hq1).eventually_lt_const hmargin] with m hm ht' he
    have hineq : 1 ≤ A^shiftCost u v*(walkMass r (diagonal m+(u,v))/walkMass r (diagonal m))+
        8*(4*(m:ℝ)+1)*q^m/walkMass r (diagonal m) := by
      rw [← mul_div_assoc,← add_div,le_div_iff₀ hm,one_mul]
      exact ht'.2
    have hpos : 0 < A^shiftCost u v := pow_pos (by linarith) _
    have hlt : B < walkMass r (diagonal m+(u,v))/walkMass r (diagonal m) := by
      by_contra! hh
      linarith [mul_le_mul_of_nonneg_left hh hpos.le]
    exact (by dsimp [B]; linarith [le_max_left b 0] : b < B).trans hlt
  · intro b hb
    obtain ⟨A,hA1,hAb⟩ := hA b hb
    have hmargin : 0 < b-A^shiftCost u v := sub_pos.mpr hAb
    obtain ⟨q,hq0,hq1,ht⟩ := eventually_transport_both hr0 hr1 hr hA1 u v
    filter_upwards [hG,ht,(transport_error_relative hr0 hr1 hr hq0.le hq1).eventually_lt_const hmargin] with m hm ht' he
    have hineq : walkMass r (diagonal m+(u,v))/walkMass r (diagonal m) ≤
        A^shiftCost u v+8*(4*(m:ℝ)+1)*q^m/walkMass r (diagonal m) := by
      rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
      exact ht'.1
    linarith

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def reverseWord {t : ℕ} (word : Word t) : Word t := word ∘ Fin.rev

theorem reverse_reverse {t : ℕ} (word : Word t) : reverseWord (reverseWord word)=word := by
  funext i
  simp [reverseWord]

theorem endpoint_reverse {t : ℕ} (word : Word t) : endpoint (reverseWord word) = endpoint word := by
  unfold endpoint
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)

theorem weight_reverse {t : ℕ} (r : ℝ) (word : Word t) : weight r (reverseWord word)=weight r word := by
  unfold weight
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

theorem endpoint_append {a b : ℕ} (u : Word a) (v : Word b) :
    endpoint (Fin.append u v) = endpoint u+endpoint v := by
  simp only [endpoint,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem weight_append {a b : ℕ} (r : ℝ) (u : Word a) (v : Word b) :
    weight r (Fin.append u v) = weight r u*weight r v := by
  simp only [weight,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem take_append {a b : ℕ} (u : Word a) (v : Word b) :
    takeWord (Fin.append u v) a (by omega) = u := by
  funext i
  change Fin.append u v (Fin.castAdd b i)=u i
  exact Fin.append_left u v i

theorem take_take {t : ℕ} (word : Word t) {a b : ℕ} (ha : a≤b) (hb : b≤t) :
    takeWord (takeWord word b hb) a ha = takeWord word a (ha.trans hb) := rfl

def endWord {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) : Word k :=
  fun i => word ⟨t-k+i.val,by omega⟩

theorem take_reverse {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    takeWord (reverseWord word) k hk = reverseWord (endWord word k hk) := by
  funext i
  simp only [takeWord,reverseWord,endWord,Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

private theorem append_take_end {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    Fin.append (takeWord word (t-k) (Nat.sub_le ..)) (endWord word k hk) =
      word ∘ Fin.cast (Nat.sub_add_cancel hk) := by
  funext i
  refine Fin.addCases (m := t-k) (n := k) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    rfl
  · intro j
    rw [Fin.append_right]
    rfl

theorem endpoint_reverse_take {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    endpoint (takeWord (reverseWord word) k hk) =
      endpoint word-endpoint (takeWord word (t-k) (Nat.sub_le ..)) := by
  rw [take_reverse,endpoint_reverse,eq_sub_iff_add_eq,add_comm,← endpoint_append,append_take_end]
  unfold endpoint
  exact Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hk)) _ _ (fun _ => rfl)

theorem end_append {a b : ℕ} (u : Word a) (v : Word b) :
    endWord (Fin.append u v) b (by omega)=v := by
  funext i
  have h : (⟨a+b-b+i.val,by omega⟩ : Fin (a+b)) = Fin.natAdd a i := by
    apply Fin.ext
    simp
  unfold endWord
  rw [h,Fin.append_right]

theorem take_reverse_append {a b : ℕ} (u : Word a) (v : Word b) :
    takeWord (reverseWord (Fin.append u v)) b (by omega) = reverseWord v := by
  rw [take_reverse,end_append]

def inQuadrant (z : Point) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2

instance (z : Point) : Decidable (inQuadrant z) := by unfold inQuadrant; infer_instance

def onQuadrant {t : ℕ} (word : Word t) : Prop :=
  ∀ k : Fin (t+1), inQuadrant (endpoint (takeWord word k.val (by omega)))

instance {t : ℕ} (word : Word t) : Decidable (onQuadrant word) := by unfold onQuadrant; infer_instance

theorem onBoard_iff_quadrants {t m : ℕ} {word : Word t} (he : endpoint word=diagonal m) :
    onBoard m word ↔ onQuadrant word ∧ onQuadrant (reverseWord word) := by
  constructor
  · intro h
    refine ⟨fun k => ⟨(h k).1,(h k).2.1⟩,?_⟩
    intro k
    rw [endpoint_reverse_take,he]
    have hc := h ⟨t-k.val,by omega⟩
    exact ⟨sub_nonneg.mpr hc.2.2.1,sub_nonneg.mpr hc.2.2.2⟩
  · rintro ⟨h₁,h₂⟩ k
    have hs := h₂ ⟨t-k.val,by omega⟩
    rw [endpoint_reverse_take,he] at hs
    have hk : t-(t-k.val)=k.val := by omega
    simp only [inQuadrant] at hs
    obtain ⟨hX,hY⟩ := hs
    simp only [diagonal,Prod.fst_sub,Prod.snd_sub] at hX hY
    have hTake (a b : ℕ) (h : a=b) (ha : a≤t) (hb : b≤t) :
        endpoint (takeWord word a ha)=endpoint (takeWord word b hb) := by subst b; rfl
    rw [hTake _ _ hk (by omega) (by omega)] at hX hY
    exact ⟨(h₁ k).1,(h₁ k).2,sub_nonneg.mp hX,sub_nonneg.mp hY⟩

theorem endpoint_component_bounds {t : ℕ} (word : Word t) :
    (endpoint word).1.natAbs ≤ 2*t ∧ (endpoint word).2.natAbs ≤ 2*t := by
  have hstep (i : Step) : |(vector i).1|≤2 ∧ |(vector i).2|≤2 := by
    fin_cases i <;> decide
  constructor
  · have h : |(endpoint word).1|≤2*(t:ℤ) := by
      simp only [endpoint,Prod.fst_sum]
      calc
        _ ≤ ∑ i, |(vector (word i)).1| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin t, (2:ℤ) := sum_le_sum (fun i _ => (hstep (word i)).1)
        _ = _ := by simp [mul_comm]
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  · have h : |(endpoint word).2|≤2*(t:ℤ) := by
      simp only [endpoint,Prod.snd_sum]
      calc
        _ ≤ ∑ i, |(vector (word i)).2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin t, (2:ℤ) := sum_le_sum (fun i _ => (hstep (word i)).2)
        _ = _ := by simp [mul_comm]
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

def wordMass (r : ℝ) {t : ℕ} (P : Word t → Prop) : ℝ := by
  classical
  exact ∑ word, if P word then weight r word else 0

theorem wordMass_true {r : ℝ} (hr : 2*r+2*r^3=1) (t : ℕ) :
    wordMass r (fun _ : Word t => True)=1 := by simp [wordMass,total_weight hr]

theorem wordMass_nonneg {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (P : Word t → Prop) :
    0 ≤ wordMass r P := by
  unfold wordMass
  apply sum_nonneg
  intro w _
  split
  · exact weight_nonneg hr w
  · exact le_rfl

theorem wordMass_mono {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {P Q : Word t → Prop}
    (hle : ∀ w, P w → Q w) : wordMass r P ≤ wordMass r Q := by
  classical
  unfold wordMass
  apply sum_le_sum
  intro w _
  by_cases hp : P w
  · simp [hp,hle w hp]
  · simp only [if_neg hp]
    split
    · exact weight_nonneg hr w
    · exact le_rfl

theorem wordMass_congr {r : ℝ} {t : ℕ} {P Q : Word t → Prop}
    (h : ∀ w, P w ↔ Q w) : wordMass r P = wordMass r Q := by
  unfold wordMass
  apply sum_congr rfl
  intro w _
  by_cases hp : P w
  · have hq := (h w).mp hp
    simp [hp,hq]
  · have hq : ¬Q w := fun hq => hp ((h w).mpr hq)
    simp [hp,hq]

theorem wordMass_filter (r : ℝ) {t : ℕ} (P : Word t → Prop) [DecidablePred P] :
    wordMass r P = ∑ w ∈ univ.filter P, weight r w := by
  unfold wordMass
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  split <;> simp_all

theorem wordMass_append (r : ℝ) {a b : ℕ} (P : Word (a+b) → Prop) :
    wordMass r P = ∑ u : Word a, ∑ v : Word b,
      if P (Fin.append u v) then weight r u*weight r v else 0 := by
  classical
  unfold wordMass
  have h := Fintype.sum_equiv (Fin.appendEquiv a b : Word a × Word b ≃ Word (a+b))
    (fun w => if P (Fin.append w.1 w.2) then weight r (Fin.append w.1 w.2) else 0)
    (fun w => if P w then weight r w else 0) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [weight_append] using h.symm

def wordRevEquiv (t : ℕ) : Word t ≃ Word t where
  toFun := reverseWord
  invFun := reverseWord
  left_inv := reverse_reverse
  right_inv := reverse_reverse

theorem wordMass_reverse (r : ℝ) {t : ℕ} (P : Word t → Prop) :
    wordMass r (fun w => P (reverseWord w))=wordMass r P := by
  classical
  unfold wordMass
  apply Fintype.sum_equiv (wordRevEquiv t)
  intro w
  simp [wordRevEquiv,weight_reverse]

def prefixHolds {t k : ℕ} (P : Word k → Prop) (w : Word t) : Prop :=
  if h : k≤t then P (takeWord w k h) else False

theorem prefixHolds_append {a b : ℕ} (P : Word a → Prop) (u : Word a) (v : Word b) :
    prefixHolds P (Fin.append u v) ↔ P u := by
  rw [prefixHolds,dif_pos (show a≤a+b by omega),take_append]

theorem wordMass_prefix (r : ℝ) (hr : 2*r+2*r^3=1) {k l : ℕ} (P : Word k → Prop) :
    wordMass r (fun w : Word (k+l) => prefixHolds P w) = wordMass r P := by
  classical
  rw [wordMass_append,wordMass]
  apply sum_congr rfl
  intro u _
  simp only [prefixHolds_append]
  by_cases hu : P u
  · simp only [if_pos hu,← mul_sum,total_weight hr,mul_one]
  · simp [hu]

theorem wordMass_prefix_hit (r : ℝ) (z : Point) {k l : ℕ} (P : Word k → Prop) :
    wordMass r (fun w : Word (k+l) => endpoint w=z ∧ prefixHolds P w) =
      ∑ u : Word k, if P u then weight r u*fixedMass r l (z-endpoint u) else 0 := by
  classical
  rw [wordMass_append]
  apply sum_congr rfl
  intro u _
  simp only [prefixHolds_append,endpoint_append]
  by_cases hu : P u
  · simp only [hu,and_true,if_true,fixedMass,mul_sum]
    apply sum_congr rfl
    intro v _
    have h : endpoint u+endpoint v=z ↔ endpoint v=z-endpoint u := by
      rw [eq_sub_iff_add_eq,add_comm]
    simp only [h]
    split <;> simp
  · simp [hu]

private theorem fixed_sum_le_walk {r : ℝ} (hr : 0 ≤ r) (z : Point) (N : ℕ) :
    (∑ l ∈ range N, fixedMass r l z) ≤ walkMass r z := by
  by_cases h : N ≤ (level z).toNat+1
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun l _ _ => fixedMass_nonneg hr l z)
  · have hn : 0 < N := by omega
    rw [walkMass_padded z (N-1) (by omega),massThrough,Nat.sub_add_cancel (by omega)]

def prefixContribution (r : ℝ) (z : Point) (N : ℕ) {k : ℕ} (P : Word k → Prop) : ℝ :=
  ∑ t ∈ range N, wordMass r (fun w : Word t => endpoint w=z ∧ prefixHolds P w)

theorem prefixContribution_le {r : ℝ} (hr : 0 ≤ r) (z : Point) (N : ℕ) {k : ℕ}
    (P : Word k → Prop) :
    prefixContribution r z N P ≤ ∑ u : Word k, if P u then weight r u*walkMass r (z-endpoint u) else 0 := by
  classical
  let F := fun t => wordMass r (fun w : Word t => endpoint w=z ∧ prefixHolds P w)
  change (∑ t ∈ range N, F t) ≤ _
  have hI : Ico k N ⊆ range N := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hI (f:=F) (fun t ht ht' => by
    have hn : ¬k≤t := fun h => ht' (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    simp [F,wordMass,prefixHolds,hn])]
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ l ∈ range (N-k), ∑ u : Word k,
        if P u then weight r u*fixedMass r l (z-endpoint u) else 0 := by
      apply sum_congr rfl
      intro l _
      simpa only [F,add_comm l k] using wordMass_prefix_hit r z (l:=l) P
    _ = ∑ u : Word k, ∑ l ∈ range (N-k),
        if P u then weight r u*fixedMass r l (z-endpoint u) else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      by_cases hu : P u
      · simp only [if_pos hu,← mul_sum]
        exact mul_le_mul_of_nonneg_left (fixed_sum_le_walk hr _ _) (weight_nonneg hr u)
      · simp [hu]

end
end KnightPaths

namespace KnightPaths

open Finset Filter
open scoped Classical Topology

noncomputable section

def negativeX (i : Step) : ℝ := -(vector i).1
def negativeY (i : Step) : ℝ := -(vector i).2

theorem coordinate_moment_eq (r u : ℝ) : moment r negativeY u=moment r negativeX u := by
  simp [moment,negativeX,negativeY,probability,height,vector,Fin.sum_univ_succ]
  ring

theorem exists_exit_rate {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) :
    ∃ θ ρ : ℝ, 0 < θ ∧ 0 < ρ ∧ ρ < 1 ∧
      moment r negativeX θ=ρ ∧ moment r negativeY θ=ρ := by
  have hmean : ∑ i, probability r i*negativeX i < 0 := by
    simp [negativeX,probability,height,vector,Fin.sum_univ_succ]
    nlinarith [pow_pos hr0 3]
  obtain ⟨θ,hθ,hρ⟩ := moment_lt_one hr negativeX hmean
  exact ⟨θ,moment r negativeX θ,hθ,moment_pos hr0 _ _,hρ,rfl,coordinate_moment_eq r θ⟩

theorem negativeX_score {t : ℕ} (w : Word t) :
    wordScore negativeX w = -((endpoint w).1:ℝ) := by
  simp [wordScore,negativeX,endpoint,Prod.fst_sum]

theorem negativeY_score {t : ℕ} (w : Word t) :
    wordScore negativeY w = -((endpoint w).2:ℝ) := by
  simp [wordScore,negativeY,endpoint,Prod.snd_sum]

theorem wordMass_union_le {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (P Q : Word t → Prop) :
    wordMass r (fun w => P w ∨ Q w) ≤ wordMass r P+wordMass r Q := by
  unfold wordMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hw := weight_nonneg hr w
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp,hq,hw]

theorem wordMass_exists_le {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {ι : Type*} [Fintype ι] (P : ι → Word t → Prop) :
    wordMass r (fun w => ∃ i, P i w) ≤ ∑ i, wordMass r (P i) := by
  unfold wordMass
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases he : ∃ i, P i w
  · obtain ⟨i,hi⟩ := he
    simp only [if_pos (show ∃ i, P i w from ⟨i,hi⟩)]
    calc
      _ = (if P i w then weight r w else 0) := by simp [hi]
      _ ≤ _ := single_le_sum (f:=fun j => if P j w then weight r w else 0)
        (fun j _ => by split <;> first | exact weight_nonneg hr w | exact le_rfl) (mem_univ i)
  · simp only [if_neg he]
    apply sum_nonneg
    intro i _
    split <;> first | exact weight_nonneg hr w | exact le_rfl

theorem exit_mass_le {r θ ρ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ)
    (hX : moment r negativeX θ=ρ) (hY : moment r negativeY θ=ρ)
    (j : ℕ) (L : ℤ) :
    wordMass r (fun w : Word j => ¬inQuadrant ((L,L)+endpoint w)) ≤ 2*Real.exp (-θ*(L:ℝ))*ρ^j := by
  let X := fun w : Word j => (endpoint w).1 < -L
  let Y := fun w : Word j => (endpoint w).2 < -L
  have he : wordMass r (fun w : Word j => ¬inQuadrant ((L,L)+endpoint w)) =
      wordMass r (fun w => X w ∨ Y w) := by
    apply wordMass_congr
    intro w
    change ¬(0 ≤ L+(endpoint w).1 ∧ 0 ≤ L+(endpoint w).2) ↔
      (endpoint w).1 < -L ∨ (endpoint w).2 < -L
    omega
  have hx : wordMass r X ≤ Real.exp (-θ*(L:ℝ))*ρ^j := by
    letI : DecidablePred X := Classical.decPred _
    rw [wordMass_filter,← hX]
    apply word_exponential_bound hr hθ
    intro w hw
    rw [negativeX_score]
    have h' : (endpoint w).1 < -L := (mem_filter.mp hw).2
    exact_mod_cast (show L ≤ -(endpoint w).1 by omega)
  have hy : wordMass r Y ≤ Real.exp (-θ*(L:ℝ))*ρ^j := by
    letI : DecidablePred Y := Classical.decPred _
    rw [wordMass_filter,← hY]
    apply word_exponential_bound hr hθ
    intro w hw
    rw [negativeY_score]
    have h' : (endpoint w).2 < -L := (mem_filter.mp hw).2
    exact_mod_cast (show L ≤ -(endpoint w).2 by omega)
  rw [he]
  linarith [wordMass_union_le hr X Y]

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

theorem quadrant_prefix {k t : ℕ} {w : Word t} (h : onQuadrant w) :
    2*k≤t → prefixHolds (@onQuadrant k) w := by
  intro ht
  have hk : k≤t := by omega
  rw [prefixHolds,dif_pos hk]
  intro i
  rw [take_take w (by omega) hk]
  exact h ⟨i.val,by omega⟩

theorem wordMass_two_prefixes (r : ℝ) (z : Point) {k l : ℕ} (P : Word k → Prop) :
    wordMass r (fun w : Word (k+l+k) =>
      endpoint w=z ∧ prefixHolds P w ∧ prefixHolds P (reverseWord w)) =
      ∑ u : Word k, ∑ v : Word k,
        if P u ∧ P v then weight r u*weight r v*fixedMass r l (z-endpoint u-endpoint v) else 0 := by
  let Q (w : Word (k+l+k)) := endpoint w=z ∧ prefixHolds P w ∧ prefixHolds P (reverseWord w)
  calc
    _ = ∑ h : Word (k+l), ∑ v : Word k,
        if Q (Fin.append h v) then weight r h*weight r v else 0 := by
      rw [wordMass_append]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro v _
      by_cases hv : Q (Fin.append h v) <;> simp_all [Q]
    _ = ∑ v : Word k, ∑ h : Word (k+l),
        if Q (Fin.append h v) then weight r h*weight r v else 0 := sum_comm
    _ = ∑ v : Word k, ∑ u : Word k,
        if P u ∧ P (reverseWord v) then
          weight r u*weight r v*fixedMass r l (z-endpoint u-endpoint v) else 0 := by
      apply sum_congr rfl
      intro v _
      have he : (∑ h : Word (k+l), (if Q (Fin.append h v) then weight r h else 0)*weight r v) =
          ∑ h : Word (k+l), if Q (Fin.append h v) then weight r h*weight r v else 0 := by
        apply sum_congr rfl
        intro h _
        split <;> simp_all
      have heu (u : Word k) (w : Word l) :
          Q (Fin.append (Fin.append u w) v) ↔
            endpoint w=z-endpoint u-endpoint v ∧ P u ∧ P (reverseWord v) := by
        dsimp only [Q]
        rw [prefixHolds,dif_pos (by omega : k≤k+l+k), prefixHolds,dif_pos (by omega : k≤k+l+k),
          take_reverse_append, ← take_take _ (by omega : k≤k+l) (by omega : k+l≤k+l+k),
          take_append, take_append,endpoint_append,endpoint_append]
        have hadd : endpoint u+endpoint w+endpoint v=z ↔ endpoint w=z-endpoint u-endpoint v := by
          rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
          simp only [add_assoc,add_comm,add_left_comm]
        rw [hadd]
      have hf := wordMass_append r (fun h : Word (k+l) => Q (Fin.append h v))
      have hfold : (∑ h : Word (k+l), if Q (Fin.append h v) then weight r h else 0) =
          wordMass r (fun h : Word (k+l) => Q (Fin.append h v)) := by
        unfold wordMass
        apply sum_congr rfl
        intro h _
        by_cases hc : Q (Fin.append h v) <;> simp [hc]
      rw [← he,← sum_mul,hfold,hf,sum_mul]
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      by_cases hp : P u ∧ P (reverseWord v)
      · simp only [if_pos hp,heu,hp,and_true,fixedMass,mul_sum]
        apply sum_congr rfl
        intro w _
        split
        · ring
        · simp
      · simp [heu,hp]
    _ = ∑ v : Word k, ∑ u : Word k,
        if P u ∧ P v then weight r u*weight r v*fixedMass r l (z-endpoint u-endpoint v) else 0 := by
      apply Fintype.sum_equiv (wordRevEquiv k)
      intro v
      simp [wordRevEquiv,weight_reverse,endpoint_reverse]
    _ = _ := sum_comm

def windowMass (r : ℝ) (m k : ℕ) : ℝ :=
  ∑ t ∈ range (2*m+1), wordMass r (fun w : Word t =>
    endpoint w=diagonal m ∧ 2*k≤t ∧ prefixHolds (@onQuadrant k) w ∧
      prefixHolds (@onQuadrant k) (reverseWord w))

theorem windowMass_eq (r : ℝ) {m k : ℕ} (hm : k ≤ m) :
    windowMass r m k =
      ∑ u : Word k, ∑ v : Word k, if onQuadrant u ∧ onQuadrant v then
        weight r u*weight r v*walkMass r (diagonal m-endpoint u-endpoint v) else 0 := by
  unfold windowMass
  let F := fun t => wordMass r (fun w : Word t =>
    endpoint w=diagonal m ∧ 2*k≤t ∧ prefixHolds (@onQuadrant k) w ∧
      prefixHolds (@onQuadrant k) (reverseWord w))
  change (∑ t ∈ range (2*m+1), F t) = _
  have hI : Ico (2*k) (2*m+1) ⊆ range (2*m+1) := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hI (f := F) (fun t ht ht' => by
    have hn : ¬2*k≤t := fun h => ht' (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    simp [F,wordMass,hn])]
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ l ∈ range (2*m+1-2*k), ∑ u : Word k, ∑ v : Word k,
        if onQuadrant u ∧ onQuadrant v then
          weight r u*weight r v*fixedMass r l (diagonal m-endpoint u-endpoint v) else 0 := by
      apply sum_congr rfl
      intro l _
      have he : 2*k+l=k+l+k := by omega
      rw [he]
      simp only [F,show 2*k≤k+l+k by omega,true_and]
      rw [wordMass_two_prefixes r (diagonal m) (@onQuadrant k)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases hq : onQuadrant u ∧ onQuadrant v <;> simp [hq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      by_cases hp : onQuadrant u ∧ onQuadrant v
      · simp only [if_pos hp,← mul_sum]
        congr 1
        let z := diagonal m-endpoint u-endpoint v
        have hz : (level z).toNat ≤ 2*m-2*k := by
          have hu := (wordHeight_bounds u).1
          have hv := (wordHeight_bounds v).1
          have h' : level z = 2*(m:ℤ)-wordHeight u-wordHeight v := by
            dsimp only [z,level,diagonal,Prod.fst_sub,Prod.snd_sub]
            have hu' := endpoint_level (word:=u)
            have hv' := endpoint_level (word:=v)
            unfold level at hu' hv'
            linarith
          rw [h']
          omega
        rw [walkMass_padded z (2*m-2*k) hz,massThrough]
        congr 2
        omega
      · simp [hp]

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

def safeFrom {t : ℕ} (z : Point) (w : Word t) : Prop :=
  ∀ i : Fin (t+1), inQuadrant (z+endpoint (takeWord w i.val (by omega)))

private theorem take_append_more {a b i : ℕ} (u : Word a) (v : Word b) (hi : i≤b) :
    takeWord (Fin.append u v) (a+i) (by omega) = Fin.append u (takeWord v i hi) := by
  funext j
  refine Fin.addCases (m:=a) (n:=i) ?_ ?_ j
  · intro k
    change Fin.append u v (Fin.castAdd b k) = Fin.append u (takeWord v i hi) (Fin.castAdd i k)
    simp only [Fin.append_left]
  · intro k
    change Fin.append u v (Fin.natAdd a ⟨k.val,by omega⟩) =
      Fin.append u (takeWord v i hi) (Fin.natAdd a k)
    simp only [Fin.append_right,takeWord]

theorem onQuadrant_append {a b : ℕ} {u : Word a} {v : Word b}
    (hu : onQuadrant u) (hv : safeFrom (endpoint u) v) : onQuadrant (Fin.append u v) := by
  intro k
  by_cases hk : k.val ≤ a
  · rw [← take_take _ hk (by omega : a≤a+b),take_append]
    exact hu ⟨k.val,by omega⟩
  · let i := k.val-a
    have h : k.val=a+i := by dsimp [i]; omega
    have hi : i≤b := by dsimp [i]; omega
    have htake (j : ℕ) (hj : j≤a+b) (he : j=a+i) :
        endpoint (takeWord (Fin.append u v) j hj)=endpoint u+endpoint (takeWord v i hi) := by
      subst j
      rw [take_append_more u v hi,endpoint_append]
    have H := hv ⟨i,by omega⟩
    simpa only [htake k.val (by omega) h] using H

theorem wordMass_complement {r : ℝ} (hr : 2*r+2*r^3=1) {t : ℕ} (P : Word t → Prop) :
    wordMass r P+wordMass r (fun w => ¬P w)=1 := by
  rw [← wordMass_true hr t]
  unfold wordMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : P w <;> simp [hw]

theorem wordMass_shifted_bad_le {r θ ρ : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (hθ : 0 ≤ θ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ<1) (hX : moment r negativeX θ=ρ) (hY : moment r negativeY θ=ρ)
    (t : ℕ) (L : ℤ) :
    wordMass r (fun w : Word t => ¬safeFrom (L,L) w) ≤ 2*Real.exp (-θ*(L:ℝ))/(1-ρ) := by
  unfold safeFrom
  rw [wordMass_congr (fun w => not_forall : ∀ w : Word t, (¬∀ i : Fin (t+1),
    inQuadrant ((L,L)+endpoint (takeWord w i.val (by omega)))) ↔ _)]
  refine (wordMass_exists_le hr0 _).trans ?_
  have hgeom : (∑ i : Fin (t+1), ρ^i.val) ≤ 1/(1-ρ) := by
    rw [Fin.sum_univ_eq_sum_range,one_div,← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (fun i _ => pow_nonneg hρ0 _)
  calc
    _ ≤ ∑ i : Fin (t+1), 2*Real.exp (-θ*(L:ℝ))*ρ^i.val := by
      apply sum_le_sum
      intro i _
      let P (w : Word i.val) := ¬inQuadrant ((L,L)+endpoint w)
      have hh := wordMass_prefix r hr (l:=t-i.val) P
      have he : i.val+(t-i.val)=t := by omega
      rw [he] at hh
      have hv : wordMass r (fun w : Word t => ¬inQuadrant ((L,L)+endpoint (takeWord w i.val (by omega)))) =
          wordMass r (fun w : Word t => prefixHolds P w) :=
        wordMass_congr (fun w => by rw [prefixHolds,dif_pos (by omega : i.val≤t)])
      rw [hv,hh]
      exact exit_mass_le hr0 hθ hX hY i.val L
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left hgeom
        (show 0 ≤ 2*Real.exp (-θ*(L:ℝ)) by positivity)
      simpa only [← mul_div_assoc,mul_one] using hh

def survival (r : ℝ) (t : ℕ) : ℝ := wordMass r (@onQuadrant t)

theorem survival_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) : Antitone (survival r) := by
  intro a b hab
  let P := @onQuadrant a
  have hh := wordMass_prefix r hr (l:=b-a) P
  rw [Nat.add_sub_of_le hab] at hh
  rw [survival,survival,← hh]
  refine wordMass_mono hr0 ?_
  intro w hw
  rw [prefixHolds,dif_pos hab]
  intro i
  rw [take_take]
  exact hw ⟨i.val,by omega⟩

theorem survival_positive_limit {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) :
    ∃ Q : ℝ, 0 < Q ∧ Tendsto (survival r) atTop (𝓝 Q) := by
  obtain ⟨θ,ρ,hθ,hρ0,hρ1,hX,hY⟩ := exists_exit_rate hr0 hr
  have ht : Tendsto (fun L : ℕ => 2*Real.exp (-θ*(L:ℝ))/(1-ρ)) atTop (𝓝 0) := by
    have hn : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have he := (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hθ)).2 hn)).const_mul (2:ℝ)
    simpa only [mul_zero,zero_div,Function.comp_apply] using he.div_const (1-ρ)
  obtain ⟨L,hL⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).exists
  let u : Word L := fun _ => (2:Step)
  have he : endpoint u = ((L:ℤ),2*(L:ℤ)) := by
    ext <;> simp [endpoint,u,vector,nsmul_eq_mul,Prod.fst_sum,Prod.snd_sum] <;> ring
  have hu : onQuadrant u := by
    intro i
    simp [inQuadrant,endpoint,takeWord,u,vector,nsmul_eq_mul,Prod.fst_sum,Prod.snd_sum]
  have hmass (t : ℕ) : weight r u/2 ≤ survival r (L+t) := by
    rw [survival,wordMass_append]
    let W (a : Word L) (v : Word t) : ℝ :=
      @ite ℝ (onQuadrant (Fin.append a v)) (Classical.propDecidable _)
        (weight r a*weight r v) 0
    have hnon (a : Word L) (_ : a∈(univ : Finset (Word L))) :
        0 ≤ ∑ v : Word t, W a v := by
      apply sum_nonneg
      intro v _
      unfold W
      split
      · exact mul_nonneg (weight_nonneg hr0.le _) (weight_nonneg hr0.le _)
      · exact le_rfl
    change weight r u/2 ≤ ∑ a, ∑ v, W a v
    refine le_trans ?_ (single_le_sum hnon (mem_univ u))
    have htail : 1-(1/2:ℝ) ≤ wordMass r (fun w : Word t => safeFrom (L,L) w) := by
      have h := wordMass_shifted_bad_le hr0.le hr hθ.le hρ0.le hρ1 hX hY t (L:ℤ)
      simp only [Int.cast_natCast] at h
      linarith [h.trans hL.le,wordMass_complement hr (fun w : Word t => safeFrom (L,L) w)]
    calc
      _ ≤ weight r u*wordMass r (fun w : Word t => safeFrom (L,L) w) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hr0.le _)
        linarith
      _ ≤ _ := by
        rw [wordMass,mul_sum]
        apply sum_le_sum
        intro v _
        unfold W
        by_cases hv : safeFrom (L,L) v
        · have hsv : safeFrom (endpoint u) v := by
            intro i
            have h := hv i
            rw [he]
            change 0 ≤ (L:ℤ)+(endpoint (takeWord v i.val _)).1 ∧
              0 ≤ 2*(L:ℤ)+(endpoint (takeWord v i.val _)).2
            exact ⟨h.1,by have := h.2; change 0 ≤ (L:ℤ)+_ at this; omega⟩
          simp [hv,onQuadrant_append hu hsv]
        · simp only [if_neg hv,mul_zero]
          split
          · exact mul_nonneg (weight_nonneg hr0.le _) (weight_nonneg hr0.le _)
          · exact le_rfl
  have hall (t : ℕ) : weight r u/2 ≤ survival r t :=
    (hmass t).trans (survival_antitone hr0.le hr (by omega))
  have hB : BddBelow (range (survival r)) := ⟨weight r u/2,by rintro _ ⟨t,rfl⟩; exact hall t⟩
  refine ⟨⨅ t, survival r t,?_ ,tendsto_atTop_ciInf (survival_antitone hr0.le hr) hB⟩
  have hpositive : 0 < weight r u/2 := by rw [weight_eq_pow]; positivity
  exact hpositive.trans_le (le_ciInf hall)

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

def prefixBad {j : ℕ} (w : Word j) : Prop := ¬inQuadrant (endpoint w)

theorem weightedBoard_words (r : ℝ) (m : ℕ) : weightedBoard r m =
    ∑ t ∈ range (2*m+1), wordMass r (fun w : Word t => endpoint w=diagonal m ∧ onBoard m w) := by
  unfold weightedBoard
  apply sum_congr rfl
  intro t _
  simp only [fixedBoardPaths,wordMass_filter]

theorem weight_of_cover {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {P : Word t → Prop}
    {ι : Type*} (I : Finset ι) (Q : ι → Word t → Prop)
    (h : ∀ w, P w → ∃ i ∈ I, Q i w) :
    wordMass r P ≤ ∑ i ∈ I, wordMass r (Q i) := by
  unfold wordMass
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases hp : P w
  · obtain ⟨i,hi,hq⟩ := h w hp
    rw [if_pos hp]
    have hle := single_le_sum (f:=fun j => if Q j w then weight r w else 0)
      (fun _ _ => by split <;> first | exact weight_nonneg hr w | exact le_rfl) hi
    simpa only [if_pos hq] using hle
  · rw [if_neg hp]
    apply sum_nonneg
    intro j _
    split <;> first | exact weight_nonneg hr w | exact le_rfl

theorem weight_le_add_of_cover {r : ℝ} (hr : 0 ≤ r) {t : ℕ}
    (P Q : Word t → Prop) {ι : Type*} (I : Finset ι) (R : ι → Word t → Prop)
    (h : ∀ w, P w → Q w ∨ ∃ i ∈ I, R i w) :
    wordMass r P ≤ wordMass r Q+∑ i ∈ I, wordMass r (R i) := by
  unfold wordMass
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hnon : 0 ≤ ∑ i ∈ I, if R i w then weight r w else 0 :=
    sum_nonneg (fun i _ => by split <;> first | exact weight_nonneg hr w | exact le_rfl)
  by_cases hp : P w
  · rw [if_pos hp]
    rcases h w hp with hq | ⟨i,hi,hiw⟩
    · rw [if_pos hq]
      linarith
    · have hle := single_le_sum (f:=fun j => if R j w then weight r w else 0)
        (fun _ _ => by split <;> first | exact weight_nonneg hr w | exact le_rfl) hi
      rw [if_pos hiw] at hle
      split
      · linarith [weight_nonneg hr w]
      · linarith
  · rw [if_neg hp]
    split
    · exact add_nonneg (weight_nonneg hr w) hnon
    · rwa [zero_add]

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

theorem diagonal_positive_eventually {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∀ᶠ m : ℕ in atTop, 0 < walkMass r (diagonal m) :=
  (diagonal_lower hr0 hr1 hr).mono fun m hm => (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm

theorem continuation_bound {r A : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (j : ℕ) (w : Word j),
        walkMass r (diagonal m-endpoint w) ≤
          (A^12)^j*walkMass r (diagonal m)+8*(4*(m:ℝ)+1)*q^m := by
  obtain ⟨κ,q,hκ,hq0,hq1,hwalk⟩ := walk_transport hr0 hr1 hr hA
  let δ := min κ 1
  let s := A^(-δ)
  have hδ0 : 0 < δ := lt_min hκ zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδκ : δ ≤ κ := min_le_left _ _
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hs0 : 0 < s := Real.rpow_pos_of_pos hA0 _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA (neg_neg_of_pos hδ0)
  have hsmall := (transport_error_relative hr0 hr1 hr hs0.le hs1).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  refine ⟨q,hq0,hq1,?_⟩
  filter_upwards [hwalk,hsmall,diagonal_positive_eventually hr0 hr1 hr] with m hm ht hmG
  intro j w
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hmr : 0 ≤ (m:ℝ) := by positivity
  have hA12 : A^(12*j) = (A^12)^j := pow_mul _ _ _
  let z := diagonal m-endpoint w
  by_cases hnear : 12*(j:ℝ)≤δ*(m:ℝ)
  · let u := (endpoint w).1
    let v := (endpoint w).2
    have hz : z+(u,v)=diagonal m := by
      have he : (u,v)=endpoint w := Prod.eta _
      rw [he]
      exact sub_add_cancel _ _
    have hjm : 3*j ≤ m := by
      have hx := hnear.trans (mul_le_mul_of_nonneg_right hδ1 hmr)
      norm_num only [one_mul] at hx
      have hy : (3:ℝ)*j ≤ m := by linarith
      exact_mod_cast hy
    have hze : level z = 2*(m:ℤ)-wordHeight w := by
      dsimp only [z,level,diagonal,Prod.fst_sub,Prod.snd_sub]
      have h := endpoint_level (word:=w)
      unfold level at h
      linarith
    have hzlo : (m:ℤ) ≤ level z := by rw [hze]; have := (wordHeight_bounds w).2; omega
    have hzhi : level z ≤ 4*(m:ℤ) := by rw [hze]; omega
    have hzhi' : level (z+(u,v)) ≤ 4*(m:ℤ) := by
      rw [hz]
      change (m:ℤ)+m ≤ 4*(m:ℤ)
      omega
    have hjabs := endpoint_component_bounds w
    have h12 : shiftCost u v ≤ 12*j := by
      apply (shiftCost_bound u v).trans
      dsimp [u,v]
      omega
    have h12' : (shiftCost u v:ℝ) ≤ 12*(j:ℝ) := by exact_mod_cast h12
    have hcost := (h12'.trans hnear).trans (mul_le_mul_of_nonneg_right hδκ hmr)
    have H := hm z u v hzlo hzhi hzhi' hcost
    rw [hz] at H
    apply H.trans
    rw [← hA12]
    gcongr <;> exact hA.le
  · have hs : s^m < walkMass r (diagonal m) := by
      have hh := (div_lt_iff₀ hmG).mp ht
      refine lt_of_le_of_lt ?_ (by simpa only [one_mul] using hh)
      calc
        s^m = 1*(s^m) := by ring
        _ ≤ _ := by gcongr; nlinarith
    have hinv : s^m=(A^(δ*(m:ℝ)))⁻¹ := by
      dsimp [s]
      rw [← Real.rpow_natCast,← Real.rpow_mul hA0.le,neg_mul,Real.rpow_neg hA0.le]
    rw [hinv,inv_eq_one_div,div_lt_iff₀ (Real.rpow_pos_of_pos hA0 _)] at hs
    have hpow : A^(δ*(m:ℝ)) ≤ A^(12*j) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA.le
      push_cast
      linarith
    have hone : 1 ≤ (A^12)^j*walkMass r (diagonal m) := by
      rw [← hA12]
      calc
        1 ≤ walkMass r (diagonal m)*A^(δ*(m:ℝ)) := hs.le
        _ ≤ A^(12*j)*walkMass r (diagonal m) := by rw [mul_comm]; gcongr
    exact (walkMass_le_one hr0.le hr _).trans (hone.trans (le_add_of_nonneg_right (by positivity)))

theorem geom_Ico_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s<1) (k n : ℕ) :
    (∑ j ∈ Ico k n, s^j) ≤ s^k/(1-s) := by
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add,← mul_sum]
  have hle : (∑ j ∈ range (n-k), s^j) ≤ 1/(1-s) := by
    rw [one_div,← tsum_geometric_of_lt_one hs0 hs1]
    exact (summable_geometric_of_lt_one hs0 hs1).sum_le_tsum _ (fun j _ => pow_nonneg hs0 _)
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hle (pow_nonneg hs0 k)

theorem defect_bound {r A θ ρ q : ℝ} (hr0 : 0 ≤ r) (hA : 1 < A)
    (hθ : 0 ≤ θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ<1) (hq0 : 0 ≤ q)
    (hX : moment r negativeX θ=ρ) (hY : moment r negativeY θ=ρ) (hsmall : ρ*A^12<1)
    {m : ℕ} (hG : 0 ≤ walkMass r (diagonal m))
    (hC : ∀ (j : ℕ) (w : Word j),
      walkMass r (diagonal m-endpoint w) ≤ (A^12)^j*walkMass r (diagonal m)+8*(4*(m:ℝ)+1)*q^m)
    (k : ℕ) :
    (∑ j ∈ Ico k (2*m+1), prefixContribution r (diagonal m) (2*m+1) (@prefixBad j)) ≤
      2*((ρ*A^12)^k/(1-ρ*A^12))*walkMass r (diagonal m) +
      (2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m) := by
  let G := walkMass r (diagonal m)
  let E := 8*(4*(m:ℝ)+1)*q^m
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hmass (j : ℕ) : wordMass r (@prefixBad j) ≤ 2*ρ^j := by
    have hz : ((0,0):Point)=0 := rfl
    change wordMass r (fun w : Word j => ¬inQuadrant (endpoint w)) ≤ _
    simpa [prefixBad,hz] using exit_mass_le hr0 hθ hX hY j 0
  have hterm (j : ℕ) :
      prefixContribution r (diagonal m) (2*m+1) (@prefixBad j) ≤
        2*(ρ*A^12)^j*G+2*ρ^j*E := by
    refine (prefixContribution_le hr0 _ _ _).trans ?_
    have hK : 0 ≤ (A^12)^j*G+E := by positivity
    calc
      _ ≤ (∑ w : Word j, if prefixBad w then weight r w else 0)*((A^12)^j*G+E) := by
        rw [sum_mul]
        apply sum_le_sum
        intro w _
        by_cases hw : prefixBad w
        · simp only [if_pos hw]
          exact mul_le_mul_of_nonneg_left (hC j w) (weight_nonneg hr0 _)
        · simp [hw]
      _ = wordMass r (@prefixBad j)*((A^12)^j*G+E) := by
        congr 1
      _ ≤ 2*ρ^j*((A^12)^j*G+E) := mul_le_mul_of_nonneg_right (hmass j) hK
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ ∑ j ∈ Ico k (2*m+1), (2*(ρ*A^12)^j*G+2*ρ^j*E) := sum_le_sum (fun j _ => hterm j)
    _ = 2*(∑ j ∈ Ico k (2*m+1), (ρ*A^12)^j)*G+2*(∑ j ∈ Ico k (2*m+1), ρ^j)*E := by
      rw [sum_add_distrib,<-sum_mul,<-mul_sum,<-sum_mul,<-mul_sum]
    _ ≤ _ := by
      have hl := geom_Ico_le (mul_nonneg hρ0 (pow_nonneg hA0.le _)) hsmall k (2*m+1)
      have hh := geom_Ico_le hρ0 hρ1 k (2*m+1)
      have hright : (∑ j ∈ Ico k (2*m+1), ρ^j) ≤ 1/(1-ρ) :=
        hh.trans (div_le_div_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) (by linarith))
      have hleft := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2)) hG
      have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hright (by norm_num : (0:ℝ)≤2)) hE
      rw [← mul_div_assoc,mul_one] at hr'
      exact add_le_add hleft hr'

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

private theorem exists_bad_after_prefix {k t : ℕ} {w : Word t} (hgood : prefixHolds (@onQuadrant k) w)
    (hbad : ¬onQuadrant w) :
    ∃ j, k ≤ j ∧ j ≤ t ∧ prefixHolds (@prefixBad j) w := by
  classical
  have hk : k ≤ t := by
    by_contra! h
    simp [prefixHolds,show ¬k≤t by omega] at hgood
  obtain ⟨j,hj⟩ := not_forall.mp hbad
  have hjk : k ≤ j.val := by
    by_contra! hl
    rw [prefixHolds,dif_pos hk] at hgood
    have h := hgood ⟨j.val,by omega⟩
    rw [take_take] at h
    exact hj h
  exact ⟨j.val,hjk,by omega,by rw [prefixHolds,dif_pos (by omega : j.val≤t)]; exact hj⟩

theorem board_le_window {r : ℝ} (hr : 0 ≤ r) {m k : ℕ} (hm : 3*k ≤ m) :
    weightedBoard r m ≤ windowMass r m k := by
  rw [weightedBoard_words,windowMass]
  apply sum_le_sum
  intro t _
  apply wordMass_mono hr
  rintro w ⟨hw,hb⟩
  have hLen : 2*k ≤ t := by
    have hh := endpoint_level (word:=w)
    rw [hw] at hh
    change (m:ℤ)+m=wordHeight w at hh
    have := (wordHeight_bounds w).2
    omega
  have hq := (onBoard_iff_quadrants hw).mp hb
  exact ⟨hw,hLen,quadrant_prefix hq.1 hLen,quadrant_prefix hq.2 hLen⟩

theorem window_le_board_add_defect {r : ℝ} (hr : 0 ≤ r) (m k : ℕ) :
    windowMass r m k ≤ weightedBoard r m +
      2*(∑ j ∈ Ico k (2*m+1), prefixContribution r (diagonal m) (2*m+1) (@prefixBad j)) := by
  rw [weightedBoard_words,windowMass]
  let Q (t : ℕ) (w : Word t) := endpoint w=diagonal m ∧ onBoard m w
  let P (t j : ℕ) (w : Word t) := endpoint w=diagonal m ∧ prefixHolds (@prefixBad j) w
  let R (t j : ℕ) (w : Word t) := endpoint w=diagonal m ∧ prefixHolds (@prefixBad j) (reverseWord w)
  let I := Ico k (2*m+1)
  have hR (t j : ℕ) : wordMass r (R t j)=wordMass r (P t j) := by
    rw [← wordMass_reverse r (P t j)]
    apply wordMass_congr
    intro w
    simp [P,R,endpoint_reverse]
  have hBound (t : ℕ) (ht : t∈range (2*m+1)) :
      wordMass r (fun w : Word t => endpoint w=diagonal m ∧ 2*k≤t ∧ prefixHolds (@onQuadrant k) w ∧
        prefixHolds (@onQuadrant k) (reverseWord w)) ≤
      wordMass r (Q t)+∑ j ∈ I, (wordMass r (P t j)+wordMass r (R t j)) := by
    refine (weight_le_add_of_cover hr _ (Q t) I (fun j w => P t j w ∨ R t j w) ?_).trans ?_
    · rintro w ⟨he,_,hF,hR⟩
      by_cases hq : onBoard m w
      · exact Or.inl ⟨he,hq⟩
      · right
        have h := mt (onBoard_iff_quadrants he).mpr hq
        rcases not_and_or.mp h with hbad | hbad
        · obtain ⟨j,hj,hjt,hP⟩ := exists_bad_after_prefix hF hbad
          exact ⟨j,mem_Ico.mpr ⟨hj,lt_of_le_of_lt hjt (mem_range.mp ht)⟩,Or.inl ⟨he,hP⟩⟩
        · obtain ⟨j,hj,hjt,hP⟩ := exists_bad_after_prefix hR hbad
          exact ⟨j,mem_Ico.mpr ⟨hj,lt_of_le_of_lt hjt (mem_range.mp ht)⟩,Or.inr ⟨he,hP⟩⟩
    · exact add_le_add le_rfl (sum_le_sum (fun j _ => wordMass_union_le hr (P t j) (R t j)))
  calc
    _ ≤ ∑ t ∈ range (2*m+1),
        (wordMass r (Q t)+∑ j ∈ I, (wordMass r (P t j)+wordMass r (R t j))) :=
      sum_le_sum hBound
    _ = _ := by
      simp only [hR,← two_mul,sum_add_distrib]
      rw [sum_comm (s:=range (2*m+1)) (t:=I)]
      simp only [← mul_sum]
      rfl

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

theorem window_relative {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (k : ℕ) :
    Tendsto (fun m : ℕ => windowMass r m k/walkMass r (diagonal m))
      atTop (𝓝 (survival r k^2)) := by
  let f (u : Word k) := if onQuadrant u then weight r u else 0
  let G (m : ℕ) := walkMass r (diagonal m)
  let F (m : ℕ) := ∑ u : Word k, ∑ v : Word k,
    f u*f v*(walkMass r (diagonal m-endpoint u-endpoint v)/G m)
  have he : (fun m => windowMass r m k/G m) =ᶠ[atTop] F := by
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [windowMass_eq r hm,sum_div]
    unfold F
    apply sum_congr rfl
    intro u _
    rw [sum_div]
    apply sum_congr rfl
    intro v _
    by_cases hu : onQuadrant u <;> by_cases hv : onQuadrant v <;> simp [hu,hv,f,mul_div_assoc]
  have hsum : survival r k = ∑ u, f u := by
    unfold survival wordMass
    apply sum_congr rfl
    intro u _
    by_cases h : onQuadrant u <;> simp [f,h]
  rw [hsum,sq,sum_mul]
  simp only [mul_sum]
  refine (tendsto_finsetSum univ (fun u _ => tendsto_finsetSum univ (fun v _ => ?_))).congr' he.symm
  have hz (m : ℕ) : diagonal m-endpoint u-endpoint v =
      diagonal m+(-(endpoint u).1-(endpoint v).1,-(endpoint u).2-(endpoint v).2) := by
    ext <;> simp <;> ring
  have hshift := walk_shift_ratio hr0 hr1 hr (-(endpoint u).1-(endpoint v).1) (-(endpoint u).2-(endpoint v).2)
  simpa only [hz,G,mul_one] using hshift.const_mul (f u*f v)

private theorem choose_weight {ρ : ℝ} (hρ : ρ<1) : ∃ A : ℝ, 1<A ∧ ρ*A^12<1 := by
  have hc : Continuous (fun A : ℝ => ρ*A^12) := (continuous_id.pow 12).const_mul ρ
  have hwithin : ContinuousWithinAt (fun A : ℝ => ρ*A^12) (Ioi (1:ℝ)) 1 :=
    hc.continuousAt.continuousWithinAt
  have ht : Tendsto (fun A : ℝ => ρ*A^12) (𝓝[>] (1:ℝ)) (𝓝 ρ) := by
    simpa only [ContinuousWithinAt,one_pow,mul_one] using hwithin
  have hmem : ∀ᶠ A : ℝ in 𝓝[>] (1:ℝ), 1<A := self_mem_nhdsWithin
  exact (hmem.and (ht.eventually_lt_const hρ)).exists

theorem board_relative {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => weightedBoard r m/walkMass r (diagonal m)) atTop (𝓝 c) := by
  obtain ⟨Q,hQ0,hQ⟩ := survival_positive_limit hr0 hr
  obtain ⟨θ,ρ,hθ,hρ0,hρ1,hX,hY⟩ := exists_exit_rate hr0 hr
  obtain ⟨A,hA,hAρ⟩ := choose_weight hρ1
  obtain ⟨q,hq0,hq1,hcont⟩ := continuation_bound hr0 hr1 hr hA
  let H := fun m => weightedBoard r m
  let G := fun m => walkMass r (diagonal m)
  let E := fun m : ℕ => 8*(4*(m:ℝ)+1)*q^m/G m
  let s := ρ*A^12
  let L := fun k : ℕ => 4*(s^k/(1-s))
  let C := 4/(1-ρ)
  have hs0 : 0 ≤ s := mul_nonneg hρ0.le (pow_nonneg (zero_lt_one.trans hA).le _)
  have hs1 : s < 1 := hAρ
  have hL : Tendsto L atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).div_const (1-s)).const_mul (4:ℝ)
    simpa only [zero_div,mul_zero] using h
  have hE : Tendsto (fun m => C*E m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (transport_error_relative hr0 hr1 hr hq0.le hq1).const_mul C
  have hQ₂ : Tendsto (fun k => survival r k^2) atTop (𝓝 (Q^2)) := hQ.pow 2
  have hb (k : ℕ) : ∀ᶠ m : ℕ in atTop,
       windowMass r m k/G m-L k-C*E m ≤ H m/G m ∧ H m/G m ≤ windowMass r m k/G m := by
    filter_upwards [hcont,diagonal_positive_eventually hr0 hr1 hr,eventually_ge_atTop (3*k)] with m hC hG hm
    refine ⟨?_,div_le_div_of_nonneg_right (board_le_window hr0.le hm) hG.le⟩
    have hD := defect_bound hr0.le hA hθ.le hρ0.le hρ1 hq0.le hX hY hAρ hG.le hC k
    have hW := (window_le_board_add_defect hr0.le m k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤2)))
    have hdiv := div_le_div_of_nonneg_right hW hG.le
    have he : 8*(4*(m:ℝ)+1)*q^m = E m*G m := by
      unfold E
      exact (div_mul_cancel₀ _ hG.ne').symm
    have hrw :
        (weightedBoard r m+2*(2*(s^k/(1-s))*G m+
          (2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m)))/G m = H m/G m+L k+C*E m := by
      rw [he]
      have hh : 2*(2*(s^k/(1-s))*G m+(2/(1-ρ))*(E m*G m)) = (L k+C*E m)*G m := by
        dsimp only [L,C]
        ring
      rw [hh,add_div,mul_div_cancel_right₀ _ (show G m ≠ 0 from hG.ne'),add_assoc]
    change windowMass r m k/G m ≤
      (weightedBoard r m+2*(2*(s^k/(1-s))*G m+(2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m)))/G m at hdiv
    rw [hrw] at hdiv
    linarith
  refine ⟨Q^2,by positivity,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb'
    have hQL : Tendsto (fun k => survival r k^2-L k) atTop (𝓝 (Q^2)) := by
      simpa only [sub_zero] using hQ₂.sub hL
    obtain ⟨k,hk⟩ := (hQL.eventually_const_lt hb').exists
    have ht : Tendsto (fun m => windowMass r m k/G m-L k-C*E m) atTop
        (𝓝 (survival r k^2-L k)) := by
      simpa only [sub_zero] using ((window_relative hr0 hr1 hr k).sub_const (L k)).sub hE
    filter_upwards [ht.eventually_const_lt hk,hb k] with m hm hg
    exact hm.trans_le hg.1
  · intro b hb'
    obtain ⟨k,hk⟩ := (hQ₂.eventually_lt_const hb').exists
    filter_upwards [(window_relative hr0 hr1 hr k).eventually_lt_const hk,hb k] with m hm hg
    exact hg.2.trans_lt hm

theorem count_ratio_tilt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    Tendsto (fun m : ℕ => (count (m+1):ℝ)/count m) atTop (𝓝 (r^2)⁻¹) := by
  obtain ⟨c,hc,hT⟩ := board_relative hr0 hr1 hr
  let H := fun m => weightedBoard r m
  let G := fun m => walkMass r (diagonal m)
  let R := fun m => H m/G m
  have hG : ∀ᶠ m : ℕ in atTop, 0 < G m := diagonal_positive_eventually hr0 hr1 hr
  have hGs : ∀ᶠ m : ℕ in atTop, 0 < G (m+1) := (tendsto_add_atTop_nat 1).eventually hG
  have hH : ∀ᶠ m : ℕ in atTop, 0 < H m := by
    filter_upwards [hG,hT.eventually_const_lt hc] with m hm hTm
    exact (div_pos_iff_of_pos_right hm).mp hTm
  have hs := walk_shift_ratio hr0 hr1 hr 1 1
  have hd (m : ℕ) : diagonal m+(1,1)=diagonal (m+1) := by ext <;> simp [diagonal]
  have hS : Tendsto (fun m => G (m+1)/G m) atTop (𝓝 1) := by simpa only [G,hd] using hs
  have hRs : Tendsto (fun m => R (m+1)) atTop (𝓝 c) := hT.comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto R atTop (𝓝 c) := hT
  have hlim : Tendsto (fun m => (r^2)⁻¹*((R (m+1)/R m)*(G (m+1)/G m))) atTop (𝓝 (r^2)⁻¹) := by
    simpa only [Pi.div_apply,div_self hc.ne',one_mul,mul_one] using ((hRs.div hR hc.ne').mul hS).const_mul (r^2)⁻¹
  refine hlim.congr' ?_
  filter_upwards [hG,hGs,hH] with m hGm hGsm hHm
  have ht : (R (m+1)/R m)*(G (m+1)/G m)=H (m+1)/H m := by
    dsimp only [R]
    field_simp [hGm.ne',hGsm.ne',hHm.ne']
  rw [ht]
  have hcnt : (count m:ℝ) ≠ 0 := by
    intro h
    simp [H,weightedBoard_eq,h] at hHm
  simp only [H,weightedBoard_eq,show 2*(m+1)=2*m+2 by omega,pow_add]
  field_simp [hcnt,hr0.ne']

theorem count_ratio_cubic :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      Tendsto (fun m : ℕ => (count (m+1):ℝ)/count m) atTop (𝓝 d) := by
  obtain ⟨r,hr0,hr1,hr⟩ := exists_tilt
  exact ⟨(r^2)⁻¹,cubic_root hr0 hr,count_ratio_tilt hr0 hr1 hr⟩


end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def isKnightStep (z : Point) : Prop :=
  (z.1.natAbs=1 ∧ z.2.natAbs=2) ∨ (z.1.natAbs=2 ∧ z.2.natAbs=1)

theorem isKnightStep_decreasing (z : Point) :
    (isKnightStep z ∧ 0 < level z) ↔ ∃ i : Step, vector i=z := by
  constructor
  · rcases z with ⟨x,y⟩
    simp only [isKnightStep,level]
    rintro ⟨h,hl⟩
    have hx (k : ℕ) (h : x.natAbs=k) : x = k ∨ x = -(k:ℤ) := by omega
    have hy (k : ℕ) (h : y.natAbs=k) : y = k ∨ y = -(k:ℤ) := by omega
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rcases hx 1 h1 with (hx' | hx') <;> rcases hy 2 h2 with (hy' | hy')
      · exact ⟨2,by simpa [hx',hy',vector]⟩
      · omega
      · exact ⟨0,by simpa [hx',hy',vector]⟩
      · omega
    · rcases hx 2 h1 with (hx' | hx') <;> rcases hy 1 h2 with (hy' | hy')
      · exact ⟨3,by simpa [hx',hy',vector]⟩
      · exact ⟨1,by simpa [hx',hy',vector]⟩
      · omega
      · omega
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [isKnightStep,vector,level]

def manhattanTo (m : ℕ) (z : Point) : ℤ := |(m:ℤ)-z.1|+|(m:ℤ)-z.2|

theorem board_manhattanTo {m : ℕ} {z : Point} (h : inBoard m z) :
    manhattanTo m z = 2*(m:ℤ)-level z := by
  unfold inBoard at h
  rw [manhattanTo,abs_of_nonneg (sub_nonneg.mpr h.2.2.1),
    abs_of_nonneg (sub_nonneg.mpr h.2.2.2),level]
  ring

theorem exact_step_model {m : ℕ} {z w : Point} (hz : inBoard m z) (hw : inBoard m w) :
    (isKnightStep (w-z) ∧ manhattanTo m w < manhattanTo m z) ↔ ∃ i : Step, vector i=w-z := by
  rw [board_manhattanTo hw,board_manhattanTo hz,← isKnightStep_decreasing]
  have he : level (w-z) = level w-level z := by simp [level]; ring
  rw [he]
  constructor
  · rintro ⟨hK,hle⟩
    exact ⟨hK,by omega⟩
  · rintro ⟨hK,hle⟩
    exact ⟨hK,by omega⟩

private theorem cubic_positive {x : ℝ} (hx : x^3-4*x^2-8*x-4=0) : 0 < x := by
  have he : x^3=4*(x+1)^2 := by nlinarith
  by_contra! h
  rcases eq_or_lt_of_le h with (h | h)
  · subst x
    norm_num at hx
  · have hcube : x^3 < 0 := by nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h]
    nlinarith [sq_nonneg (x+1)]

private theorem cubic_reciprocal {x : ℝ} (hx : x^3-4*x^2-8*x-4=0) :
    4/x+8/x^2+4/x^3=1 := by
  have hpos := cubic_positive hx
  field_simp [hpos.ne']
  nlinarith

theorem cubic_unique {x y : ℝ} (hx : x^3-4*x^2-8*x-4=0) (hy : y^3-4*y^2-8*y-4=0) : x=y := by
  have hcmp {a b : ℝ} (ha : 0 < a) (hab : a < b) : 4/b+8/b^2+4/b^3 < 4/a+8/a^2+4/a^3 := by
    have h1 := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<4) ha hab
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8)
      (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab.le 2)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4)
      (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab.le 3)
    linarith
  rcases lt_trichotomy x y with h | h | h
  · linarith [hcmp (cubic_positive hx) h,cubic_reciprocal hx,cubic_reciprocal hy]
  · exact h
  · linarith [hcmp (cubic_positive hy) h,cubic_reciprocal hx,cubic_reciprocal hy]

end
end KnightPaths

namespace KnightPaths

open Filter
open scoped Topology

/-- The catalog indexing, with board side length `n` at positive indices. -/
def a367558 (n : ℕ) : ℕ := count (n-1)

/-- Kotešovec's consecutive-term conjecture for Kuleshov's knight paths. -/
theorem a367558_ratio :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      (∀ x : ℝ, x^3-4*x^2-8*x-4=0 → x=d) ∧
      Tendsto (fun n : ℕ => (a367558 (n+1):ℝ)/a367558 n) atTop (𝓝 d) := by
  obtain ⟨d,hd,hlim⟩ := count_ratio_cubic
  refine ⟨d,hd,fun x hx => cubic_unique hx hd,?_⟩
  refine (hlim.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply,a367558,Nat.add_sub_cancel,Nat.sub_add_cancel hn]

/-- The published sequence assigns zero to the board of side length zero. -/
def publishedA367558 (n : ℕ) : ℕ := if n = 0 then 0 else a367558 n

/-- The limit for the sequence with the published value at index zero. -/
theorem published_a367558_ratio :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      (∀ x : ℝ, x^3-4*x^2-8*x-4=0 → x=d) ∧
      Tendsto (fun n : ℕ => (publishedA367558 (n+1):ℝ) / publishedA367558 n) atTop (𝓝 d) := by
  obtain ⟨d, hd, hUniq, hLimit⟩ := a367558_ratio
  refine ⟨d, hd, hUniq, hLimit.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [publishedA367558, hn.ne', Nat.succ_ne_zero]


end KnightPaths

theorem OMA.solution : type_of% @OMA.S_oeis_a367558.main := by
  exact KnightPaths.a367558_ratio
