import OMAStatements.S_mo_260770
import Mathlib

/-! Proof: by strong induction on k, P(X_n = k) converges. For 0 < z <= 1 the generating function
equals the first k terms plus z^k P(X = k) plus a tail of size at most z^(k+1); letting n grow and
then z small gives the k-th coefficient. Summing over j <= k gives the distribution functions. -/

open Filter Topology

namespace P260770
open OMA.S_mo_260770

lemma key (c : ℕ → ℝ) (hc : IsLaw c) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    |pgf c z - ∑ j ∈ Finset.range k, z ^ j * c j - z ^ k * c k| ≤ z ^ (k + 1) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hsum : Summable (fun j => z ^ j * c j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hz0 _) (hc0 j))
      (fun j => ?_) hc1.summable
    calc z ^ j * c j ≤ 1 * c j :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hz0 hz1) (hc0 j)
      _ = c j := one_mul _
  have h1 := hsum.sum_add_tsum_nat_add k
  have hsum2 : Summable (fun j => z ^ (j + k) * c (j + k)) :=
    (summable_nat_add_iff k).mpr hsum
  have h2 := hsum2.tsum_eq_zero_add
  have hdiff : pgf c z - ∑ j ∈ Finset.range k, z ^ j * c j - z ^ k * c k =
      ∑' j, z ^ (j + 1 + k) * c (j + 1 + k) := by
    unfold pgf
    rw [← h1, h2]
    simp
  rw [hdiff]
  have hnn : 0 ≤ ∑' j, z ^ (j + 1 + k) * c (j + 1 + k) :=
    tsum_nonneg (fun j => mul_nonneg (pow_nonneg hz0 _) (hc0 _))
  rw [abs_of_nonneg hnn]
  have hcs : Summable (fun j => c (j + 1 + k)) := by
    have := (summable_nat_add_iff (k + 1)).mpr hc1.summable
    simpa [add_comm, add_left_comm, add_assoc] using this
  have hle : ∀ j, z ^ (j + 1 + k) * c (j + 1 + k) ≤ z ^ (k + 1) * c (j + 1 + k) := by
    intro j
    apply mul_le_mul_of_nonneg_right _ (hc0 _)
    apply pow_le_pow_of_le_one hz0 hz1
    omega
  calc ∑' j, z ^ (j + 1 + k) * c (j + 1 + k)
      ≤ ∑' j, z ^ (k + 1) * c (j + 1 + k) :=
        Summable.tsum_le_tsum hle
          ((summable_nat_add_iff (k + 1)).mpr hsum |>.congr (fun j => by ring_nf)) (hcs.mul_left _)
    _ = z ^ (k + 1) * ∑' j, c (j + 1 + k) := tsum_mul_left
    _ ≤ z ^ (k + 1) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz0 _)
        rw [← hc1.tsum_eq]
        exact tsum_comp_le_tsum_of_inj hc1.summable hc0 (i := fun j => j + 1 + k)
          (fun a b h => by simpa using h)
    _ = z ^ (k + 1) := mul_one _

lemma pmf_tendsto (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (hp : ∀ n, IsLaw (p n)) (hq : IsLaw q)
    (hψ : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Tendsto (fun n => pgf (p n) z) atTop (𝓝 (pgf q z))) :
    ∀ k : ℕ, Tendsto (fun n => p n k) atTop (𝓝 (q k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [Metric.tendsto_atTop]
  intro ε hε
  set z : ℝ := min (1 / 2) (ε / 4) with hzdef
  have hz0 : 0 < z := lt_min (by norm_num) (by linarith)
  have hz1 : z ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hzε : z ≤ ε / 4 := min_le_right _ _
  have hS : Tendsto (fun n => ∑ j ∈ Finset.range k, z ^ j * p n j) atTop
      (𝓝 (∑ j ∈ Finset.range k, z ^ j * q j)) := by
    apply tendsto_finsetSum
    intro j hj
    exact (ih j (Finset.mem_range.mp hj)).const_mul _
  have hD := (hψ z hz0.le hz1).sub hS
  rw [Metric.tendsto_atTop] at hD
  have hzk : 0 < z ^ (k + 1) := pow_pos hz0 _
  obtain ⟨N, hN⟩ := hD _ hzk
  refine ⟨N, fun n hn => ?_⟩
  have e1 := key (p n) (hp n) z hz0.le hz1 k
  have e2 := key q hq z hz0.le hz1 k
  have e3 := hN n hn
  rw [Real.dist_eq] at e3 ⊢
  have hpow : z ^ (k + 1) = z ^ k * z := pow_succ z k
  have hzk' : 0 < z ^ k := pow_pos hz0 _
  rw [abs_lt] at e3
  rw [abs_le] at e1 e2
  have up : z ^ k * (p n k - q k) < z ^ k * (3 * z) := by nlinarith
  have lo : z ^ k * (-(3 * z)) < z ^ k * (p n k - q k) := by nlinarith
  have up' := lt_of_mul_lt_mul_left up hzk'.le
  have lo' := lt_of_mul_lt_mul_left lo hzk'.le
  rw [abs_lt]
  constructor <;> linarith

end P260770

theorem OMA.solution : type_of% @OMA.S_mo_260770.main := by
  intro p q hp hq hψ k
  exact tendsto_finsetSum _ (fun j _ => P260770.pmf_tendsto p q hp hq hψ j)

