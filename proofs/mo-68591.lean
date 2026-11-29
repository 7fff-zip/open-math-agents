import OMAStatements.S_mo_68591
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
For each fixed integer exponent, the number of subsets of the alphabet
eventually exceeds the number of possible pairs of cardinality and power
sum. Replace one of two colliding subsets in the full alphabet by the other.
-/

open Filter
open scoped BigOperators
open OMA.S_mo_68591

namespace OMA.P_mo_68591

private theorem enough_subsets (p : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (n + 1) * (n ^ (p + 1) + 1) < 2 ^ n := by
  have hlittle := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (p + 2)
    (by norm_num : (1 : ℝ) < 2)
  have hbound := hlittle.bound (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  let n := max N 1
  have hn : 1 ≤ n := le_max_right _ _
  have h := hN n (le_max_left _ _)
  have h₀ : 0 ≤ (n : ℝ) ^ (p + 2) := by positivity
  have h₁ : 0 < (2 : ℝ) ^ n := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg h₀, abs_of_pos h₁] at h
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ (p + 1) := one_le_pow₀ hn'
  refine ⟨n, by omega, ?_⟩
  have inequality : ((n : ℝ) + 1) * ((n : ℝ) ^ (p + 1) + 1) < (2 : ℝ) ^ n := by
    calc
      _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ) ^ (p + 1)) := by
        gcongr <;> linarith
      _ = 4 * (n : ℝ) ^ (p + 2) := by rw [pow_succ (n : ℝ) (p + 1)]; ring
      _ < _ := by linarith
  exact_mod_cast inequality

private theorem collision (p : ℕ) :
    ∃ (n : ℕ), 0 < n ∧
      ∃ s t : Finset (Fin n), s ≠ t ∧ s.card = t.card ∧
        (∑ i ∈ s, (i.val + 1) ^ p) = ∑ i ∈ t, (i.val + 1) ^ p := by
  obtain ⟨n, hn, hbound⟩ := enough_subsets p
  classical
  let total (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, (i.val + 1) ^ p
  have htotal (s : Finset (Fin n)) : total s ≤ n ^ (p + 1) := by
    calc
      _ ≤ ∑ _i ∈ s, n ^ p := Finset.sum_le_sum fun i _ =>
        Nat.pow_le_pow_left (by omega) _
      _ = s.card * n ^ p := by simp
      _ ≤ n ^ (p + 1) := by rw [pow_succ, mul_comm]; gcongr; exact card_finset_fin_le s
  let encode (s : Finset (Fin n)) : Fin (n + 1) × Fin (n ^ (p + 1) + 1) :=
    (⟨s.card, Nat.lt_succ_of_le (card_finset_fin_le s)⟩,
      ⟨total s, Nat.lt_succ_of_le (htotal s)⟩)
  have hnot : ¬ Function.Injective encode := by
    intro h
    apply (not_le_of_gt hbound)
    simpa [Fintype.card_finset] using Fintype.card_le_of_injective encode h
  obtain ⟨s, t, hst, hne⟩ := Function.not_injective_iff.mp hnot
  exact ⟨n, hn, s, t, hne, congrArg (fun x => x.1.val) hst,
    congrArg (fun x => x.2.val) hst⟩

private theorem false_positive (p : ℕ) :
    ∃ (n : ℕ) (_ : 0 < n) (xs : Multiset (Fin n)), xs.card = n ∧
      powerSum (p : ℝ) xs = powerSum (p : ℝ) (Finset.univ : Finset (Fin n)).val ∧
      xs ≠ (Finset.univ : Finset (Fin n)).val := by
  classical
  obtain ⟨n, hn, s, t, hne, hcard, hsum⟩ := collision p
  let all : Finset (Fin n) := Finset.univ
  refine ⟨n, hn, (all \ s).val + t.val, ?_, ?_, ?_⟩
  · rw [Multiset.card_add]
    change (all \ s).card + t.card = n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), ← hcard]
    have hs : s.card ≤ n := card_finset_fin_le s
    simp
    omega
  · let f (i : Fin n) : ℝ := ((i.val + 1 : ℕ) : ℝ) ^ (p : ℝ)
    have heq : (∑ i ∈ s, f i) = ∑ i ∈ t, f i := by
      simpa only [f, Real.rpow_natCast, Nat.cast_pow, Nat.cast_sum] using
        congrArg (fun k : ℕ => (k : ℝ)) hsum
    change (Multiset.map f ((all \ s).val + t.val)).sum = (Multiset.map f all.val).sum
    rw [Multiset.map_add, Multiset.sum_add]
    change (∑ i ∈ all \ s, f i) + (∑ i ∈ t, f i) = ∑ i ∈ all, f i
    rw [← heq]
    exact Finset.sum_sdiff (Finset.subset_univ s)
  · intro heq
    have hnd : ((all \ s).val + t.val).Nodup := by rw [heq]; exact all.nodup
    have hsub : ¬ t ⊆ s := fun ht => hne ((Finset.eq_of_subset_of_card_le ht hcard.le).symm)
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hsub
    have hmem : i ∈ (all \ s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, his⟩
    exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2) hmem hit

end OMA.P_mo_68591

open OMA.P_mo_68591 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68591.main) := by
  rintro ⟨cutoff, hc⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (max cutoff 0)
  have hpos : 0 < (p : ℝ) := lt_of_le_of_lt (le_max_right cutoff 0) hp
  have hcut : cutoff < (p : ℝ) := lt_of_le_of_lt (le_max_left cutoff 0) hp
  obtain ⟨n, hn, xs, hcard, hsum, hneq⟩ := false_positive p
  exact hneq (hc n hn p hpos hcut xs hcard hsum)
