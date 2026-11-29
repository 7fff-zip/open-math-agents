import OMAStatements.S_oeis_a064114
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
A minimal counterexample to Eldar's conjecture must be primitive: each of its
proper unitary divisors is strictly deficient. A pseudoperfect unitary divisor
supplies a representation of the original number by scaling its subset.
A perfect unitary divisor supplies such a subset by deleting itself.
-/
namespace OMA.R_oeis_a064114_R1

open OMA.S_oeis_a064114

/-- Odd primitive unitary-abundant numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) → IsUnitaryPseudoperfect n

/-- Even primitive candidates left after excluding factors 5 and unitary factors 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) → IsUnitaryPseudoperfect n

lemma lift_subset {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (cop : m.Coprime k)
    (h : IsUnitaryPseudoperfect m) : IsUnitaryPseudoperfect (m*k) := by
  obtain ⟨s,sub,total⟩ := h
  refine ⟨s.image (fun d => d*k), ?_, ?_⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ud,less⟩ := Finset.mem_filter.mp (sub hd)
    obtain ⟨dv,cd⟩ := Finset.mem_filter.mp ud
    have div := Nat.dvd_of_mem_divisors dv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_right div _,
      (Nat.mul_pos hm hk).ne'⟩, ?_⟩, Nat.mul_lt_mul_of_pos_right less hk⟩
    rw [Nat.mul_div_mul_right _ _ hk]
    exact cd.mul_left (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd div) cop.symm)
  · rw [Finset.sum_image (fun _ _ _ _ hxy => Nat.mul_right_cancel hk hxy),
      ← Finset.sum_mul, total]

lemma unitary_lift {n d : ℕ} (hn : 0 < n) (hd : d ∈ unitaryDivisors n)
    (hs : IsUnitaryPseudoperfect d) : IsUnitaryPseudoperfect n := by
  obtain ⟨mem,cop⟩ := Finset.mem_filter.mp hd
  have dv := Nat.dvd_of_mem_divisors mem
  have mul := Nat.mul_div_cancel' dv
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dv hn
  have kpos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn dv) dpos
  exact mul ▸ lift_subset dpos kpos cop hs

lemma perfect_subset {n : ℕ} (hn : 0 < n) (h : usigma n = 2*n) :
    IsUnitaryPseudoperfect n := by
  have mem : n ∈ unitaryDivisors n := by
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors_self n hn.ne', by simp [Nat.div_self hn]⟩
  refine ⟨(unitaryDivisors n).erase n, ?_, ?_⟩
  · intro x hx
    obtain ⟨ne,mem'⟩ := Finset.mem_erase.mp hx
    have le := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp mem').1)
    exact Finset.mem_filter.mpr ⟨mem', by omega⟩
  · have sum := Finset.sum_erase_add (unitaryDivisors n) id mem
    change (∑ x ∈ (unitaryDivisors n).erase n, x) + n = usigma n at sum
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064114.main := by
  intro oddPart evenPart n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨hn,abund,absent⟩
    by_contra hten
    have primitive : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d := by
      intro d hd lt
      have dv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      have pos := Nat.pos_of_dvd_of_pos dv hn
      have no : ¬ IsUnitaryPseudoperfect d := fun hs => absent (unitary_lift hn hd hs)
      by_contra! ge
      rcases Nat.eq_or_lt_of_le ge with eq | gt
      · exact no (perfect_subset pos eq.symm)
      · exact hten (dvd_trans (ih d lt ⟨pos,gt,no⟩) dv)
    by_cases two : 2 ∣ n
    · have five : ¬ 5 ∣ n := by omega
      have six : 6 ∉ unitaryDivisors n := by
        intro h6
        apply absent (unitary_lift hn h6 ?_)
        exact ⟨{1,2,3}, by decide, by decide⟩
      exact absent (evenPart n hn two five six abund primitive)
    · exact absent (oddPart n hn two abund primitive)
end OMA.R_oeis_a064114_R1
