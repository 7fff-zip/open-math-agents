import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1

/-!
Two residue classes modulo three double the size of a
three-term-free set in an interval three times as long. After k lifts,
the square of the three-term extremal number gains a factor of 4^k.
This gain pays for passage to a shorter arithmetic progression on which
a four-term-free set concentrates. Strong induction removes all such
progressions, including ones with nonunit common difference.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
  (maxCard_monotone no_positive_step extremizer card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- The two residue classes of a three-term-free ternary digit lift. -/
def H1 : Prop :=
  ∀ M : ℕ, 2 * r 3 M ≤ r 3 (3 * M)

/-- The remaining cubic estimate for sets with no heavy affine subprogression. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ k M a s : ℕ, 0 < M → M < N → 3 ^ k * M ≤ N → 0 < s →
      N * (2 ^ k) ^ 2 * ((Icc 1 M).filter (fun x => a + s * (x - 1) ∈ A)).card ^ 3
        < M * A.card ^ 3) →
    A.card ^ 3 ≤ K * N * (r 3 N) ^ 2

/-- The last ternary digit can be chosen in two ways independently of any
three-term-progression-free set in the higher digits. -/
theorem ternary_lift (n : ℕ) : 2 * r 3 n ≤ r 3 (3 * n) := by
  classical
  obtain ⟨S, hS, hfree, hc⟩ := extremizer (k := 3) (by decide) n
  let D₀ := S.image (fun u => 3 * u)
  let D₁ := S.image (fun u => 3 * u - 1)
  have decode (x : ℕ) (hx : x ∈ D₀ ∪ D₁) :
      ∃ u ∈ S, ∃ e : ℕ, e ≤ 1 ∧ x + e = 3 * u := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact ⟨u, hu, 0, by decide, by simp⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      have hu1 := (Finset.mem_Icc.mp (hS hu)).1
      exact ⟨u, hu, 1, by decide, by omega⟩
  have hsub : D₀ ∪ D₁ ⊆ Icc 1 (3 * n) := by
    intro x hx
    obtain ⟨u, hu, e, he, hxe⟩ := decode x hx
    obtain ⟨hu1,hun⟩ := Finset.mem_Icc.mp (hS hu)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hd : Disjoint D₀ D₁ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, h⟩ := Finset.mem_image.mp hy
    have hv1 := (Finset.mem_Icc.mp (hS hv)).1
    omega
  have hcard : (D₀ ∪ D₁).card = 2 * r 3 n := by
    have h₀ : D₀.card = S.card := Finset.card_image_of_injective _ (by
      intro a b h
      dsimp at h
      omega)
    have h₁ : D₁.card = S.card := Finset.card_image_of_injective _ (by
      intro a b h
      dsimp at h
      omega)
    rw [Finset.card_union_of_disjoint hd,h₀,h₁,hc]
    omega
  have hnew : ((D₀ ∪ D₁ : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide)
    rintro ⟨a, d, hdpos, hp⟩
    obtain ⟨u, hu, e, he, hxe⟩ := decode a (by simpa using hp 0 (by decide))
    obtain ⟨v, hv, f, hf, hyf⟩ := decode (a+d) (by simpa using hp 1 (by decide))
    obtain ⟨w, hw, g, hg, hzg⟩ := decode (a+2*d) (hp 2 (by decide))
    have digits : e = f ∧ f = g := by
      interval_cases e <;> interval_cases f <;> interval_cases g <;> omega
    have huv : u < v := by omega
    have hmid : w = v + (v-u) := by omega
    apply no_positive_step (by decide : 1 < 3) hfree
    refine ⟨u, v-u, by omega, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hu
    · simpa [show u + (v-u) = v by omega] using hv
    · simpa [show u + 2*(v-u) = w by omega] using hw
  rw [← hcard]
  exact card_le_maxCard hsub hnew

theorem iterate_lift (h : H1) (k M : ℕ) :
    2 ^ k * r 3 M ≤ r 3 (3 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) * r 3 M = 2 * (2 ^ k * r 3 M) := by rw [pow_succ]; ring
      _ ≤ 2 * r 3 (3 ^ k * M) := Nat.mul_le_mul_left 2 ih
      _ ≤ r 3 (3 * (3 ^ k * M)) := h _
      _ = r 3 (3 ^ (k + 1) * M) := by rw [pow_succ]; ring_nf

/-- The base-nineteen family with eight choices per digit is already inside
the cubic comparison, even though its count of three-term progressions per
unit length is unbounded. -/
theorem eight_digit_bound (m : ℕ) :
    (8 ^ m : ℕ) ^ 3 ≤ 2 * 19 ^ m * (r 3 (19 ^ m)) ^ 2 := by
  have single : 1 ≤ r 3 1 := by
    have subset : ({1} : Finset ℕ) ⊆ Icc 1 1 := by simp
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
      apply free_of_noAP (by decide)
      rintro ⟨b, d, hd, points⟩
      have first := points 0 (by decide)
      have second := points 1 (by decide)
      simp at first second
      omega
    simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard subset free
  refine Nat.twoStepInduction
    (motive := fun t => (8 ^ t : ℕ) ^ 3 ≤ 2 * 19 ^ t * (r 3 (19 ^ t)) ^ 2)
    ?_ ?_ ?_ m
  · change 1 ≤ 2 * (r 3 1) ^ 2
    calc
      1 ≤ 2 * (1 : ℕ) ^ 2 := by decide
      _ ≤ 2 * (r 3 1) ^ 2 := by gcongr
  · have four : 4 ≤ r 3 19 := calc
      4 = 4 * 1 := by decide
      _ ≤ 4 * r 3 1 := Nat.mul_le_mul_left 4 single
      _ ≤ r 3 9 := iterate_lift ternary_lift 2 1
      _ ≤ r 3 19 := maxCard_monotone 3 (by decide : 9 ≤ 19)
    change 512 ≤ 38 * (r 3 19) ^ 2
    calc
      512 ≤ 38 * (4 : ℕ) ^ 2 := by decide
      _ ≤ 38 * (r 3 19) ^ 2 := by gcongr
  · intro n ih _
    have embed : 3 ^ 5 * 19 ^ n ≤ (19 : ℕ) ^ (n + 2) := by
      rw [pow_add, mul_comm (19 ^ n)]
      exact Nat.mul_le_mul_right _ (by decide : 3 ^ 5 ≤ (19 : ℕ) ^ 2)
    have grow : 32 * r 3 (19 ^ n) ≤ r 3 (19 ^ (n + 2)) :=
      (iterate_lift ternary_lift 5 (19 ^ n)).trans (maxCard_monotone 3 embed)
    calc
      (8 ^ (n + 2) : ℕ) ^ 3 = (8 ^ n) ^ 3 * (8 ^ 2) ^ 3 := by rw [pow_add, mul_pow]
      _ ≤ (2 * 19 ^ n * (r 3 (19 ^ n)) ^ 2) * (361 * 1024) :=
        Nat.mul_le_mul ih (by decide)
      _ = 2 * 19 ^ (n + 2) * (32 * r 3 (19 ^ n)) ^ 2 := by rw [pow_add]; ring
      _ ≤ 2 * 19 ^ (n + 2) * (r 3 (19 ^ (n + 2))) ^ 2 := by gcongr


theorem free_on_progression {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree 4) (M a s : ℕ) (hs : 0 < s) :
    (↑((Icc 1 M).filter (fun x => a + s * (x - 1) ∈ A)) : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (by decide)
  rintro ⟨b, d, hd, points⟩
  have hb : 1 ≤ b := by
    have hb' := (mem_Icc.mp (mem_filter.mp (points 0 (by decide))).1).1
    simpa using hb'
  apply no_positive_step (by decide : 1 < 4) hf
  refine ⟨a + s * (b - 1), s * d, Nat.mul_pos hs hd, ?_⟩
  intro i hi
  have hpoint := (mem_filter.mp (points i hi)).2
  have sub_eq : b + i * d - 1 = (b - 1) + i * d := by omega
  rw [sub_eq] at hpoint
  have eqn : a + s * (b - 1 + i * d) = a + s * (b - 1) + i * (s * d) := by ring
  rw [← eqn]
  exact hpoint

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H1 := by
  rintro lift ⟨K, uniform⟩
  refine ⟨K, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN hA hf
    by_contra! oversized
    apply (not_le_of_gt oversized)
    exact uniform N A hN hA hf
      (by
        intro k M a s hM hMN hk hs
        by_contra! heavy
        let B := (Icc 1 M).filter (fun x => a + s * (x - 1) ∈ A)
        have hB : B ⊆ Icc 1 M := Finset.filter_subset _ _
        have small := ih M hMN B hM hB (free_on_progression hf M a s hs)
        have amp : 2 ^ k * r 3 M ≤ r 3 N :=
          (iterate_lift lift k M).trans (maxCard_monotone 3 hk)
        have bound : M * A.card ^ 3 ≤ M * (K * N * (r 3 N) ^ 2) := calc
          M * A.card ^ 3 ≤ N * (2 ^ k) ^ 2 * B.card ^ 3 := heavy
          _ ≤ N * (2 ^ k) ^ 2 * (K * M * (r 3 M) ^ 2) :=
            Nat.mul_le_mul_left _ small
          _ = M * (K * N * (2 ^ k * r 3 M) ^ 2) := by ring
          _ ≤ M * (K * N * (r 3 N) ^ 2) := by gcongr
        exact (not_le_of_gt oversized) (Nat.le_of_mul_le_mul_left bound hM))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1
