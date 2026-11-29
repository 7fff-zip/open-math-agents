import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1
import Mathlib.NumberTheory.Bertrand

/-! Embed a largest progression-free subset of the interval in a prime cyclic group
of order between twice and four times its length. The fourth power of the
logarithm absorbs the cubic number of colors and the loss in the embedding. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (apFree_iff card_le_r exists_maximizer)

/-- Fourth logarithmic saving for sets avoiding four-term progressions in prime cyclic groups.
The interval density bound in Quasipolynomial Bounds for Arithmetic Progressions gives
this estimate by taking least nonnegative representatives and using a fifth logarithmic power. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + i • d ∈ B) →
    (Nat.log 4 p) ^ 4 * B.card < p

/-- Inside a short interval the two midpoint sums are below the modulus, so a
modular progression lifts to an integer progression, possibly in reverse order. -/
def H2 : Prop :=
  ∀ (N p k : ℕ) (A : Finset ℕ), 2 * N < p → 2 ≤ k → A ⊆ Finset.Icc 1 N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + i • d ∈ A.image (fun n : ℕ => (n : ZMod p))) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

lemma color_of_density {N q : ℕ} (h : q * r 4 N < N) (f : ℕ → Fin q) :
    ∃ x d : ℕ, 0 < d ∧ ∀ i < 4,
      x + i * d ∈ Finset.Icc 1 N ∧ f (x + i * d) = f x := by
  classical
  let I := Finset.Icc 1 N
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := I) (t := Finset.univ) (f := f) (n := r 4 N)
    (fun _ _ => Finset.mem_univ _) (by simpa [I] using h)
  let A := I.filter (fun x => f x = c)
  have hfree : ¬ (A : Set ℕ).IsAPOfLengthFree 4 := fun hf =>
    hc.not_ge (card_le_r (Finset.filter_subset _ _) hf)
  have hprog : ∃ x d : ℕ, 0 < d ∧ ∀ i < 4, x + i * d ∈ A := by
    by_contra h
    exact hfree ((apFree_iff (by decide : 1 < 4)).mpr h)
  obtain ⟨x, d, hd, hA⟩ := hprog
  have hx : x ∈ A := by simpa using hA 0 (by decide)
  refine ⟨x, d, hd, fun i hi => ?_⟩
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp (hA i hi)
  exact ⟨hm, he.trans (Finset.mem_filter.mp hx).2.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H1 := by
  classical
  intro hcyclic hlift
  obtain ⟨P, hP⟩ := eventually_atTop.mp hcyclic
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop 128] with j hj hlarge
  let N := 4 ^ j
  have hjN : j < N := Nat.lt_pow_self (by decide : 1 < 4)
  obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨A, hA, hfree, hmax⟩ := exists_maximizer (by decide : 1 < 4) N
  let B := A.image (fun n : ℕ => (n : ZMod p))
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hxN := (Finset.mem_Icc.mp (hA hx)).2
    have hyN := (Finset.mem_Icc.mp (hA hy)).2
    simpa only [Nat.mod_eq_of_lt (show x < p by omega),
      Nat.mod_eq_of_lt (show y < p by omega)] using (ZMod.natCast_eq_natCast_iff' x y p).mp he
  have hB := hP p (by omega) hp B (fun h =>
    (apFree_iff (by decide : 1 < 4)).mp hfree (hlift N p 4 A hlow (by decide) hA h))
  rw [hcard] at hB
  have hlog : j ≤ Nat.log 4 p := Nat.le_log_of_pow_le (by decide) (show N ≤ p by omega)
  have hcoef : 4 * (4 * (j + 1) ^ 3) ≤ (Nat.log 4 p) ^ 4 := calc
    _ ≤ 4 * (4 * (2 * j) ^ 3) := by
      gcongr
      omega
    _ = 128 * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := Nat.mul_le_mul_right _ hlarge
    _ = j ^ 4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hlog 4
  apply color_of_density
  change 4 * (j + 1) ^ 3 * r 4 N < N
  rw [hmax]
  have h := (Nat.mul_le_mul_right A.card hcoef).trans_lt hB
  rw [Nat.mul_assoc 4 (4 * (j + 1) ^ 3)] at h
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1
