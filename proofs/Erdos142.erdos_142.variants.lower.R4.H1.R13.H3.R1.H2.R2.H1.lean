import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R2.H1 | PR 75341 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3ap

theorem lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a d : ZMod p) (hd : d ≠ 0)
    (hmem : ∀ i : ℕ, i < k → a + i * d ∈ S.image (fun x : ℕ => (x : ZMod p))) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  have hex : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + i * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  have hxS : ∀ i < k, x i ∈ S := fun i hi => (hx i hi).1
  have hxN : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hxeq : ∀ i < k, (x i : ZMod p) = a + i * d := fun i hi => (hx i hi).2
  have step : ∀ i, i + 1 < k → (x (i+1) : ℤ) - x i = (x 1 : ℤ) - x 0 := by
    intro i hi
    have h1 := hxeq (i+1) hi
    have h0 := hxeq i (by omega)
    have g1 := hxeq 1 (by omega)
    have g0 := hxeq 0 (by omega)
    have hz : (((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h1, h0, g1, g0]; push_cast; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hb1 := hxN (i+1) hi
    have hb0 := hxN i (by omega)
    have hc1 := hxN 1 (by omega)
    have hc0 := hxN 0 (by omega)
    have habs : |((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0))| < (p : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hz habs
    omega
  have lin : ∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := step n hn
      have h2 := ih (by omega)
      push_cast
      linear_combination h1 + h2
  have he0 : (x 1 : ℤ) - x 0 ≠ 0 := by
    intro h0
    apply hd
    have g1 := hxeq 1 (by omega)
    have g0 := hxeq 0 (by omega)
    have h3 : x 1 = x 0 := by omega
    rw [h3, g0] at g1
    simpa using g1
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine ⟨x (k-1), (x 0 - x 1 : ℕ), by omega, fun i hi => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = i + m := ⟨k - 1 - i, by omega⟩
    have h1 := lin m (by omega)
    have h2 := lin (k-1) (by omega)
    have hc : ((k - 1 : ℕ) : ℤ) = (i : ℤ) + (m : ℤ) := by exact_mod_cast hm
    have h01 : ((x 0 - x 1 : ℕ) : ℤ) = (x 0 : ℤ) - x 1 := by
      have : x 1 ≤ x 0 := by omega
      push_cast [this]; ring
    have key : x (k-1) + i * (x 0 - x 1) = x m := by
      have : ((x (k-1) + i * (x 0 - x 1 : ℕ) : ℕ) : ℤ) = x m := by
        push_cast [h01]
        rw [h1, h2, hc]
        ring
      exact_mod_cast this
    rw [key]; exact hxS m (by omega)
  · refine ⟨x 0, (x 1 - x 0 : ℕ), by omega, fun i hi => ?_⟩
    have h1 := lin i hi
    have h01 : ((x 1 - x 0 : ℕ) : ℤ) = (x 1 : ℤ) - x 0 := by
      have : x 0 ≤ x 1 := by omega
      push_cast [this]; ring
    have key : x 0 + i * (x 1 - x 0) = x i := by
      have : ((x 0 + i * (x 1 - x 0 : ℕ) : ℕ) : ℤ) = x i := by
        push_cast [h01]
        rw [h1]
      exact_mod_cast this
    rw [key]; exact hxS i hi

end LB3ap

namespace LB3n

theorem norm_embed : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 1 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → 2 ≤ S.card →
    ∃ (p : ℕ) (E : Finset (ZMod p)), p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      E.card = S.card ∧ (0 : ZMod p) ∈ E ∧ (1 : ZMod p) ∈ E ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  intro k N S hk hN hS hfree hcard
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s0, hs0, s1, hs1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have cast_inj : ∀ x ∈ S, ∀ y ∈ S, (x : ZMod p) = y → x = y := by
    intro x hx y hy hxy
    have hx' : x < p := by have := (Finset.mem_Icc.mp (hS hx)).2; omega
    have hy' : y < p := by have := (Finset.mem_Icc.mp (hS hy)).2; omega
    have := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this
  have hdiff : ((s1 : ZMod p) - s0) ≠ 0 := by
    intro h
    exact hne (cast_inj s0 hs0 s1 hs1 (sub_eq_zero.mp h).symm)
  set u : ZMod p := ((s1 : ZMod p) - s0)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hdiff
  let f : ℕ → ZMod p := fun x => ((x : ZMod p) - s0) * u
  refine ⟨p, S.image f, hp, hlt, by omega, ?_, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have h1 : ((x : ZMod p) - s0) * u = ((y : ZMod p) - s0) * u := hxy
    have h2 := mul_right_cancel₀ hu0 h1
    exact cast_inj x hx y hy (sub_left_inj.mp h2)
  · refine Finset.mem_image.mpr ⟨s0, hs0, ?_⟩
    show ((s0 : ZMod p) - s0) * u = 0
    simp
  · refine Finset.mem_image.mpr ⟨s1, hs1, ?_⟩
    show ((s1 : ZMod p) - s0) * u = 1
    rw [hu]
    exact mul_inv_cancel₀ hdiff
  · rintro ⟨a, d, hd, hmem⟩
    apply hfree
    have hd' : d * u⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero hu0)
    refine LB3ap.lift k N p hk hlt S hS (a * u⁻¹ + s0) (d * u⁻¹) hd' (fun i hi => ?_)
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (hmem i hi)
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    have h1 : ((x : ZMod p) - s0) * u = a + (i : ZMod p) * d := hfx
    have h2 : (x : ZMod p) - s0 = (a + (i : ZMod p) * d) * u⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    show (x : ZMod p) = a * u⁻¹ + s0 + (i : ZMod p) * (d * u⁻¹)
    calc (x : ZMod p) = (x : ZMod p) - s0 + s0 := by ring
      _ = (a + (i : ZMod p) * d) * u⁻¹ + s0 := by rw [h2]
      _ = a * u⁻¹ + s0 + (i : ZMod p) * (d * u⁻¹) := by ring

end LB3n

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2.H1 := LB3n.norm_embed
