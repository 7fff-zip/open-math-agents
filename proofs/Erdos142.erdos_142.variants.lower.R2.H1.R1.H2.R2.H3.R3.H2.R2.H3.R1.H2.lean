import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R2_H3_R1
import Mathlib

namespace OMAProofModEmbedImage

/-- The image of a `k`-progression-free subset of `[1, N]` in `ZMod p`, `p > 2N`, is
`k`-progression-free (same argument as `OMAProofModEmbed.solve`). -/
theorem solve (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈
      S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨by omega⟩
  have hSb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  rintro ⟨a, d, hd, hmem⟩
  have hex : ∀ i : Fin k, ∃ s ∈ S, (s : ZMod p) = a + ((i : ℕ) : ZMod p) * d := fun i => by
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (hmem i i.2)
    exact ⟨s, hs, he⟩
  choose s hsS hsE using hex
  let y : ℕ → ℤ := fun i => if h : i < k then (s ⟨i, h⟩ : ℤ) else 0
  have hyS : ∀ i (hi : i < k), ∃ v ∈ S, (v : ℤ) = y i := fun i hi =>
    ⟨s ⟨i, hi⟩, hsS _, by simp [y, hi]⟩
  have hyE : ∀ i (hi : i < k), ((y i : ℤ) : ZMod p) = a + (i : ZMod p) * d := fun i hi => by
    simp only [y, dif_pos hi, Int.cast_natCast]; exact hsE ⟨i, hi⟩
  have hyb : ∀ i (hi : i < k), 1 ≤ y i ∧ y i ≤ N := fun i hi => by
    obtain ⟨v, hv, hvy⟩ := hyS i hi
    have := hSb v hv; rw [← hvy]; constructor <;> omega
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = y 1 - y 0 := ⟨_, rfl⟩
  have hstep : ∀ i, i + 1 < k → y (i + 1) - y i = e := by
    intro i hi
    have hz : ((y (i + 1) - y i - e : ℤ) : ZMod p) = 0 := by
      rw [he]; push_cast
      rw [hyE (i + 1) hi, hyE i (by omega), hyE 1 (by omega), hyE 0 (by omega)]
      push_cast; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have b1 := hyb (i + 1) hi; have b2 := hyb i (by omega)
    have b3 := hyb 1 (by omega); have b4 := hyb 0 (by omega)
    have := Int.eq_zero_of_abs_lt_dvd hz (by rw [abs_lt]; constructor <;> omega)
    linarith
  have hap : ∀ i, i < k → y i = y 0 + i * e := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      have := hstep i hi
      have := ih (by omega)
      push_cast; linarith
  have he0 : e ≠ 0 := by
    intro h0
    apply hd
    have h1 := hyE 1 (by omega); have h0' := hyE 0 (by omega)
    have : y 1 = y 0 := by omega
    rw [this, h0'] at h1
    simpa using h1
  rcases lt_or_gt_of_ne he0 with hlt | hgt
  · apply hfree
    obtain ⟨v, hv, hvy⟩ := hyS (k - 1) (by omega)
    refine ⟨v, (-e).toNat, by omega, fun i hi => ?_⟩
    obtain ⟨w, hw, hwy⟩ := hyS (k - 1 - i) (by omega)
    have e1 := hap (k - 1) (by omega)
    have e2 := hap (k - 1 - i) (by omega)
    have hc : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have : v + i * (-e).toNat = w := by
      zify; rw [hc, hvy, hwy, e1, e2]
      push_cast [show i ≤ k - 1 by omega, show 1 ≤ k by omega]; ring
    rw [this]; exact hw
  · apply hfree
    obtain ⟨v, hv, hvy⟩ := hyS 0 (by omega)
    refine ⟨v, e.toNat, by omega, fun i hi => ?_⟩
    obtain ⟨w, hw, hwy⟩ := hyS i hi
    have e2 := hap i hi
    have hc : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
    have : v + i * e.toNat = w := by
      zify; rw [hc, hvy, hwy, e2]
    rw [this]; exact hw

end OMAProofModEmbedImage

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R2_H3_R1.H2 := by
  intro k N p hk _ hp S hS hfree
  exact OMAProofModEmbedImage.solve k N p (by omega) hp S hS hfree
