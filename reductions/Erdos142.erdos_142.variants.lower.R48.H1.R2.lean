import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48
import Mathlib.NumberTheory.Bertrand

/-! Embed an extremal interval set into a prime cyclic group of order
between twice and four times the interval length. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2

open Asymptotics Erdos142 Filter Real

/-- Cyclic supersaturation at inverse-square-logarithmic density.
Average over affine copies of a shorter interval in the prime field.
The quasipolynomial progression bound allows the shorter interval to
have length less than any fixed positive power of the prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ A : Finset (ZMod p),
    (p : ℝ) / (log p) ^ 2 ≤ A.card →
    p ≤ (A.offDiag.filter (fun xy ↦ ∀ i : Fin k,
      xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ A)).card

/-- Rectification in a half interval. Consecutive signed differences
are congruent and lie strictly between minus and plus half the modulus,
so they coincide. Reversing a decreasing sequence gives a natural AP. -/
def H2 : Prop :=
  ∀ (k N p : ℕ), 3 ≤ k → 2 * N < p → ∀ (a d : ZMod p), d ≠ 0 →
    ∀ f : Fin k → ℕ, (∀ i, f i ∈ Finset.Icc 1 N) →
    (∀ i, (f i : ZMod p) = a + (i.val : ZMod p) * d) →
    (Set.range f).IsAPOfLength k

lemma card_bound (hcount : H1) (hlift : H2) {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ 4 * ((N : ℝ) / (log N) ^ 2) := by
  classical
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hcount k hk)
  filter_upwards [eventually_ge_atTop P, eventually_gt_atTop 1] with N hNP hN
  obtain ⟨p, hp, hlow, hupp⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast (show N ≤ p by omega)
  have hlog := Real.log_le_log (by linarith : 0 < (N : ℝ)) hNp
  have hpos := Real.log_pos hNr
  have hthreshold : (p : ℝ) / (log p) ^ 2 ≤ 4 * ((N : ℝ) / (log N) ^ 2) := calc
    _ ≤ (p : ℝ) / (log N) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hpos.le hlog 2
    _ ≤ (4 * (N : ℝ)) / (log N) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show p ≤ 4 * N by omega)
    _ = _ := by ring
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  have hn : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    have hkp : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hkp (he ▸ hAP)).elim
  obtain ⟨S, hS, hfree, he⟩ := Nat.sSup_mem hn hb
  change S.card = r k N at he
  rw [← he]
  by_contra! hlarge
  let A := S.image (fun n : ℕ ↦ (n : ZMod p))
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy heq
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    simpa [Nat.mod_eq_of_lt (show x < p by omega), Nat.mod_eq_of_lt (show y < p by omega)]
      using (ZMod.natCast_eq_natCast_iff' x y p).mp heq
  have hA : A.card = S.card := Finset.card_image_of_injOn hinj
  have hc := hP p (by omega) hp A (by rw [hA]; exact hthreshold.trans hlarge.le)
  obtain ⟨⟨a,b⟩, hab⟩ := Finset.card_pos.mp (lt_of_lt_of_le hp.pos hc)
  obtain ⟨hne, hterms⟩ := Finset.mem_filter.mp hab
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_offDiag.mp hne).2.2.symm
  have hex (i : Fin k) := Finset.mem_image.mp (hterms i)
  choose f hf hcast using hex
  have hap := hlift k N p hk hlow a (b-a) hd f (fun i ↦ hS (hf i)) hcast
  have hsmall := hfree _ (Set.range_subset_iff.mpr hf) hap
  have : k ≤ 1 := by exact_mod_cast hsmall
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48.H1 := by
  intro hc hl k hk
  refine ⟨1, zero_lt_one, IsBigO.of_bound 4 ?_⟩
  filter_upwards [card_bound hc hl hk] with N hN
  have hnonneg : 0 ≤ (N : ℝ) / (log N) ^ 2 := by positivity
  simpa only [Real.norm_eq_abs, Nat.abs_cast, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.rpow_two, abs_of_nonneg hnonneg] using hN

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2
