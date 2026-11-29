import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2
import Mathlib

/-!
The quasipolynomial extremal bound in the preprint
*Quasipolynomial Bounds for Arithmetic Progressions* gives a route to the
Varnavides estimate below. Average over affine copies of an interval of length
large enough to force a four-term progression at half the density of the set.
Each nonconstant progression is counted at most the square of that length
times. For primes smaller than this length one can use the constant progressions.

The reduction compares this lower bound with the exact count after embedding
the given interval in a cyclic group. At the target size threshold the lower
bound already exceeds the entire diagonal.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1

/-- A quantitative Varnavides estimate in prime cyclic groups. The pair consists
of the first two terms, so the count includes the constant progressions. -/
def H1 : Prop :=
  ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ E : Finset (ZMod p), 0 < E.card →
      (p : ℝ) ^ 2 / Real.exp (C * Real.log (2 * (p : ℝ) / E.card) ^ B) ≤
        (((E ×ˢ E).filter (fun z =>
          2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E)).card : ℝ)

/-- In an interval of width less than half the modulus, consecutive midpoint
relations lift to the integers. Each increasing progression gives two cyclic
orientations, and each point gives one constant progression. -/
def H2 : Prop :=
  ∀ (N p : ℕ), 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    let E := S.image (fun x : ℕ => (x : ZMod p))
    ((E ×ˢ E).filter (fun z =>
      2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E)).card =
      S.card + 2 * ((S ×ˢ Finset.Icc 1 N).filter (fun z =>
        z.1 + z.2 ∈ S ∧ z.1 + 2 * z.2 ∈ S ∧ z.1 + 3 * z.2 ∈ S)).card

private lemma no_increasing_progressions {N : ℕ} {S : Finset ℕ}
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) :
    ((S ×ˢ Finset.Icc 1 N).filter (fun z =>
      z.1 + z.2 ∈ S ∧ z.1 + 2 * z.2 ∈ S ∧ z.1 + 3 * z.2 ∈ S)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, d⟩ h
  obtain ⟨had, h₁, h₂, h₃⟩ := Finset.mem_filter.mp h
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R6.apFree_iff (by decide)).mp hf
  refine ⟨a, d, (Finset.mem_Icc.mp hd).1, ?_⟩
  intro i hi
  interval_cases i <;> simp_all

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2.H1 := by
  rintro ⟨C, B, hC, hB, hcount⟩ hlift
  let A := C * (3 : ℝ) ^ B
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨A, B, 1, hA, hB, by norm_num, ?_⟩
  intro N S hN hS hf hs hsize
  obtain ⟨p, hp, hlow, hhigh⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := S.image (fun x : ℕ => (x : ZMod p))
  have hcard : E.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have he := congrArg ZMod.val hxy
    simpa only [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)] using he
  have hcyc := hcount p hp (by omega) E (hcard.symm ▸ hs)
  have hdiag := hlift N p hlow S hS
  change ((E ×ˢ E).filter _).card = _ at hdiag
  rw [no_increasing_progressions hf] at hdiag
  simp only [Finset.card_empty, mul_zero, add_zero] at hdiag
  rw [hdiag, hcard] at hcyc
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hsN : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  have hpN : (p : ℝ) ≤ 4 * N := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hNp : (N : ℝ) < p := by exact_mod_cast (show N < p by omega)
  let t := 2 * (N : ℝ) / S.card
  have ht : 2 ≤ t := (le_div_iff₀ hspos).mpr (by linarith)
  have htpos : 0 < t := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht
  have harg : 2 * (p : ℝ) / S.card ≤ 4 * t := by
    dsimp [t]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hspos.le
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog' := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by norm_num) htpos.ne', show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at hlog'
  have hbase : 0 ≤ Real.log (2 * (p : ℝ) / S.card) :=
    Real.log_nonneg ((le_div_iff₀ hspos).mpr (by linarith))
  have hpow := Real.rpow_le_rpow hbase
    (show Real.log (2 * (p : ℝ) / S.card) ≤ 3 * Real.log t by linarith)
    (show 0 ≤ B by linarith)
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith : 1 ≤ t))] at hpow
  have hexp : Real.exp (C * Real.log (2 * (p : ℝ) / S.card) ^ B) ≤ N := by
    apply le_trans (Real.exp_le_exp.mpr _) hsize
    change C * _ ≤ (C * (3 : ℝ) ^ B) * Real.log t ^ B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hsq := (div_le_iff₀ (Real.exp_pos _)).mp hcyc
  have hle := hsq.trans (mul_le_mul_of_nonneg_left hexp hspos.le)
  have hlt : (S.card : ℝ) * N < (p : ℝ) ^ 2 := calc
    (S.card : ℝ) * N ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hsN (by positivity)
    _ < (p : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_self_lt_mul_self (by positivity) hNp
  exact (hlt.not_ge hle).elim

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1
