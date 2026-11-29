import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-! The prime product at the upper endpoint of the sieve estimate. -/

open Filter Finset Real
open scoped Topology

namespace MaierPomeranceH3

lemma weight_limit :
    Tendsto (fun z : ℝ => log z / (log (log z))^2) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (pow_pos (log_pos hx) _) (by linarith)
  simpa [Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp h).comp tendsto_log_atTop

lemma allow_last_factor {s m : ℝ} (hs : 2 ≤ s)
    (hm : 1000*(2*exp eulerMascheroniConstant+1) ≤ m) :
    2*exp eulerMascheroniConstant*log (s-1)/s+1/1000 ≤
      (2*exp eulerMascheroniConstant*log (s-1)/s+1/500)*(1-m⁻¹) := by
  let a := 2*exp eulerMascheroniConstant*log (s-1)/s
  change a+1/1000 ≤ (a+1/500)*(1-m⁻¹)
  have he := exp_pos eulerMascheroniConstant
  have hl : log (s-1) ≤ s := by
    linarith [log_le_sub_one_of_pos (show 0 < s-1 by linarith)]
  have ha : a ≤ 2*exp eulerMascheroniConstant :=
    (div_le_iff₀ (by linarith : 0 < s)).2
      (mul_le_mul_of_nonneg_left hl (by positivity))
  have hmpos : 0 < m := by linarith
  have herr : (a+1/500)/m ≤ 1/1000 := (div_le_iff₀ hmpos).2 (by linarith)
  rw [div_eq_mul_inv] at herr
  linarith only [herr]

lemma weight_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ ∏ p ∈ S, (1-(p:ℝ)⁻¹) := by
  apply prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)

end MaierPomeranceH3

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro premise K b hK hb
  obtain ⟨N, W, h⟩ := premise (b*K) (1/1000) (mul_pos (by linarith) hK) (by norm_num)
  let weight := fun z : ℝ => log z / (log (log z))^2
  have hw : Tendsto weight atTop atTop := MaierPomeranceH3.weight_limit
  have hg : Tendsto (fun z => K*(log (weight z))^2) atTop atTop :=
    (tendsto_const_mul_pow_atTop (by decide : 2 ≠ 0) hK).comp (tendsto_log_atTop.comp hw)
  filter_upwards [hw.eventually_ge_atTop W, hw.eventually_gt_atTop 1,
    hw.eventually_ge_atTop (1000*(2*exp eulerMascheroniConstant+1)),
    hg.eventually_ge_atTop N] with z hwW hw1 hwlarge hN
  let w := weight z
  let P := (Icc (⌊w⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let Q := (range (⌊w⌋₊+1)).filter Nat.Prime
  let v := fun S : Finset ℕ => ∏ p ∈ S, (1-(p:ℝ)⁻¹)
  let e := fun p : ℕ => log p / log w
  dsimp only
  intro m hm hlo hhi r hr ht
  have hmP := mem_filter.mp (show m ∈ P from hm)
  obtain ⟨hmw, hmz⟩ := mem_Icc.mp hmP.1
  have hp := hmP.2
  have hlog : 0 < log w := log_pos hw1
  have hmpos : (0:ℝ) < m := by exact_mod_cast hp.pos
  have hwpos : 0 ≤ w := by change 0 ≤ weight z; linarith
  have hwm : w < (m:ℝ) := (Nat.floor_lt hwpos).mp (by omega)
  have helo : K*(log w)^2 ≤ e m := by
    apply (le_div_iff₀ hlog).mpr
    calc
      K*(log w)^2*log w = K*(log w)^3 := by ring
      _ ≤ log m := by simpa using log_le_log (exp_pos _) hlo
  have hehi : e m ≤ b*K*(log w)^2 := by
    apply (div_le_iff₀ hlog).mpr
    calc
      log m ≤ b*K*(log w)^3 := by simpa using log_le_log hmpos hhi
      _ = b*K*(log w)^2*log w := by ring
  let R := P.filter (· < m)
  have hR : (Nat.primesLE (m-1)).filter (fun p : ℕ => w < (p:ℝ)) = R := by
    ext p
    simp only [R, P, mem_filter, Nat.mem_primesLE, mem_Icc, ← Nat.floor_lt hwpos]
    have := hp.pos
    by_cases hprime : p.Prime <;> simp [hprime]
    omega
  let U := R.powerset.filter fun s => ∀ p∈s, let A := s.filter (p ≤ ·)
    Even A.card → max (2*e p) (e p+2) ≤ r-∑ q∈A,e q
  let a := 2*exp eulerMascheroniConstant*log (r/e m-1)/(r/e m)
  have hs := h w hwW m hp (le_trans hN helo) hehi r hr ht
  dsimp only at hs
  rw [hR] at hs
  change (∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤ (a+1/1000)*v R at hs
  change v Q*(∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤ (a+1/500)*v (Nat.primesLE m)
  have hdis : Disjoint Q R := by
    apply disjoint_left.mpr
    intro p hq hR'
    have hq' := mem_range.mp (mem_filter.mp hq).1
    have hp' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hR').1).1).1
    omega
  have hsplit : Nat.primesLE m = insert m (Q ∪ R) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_union, Q, R, P, mem_filter, mem_range,
      mem_Icc]
    by_cases heq : p = m
    · subst p
      simp [hp]
    · by_cases hprime : p.Prime <;> simp [hprime, heq]
      omega
  have hnot : m ∉ Q ∪ R := by
    simp only [Q, R, P, mem_union, mem_filter, mem_range, mem_Icc]
    omega
  have hv : v (Nat.primesLE m) = (1-(m:ℝ)⁻¹)*(v Q*v R) := by
    simp only [hsplit, v, prod_insert hnot, prod_union hdis]
  have hqpos : 0 ≤ v Q := MaierPomeranceH3.weight_nonneg Q fun p hq => (mem_filter.mp hq).2
  have hrpos : 0 ≤ v R := MaierPomeranceH3.weight_nonneg R fun p hpr =>
    (mem_filter.mp (mem_filter.mp hpr).1).2
  have hc : a+1/1000 ≤ (a+1/500)*(1-(m:ℝ)⁻¹) :=
    MaierPomeranceH3.allow_last_factor hr (le_trans hwlarge hwm.le)
  rw [hv]
  calc
    _ ≤ v Q*((a+1/1000)*v R) := mul_le_mul_of_nonneg_left hs hqpos
    _ = (a+1/1000)*(v Q*v R) := by ring
    _ ≤ ((a+1/500)*(1-(m:ℝ)⁻¹))*(v Q*v R) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hqpos hrpos)
    _ = _ := by ring
