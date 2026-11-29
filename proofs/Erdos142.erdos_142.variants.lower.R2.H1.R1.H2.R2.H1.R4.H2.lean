import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4
import Mathlib

/-! Finite extraction of three-term-progression-free subsets using affine maps and squared norm shells. -/

namespace FirstCrossingExtraction

def midpointStepEquiv {ι F : Type*} [Field F] (x h : F) (hh : h ≠ 0) :
    ((ι → F) × (ι → F)) ≃ ((ι → F) × (ι → F)) where
  toFun ab := (fun i => ab.1 i * x + ab.2 i, fun i => ab.1 i * h)
  invFun yv := (fun i => yv.2 i / h, fun i => yv.1 i - yv.2 i / h * x)
  left_inv ab := by
    apply Prod.ext
    · funext i
      exact mul_div_cancel_right₀ (ab.1 i) hh
    · funext i
      simp [mul_div_cancel_right₀ _ hh]
  right_inv yv := by
    apply Prod.ext
    · funext i
      change yv.2 i / h * x + (yv.1 i - yv.2 i / h * x) = yv.1 i
      ring
    · funext i
      exact div_mul_cancel₀ (yv.2 i) hh

theorem card_affine_midpoint_step {ι F : Type*} [Field F] [Fintype F] [Fintype ι]
    [DecidableEq ι] [DecidableEq F] (x h : F) (hh : h ≠ 0) (S U : Finset (ι → F)) :
    (Finset.univ.filter (fun ab : (ι → F) × (ι → F) =>
      (fun i => ab.1 i * x + ab.2 i) ∈ S ∧ (fun i => ab.1 i * h) ∈ U)).card =
        S.card * U.card := by
  classical
  let e := midpointStepEquiv (ι := ι) x h hh
  let Good := Finset.univ.filter (fun ab : (ι → F) × (ι → F) =>
    (fun i => ab.1 i * x + ab.2 i) ∈ S ∧ (fun i => ab.1 i * h) ∈ U)
  have hmap : Good.map e.toEmbedding = S ×ˢ U := by
    ext z
    rw [Finset.mem_map_equiv, Finset.mem_product]
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    change (e (e.symm z)).1 ∈ S ∧ (e (e.symm z)).2 ∈ U ↔ _
    rw [Equiv.apply_symm_apply]
  change Good.card = _
  rw [← Finset.card_product, ← hmap, Finset.card_map]

end FirstCrossingExtraction


namespace FirstCrossingExtraction

theorem half_box_midpoint {p : ℕ} [NeZero p] {a b c : ZMod p}
    (ha : 2 * a.val < p) (hb : 2 * b.val < p) (hc : 2 * c.val < p)
    (h : a + c = 2 * b) : a.val + c.val = 2 * b.val := by
  have hcast : ((a.val + c.val : ℕ) : ZMod p) = ((2 * b.val : ℕ) : ZMod p) := by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h
  have hl : a.val + c.val < p := by omega
  simpa only [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hb] using
    congrArg ZMod.val hcast

theorem shell_step_squared {p d : ℕ} [NeZero p]
    (a b c : Fin d → ZMod p) {lo w : ℝ}
    (ha : ∀ i, 2 * (a i).val < p) (hb : ∀ i, 2 * (b i).val < p)
    (hc : ∀ i, 2 * (c i).val < p) (h : ∀ i, a i + c i = 2 * b i)
    (ha_hi : ∑ i, ((a i).val : ℝ)^2 ≤ lo + w)
    (hb_lo : lo ≤ ∑ i, ((b i).val : ℝ)^2)
    (hc_hi : ∑ i, ((c i).val : ℝ)^2 ≤ lo + w) :
    ∑ i, (((c i).val : ℝ) - ((b i).val : ℝ))^2 ≤ w := by
  have hid : 2 * (∑ i, (((c i).val : ℝ) - ((b i).val : ℝ))^2) =
      (∑ i, ((a i).val : ℝ)^2) + (∑ i, ((c i).val : ℝ)^2) -
        2 * (∑ i, ((b i).val : ℝ)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ((a i).val : ℝ) + ((c i).val : ℝ) = 2 * ((b i).val : ℝ) := by
      exact_mod_cast half_box_midpoint (ha i) (hb i) (hc i) (h i)
    linear_combination
      -(((a i).val : ℝ) - ((c i).val : ℝ) + 2 * ((b i).val : ℝ)) * hi
  linarith only [hid, ha_hi, hb_lo, hc_hi]

end FirstCrossingExtraction


namespace FirstCrossingExtraction

open Finset

theorem delete_one_per_edge {α ι : Type*} [DecidableEq α]
    (S : Finset α) (G : Finset ι) (edge : ι → Finset α)
    (hne : ∀ e ∈ G, (edge e).Nonempty) :
    ∃ B ⊆ S, (∀ e ∈ G, ¬ edge e ⊆ B) ∧
      S.card ≤ B.card + (G.filter fun e => edge e ⊆ S).card := by
  classical
  let bad := G.filter fun e => edge e ⊆ S
  have hsel (e : ↥bad) : ∃ x, x ∈ edge e.val :=
    hne e.val (Finset.mem_filter.mp e.property).1
  let hit : ↥bad → α := fun e => Classical.choose (hsel e)
  let removed := bad.attach.image hit
  have hremoved : removed ⊆ S := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp e.property).2 (Classical.choose_spec (hsel e))
  refine ⟨S \ removed, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he h
    let witness : ↥bad := ⟨e, Finset.mem_filter.mpr ⟨he, h.trans Finset.sdiff_subset⟩⟩
    have hw : hit witness ∈ edge e := Classical.choose_spec (hsel witness)
    have hw' : hit witness ∈ removed :=
      Finset.mem_image.mpr ⟨witness, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (h hw)).2 hw'
  · have hcard : removed.card ≤ bad.card := Finset.card_image_le.trans_eq Finset.card_attach
    rw [Finset.card_sdiff_of_subset hremoved]
    change S.card ≤ S.card - removed.card + bad.card
    have hcard' := Finset.card_le_card hremoved
    omega

theorem exists_large_after_deletion {α ι ϕ : Type*} [DecidableEq α]
    (maps : Finset ϕ) (hmaps : maps.Nonempty) (kept : ϕ → Finset α)
    (G : Finset ι) (edge : ι → Finset α) (hne : ∀ e ∈ G, (edge e).Nonempty)
    {K : ℝ} (hmass : K * maps.card ≤
      ∑ f ∈ maps, (((kept f).card : ℝ) - (G.filter fun e => edge e ⊆ kept f).card)) :
    ∃ f ∈ maps, ∃ B ⊆ kept f, (∀ e ∈ G, ¬ edge e ⊆ B) ∧ K ≤ B.card := by
  classical
  by_contra! h
  have hless (f : ϕ) (hf : f ∈ maps) :
      ((kept f).card : ℝ) - (G.filter fun e => edge e ⊆ kept f).card < K := by
    obtain ⟨B, hB, hfree, hcard⟩ := delete_one_per_edge (kept f) G edge hne
    have hcard' : ((kept f).card : ℝ) ≤
        (B.card : ℝ) + (G.filter fun e => edge e ⊆ kept f).card := by exact_mod_cast hcard
    linarith only [hcard', h f hf B hB hfree]
  have hsum := Finset.sum_lt_sum_of_nonempty hmaps hless
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (maps.card : ℝ)] at hsum
  exact (not_lt_of_ge hmass) hsum

end FirstCrossingExtraction



namespace FirstCrossingExtraction

open Finset

def absPack {d : ℕ} (R : ℕ) (v : Fin d → ℤ) : Multiset (Fin (d + 1)) :=
  (univ.val.bind fun i => Multiset.replicate (v i).natAbs i.castSucc) +
    Multiset.replicate (R - ∑ i, (v i).natAbs) (Fin.last d)

theorem absPack_card {d R : ℕ} {v : Fin d → ℤ} (hv : (∑ i, (v i).natAbs) ≤ R) :
    (absPack R v).card = R := by
  simp only [absPack, Multiset.card_add, Multiset.card_bind, Function.comp_def,
    Multiset.card_replicate]
  change (∑ i, (v i).natAbs) + (R - ∑ i, (v i).natAbs) = R
  omega

theorem absPack_count {d R : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (absPack R v).count i.castSucc = (v i).natAbs := by
  simp only [absPack, Multiset.count_add, Multiset.count_bind, Multiset.count_replicate,
    (Fin.castSucc_ne_last i).symm, if_false, add_zero]
  change (∑ j : Fin d, if j.castSucc = i.castSucc then (v j).natAbs else 0) = _
  simp [Fin.castSucc_inj]

theorem card_l1_le {d R : ℕ} (A : Finset (Fin d → ℤ))
    (hA : ∀ v ∈ A, (∑ i, (v i).natAbs) ≤ R) :
    A.card ≤ 2 ^ d * (R + d).choose d := by
  classical
  let f : (↑A : Type) → (Fin d → Bool) × Sym (Fin (d + 1)) R :=
    fun v => (fun i => decide (v.val i < 0), ⟨absPack R v.val, absPack_card (hA v.val v.property)⟩)
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext i
    have hs := congrArg (fun z => z.1 i) huv
    have hc := congrArg (fun z => z.2.val.count i.castSucc) huv
    change decide (u.val i < 0) = decide (v.val i < 0) at hs
    change (absPack R u.val).count i.castSucc = (absPack R v.val).count i.castSucc at hc
    rw [absPack_count, absPack_count] at hc
    by_cases hu : u.val i < 0 <;> by_cases hv : v.val i < 0 <;>
      simp [hu, hv] at hs <;> omega
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hd : d + 1 + R - 1 = R + d := by omega
  rw [hd, Nat.choose_symm_add] at h
  exact h

theorem choose_exp_bound {d n : ℕ} (hd : 0 < d) :
    (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * d) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    have hp := Real.pi_gt_three
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hf : ((d : ℝ) / Real.exp 1) ^ d ≤ d.factorial := by
    have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ((d : ℝ) / Real.exp 1) ^ d)
    rw [one_mul] at h
    exact h.trans (Stirling.le_factorial_stirling d)
  calc
    _ ≤ (n : ℝ) ^ d / d.factorial := Nat.choose_le_pow_div d n
    _ ≤ (n : ℝ) ^ d / (((d : ℝ) / Real.exp 1) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = _ := by
      rw [← div_pow]
      congr 1
      field_simp

theorem card_l2_le {d : ℕ} (hd : 0 < d) {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hgrid : 1 ≤ p * Real.sqrt (δ / d)) (A : Finset (Fin d → ℤ))
    (hA : ∀ v ∈ A, ∑ i, ((v i : ℤ) : ℝ) ^ 2 ≤ δ * p ^ 2) :
    (A.card : ℝ) ≤ (4 * Real.exp 1 * p * Real.sqrt (δ / d)) ^ d := by
  let R := ⌊p * Real.sqrt ((d : ℝ) * δ)⌋₊
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 (v : Fin d → ℤ) (hv : v ∈ A) : (∑ i, (v i).natAbs) ≤ R := by
    have hsq : (∑ i : Fin d, ((v i).natAbs : ℝ)) ^ 2 ≤
        (d : ℝ) * ∑ i : Fin d, ((v i : ℤ) : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun i => |((v i : ℤ) : ℝ)|) (fun _ => (1 : ℝ))
      simpa [Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm] using h
    have hl : (∑ i : Fin d, ((v i).natAbs : ℝ)) ≤ p * Real.sqrt ((d : ℝ) * δ) := by
      have hp2 : (p * Real.sqrt ((d : ℝ) * δ)) ^ 2 = (d : ℝ) * (δ * p ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (hA v hv) (by positivity : 0 ≤ (d : ℝ)))
      nlinarith only [hp2, hsq', show 0 ≤ ∑ i : Fin d, ((v i).natAbs : ℝ) by positivity,
        show 0 ≤ p * Real.sqrt ((d : ℝ) * δ) by positivity]
    apply (Nat.le_floor_iff (by positivity)).2
    simpa only [Nat.cast_sum] using hl
  have hc : (A.card : ℝ) ≤ (2 : ℝ)^d * ((R+d).choose d : ℝ) := by
    exact_mod_cast card_l1_le A h1
  have hmul : (d : ℝ) * δ = (d : ℝ)^2 * (δ / d) := by
    field_simp
  have hsqrt : Real.sqrt ((d : ℝ) * δ) = (d : ℝ) * Real.sqrt (δ / d) := by
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hR : (R : ℝ) + d ≤ 2 * (d : ℝ) * (p * Real.sqrt (δ / d)) := by
    have hr : (R : ℝ) ≤ p * Real.sqrt ((d : ℝ) * δ) := Nat.floor_le (by positivity)
    rw [hsqrt] at hr
    nlinarith [mul_le_mul_of_nonneg_left hgrid hd'.le]
  calc
    _ ≤ (2 : ℝ)^d * ((R+d).choose d : ℝ) := hc
    _ ≤ (2 : ℝ)^d * (Real.exp 1 * ((R+d : ℕ) : ℝ) / d)^d :=
      mul_le_mul_of_nonneg_left (choose_exp_bound hd) (by positivity)
    _ = (2 * (Real.exp 1 * ((R+d : ℕ) : ℝ) / d))^d := by rw [mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hd').2
      have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * Real.exp 1 by positivity)
      linarith only [h]

end FirstCrossingExtraction


namespace FirstCrossingExtraction

open Finset

theorem exists_weight_shell {α : Type*} (S : Finset α) (weight : α → ℝ)
    {U w : ℝ} (hU : 0 ≤ U) (hw : 0 < w)
    (hweight : ∀ a ∈ S, 0 ≤ weight a ∧ weight a ≤ U) :
    ∃ B ⊆ S, ∃ lo : ℝ, (S.card : ℝ) ≤ (U / w + 1) * B.card ∧
      ∀ a ∈ B, lo ≤ weight a ∧ weight a < lo + w := by
  classical
  let level (a : α) := ⌊weight a / w⌋₊
  let bins := Finset.range (⌊U / w⌋₊ + 1)
  have hmaps (a : α) (ha : a ∈ S) : level a ∈ bins := by
    have hm := Nat.floor_mono (div_le_div_of_nonneg_right (hweight a ha).2 hw.le)
    exact mem_range.mpr (Nat.lt_succ_of_le hm)
  let fiber (k : ℕ) := S.filter fun a => level a = k
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image bins (fun k => (fiber k).card)
    ⟨0, by simp [bins]⟩
  refine ⟨fiber k, Finset.filter_subset _ _, (k : ℝ) * w, ?_, ?_⟩
  · have hsum : S.card = ∑ j ∈ bins, (fiber j).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hcard : S.card ≤ bins.card * (fiber k).card := by
      rw [hsum]
      calc
        _ ≤ ∑ _j ∈ bins, (fiber k).card := Finset.sum_le_sum hk
        _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
    have hbins : (bins.card : ℝ) ≤ U / w + 1 := by
      dsimp [bins]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (div_nonneg hU hw.le)]
    have hcast : (S.card : ℝ) ≤ (bins.card : ℝ) * (fiber k).card := by exact_mod_cast hcard
    exact hcast.trans (mul_le_mul_of_nonneg_right hbins (by positivity))
  · intro a ha
    obtain ⟨haS, hak⟩ := Finset.mem_filter.mp ha
    have h0 : 0 ≤ weight a / w := div_nonneg (hweight a haS).1 hw.le
    change ⌊weight a / w⌋₊ = k at hak
    have hlo := Nat.floor_le h0
    have hhi := Nat.lt_floor_add_one (weight a / w)
    rw [hak] at hlo hhi
    refine ⟨(le_div_iff₀ hw).mp hlo, ?_⟩
    have := (div_lt_iff₀ hw).mp hhi
    linarith

theorem exists_half_box {p d : ℕ} [NeZero p] :
    ∃ S : Finset (Fin d → ZMod p),
      (∀ a ∈ S, ∀ i, 2 * (a i).val < p) ∧
      ((p : ℝ) / 2)^d ≤ S.card := by
  classical
  let q := (p + 1) / 2
  have hp := NeZero.pos p
  have hq : q ≤ p := by dsimp [q]; omega
  have hval (a : Fin d → Fin q) (i : Fin d) :
      (((a i).val : ZMod p)).val = (a i).val :=
    ZMod.val_natCast_of_lt ((a i).isLt.trans_le hq)
  let e : (Fin d → Fin q) ↪ (Fin d → ZMod p) :=
    ⟨fun a i => (a i).val, by
      intro a b hab
      funext i
      apply Fin.ext
      have hi := congrArg (fun f : Fin d → ZMod p => (f i).val) hab
      change (((a i).val : ZMod p)).val = (((b i).val : ZMod p)).val at hi
      simpa only [hval] using hi⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro a ha i
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
    change 2 * (((v i).val : ZMod p)).val < p
    rw [hval]
    have hi := (v i).isLt
    dsimp [q] at hi
    omega
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    have hpq : (p : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast (show p ≤ 2 * q by dsimp [q]; omega)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

end FirstCrossingExtraction


namespace FirstCrossingExtraction

open Real

theorem extraction_parameters (L : ℝ) (hL : 1 ≤ L) :
    ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ δ / d ≤ 1 / 4 ∧
      (4 * exp 1 * sqrt (δ / d)) ^ d = (2 : ℝ) ^ (-(L + 1)) ∧
      (1 / (128 * (exp 1)^2)) * (2 : ℝ) ^ (-2 * sqrt (2 * L)) ≤
        (δ / d) * (2 : ℝ) ^ (-(d : ℝ)) := by
  let R := sqrt (2 * L)
  let d := ⌈R⌉₊
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : 0 < d := Nat.one_le_ceil_iff.mpr hR
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hRd : R ≤ (d : ℝ) := Nat.le_ceil R
  have hdR : (d : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR.le).le
  let q := (2 : ℝ) ^ (-(L + 1) / d)
  let J := 4 * exp 1
  let δ := (d : ℝ) * (q / J)^2
  have hJ : 0 < J := by dsimp [J]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le)
  have hδd : δ / d = (q / J)^2 := by
    dsimp only [δ]
    field_simp
  have hqe : 0 ≤ q / J := by positivity
  have hqJ : q / J ≤ 1 / 2 := by
    apply (div_le_iff₀ hJ).2
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [J]
    linarith
  refine ⟨d, hd, δ, by dsimp [δ]; positivity, ?_, ?_, ?_⟩
  · rw [hδd]
    nlinarith only [sq_nonneg (q / J - 1 / 2), mul_nonneg hqe (sub_nonneg.mpr hqJ), hqJ]
  · change (J * sqrt (δ / d)) ^ d = _
    rw [hδd, Real.sqrt_sq hqe, mul_div_cancel₀ _ hJ.ne']
    change ((2 : ℝ) ^ (-(L + 1) / d)) ^ d = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_mul_cancel₀ _ hd'.ne']
  · have hsq : R^2 = 2 * L := Real.sq_sqrt (by positivity)
    have hlo : 2 * L / (d : ℝ) ≤ R := by
      apply (div_le_iff₀ hd').2
      nlinarith only [hsq, mul_le_mul_of_nonneg_left hRd hR.le]
    have htwo : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hd').2
      linarith
    have hbudget : (d : ℝ) + 2 * (L+1) / d ≤ 2 * R + 3 := by
      rw [show 2 * (L + 1) = 2 * L + 2 by ring, add_div]
      linarith only [hlo, htwo, hdR]
    have hbase : (2 : ℝ) ^ (-(2 * R + 3)) ≤
        (2 : ℝ) ^ (-((d : ℝ) + 2 * (L+1) / d)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbudget])
    change (1 / (128 * (exp 1)^2)) * (2 : ℝ) ^ (-2 * R) ≤
      (δ / d) * (2 : ℝ) ^ (-(d : ℝ))
    rw [hδd, div_pow]
    conv_rhs => rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < J ^ (2 : ℕ))).2
    have hleft : 1 / (128 * (exp 1)^2) * (2 : ℝ) ^ (-2 * R) * J^2 =
        (2 : ℝ) ^ (-(2 * R + 3)) := by
      rw [show -(2 * R + 3) = (-2 * R) + (-3) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      dsimp [J]
      field_simp
      rw [show Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add]
        norm_num]
      ring
    have hright : q ^ (2 : ℕ) * (2 : ℝ) ^ (-(d : ℝ)) =
        (2 : ℝ) ^ (-((d : ℝ) + 2 * (L+1) / d)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rwa [hleft, hright]

end FirstCrossingExtraction

namespace FirstCrossingExtraction

open Finset Real

def midpointCount (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A).filter fun (u, v) => ∃ w ∈ A, u + v = 2 * w).card

def progressionEdges (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun (u, v) => u < v ∧ ∃ w ∈ A, u + v = 2 * w

def edgeTerms (e : ℕ × ℕ) : Finset ℕ := {e.1, (e.1 + e.2) / 2, e.2}

lemma half_boxes_no_wrap {p d : ℕ} [NeZero p] (S : Finset (Fin d → ZMod p))
    {lo w : ℝ} (hhalf : ∀ a ∈ S, ∀ i, 2 * (a i).val < p)
    (hnorm : ∀ a ∈ S, lo ≤ ∑ i, ((a i).val : ℝ)^2 ∧
      ∑ i, ((a i).val : ℝ)^2 < lo + w) :
    ∃ U : Finset (Fin d → ZMod p),
      (∀ a b c, a ∈ S → b ∈ S → c ∈ S → (∀ i, a i + c i = 2*b i) →
        (fun i => c i - b i) ∈ U) ∧
      ∃ V : Finset (Fin d → ℤ), U.card ≤ V.card ∧
        ∀ v ∈ V, ∑ i, ((v i : ℤ) : ℝ)^2 ≤ w := by
  classical
  let V : Finset (Fin d → ℤ) :=
    (Fintype.piFinset (fun _ : Fin d => Icc (-(p : ℤ)) (p : ℤ))).filter
      (fun v => ∑ i, ((v i : ℤ) : ℝ)^2 ≤ w)
  let U := V.image (fun v i => (v i : ZMod p))
  refine ⟨U, ?_, V, Finset.card_image_le, fun v hv => (Finset.mem_filter.mp hv).2⟩
  intro a b c ha hb hc hmid
  let step : Fin d → ℤ := fun i => ((c i).val : ℤ) - ((b i).val : ℤ)
  apply Finset.mem_image.mpr
  refine ⟨step, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have h1 := ZMod.val_lt (c i)
    have h2 := ZMod.val_lt (b i)
    dsimp [step]
    omega
  · have hs := shell_step_squared a b c (hhalf a ha) (hhalf b hb) (hhalf c hc) hmid
      (hnorm a ha).2.le (hnorm b hb).1 (hnorm c hc).2.le
    simpa [step] using hs
  · funext i
    dsimp [step]
    push_cast
    simp

lemma extract_from_shell {p d : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < p) (S U : Finset (Fin d → ZMod p))
    (hshort : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → (∀ i, a i + c i = 2*b i) →
      (fun i => c i - b i) ∈ U)
    (hsmall : (midpointCount A : ℝ) * U.card ≤ (A.card : ℝ) * (p : ℝ)^d / 2) :
    ∃ B ⊆ A, (∀ e ∈ progressionEdges A, ¬ edgeTerms e ⊆ B) ∧
      (A.card : ℝ) * S.card / (2 * (p : ℝ)^d) ≤ B.card := by
  classical
  let F := (Fin d → ZMod p) × (Fin d → ZMod p)
  let image (f : F) (x : ℕ) : Fin d → ZMod p := fun i => f.1 i * (x : ZMod p) + f.2 i
  let kept (f : F) := A.filter (fun x => image f x ∈ S)
  let G := progressionEdges A
  let q : ℝ := (p : ℝ)^d
  have hq : 0 < q := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hcount : Fintype.card (Fin d → ZMod p) = p^d := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  have hF : (Fintype.card F : ℝ) = q^2 := by
    change (Fintype.card ((Fin d → ZMod p) × (Fin d → ZMod p)) : ℝ) = q^2
    rw [Fintype.card_prod, hcount, pow_two]
    push_cast
    rfl
  have hkeep_single (x : ℕ) :
      ((univ : Finset F).filter (fun f => image f x ∈ S)).card = S.card * p^d := by
    simpa [image, hcount] using
      (card_affine_midpoint_step (ι := Fin d) (F := ZMod p) (x : ZMod p) 1 one_ne_zero S univ)
  have hkeep : ∑ f : F, (kept f).card = A.card * (S.card * p^d) := by
    change (∑ f : F, (A.filter (fun x => image f x ∈ S)).card) = _
    calc
      _ = ∑ x ∈ A, ((univ : Finset F).filter (fun f => image f x ∈ S)).card := by
        simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := (univ : Finset F)) (t := A) (r := fun f x => image f x ∈ S))
      _ = _ := Finset.sum_const_nat (fun x _ => hkeep_single x)
  have hedge (e : ℕ × ℕ) (he : e ∈ G) :
      ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)).card ≤ S.card * U.card := by
    obtain ⟨⟨hu, hv⟩, huv, ⟨b, hb, hmid⟩⟩ := Finset.mem_filter.mp he |>.imp Finset.mem_product.mp id
    have hb' : (e.1 + e.2) / 2 = b := by omega
    have hlb : b < e.2 := by omega
    have hvp := hA e.2 hv
    have hstep : e.2 - b < p := by omega
    have hspos : 0 < e.2 - b := by omega
    have hne : ((e.2 - b : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hstep, ZMod.val_zero] at hval
      omega
    have hsubset : ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)) ⊆
        ((univ : Finset F).filter (fun f => image f b ∈ S ∧
          (fun i => f.1 i * ((e.2-b : ℕ) : ZMod p)) ∈ U)) := by
      intro f hf
      have hk := (Finset.mem_filter.mp hf).2
      have hu' : image f e.1 ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms]))).2
      have hb'' : image f b ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms, hb']))).2
      have hv' : image f e.2 ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms]))).2
      have hr : ∀ i, image f e.1 i + image f e.2 i = 2 * image f b i := by
        intro i
        have hm : (e.1 : ZMod p) + (e.2 : ZMod p) = 2 * (b : ZMod p) := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            congrArg (fun n : ℕ => (n : ZMod p)) hmid
        dsimp [image]
        linear_combination f.1 i * hm
      have hvb := hshort _ _ _ hu' hb'' hv' hr
      have heq : (fun i => image f e.2 i - image f b i) =
          (fun i => f.1 i * ((e.2-b : ℕ) : ZMod p)) := by
        funext i
        dsimp [image]
        rw [Nat.cast_sub hlb.le]
        ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'', heq ▸ hvb⟩
    exact (Finset.card_le_card hsubset).trans_eq
      (card_affine_midpoint_step (ι := Fin d) (F := ZMod p) (b : ZMod p)
        ((e.2-b : ℕ) : ZMod p) hne S U)
  have hbad : ∑ f : F, (G.filter (fun e => edgeTerms e ⊆ kept f)).card ≤
      midpointCount A * (S.card * U.card) := by
    have hsum :
        ∑ f : F, (G.filter (fun e => edgeTerms e ⊆ kept f)).card =
          ∑ e ∈ G, ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)).card := by
      simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, and_comm] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (univ : Finset F)) (t := G) (r := fun f e => edgeTerms e ⊆ kept f))
    rw [hsum]
    have hG : G.card ≤ midpointCount A := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨heA, _, hmid⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heA, hmid⟩
    calc
      _ ≤ ∑ _e ∈ G, S.card * U.card := Finset.sum_le_sum hedge
      _ = G.card * (S.card * U.card) := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ hG
  have hkeep' : ∑ f : F, ((kept f).card : ℝ) = (A.card : ℝ) * (S.card * q) := by
    dsimp [q]
    exact_mod_cast hkeep
  have hbad' : ∑ f : F, ((G.filter (fun e => edgeTerms e ⊆ kept f)).card : ℝ) ≤
      (midpointCount A : ℝ) * (S.card * U.card) := by exact_mod_cast hbad
  have hbound : (midpointCount A : ℝ) * (S.card * U.card) ≤
      (A.card : ℝ) * (S.card * q) / 2 := by
    dsimp [q] at *
    have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (S.card : ℝ) by positivity)
    linarith only [h]
  have hmass : ((A.card : ℝ) * S.card / (2*q)) * (univ : Finset F).card ≤
      ∑ f : F, (((kept f).card : ℝ) - (G.filter (fun e => edgeTerms e ⊆ kept f)).card) := by
    rw [Finset.card_univ, hF, Finset.sum_sub_distrib, hkeep']
    have hcalc : ((A.card : ℝ) * S.card / (2*q)) * q^2 = (A.card : ℝ) * (S.card * q) / 2 := by
      field_simp
    rw [hcalc]
    linarith only [hbad'.trans hbound]
  obtain ⟨f, _, B, hB, hfree, hsize⟩ :=
    exists_large_after_deletion (Finset.univ : Finset F) Finset.univ_nonempty kept G edgeTerms
      (fun e _ => ⟨e.1, by simp [edgeTerms]⟩) hmass
  exact ⟨B, hB.trans (Finset.filter_subset _ _), hfree, hsize⟩

end FirstCrossingExtraction

namespace FirstCrossingExtraction

open Finset Real

lemma free_of_no_edges {A B : Finset ℕ} (hB : B ⊆ A)
    (havoid : ∀ e ∈ progressionEdges A, ¬ edgeTerms e ⊆ B) :
    (B : Set ℕ).IsAPOfLengthFree 3 := by
  intro t ht hAP
  exfalso
  obtain ⟨a, s, hcard, htset⟩ := hAP
  have hterm (i : ℕ) (hi : i < 3) : a + i*s ∈ B := by
    apply ht
    rw [htset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hs : 0 < s := by
    by_contra! hs
    have hz : s = 0 := by omega
    have hsingle : t ⊆ {a} := by
      rw [htset, hz]
      rintro _ ⟨i, _, rfl⟩
      simp
    have hle := Set.encard_mono hsingle
    rw [ENat.card_coe_set_eq] at hcard
    rw [hcard, Set.encard_singleton] at hle
    norm_num at hle
  have h0 : a ∈ B := by simpa using hterm 0 (by norm_num)
  have h1 : a + s ∈ B := by simpa using hterm 1 (by norm_num)
  have h2 : a + 2*s ∈ B := hterm 2 (by norm_num)
  have he : (a, a + 2*s) ∈ progressionEdges A := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hB h0, hB h2⟩, by omega, a+s, hB h1, by omega⟩
  apply havoid _ he
  have hmid : (a + (a + 2*s)) / 2 = a+s := by omega
  simp only [edgeTerms, hmid]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem finite_extraction (A : Finset ℕ) (hA : A.Nonempty) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      (1 / (128 * (exp 1)^2)) * (A.card : ℝ) /
        (2 : ℝ) ^ (2 * sqrt (2 * logb 2 (max 2 ((midpointCount A : ℝ) / A.card)))) ≤ B.card := by
  classical
  let M : ℝ := A.card
  let D := max 2 ((midpointCount A : ℝ) / M)
  let L := logb 2 D
  have hM : 0 < M := Nat.cast_pos.mpr hA.card_pos
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have h1L : (1 : ℝ) ≤ L := by
    exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hD).mpr
      (by simpa only [Real.rpow_one] using (le_max_left 2 ((midpointCount A : ℝ) / M)))
  obtain ⟨d, hd, δ, hδ, hδsmall, hpowers, hgain⟩ := extraction_parameters L h1L
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let α := sqrt (δ / d)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨p, hplarge, hprime⟩ :=
    Nat.exists_infinite_primes (max (A.sup id + 1) (⌈α⁻¹⌉₊ + 1))
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hall (a : ℕ) (ha : a ∈ A) : a < p := by
    have h := Finset.le_sup (f := id) ha
    have h' := (le_max_left (A.sup id + 1) (⌈α⁻¹⌉₊ + 1)).trans hplarge
    exact lt_of_lt_of_le (Nat.lt_succ_of_le h) h'
  have hgrid : 1 ≤ (p : ℝ) * sqrt (δ / d) := by
    have hnat : ⌈α⁻¹⌉₊ ≤ p :=
      (Nat.le_succ _).trans ((le_max_right (A.sup id + 1) (⌈α⁻¹⌉₊ + 1)).trans hplarge)
    have hreal : α⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil α⁻¹).trans (by exact_mod_cast hnat)
    change 1 ≤ (p : ℝ) * α
    rw [← div_le_iff₀ hα, one_div]
    exact hreal
  obtain ⟨Box, hhalf, hbox⟩ := exists_half_box (p := p) (d := d)
  let weight (a : Fin d → ZMod p) : ℝ := ∑ i, ((a i).val : ℝ)^2
  let W := δ * (p : ℝ)^2
  let H := (d : ℝ) * ((p : ℝ)/2)^2
  have hW : 0 < W := by dsimp [W]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hweight (a : Fin d → ZMod p) (ha : a ∈ Box) : 0 ≤ weight a ∧ weight a ≤ H := by
    constructor
    · dsimp [weight]; positivity
    · have hsum : (∑ i : Fin d, ((a i).val : ℝ)^2) ≤
          ∑ _i : Fin d, ((p : ℝ)/2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (by positivity)
        have hi : 2 * ((a i).val : ℝ) ≤ p := by exact_mod_cast (hhalf a ha i).le
        linarith
      simpa [weight, H, nsmul_eq_mul] using hsum
  obtain ⟨S, hSB, lo, hdensity, hnorm⟩ := exists_weight_shell Box weight hH hW hweight
  have hfactor : H/W + 1 ≤ (d : ℝ) / (2*δ) := by
    have hratio : H / W = (d : ℝ) / (4*δ) := by
      dsimp [H, W]
      field_simp <;> ring
    rw [hratio]
    have hs : 4*δ ≤ (d : ℝ) := by
      have h := (div_le_iff₀ hd').mp hδsmall
      linarith
    apply (le_div_iff₀ (by positivity : 0 < 2*δ)).2
    have hr : ((d : ℝ) / (4*δ)+1) * (2*δ) = (d : ℝ)/2 + 2*δ := by
      field_simp <;> ring
    rw [hr]
    linarith
  have hdensity' : ((p : ℝ)/2)^d ≤ (d : ℝ) / (2*δ) * S.card :=
    (hbox.trans hdensity).trans (mul_le_mul_of_nonneg_right hfactor (by positivity))
  obtain ⟨U, hshort, V, hUV, hV⟩ :=
    half_boxes_no_wrap S (fun a ha => hhalf a (hSB ha)) hnorm
  have hU : (U.card : ℝ) ≤ (p : ℝ)^d * (2 : ℝ)^(-(L+1)) := by
    have hcast : (U.card : ℝ) ≤ V.card := by exact_mod_cast hUV
    refine hcast.trans ((card_l2_le hd hp hδ hgrid V hV).trans_eq ?_)
    rw [← hpowers, ← mul_pow]
    congr 1
    ring
  have hT : (midpointCount A : ℝ) ≤ M * D := by
    have h := (div_le_iff₀ hM).mp (le_max_right 2 ((midpointCount A : ℝ)/M))
    simpa [mul_comm] using h
  have hDexp : (2 : ℝ)^L = D := Real.rpow_logb (by norm_num) (by norm_num) hD
  have hDinv : D * (2 : ℝ)^(-(L+1)) = 1 / 2 := by
    rw [← hDexp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have he : L + -(L + 1) = -1 := by ring
    rw [he, Real.rpow_neg_one, one_div]
  have hsmall : (midpointCount A : ℝ) * U.card ≤ M * (p : ℝ)^d / 2 := by
    calc
      _ ≤ (M*D) * ((p : ℝ)^d * (2 : ℝ)^(-(L+1))) :=
        mul_le_mul hT hU (by positivity) (by positivity)
      _ = M * (p : ℝ)^d * (D * (2 : ℝ)^(-(L+1))) := by ring
      _ = _ := by rw [hDinv]; ring
  obtain ⟨B, hB, havoid, hsize⟩ := extract_from_shell A hall S U hshort hsmall
  refine ⟨B, hB, free_of_no_edges hB havoid, ?_⟩
  have hpow : ((p : ℝ)/2)^d = (p : ℝ)^d * (2 : ℝ)^(-(d : ℝ)) := by
    rw [div_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rfl
  have hS : (δ/d) * (2 : ℝ)^(-(d : ℝ)) ≤ (S.card : ℝ) / (2*(p : ℝ)^d) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [hpow] at hdensity'
    have h := mul_le_mul_of_nonneg_left hdensity' (show 0 ≤ 2*δ/d by positivity)
    have he : (2*δ/d) * ((d : ℝ)/(2*δ) * S.card) = S.card := by
      field_simp <;> ring
    rw [he, mul_div_assoc] at h
    linarith only [h]
  have hres := (mul_le_mul_of_nonneg_left (hgain.trans hS) hM.le).trans
    (show M * ((S.card : ℝ)/(2*(p : ℝ)^d)) ≤ B.card by simpa [mul_div_assoc, M] using hsize)
  change 1 / (128 * (exp 1)^2) * M / (2 : ℝ) ^ (2 * sqrt (2*L)) ≤ B.card
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show -(2 * sqrt (2*L)) = -2 * sqrt (2*L) by ring]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hres

end FirstCrossingExtraction


/-- Specialize the relative extraction estimate at the incidence threshold of the reduction. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.H2 := by
  let C : ℝ := 128 * (Real.exp 1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn A hA hAn α hα hinc
  obtain ⟨B, hBA, hfree, hsize⟩ := FirstCrossingExtraction.finite_extraction A hA
  have hBn : (B.card : ℝ) ≤ Erdos142.r 3 n := by
    exact_mod_cast OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard (hBA.trans hAn) hfree
  let ρ : ℝ := (Erdos142.r 3 n : ℝ) / n
  let L : ℝ := Real.logb 2 (1 / ρ)
  let Q : ℝ := max 2 ((FirstCrossingExtraction.midpointCount A : ℝ) / A.card)
  let E : ℝ := 2 * Real.sqrt (2 * α)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < Erdos142.r 3 n := by
    exact_mod_cast OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.r3_positive hn
  have hrn : (Erdos142.r 3 n : ℝ) ≤ n := by
    exact_mod_cast OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.r_le_length 3 n
  have hρ : 0 < ρ := div_pos hr hn'
  have hρ1 : ρ ≤ 1 := (div_le_one hn').2 hrn
  have hinv : 1 ≤ 1 / ρ := (le_div_iff₀ hρ).2 (by simpa using hρ1)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) hinv
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  change Q ≤ (2 : ℝ) ^ (α * L^2) at hinc
  have hLog : Real.logb 2 Q ≤ α * L^2 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hQ).2 hinc
  have hroot : Real.sqrt (2 * Real.logb 2 Q) ≤ Real.sqrt (2*α) * L := by
    calc
      _ ≤ Real.sqrt ((2*α)*L^2) := Real.sqrt_le_sqrt (by nlinarith only [hLog])
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL]
  have hpow : (2 : ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 Q)) ≤ ρ ^ (-E) := by
    calc
      _ ≤ (2 : ℝ) ^ (L * E) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [E]; nlinarith only [hroot])
      _ = (1 / ρ) ^ E := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = _ := by rw [one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
  change 1 / C * (A.card : ℝ) / (2 : ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 Q)) ≤ B.card at hsize
  have hB' := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 Q)))).1 hsize
  have hmul : 1 / C * (A.card : ℝ) ≤ (Erdos142.r 3 n : ℝ) * ρ ^ (-E) :=
    hB'.trans (mul_le_mul hBn hpow (by positivity) hr.le)
  have hsplit : (Erdos142.r 3 n : ℝ) * ρ ^ (-E) = n * ρ ^ (1-E) := by
    rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
    dsimp [ρ]
    field_simp
  rw [hsplit] at hmul
  change (A.card : ℝ) ≤ C * n * ρ ^ (1-E)
  calc
    _ = C * (1 / C * (A.card : ℝ)) := by field_simp
    _ ≤ C * (n * ρ ^ (1-E)) := mul_le_mul_of_nonneg_left hmul hC.le
    _ = _ := by ring
