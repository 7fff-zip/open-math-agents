import OMAStatements.S_mo_147410
import Mathlib

namespace OMA.P_mo_147410
open Filter Topology
open scoped InnerProductSpace

theorem sol (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F G : Submodule 𝕜 E) [F.HasOrthogonalProjection]
    [G.HasOrthogonalProjection] (hFG : F ⊓ G = ⊥) (x : ℕ → E) (hx0 : x 0 ∈ F)
    (hx : ∀ k, x (2 * k + 1) = G.starProjection (x (2 * k)) ∧
          x (2 * k + 2) = F.starProjection (x (2 * k + 1))) :
    Tendsto x atTop (𝓝 0) := by
  classical
  -- the projection used at step n
  let Q : ℕ → E →L[𝕜] E := fun n => if Even n then G.starProjection else F.starProjection
  have hQper : ∀ n, Q (n + 2) = Q n := by
    intro n
    simp only [Q, Nat.even_add, even_two, iff_true]
  have hQper' : ∀ n j, Q (n + 2 * j) = Q n := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih => rw [show n + 2 * (j + 1) = (n + 2 * j) + 2 by ring, hQper, ih]
  have hmem : ∀ n, (Even n → x n ∈ F) ∧ (¬ Even n → x n ∈ G) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨fun _ => ?_, fun h => absurd (even_two_mul k) h⟩
      cases k with
      | zero => simpa using hx0
      | succ k =>
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, (hx k).2]
        exact Submodule.starProjection_apply_mem _ _
    · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      rw [(hx k).1]
      exact Submodule.starProjection_apply_mem _ _
  have hstep : ∀ n, x (n + 1) = Q n (x n) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [Q, even_two_mul, if_true]
      exact (hx k).1
    · have : ¬ Even (2 * k + 1) := by simp
      simp only [Q, this, if_false]
      exact (hx k).2
  have hfix : ∀ n, Q (n + 1) (x n) = x n := by
    intro n
    by_cases he : Even n
    · have : ¬ Even (n + 1) := by simp [Nat.even_add_one, he]
      simp only [Q, this, if_false]
      exact Submodule.starProjection_eq_self_iff.mpr ((hmem n).1 he)
    · have : Even (n + 1) := by simp [Nat.even_add_one, he]
      simp only [Q, this, if_true]
      exact Submodule.starProjection_eq_self_iff.mpr ((hmem n).2 he)
  have hsa : ∀ n u v, ⟪Q n u, v⟫_𝕜 = ⟪u, Q n v⟫_𝕜 := by
    intro n u v
    simp only [Q]
    split_ifs
    · exact Submodule.inner_starProjection_left_eq_right _ _ _
    · exact Submodule.inner_starProjection_left_eq_right _ _ _
  have hidem : ∀ n u, Q n (Q n u) = Q n u := by
    intro n u
    simp only [Q]
    split_ifs
    · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  -- inner product identities
  have base : ∀ k, ⟪x k, x (k + 1)⟫_𝕜 = ⟪x (k + 1), x (k + 1)⟫_𝕜 := by
    intro k
    rw [hstep k, ← hidem k (x k), ← hsa, hidem]
  have L : ∀ t k, ⟪x k, x (k + 1 + 2 * t)⟫_𝕜 = ⟪x (k + 1 + t), x (k + 1 + t)⟫_𝕜 := by
    intro t
    induction t with
    | zero => intro k; simpa using base k
    | succ t ih =>
      intro k
      have e1 : k + 1 + 2 * (t + 1) = (k + 2 + 2 * t) + 1 := by ring
      rw [e1, hstep, ← hsa]
      have e2 : Q (k + 2 + 2 * t) = Q k := by
        rw [show k + 2 + 2 * t = k + 2 * (t + 1) by ring, hQper']
      rw [e2, ← hstep, show k + 2 + 2 * t = (k + 1) + 1 + 2 * t by ring, ih (k + 1)]
      ring_nf
  have evenL : ∀ n s, ⟪x (2 * n), x (2 * n + 2 * (s + 1))⟫_𝕜 =
      ⟪x (n + (n + s + 1)), x (n + (n + s + 1))⟫_𝕜 := by
    intro n s
    have e1 : 2 * n + 2 * (s + 1) = (2 * n + 1 + 2 * s) + 1 := by ring
    rw [e1, hstep, ← hsa]
    have e2 : Q (2 * n + 1 + 2 * s) = Q (2 * n + 1) := hQper' _ _
    rw [e2, hfix, L s (2 * n)]
    ring_nf
  -- norms
  have hnormsq : ∀ k, ‖x (k + 1)‖ ^ 2 ≤ ‖x k‖ * ‖x (k + 1)‖ := by
    intro k
    have h := congrArg RCLike.re (base k)
    rw [inner_self_eq_norm_sq] at h
    rw [← h]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hanti : Antitone fun n => ‖x n‖ := by
    refine antitone_nat_of_succ_le fun k => ?_
    show ‖x (k + 1)‖ ≤ ‖x k‖
    have := hnormsq k
    by_cases h0 : ‖x (k + 1)‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖x (k + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  obtain ⟨r, hr⟩ : ∃ r, Tendsto (fun n => ‖x n‖) atTop (𝓝 r) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨n, hn⟩ => hn ▸ norm_nonneg _⟩⟩
  have hr2 : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 (r ^ 2)) := hr.pow 2
  have hge : ∀ n, r ^ 2 ≤ ‖x n‖ ^ 2 := by
    intro n
    have hrle : r ≤ ‖x n‖ := hanti.le_of_tendsto hr n
    have : 0 ≤ r := ge_of_tendsto' hr (fun _ => norm_nonneg _)
    nlinarith
  -- the even subsequence is Cauchy
  have hdist : ∀ n m, n ≤ m → ‖x (2 * n) - x (2 * m)‖ ^ 2 =
      ‖x (2 * n)‖ ^ 2 + ‖x (2 * m)‖ ^ 2 - 2 * ‖x (n + m)‖ ^ 2 := by
    intro n m hnm
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · simp only [sub_self, norm_zero]; ring_nf
    · obtain ⟨s, rfl⟩ : ∃ s, m = n + (s + 1) := ⟨m - n - 1, by omega⟩
      have h := congrArg RCLike.re (evenL n s)
      rw [inner_self_eq_norm_sq] at h
      rw [@norm_sub_sq 𝕜, show 2 * (n + (s + 1)) = 2 * n + 2 * (s + 1) by ring, h,
        show n + (n + s + 1) = n + (n + (s + 1)) by ring]
      ring
  have hcauchy : CauchySeq fun n => x (2 * n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hev : ∀ᶠ j in atTop, ‖x j‖ ^ 2 < r ^ 2 + ε ^ 2 / 2 :=
      (hr2.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN (2 * n) (by omega)
    have h2 := hN (2 * N) (by omega)
    have h3 := hge (N + n)
    have hd := hdist N n hn
    have hsq : ‖x (2 * n) - x (2 * N)‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_rev, hd]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- consecutive differences tend to zero
  have hdiff : Tendsto (fun n => x n - x (n + 1)) atTop (𝓝 0) := by
    have hpy : ∀ n, ‖x n - x (n + 1)‖ ^ 2 = ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2 := by
      intro n
      have h := congrArg RCLike.re (base n)
      rw [inner_self_eq_norm_sq] at h
      rw [@norm_sub_sq 𝕜, h]
      ring
    have h2 : Tendsto (fun n => ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2) atTop (𝓝 (r ^ 2 - r ^ 2)) :=
      hr2.sub ((tendsto_add_atTop_iff_nat 1).mpr hr2)
    rw [sub_self] at h2
    have h3 : Tendsto (fun n => ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
      have := (h2.congr (fun n => (hpy n).symm)).sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h3
  have hzF : z ∈ F := by
    have hP : Tendsto (fun n => F.starProjection (x (2 * n))) atTop (𝓝 (F.starProjection z)) :=
      (F.starProjection.continuous.tendsto z).comp hz
    have heq : (fun n => F.starProjection (x (2 * n))) = fun n => x (2 * n) := by
      funext n
      exact Submodule.starProjection_eq_self_iff.mpr ((hmem (2 * n)).1 (even_two_mul n))
    rw [heq] at hP
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique hP hz)
  have hzG : z ∈ G := by
    have hodd : Tendsto (fun n => x (2 * n + 1)) atTop (𝓝 z) := by
      have hd := hdiff.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
      have := hz.sub hd
      simp only [sub_zero] at this
      refine this.congr (fun n => ?_)
      simp [Function.comp]
    have hP : Tendsto (fun n => G.starProjection (x (2 * n + 1))) atTop
        (𝓝 (G.starProjection z)) := (G.starProjection.continuous.tendsto z).comp hodd
    have heq : (fun n => G.starProjection (x (2 * n + 1))) = fun n => x (2 * n + 1) := by
      funext n
      have : ¬ Even (2 * n + 1) := by simp
      exact Submodule.starProjection_eq_self_iff.mpr ((hmem (2 * n + 1)).2 this)
    rw [heq] at hP
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique hP hodd)
  have hz0 : z = 0 := by
    have : z ∈ F ⊓ G := ⟨hzF, hzG⟩
    rw [hFG] at this
    exact (Submodule.mem_bot 𝕜).mp this
  have hr0 : r = 0 := by
    have h1 : Tendsto (fun n => ‖x (2 * n)‖) atTop (𝓝 ‖z‖) := hz.norm
    have h2 : Tendsto (fun n => ‖x (2 * n)‖) atTop (𝓝 r) :=
      hr.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    rw [tendsto_nhds_unique h2 h1, hz0, norm_zero]
  rw [hr0] at hr
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hr

end OMA.P_mo_147410

open OMA.S_mo_147410 in
theorem OMA.solution : type_of% @OMA.S_mo_147410.main :=
  fun 𝕜 _ E _ _ _ F G _ _ hFG x hx0 hx => OMA.P_mo_147410.sol 𝕜 E F G hFG x hx0 hx
