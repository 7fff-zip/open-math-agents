import OMAStatements.S_mo_17632

-- Proof for MathOverflow 17632: at the first index k where c, d differ (say d_k < c_k), the tails have
-- equal power sums, but c_k^p ≤ Σ tail c^p = Σ tail d^p ≤ d_k^(p-2)·Σ tail d², impossible as p → ∞.

namespace OMA.P17632
open Filter Topology

theorem summable_pow (c : ℕ → ℝ) (h0 : ∀ n, 0 ≤ c n) (ha : Antitone c)
    (hs : Summable (fun n => c n ^ 2)) (m : ℕ) : Summable (fun n => c n ^ (m + 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg (h0 n) _) (fun n => ?_)
    (hs.mul_left (c 0 ^ m))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 n) (ha (Nat.zero_le n)) m)
    (sq_nonneg _)

/-- The core: if `c`, `d` agree below `k` and `d k < c k`, the power sums cannot all agree. -/
theorem core (c d : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hd0 : ∀ n, 0 ≤ d n) (hca : Antitone c)
    (hda : Antitone d) (hcs : Summable (fun n => c n ^ 2)) (hds : Summable (fun n => d n ^ 2))
    (hsum : ∀ m : ℕ, ∑' n, c n ^ (m + 2) = ∑' n, d n ^ (m + 2)) (k : ℕ)
    (hagree : ∀ n < k, c n = d n) (hlt : d k < c k) : False := by
  have hck : 0 < c k := lt_of_le_of_lt (hd0 k) hlt
  set S := ∑' i, d (i + k) ^ 2 with hS
  have key : ∀ m : ℕ, c k ^ (m + 2) ≤ d k ^ m * S := by
    intro m
    have hcm := summable_pow c hc0 hca hcs m
    have hdm := summable_pow d hd0 hda hds m
    have e := hsum m
    rw [← hcm.sum_add_tsum_nat_add k, ← hdm.sum_add_tsum_nat_add k,
      Finset.sum_congr rfl (fun n hn => by rw [hagree n (Finset.mem_range.1 hn)])] at e
    have e' : ∑' i, c (i + k) ^ (m + 2) = ∑' i, d (i + k) ^ (m + 2) := add_left_cancel e
    have hcm' := (summable_nat_add_iff k).2 hcm
    have hdm' := (summable_nat_add_iff k).2 hdm
    have hds' : Summable (fun i => d (i + k) ^ 2) := (summable_nat_add_iff k).2 hds
    have low : c k ^ (m + 2) ≤ ∑' i, c (i + k) ^ (m + 2) := by
      have := hcm'.le_tsum 0 (fun j _ => pow_nonneg (hc0 _) _)
      simpa using this
    have up : ∑' i, d (i + k) ^ (m + 2) ≤ ∑' i, d k ^ m * d (i + k) ^ 2 := by
      refine hdm'.tsum_le_tsum (fun i => ?_) (hds'.mul_left _)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hd0 _) (hda (Nat.le_add_left k i)) m) (sq_nonneg _)
    rw [tsum_mul_left] at up
    linarith
  set r := d k / c k with hr
  have hr0 : 0 ≤ r := div_nonneg (hd0 k) hck.le
  have hr1 : r < 1 := (div_lt_one hck).2 hlt
  have key' : ∀ m : ℕ, c k ^ 2 ≤ r ^ m * S := by
    intro m
    have h1 := key m
    have hpos : 0 < c k ^ m := pow_pos hck m
    rw [hr, div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc c k ^ 2 * c k ^ m = c k ^ (m + 2) := by ring
      _ ≤ d k ^ m * S := h1
  have hlim : Tendsto (fun m : ℕ => r ^ m * S) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const S
  have hev := hlim.eventually (gt_mem_nhds (pow_pos hck 2))
  obtain ⟨m, hm⟩ := hev.exists
  linarith [key' m]

end OMA.P17632

open Filter Topology OMA.P17632 in
theorem OMA.solution : type_of% @OMA.S_mo_17632.main := by
  intro c d hc0 hd0 hca hda hcs hds hp
  have hsum : ∀ m : ℕ, ∑' n, c n ^ (m + 2) = ∑' n, d n ^ (m + 2) :=
    fun m => hp (m + 2) (by omega)
  by_contra hne
  have hex : ∃ k, c k ≠ d k := by
    by_contra h
    exact hne (funext fun n => by_contra fun h' => h ⟨n, h'⟩)
  classical
  let k := Nat.find hex
  have hk : c k ≠ d k := Nat.find_spec hex
  have hagree : ∀ n < k, c n = d n := fun n hn => by
    by_contra h
    exact Nat.find_min hex hn h
  rcases lt_or_gt_of_ne hk with h | h
  · exact core d c hd0 hc0 hda hca hds hcs (fun m => (hsum m).symm) k
      (fun n hn => (hagree n hn).symm) h
  · exact core c d hc0 hd0 hca hda hcs hds hsum k hagree h
