import OMAReductions.R_Erdos51_erdos_51_R1

/-!
# Erdős 51, step `R1.H1`: from unbounded least-preimage ratios to the infinite-set form

Let `mf a` be the least totient preimage of `a`, and `s K` the least `a > 0` (with a preimage)
such that `K * a ≤ mf a`; the hypothesis says `s K` exists for every `K`. Take `A = range s`.
`s` is monotone, and `s K > N` once `K > ∑_{a ≤ N} mf a`, so `A` is infinite. If `a = s j ≥ s K`
then either `j ≥ K`, or `s j = s K`; in both cases `mf a / a ≥ K`, which gives the limit.
-/

namespace OMA.E51R1H1

open Filter
open scoped Nat Classical

/-- The least totient preimage of `a` (`0` if there is none). -/
noncomputable def mf (a : ℕ) : ℕ := if h : ∃ m, φ m = a then Nat.find h else 0

theorem mf_spec {a : ℕ} (h : ∃ m, φ m = a) : IsLeast (φ ⁻¹' {a}) (mf a) := by
  unfold mf; rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun k hk => Nat.find_min' h hk⟩

/-- `a` has a totient preimage and least-preimage ratio at least `K`. -/
def Good (K a : ℕ) : Prop := 0 < a ∧ (∃ m, φ m = a) ∧ K * a ≤ mf a

theorem good_exists
    (h : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k)
    (K : ℕ) : ∃ a, Good K a := by
  obtain ⟨a, m, ha, hm, hK, hmin⟩ := h K
  have hex : ∃ m, φ m = a := ⟨m, hm⟩
  have h1 := mf_spec hex
  have : mf a = m := le_antisymm (h1.2 hm) (hmin _ h1.1)
  exact ⟨a, ha, hex, this ▸ hK⟩

/-- `s K` is the least `a` with ratio at least `K`. -/
noncomputable def s (h : ∀ K : ℕ, ∃ a, Good K a) (K : ℕ) : ℕ := Nat.find (h K)

theorem s_good (h : ∀ K : ℕ, ∃ a, Good K a) (K : ℕ) : Good K (s h K) := Nat.find_spec (h K)

theorem s_mono (h : ∀ K : ℕ, ∃ a, Good K a) {j K : ℕ} (hjK : j ≤ K) : s h j ≤ s h K := by
  obtain ⟨h0, hex, hr⟩ := s_good h K
  exact Nat.find_min' (h j) ⟨h0, hex, le_trans (Nat.mul_le_mul_right _ hjK) hr⟩

theorem s_gt (h : ∀ K : ℕ, ∃ a, Good K a) (N : ℕ) :
    N < s h (1 + ∑ a ∈ Finset.range (N + 1), mf a) := by
  by_contra hle
  push Not at hle
  set K := 1 + ∑ a ∈ Finset.range (N + 1), mf a
  obtain ⟨h0, -, hr⟩ := s_good h K
  have hmem : s h K ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hsum : mf (s h K) ≤ ∑ a ∈ Finset.range (N + 1), mf a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have : K ≤ K * s h K := Nat.le_mul_of_pos_right K h0
  omega

theorem bridge
    (h : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k) :
    ∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
      Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop := by
  have hg := good_exists h
  refine ⟨Set.range (s hg), fun a => mf a, ?_, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    exact ⟨_, ⟨_, rfl⟩, s_gt hg N⟩
  · rintro ⟨a, K, rfl⟩
    exact mf_spec (s_good hg K).2.1
  · rw [tendsto_atTop]
    intro B
    rw [eventually_atTop]
    refine ⟨⟨s hg ⌈B⌉₊, ⟨_, rfl⟩⟩, ?_⟩
    rintro ⟨a, j, rfl⟩ hle
    change s hg ⌈B⌉₊ ≤ s hg j at hle
    -- the ratio of `s j` is at least `⌈B⌉₊`
    have hK : ⌈B⌉₊ * s hg j ≤ mf (s hg j) := by
      rcases le_total ⌈B⌉₊ j with hj | hj
      · exact le_trans (Nat.mul_le_mul_right _ hj) (s_good hg j).2.2
      · have heq : s hg j = s hg ⌈B⌉₊ := le_antisymm (s_mono hg hj) hle
        rw [heq]; exact (s_good hg _).2.2
    have h0 : (0 : ℝ) < (s hg j : ℝ) := by exact_mod_cast (s_good hg j).1
    have hK' : ((⌈B⌉₊ : ℕ) : ℝ) * (s hg j : ℝ) ≤ (mf (s hg j) : ℝ) := by exact_mod_cast hK
    show B ≤ (mf (s hg j) : ℝ) / (s hg j : ℝ)
    rw [le_div_iff₀ h0]
    nlinarith [Nat.le_ceil B]

end OMA.E51R1H1

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1.H1 := OMA.E51R1H1.bridge
