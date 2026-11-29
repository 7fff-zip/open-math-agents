import OMAStatements.S_mo_417847
import Mathlib

open scoped Topology

namespace OMA.MO417847

open OMA.S_mo_417847

private theorem strip_open (n : ℕ) : IsOpen (strip n) :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem strip_disjoint {m n : ℕ} (hne : m ≠ n) {z : ℂ}
    (hm : z ∈ strip m) (hn : z ∈ strip n) : False := by
  change (m : ℝ) - 1 / 3 < z.re ∧ z.re < (m : ℝ) + 1 / 3 at hm
  change (n : ℝ) - 1 / 3 < z.re ∧ z.re < (n : ℝ) + 1 / 3 at hn
  rcases lt_or_gt_of_ne hne with h | h
  · have hgap : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hm.2, hn.1]
  · have hgap : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hm.1, hn.2]

private theorem strip_summable (t : ℂ) (d : ℕ → ℂ) {z : ℂ} (hz : z ∈ domain) :
    Summable (fun n => d n * system t n z) := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
  apply summable_of_ne_finset_zero (s := {m})
  intro n hn
  have hneq : n ≠ m := by simpa using hn
  have hnot : z ∉ strip n := fun h => strip_disjoint hneq h hm
  simp [system, hnot]

private theorem sum_strip (t : ℂ) (d : ℕ → ℂ) {m : ℕ} {z : ℂ} (hz : z ∈ strip m) :
    (∑' n, d n * system t n z) = d m * amplitude t m := by
  rw [tsum_eq_single m]
  · simp [system, hz]
  · intro n hn
    have hnot : z ∉ strip n := fun h => strip_disjoint hn h hz
    simp [system, hnot]

private theorem solving_iff (t : ℂ) (d : ℕ → ℂ) :
    solves t d ↔ ∀ n, d n * amplitude t n = 0 := by
  constructor
  · intro hd n
    have hc : (n : ℂ) ∈ strip n := by
      change (n : ℝ) - 1 / 3 < (n : ℂ).re ∧ (n : ℂ).re < (n : ℝ) + 1 / 3
      constructor <;> simp
    have hn := hd (n : ℂ) (Set.mem_iUnion.mpr ⟨n, hc⟩)
    rwa [sum_strip t d hc] at hn
  · intro h z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact (sum_strip t d hn).trans (h n)

private theorem main : IsOpen domain ∧
  (∀ t : ℂ, ‖t‖ ≤ 1 →
    (∀ n, DifferentiableOn ℂ (system t n) domain) ∧
    (∀ n z, ‖system t n z‖ ≤ (1 / 2 : ℝ) ^ n)) ∧
  (∀ (t : ℂ) (d : ℕ → ℂ) (z : ℂ), z ∈ domain →
    Summable (fun n => d n * system t n z)) ∧
  (∀ d : ℕ → ℂ, solves 0 d ↔ ∀ n : ℕ, n ≠ 0 → d n = 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    let t : ℂ := 1 / (m : ℂ)
    ‖t‖ ≤ 1 ∧
    (∀ n z, ‖system t n z - system 0 n z‖ < ε) ∧
    (∀ d : ℕ → ℂ, solves t d ↔ d = 0)) := by
  refine ⟨isOpen_iUnion strip_open, ?_, strip_summable, ?_, ?_⟩
  · intro t ht
    constructor
    · intro n z hz
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
      have heMem : ∀ᶠ w in 𝓝 z, w ∈ strip m := (strip_open m).mem_nhds hm
      have he : system t n =ᶠ[𝓝 z] fun _ => system t n z :=
        heMem.mono (fun w hw => by
          by_cases h : n = m
          · subst n
            simp [system, hw, hm]
          · have hz' : z ∉ strip n := fun hh => strip_disjoint h hh hm
            have hw' : w ∉ strip n := fun hh => strip_disjoint h hh hw
            simp [system, hz', hw'])
      have hconst : DifferentiableAt ℂ (fun _ : ℂ => system t n z) z := differentiableAt_const _
      exact (hconst.congr_of_eventuallyEq he).differentiableWithinAt
    · intro n z
      by_cases hz : z ∈ strip n
      · by_cases hn : n = 0
        · subst n
          simpa [system, amplitude, hz] using ht
        · norm_num [system, amplitude, hz, hn, norm_pow, norm_div]
      · simp [system, hz]
  · intro d
    rw [solving_iff]
    constructor
    · intro h n hn
      have hprod := h n
      rw [amplitude, if_neg hn] at hprod
      exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ (by norm_num))
    · intro h n
      by_cases hn : n = 0
      · simp [amplitude, hn]
      · simp [h n hn]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / ε))
    have hm₁ : 1 < (m : ℝ) := (le_max_left ..).trans_lt hm
    have hmε : 1 / ε < (m : ℝ) := (le_max_right ..).trans_lt hm
    have hmpos : 0 < m := by
      exact_mod_cast (show 0 < (m : ℝ) by linarith)
    let t : ℂ := 1 / (m : ℂ)
    have hnorm : ‖t‖ = 1 / (m : ℝ) := by simp [t]
    have hsmall : ‖t‖ < ε := by
      rw [hnorm, div_lt_iff₀ (by positivity)]
      have h := (div_lt_iff₀ hε).mp hmε
      linarith
    have ht1 : ‖t‖ ≤ 1 := by rw [hnorm, div_le_iff₀ (by positivity)]; linarith
    have ht0 : t ≠ 0 := by dsimp [t]; exact one_div_ne_zero (by exact_mod_cast hmpos.ne')
    refine ⟨m, hmpos, ht1, ?_, ?_⟩
    · intro n z
      by_cases hz : z ∈ strip n
      · by_cases hn : n = 0
        · subst n
          simpa [system, amplitude, hz, t] using hsmall
        · simpa [system, amplitude, hz, hn] using hε
      · simpa [system, hz] using hε
    · intro d
      rw [solving_iff]
      constructor
      · intro h
        funext n
        have ha : amplitude t n ≠ 0 := by
          by_cases hn : n = 0
          · simpa [amplitude, hn] using ht0
          · simp only [amplitude, if_neg hn]
            exact pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp (h n)).resolve_right ha
      · rintro rfl n
        simp

end OMA.MO417847

theorem OMA.solution : type_of% @OMA.S_mo_417847.main := OMA.MO417847.main
