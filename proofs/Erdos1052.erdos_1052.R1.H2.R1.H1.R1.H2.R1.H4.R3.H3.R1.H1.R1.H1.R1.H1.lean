import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1

/-! Graham's leaf bound excludes the balance with no factor three among the simple primes. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen prime_dvd_prime_pow one_add_le_B zleaf_form
  mersenne_bound zleaf_bound)


private theorem grahamUnitaryLeafBound {u e : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17)
    (hbalance : (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q)) :
    ∃ L : Finset ℕ, L ⊆ S ∧
      (∀ p ∈ L, (∃ k : ℕ, p + 1 = 2 ^ k) ∨
        ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 17 ^ j) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ (4 * u)) * ((1 + (17 : ℚ) ^ e) / (17 : ℚ) ^ e) *
        ∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  have h17 : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    prime_dvd_prime_pow h17
  have hE : (2 ^ (4 * u) + 1) * (1 + 17 ^ e) * (∏ q ∈ S, (q + 1)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) := by
    simpa only [Nat.add_comm] using hbalance
  obtain ⟨L, hLS, hleaf, habund⟩ := master_gen hP hK (pow_pos (by decide) _) hE
    (fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ hneq => (hneq rfl).elim)
  refine ⟨L, hLS, ?_, ?_⟩
  · intro p hp
    by_cases hm : ∃ k : ℕ, p + 1 = 2 ^ k
    · exact Or.inl hm
    · exact Or.inr (zleaf_form h17 (by decide) (hP p (hLS hp)).1 (hP p (hLS hp)).2
        (hleaf p hp) hm)
  · push_cast at habund
    exact habund

private theorem leafAbundancyBound {L : Finset ℕ}
    (hprime : ∀ p ∈ L, p.Prime) (hmod : ∀ p ∈ L, p % 3 = 1)
    (hform : ∀ p ∈ L, (∃ k : ℕ, p + 1 = 2 ^ k) ∨
      ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 17 ^ j) :
    (∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047)) * (17 / 14) := by
  classical
  let β (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let isMersenne (p : ℕ) : Prop := ∃ i : ℕ, p + 1 = 2 ^ i
  let M := L.filter isMersenne
  let T := L.filter (fun p => ¬ isMersenne p)
  have hpos (p : ℕ) (hp : p ∈ L) : 0 < β p := by
    have htwo : (2 : ℚ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    exact div_pos (by linarith) (by linarith)
  have hM : (∏ p ∈ M, β p) ≤ (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047) := by
    let γ (p : ℕ) : ℚ := if p = 3 then 1 else β p
    have hγ (p : ℕ) (hp : p ∈ M) : γ p = β p := by
      have hne : p ≠ 3 := by
        intro heq
        have hpmod := hmod p (mem_filter.mp hp).1
        omega
      simp [γ, hne]
    have hb := mersenne_bound γ M
      (fun p hp => hprime p (mem_filter.mp hp).1)
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => by rw [hγ p hp]; exact ⟨hpos p (mem_filter.mp hp).1, le_rfl⟩)
      (by norm_num [γ, β])
    rw [Finset.prod_congr rfl hγ] at hb
    norm_num [γ, β] at hb ⊢
    exact hb
  have hT : (∏ p ∈ T, β p) ≤ (17 : ℚ) / 14 := by
    have hz := zleaf_bound (z := 17) (i := 1) (by norm_num) (by norm_num) T (by
      intro p hp
      obtain ⟨hpL, hpnot⟩ := mem_filter.mp hp
      exact (hform p hpL).resolve_left hpnot)
    norm_num [β] at hz ⊢
    exact hz
  change (∏ p ∈ L, β p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not L isMersenne β]
  exact mul_le_mul hM hT
    (Finset.prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).le) (by norm_num)

private theorem unitaryAbundancyImpossible (u e : ℕ) (L : Finset ℕ)
    (hu : 0 < u) (he : 0 < e)
    (hprime : ∀ p ∈ L, p.Prime)
    (hmod : ∀ p ∈ L, p % 3 = 1)
    (hform : ∀ p ∈ L, (∃ k : ℕ, p + 1 = 2 ^ k) ∨
      ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 17 ^ j)
    (hlow : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ (4 * u)) * ((1 + (17 : ℚ) ^ e) / (17 : ℚ) ^ e) *
      ∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1)) : False := by
  have htwo : (16 : ℚ) ≤ (2 : ℚ) ^ (4 * u) := by
    calc
      (16 : ℚ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hseventeen : (17 : ℚ) ≤ (17 : ℚ) ^ e := by
    simpa using pow_le_pow_right₀ (show (1 : ℚ) ≤ 17 by norm_num) (show 1 ≤ e by omega)
  have hfirst : 1 + 1 / (2 : ℚ) ^ (4 * u) ≤ 17 / 16 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) htwo
    linarith
  have hsecond : (1 + (17 : ℚ) ^ e) / (17 : ℚ) ^ e ≤ 18 / 17 := by
    rw [add_div, div_self (by positivity)]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 17) hseventeen
    linarith
  have hsc := mul_le_mul hfirst hsecond (by positivity) (by norm_num : (0 : ℚ) ≤ 17 / 16)
  have hprod : 0 ≤ ∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have htwo : (2 : ℚ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hupper := mul_le_mul hsc (leafAbundancyBound hprime hmod hform) hprod (by norm_num)
  have hnum : (17 / 16 : ℚ) * (18 / 17) *
      ((4 / 3 * (16 / 15) * (64 / 63) * (2048 / 2047)) * (17 / 14)) < 2 := by norm_num
  exact (lt_irrefl (2 : ℚ)) (hlow.trans_lt (hupper.trans_lt hnum))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro u e S hu _ he _ hS hmod hbalance
  obtain ⟨L, hLS, hform, habund⟩ := grahamUnitaryLeafBound hS hbalance
  have hu0 : 0 < u := by
    obtain ⟨k, hk⟩ := hu
    omega
  exact (unitaryAbundancyImpossible u e L hu0 he
    (fun p hp => (hS p (hLS hp)).1) (fun p hp => hmod p (hLS hp)) hform habund).elim
