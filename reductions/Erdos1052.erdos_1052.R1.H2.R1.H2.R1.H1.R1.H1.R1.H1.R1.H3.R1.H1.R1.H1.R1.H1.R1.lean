import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

private abbrev Pval : ℕ := 59649589127497217
private abbrev Qval : ℕ := 5704689200685129054721

private def BaseHyp (n : ℕ) (S : Finset ℕ) : Prop :=
  let a := padicValNat 2 n
  let e := n.factorization Pval
  let f := n.factorization Qval
  let T := ((n.primeFactors.erase 2).erase Pval).erase Qval
  Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
  31 ∣ n ∧
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
  223 ∣ n ∧ 607 ∣ n ∧
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
  5 ≤ S.card ∧ S.card ≤ 44 ∧ (∀ z ∈ S, 4201 ≤ z) ∧
  (∃ z₀ ∈ S, z₀.Prime ∧ 4201 ≤ z₀ ∧ z₀ ≤ 1100219 ∧
    z₀ ∉ ({59932673, 169093633, 84546817, 6450963654976918500832014827521, Pval, Qval} : Finset ℕ)) ∧
  128 ≤ a ∧ a % 256 = 128 ∧
  Pval ^ 16 ∣ n ∧ e % 128 ≠ 64 ∧ e % 256 ≠ 128 ∧
  Qval ^ 8 ∣ n ∧ 29824794563748608 ≤ f ∧ f % 512 = 256 ∧
  e % (Qval - 1) ≠ (Qval - 1) / 2 ∧
  f % (Pval - 1) = (Pval - 1) / 2 ∧
  59932673 ∈ S ∧
  4 ≤ n.factorization 59932673 ∧ n.factorization 59932673 % 8 = 4 ∧
  6450963654976918500832014827521 ∈ S ∧
  e = (1 + a.factorization Pval) + (1 + f.factorization Pval) +
      (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Pval) ∧
  f = (1 + a.factorization Qval) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval) ∧
  (1 ≤ a.factorization Qval ∨
    29824794563748607 ≤ ∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval)

/-- Branch with `169093633 ∈ S`, together with `29824794563748608 ≤ f`, `f % 512 = 256`, `128 ≤ a`, and the `Q`-valuation dichotomy. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    BaseHyp n S → 169093633 ∈ S → padicValNat 2 n ≤ A

/-- Branch with `84546817 ∈ S`, together with `29824794563748608 ≤ f`, `f % 512 = 256`, `128 ≤ a`, and the `Q`-valuation dichotomy. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    BaseHyp n S → 84546817 ∈ S → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1
  refine ⟨max A₁ A₂, ?_⟩
  intro n S
  dsimp only
  intro hup hS hS128 hprod3 h3 h5 h7 h19 hN h31 hsmall h223 h607 hprod5
    hSc5 hSc44 hS4201 hSsmall ha256 hP16 he128 hQ8 hf128 heQ hfP he256 hf256
    h59 hdisj h59v h645 heq_e heq_f
  have hfP' : n.factorization Qval % 59649589127497216 = 29824794563748608 := by
    have h1 : (59649589127497217 : ℕ) - 1 = 59649589127497216 := by norm_num
    have h2 : ((59649589127497217 : ℕ) - 1) / 2 = 29824794563748608 := by norm_num
    rw [h1, h2] at hfP
    exact hfP
  have hf_ge : 29824794563748608 ≤ n.factorization Qval := by
    rw [← hfP']
    exact Nat.mod_le _ _
  have hf_512 : n.factorization Qval % 512 = 256 := by
    have hdvd : 512 ∣ 59649589127497216 := by norm_num
    rw [← Nat.mod_mod_of_dvd (n.factorization Qval) hdvd, hfP']
  have ha_ge : 128 ≤ padicValNat 2 n := by
    rw [← ha256]
    exact Nat.mod_le _ _
  have h59v_ge : 4 ≤ n.factorization 59932673 := by
    rw [← h59v]
    exact Nat.mod_le _ _
  have hz0 : ∃ z₀ ∈ S, z₀.Prime ∧ 4201 ≤ z₀ ∧ z₀ ≤ 1100219 ∧
      z₀ ∉ ({59932673, 169093633, 84546817, 6450963654976918500832014827521, Pval, Qval} : Finset ℕ) := by
    rcases hSsmall with ⟨z₀, hz₀S, hz₀le⟩
    refine ⟨z₀, hz₀S, ((hS z₀).mp hz₀S).1, hS4201 z₀ hz₀S, hz₀le, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hz₀le; norm_num at hz₀le
    · intro h; rw [h] at hz₀le; norm_num at hz₀le
    · intro h; rw [h] at hz₀le; norm_num at hz₀le
    · intro h; rw [h] at hz₀le; norm_num at hz₀le
    · intro h; rw [h] at hz₀le; norm_num [Pval] at hz₀le
    · intro h; rw [h] at hz₀le; norm_num [Qval] at hz₀le
  have hQ_dich : 1 ≤ (padicValNat 2 n).factorization Qval ∨
      29824794563748607 ≤
        ∑ z ∈ ((n.primeFactors.erase 2).erase Pval).erase Qval,
          (z ^ n.factorization z + 1).factorization Qval := by
    by_cases h0 : (padicValNat 2 n).factorization Qval = 0
    · right
      have heq_f' : n.factorization Qval =
          1 + ∑ z ∈ ((n.primeFactors.erase 2).erase Pval).erase Qval,
            (z ^ n.factorization z + 1).factorization Qval := by
        simpa [Pval, Qval, h0] using heq_f
      have hle : 1 + 29824794563748607 ≤
          1 + ∑ z ∈ ((n.primeFactors.erase 2).erase Pval).erase Qval,
            (z ^ n.factorization z + 1).factorization Qval := by
        rw [← heq_f']
        exact hf_ge
      exact Nat.le_of_add_le_add_left hle
    · left
      exact Nat.pos_of_ne_zero h0
  have hbase : BaseHyp n S :=
    ⟨hup, hS, hS128, hprod3, h3, h5, h7, h19, hN, h31, hsmall, h223, h607, hprod5,
     hSc5, hSc44, hS4201, hz0, ha_ge, ha256, hP16, he128, he256, hQ8, hf_ge, hf_512,
     heQ, hfP, h59, h59v_ge, h59v, h645, heq_e, heq_f, hQ_dich⟩
  rcases hdisj with h169 | h84
  · exact le_trans (hA₁ n S hbase h169) (le_max_left A₁ A₂)
  · exact le_trans (hA₂ n S hbase h84) (le_max_right A₁ A₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
