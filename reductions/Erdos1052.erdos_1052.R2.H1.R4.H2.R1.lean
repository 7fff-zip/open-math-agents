import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4

/-!
# Sharp 51/50 odd-cube tail majorant, 2-adic ternary upgrade, and ternary core split

Reduction `Erdos1052.erdos_1052.R2.H1.R4.H2.R1` of `Erdos1052.erdos_1052.R2.H1.R4.H2`
(uniform upper bound on the odd-exponent cube-or-higher repeated odd core
`c_odd = ∏ q ∈ R_odd, q ^ n.factorization q` over unitary perfect numbers with
`4 ≤ S.card`).

Unconditionally proved inside this reduction:
1. **Sharp `1 + 1 / (2 k ^ 2)` odd-cube telescoping majorant (`odd_cube_tail`):**
   Every `q ∈ R_odd` has `3 ≤ n.factorization q` (`2 ≤ v_q(n)` and `Odd (v_q(n))`). For
   any finite set `T` of odd integers `≥ k` (`5 ≤ k`), induction on the minimum element
   using `(1 + 1 / p ^ 3) * (1 + 1 / (2 * (p + 2) ^ 2)) ≤ 1 + 1 / (2 * p ^ 2)`
   (equivalent to `0 ≤ 2 * p ^ 2 - 4 * p - 9`) proves
   `∏ p ∈ T, (1 + 1 / p ^ 3) ≤ 1 + 1 / (2 * k ^ 2)`.
   At `k = 5` (`3 ∉ R_odd`) this yields the exact integer ceiling
   `50 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 51 * c_odd` (`≤ 1.02` abundance).
2. **Global `238 / 225` cube-core ceiling (`odd_core_abundance_with_three`):**
   When `3 ∈ R_odd` (`3 ≤ n.factorization 3`), `27 * (1 + 3 ^ e) ≤ 28 * 3 ^ e` combines
   with `50 / 51` on `R_odd.erase 3` to give
   `225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd`.
3. **2-adic exponent upgrade (`five_le_two_val_of_three_mem_R_odd`):**
   When `3 ∈ R_odd`, `Odd (n.factorization 3)` forces `4 ∣ 1 + 3 ^ n.factorization 3`,
   which together with `2 ^ S.card ∣ ∏ p ∈ S, (1 + p)` and `4 ≤ S.card` forces
   `2 ^ 6 ∣ 2 * n`, upgrading `4 ≤ n.factorization 2` to `5 ≤ n.factorization 2`.

This splits `R2.H1.R4.H2` cleanly into:
- `H1`: ternary-free cube-or-higher odd cores (`3 ∉ R_odd`, `50 * σ*(c_odd) ≤ 51 * c_odd`),
- `H2`: ternary-divisible cube-or-higher odd cores (`3 ∈ R_odd`, `5 ≤ n.factorization 2`,
  and `225 * σ*(c_odd) ≤ 238 * c_odd`, encompassing the Wall-type `3 ^ 7` regime).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

lemma odd_cube_tail (T : Finset ℕ) (k : ℕ) (hk : 5 ≤ k)
    (h : ∀ p ∈ T, k ≤ p ∧ Odd p) :
    (∏ p ∈ T, (1 + ((p : ℚ) ^ 3)⁻¹)) ≤ 1 + (2 * (k : ℚ) ^ 2)⁻¹ := by
  induction T using Finset.strongInduction generalizing k with
  | H T ih =>
    have hk' : (5 : ℚ) ≤ k := by exact_mod_cast hk
    have hk2_pos : (0 : ℚ) < 2 * (k : ℚ) ^ 2 := by positivity
    by_cases hne : T.Nonempty
    · let p := T.min' hne
      have hp := Finset.min'_mem T hne
      have hkp := (h p hp).1
      have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast hk.trans hkp
      have hp0 : (0 : ℚ) < p := by linarith
      have hp2_pos : (0 : ℚ) < 2 * (p : ℚ) ^ 2 := by positivity
      have hnext : ∀ q ∈ T.erase p, p + 2 ≤ q ∧ Odd q := by
        intro q hq
        obtain ⟨hqp, hqT⟩ := Finset.mem_erase.mp hq
        have hpq : p ≤ q := Finset.min'_le T q hqT
        have ho := (h q hqT).2
        refine ⟨?_, ho⟩
        obtain ⟨i, hi⟩ := (h p hp).2
        obtain ⟨j, hj⟩ := ho
        omega
      have hrest := ih (T.erase p) (Finset.erase_ssubset hp) (p + 2) (by omega) hnext
      have hstep : (1 + ((p : ℚ) ^ 3)⁻¹) * (1 + (2 * ((p + 2 : ℕ) : ℚ) ^ 2)⁻¹) ≤
          1 + (2 * (p : ℚ) ^ 2)⁻¹ := by
        push_cast
        have hnext_pos : (0 : ℚ) < 2 * ((p : ℚ) + 2) ^ 2 := by positivity
        have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := by positivity
        rw [show 1 + (2 * (p : ℚ) ^ 2)⁻¹ =
            (2 * (p : ℚ) ^ 2 + 1) / (2 * (p : ℚ) ^ 2) by
              field_simp [hp2_pos.ne'],
            le_div_iff₀ hp2_pos]
        field_simp [hp3_pos.ne', hnext_pos.ne']
        have hquad : 0 ≤ ((p : ℚ) - 5) * ((p : ℚ) + 3) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hanti : (2 * (p : ℚ) ^ 2)⁻¹ ≤ (2 * (k : ℚ) ^ 2)⁻¹ := by
        apply inv_anti₀ hk2_pos
        have hklep : (k : ℚ) ≤ p := by exact_mod_cast hkp
        nlinarith
      rw [← Finset.mul_prod_erase T (fun q => 1 + ((q : ℚ) ^ 3)⁻¹) hp]
      exact (mul_le_mul_of_nonneg_left hrest (by positivity)).trans (hstep.trans (by linarith))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

lemma nat_mul_prod_one_add_le_of_rat_bound (E : Finset ℕ) (f : ℕ → ℕ) (A B : ℕ)
    (hpos : ∀ q ∈ E, 0 < q) (hA : 0 < A)
    (hrat : (∏ q ∈ E, (1 + ((q : ℚ) ^ f q)⁻¹)) ≤ (B : ℚ) / (A : ℚ)) :
    A * (∏ q ∈ E, (1 + q ^ f q)) ≤ B * (∏ q ∈ E, q ^ f q) := by
  have hden_pos : (0 : ℚ) < ∏ q ∈ E, (q : ℚ) ^ f q :=
    Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast hpos q hq) _
  have hA_pos : (0 : ℚ) < A := by exact_mod_cast hA
  have hquot : ∀ q ∈ E, 1 + ((q : ℚ) ^ f q)⁻¹ =
      (1 + (q : ℚ) ^ f q) / ((q : ℚ) ^ f q) := by
    intro q hq
    have hq0 : (0 : ℚ) < (q : ℚ) ^ f q := pow_pos (by exact_mod_cast hpos q hq) _
    field_simp [hq0.ne']
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib,
    div_le_div_iff₀ hden_pos hA_pos] at hrat
  have hcast : ((A * ∏ q ∈ E, (1 + q ^ f q) : ℕ) : ℚ) ≤
      ((B * ∏ q ∈ E, q ^ f q : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hcast

lemma five_le_of_prime_ne_two_three {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    5 ≤ q := by
  have hge2 := hq.two_le
  have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
  omega

lemma three_le_of_two_le_and_odd {k : ℕ} (h2 : 2 ≤ k) (ho : Odd k) : 3 ≤ k := by
  obtain ⟨m, rfl⟩ := ho
  omega

lemma odd_core_abundance_no_three (E : Finset ℕ) (f : ℕ → ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ 3 ≤ f q) :
    50 * (∏ q ∈ E, (1 + q ^ f q)) ≤ 51 * (∏ q ∈ E, q ^ f q) := by
  apply nat_mul_prod_one_add_le_of_rat_bound E f 50 51
    (fun q hq => (hE q hq).1.pos) (by decide)
  have hstep : (∏ q ∈ E, (1 + ((q : ℚ) ^ f q)⁻¹)) ≤ ∏ q ∈ E, (1 + ((q : ℚ) ^ 3)⁻¹) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
    obtain ⟨hp, _, _, hf3⟩ := hE q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hp.pos
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hp.pos
    exact add_le_add_right
      (inv_anti₀ (pow_pos hq0 3) (pow_le_pow_right₀ hq1 hf3)) 1
  have htail := odd_cube_tail E 5 (by decide) fun q hq => by
    obtain ⟨hp, h2, h3, _⟩ := hE q hq
    exact ⟨five_le_of_prime_ne_two_three hp h2 h3, hp.odd_of_ne_two h2⟩
  refine hstep.trans (htail.trans ?_)
  norm_num

lemma odd_core_abundance_with_three (E : Finset ℕ) (f : ℕ → ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2 ∧ 3 ≤ f q) (h3 : 3 ∈ E) :
    225 * (∏ q ∈ E, (1 + q ^ f q)) ≤ 238 * (∏ q ∈ E, q ^ f q) := by
  have htail : 50 * (∏ q ∈ E.erase 3, (1 + q ^ f q)) ≤
      51 * (∏ q ∈ E.erase 3, q ^ f q) := by
    apply odd_core_abundance_no_three
    intro q hq
    obtain ⟨hne3, hqE⟩ := Finset.mem_erase.mp hq
    obtain ⟨hp, h2, hf3⟩ := hE q hqE
    exact ⟨hp, h2, hne3, hf3⟩
  have hf3 : 3 ≤ f 3 := (hE 3 h3).2.2
  have hpow27 : 27 ≤ 3 ^ f 3 := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ f 3 := Nat.pow_le_pow_right (by decide) hf3
  have h3factor : 27 * (1 + 3 ^ f 3) ≤ 28 * 3 ^ f 3 := by omega
  have hmul := Nat.mul_le_mul h3factor htail
  have hp1 := Finset.mul_prod_erase E (fun q => 1 + q ^ f q) h3
  have hp2 := Finset.mul_prod_erase E (fun q => q ^ f q) h3
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  calc
    6 * (225 * (∏ q ∈ E, (1 + q ^ f q)))
      = (27 * (1 + 3 ^ f 3)) * (50 * ∏ q ∈ E.erase 3, (1 + q ^ f q)) := by
          rw [← hp1]; ring
    _ ≤ (28 * 3 ^ f 3) * (51 * ∏ q ∈ E.erase 3, q ^ f q) := hmul
    _ = 6 * (238 * (∏ q ∈ E, q ^ f q)) := by
          rw [← hp2]; ring

lemma four_dvd_one_add_three_pow_odd {k : ℕ} (hk : Odd k) :
    4 ∣ 1 + 3 ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have hmod : ∀ j : ℕ, 3 ^ (2 * j + 1) % 4 = 3 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih]
      decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod m])

lemma five_le_two_val_of_three_mem_R_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
    (h3 : 3 ∈ n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))) :
    5 ≤ n.factorization 2 := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change 4 ≤ S.card at hS4
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  obtain ⟨h3_pf, _, h3_ge2, h3_odd⟩ := Finset.mem_filter.mp h3
  have h3_not_S : 3 ∉ S := fun hs => by
    have := (Finset.mem_filter.mp hs).2.2
    omega
  have hsub : insert 3 S ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact h3_pf
    · exact (Finset.mem_filter.mp hpS).1
  have hdvd_S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp_pf, hp2, _⟩ := Finset.mem_filter.mp hp
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp_pf).odd_of_ne_two hp2).pow
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t + 1, by omega⟩
  have hdvd_3 : 4 ∣ 1 + 3 ^ n.factorization 3 := four_dvd_one_add_three_pow_odd h3_odd
  have hdvd_ins : 4 * 2 ^ S.card ∣ ∏ p ∈ insert 3 S, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_insert h3_not_S]
    exact Nat.mul_dvd_mul hdvd_3 hdvd_S
  have hdvd_all : (∏ p ∈ insert 3 S, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hdvd_2n : 2 ^ 6 ∣ 2 * n := by
    have hpow : 2 ^ 6 ∣ 4 * 2 ^ S.card := by
      rw [show (4 : ℕ) * 2 ^ S.card = 2 ^ (S.card + 2) by ring]
      exact pow_dvd_pow 2 (by omega)
    rw [← hbal]
    exact hpow.trans (hdvd_ins.trans hdvd_all)
  have hdvd_n : 2 ^ 5 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa [pow_succ'] using hdvd_2n)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp hdvd_n

/-- Uniform bound on ternary-free odd-exponent repeated cores (`3 ∉ R_odd`), carrying the
sharp `51 / 50` cube-tail abundance ceiling (`50 * σ*(c_odd) ≤ 51 * c_odd`). -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → R_odd.Nonempty → 3 ∉ R_odd → 4 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    50 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 51 * c_odd →
    c_odd ≤ B₁

/-- Uniform bound on ternary-divisible odd-exponent repeated cores (`3 ∈ R_odd`), carrying
the upgraded binary valuation `5 ≤ n.factorization 2` and `238 / 225` abundance ceiling. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    c_odd ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4.H2 := by
  intro h1 h2
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  refine ⟨max B₁ B₂, fun n hn hS4 hne ha4 hdvd hv2 => ?_⟩
  let R_odd := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  by_cases h3 : 3 ∈ R_odd
  · have ha5 : 5 ≤ n.factorization 2 := five_le_two_val_of_three_mem_R_odd hn hS4 h3
    have hab : 225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤
        238 * (∏ q ∈ R_odd, q ^ n.factorization q) :=
      odd_core_abundance_with_three R_odd n.factorization
        (fun _ hq =>
          let hm := Finset.mem_filter.mp hq
          ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2.1,
            three_le_of_two_le_and_odd hm.2.2.1 hm.2.2.2⟩) h3
    exact (hB₂ n hn hS4 h3 ha5 hdvd hv2 hab).trans (le_max_right B₁ B₂)
  · have hab : 50 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤
        51 * (∏ q ∈ R_odd, q ^ n.factorization q) :=
      odd_core_abundance_no_three R_odd n.factorization
        (fun q hq =>
          let hm := Finset.mem_filter.mp hq
          ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2.1, fun heq => h3 (heq ▸ hq),
            three_le_of_two_le_and_odd hm.2.2.1 hm.2.2.2⟩)
    exact (hB₁ n hn hS4 hne h3 ha4 hdvd hv2 hab).trans (le_max_left B₁ B₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1
