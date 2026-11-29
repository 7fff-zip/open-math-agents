import OMAStatements.S_oeis_a290815
import Mathlib

-- Reduction oeis-a290815.R1 of OEIS A290815 (Ordowski totative harmonic sum conjecture)
-- Credit: @YevhenDiachenko0
-- Proves all cases e <= 3 (and m <= 2) via the exact pairing identity
--   2 * H 1 m + m * H 2 m = m ^ 3 * sum_{k in T_<} 1 / (k ^ 2 * (m - k) ^ 2),
-- where T_< = {k in [1, m] | Coprime k m and 2 * k < m}.
-- Splits the remaining range e >= 4 into H1 (e = 4) and H2 (e >= 5).

namespace OMA.R_oeis_a290815_R1

open OMA.S_oeis_a290815

lemma coprime_sub_of_coprime {m k : ℕ} (hk : k ≤ m) (hcop : Nat.Coprime k m) :
    Nat.Coprime (m - k) m := by
  exact (Nat.coprime_self_sub_left hk).mpr hcop

lemma mem_T_lt_m {m k : ℕ} (hm : 3 ≤ m)
    (hk : k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)) :
    1 ≤ k ∧ k < m ∧ Nat.Coprime k m := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  rcases hk with ⟨⟨hk1, hkm⟩, hcop⟩
  have hne : k ≠ m := by
    intro h
    subst h
    rw [Nat.coprime_self] at hcop
    omega
  exact ⟨hk1, lt_of_le_of_ne hkm hne, hcop⟩

lemma two_mul_ne_of_coprime {m k : ℕ} (hm : 3 ≤ m) (hcop : Nat.Coprime k m) :
    2 * k ≠ m := by
  intro h
  have hdvd : k ∣ m := ⟨2, by omega⟩
  have hk1 : k = 1 := by
    have := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  omega

lemma sum_split_pair {m : ℕ} (hm : 3 ≤ m) (f : ℕ → ℚ) :
    ∑ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), f k =
      ∑ k ∈ ((Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)).filter (fun k => 2 * k < m),
        (f k + f (m - k)) := by
  set T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set Tlt := T.filter (fun k => 2 * k < m)
  set Tgt := T.filter (fun k => ¬ 2 * k < m)
  have hdisj : Disjoint Tlt Tgt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  have hunion : Tlt ∪ Tgt = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Tlt, Tgt]
    tauto
  have hbij : ∑ k ∈ Tgt, f k = ∑ k ∈ Tlt, f (m - k) := by
    refine (Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      rcases hk with ⟨hkT, hk2⟩
      rcases mem_T_lt_m hm hkT with ⟨hk1, hkm, hcop⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime (le_of_lt hkm) hcop⟩
      · omega
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      rcases mem_T_lt_m hm ha.1 with ⟨_, ham, _⟩
      rcases mem_T_lt_m hm hb.1 with ⟨_, hbm, _⟩
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb
      rcases hb with ⟨hbT, hb2⟩
      rcases mem_T_lt_m hm hbT with ⟨hb1, hbm, hcop⟩
      have hne : 2 * b ≠ m := two_mul_ne_of_coprime hm hcop
      refine ⟨m - b, ?_, by omega⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime (le_of_lt hbm) hcop⟩
    · intro a _
      rfl
  rw [← hunion, Finset.sum_union hdisj, hbij, Finset.sum_add_distrib]

lemma pairing_identity {m : ℕ} (hm : 3 ≤ m) :
    2 * H 1 m + (m : ℚ) * H 2 m =
      (m : ℚ) ^ 3 *
        ∑ k ∈ ((Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)).filter (fun k => 2 * k < m),
          (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) := by
  set T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set Tlt := T.filter (fun k => 2 * k < m)
  have h1 : H 1 m = ∑ k ∈ Tlt, (1 / (k : ℚ) + 1 / ((m - k : ℕ) : ℚ)) := by
    unfold H
    have hs := sum_split_pair hm (fun k => (1 : ℚ) / (k : ℚ) ^ 1)
    simpa only [pow_one] using hs
  have h2 : H 2 m = ∑ k ∈ Tlt, (1 / (k : ℚ) ^ 2 + 1 / ((m - k : ℕ) : ℚ) ^ 2) := by
    unfold H
    exact sum_split_pair hm (fun k => (1 : ℚ) / (k : ℚ) ^ 2)
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_filter] at hk
  rcases mem_T_lt_m hm hk.1 with ⟨hk1, hkm, _⟩
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := Nat.cast_sub (le_of_lt hkm)
  rw [hsub] at hmk0 ⊢
  field_simp [hk0, hmk0]
  ring

lemma rat_den_dvd_of_mul_int {q : ℚ} {D : ℕ} {z : ℤ} (h : (D : ℚ) * q = (z : ℚ)) :
    q.den ∣ D := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (D : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    rw [hq] at h
    field_simp [hd0] at h
    linarith
  have hz : (D : ℤ) * q.num = z * (q.den : ℤ) := by
    exact_mod_cast hmul
  have hdvd : (q.den : ℤ) ∣ (D : ℤ) * q.num := ⟨z, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have h1 : Nat.Coprime q.num.natAbs q.den := q.reduced
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_natCast] using h1.symm
  have hdvdD : (q.den : ℤ) ∣ (D : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
  exact Int.ofNat_dvd.mp hdvdD

lemma prod_T_coprime (m : ℕ) :
    Nat.Coprime (∏ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), k) m := by
  refine Nat.Coprime.prod_left ?_
  intro k hk
  exact (Finset.mem_filter.mp hk).2

lemma den_H1_coprime (m : ℕ) : Nat.Coprime (H 1 m).den m := by
  set T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set P := ∏ k ∈ T, k
  have hmul : (P : ℚ) * H 1 m = (((∑ k ∈ T, P / k : ℕ) : ℤ) : ℚ) := by
    unfold H
    rw [Finset.mul_sum, Int.cast_natCast, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_dvd : k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pow_one, Nat.cast_div hk_dvd hk0]
    ring
  have hdvd : (H 1 m).den ∣ P := rat_den_dvd_of_mul_int hmul
  exact (prod_T_coprime m).coprime_dvd_left hdvd

lemma den_H2_coprime (m : ℕ) : Nat.Coprime (H 2 m).den m := by
  set T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set P := ∏ k ∈ T, k
  have hmul : ((P ^ 2 : ℕ) : ℚ) * H 2 m = (((∑ k ∈ T, (P / k) ^ 2 : ℕ) : ℤ) : ℚ) := by
    unfold H
    rw [Finset.mul_sum, Int.cast_natCast, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_dvd : k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_div hk_dvd hk0]
    field_simp [hk0]
  have hdvd : (H 2 m).den ∣ P ^ 2 := rat_den_dvd_of_mul_int hmul
  exact ((prod_T_coprime m).pow_left 2).coprime_dvd_left hdvd

lemma solve_le_three {m e : ℕ} (hm : 3 ≤ m) (he1 : 1 ≤ e) (he3 : e ≤ 3)
    (hdvd : (m : ℤ) ^ e ∣ (H 1 m).num) :
    (m : ℤ) ^ (e - 1) ∣ (H 2 m).num := by
  by_cases heq1 : e = 1
  · subst heq1
    simp
  set T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set Tlt := T.filter (fun k => 2 * k < m)
  set P := ∏ k ∈ T, k
  set B : ℕ := ∑ k ∈ Tlt, (P / k) ^ 2 * (P / (m - k)) ^ 2
  have hB : ((P ^ 4 : ℕ) : ℚ) *
      ∑ k ∈ Tlt, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) = (B : ℚ) := by
    rw [Finset.mul_sum]
    simp only [B]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
    rcases mem_T_lt_m hm hkT with ⟨hk1, hkm, hcop⟩
    have hmkT : m - k ∈ T := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime (le_of_lt hkm) hcop⟩
    have hk_dvd : k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hkT
    have hmk_dvd : m - k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hmkT
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div hk_dvd hk0, Nat.cast_div hmk_dvd hmk0]
    field_simp [hk0, hmk0]
  have hid := pairing_identity hm
  have hq : ((P ^ 4 : ℕ) : ℚ) * (2 * H 1 m + (m : ℚ) * H 2 m) = (m : ℚ) ^ 3 * (B : ℚ) := by
    rw [hid]
    calc
      ((P ^ 4 : ℕ) : ℚ) * ((m : ℚ) ^ 3 * ∑ k ∈ Tlt, 1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2))
          = (m : ℚ) ^ 3 * (((P ^ 4 : ℕ) : ℚ) * ∑ k ∈ Tlt, 1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) := by
            ring
      _ = (m : ℚ) ^ 3 * (B : ℚ) := by rw [hB]
  set d1 : ℕ := (H 1 m).den
  set d2 : ℕ := (H 2 m).den
  have hd10 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 1 m).den_nz
  have hd20 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 2 m).den_nz
  have hH1 : H 1 m = ((H 1 m).num : ℚ) / (d1 : ℚ) := (Rat.num_div_den (H 1 m)).symm
  have hH2 : H 2 m = ((H 2 m).num : ℚ) / (d2 : ℚ) := (Rat.num_div_den (H 2 m)).symm
  have hq_clear :
      2 * ((H 1 m).num : ℚ) * (d2 : ℚ) * ((P ^ 4 : ℕ) : ℚ) +
        (m : ℚ) * ((H 2 m).num : ℚ) * (d1 : ℚ) * ((P ^ 4 : ℕ) : ℚ) =
      (m : ℚ) ^ 3 * (B : ℚ) * (d1 : ℚ) * (d2 : ℚ) := by
    rw [hH1, hH2] at hq
    field_simp [hd10, hd20] at hq
    linarith
  have hz :
      2 * (H 1 m).num * (d2 : ℤ) * ((P ^ 4 : ℕ) : ℤ) +
        (m : ℤ) * (H 2 m).num * (d1 : ℤ) * ((P ^ 4 : ℕ) : ℤ) =
      (m : ℤ) ^ 3 * (B : ℤ) * (d1 : ℤ) * (d2 : ℤ) := by
    exact_mod_cast hq_clear
  have hme_dvd_rhs : (m : ℤ) ^ e ∣ (m : ℤ) ^ 3 * (B : ℤ) * (d1 : ℤ) * (d2 : ℤ) := by
    have hpow : (m : ℤ) ^ e ∣ (m : ℤ) ^ 3 := pow_dvd_pow (m : ℤ) he3
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _) _
  have hme_dvd_lhs1 : (m : ℤ) ^ e ∣ 2 * (H 1 m).num * (d2 : ℤ) * ((P ^ 4 : ℕ) : ℤ) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _) _
  have hme_dvd_lhs2 : (m : ℤ) ^ e ∣ (m : ℤ) * (H 2 m).num * (d1 : ℤ) * ((P ^ 4 : ℕ) : ℤ) := by
    have hdiff : (m : ℤ) * (H 2 m).num * (d1 : ℤ) * ((P ^ 4 : ℕ) : ℤ) =
        (m : ℤ) ^ 3 * (B : ℤ) * (d1 : ℤ) * (d2 : ℤ) -
          2 * (H 1 m).num * (d2 : ℤ) * ((P ^ 4 : ℕ) : ℤ) := by linarith
    rw [hdiff]
    exact dvd_sub hme_dvd_rhs hme_dvd_lhs1
  have he_eq : e = (e - 1) + 1 := by omega
  have hme1_dvd : (m : ℤ) ^ (e - 1) ∣ (H 2 m).num * ((d1 * P ^ 4 : ℕ) : ℤ) := by
    have hm0 : (m : ℤ) ≠ 0 := by omega
    rw [he_eq, pow_succ] at hme_dvd_lhs2
    rcases hme_dvd_lhs2 with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hm0
    push_cast at hc ⊢
    linarith
  have hcop_nat : Nat.Coprime (m ^ (e - 1)) (d1 * P ^ 4) := by
    have h1 : Nat.Coprime m d1 := (den_H1_coprime m).symm
    have h2 : Nat.Coprime m (P ^ 4) := ((prod_T_coprime m).pow_left 4).symm
    exact (h1.mul_right h2).pow_left (e - 1)
  have hcop_int : IsCoprime ((m : ℤ) ^ (e - 1)) ((d1 * P ^ 4 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, ← Int.natCast_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop_nat
  exact hcop_int.dvd_of_dvd_mul_right hme1_dvd

lemma m_eq_two {e : ℕ} (he : 1 ≤ e) (hdvd : (2 : ℤ) ^ e ∣ (H 1 2).num) :
    (2 : ℤ) ^ (e - 1) ∣ (H 2 2).num := by
  have hH12 : H 1 2 = 1 := by
    unfold H
    have hfilt : (Finset.Icc 1 2).filter (fun k => Nat.Coprime k 2) = {1} := by decide
    rw [hfilt]
    norm_num
  rw [hH12] at hdvd
  have h2dvd : (2 : ℤ) ∣ (1 : ℤ) := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
  omega

/-- The quartic case `e = 4` of Ordowski's conjecture for `m ≥ 3`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num →
    (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 2 m).num

/-- The higher-exponent case `e ≥ 5` of Ordowski's conjecture for `m ≥ 3`. -/
def H2 : Prop :=
  ∀ m e : ℕ, 3 ≤ m → 5 ≤ e → (m : ℤ) ^ e ∣ (OMA.S_oeis_a290815.H 1 m).num →
    (m : ℤ) ^ (e - 1) ∣ (OMA.S_oeis_a290815.H 2 m).num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290815.main := by
  intro h1 h2 m e hm he hdvd
  by_cases hm1 : m = 1
  · subst hm1
    simp
  by_cases hm2 : m = 2
  · subst hm2
    exact m_eq_two he hdvd
  have hm3 : 3 ≤ m := by omega
  by_cases he3 : e ≤ 3
  · exact solve_le_three hm3 he he3 hdvd
  by_cases he4 : e = 4
  · subst he4
    exact h1 m hm3 hdvd
  have he5 : 5 ≤ e := by omega
  exact h2 m e hm3 he5 hdvd

end OMA.R_oeis_a290815_R1
