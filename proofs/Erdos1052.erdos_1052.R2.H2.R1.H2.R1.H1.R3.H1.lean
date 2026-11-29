import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3
import Mathlib

private lemma odd_prod_finset {s : Finset ℕ} (f : ℕ → ℕ) (h : ∀ x ∈ s, Odd (f x)) :
    Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma card_mul_add_three_le_two_sum (A : Finset ℕ) :
    (∀ x ∈ A, 2 ≤ x) → A.card * (A.card + 3) ≤ 2 * ∑ x ∈ A, x := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    intro h2
    by_cases hne : A.Nonempty
    · let z := A.max' hne
      have hzA : z ∈ A := Finset.max'_mem A hne
      have hz2 : 2 ≤ z := h2 z hzA
      have hsub : A ⊆ (Finset.range (z - 1)).image (fun i => i + 2) := by
        intro x hx
        have hx2 : 2 ≤ x := h2 x hx
        have hxz : x ≤ z := Finset.le_max' A x hx
        exact Finset.mem_image.mpr ⟨x - 2, Finset.mem_range.mpr (by omega), by omega⟩
      have hcard_le : A.card ≤ z - 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hcz : A.card + 1 ≤ z := by omega
      have herase_lt : A.erase z ⊂ A := Finset.erase_ssubset hzA
      have hih := ih (A.erase z) herase_lt (fun x hx => h2 x (Finset.mem_of_mem_erase hx))
      have hcard_er : (A.erase z).card + 1 = A.card := Finset.card_erase_add_one hzA
      have hsum_er : z + ∑ x ∈ A.erase z, x = ∑ x ∈ A, x := Finset.add_sum_erase A (fun x => x) hzA
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma mersenne_quad_bound (S : Finset ℕ) (B W : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hW : Odd W)
    (hdvd : (∏ p ∈ S, (1 + p)) ∣ 2 ^ B * W) :
    let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
    M.card * (M.card + 3) ≤ 2 * B := by
  classical
  intro M
  let v (t : ℕ) : ℕ := (1 + t).factorization 2
  have hpow_eq : ∀ t ∈ M, 2 ^ (v t) = 1 + t := by
    intro t ht
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [(Finset.mem_filter.mp ht).2, mul_one] at h1
    exact h1
  have hv2 : ∀ t ∈ M, 2 ≤ v t := by
    intro t ht
    obtain ⟨hpp, hp2⟩ := hS t (Finset.mem_filter.mp ht).1
    have ht3 : 3 ≤ t := by have := hpp.two_le; omega
    have heq := hpow_eq t ht
    by_contra hlt
    have h01 : v t = 0 ∨ v t = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0] at heq; omega
    · rw [h1] at heq; omega
  have hinj : Set.InjOn v M := by
    intro t1 ht1 t2 ht2 heq
    have e1 := hpow_eq t1 ht1
    have e2 := hpow_eq t2 ht2
    rw [heq] at e1
    omega
  have hA := card_mul_add_three_le_two_sum (M.image v) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hv2 t ht)
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hA
  have hdvdM : (∏ t ∈ M, (1 + t)) ∣ 2 ^ B * W :=
    (Finset.prod_dvd_prod_of_subset M S (fun t => 1 + t) (Finset.filter_subset _ _)).trans hdvd
  have hnot2W : ¬ 2 ∣ W := by
    obtain ⟨m, hm⟩ := hW
    omega
  have hrhs_fac : (2 ^ B * W).factorization 2 = B := by
    rw [Nat.factorization_mul (pow_ne_zero B (by decide)) hW.pos.ne',
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot2W, add_zero]
  have hlhs_le : (∏ t ∈ M, (1 + t)).factorization 2 ≤ (2 ^ B * W).factorization 2 :=
    (Nat.factorization_le_iff_dvd (Finset.prod_pos fun _ _ => by omega).ne'
      (Nat.mul_pos (pow_pos (by decide) B) hW.pos).ne').mpr hdvdM 2
  rw [Nat.factorization_prod_apply (fun _ _ => by omega), hrhs_fac] at hlhs_le
  change (∑ t ∈ M, v t) ≤ B at hlhs_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e a S hq hq2 _ha hS hbal
  have hS2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  have hW : Odd (q ^ e * ∏ p ∈ S, p) :=
    ((hq.odd_of_ne_two hq2).pow).mul
      (odd_prod_finset (fun p => p) fun p hp => (hS2 p hp).1.odd_of_ne_two (hS2 p hp).2)
  have hdvd : (∏ p ∈ S, (1 + p)) ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
    rw [← mul_assoc, ← hbal]
    exact dvd_mul_left _ _
  exact mersenne_quad_bound S (a + 1) (q ^ e * ∏ p ∈ S, p) hS2 hW hdvd
