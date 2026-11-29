import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H1
-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H1 := by
  intro D k a T hD _ha hT hbal
  dsimp only
  set M := T.filter (fun t => ordCompl[2] (1 + t) = 1)
  let e : ℕ → ℕ := fun t => (1 + t).factorization 2
  have he_pow : ∀ t ∈ M, 2 ^ e t = 1 + t := by
    intro t ht
    have hord : ordCompl[2] (1 + t) = 1 := (Finset.mem_filter.mp ht).2
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [hord, mul_one] at hmul
    exact hmul
  have he_ge2 : ∀ t ∈ M, 2 ≤ e t := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have htp := (hT t htT).1
    have ht2 := (hT t htT).2
    have ht3 : 3 ≤ t := by have := htp.two_le; omega
    have hpow := he_pow t ht
    by_contra hlt
    have hle1 : e t ≤ 1 := by omega
    have : 2 ^ e t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega
  have hinj : Set.InjOn e (M : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := he_pow t₁ (Finset.mem_coe.mp ht₁)
    have h2 := he_pow t₂ (Finset.mem_coe.mp ht₂)
    rw [heq] at h1
    omega
  have hsum_bound : ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
    intro n
    induction n with
    | zero =>
      intro E _ _
      simp
    | succ n ih =>
      intro E hcard hge2
      have hne : E.Nonempty := Finset.card_pos.mp (by omega)
      set m := E.max' hne
      have hmE : m ∈ E := Finset.max'_mem E hne
      set E' := E.erase m
      have hE'card : E'.card = n := by rw [Finset.card_erase_of_mem hmE, hcard]; rfl
      have hsub : E' ⊆ Finset.Ico 2 m := by
        intro x hx
        have hxE : x ∈ E := Finset.mem_of_mem_erase hx
        have hxne : x ≠ m := Finset.ne_of_mem_erase hx
        have hxle : x ≤ m := Finset.le_max' E x hxE
        exact Finset.mem_Ico.mpr ⟨hge2 x hxE, lt_of_le_of_ne hxle hxne⟩
      have hm_ge : n + 2 ≤ m := by
        have h1 : n ≤ (Finset.Ico 2 m).card := hE'card ▸ Finset.card_le_card hsub
        rw [Nat.card_Ico] at h1
        have hm2 : 2 ≤ m := hge2 m hmE
        omega
      have hih := ih E' hE'card (fun x hx => hge2 x (Finset.mem_of_mem_erase hx))
      have hsum_eq : ∑ x ∈ E, x = m + ∑ x ∈ E', x := (Finset.add_sum_erase E id hmE).symm
      rw [hsum_eq]
      nlinarith
  have hpow_dvd_lhs : 2 ^ (∑ t ∈ M, e t) ∣ (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) := by
    have h1 : 2 ^ (∑ t ∈ M, e t) = ∏ t ∈ M, (1 + t) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun t ht => he_pow t ht
    rw [h1]
    exact (Finset.prod_dvd_prod_of_subset M T (fun p => 1 + p) (Finset.filter_subset _ _)).trans
      (dvd_mul_left _ _)
  rw [hbal, mul_assoc] at hpow_dvd_lhs
  have hnot2 : ¬ 2 ∣ D * ∏ p ∈ T, p := by
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h2D | h2P
    · rcases hD with ⟨m, hm⟩; rcases h2D with ⟨r, hr⟩; omega
    · obtain ⟨p, hpT, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h2P
      exact (hT p hpT).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT p hpT).1).mp h2p).symm
  have hcop : Nat.Coprime (2 ^ (∑ t ∈ M, e t)) (D * ∏ p ∈ T, p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left _
  have h2dvd : 2 ^ (∑ t ∈ M, e t) ∣ 2 ^ (a + 1 - k) := hcop.dvd_of_dvd_mul_right hpow_dvd_lhs
  have hsum_le : ∑ t ∈ M, e t ≤ a + 1 - k :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2dvd
  set E := M.image e
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, e t := Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
  have hEge2 : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, htM, rfl⟩
    exact he_ge2 t htM
  have htri := hsum_bound M.card E hEcard hEge2
  rw [hEsum] at htri
  omega
