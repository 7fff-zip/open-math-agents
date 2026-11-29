import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2
import Mathlib

namespace OMAProof66932H1
open scoped Classical

lemma two_le_inter {s t : Finset ℂ} {x y : ℂ} (hxy : x ≠ y) (hx : x ∈ s) (hx' : x ∈ t)
    (hy : y ∈ s) (hy' : y ∈ t) : 2 ≤ (s ∩ t).card := by
  have hsub : ({x, y} : Finset ℂ) ⊆ s ∩ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hx, hx'⟩
    · exact Finset.mem_inter.mpr ⟨hy, hy'⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hxy] at this

theorem main : OMA.R_Erdos101_erdos_101_R11_H2_R2.H1 := by
  intro η hη
  refine ⟨⌈2 / η⌉₊, ?_⟩
  intro Z Q hN hQ hlin hdeg
  set n := Z.card with hn
  have hx : 2 ≤ η * n := by
    have h1 : 2 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rwa [div_le_iff₀ hη, mul_comm] at h1
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith
  -- lower bound on pairs per middle point
  have hPw : ∀ w ∈ Z, 9 * ((Q.filter (fun F => w ∈ F)).card * (Q.filter (fun F => w ∈ F)).card -
      (Q.filter (fun F => w ∈ F)).card) ≤ ((Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
        F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card := by
    intro w hw
    set Qw := Q.filter (fun F => w ∈ F) with hQw
    have hsub : Qw.offDiag.biUnion (fun FF => (FF.1.erase w) ×ˢ (FF.2.erase w)) ⊆
        (Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
          F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2) := by
      intro zz hzz
      obtain ⟨FF, hFF, hzzF⟩ := Finset.mem_biUnion.mp hzz
      obtain ⟨hF1, hF2, hne⟩ := Finset.mem_offDiag.mp hFF
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzzF
      obtain ⟨hq1, hw1⟩ := Finset.mem_filter.mp hF1
      obtain ⟨hq2, hw2⟩ := Finset.mem_filter.mp hF2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hQ _ hq1).1 (Finset.mem_of_mem_erase h1), (hQ _ hq2).1 (Finset.mem_of_mem_erase h2)⟩,
        FF.1, hq1, FF.2, hq2, hne, Finset.mem_of_mem_erase h1, hw1, Finset.mem_of_mem_erase h2, hw2⟩
    have hdisj : (Qw.offDiag : Set (Finset ℂ × Finset ℂ)).PairwiseDisjoint
        (fun FF => (FF.1.erase w) ×ˢ (FF.2.erase w)) := by
      intro FF hFF GG hGG hne
      have hF := Finset.mem_offDiag.mp hFF
      have hG := Finset.mem_offDiag.mp hGG
      refine Finset.disjoint_left.mpr (fun zz hz1 hz2 => hne ?_)
      obtain ⟨a1, a2⟩ := Finset.mem_product.mp hz1
      obtain ⟨b1, b2⟩ := Finset.mem_product.mp hz2
      obtain ⟨a1n, a1m⟩ := Finset.mem_erase.mp a1
      obtain ⟨a2n, a2m⟩ := Finset.mem_erase.mp a2
      have e1 := hlin _ (Finset.mem_filter.mp hF.1).1 _ (Finset.mem_filter.mp hG.1).1
        (two_le_inter a1n a1m (Finset.mem_of_mem_erase b1) (Finset.mem_filter.mp hF.1).2
          (Finset.mem_filter.mp hG.1).2)
      have e2 := hlin _ (Finset.mem_filter.mp hF.2.1).1 _ (Finset.mem_filter.mp hG.2.1).1
        (two_le_inter a2n a2m (Finset.mem_of_mem_erase b2) (Finset.mem_filter.mp hF.2.1).2
          (Finset.mem_filter.mp hG.2.1).2)
      exact Prod.ext e1 e2
    have h9 : ∀ FF ∈ Qw.offDiag, ((FF.1.erase w) ×ˢ (FF.2.erase w)).card = 9 := by
      intro FF hFF
      have hF := Finset.mem_offDiag.mp hFF
      obtain ⟨hq1, hw1⟩ := Finset.mem_filter.mp hF.1
      obtain ⟨hq2, hw2⟩ := Finset.mem_filter.mp hF.2.1
      rw [Finset.card_product, Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hw2,
        (hQ _ hq1).2, (hQ _ hq2).2]
    calc 9 * (Qw.card * Qw.card - Qw.card) = ∑ _FF ∈ Qw.offDiag, 9 := by
          rw [Finset.sum_const, Finset.offDiag_card, smul_eq_mul, mul_comm]
      _ = ∑ FF ∈ Qw.offDiag, ((FF.1.erase w) ×ˢ (FF.2.erase w)).card :=
          (Finset.sum_congr rfl h9).symm
      _ = (Qw.offDiag.biUnion (fun FF => (FF.1.erase w) ×ˢ (FF.2.erase w))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hPwR : ∀ w ∈ Z, 9 * (η * n) * (η * n - 1) ≤ (((Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q,
      ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ) := by
    intro w hw
    have h1 := hPw w hw
    have h2 : (((9 * ((Q.filter (fun F => w ∈ F)).card * (Q.filter (fun F => w ∈ F)).card -
        (Q.filter (fun F => w ∈ F)).card)) : ℕ) : ℝ) ≤ (((Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q,
        ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self _)] at h2
    push_cast at h2
    have hd := hdeg w hw
    nlinarith
  -- double counting
  have hswap : ∑ w ∈ Z, ((Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
      F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card =
      ∑ zz ∈ Z ×ˢ Z, (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
        F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← Finset.sum_filter_add_sum_filter_not (Z ×ˢ Z) (fun zz => zz.1 = zz.2)] at hswap
  have hdiag : ∑ zz ∈ (Z ×ˢ Z).filter (fun zz => zz.1 = zz.2), (Z.filter (fun w => ∃ F1 ∈ Q,
      ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card ≤ n := by
    calc _ ≤ ∑ _zz ∈ (Z ×ˢ Z).filter (fun zz => zz.1 = zz.2), 1 := by
          apply Finset.sum_le_sum
          intro zz hzz
          have heq := (Finset.mem_filter.mp hzz).2
          rw [Finset.card_le_one]
          intro a ha b hb
          obtain ⟨F1, hF1, F2, hF2, hne, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨G1, hG1, G2, hG2, hne', h1', h2', h3', h4'⟩ := (Finset.mem_filter.mp hb).2
          have ha' : a = zz.1 := by
            by_contra hc
            exact hne (hlin F1 hF1 F2 hF2 (two_le_inter hc h2 h4 h1 (heq ▸ h3)))
          have hb' : b = zz.1 := by
            by_contra hc
            exact hne' (hlin G1 hG1 G2 hG2 (two_le_inter hc h2' h4' h1' (heq ▸ h3')))
          rw [ha', hb']
      _ = ((Z ×ˢ Z).filter (fun zz => zz.1 = zz.2)).card := by simp
      _ ≤ Z.card := by
          apply Finset.card_le_card_of_injOn (fun zz => zz.1)
          · intro zz hzz
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).1
          · intro a ha b hb hab
            have ha2 := (Finset.mem_filter.mp ha).2
            have hb2 := (Finset.mem_filter.mp hb).2
            simp only at hab
            exact Prod.ext hab (by rw [← ha2, ← hb2, hab])
  by_contra hcon
  push Not at hcon
  have hoff : (∑ zz ∈ (Z ×ˢ Z).filter (fun zz => ¬ zz.1 = zz.2), ((Z.filter (fun w => ∃ F1 ∈ Q,
      ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ)) ≤
      ∑ _zz ∈ (Z ×ˢ Z).filter (fun zz => ¬ zz.1 = zz.2), η ^ 2 * (n : ℝ) := by
    apply Finset.sum_le_sum
    intro zz hzz
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hzz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact (hcon zz.1 h1 zz.2 h2 hne).le
  rw [Finset.sum_const, nsmul_eq_mul] at hoff
  have hcardoff : (((Z ×ˢ Z).filter (fun zz => ¬ zz.1 = zz.2)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := Finset.card_le_card (Finset.filter_subset (fun zz : ℂ × ℂ => ¬ zz.1 = zz.2) (Z ×ˢ Z))
    rw [Finset.card_product] at this
    rw [sq]
    exact_mod_cast this
  have hlow : ∑ _w ∈ Z, 9 * (η * n) * (η * n - 1) ≤ ∑ w ∈ Z, (((Z ×ˢ Z).filter (fun zz =>
      ∃ F1 ∈ Q, ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ) :=
    Finset.sum_le_sum hPwR
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  have hsw : (∑ w ∈ Z, (((Z ×ˢ Z).filter (fun zz => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
      F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ)) =
      (∑ zz ∈ (Z ×ˢ Z).filter (fun zz => zz.1 = zz.2), ((Z.filter (fun w => ∃ F1 ∈ Q,
        ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ)) +
      ∑ zz ∈ (Z ×ˢ Z).filter (fun zz => ¬ zz.1 = zz.2), ((Z.filter (fun w => ∃ F1 ∈ Q,
        ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ) := by
    exact_mod_cast hswap
  have hdiagR : (∑ zz ∈ (Z ×ˢ Z).filter (fun zz => zz.1 = zz.2), ((Z.filter (fun w => ∃ F1 ∈ Q,
      ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2)).card : ℝ)) ≤ n := by
    exact_mod_cast hdiag
  have hη2 : 0 ≤ η ^ 2 * (n : ℝ) := by positivity
  have key : (n : ℝ) * (9 * (η * n) * (η * n - 1)) ≤ n + (n : ℝ) ^ 2 * (η ^ 2 * n) := by
    nlinarith
  have key2 : 9 * (η * n) * (η * n - 1) ≤ 1 + (η * n) ^ 2 := by
    have : (n : ℝ) * (9 * (η * n) * (η * n - 1)) ≤ (n : ℝ) * (1 + (η * n) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left this hnpos
  nlinarith

end OMAProof66932H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2.H1 := OMAProof66932H1.main
