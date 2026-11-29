import OMAReductions.R_Erdos288_erdos_288_R1
import Mathlib

-- READY step Erdos288.erdos_288.R1.H1 | PR 75601 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2v288

lemma sum_conv (a b : ℕ+) (f : ℕ → ℚ) :
    ∑ n ∈ (Set.Icc a b).toFinset, f (n : ℕ) = ∑ m ∈ Finset.Icc (a : ℕ) (b : ℕ), f m := by
  have h : (Set.Icc a b).toFinset = Finset.Icc a b := by ext; simp
  have hm : (Finset.Icc a b).map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Icc (a : ℕ) (b : ℕ) :=
    PNat.map_subtype_embedding_Icc a b
  rw [h, ← hm, Finset.sum_map]
  rfl

lemma key (a₁ b₁ a₂ b₂ : ℕ) (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (n : ℕ)
    (h : ∑ m ∈ Finset.Icc a₁ b₁, ((m : ℚ))⁻¹ + ∑ m ∈ Finset.Icc a₂ b₂, ((m : ℚ))⁻¹ = n) :
    ((∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)) ∣
      (∑ m ∈ Finset.Icc a₁ b₁, ((∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)) / m) +
      (∑ m ∈ Finset.Icc a₂ b₂, ((∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)) / m) := by
  set P : ℕ := (∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m) with hP
  have hd1 : ∀ m ∈ Finset.Icc a₁ b₁, m ∣ P := fun m hm =>
    (Finset.dvd_prod_of_mem (fun m : ℕ => m) hm).trans (dvd_mul_right _ _)
  have hd2 : ∀ m ∈ Finset.Icc a₂ b₂, m ∣ P := fun m hm =>
    (Finset.dvd_prod_of_mem (fun m : ℕ => m) hm).trans (dvd_mul_left _ _)
  have e1 : ∀ m ∈ Finset.Icc a₁ b₁, ((P / m : ℕ) : ℚ) = (P : ℚ) * ((m : ℚ))⁻¹ := by
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast (by omega : m ≠ 0)
    rw [Nat.cast_div (hd1 m hm) hm0, div_eq_mul_inv]
  have e2 : ∀ m ∈ Finset.Icc a₂ b₂, ((P / m : ℕ) : ℚ) = (P : ℚ) * ((m : ℚ))⁻¹ := by
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast (by omega : m ≠ 0)
    rw [Nat.cast_div (hd2 m hm) hm0, div_eq_mul_inv]
  have hN : (((∑ m ∈ Finset.Icc a₁ b₁, P / m) + (∑ m ∈ Finset.Icc a₂ b₂, P / m) : ℕ) : ℚ)
      = ((P * n : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_add, h]
  have := Nat.cast_injective hN
  rw [this]
  exact dvd_mul_right _ _

theorem main_step : OMA.R_Erdos288_erdos_288_R1.H1 := by
  rintro ⟨B, hB⟩
  have hfin : Set.Finite {p : ℕ+ × ℕ+ | p.1 ≤ B.succPNat ∧ p.2 ≤ B.succPNat} :=
    (Set.finite_Iic B.succPNat).prod (Set.finite_Iic B.succPNat)
  refine (Set.Finite.pi (t := fun _ : Fin 2 => {p : ℕ+ × ℕ+ | p.1 ≤ B.succPNat ∧ p.2 ≤ B.succPNat})
    (fun _ => hfin)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  obtain ⟨n, hn⟩ := (hI 0).2
  rw [Fin.sum_univ_two] at hn
  rw [sum_conv _ _ (fun m : ℕ => ((m : ℚ))⁻¹), sum_conv _ _ (fun m : ℕ => ((m : ℚ))⁻¹)] at hn
  have hn' : ∑ m ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((m : ℚ))⁻¹
      + ∑ m ∈ Finset.Icc ((I 1).1 : ℕ) ((I 1).2 : ℕ), ((m : ℚ))⁻¹ = ((n : ℕ) : ℚ) := by
    exact_mod_cast hn
  have ha0 : 1 ≤ ((I 0).1 : ℕ) := (I 0).1.pos
  have ha1 : 1 ≤ ((I 1).1 : ℕ) := (I 1).1.pos
  have hab0 : ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) := (PNat.coe_le_coe _ _).mpr (hI 0).1
  have hab1 : ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) := (PNat.coe_le_coe _ _).mpr (hI 1).1
  have hb : ((I 0).2 : ℕ) ≤ B ∧ ((I 1).2 : ℕ) ≤ B := by
    rcases le_total ((I 0).1 : ℕ) ((I 1).1 : ℕ) with hle | hle
    · exact hB _ _ _ _ ha0 hab0 ha1 hab1 hle (key _ _ _ _ ha0 ha1 _ hn')
    · have := hB _ _ _ _ ha1 hab1 ha0 hab0 hle
        (key _ _ _ _ ha1 ha0 _ (by rw [add_comm]; exact hn'))
      exact ⟨this.2, this.1⟩
  rw [Set.mem_pi]
  intro j _
  have hbj : ((I j).2 : ℕ) ≤ B := by
    fin_cases j
    · exact hb.1
    · exact hb.2
  have hbj' : (I j).2 ≤ B.succPNat := by
    rw [← PNat.coe_le_coe, Nat.succPNat_coe]; omega
  exact ⟨(hI j).1.trans hbj', hbj'⟩

end LB2v288

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R1.H1 :=
  LB2v288.main_step
