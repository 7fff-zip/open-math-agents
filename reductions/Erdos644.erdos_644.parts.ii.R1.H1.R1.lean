import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1
import Mathlib

/-! The complete uniform family on `3*k-1` points attains the elementary upper bound
at local sample size three. For larger sample sizes a bounded loss under gluing of
extremal configurations would suffice, by the subadditive limit theorem. -/
namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1
open Finset Filter Erdos644
open scoped Topology

def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ E : Finset (Finset (Fin (3*k-1))),
  (∀ e ∈ E, e.card = k) → E.card ≤ 3 → (E : Set (Finset (Fin (3*k-1)))).HasFiniteTransversal 2

def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∃ C : ℕ, ∀ a b : ℕ,
  (Hypergraph.subfamilyTransversalBound a r 2).toNat + (Hypergraph.subfamilyTransversalBound b r 2).toNat ≤
    (Hypergraph.subfamilyTransversalBound (a+b) r 2).toNat + C

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1.H1 := by
  intro h₁ h₂ r hr
  have three_exact (h : H1) {k : ℕ} (hk : 0 < k) :
      Hypergraph.subfamilyTransversalBound k 3 2 = (2*k : ℕ) := by
    classical
    apply le_antisymm (erdos_644.variants.elementary_upper_bound _ _ le_rfl)
    unfold Hypergraph.subfamilyTransversalBound
    apply le_iInf; intro b; apply le_iInf; intro hb
    let F : Set (Finset (Fin (3*k-1))) := {e | e.card = k}
    obtain ⟨S,hS,hcover⟩ := hb _ F (fun _ he => he) (fun E he hc => h k hk E (fun _ ht => he ht) hc)
    suffices 2*k ≤ b by exact_mod_cast this
    by_contra! hn
    have hsize : k ≤ Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨e,he,hek⟩ := Finset.exists_subset_card_eq hsize
    obtain ⟨v,hv,hve⟩ := hcover e (show e ∈ F from hek)
    exact (Finset.mem_compl.mp (he hve)) hv
  by_cases heq : r = 3
  · subst r
    refine ⟨2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [three_exact h₁ hk]; simp [ne_of_gt hk]
  · obtain ⟨C,hC⟩ := h₂ r (by omega)
    let f (k : ℕ) : ℕ := (Hypergraph.subfamilyTransversalBound k r 2).toNat
    let u (k : ℕ) : ℝ := (C : ℝ) - f k
    have hu : Subadditive u := by
      intro a b; dsimp [u]; have ha : (f a : ℝ) + f b ≤ f (a+b) + C := by exact_mod_cast hC a b
      linarith
    have hb : BddBelow (Set.range fun k : ℕ => u k / k) := by
      refine ⟨-2, ?_⟩; rintro _ ⟨k,rfl⟩
      by_cases hk : k = 0
      · simp [hk]
      · have h := ENat.toNat_le_toNat (erdos_644.variants.elementary_upper_bound k r hr) (ENat.natCast_lt_top (2*k)).ne
        have hf : (f k : ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show f k ≤ 2*k from by simpa only [ENat.toNat_coe] using h)
        apply (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr
        dsimp [u]; linarith [show (0:ℝ) ≤ C by positivity]
    have hz : Tendsto (fun k : ℕ => (C:ℝ)/(k:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ⟨0 - hu.lim, (hz.sub (hu.tendsto_lim hb)).congr ?_⟩
    intro k; dsimp [u,f]; ring

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1
