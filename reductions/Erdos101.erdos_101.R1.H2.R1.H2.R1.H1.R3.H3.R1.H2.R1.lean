import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1

/-!
Strengthen and split `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R1.H2`:
1. Close `d < 2` (from `2 ≤ F.totalDegree ≤ d`) and `1 / 9 < ρ` unconditionally:
   - From `InjOn (fun t => line[ℝ, t.1, t.2.1])` and collinearity with distinct `0`-coordinates,
     `T2` injects into `V1 ×ˢ V2`, `V1 ×ˢ V3`, and `V2 ×ˢ V3`, giving
     `T2.card ≤ V1.card * V2.card`, `T2.card ≤ V1.card * V3.card`, `T2.card ≤ V2.card * V3.card`.
   - Since `V1, V2, V3 ⊆ S` are pairwise disjoint and `S.card ≤ n`,
     `9 * T2.card ≤ (V1.card + V2.card + V3.card) ^ 2 ≤ n ^ 2`, which closes `1 / 9 < ρ`
     for `n ≥ 1` and yields linear lower bounds `ρ * n ≤ V1.card`, `ρ * n ≤ V2.card`,
     `ρ * n ≤ V3.card`.
2. Split `T2` into positive-slope (`H1`) and negative-slope (`H2`) triples according to the
   nonzero sign of `((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)`,
   preserving density `ρ / 2` and all pairwise product and linear vertex bounds.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma line_eq_of_mem_mem {p q r : ℝ²} (hpq : p ≠ q) (hpr : p ≠ r)
    (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    line[ℝ, p, q] = line[ℝ, p, r] := by
  have hmem : r ∈ line[ℝ, p, q] :=
    Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hpq
  have hle : line[ℝ, p, r] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact left_mem_affineSpan_pair ℝ p q
    · rw [hx]; exact hmem
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, p, r] := by
    have hmem2 : q ∈ line[ℝ, p, r] :=
      Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hpr
    rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact left_mem_affineSpan_pair ℝ p r
    · rw [hx]; exact hmem2
  exact le_antisymm hle2 hle

private lemma card_le_prod_pair {S V1 V2 V3 : Finset ℝ²} {T2 : Finset (S × S × S)}
    (hinj : (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]))
    (hprop : ∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
      (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) :
    T2.card ≤ V1.card * V2.card ∧
      T2.card ≤ V1.card * V3.card ∧
      T2.card ≤ V2.card * V3.card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t : S × S × S => ((t.1 : ℝ²), (t.2.1 : ℝ²)))
    · intro t ht
      have hp := hprop t (Finset.mem_coe.mp ht)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩)
    · intro a ha b hb h
      dsimp only at h
      have h1 : (a.1 : ℝ²) = (b.1 : ℝ²) := congrArg Prod.fst h
      have h2 : (a.2.1 : ℝ²) = (b.2.1 : ℝ²) := congrArg Prod.snd h
      exact hinj ha hb (by simp only [h1, h2])
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t : S × S × S => ((t.1 : ℝ²), (t.2.2 : ℝ²)))
    · intro t ht
      have hp := hprop t (Finset.mem_coe.mp ht)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp.1, hp.2.2.1⟩)
    · intro a ha b hb h
      dsimp only at h
      have h1 : (a.1 : ℝ²) = (b.1 : ℝ²) := congrArg Prod.fst h
      have h3 : (a.2.2 : ℝ²) = (b.2.2 : ℝ²) := congrArg Prod.snd h
      have hpa := hprop a (Finset.mem_coe.mp ha)
      have hpb := hprop b (Finset.mem_coe.mp hb)
      have hne_a12 : (a.1 : ℝ²) ≠ (a.2.1 : ℝ²) := fun heq => hpa.2.2.2.1 (congrArg (· 0) heq)
      have hne_a13 : (a.1 : ℝ²) ≠ (a.2.2 : ℝ²) := fun heq => hpa.2.2.2.2.1 (congrArg (· 0) heq)
      have hne_b12 : (b.1 : ℝ²) ≠ (b.2.1 : ℝ²) := fun heq => hpb.2.2.2.1 (congrArg (· 0) heq)
      have hne_b13 : (b.1 : ℝ²) ≠ (b.2.2 : ℝ²) := fun heq => hpb.2.2.2.2.1 (congrArg (· 0) heq)
      have hla := line_eq_of_mem_mem hne_a12 hne_a13 hpa.2.2.2.2.2.2
      have hlb := line_eq_of_mem_mem hne_b12 hne_b13 hpb.2.2.2.2.2.2
      exact hinj ha hb (by dsimp only; rw [hla, hlb, h1, h3])
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t : S × S × S => ((t.2.1 : ℝ²), (t.2.2 : ℝ²)))
    · intro t ht
      have hp := hprop t (Finset.mem_coe.mp ht)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp.2.1, hp.2.2.1⟩)
    · intro a ha b hb h
      dsimp only at h
      have h2 : (a.2.1 : ℝ²) = (b.2.1 : ℝ²) := congrArg Prod.fst h
      have h3 : (a.2.2 : ℝ²) = (b.2.2 : ℝ²) := congrArg Prod.snd h
      have hpa := hprop a (Finset.mem_coe.mp ha)
      have hpb := hprop b (Finset.mem_coe.mp hb)
      have hne_a21 : (a.2.1 : ℝ²) ≠ (a.1 : ℝ²) := fun heq => hpa.2.2.2.1 (congrArg (· 0) heq).symm
      have hne_a23 : (a.2.1 : ℝ²) ≠ (a.2.2 : ℝ²) := fun heq => hpa.2.2.2.2.2.1 (congrArg (· 0) heq)
      have hne_b21 : (b.2.1 : ℝ²) ≠ (b.1 : ℝ²) := fun heq => hpb.2.2.2.1 (congrArg (· 0) heq).symm
      have hne_b23 : (b.2.1 : ℝ²) ≠ (b.2.2 : ℝ²) := fun heq => hpb.2.2.2.2.2.1 (congrArg (· 0) heq)
      have hcola : Collinear ℝ ({(a.2.1 : ℝ²), (a.1 : ℝ²), (a.2.2 : ℝ²)} : Set ℝ²) := by
        convert hpa.2.2.2.2.2.2 using 1; ext x; simp [or_comm, or_left_comm]
      have hcolb : Collinear ℝ ({(b.2.1 : ℝ²), (b.1 : ℝ²), (b.2.2 : ℝ²)} : Set ℝ²) := by
        convert hpb.2.2.2.2.2.2 using 1; ext x; simp [or_comm, or_left_comm]
      have hla : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (a.2.1 : ℝ²), (a.2.2 : ℝ²)] := by
        rw [Set.pair_comm]; exact line_eq_of_mem_mem hne_a21 hne_a23 hcola
      have hlb : line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] = line[ℝ, (b.2.1 : ℝ²), (b.2.2 : ℝ²)] := by
        rw [Set.pair_comm]; exact line_eq_of_mem_mem hne_b21 hne_b23 hcolb
      exact hinj ha hb (by dsimp only; rw [hla, hlb, h2, h3])

private def Goal (F G H : MvPolynomial (Fin 2) ℝ) : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
    let C := fun h => ContinuousOn h I
    C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
    (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
    (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
    (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
      ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
        ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
           (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
           (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
    (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
      Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

def H1 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → 18 * ρ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
      V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (n : ℝ) ≤ (V1.card : ℝ) → ρ * (n : ℝ) ≤ (V2.card : ℝ) → ρ * (n : ℝ) ≤ (V3.card : ℝ) →
      ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
          (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          T2.card ≤ V1.card * V2.card → T2.card ≤ V1.card * V3.card → T2.card ≤ V2.card * V3.card →
          (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
            ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
            0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
          Goal F G H

def H2 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → 18 * ρ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
      V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (n : ℝ) ≤ (V1.card : ℝ) → ρ * (n : ℝ) ≤ (V2.card : ℝ) → ρ * (n : ℝ) ≤ (V3.card : ℝ) →
      ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
          (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          T2.card ≤ V1.card * V2.card → T2.card ≤ V1.card * V3.card → T2.card ≤ V2.card * V3.card →
          (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
            ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
            ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
          Goal F G H

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1.H2
  intro ev g d ρ hρ
  by_cases hd2 : d < 2
  · refine ⟨1, fun n _ S V1 V2 V3 _ _ _ _ _ _ _ F _ _ _ _ _ hF2 _ _ hFd _ _ _ _ _ _ _ => ?_⟩
    omega
  push Not at hd2
  by_cases hρ9 : 1 < 9 * ρ
  · refine ⟨1, fun n hn S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 F G H _ _ _ _ _ _ _ _ _ T2 hT hinj _ hprop => ?_⟩
    have hpair := card_le_prod_pair hinj (fun t ht => by
      have hp := hprop t ht
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    have hsum : V1.card + V2.card + V3.card ≤ n := by
      have hdisj123 : Disjoint (V1 ∪ V2) V3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      have hsub : V1 ∪ V2 ∪ V3 ⊆ S := Finset.union_subset (Finset.union_subset hV1 hV2) hV3
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hd12] at hcard
      omega
    have h9 : 9 * T2.card ≤ n ^ 2 := by
      have h1 : 3 * T2.card ≤ V1.card * V2.card + V1.card * V3.card + V2.card * V3.card := by omega
      have h2 : 3 * (V1.card * V2.card + V1.card * V3.card + V2.card * V3.card) ≤
          (V1.card + V2.card + V3.card) ^ 2 := by
        zify; nlinarith [sq_nonneg ((V1.card : ℤ) - V2.card),
          sq_nonneg ((V1.card : ℤ) - V3.card), sq_nonneg ((V2.card : ℤ) - V3.card)]
      nlinarith
    have h9r : (9 : ℝ) * (T2.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h9
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  push Not at hρ9
  obtain ⟨N1, hN1⟩ := h1 d hd2 (ρ / 2) (by linarith) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 d hd2 (ρ / 2) (by linarith) (by linarith)
  refine ⟨max 1 (max N1 N2), ?_⟩
  intro n hn S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T2 hT hinj _ hprop
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hpair := card_le_prod_pair hinj (fun t ht => by
    have hp := hprop t ht
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hV1_le : V1.card ≤ n := (Finset.card_le_card hV1).trans hSn
  have hV2_le : V2.card ≤ n := (Finset.card_le_card hV2).trans hSn
  have hV3_le : V3.card ≤ n := (Finset.card_le_card hV3).trans hSn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hV1_ge : (ρ / 2) * (n : ℝ) ≤ (V1.card : ℝ) := by
    have h1 : (T2.card : ℝ) ≤ (V1.card : ℝ) * (V2.card : ℝ) := by exact_mod_cast hpair.1
    have h2 : (V2.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV2_le
    nlinarith
  have hV2_ge : (ρ / 2) * (n : ℝ) ≤ (V2.card : ℝ) := by
    have h1 : (T2.card : ℝ) ≤ (V1.card : ℝ) * (V2.card : ℝ) := by exact_mod_cast hpair.1
    have h2 : (V1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV1_le
    nlinarith
  have hV3_ge : (ρ / 2) * (n : ℝ) ≤ (V3.card : ℝ) := by
    have h1 : (T2.card : ℝ) ≤ (V1.card : ℝ) * (V3.card : ℝ) := by exact_mod_cast hpair.2.1
    have h2 : (V1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV1_le
    nlinarith
  let Tpos := T2.filter fun t =>
    0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)
  let Tneg := T2.filter fun t =>
    ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0
  have hcov : T2.card ≤ Tpos.card + Tneg.card := by
    have hsub : T2 ⊆ Tpos ∪ Tneg := by
      intro t ht
      have hp := hprop t ht
      have h0 : (t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp.2.2.2.2.2.2.1.symm
      have h1 : (t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1 ≠ 0 := sub_ne_zero.mpr hp.2.2.2.2.2.2.2.2.2.1.symm
      have hmul : ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) ≠ 0 :=
        mul_ne_zero h1 h0
      simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
      rcases lt_or_gt_of_ne hmul with hlt | hgt
      · exact Or.inr ⟨ht, hlt⟩
      · exact Or.inl ⟨ht, hgt⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Tpos Tneg)
  have hcov_r : (T2.card : ℝ) ≤ (Tpos.card : ℝ) + (Tneg.card : ℝ) := by exact_mod_cast hcov
  by_cases hpos_big : (ρ / 2) * (n : ℝ) ^ 2 ≤ (Tpos.card : ℝ)
  · have hsub_pos : Tpos ⊆ T2 := Finset.filter_subset _ T2
    have hcard_pos : Tpos.card ≤ T2.card := Finset.card_le_card hsub_pos
    exact hN1 n hnN1 S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 hV1_ge hV2_ge hV3_ge
      F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd Tpos hpos_big
      (hinj.mono (Finset.coe_subset.mpr hsub_pos))
      (hcard_pos.trans hpair.1) (hcard_pos.trans hpair.2.1) (hcard_pos.trans hpair.2.2)
      (fun t ht => by
        have htm := Finset.mem_filter.mp ht
        have hp := hprop t htm.1
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
          htm.2, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  · have hneg_big : (ρ / 2) * (n : ℝ) ^ 2 ≤ (Tneg.card : ℝ) := by linarith
    have hsub_neg : Tneg ⊆ T2 := Finset.filter_subset _ T2
    have hcard_neg : Tneg.card ≤ T2.card := Finset.card_le_card hsub_neg
    exact hN2 n hnN2 S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 hV1_ge hV2_ge hV3_ge
      F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd Tneg hneg_big
      (hinj.mono (Finset.coe_subset.mpr hsub_neg))
      (hcard_neg.trans hpair.1) (hcard_neg.trans hpair.2.1) (hcard_neg.trans hpair.2.2)
      (fun t ht => by
        have htm := Finset.mem_filter.mp ht
        have hp := hprop t htm.1
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
          htm.2, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R1
