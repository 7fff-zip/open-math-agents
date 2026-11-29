import OMAStatements.S_mo_295705
import Mathlib

-- Problem mo-295705: for bipartite graphs with two sides of the same size n and at most n^2/2
-- edges, the sum over edges uv of (deg u + deg v) is at most (1 - c) * 2n * |E|, and the best
-- constant is c = 1/4.
-- Upstream: https://mathoverflow.net/questions/295705
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  Upper bound on c: on two vertices a side, take the two edges into one vertex of
-- the second side; the sum is 6 and the bound reads 6 <= 8 (1 - c).
-- c = 1/4 works: every degree is at most n, so for an edge uv
--     n (deg u + deg v) <= n^2 + deg u * deg v      (this is (n - deg u)(n - deg v) >= 0),
-- and the sum over edges of deg u * deg v is at most (sum_u deg u)(sum_v deg v) = |E|^2 <= (n^2/2)|E|.
-- Adding up: n * (sum over edges) <= n^2 |E| + (n^2/2) |E| = n * (3/4)(2n)|E|.

theorem OMA.solution : type_of% @OMA.S_mo_295705.main := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro V₁ V₂ _ _ _ _ E hcard hE
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card V₁ := ⟨_, rfl⟩
    have hn2 : Fintype.card V₂ = n := by rw [hn, hcard]
    rw [hn2, ← hn] at hE ⊢
    obtain ⟨d1, hd1⟩ : ∃ d1 : V₁ → ℕ, ∀ u, d1 u = (E.filter fun f => f.1 = u).card :=
      ⟨fun u => _, fun u => rfl⟩
    obtain ⟨d2, hd2⟩ : ∃ d2 : V₂ → ℕ, ∀ v, d2 v = (E.filter fun f => f.2 = v).card :=
      ⟨fun v => _, fun v => rfl⟩
    have hd1n : ∀ u, d1 u ≤ n := by
      intro u
      rw [hd1, ← hn2, ← Finset.card_univ]
      apply Finset.card_le_card_of_injOn Prod.snd (fun f _ => Finset.mem_univ _)
      intro f hf g hg hfg
      have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
      have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      exact Prod.ext (hf'.trans hg'.symm) hfg
    have hd2n : ∀ v, d2 v ≤ n := by
      intro v
      rw [hd2, hn, ← Finset.card_univ]
      apply Finset.card_le_card_of_injOn Prod.fst (fun f _ => Finset.mem_univ _)
      intro f hf g hg hfg
      have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
      have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      exact Prod.ext hfg (hf'.trans hg'.symm)
    have hS1 : ∑ u, d1 u = E.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl (fun u _ => hd1 u)
    have hS2 : ∑ v, d2 v = E.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl (fun v _ => hd2 v)
    have hprod : ∑ e ∈ E, d1 e.1 * d2 e.2 ≤ E.card * E.card := by
      calc ∑ e ∈ E, d1 e.1 * d2 e.2
          ≤ ∑ e ∈ (Finset.univ : Finset (V₁ × V₂)), d1 e.1 * d2 e.2 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ E)
        _ = ∑ u, ∑ v, d1 u * d2 v := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
        _ = (∑ u, d1 u) * ∑ v, d2 v := by rw [Finset.sum_mul_sum]
        _ = E.card * E.card := by rw [hS1, hS2]
    have hterm : ∀ e ∈ E,
        (n : ℝ) * (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)
          ≤ (n : ℝ) * n + ((d1 e.1 * d2 e.2 : ℕ) : ℝ) := by
      intro e _
      rw [← hd1, ← hd2]
      have h1 : (d1 e.1 : ℝ) ≤ n := by exact_mod_cast hd1n e.1
      have h2 : (d2 e.2 : ℝ) ≤ n := by exact_mod_cast hd2n e.2
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    have hsum : (n : ℝ) * ∑ e ∈ E,
        (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)
          ≤ (n : ℝ) * n * E.card + (E.card : ℝ) * E.card := by
      rw [Finset.mul_sum]
      calc ∑ e ∈ E, (n : ℝ) *
            (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)
          ≤ ∑ e ∈ E, ((n : ℝ) * n + ((d1 e.1 * d2 e.2 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * n * E.card + ((∑ e ∈ E, d1 e.1 * d2 e.2 : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]; ring
        _ ≤ (n : ℝ) * n * E.card + (E.card : ℝ) * E.card := by
            have h3 : ((∑ e ∈ E, d1 e.1 * d2 e.2 : ℕ) : ℝ) ≤ (E.card : ℝ) * E.card := by
              have h5 := (Nat.cast_le (α := ℝ)).mpr hprod
              rwa [Nat.cast_mul] at h5
            linarith
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hE0r : (E.card : ℝ) ≤ 0 := by rw [h0] at hE; simpa using hE
      have hE0 : E.card = 0 := by
        exact_mod_cast le_antisymm hE0r (Nat.cast_nonneg E.card)
      have hEe : E = ∅ := Finset.card_eq_zero.mp hE0
      rw [hEe]; simp
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
      have hEn : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
      have h4 : (E.card : ℝ) * E.card ≤ (n : ℝ) * n / 2 * E.card :=
        mul_le_mul_of_nonneg_right hE hEn
      have key : (n : ℝ) * ∑ e ∈ E,
          (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)
            ≤ (n : ℝ) * ((1 - 1 / 4) * ((n : ℝ) + n) * E.card) := by
        nlinarith [hsum, h4]
      exact le_of_mul_le_mul_left key hnpos
  · rintro c ⟨_, hc⟩
    have hE2 : (({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2))).card = 2 := by decide
    have h := hc (Fin 2) (Fin 2) ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) rfl
      (by rw [hE2]; norm_num [Fintype.card_fin])
    have hs : (∑ e ∈ ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)),
        ((({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)).filter fun f => f.1 = e.1).card +
          (({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)).filter fun f => f.2 = e.2).card)) = 6 := by
      decide
    rw [← Nat.cast_sum, hs, hE2] at h
    simp only [Fintype.card_fin] at h
    norm_num at h
    linarith
