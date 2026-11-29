import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R8.H2.R2.H2.R1 of step Erdos101.erdos_101.R8.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Dyadic Incidence Elimination, Parameter Collapse, and Four-Partite Concyclic Core Extraction

Reduces `Erdos101.erdos_101.R8.H2.R2.H2` (two-parameter `(ε, c)` extremal sparsity for
four-point origin-circle systems equipped with a dyadic near-regular degree bucket `W ⊆ Sstar`)
by proving unconditionally:

1. **Dyadic double-counting incidence bound (`c * |Sstar|^2 ≤ 4 * |U|`)**: every point `q ∈ W`
   has degree `deg_U(q) ≥ D`, so summing over `W ⊆ Sstar` gives
   `c * |Sstar|^2 ≤ |W| * D ≤ ∑_{q ∈ W} deg_U(q) ≤ ∑_{q ∈ Sstar} deg_U(q) = 4 * |U|`.
   Combined with `12 * |U| ≤ |Sstar| * (|Sstar| - 1)`, this unconditionally closes:
   - every `1 / 12 ≤ ε` (with `N = 1`), and
   - every `1 / 3 ≤ c` (vacuously impossible for `1 ≤ |Sstar|`, with `N = 1`).
2. **Elimination of the redundant parameter `ε` and exact 4-coloring rainbow extraction**:
   whenever `0 < c < 1 / 3` and `0 < ε < 1 / 12`, averaging over all `4 ^ |Sstar|` colorings
   `f : Sstar → Fin 4` extracts four pairwise disjoint subsets `S0, S1, S2, S3` partitioning
   `Sstar` and a rainbow subfamily `U0 ⊆ U` with `U.card ≤ 256 * U0.card` (hence
   `(c / 1024) * |Sstar|^2 ≤ U0.card`), where every `u ∈ U0` meets each `S_i` in exactly one point.

This collapses the two-parameter dyadic problem cleanly into a single-parameter four-partite core:
- `H1`: Iterative 4-partite minimum-degree origin-circle core peeling (`δ ↦ δ / 4`);
- `H2`: Single-parameter (`0 < ρ < 1 / 12`) sparsity of strictly 4-partite minimum-degree
  five-free four-point origin-circle cores `(A0, A1, A2, A3; U')`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative 4-partite minimum-degree origin-circle core peeling: from pairwise disjoint
`S0, S1, S2, S3 ⊆ ℝ² \ {0}` (`S = S0 ∪ S1 ∪ S2 ∪ S3`) and a rainbow family `U0` of exact
four-point origin-circles with `δ * |S|^2 ≤ |U0|` (`0 < δ < 1 / 12`), extract subsets
`A_i ⊆ S_i` and `U' ⊆ U0` with `|U'| ≥ (δ / 4) * |S|^2`, linear part sizes `≥ (δ / 4) * |S|`,
and every surviving vertex lying on at least `(δ / 4) * |S|` circles of `U'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 12 →
    ∀ (S0 S1 S2 S3 U0 : Finset ℝ²),
      let S := S0 ∪ S1 ∪ S2 ∪ S3
      (0 : ℝ²) ∉ S →
      Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S0 S3 →
      Disjoint S1 S2 → Disjoint S1 S3 → Disjoint S2 S3 →
      (∀ u ∈ U0, u ≠ 0 ∧
        (S0.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S1.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S2.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S3.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1) →
      δ * (S.card : ℝ) ^ 2 ≤ (U0.card : ℝ) →
      ∃ (A0 A1 A2 A3 U' : Finset ℝ²),
        A0 ⊆ S0 ∧ A1 ⊆ S1 ∧ A2 ⊆ S2 ∧ A3 ⊆ S3 ∧ U' ⊆ U0 ∧
        (∀ u ∈ U',
          (A0.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (A1.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (A2.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (A3.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1) ∧
        (δ / 4) * (S.card : ℝ) ^ 2 ≤ (U'.card : ℝ) ∧
        (δ / 4) * (S.card : ℝ) ≤ (A0.card : ℝ) ∧ (δ / 4) * (S.card : ℝ) ≤ (A1.card : ℝ) ∧
        (δ / 4) * (S.card : ℝ) ≤ (A2.card : ℝ) ∧ (δ / 4) * (S.card : ℝ) ≤ (A3.card : ℝ) ∧
        (∀ q ∈ A0, (δ / 4) * (S.card : ℝ) ≤
          ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) ∧
        (∀ q ∈ A1, (δ / 4) * (S.card : ℝ) ≤
          ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) ∧
        (∀ q ∈ A2, (δ / 4) * (S.card : ℝ) ≤
          ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) ∧
        (∀ q ∈ A3, (δ / 4) * (S.card : ℝ) ≤
          ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ))

/-- Single-parameter sparsity of strictly 4-partite minimum-degree five-free four-point
origin-circle cores for densities `0 < ρ < 1 / 12`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 12 → ∃ N : ℕ,
    ∀ (A0 A1 A2 A3 U' : Finset ℝ²),
      let S := A0 ∪ A1 ∪ A2 ∪ A3
      N ≤ S.card → (0 : ℝ²) ∉ S →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (∀ u : ℝ², u ≠ 0 →
        (S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
      (∀ u ∈ U', u ≠ 0 ∧
        (A0.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (A1.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (A2.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (A3.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1) →
      ρ * (S.card : ℝ) ≤ (A0.card : ℝ) → ρ * (S.card : ℝ) ≤ (A1.card : ℝ) →
      ρ * (S.card : ℝ) ≤ (A2.card : ℝ) → ρ * (S.card : ℝ) ≤ (A3.card : ℝ) →
      (∀ q ∈ A0, ρ * (S.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (∀ q ∈ A1, ρ * (S.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (∀ q ∈ A2, ρ * (S.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (∀ q ∈ A3, ρ * (S.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (U'.card : ℝ) < ρ * (S.card : ℝ) ^ 2

lemma bucket_mul_le_four_card {Sstar U W : Finset ℝ²} {D : ℕ}
    (hU : ∀ u ∈ U, (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4)
    (hWsub : W ⊆ Sstar)
    (hWdeg : ∀ q ∈ W, D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card) :
    W.card * D ≤ 4 * U.card := by
  have h1 : W.card * D ≤
      ∑ q ∈ W, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    calc
      W.card * D = ∑ _q ∈ W, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ W, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card :=
        Finset.sum_le_sum hWdeg
  have h2 : ∑ q ∈ W, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤
      ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card :=
    Finset.sum_le_sum_of_subset hWsub
  have h3 : ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card =
      4 * U.card := by
    have hswap :
        ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card =
        ∑ u ∈ U, (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma card_four_colorings_rainbow_lower {S F : Finset ℝ²} (hFS : F ⊆ S) (hFc : F.card = 4) :
    Fintype.card (↥S → Fin 4) ≤
      256 * (Finset.univ.filter (fun f : ↥S → Fin 4 =>
        ∀ i : Fin 4, ∃ q ∈ F, ∃ hq : q ∈ S, f ⟨q, hq⟩ = i)).card := by
  have heq : ∃ e : ↥F ≃ Fin 4, True :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, hFc, Fintype.card_fin]), trivial⟩
  obtain ⟨e, -⟩ := heq
  set G := Finset.univ.filter (fun f : ↥S → Fin 4 => ∀ q : ↥F, f ⟨q.1, hFS q.2⟩ = e q)
  have hGsub : G ⊆ Finset.univ.filter (fun f : ↥S → Fin 4 =>
      ∀ i : Fin 4, ∃ q ∈ F, ∃ hq : q ∈ S, f ⟨q, hq⟩ = i) := by
    intro f hf
    have hfx := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun i => ?_⟩
    exact ⟨(e.symm i).1, (e.symm i).2, hFS (e.symm i).2, by simpa using hfx (e.symm i)⟩
  let toRest : ↥G → (↥(S \ F) → Fin 4) := fun f x => f.1 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
  let fromRest : (↥(S \ F) → Fin 4) → ↥G := fun g =>
    ⟨fun x =>
      if hxF : x.1 ∈ F then e ⟨x.1, hxF⟩
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxF⟩⟩,
    by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
      simp [x.2]⟩
  have hbij : Function.Bijective toRest := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fromRest, ?_, ?_⟩
    · intro ⟨f, hf⟩
      have hfx := (Finset.mem_filter.mp hf).2
      apply Subtype.ext
      funext ⟨x, hx⟩
      dsimp only [fromRest, toRest]
      split_ifs with hxF
      · exact (hfx ⟨x, hxF⟩).symm
      · rfl
    · intro g
      funext ⟨x, hx⟩
      have hxnot : x ∉ F := (Finset.mem_sdiff.mp hx).2
      dsimp only [toRest, fromRest]
      simp [hxnot]
  have hcardG : G.card = 4 ^ (S \ F).card := by
    calc
      G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
      _ = Fintype.card (↥(S \ F) → Fin 4) := Fintype.card_of_bijective hbij
      _ = 4 ^ (S \ F).card := by simp
  have htotal : Fintype.card (↥S → Fin 4) = 4 ^ S.card := by simp
  have hsdiff : (S \ F).card + 4 = S.card := by
    rw [← hFc]
    exact Finset.card_sdiff_add_card_eq_card hFS
  have h256 : Fintype.card (↥S → Fin 4) = 256 * G.card := by
    rw [hcardG, htotal, ← hsdiff, pow_add]
    ring
  rw [h256]
  exact Nat.mul_le_mul_left 256 (Finset.card_le_card hGsub)

lemma exists_circle_rainbow_partition {Sstar U : Finset ℝ²}
    (hU : ∀ u ∈ U, (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) :
    ∃ S0 S1 S2 S3 : Finset ℝ²,
      S0 ∪ S1 ∪ S2 ∪ S3 = Sstar ∧
      Disjoint S0 S1 ∧ Disjoint S0 S2 ∧ Disjoint S0 S3 ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
      U.card ≤ 256 *
        (U.filter (fun u =>
          (S0.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (S1.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (S2.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
          (S3.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1)).card := by
  let fib : ℝ² → Finset ℝ² :=
    fun u => Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  let good (f : ↥Sstar → Fin 4) (u : ℝ²) : Prop :=
    ∀ i : Fin 4, ∃ q ∈ fib u, ∃ hq : q ∈ Sstar, f ⟨q, hq⟩ = i
  have hsum :
      Fintype.card (↥Sstar → Fin 4) * U.card ≤
      256 * ∑ f : ↥Sstar → Fin 4, (U.filter (fun u => good f u)).card := by
    have hswap :
        ∑ f : ↥Sstar → Fin 4, (U.filter (fun u => good f u)).card =
        ∑ u ∈ U, (Finset.univ.filter (fun f : ↥Sstar → Fin 4 => good f u)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      Fintype.card (↥Sstar → Fin 4) * U.card = ∑ _u ∈ U, Fintype.card (↥Sstar → Fin 4) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, 256 * (Finset.univ.filter (fun f : ↥Sstar → Fin 4 => good f u)).card :=
        Finset.sum_le_sum fun u hu =>
          card_four_colorings_rainbow_lower (Finset.filter_subset _ Sstar) (hU u hu)
  have hex : ∃ f : ↥Sstar → Fin 4, U.card ≤ 256 * (U.filter (fun u => good f u)).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ f : ↥Sstar → Fin 4, 256 * (U.filter (fun u => good f u)).card <
        ∑ _f : ↥Sstar → Fin 4, U.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hno f
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  let col (i : Fin 4) : Finset ℝ² := Sstar.filter (fun q => ∃ hq : q ∈ Sstar, f ⟨q, hq⟩ = i)
  have hunion : col 0 ∪ col 1 ∪ col 2 ∪ col 3 = Sstar := by
    ext q
    simp only [col, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    · intro hq
      have h4 : f ⟨q, hq⟩ = 0 ∨ f ⟨q, hq⟩ = 1 ∨ f ⟨q, hq⟩ = 2 ∨ f ⟨q, hq⟩ = 3 := by
        generalize f ⟨q, hq⟩ = x
        fin_cases x <;> decide
      rcases h4 with h | h | h | h
      · left; left; left; exact ⟨hq, hq, h⟩
      · left; left; right; exact ⟨hq, hq, h⟩
      · left; right; exact ⟨hq, hq, h⟩
      · right; exact ⟨hq, hq, h⟩
  have hdisj_col : ∀ i j : Fin 4, i ≠ j → Disjoint (col i) (col j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨_, _, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, e2⟩ := Finset.mem_filter.mp h2
    exact hij (e1.symm.trans e2)
  refine ⟨col 0, col 1, col 2, col 3, hunion,
    hdisj_col 0 1 (by decide), hdisj_col 0 2 (by decide), hdisj_col 0 3 (by decide),
    hdisj_col 1 2 (by decide), hdisj_col 1 3 (by decide), hdisj_col 2 3 (by decide), ?_⟩
  refine hf.trans (Nat.mul_le_mul_left 256 (Finset.card_le_card ?_))
  intro u hu
  obtain ⟨huU, hgood⟩ := Finset.mem_filter.mp hu
  have hfib_inter : ∀ i : Fin 4,
      (col i).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) = fib u ∩ col i := by
    intro i
    ext q
    simp only [fib, col, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hpos : ∀ i : Fin 4, 1 ≤ (fib u ∩ col i).card := by
    intro i
    obtain ⟨q, hqF, hqS, hfq⟩ := hgood i
    exact Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqF, Finset.mem_filter.mpr ⟨hqS, hqS, hfq⟩⟩⟩
  have hsum4 : (fib u ∩ col 0).card + (fib u ∩ col 1).card +
      (fib u ∩ col 2).card + (fib u ∩ col 3).card = 4 := by
    have hpart : (fib u ∩ col 0) ∪ (fib u ∩ col 1) ∪ (fib u ∩ col 2) ∪ (fib u ∩ col 3) = fib u := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        ← Finset.inter_union_distrib_left, hunion,
        Finset.inter_eq_left.mpr (Finset.filter_subset _ Sstar)]
    have hd : ∀ i j : Fin 4, i ≠ j → Disjoint (fib u ∩ col i) (fib u ∩ col j) := fun i j hij =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj_col i j hij)
    have h012 : Disjoint ((fib u ∩ col 0) ∪ (fib u ∩ col 1)) (fib u ∩ col 2) :=
      Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
    have h0123 : Disjoint ((fib u ∩ col 0) ∪ (fib u ∩ col 1) ∪ (fib u ∩ col 2)) (fib u ∩ col 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd 0 3 (by decide), hd 1 3 (by decide)⟩, hd 2 3 (by decide)⟩
    have := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
      Finset.card_union_of_disjoint (hd 0 1 (by decide)), hU u huU] at this
    exact this
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  refine Finset.mem_filter.mpr ⟨huU, ?_, ?_, ?_, ?_⟩
  · rw [hfib_inter 0]; omega
  · rw [hfib_inter 1]; omega
  · rw [hfib_inter 2]; omega
  · rw [hfib_inter 3]; omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8_H2_R2.H2 := by
  intro h1 h2 ε c hε hc
  by_cases hbigε : 1 / 12 ≤ ε
  · refine ⟨1, fun Sstar U W D hN _ _ _ hpack _ _ _ _ _ _ _ => ?_⟩
    have hpack_le : 12 * U.card ≤ Sstar.card * Sstar.card :=
      hpack.trans (Nat.mul_le_mul_left Sstar.card (Nat.sub_le Sstar.card 1))
    have hpackR : (12 : ℝ) * (U.card : ℝ) ≤ (Sstar.card : ℝ) ^ 2 := by
      have : ((12 * U.card : ℕ) : ℝ) ≤ ((Sstar.card * Sstar.card : ℕ) : ℝ) := by
        exact_mod_cast hpack_le
      push_cast at this
      nlinarith
    have hS2 : (0 : ℝ) ≤ (Sstar.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · by_cases hbigc : 1 / 3 ≤ c
    · refine ⟨1, fun Sstar U W D hN _ _ hU hpack _ hWsub _ _ _ hWD hWdeg => ?_⟩
      exfalso
      have h4U := bucket_mul_le_four_card (fun u hu => (hU u hu).2) hWsub (fun q hq => (hWdeg q hq).1)
      have h4UR : ((W.card : ℝ) * (D : ℝ)) ≤ 4 * (U.card : ℝ) := by exact_mod_cast h4U
      have hpackR : (12 : ℝ) * (U.card : ℝ) ≤ (Sstar.card : ℝ) * ((Sstar.card : ℝ) - 1) := by
        have h1le : 1 ≤ Sstar.card := hN
        have hcast : ((12 * U.card : ℕ) : ℝ) ≤ ((Sstar.card * (Sstar.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hpack
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1le] at hcast
        push_cast at hcast
        exact hcast
      have hSpos : (1 : ℝ) ≤ (Sstar.card : ℝ) := by exact_mod_cast hN
      have hS2 : (0 : ℝ) < (Sstar.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    · have hc_lt : c < 1 / 3 := not_le.mp hbigc
      set δ : ℝ := c / 1024
      have hδpos : 0 < δ := by positivity
      have hδlt : δ < 1 / 12 := by dsimp only [δ]; linarith
      set ρ : ℝ := δ / 4
      have hρpos : 0 < ρ := by positivity
      have hρlt : ρ < 1 / 12 := by dsimp only [ρ]; linarith
      obtain ⟨N2, hN2⟩ := h2 ρ hρpos hρlt
      refine ⟨max 1 (Nat.ceil ((N2 : ℝ) / (4 * ρ))),
        fun Sstar U W D hN h0 h5 hU _ _ hWsub _ _ _ hWD hWdeg => ?_⟩
      exfalso
      have h4U := bucket_mul_le_four_card (fun u hu => (hU u hu).2) hWsub (fun q hq => (hWdeg q hq).1)
      have h4UR : ((W.card : ℝ) * (D : ℝ)) ≤ 4 * (U.card : ℝ) := by exact_mod_cast h4U
      have hcU : c * (Sstar.card : ℝ) ^ 2 ≤ 4 * (U.card : ℝ) := hWD.trans h4UR
      obtain ⟨S0, S1, S2, S3, hSunion, hd01, hd02, hd03, hd12, hd13, hd23, hrb⟩ :=
        exists_circle_rainbow_partition (fun u hu => (hU u hu).2)
      set U0 := U.filter (fun u =>
        (S0.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S1.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S2.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1 ∧
        (S3.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 1)
      have hU0sub : U0 ⊆ U := Finset.filter_subset _ U
      have hU0card : δ * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ^ 2 ≤ (U0.card : ℝ) := by
        rw [hSunion]
        have hrbR : (U.card : ℝ) ≤ 256 * (U0.card : ℝ) := by exact_mod_cast hrb
        dsimp only [δ]
        linarith
      obtain ⟨A0, A1, A2, A3, U', hA0, hA1, hA2, hA3, hU'sub, hU'mem, hU'card,
          hA0c, hA1c, hA2c, hA3c, hdA0, hdA1, hdA2, hdA3⟩ :=
        h1 δ hδpos hδlt S0 S1 S2 S3 U0 (hSunion.symm ▸ h0)
          hd01 hd02 hd03 hd12 hd13 hd23
          (fun u hu => by
            obtain ⟨huU, c0, c1, c2, c3⟩ := Finset.mem_filter.mp hu
            exact ⟨(hU u huU).1, c0, c1, c2, c3⟩)
          hU0card
      rw [hSunion] at hU'card hA0c hA1c hA2c hA3c hdA0 hdA1 hdA2 hdA3
      set S' := A0 ∪ A1 ∪ A2 ∪ A3
      have hS'sub : S' ⊆ Sstar := by
        rw [← hSunion]
        exact Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union hA0 hA1) hA2) hA3
      have hS'le : (S'.card : ℝ) ≤ (Sstar.card : ℝ) := by exact_mod_cast Finset.card_le_card hS'sub
      have hAd01 : Disjoint A0 A1 := Disjoint.mono hA0 hA1 hd01
      have hAd02 : Disjoint A0 A2 := Disjoint.mono hA0 hA2 hd02
      have hAd03 : Disjoint A0 A3 := Disjoint.mono hA0 hA3 hd03
      have hAd12 : Disjoint A1 A2 := Disjoint.mono hA1 hA2 hd12
      have hAd13 : Disjoint A1 A3 := Disjoint.mono hA1 hA3 hd13
      have hAd23 : Disjoint A2 A3 := Disjoint.mono hA2 hA3 hd23
      have hS'card_eq : S'.card = A0.card + A1.card + A2.card + A3.card := by
        have h012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hAd02, hAd12⟩
        have h0123 : Disjoint (A0 ∪ A1 ∪ A2) A3 :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAd03, hAd13⟩, hAd23⟩
        dsimp only [S']
        rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
          Finset.card_union_of_disjoint hAd01]
      have hS'ge : N2 ≤ S'.card := by
        have hSge : (N2 : ℝ) / (4 * ρ) ≤ (Sstar.card : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
        have hmul : (N2 : ℝ) ≤ 4 * ρ * (Sstar.card : ℝ) := by
          have h4ρ : 0 < 4 * ρ := by positivity
          have h := (div_le_iff₀ h4ρ).mp hSge
          linarith
        have hS'R : (S'.card : ℝ) = (A0.card : ℝ) + (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := by
          exact_mod_cast hS'card_eq
        have : (N2 : ℝ) ≤ (S'.card : ℝ) := by
          dsimp only [ρ] at hmul ⊢
          linarith
        exact_mod_cast this
      have hlt := hN2 A0 A1 A2 A3 U' hS'ge (fun h => h0 (hS'sub h))
        hAd01 hAd02 hAd03 hAd12 hAd13 hAd23
        (fun u hu => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hS'sub)) (h5 u hu))
        (fun u hu => by
          obtain ⟨c0, c1, c2, c3⟩ := hU'mem u hu
          exact ⟨(hU u (hU0sub (hU'sub hu))).1, c0, c1, c2, c3⟩)
        (le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) hA0c)
        (le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) hA1c)
        (le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) hA2c)
        (le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) hA3c)
        (fun q hq => le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) (hdA0 q hq))
        (fun q hq => le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) (hdA1 q hq))
        (fun q hq => le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) (hdA2 q hq))
        (fun q hq => le_trans (mul_le_mul_of_nonneg_left hS'le hρpos.le) (hdA3 q hq))
      have hsq : (S'.card : ℝ) ^ 2 ≤ (Sstar.card : ℝ) ^ 2 := by nlinarith
      have : ρ * (S'.card : ℝ) ^ 2 ≤ (U'.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hsq hρpos.le) hU'card
      linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1
