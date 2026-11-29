import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10
import Mathlib.Tactic

-- Reduction Erdos142.erdos_142.variants.lower.R10.H1.R1 of step Erdos142.erdos_142.variants.lower.R10.H1
-- Credit: @JustinFleenor

/-!
# Prime-Cyclic `ZMod p` Freiman Isomorphism and Logarithmic Constant Absorption for Even-Length APs

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R10.H1` (uniform logarithmic power saving
`r k N ≤ N / (log N)^(1 + ε)` across all even progression lengths `k ≥ 4`) to finite-field
`2 * m`-AP-free bounds in `ZMod p` with `m`-dependent constants `C_m`:

Unconditionally proved below:
1. `nat_eq_of_zmod_eq` and `freiman_zmod_embed`: for every `N ≥ 1`, `k ≥ 3`, modulus `p > 2 * N`,
   and `k`-AP-free subset `S ⊆ Finset.Icc 1 N`, natural reduction `ℕ → ZMod p` embeds `S`
   bijectively onto `E ⊆ ZMod p` (`E.card = S.card`) with zero wrap-around `k`-APs: any three
   consecutive modular terms satisfy `x_i + x_{i+2} ≤ 2 * N < p` and `2 * x_{i+1} ≤ 2 * N < p`,
   forcing exact integer midpoint equality `x_i + x_{i+2} = 2 * x_{i+1}` across `i = 0, ..., k - 3`
   and hence a genuine `k`-term progression in `S` (either increasing or decreasing).
2. `exists_maximizer`: realizes `r k N` as the cardinality of an explicit `k`-AP-free `S ⊆ Icc 1 N`.

This splits `R10.H1` into:
- `H1`: Bertrand prime selection `2 * N < p ≤ 4 * N + 2` for every `N ≥ 1`.
- `H2`: Asymptotic absorption of any `m`-dependent prefactor `C > 0` and linear prime inflation
  `p ≤ 4 * N + 2` by halving the logarithmic exponent saving from `1 + 2 * ε` to `1 + ε`.
- `H3`: Finite-field `ZMod p` power-saving bound `|E| ≤ C_m * p / (log p)^(1 + 2 * ε)` for subsets
  avoiding nontrivial `(2 * m)`-term progressions (`m ≥ 2`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1

open Asymptotics Erdos142 Filter Real
open scoped Classical Topology

/-- Bertrand prime window above `2 * N`: for every `N ≥ 1`, there exists a prime `p` satisfying
`2 * N < p` and `p ≤ 4 * N + 2`. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N + 2

/-- Logarithmic exponent absorption: for every constant `C > 0` and saving `ε > 0`, once `N` is
sufficiently large, every integer `p ∈ (2 * N, 4 * N + 2]` satisfies
`C * p / (log p) ^ (1 + 2 * ε) ≤ N / (log N) ^ (1 + ε)`. -/
def H2 : Prop :=
  ∀ (C ε : ℝ), 0 < C → 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ p : ℕ, 2 * N < p → p ≤ 4 * N + 2 →
      C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)

/-- Prime-cyclic `ZMod p` power-saving core for even progression lengths `2 * m` (`m ≥ 2`),
allowing an arbitrary `m`-dependent constant `C > 0` at exponent `1 + 2 * ε`. -/
def H3 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < 2 * m, a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma nat_eq_of_zmod_eq {p x y : ℕ} [NeZero p] (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv

lemma step_inc_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h01 : x 0 ≤ x 1) :
    ∀ i < k, x i = x 0 + i * (x 1 - x 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x (j + 2) = x 0 + (j + 2) * (x 1 - x 0)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 1 - x 0) = j * (x 1 - x 0) + (x 1 - x 0) := by ring
      have hmul2 : (j + 2) * (x 1 - x 0) = j * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
      omega

lemma step_dec_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h10 : x 1 ≤ x 0) :
    ∀ i < k, x 0 = x i + i * (x 0 - x 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x 0 = x (j + 2) + (j + 2) * (x 0 - x 1)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 0 - x 1) = j * (x 0 - x 1) + (x 0 - x 1) := by ring
      have hmul2 : (j + 2) * (x 0 - x 1) = j * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
      omega

/-- Exact Freiman `k`-AP preservation under `ℕ ∩ [1, N] → ZMod p` whenever `2 * N < p`. -/
theorem freiman_zmod_embed {N k p : ℕ} (hk3 : 3 ≤ k) (hp : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
    E.card = S.card ∧ ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ E := by
  haveI : NeZero p := ⟨by omega⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) S := by
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    exact nat_eq_of_zmod_eq (by omega) (by omega) hxy
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hprog⟩
  have hex : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp (hprog i hi)
      exact ⟨x, fun _ => ⟨hxS, hxe⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose x hx using hex
  have hx0 := hx 0 (by omega)
  have hx1 := hx 1 (by omega)
  have hne01 : x 0 ≠ x 1 := by
    intro heq
    have h0 : (x 0 : ZMod p) = a := by simpa using hx0.2
    have h1 : (x 1 : ZMod p) = a + d := by simpa using hx1.2
    rw [heq, h1] at h0
    exact hd (by linear_combination h0)
  have hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hik
    have hxi := hx i (by omega)
    have hxi1 := hx (i + 1) (by omega)
    have hxi2 := hx (i + 2) hik
    have hle_i : x i ≤ N := (Finset.mem_Icc.mp (hS hxi.1)).2
    have hle_i1 : x (i + 1) ≤ N := (Finset.mem_Icc.mp (hS hxi1.1)).2
    have hle_i2 : x (i + 2) ≤ N := (Finset.mem_Icc.mp (hS hxi2.1)).2
    apply nat_eq_of_zmod_eq (p := p) (by omega) (by omega)
    push_cast
    rw [hxi.2, hxi1.2, hxi2.2]
    push_cast
    ring
  rw [apFree_iff (by omega : 1 < k)] at hfree
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · have hstep := step_inc_of_midpoints hmid hlt.le
    refine hfree ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    rw [← hstep i hi]
    exact (hx i hi).1
  · have hstep := step_dec_of_midpoints hmid hgt.le
    refine hfree ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hj_rev := hstep (k - 1 - j) (by omega)
    have hadd : (k - 1 - j) * (x 0 - x 1) + j * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ k - 1)]
    have heq : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by omega
    rw [heq]
    exact (hx (k - 1 - j) (by omega)).1

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H1 := by
  intro h1 h2 h3
  obtain ⟨ε, hε, hcyclic⟩ := h3
  refine ⟨ε, hε, fun k hk4 hpar => ?_⟩
  have hm2 : 2 ≤ k / 2 := by omega
  have hkm : k = 2 * (k / 2) := by omega
  obtain ⟨C, hC, hp_ev⟩ := hcyclic (k / 2) hm2
  obtain ⟨P₀, hp_bound⟩ := eventually_atTop.mp hp_ev
  filter_upwards [h2 C ε hC hε, eventually_ge_atTop (max P₀ 1)] with N hN_abs hN_ge
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN_ge
  obtain ⟨p, hpP, hp_gt, hp_le⟩ := h1 N hN1
  obtain ⟨S, hS_sub, hS_free, hr_eq⟩ := exists_maximizer (by omega : 1 < k) N
  obtain ⟨hcard_eq, hE_free⟩ := freiman_zmod_embed (by omega : 3 ≤ k) hp_gt hS_sub hS_free
  rw [hkm] at hE_free
  have hp_ge : P₀ ≤ p := by
    have : P₀ ≤ N := (le_max_left _ _).trans hN_ge
    omega
  have hE_le := hp_bound p hp_ge hpP _ hE_free
  rw [hcard_eq, ← hr_eq] at hE_le
  exact hE_le.trans (hN_abs p hp_gt hp_le)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
