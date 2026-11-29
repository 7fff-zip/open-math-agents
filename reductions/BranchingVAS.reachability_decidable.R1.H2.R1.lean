import OMAReductions.R_BranchingVAS_reachability_decidable_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
Reduction of `BranchingVAS.reachability_decidable.R1.H2` (completeness of separating
semilinear inductive invariants for Branching Vector Addition Systems, Bizière–Leroux–Sutre,
`arXiv:2607.09558`, 2026).

Author: @Narden91.

We decompose `OMA.R_BranchingVAS_reachability_decidable_R1.H2` into two independent pillars:
- `H1` (Bizière–Leroux–Sutre 2026, backward BVAS invariant separation): every unreachable
  nonnegative configuration `t` of a BVAS `b` is separated from the axioms by a backward-closed
  semilinear set `T` (`t ∈ T`, disjoint from valid axioms, and whenever a unary or binary rule
  output lies in `T`, at least one nonnegative input lies in `T`);
- `H2` (Ginsburg–Spanier 1966 / Presburger quantifier elimination, pure arithmetic with zero
  mention of BVAS): the complement in `ℕ^d` of any single linear set `(b₀, P)` is definable by
  a quantifier-free Presburger formula in DNF (a finite union of polyhedral congruence cells
  given by integer linear inequalities `∑ a_i v_i ≤ c` and congruences `m ∣ ∑ a_i v_i - c`).

Inside `main`, we prove completely unconditionally from scratch:
1. Dickson's Lemma (`dickson`) on `Fin N → ℕ` by induction on `N`;
2. Gordan's Lemma / Hilbert Basis Theorem (`gordan_hilbert_basis`) for every subtractive
   additive submonoid of `Fin N → ℕ`;
3. Homogenization + `z = 1` slicing (`homog_slice_semilinear`) converting any homogeneous
   linear kernel slice into an explicit `List (List ℕ × List (List ℕ))`;
4. Slack/quotient conversion (`cell_to_semilinear` and `dnf_to_semilinear`) compiling every
   quantifier-free Presburger DNF into an explicit semilinear set;
5. Distributive DNF intersection (`dnf_inter_list`) intersecting all single-linear-set
   complements from `H2` into a single DNF for `ℕ^d \ mem T`, together with the unconditional
   resolution of all `¬ (0 ≤ t)` targets via the explicit semilinear encoding of `ℕ^d` and
   forward–backward BVAS inductive invariant duality.
-/

namespace OMA.R_BranchingVAS_reachability_decidable_R1_H2_R1

open BranchingVAS
open scoped BigOperators

/-- Completeness of backward semilinear inductive invariants for BVAS
(Bizière–Leroux–Sutre 2026, `arXiv:2607.09558`): for every dimension `d`, BVAS `b : Bvas d`,
and unreachable nonnegative target `t : Fin d → ℤ`, there exists a semilinear set `T`
containing `t`, excluding all valid axioms of `b`, and closed backward under every unary and
binary rule of `b`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (b : Bvas d) (t : Fin d → ℤ), 0 ≤ t → ¬ b.Reachable t →
    ∃ T : List (List ℕ × List (List ℕ)),
      let mem : (Fin d → ℤ) → Prop := fun v =>
        ∃ bp ∈ T, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)
      mem t ∧
      (∀ v ∈ b.1, 0 ≤ v → ¬ mem v) ∧
      (∀ v r, 0 ≤ v → r ∈ b.unaryRules → mem (v + r) → mem v) ∧
      (∀ v₁ v₂ r, 0 ≤ v₁ → 0 ≤ v₂ → r ∈ b.binaryRules → mem (v₁ + v₂ + r) → mem v₁ ∨ mem v₂)

/-- Ginsburg–Spanier (1966) / Presburger quantifier elimination for a single linear set:
the complement in `ℕ^d` of any single linear set `(b₀, P)` is a finite union of polyhedral
congruence cells (each specified by linear inequalities `∑ a_i v_i ≤ c` and linear congruences
`m ∣ ∑ a_i v_i - c` with `0 < m`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (b₀ : List ℕ) (P : List (List ℕ)),
    ∃ D : List (List (List ℤ × ℤ) × List (List ℤ × ℤ × ℕ)),
      ∀ v : Fin d → ℤ,
        (0 ≤ v ∧ ¬ ∃ c : Fin P.length → ℕ,
          ∀ i : Fin d, v i = (b₀.getD i.1 0 : ℤ) +
            ∑ j : Fin P.length, (c j : ℤ) * (((P[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (0 ≤ v ∧ ∃ cell ∈ D,
          (∀ ic ∈ cell.1, (∑ i : Fin d, ic.1.getD i.1 0 * v i) ≤ ic.2) ∧
          (∀ cc ∈ cell.2, 0 < cc.2.2 ∧
            (cc.2.2 : ℤ) ∣ (∑ i : Fin d, cc.1.getD i.1 0 * v i) - cc.2.1))

/-- Dickson's Lemma on `Fin N → ℕ`: every predicate `P` admits a finite dominating subset
`B : Finset (Fin N → ℕ)` of witnesses satisfying `P`. -/
lemma dickson : ∀ (N : ℕ) (P : (Fin N → ℕ) → Prop),
    ∃ B : Finset (Fin N → ℕ), (∀ b ∈ B, P b) ∧ ∀ w, P w → ∃ b ∈ B, ∀ j, b j ≤ w j := by
  classical
  intro N
  induction N with
  | zero =>
    intro P
    by_cases h : P (fun i => i.elim0)
    · refine ⟨{fun i => i.elim0}, ?_, ?_⟩
      · intro b hb
        rw [Finset.mem_singleton.mp hb]
        exact h
      · intro w _
        refine ⟨fun i => i.elim0, Finset.mem_singleton_self _, fun j => j.elim0⟩
    · refine ⟨∅, by simp, ?_⟩
      intro w hw
      have hw0 : w = (fun i => i.elim0) := funext fun j => j.elim0
      exact False.elim (h (hw0 ▸ hw))
  | succ N ih =>
    intro P
    let Q : (Fin N → ℕ) → Prop := fun u => ∃ x : ℕ, P (Fin.cons x u)
    obtain ⟨B0, hB0_mem, hB0_dom⟩ := ih Q
    let xOf : (Fin N → ℕ) → ℕ := fun u =>
      if h : Q u then Classical.choose h else 0
    have hxOf : ∀ u ∈ B0, P (Fin.cons (xOf u) u) := by
      intro u hu
      have hq : Q u := hB0_mem u hu
      simp only [xOf, dif_pos hq]
      exact Classical.choose_spec hq
    let M : ℕ := B0.sup xOf
    let Bhi : Finset (Fin (N + 1) → ℕ) := B0.image (fun u => Fin.cons (xOf u) u)
    have hlow : ∀ k : ℕ, ∃ Bk : Finset (Fin N → ℕ),
        (∀ u ∈ Bk, P (Fin.cons k u)) ∧
        ∀ u, P (Fin.cons k u) → ∃ u0 ∈ Bk, ∀ j, u0 j ≤ u j :=
      fun k => ih (fun u => P (Fin.cons k u))
    choose Bslice hBslice_mem hBslice_dom using hlow
    let Blo : Finset (Fin (N + 1) → ℕ) :=
      (Finset.range M).biUnion fun k => (Bslice k).image (fun u => Fin.cons k u)
    refine ⟨Bhi ∪ Blo, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
        exact hxOf u hu
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
        exact hBslice_mem k u hu
    · intro w hw
      have hw_eq : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      by_cases hM : M ≤ w 0
      · have hq : Q (Fin.tail w) := ⟨w 0, hw_eq.symm ▸ hw⟩
        obtain ⟨u0, hu0, hle⟩ := hB0_dom (Fin.tail w) hq
        refine ⟨Fin.cons (xOf u0) u0,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u0, hu0, rfl⟩), ?_⟩
        intro j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]
          exact le_trans (Finset.le_sup (f := xOf) hu0) hM
        · intro i
          simpa only [Fin.cons_succ, Fin.tail] using hle i
      · have hlt : w 0 < M := Nat.lt_of_not_ge hM
        obtain ⟨u0, hu0, hle⟩ := hBslice_dom (w 0) (Fin.tail w) (hw_eq.symm ▸ hw)
        refine ⟨Fin.cons (w 0) u0,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w 0, Finset.mem_range.mpr hlt, Finset.mem_image.mpr ⟨u0, hu0, rfl⟩⟩), ?_⟩
        intro j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, le_refl]
        · intro i
          simpa only [Fin.cons_succ, Fin.tail] using hle i

/-- Gordan's Lemma / Hilbert Basis Theorem: every subtractive additive submonoid `M` of
`Fin N → ℕ` admits a finite generating list `G : List (Fin N → ℕ)` of nonzero elements of `M`
such that every `w` with `M w` is an `ℕ`-linear combination of `G`. -/
lemma gordan_hilbert_basis {N : ℕ} (M : (Fin N → ℕ) → Prop)
    (hsub : ∀ w₁ w₂, M w₁ → M w₂ → (∀ j, w₁ j ≤ w₂ j) → M (fun j => w₂ j - w₁ j)) :
    ∃ G : List (Fin N → ℕ), (∀ g ∈ G, M g) ∧
      ∀ w, M w → ∃ a : Fin G.length → ℕ, ∀ idx : Fin N,
        w idx = ∑ t : Fin G.length, a t * G[t] idx := by
  classical
  obtain ⟨B, hB_mem, hB_dom⟩ := dickson N (fun w => M w ∧ w ≠ 0)
  let G : List (Fin N → ℕ) := B.toList
  have hG_mem : ∀ g ∈ G, M g := fun g hg => (hB_mem g (Finset.mem_toList.mp hg)).1
  refine ⟨G, hG_mem, ?_⟩
  have hgen : ∀ s : ℕ, ∀ w : Fin N → ℕ, (∑ j : Fin N, w j) = s → M w →
      ∃ a : Fin G.length → ℕ, ∀ idx : Fin N,
        w idx = ∑ t : Fin G.length, a t * G[t] idx := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro w hsum hMw
      by_cases hw0 : w = 0
      · subst hw0
        exact ⟨fun _ => 0, fun idx => by simp⟩
      · obtain ⟨b, hbB, hbw⟩ := hB_dom w ⟨hMw, hw0⟩
        have hbG : b ∈ G := Finset.mem_toList.mpr hbB
        obtain ⟨t0, ht0⟩ := List.mem_iff_get.mp hbG
        have hb_ne : b ≠ 0 := (hB_mem b hbB).2
        have hb_pos : 0 < ∑ j : Fin N, b j := by
          by_contra h0
          have hz : ∑ j : Fin N, b j = 0 := by omega
          have hall : ∀ j : Fin N, b j = 0 := fun j =>
            (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_univ j)
          exact hb_ne (funext hall)
        let w' : Fin N → ℕ := fun j => w j - b j
        have hw'_M : M w' := hsub b w (hB_mem b hbB).1 hMw hbw
        have hsum_add : (∑ j : Fin N, w' j) + (∑ j : Fin N, b j) = ∑ j : Fin N, w j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hbw j)
        have hsum_lt : (∑ j : Fin N, w' j) < s := by omega
        obtain ⟨a', ha'⟩ := ih (∑ j : Fin N, w' j) hsum_lt w' rfl hw'_M
        refine ⟨fun t => a' t + if t = t0 then 1 else 0, fun idx => ?_⟩
        have hsplit : ∑ t : Fin G.length, (a' t + if t = t0 then 1 else 0) * G[t] idx =
            (∑ t : Fin G.length, a' t * G[t] idx) +
            ∑ t : Fin G.length, (if t = t0 then 1 else 0) * G[t] idx := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => add_mul _ _ _
        rw [hsplit, ← ha' idx]
        have hsingle : (∑ t : Fin G.length, (if t = t0 then 1 else 0) * G[t] idx) = b idx := by
          have h1 : ∀ t : Fin G.length, (if t = t0 then 1 else 0) * G[t] idx =
              if t = t0 then G[t] idx else 0 := by
            intro t; split_ifs <;> simp
          simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact congrFun ht0 idx
        rw [hsingle]
        exact (Nat.sub_add_cancel (hbw idx)).symm
  intro w hMw
  exact hgen (∑ j : Fin N, w j) w rfl hMw

/-- Closure of an additive submonoid under finite `ℕ`-linear combinations. -/
lemma monoid_sum_smul {N : ℕ} (M : (Fin N → ℕ) → Prop) (h0 : M 0)
    (hadd : ∀ w₁ w₂, M w₁ → M w₂ → M (fun j => w₁ j + w₂ j))
    {m : ℕ} (G : Fin m → (Fin N → ℕ)) (hG : ∀ t, M (G t)) (a : Fin m → ℕ) :
    M (fun idx => ∑ t : Fin m, a t * G t idx) := by
  have hsmul : ∀ (k : ℕ) (g : Fin N → ℕ), M g → M (fun idx => k * g idx) := by
    intro k g hg
    induction k with
    | zero =>
      simp only [zero_mul]
      exact h0
    | succ k ih =>
      have heq : (fun idx => (k + 1) * g idx) = (fun idx => k * g idx + g idx) := by
        funext idx; ring
      rw [heq]
      exact hadd _ _ ih hg
  have hfin : ∀ (s : Finset (Fin m)), M (fun idx => ∑ t ∈ s, a t * G t idx) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact h0
    | @insert t s ht ih =>
      have heq : (fun idx => ∑ x ∈ insert t s, a x * G x idx) =
          (fun idx => a t * G t idx + ∑ x ∈ s, a x * G x idx) := by
        funext idx; exact Finset.sum_insert ht
      rw [heq]
      exact hadd _ _ (hsmul (a t) (G t) (hG t)) ih
  exact hfin Finset.univ

/-- If a sum of natural numbers equals `1`, then there is a unique index with term `1`
and every other index has term `0`. -/
lemma sum_eq_one_unique {m : ℕ} (f : Fin m → ℕ) (hf : ∑ t : Fin m, f t = 1) :
    ∃ t0 : Fin m, f t0 = 1 ∧ ∀ t : Fin m, t ≠ t0 → f t = 0 := by
  classical
  have hex : ∃ t0 : Fin m, f t0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ t : Fin m, f t = 0 := Finset.sum_eq_zero fun t _ => hall t
    omega
  obtain ⟨t0, ht0⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ t0)
  have hle : f t0 ≤ 1 := by omega
  have h1 : f t0 = 1 := by omega
  have hrest : ∑ t ∈ Finset.univ.erase t0, f t = 0 := by omega
  refine ⟨t0, h1, fun t ht => ?_⟩
  exact (Finset.sum_eq_zero_iff.mp hrest) t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)

/-- Homogenization + `z = 1` slicing theorem: for any subtractive additive submonoid `M` of
`Fin N → ℕ` with `d < N`, the projection onto the first `d` coordinates of the slice
`{w | M w ∧ w ⟨d, hd⟩ = 1}` is an explicit semilinear set `List (List ℕ × List (List ℕ))`. -/
lemma homog_slice_semilinear {d N : ℕ} (hd : d < N) (M : (Fin N → ℕ) → Prop)
    (h0 : M 0)
    (hadd : ∀ w₁ w₂, M w₁ → M w₂ → M (fun j => w₁ j + w₂ j))
    (hsub : ∀ w₁ w₂, M w₁ → M w₂ → (∀ j, w₁ j ≤ w₂ j) → M (fun j => w₂ j - w₁ j)) :
    ∃ S : List (List ℕ × List (List ℕ)),
      ∀ v : Fin d → ℤ,
        (∃ bp ∈ S, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (∃ w : Fin N → ℕ, M w ∧ w ⟨d, hd⟩ = 1 ∧
          ∀ i : Fin d, v i = (w ⟨i.1, lt_trans i.2 hd⟩ : ℤ)) := by
  classical
  obtain ⟨G, hG_mem, hG_gen⟩ := gordan_hilbert_basis M hsub
  let zIdx : Fin N := ⟨d, hd⟩
  let G1 : List (Fin N → ℕ) := G.filter (fun g => decide (g zIdx = 1))
  let G0 : List (Fin N → ℕ) := G.filter (fun g => decide (g zIdx = 0))
  let proj : (Fin N → ℕ) → List ℕ := fun g =>
    List.ofFn (fun i : Fin d => g ⟨i.1, lt_trans i.2 hd⟩)
  have hproj_getD : ∀ (g : Fin N → ℕ) (i : Fin d),
      (proj g).getD i.1 0 = g ⟨i.1, lt_trans i.2 hd⟩ := by
    intro g i
    simp [proj, List.getD_eq_getElem?_getD, i.2]
  let S : List (List ℕ × List (List ℕ)) := G1.map (fun b => (proj b, G0.map proj))
  refine ⟨S, fun v => ?_⟩
  constructor
  · rintro ⟨bp, hbpS, c, hv⟩
    obtain ⟨b, hbG1, rfl⟩ := List.mem_map.mp hbpS
    have hbG : b ∈ G := (List.mem_filter.mp hbG1).1
    have hbz : b zIdx = 1 := of_decide_eq_true (List.mem_filter.mp hbG1).2
    have hG0_mem : ∀ j : Fin G0.length, M (G0[j]) := fun j =>
      hG_mem _ (List.mem_filter.mp (List.getElem_mem j.2)).1
    have hG0_z : ∀ j : Fin G0.length, G0[j] zIdx = 0 := fun j =>
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.2)).2
    let c' : Fin G0.length → ℕ := fun j => c ⟨j.1, by simp [j.2]⟩
    let w : Fin N → ℕ := fun idx => b idx + ∑ j : Fin G0.length, c' j * G0[j] idx
    refine ⟨w, ?_, ?_, ?_⟩
    · exact hadd b _ (hG_mem b hbG) (monoid_sum_smul M h0 hadd (fun j => G0[j]) hG0_mem c')
    · change b zIdx + ∑ j : Fin G0.length, c' j * G0[j] zIdx = 1
      simp only [hbz, hG0_z, mul_zero, Finset.sum_const_zero, add_zero]
    · intro i
      rw [hv i, hproj_getD b i]
      simp only [w, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      congr 1
      refine Finset.sum_bij (fun (j : Fin (G0.map proj).length) _ => ⟨j.1, by simpa using j.2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        exact ⟨⟨j.1, by simp [j.2]⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        simp only [c', Fin.getElem_fin, List.getElem_map]
        rw [hproj_getD]
  · rintro ⟨w, hMw, hwz, hv⟩
    obtain ⟨a, ha⟩ := hG_gen w hMw
    have hsum1 : ∑ t : Fin G.length, a t * G[t] zIdx = 1 := by
      rw [← ha zIdx, hwz]
    obtain ⟨t0, ht0_one, ht0_zero⟩ := sum_eq_one_unique (fun t => a t * G[t] zIdx) hsum1
    have ha_t0 : a t0 = 1 := Nat.eq_one_of_mul_eq_one_right ht0_one
    have hG_t0_z : G[t0] zIdx = 1 := Nat.eq_one_of_mul_eq_one_left ht0_one
    have hG_t0_mem : G[t0] ∈ G1 :=
      List.mem_filter.mpr ⟨List.getElem_mem t0.2, decide_eq_true hG_t0_z⟩
    have hrest_in_G0 : ∀ t : Fin G.length, t ≠ t0 → a t ≠ 0 → G[t] ∈ G0 := by
      intro t ht hat
      have hz0 : a t * G[t] zIdx = 0 := ht0_zero t ht
      have hGz : G[t] zIdx = 0 := (Nat.mul_eq_zero.mp hz0).resolve_left hat
      exact List.mem_filter.mpr ⟨List.getElem_mem t.2, decide_eq_true hGz⟩
    let pickIdx : Fin G.length → Option (Fin G0.length) := fun t =>
      if h : t ≠ t0 ∧ a t ≠ 0 then
        some (Classical.choose (List.mem_iff_get.mp (hrest_in_G0 t h.1 h.2)))
      else none
    have hpick_eq : ∀ (t : Fin G.length) (j : Fin G0.length),
        pickIdx t = some j → G0[j] = G[t] := by
      intro t j hp
      simp only [pickIdx] at hp
      split_ifs at hp with h
      · have hj := Option.some.inj hp
        rw [← hj]
        exact Classical.choose_spec (List.mem_iff_get.mp (hrest_in_G0 t h.1 h.2))
    let c0 : Fin G0.length → ℕ := fun j =>
      ∑ t ∈ Finset.univ.filter (fun t => pickIdx t = some j), a t
    have hcomb : ∀ idx : Fin N,
        w idx = G[t0] idx + ∑ j : Fin G0.length, c0 j * G0[j] idx := by
      intro idx
      rw [ha idx, ← Finset.add_sum_erase Finset.univ (fun t => a t * G[t] idx) (Finset.mem_univ t0),
        ha_t0, one_mul]
      congr 1
      have hsum_j : ∑ j : Fin G0.length, c0 j * G0[j] idx =
          ∑ j : Fin G0.length, ∑ t ∈ Finset.univ.filter (fun t => pickIdx t = some j),
            a t * G[t] idx := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hpick_eq t j (Finset.mem_filter.mp ht).2]
      rw [hsum_j]
      let active : Finset (Fin G.length) := (Finset.univ.erase t0).filter (fun t => a t ≠ 0)
      have hstep1 : (∑ t ∈ Finset.univ.erase t0, a t * G[t] idx) =
          ∑ t ∈ active, a t * G[t] idx := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
        have ha0 : a t = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
        simp [ha0]
      rw [hstep1]
      have hfiber : ∑ t ∈ active, a t * G[t] idx =
          ∑ j : Fin G0.length, ∑ t ∈ active.filter (fun t => pickIdx t = some j),
            a t * G[t] idx := by
        have hmap : ∀ t ∈ active, ∃ j : Fin G0.length, pickIdx t = some j := by
          intro t ht
          have hne : t ≠ t0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
          have hat : a t ≠ 0 := (Finset.mem_filter.mp ht).2
          exact ⟨Classical.choose (List.mem_iff_get.mp (hrest_in_G0 t hne hat)), by
            simp [pickIdx, hne, hat]⟩
        have hinner : ∀ t ∈ active,
            (∑ j ∈ Finset.univ.filter (fun j => pickIdx t = some j), a t * G[t] idx) =
              a t * G[t] idx := by
          intro t ht
          obtain ⟨j0, hj0⟩ := hmap t ht
          have hf_eq : Finset.univ.filter (fun j : Fin G0.length => pickIdx t = some j) = {j0} := by
            ext j
            simp [hj0, eq_comm]
          rw [hf_eq, Finset.sum_singleton]
        calc
          ∑ t ∈ active, a t * G[t] idx =
              ∑ t ∈ active, ∑ j ∈ Finset.univ.filter (fun j => pickIdx t = some j),
                a t * G[t] idx := Finset.sum_congr rfl fun t ht => (hinner t ht).symm
          _ = ∑ t ∈ active, ∑ j : Fin G0.length,
                if pickIdx t = some j then a t * G[t] idx else 0 := by
            refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_filter]
          _ = ∑ j : Fin G0.length, ∑ t ∈ active,
                if pickIdx t = some j then a t * G[t] idx else 0 := Finset.sum_comm
          _ = ∑ j : Fin G0.length, ∑ t ∈ active.filter (fun t => pickIdx t = some j),
                a t * G[t] idx := by
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
      rw [hfiber]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [active, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hp
        have hcond : t ≠ t0 ∧ a t ≠ 0 := by
          by_contra hnot
          simp [pickIdx, hnot] at hp
        exact ⟨hcond, hp⟩
    refine ⟨(proj G[t0], G0.map proj), List.mem_map.mpr ⟨G[t0], hG_t0_mem, rfl⟩,
      fun j => c0 ⟨j.1, by simpa using j.2⟩, fun i => ?_⟩
    rw [hv i, hcomb ⟨i.1, lt_trans i.2 hd⟩, hproj_getD G[t0] i]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    congr 1
    refine Finset.sum_bij (fun (j : Fin G0.length) _ => ⟨j.1, by simp [j.2]⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.1, by simpa using j.2⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      simp only [Fin.getElem_fin, List.getElem_map]
      rw [hproj_getD]

/-- Every polyhedral congruence cell in `ℕ^d` is an explicit semilinear set. -/
lemma cell_to_semilinear (d : ℕ) (ineqs : List (List ℤ × ℤ)) (congs : List (List ℤ × ℤ × ℕ)) :
    ∃ S : List (List ℕ × List (List ℕ)),
      ∀ v : Fin d → ℤ,
        (∃ bp ∈ S, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (0 ≤ v ∧
          (∀ ic ∈ ineqs, (∑ i : Fin d, ic.1.getD i.1 0 * v i) ≤ ic.2) ∧
          (∀ cc ∈ congs, 0 < cc.2.2 ∧
            (cc.2.2 : ℤ) ∣ (∑ i : Fin d, cc.1.getD i.1 0 * v i) - cc.2.1)) := by
  classical
  by_cases hpos : ∀ cc ∈ congs, 0 < cc.2.2
  · let p := ineqs.length
    let q := congs.length
    let N := d + 1 + p + q + q
    have hd : d < N := by omega
    let M : (Fin N → ℕ) → Prop := fun w =>
      (∀ r : Fin p,
        (∑ i : Fin d, ineqs[r].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ)) +
        (w ⟨d + 1 + r.1, by omega⟩ : ℤ) -
        ineqs[r].2 * (w ⟨d, hd⟩ : ℤ) = 0) ∧
      (∀ k : Fin q,
        (∑ i : Fin d, congs[k].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ)) -
        congs[k].2.1 * (w ⟨d, hd⟩ : ℤ) -
        (congs[k].2.2 : ℤ) * (w ⟨d + 1 + p + k.1, by omega⟩ : ℤ) +
        (congs[k].2.2 : ℤ) * (w ⟨d + 1 + p + q + k.1, by omega⟩ : ℤ) = 0)
    have h0 : M 0 := by
      constructor <;> intro _ <;> simp
    have hadd : ∀ w₁ w₂, M w₁ → M w₂ → M (fun j => w₁ j + w₂ j) := by
      intro w₁ w₂ h1 h2
      constructor
      · intro r
        have e1 := h1.1 r
        have e2 := h2.1 r
        simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
        linarith
      · intro k
        have e1 := h1.2 k
        have e2 := h2.2 k
        simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
        linarith
    have hsub : ∀ w₁ w₂, M w₁ → M w₂ → (∀ j, w₁ j ≤ w₂ j) → M (fun j => w₂ j - w₁ j) := by
      intro w₁ w₂ h1 h2 hle
      constructor
      · intro r
        have e1 := h1.1 r
        have e2 := h2.1 r
        have hsum : (∑ i : Fin d, ineqs[r].1.getD i.1 0 * ((w₂ ⟨i.1, by omega⟩ - w₁ ⟨i.1, by omega⟩ : ℕ) : ℤ)) =
            (∑ i : Fin d, ineqs[r].1.getD i.1 0 * (w₂ ⟨i.1, by omega⟩ : ℤ)) -
            (∑ i : Fin d, ineqs[r].1.getD i.1 0 * (w₁ ⟨i.1, by omega⟩ : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.cast_sub (hle _), mul_sub]
        rw [hsum, Nat.cast_sub (hle _), Nat.cast_sub (hle _)]
        linarith
      · intro k
        have e1 := h1.2 k
        have e2 := h2.2 k
        have hsum : (∑ i : Fin d, congs[k].1.getD i.1 0 * ((w₂ ⟨i.1, by omega⟩ - w₁ ⟨i.1, by omega⟩ : ℕ) : ℤ)) =
            (∑ i : Fin d, congs[k].1.getD i.1 0 * (w₂ ⟨i.1, by omega⟩ : ℤ)) -
            (∑ i : Fin d, congs[k].1.getD i.1 0 * (w₁ ⟨i.1, by omega⟩ : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.cast_sub (hle _), mul_sub]
        rw [hsum, Nat.cast_sub (hle _), Nat.cast_sub (hle _), Nat.cast_sub (hle _)]
        linarith
    obtain ⟨S, hS⟩ := homog_slice_semilinear hd M h0 hadd hsub
    refine ⟨S, fun v => (hS v).trans ?_⟩
    constructor
    · rintro ⟨w, hMw, hwz, hv⟩
      refine ⟨fun i => by rw [hv i]; exact Int.natCast_nonneg _, ?_, ?_⟩
      · intro ic hic
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hic
        have er := hMw.1 r
        rw [hwz, Nat.cast_one, mul_one] at er
        have hsum_eq : (∑ i : Fin d, ic.1.getD i.1 0 * v i) =
            ∑ i : Fin d, ineqs[r].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv i, ← hr]; rfl
        have hs0 : (0 : ℤ) ≤ (w ⟨d + 1 + r.1, by omega⟩ : ℤ) := Int.natCast_nonneg _
        have hic2 : ic.2 = ineqs[r].2 := by rw [← hr]; rfl
        rw [hsum_eq, hic2]
        linarith
      · intro cc hcc
        refine ⟨hpos cc hcc, ?_⟩
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hcc
        have ek := hMw.2 k
        rw [hwz, Nat.cast_one, mul_one] at ek
        have hsum_eq : (∑ i : Fin d, cc.1.getD i.1 0 * v i) =
            ∑ i : Fin d, congs[k].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv i, ← hk]; rfl
        have hcc1 : cc.2.1 = congs[k].2.1 := by rw [← hk]; rfl
        have hcc2 : cc.2.2 = congs[k].2.2 := by rw [← hk]; rfl
        rw [hsum_eq, hcc1, hcc2]
        refine ⟨(w ⟨d + 1 + p + k.1, by omega⟩ : ℤ) - (w ⟨d + 1 + p + q + k.1, by omega⟩ : ℤ), ?_⟩
        linarith
    · rintro ⟨hv0, hineq, hcong⟩
      have hqex : ∀ k : Fin q, ∃ qz : ℤ,
          (∑ i : Fin d, congs[k].1.getD i.1 0 * v i) - congs[k].2.1 = (congs[k].2.2 : ℤ) * qz :=
        fun k => (hcong congs[k] (List.getElem_mem k.2)).2
      choose qz hqz using hqex
      let w : Fin N → ℕ := fun idx =>
        if h1 : idx.1 < d then (v ⟨idx.1, h1⟩).toNat
        else if h2 : idx.1 = d then 1
        else if h3 : idx.1 < d + 1 + p then
          ((ineqs[idx.1 - (d + 1)]'(by omega)).2 -
            ∑ i : Fin d, (ineqs[idx.1 - (d + 1)]'(by omega)).1.getD i.1 0 * v i).toNat
        else if h4 : idx.1 < d + 1 + p + q then
          (qz ⟨idx.1 - (d + 1 + p), by omega⟩).toNat
        else
          (-(qz ⟨idx.1 - (d + 1 + p + q), by omega⟩)).toNat
      have hw_v : ∀ i : Fin d, (w ⟨i.1, lt_trans i.2 hd⟩ : ℤ) = v i := by
        intro i
        simp only [w, dif_pos i.2]
        exact Int.toNat_of_nonneg (hv0 i)
      have hw_z : w ⟨d, hd⟩ = 1 := by
        simp [w]
      refine ⟨w, ⟨?_, ?_⟩, hw_z, fun i => (hw_v i).symm⟩
      · intro r
        have hslack : (w ⟨d + 1 + r.1, by omega⟩ : ℤ) =
            ineqs[r].2 - ∑ i : Fin d, ineqs[r].1.getD i.1 0 * v i := by
          have h1 : ¬ d + 1 + r.1 < d := by omega
          have h2 : ¬ d + 1 + r.1 = d := by omega
          have h3 : d + 1 + r.1 < d + 1 + p := by omega
          have hidx : d + 1 + r.1 - (d + 1) = r.1 := by omega
          simp only [w, dif_neg h1, dif_neg h2, dif_pos h3, hidx]
          have hle := hineq ineqs[r] (List.getElem_mem r.2)
          have hnn : (0 : ℤ) ≤ ineqs[r].2 - ∑ i : Fin d, ineqs[r].1.getD i.1 0 * v i := by
            linarith
          exact Int.toNat_of_nonneg hnn
        have hsum : (∑ i : Fin d, ineqs[r].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ)) =
            ∑ i : Fin d, ineqs[r].1.getD i.1 0 * v i :=
          Finset.sum_congr rfl fun i _ => by rw [hw_v i]
        rw [hsum, hslack, hw_z]
        simp
      · intro k
        have hqp : (w ⟨d + 1 + p + k.1, by omega⟩ : ℤ) = (qz k).toNat := by
          have h1 : ¬ d + 1 + p + k.1 < d := by omega
          have h2 : ¬ d + 1 + p + k.1 = d := by omega
          have h3 : ¬ d + 1 + p + k.1 < d + 1 + p := by omega
          have h4 : d + 1 + p + k.1 < d + 1 + p + q := by omega
          have hidx : (⟨d + 1 + p + k.1 - (d + 1 + p), by omega⟩ : Fin q) = k :=
            Fin.ext (by dsimp; omega)
          simp only [w, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4, hidx]
        have hqm : (w ⟨d + 1 + p + q + k.1, by omega⟩ : ℤ) = (-qz k).toNat := by
          have h1 : ¬ d + 1 + p + q + k.1 < d := by omega
          have h2 : ¬ d + 1 + p + q + k.1 = d := by omega
          have h3 : ¬ d + 1 + p + q + k.1 < d + 1 + p := by omega
          have h4 : ¬ d + 1 + p + q + k.1 < d + 1 + p + q := by omega
          have hidx : (⟨d + 1 + p + q + k.1 - (d + 1 + p + q), by omega⟩ : Fin q) = k :=
            Fin.ext (by dsimp; omega)
          simp only [w, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, hidx]
        have hqdiff : ((qz k).toNat : ℤ) - ((-qz k).toNat : ℤ) = qz k := by
          omega
        have hsum : (∑ i : Fin d, congs[k].1.getD i.1 0 * (w ⟨i.1, by omega⟩ : ℤ)) =
            ∑ i : Fin d, congs[k].1.getD i.1 0 * v i :=
          Finset.sum_congr rfl fun i _ => by rw [hw_v i]
        have heq := hqz k
        rw [hsum, hw_z, hqp, hqm, Nat.cast_one, mul_one]
        linear_combination heq - (congs[k].2.2 : ℤ) * hqdiff
  · refine ⟨[], fun v => ?_⟩
    constructor
    · rintro ⟨_, hmem, _⟩; simp at hmem
    · rintro ⟨_, _, hcong⟩
      exact False.elim (hpos fun cc hcc => (hcong cc hcc).1)

/-- Every quantifier-free Presburger DNF (finite list of polyhedral congruence cells)
compiles into an explicit semilinear set `List (List ℕ × List (List ℕ))`. -/
lemma dnf_to_semilinear (d : ℕ) (D : List (List (List ℤ × ℤ) × List (List ℤ × ℤ × ℕ))) :
    ∃ S : List (List ℕ × List (List ℕ)),
      ∀ v : Fin d → ℤ,
        (∃ bp ∈ S, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (0 ≤ v ∧ ∃ cell ∈ D,
          (∀ ic ∈ cell.1, (∑ i : Fin d, ic.1.getD i.1 0 * v i) ≤ ic.2) ∧
          (∀ cc ∈ cell.2, 0 < cc.2.2 ∧
            (cc.2.2 : ℤ) ∣ (∑ i : Fin d, cc.1.getD i.1 0 * v i) - cc.2.1)) := by
  induction D with
  | nil =>
    refine ⟨[], fun v => ?_⟩
    simp
  | cons cell rest ih =>
    obtain ⟨S1, hS1⟩ := cell_to_semilinear d cell.1 cell.2
    obtain ⟨S2, hS2⟩ := ih
    refine ⟨S1 ++ S2, fun v => ?_⟩
    constructor
    · rintro ⟨bp, hbp, c, hv⟩
      rcases List.mem_append.mp hbp with hbp1 | hbp2
      · obtain ⟨hv0, hi, hc⟩ := (hS1 v).mp ⟨bp, hbp1, c, hv⟩
        exact ⟨hv0, cell, List.mem_cons_self .., hi, hc⟩
      · obtain ⟨hv0, cell', hmem', hi, hc⟩ := (hS2 v).mp ⟨bp, hbp2, c, hv⟩
        exact ⟨hv0, cell', List.mem_cons_of_mem _ hmem', hi, hc⟩
    · rintro ⟨hv0, cell', hmem', hi, hc⟩
      rcases List.mem_cons.mp hmem' with rfl | hrest
      · obtain ⟨bp, hbp, c, hv⟩ := (hS1 v).mpr ⟨hv0, hi, hc⟩
        exact ⟨bp, List.mem_append_left _ hbp, c, hv⟩
      · obtain ⟨bp, hbp, c, hv⟩ := (hS2 v).mpr ⟨hv0, cell', hrest, hi, hc⟩
        exact ⟨bp, List.mem_append_right _ hbp, c, hv⟩

/-- Distributive intersection of a finite list of quantifier-free Presburger DNFs:
the intersection of the complements of every linear set in `T` is a single DNF. -/
lemma compl_to_dnf (h2 : H2) (d : ℕ) (T : List (List ℕ × List (List ℕ))) :
    ∃ D : List (List (List ℤ × ℤ) × List (List ℤ × ℤ × ℕ)),
      ∀ v : Fin d → ℤ,
        (0 ≤ v ∧ ¬ ∃ bp ∈ T, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (0 ≤ v ∧ ∃ cell ∈ D,
          (∀ ic ∈ cell.1, (∑ i : Fin d, ic.1.getD i.1 0 * v i) ≤ ic.2) ∧
          (∀ cc ∈ cell.2, 0 < cc.2.2 ∧
            (cc.2.2 : ℤ) ∣ (∑ i : Fin d, cc.1.getD i.1 0 * v i) - cc.2.1)) := by
  induction T with
  | nil =>
    refine ⟨[([], [])], fun v => ?_⟩
    simp
  | cons bp rest ih =>
    obtain ⟨D1, hD1⟩ := h2 d bp.1 bp.2
    obtain ⟨D2, hD2⟩ := ih
    let D := D1.flatMap fun c1 => D2.map fun c2 => (c1.1 ++ c2.1, c1.2 ++ c2.2)
    refine ⟨D, fun v => ?_⟩
    constructor
    · rintro ⟨hv0, hnot⟩
      have hnot1 : ¬ ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ) :=
        fun h => hnot ⟨bp, List.mem_cons_self .., h⟩
      have hnot2 : ¬ ∃ bp' ∈ rest, ∃ c : Fin bp'.2.length → ℕ,
          ∀ i : Fin d, v i = (bp'.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp'.2.length, (c j : ℤ) * (((bp'.2[j]).getD i.1 0 : ℕ) : ℤ) :=
        fun ⟨bp', hmem, h⟩ => hnot ⟨bp', List.mem_cons_of_mem _ hmem, h⟩
      obtain ⟨_, c1, hc1, hi1, hcg1⟩ := (hD1 v).mp ⟨hv0, hnot1⟩
      obtain ⟨_, c2, hc2, hi2, hcg2⟩ := (hD2 v).mp ⟨hv0, hnot2⟩
      refine ⟨hv0, (c1.1 ++ c2.1, c1.2 ++ c2.2), ?_, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨c1, hc1, List.mem_map.mpr ⟨c2, hc2, rfl⟩⟩
      · intro ic hic
        rcases List.mem_append.mp hic with h | h
        · exact hi1 ic h
        · exact hi2 ic h
      · intro cc hcc
        rcases List.mem_append.mp hcc with h | h
        · exact hcg1 cc h
        · exact hcg2 cc h
    · rintro ⟨hv0, cell, hcell, hi, hcg⟩
      obtain ⟨c1, hc1, hmap⟩ := List.mem_flatMap.mp hcell
      obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hmap
      have hnot1 : ¬ ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ) :=
        ((hD1 v).mpr ⟨hv0, c1, hc1,
          fun ic h => hi ic (List.mem_append_left _ h),
          fun cc h => hcg cc (List.mem_append_left _ h)⟩).2
      have hnot2 : ¬ ∃ bp' ∈ rest, ∃ c : Fin bp'.2.length → ℕ,
          ∀ i : Fin d, v i = (bp'.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp'.2.length, (c j : ℤ) * (((bp'.2[j]).getD i.1 0 : ℕ) : ℤ) :=
        ((hD2 v).mpr ⟨hv0, c2, hc2,
          fun ic h => hi ic (List.mem_append_right _ h),
          fun cc h => hcg cc (List.mem_append_right _ h)⟩).2
      refine ⟨hv0, ?_⟩
      rintro ⟨bp', hbp', c, hv⟩
      rcases List.mem_cons.mp hbp' with rfl | hrest
      · exact hnot1 ⟨c, hv⟩
      · exact hnot2 ⟨bp', hrest, c, hv⟩

theorem main : H1 → H2 → OMA.R_BranchingVAS_reachability_decidable_R1.H2 := by
  intro h1 h2 d b t hnot
  by_cases ht0 : 0 ≤ t
  · obtain ⟨T, hTt, hTax, hTun, hTbin⟩ := h1 d b t ht0 hnot
    obtain ⟨D, hD⟩ := compl_to_dnf h2 d T
    obtain ⟨S, hS⟩ := dnf_to_semilinear d D
    have hmem : ∀ v : Fin d → ℤ,
        (∃ bp ∈ S, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        (0 ≤ v ∧ ¬ ∃ bp ∈ T, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) :=
      fun v => (hS v).trans (hD v).symm
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro v hv hnn
      exact (hmem v).mpr ⟨hnn, hTax v hv hnn⟩
    · intro v r hSv hr hnn
      have hv0 : 0 ≤ v := ((hmem v).mp hSv).1
      have hvT : ¬ ∃ bp ∈ T, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ) :=
        ((hmem v).mp hSv).2
      exact (hmem (v + r)).mpr ⟨hnn, fun hvr => hvT (hTun v r hv0 hr hvr)⟩
    · intro v₁ v₂ r hSv₁ hSv₂ hr hnn
      have hv₁0 : 0 ≤ v₁ := ((hmem v₁).mp hSv₁).1
      have hv₂0 : 0 ≤ v₂ := ((hmem v₂).mp hSv₂).1
      have hv₁T := ((hmem v₁).mp hSv₁).2
      have hv₂T := ((hmem v₂).mp hSv₂).2
      refine (hmem (v₁ + v₂ + r)).mpr ⟨hnn, fun hbin => ?_⟩
      rcases hTbin v₁ v₂ r hv₁0 hv₂0 hr hbin with h | h
      · exact hv₁T h
      · exact hv₂T h
    · intro hSt
      exact ((hmem t).mp hSt).2 hTt
  · obtain ⟨S, hS⟩ := dnf_to_semilinear d [([], [])]
    have hmem : ∀ v : Fin d → ℤ,
        (∃ bp ∈ S, ∃ c : Fin bp.2.length → ℕ,
          ∀ i : Fin d, v i = (bp.1.getD i.1 0 : ℤ) +
            ∑ j : Fin bp.2.length, (c j : ℤ) * (((bp.2[j]).getD i.1 0 : ℕ) : ℤ)) ↔
        0 ≤ v := by
      intro v
      simpa using hS v
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro v _ hnn
      exact (hmem v).mpr hnn
    · intro _ _ _ _ hnn
      exact (hmem _).mpr hnn
    · intro _ _ _ _ _ _ hnn
      exact (hmem _).mpr hnn
    · intro hSt
      exact ht0 ((hmem t).mp hSt)

end OMA.R_BranchingVAS_reachability_decidable_R1_H2_R1
