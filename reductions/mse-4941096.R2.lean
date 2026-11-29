import OMAStatements.S_mse_4941096
import Mathlib

/-!
# mse-4941096, reduction R2: split by the out-degree of a minimum-degree vertex whose
# out-neighbourhood has no sink

Credit: @DavidAGRG

Reduction R1 of this problem (merged, by another contributor) already shows that such a vertex
exists (`CleanArcs.min_degree_terminal` there). This file was written independently: it proves the
same fact again, adds that the vertex has out-degree at least 3, splits what is left by that degree
(`H1`: degree 3, `H2`: degree at least 4), and records at the end of this comment why the general
case is as hard as a case of Seymour's second neighbourhood conjecture.

Write `d v = (out v).card`. A *sink* of the out-neighbourhood of `v` is a `w ∈ out v` with no
out-neighbour inside `out v`.

Sink lemma (`sink_eq`). If `d v` is minimum and `w` is a sink of `out v`, then
`out w ⊆ second out v`, so `d w ≤ (second out v).card = d v ≤ d w`. Hence `out w = second out v`
and `d w` is minimum too: everything two steps away from `v` is one step away from `w`.

Chain argument (`exists_min_cyclic`). Suppose every vertex of minimum out-degree had a sink in its
out-neighbourhood. Choosing sinks gives a chain `c 0, c 1, …` of minimum-degree vertices with
`c (n+1) ∈ out (c n)` and `out (c (n+1)) = second out (c n)`. The set `{c 0} ∪ ⋃ n, out (c n)` is
then closed under arcs, so by strong connectivity it is all of `ℤ`. But the chain moves by at most
`W` per step: if it repeats a vertex it is bounded, and otherwise it leaves the window
`[c 0 - W, c 0 + W]` for good and stays on one side of it, so the union is bounded on the other
side. Contradiction.

So an example graph has a vertex `v` of minimum out-degree all of whose out-neighbours have an
out-neighbour in `out v`. Its out-neighbourhood contains a directed cycle, hence `3 ≤ d v`
(`three_le_card`). The two hypotheses split what is left by that degree:
`H1` is the case `d v = 3` (the out-neighbourhood is a directed triangle), `H2` the case `4 ≤ d v`.

Both cases need strong connectivity again. Without it such vertices exist: take blocks `T j`
(`j : ℤ`), each a copy of the Paley tournament on 7 vertices, with every arc from `T j` to
`T (j+1)`. All conditions but connectivity hold, every vertex has out-degree 10 and no
out-neighbourhood has a sink. With directed triangles as blocks and one extra vertex pointing to a
whole block, that vertex has minimum out-degree 3.

## Remark, NOT checked by Lean: the link with Seymour's second neighbourhood conjecture

Informal, for whoever takes the steps. Seymour's conjecture: every finite oriented graph has a vertex
with `|second v| ≥ |out v|`. Write `e v = |second v| - |out v|` (the excess of `v`).

1. Excess adds up under substitution. Replace each vertex `v` of an oriented graph `G` by a finite
   oriented graph `M v`, with all arcs from `M v` to `M w` whenever `w ∈ out v`. For `x` in `M v`,
   `e x` is the excess of `x` inside `M v`, plus the total size of the `M u` over `u ∈ second v`,
   minus the total size of the `M w` over `w ∈ out v`.
2. A ladder with small positive excess. Vertices `a i`, `b i` for `i : ℤ`; arcs `a i → a (i+1)`,
   `b i → b (i-1)`, `a (K t) → b (K t + r)`, `b (K t) → a (K t - r)`, with `0 < r < K`. It is
   oriented, strongly connected, with bounded arcs. Give `a i` the weight `x ^ ρ i`, where `ρ i` in
   `{1, …, K}` is `i` modulo `K` and `x > 1` solves `x ^ K = 1 + x ^ (K - r - 1)`, and give `b i`
   the weight of `a (-i)`. Then the weighted excess of every vertex is `x ^ 2 - x` times its own
   weight: positive, and as small as we like (`x = 2 ^ (1 / K)` when `r = K - 1`).
3. Consequence for `≤`. If a finite oriented graph `F` has `|second h| < |out h|` at every vertex
   (a counterexample to Seymour's conjecture), substituting blown-up copies of `F` into a ladder
   with `x ^ 2 - x ≤ 1 / |F|` gives a strongly connected oriented graph on `ℤ` with bounded arcs
   and `|second v| ≤ |out v|` at every vertex. So the statement with `≤` in place of `=` implies
   Seymour's conjecture, and any argument that uses only `≤` (the lemmas of this file included)
   cannot finish the problem without proving that conjecture.
4. Consequence for `=`. The circulant on `ZMod m` with steps `{a, …, 2a - 1}`, `m ≥ 4a - 1`, has
   excess `a - 1` at every vertex. If `F` has the same deficit `|out h| - |second h| = c ≥ 1` at
   every vertex, tune the ladder so that every relative excess lies between `(c - 1/8) / |F|` and
   `c / |F|` (enlarge `F` first by a directed cycle of copies), then substitute circulants of the
   right excess for the vertices of the copies of `F`: the result satisfies every condition of the
   problem. So the target statement implies that Seymour's conjecture has no counterexample of
   constant deficit, a case that is open as far as we know. `H2` carries that difficulty.

We do not know the converse implications.
-/

namespace OMA.R_mse_4941096_R2

open OMA.S_mse_4941096

private lemma out_nonempty (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) (v : ℤ) :
    (out v).Nonempty := by
  have h := hconn v (v + 1)
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, _⟩
  · omega
  · exact ⟨c, hc⟩

private lemma three_le_card (out : ℤ → Finset ℤ) (hG : exampleGraph out) (v : ℤ)
    (hcyc : ∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) : 3 ≤ (out v).card := by
  obtain ⟨hloop, h2, hconn, _, _⟩ := hG
  obtain ⟨w1, hw1⟩ := out_nonempty out hconn v
  obtain ⟨w2, hw2v, hw2⟩ := hcyc w1 hw1
  obtain ⟨w3, hw3v, hw3⟩ := hcyc w2 hw2v
  have n12 : w1 ≠ w2 := fun h => hloop w1 (h ▸ hw2)
  have n23 : w2 ≠ w3 := fun h => hloop w2 (h ▸ hw3)
  have n13 : w1 ≠ w3 := fun h => h2 w1 w2 hw2 (by rw [h]; exact hw3)
  have : 2 < (out v).card :=
    Finset.two_lt_card.mpr ⟨w1, hw1, w2, hw2v, w3, hw3v, n12, n13, n23⟩
  omega

private lemma sink_eq (out : ℤ → Finset ℤ)
    (htight : ∀ v, (out v).card = (second out v).card) (v w : ℤ)
    (hmin : ∀ u, (out v).card ≤ (out u).card) (hw : w ∈ out v)
    (hs : ∀ u ∈ out v, u ∉ out w) : out w = second out v := by
  have hsub : out w ⊆ second out v := by
    intro x hx
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨⟨w, hw, hx⟩, fun hxv => hs x hxv hx⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [← htight v]
  exact hmin w

private lemma exists_min_cyclic (out : ℤ → Finset ℤ) (hG : exampleGraph out) :
    ∃ v, (∀ u, (out v).card ≤ (out u).card) ∧
      (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hloop, h2, hconn, ⟨W, hW⟩, htight⟩ := hG
  have hW0 : (0 : ℤ) ≤ (W : ℤ) := Int.natCast_nonneg W
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℤ, ∀ u, (out v0).card ≤ (out u).card := by
    have hex : ∃ k, ∃ v : ℤ, (out v).card = k := ⟨_, 0, rfl⟩
    obtain ⟨v0, hv0⟩ := Nat.find_spec hex
    refine ⟨v0, fun u => ?_⟩
    rw [hv0]
    exact Nat.find_min' hex ⟨u, rfl⟩
  choose! s hsm hsk using hno
  obtain ⟨c, hc0, hcs⟩ : ∃ c : ℕ → ℤ, c 0 = v0 ∧ ∀ n, c (n + 1) = s (c n) :=
    ⟨fun n => s^[n] v0, rfl, fun n => Function.iterate_succ_apply' s n v0⟩
  have hmin : ∀ n, ∀ u, (out (c n)).card ≤ (out u).card := by
    intro n
    induction n with
    | zero => rw [hc0]; exact hv0
    | succ n ih =>
      have heq := sink_eq out htight (c n) (s (c n)) ih (hsm _ ih) (hsk _ ih)
      rw [hcs n, heq, ← htight (c n)]
      exact ih
  have hstep : ∀ n, c (n + 1) ∈ out (c n) := fun n => by
    rw [hcs n]; exact hsm _ (hmin n)
  have hsec : ∀ n, out (c (n + 1)) = second out (c n) := fun n => by
    rw [hcs n]; exact sink_eq out htight (c n) (s (c n)) (hmin n) (hsm _ (hmin n)) (hsk _ (hmin n))
  -- reachable set
  have hclosed : ∀ x, (x = v0 ∨ ∃ n, x ∈ out (c n)) → ∀ y ∈ out x,
      (y = v0 ∨ ∃ n, y ∈ out (c n)) := by
    intro x hx y hy
    rcases hx with rfl | ⟨n, hn⟩
    · exact Or.inr ⟨0, by rw [hc0]; exact hy⟩
    · by_cases hyn : y ∈ out (c n)
      · exact Or.inr ⟨n, hyn⟩
      · refine Or.inr ⟨n + 1, ?_⟩
        rw [hsec n]
        simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
        exact ⟨⟨x, hn, hy⟩, hyn⟩
  have hall : ∀ z, (z = v0 ∨ ∃ n, z ∈ out (c n)) := by
    intro z
    have h := hconn v0 z
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  have hb1 : ∀ n, c n - (W : ℤ) ≤ c (n + 1) ∧ c (n + 1) ≤ c n + (W : ℤ) :=
    fun n => hW (c n) (c (n + 1)) (hstep n)
  have hbx : ∀ n x, x ∈ out (c n) → c n - (W : ℤ) ≤ x ∧ x ≤ c n + (W : ℤ) :=
    fun n x hx => hW (c n) x hx
  have hcv : ∀ n : ℕ, v0 - (n : ℤ) * (W : ℤ) ≤ c n ∧ c n ≤ v0 + (n : ℤ) * (W : ℤ) := by
    intro n
    induction n with
    | zero => rw [hc0]; simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℤ) * (W : ℤ) = (n : ℤ) * (W : ℤ) + (W : ℤ) := by
        push_cast; ring
      have := hb1 n
      rw [e]
      constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  by_cases hinj : Function.Injective c
  · -- injective case
    have hfin : (c ⁻¹' Set.Icc (v0 - (W : ℤ)) (v0 + (W : ℤ))).Finite :=
      Set.Finite.preimage (Set.injOn_of_injective hinj) (Set.finite_Icc _ _)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hout : ∀ n, B + 1 ≤ n → c n < v0 - (W : ℤ) ∨ v0 + (W : ℤ) < c n := by
      intro n hn
      by_contra hcon
      push Not at hcon
      have := hB (show n ∈ c ⁻¹' Set.Icc (v0 - (W : ℤ)) (v0 + (W : ℤ)) from hcon)
      omega
    set N0 := B + 1 with hN0
    have hM : (0 : ℤ) ≤ (N0 : ℤ) * (W : ℤ) := mul_nonneg (Int.natCast_nonneg _) hW0
    rcases hout N0 le_rfl with h | h
    · -- left side: all c n < v0 - W for n ≥ N0
      have hl : ∀ n, N0 ≤ n → c n < v0 - (W : ℤ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact h
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · exact h'
          · have := hb1 n
            omega
      have hup : ∀ n, c n ≤ v0 + (N0 : ℤ) * (W : ℤ) := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hl n hn; omega
        · have h1 := (hcv n).2
          have h2 : (n : ℤ) * (W : ℤ) ≤ (N0 : ℤ) * (W : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N0)) hW0
          linarith
      rcases hall (v0 + (N0 : ℤ) * (W : ℤ) + (W : ℤ) + 1) with h' | ⟨n, hn⟩
      · omega
      · have := hup n
        have := hbx n _ hn
        omega
    · -- right side
      have hr : ∀ n, N0 ≤ n → v0 + (W : ℤ) < c n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact h
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · have := hb1 n
            omega
          · exact h'
      have hlow : ∀ n, v0 - (N0 : ℤ) * (W : ℤ) ≤ c n := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hr n hn; omega
        · have h1 := (hcv n).1
          have h2 : (n : ℤ) * (W : ℤ) ≤ (N0 : ℤ) * (W : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N0)) hW0
          linarith
      rcases hall (v0 - (N0 : ℤ) * (W : ℤ) - (W : ℤ) - 1) with h' | ⟨n, hn⟩
      · omega
      · have := hlow n
        have := hbx n _ hn
        omega
  · -- not injective
    obtain ⟨i, j, hij, hcij⟩ : ∃ i j : ℕ, i < j ∧ c i = c j := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, h, hab.symm⟩
    have hper : ∀ n, ∃ k, k < j ∧ c n = c k := by
      intro n
      induction n with
      | zero => exact ⟨0, by omega, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk, hck⟩ := ih
        by_cases hk1 : k + 1 < j
        · exact ⟨k + 1, hk1, by rw [hcs n, hck, ← hcs k]⟩
        · have hkj : k + 1 = j := by omega
          refine ⟨i, hij, ?_⟩
          rw [hcs n, hck, ← hcs k, hkj, hcij]
    have hup : ∀ n, c n ≤ v0 + (j : ℤ) * (W : ℤ) := by
      intro n
      obtain ⟨k, hk, hck⟩ := hper n
      have h1 := (hcv k).2
      have h2 : (k : ℤ) * (W : ℤ) ≤ (j : ℤ) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hW0
      rw [hck]
      linarith
    have hj : (0 : ℤ) ≤ (j : ℤ) * (W : ℤ) := mul_nonneg (Int.natCast_nonneg _) hW0
    rcases hall (v0 + (j : ℤ) * (W : ℤ) + (W : ℤ) + 1) with h' | ⟨n, hn⟩
    · omega
    · have := hup n
      have := hbx n _ hn
      omega

/-- Degree 3: a vertex of minimum out-degree whose out-neighbourhood has no sink cannot have out-degree 3. -/
def H1 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ v : ℤ,
    (∀ u : ℤ, (out v).card ≤ (out u).card) →
    (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) → (out v).card ≠ 3

/-- Degree at least 4: such a vertex cannot have out-degree 4 or more. -/
def H2 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ v : ℤ,
    (∀ u : ℤ, (out v).card ≤ (out u).card) →
    (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) → (out v).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  intro h1 h2 ⟨out, hG⟩
  obtain ⟨v, hmin, hcyc⟩ := exists_min_cyclic out hG
  have hge : 3 ≤ (out v).card := three_le_card out hG v hcyc
  have hle := h2 out hG v hmin hcyc
  exact h1 out hG v hmin hcyc (by omega)

end OMA.R_mse_4941096_R2
