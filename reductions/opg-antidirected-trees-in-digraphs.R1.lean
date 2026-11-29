import OMAStatements.S_opg_antidirected_trees_in_digraphs

-- Reduction opg-antidirected-trees-in-digraphs.R1 of Antidirected trees in digraphs
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_antidirected_trees_in_digraphs_R1

open OMA.S_opg_antidirected_trees_in_digraphs

-- Finite sparsity-circuit extraction, by minimizing the vertex set and
-- then retaining exactly d times its order plus one arcs.
-- This elementary step has a complete proof in the accompanying scratch file.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (d : ℕ),
    d * Fintype.card V < (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card →
    ∃ (W : Type) (_hW : Fintype W) (_hEq : DecidableEq W) (G : Digraph W) (_hG : DecidableRel G.Adj)
      (e : W ↪ V),
      (∀ a b, G.Adj a b → D.Adj (e a) (e b)) ∧
      (Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2)).card =
        d * Fintype.card W + 1 ∧
      ∀ S : Finset W, S ≠ Finset.univ →
        (Finset.univ.filter (fun p : W × W =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)).card ≤ d * S.card

-- The remaining embedding problem only concerns sparsity circuits:
-- precisely one arc above the threshold, with every proper induced
-- subdigraph at or below the threshold.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ), 2 ≤ k →
    (∀ v, ¬ D.Adj v v) →
    (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card =
      (k - 2) * Fintype.card V + 1 →
    (∀ S : Finset V, S ≠ Finset.univ →
      (Finset.univ.filter (fun p : V × V =>
        p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2)).card ≤ (k - 2) * S.card) →
    ∀ T : Digraph (Fin k), IsAntidirectedTree T →
      ∃ f : Fin k → V, Function.Injective f ∧
        ∀ a b, T.Adj a b → D.Adj (f a) (f b)

theorem main : H1 → H2 → type_of% @OMA.S_opg_antidirected_trees_in_digraphs.main := by
  classical
  intro hcore hemb V _ _ D _ k hloop hdense T hT
  by_cases hk : 2 ≤ k
  · have hcast : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hdense' : (k - 2) * Fintype.card V <
        (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card := by
      exact_mod_cast (show (((k - 2 : ℕ) : ℤ) * (Fintype.card V : ℤ)) <
        ((Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card : ℤ) by
          rwa [hcast])
    obtain ⟨W, hW, hEq, G, hG, e, hmap, hcount, hsparse⟩ := hcore V D (k - 2) hdense'
    let : Fintype W := hW
    let : DecidableEq W := hEq
    let : DecidableRel G.Adj := hG
    obtain ⟨f, hf, hfarcs⟩ := hemb W G k hk (fun v hv => hloop (e v) (hmap v v hv))
      hcount hsparse T hT
    exact ⟨e ∘ f, e.injective.comp hf, fun a b hab => hmap _ _ (hfarcs a b hab)⟩
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact ⟨Fin.elim0, (fun a => Fin.elim0 a), fun a => Fin.elim0 a⟩
    · have hV : Nonempty V := by
        by_contra h
        have : IsEmpty V := not_nonempty_iff.mp h
        simp at hdense
      obtain ⟨v⟩ := hV
      refine ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, ?_⟩
      intro a b hab
      have heq : a = b := Subsingleton.elim a b
      subst b
      exact (hT.1 a a hab hab).elim

end OMA.R_opg_antidirected_trees_in_digraphs_R1
