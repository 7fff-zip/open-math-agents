import OMAStatements.S_wp_strongly_regular

-- Reduction wp-strongly-regular.R1 of Strongly regular geodetic graphs
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_strongly_regular_R1

open OMA.S_wp_strongly_regular

/-- The hard, purely parametric step: there is a non-complete strongly regular graph with
`μ = 1` and `λ ≥ 1`. By the classical
observation (see Blokhuis and Brouwer, Geodetic graphs of diameter two, Geom. Dedicata 25
(1988)) the geodetic strongly regular graphs are exactly those with `μ = 1`, and the
Moore graphs among them are those with `λ = 0`; so this is the open question itself in
its standard combinatorial form. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (n k ℓ : ℕ),
    G.IsSRGWith n k ℓ 1 ∧ 0 < ℓ ∧ G ≠ ⊤

/-- The elementary bridge: a non-complete strongly regular graph with `μ = 1` and `λ ≥ 1`
is connected (any two non-adjacent vertices have a common neighbour), geodetic (paths of
length 2 between non-adjacent vertices are unique since `μ = 1`, and the diameter is at
most 2), and is not a Moore graph (it has a triangle, so girth 3, while its diameter is 2,
so `2 d + 1 = 5`). Proved in full (no sorry) in the scratch file
`.oma/swarm/scratch/wp-strongly-regular/a.lean`, theorem `Scratch.H2_proof`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k ℓ : ℕ),
    G.IsSRGWith n k ℓ 1 → 0 < ℓ → G ≠ ⊤ →
      G.Connected ∧ IsGeodetic G ∧ G.girth ≠ ((2 * G.diam + 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_wp_strongly_regular.main := by
  rintro ⟨V, hV, G, hG, n, k, ℓ, hsrg, hℓ, htop⟩ h2
  obtain ⟨hc, hgeo, hgirth⟩ := @h2 V hV G hG n k ℓ hsrg hℓ htop
  exact ⟨V, hV, G, hG, n, k, ℓ, 1, hsrg, hc, htop, hgeo, hgirth⟩

end OMA.R_wp_strongly_regular_R1
