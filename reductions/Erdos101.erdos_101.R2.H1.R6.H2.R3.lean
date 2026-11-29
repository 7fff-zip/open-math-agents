import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Select weighted lines and cover all out-of-palette triangles by a linear
number of conflicts between records.
The weights are local to each selected line. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k C : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S' B : Finset ℝ²) (D : ℕ), N ≤ S'.card → B ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * (S'.card : ℝ) ≤ B.card →
      η * (S'.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S' : Set ℝ²)).ncard →
      12 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤ S'.card * (S'.card - 1) →
      η * (S'.card : ℝ) ≤ D →
      3 * D ≤ S'.card →
      (∀ p ∈ S', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∀ p ∈ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L : AffineSubspace ℝ ℝ², L ∈ A ↔ p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        D ≤ A.card ∧ A.card < 2 * D) →
      ∃ T : Finset (S' × S' × S'), ExplicitDisjoint T ∧ ρ * (S'.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (S' × S' × S')).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        ∃ A B : (S' × S' × S') → ℝˣ,
          (∀ e ∈ T, (A e : ℝ) + (B e : ℝ) = 1 ∧
            (A e : ℝ) • (e.1 : ℝ²) + (B e : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∃ E : Finset ((S' × S' × S') × (S' × S' × S')),
            E.card ≤ C * T.card ∧ (∀ uv ∈ E, uv.1 ≠ uv.2) ∧
            ∀ x y z p q r : S', (x,y,p) ∈ T → (x,q,z) ∈ T → (r,y,z) ∈ T →
              A (x,q,z) * (B (x,y,p) / A (x,y,p)) / B (r,y,z) ∉ K →
              ((x,y,p),(x,q,z)) ∈ E ∨ ((x,y,p),(r,y,z)) ∈ E ∨ ((x,q,z),(r,y,z)) ∈ E

/-- Sparse directed conflicts admit a positive-density independent subset.
Sampling each vertex with probability 1/(2(C+1)) and deleting one endpoint
per surviving conflict gives this bound by averaging. -/
def H2 : Prop :=
  ∀ (V : Type) (U : Finset V) (E : Finset (V × V)) (C : ℕ),
    E.card ≤ C * U.card → (∀ uv ∈ E, uv.1 ≠ uv.2) →
    ∃ T ⊆ U, U.card ≤ (4 * (C + 1)) * T.card ∧ ∀ u ∈ T, ∀ v ∈ T, (u,v) ∉ E

/-- Extend values from records to their pair projections. -/
lemma descend {V W : Type} (T : Finset V) (f : V → W) (g : V → ℝˣ)
    (hf : (T : Set V).InjOn f) :
    ∃ G : W → ℝˣ, ∀ e ∈ T, G (f e) = g e := by
  classical
  let G (w : W) := if h : ∃ e ∈ T, f e = w then g h.choose else 1
  refine ⟨G, ?_⟩
  intro e he
  have h : ∃ u ∈ T, f u = f e := ⟨e, he, rfl⟩
  simpa only [G, dif_pos h] using congrArg g (hf h.choose_spec.1 he h.choose_spec.2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6.H2 := by
  intro geom thin η hη
  obtain ⟨k, C, ρ, hρ, N, select⟩ := geom η hη
  have hpos : (0 : ℝ) < 4 * ((C : ℝ) + 1) := by positivity
  refine ⟨k, ρ / (4 * ((C : ℝ) + 1)), div_pos hρ hpos, N, ?_⟩
  intro S B D hN hsub h5 hB hL hpack hD h3 hdeg hbucket
  obtain ⟨U, dis, mass, lines, pts, A, B', weights, K, hK, E, size, loops, cover⟩ :=
    select S B D hN hsub h5 hB hL hpack hD h3 hdeg hbucket
  obtain ⟨T, sub, retain, indep⟩ := thin _ U E C size loops
  obtain ⟨a, ha⟩ := descend U (fun e => (e.1, e.2.2)) A (by
    rintro ⟨x,y,z⟩ hu ⟨x',y',z'⟩ hv eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [dis.inj₁ hu hv])
  obtain ⟨b, hb⟩ := descend U (fun e => e.2) B' (by
    rintro ⟨x,y,z⟩ hu ⟨x',y',z'⟩ hv eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [dis.inj₀ hu hv])
  obtain ⟨d, hd⟩ := descend U (fun e => (e.1, e.2.1)) (fun e => B' e / A e) (by
    rintro ⟨x,y,z⟩ hu ⟨x',y',z'⟩ hv eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [dis.inj₂ hu hv])
  refine ⟨T, ?_, ?_, lines.mono (Finset.coe_subset.mpr sub), fun e he => pts e (sub he),
    fun x z => a (x,z), fun y z => b (y,z), fun x y => d (x,y), ?_, K, hK, ?_⟩
  · constructor
    · intro x y z u h h'
      exact dis.inj₀ (sub h) (sub h')
    · intro x y z v h h'
      exact dis.inj₁ (sub h) (sub h')
    · intro x y z w h h'
      exact dis.inj₂ (sub h) (sub h')
  · have retain' : (U.card : ℝ) ≤ 4 * ((C : ℝ) + 1) * T.card := by exact_mod_cast retain
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (T.card : ℝ)]
    exact mass.trans retain'
  · rintro ⟨x,y,z⟩ he
    dsimp only
    rw [ha (x,y,z) (sub he), hb (x,y,z) (sub he), hd (x,y,z) (sub he)]
    exact ⟨(weights (x,y,z) (sub he)).1, (weights (x,y,z) (sub he)).2, rfl⟩
  · rintro x y z ⟨p,hp⟩ ⟨q,hq⟩ ⟨r,hr⟩
    dsimp only
    rw [ha (x,q,z) (sub hq), hd (x,y,p) (sub hp), hb (r,y,z) (sub hr)]
    by_contra bad
    rcases cover x y z p q r (sub hp) (sub hq) (sub hr) bad with h | h | h
    · exact indep _ hp _ hq h
    · exact indep _ hp _ hr h
    · exact indep _ hq _ hr h

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3
