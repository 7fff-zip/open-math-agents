import Mathlib

namespace OMA.S_arxiv_2606_12271

abbrev Ends (n m : ℕ) := Fin m → Fin n × Fin n

def Incident {n m : ℕ} (ends : Ends n m) (e : Fin m) (v : Fin n) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

noncomputable def maxDegree {n m : ℕ} (ends : Ends n m) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin n)).sup fun v =>
    ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e v).card

def Colorable {n m : ℕ} (ends : Ends n m) (s : Finset (Fin m)) (k : ℕ) : Prop :=
  ∃ c : {e : Fin m // e ∈ s} → Fin k,
    ∀ (e f : {e : Fin m // e ∈ s}) (v : Fin n),
      e ≠ f → Incident ends e.val v → Incident ends f.val v → c e ≠ c f

def EdgeCritical {n m : ℕ} (ends : Ends n m) : Prop :=
  let delta := maxDegree ends
  Colorable ends Finset.univ (delta + 1) ∧
    ¬ Colorable ends Finset.univ delta ∧
    ∀ (vertices : Finset (Fin n)) (edges : Finset (Fin m)),
      (∀ e ∈ edges, (ends e).1 ∈ vertices ∧ (ends e).2 ∈ vertices) →
      (vertices ≠ Finset.univ ∨ edges ≠ Finset.univ) →
        Colorable ends edges delta

/-- Conjecture 2 for the average degree of edge-critical loopless multigraphs. -/
theorem main :
    ∀ (n m : ℕ) (ends : Ends n m),
      (∀ e : Fin m, (ends e).1 ≠ (ends e).2) →
      2 ≤ maxDegree ends → EdgeCritical ends →
        (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  sorry

end OMA.S_arxiv_2606_12271
