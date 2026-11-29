import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1

/-! Ancestor lists with at most one Hamilton cycle. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  let W := Fin 15
    let closed := fun (m : ℕ) (L : List (W × W)) => ∀ h : W → W,
      let E : Multiset (Sym2 W) := (L.map (fun p => s(p.1,p.2)) : Multiset _).map (Sym2.map h)
      E.Nodup ∧ (∀ e ∈ E, ¬e.IsDiag) → ∀ {k : ℕ} (f : W ↪ Fin k),
      let F := Multiset (Cycle (completeGraph (Fin k)))
      let cov := fun P : F => P.bind fun c => (c.edges : Multiset (Sym2 (Fin k)))
      let full := (completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Multiset (Sym2 (Fin k))),
      (M = 0 ∨ ∃ g : Fin k → Fin k, Function.Involutive g ∧ (∀ a, g a ≠ a) ∧
        ∀ a b, M.count s(a,b) = if g a = b then 1 else 0) →
      (cov P + M) + E.map (Sym2.map f) = full →
      ∃ Q : F, cov Q + M = full ∧ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    (closed 2 [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)] ∧ closed 2 [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(7,8)] ∧ closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)] ∧ closed 3 [(0,1),(0,2),(0,6),(0,12),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11),(11,12)]) →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
    ∀ (k : ℕ), 15 ≤ k → ∀ r : Multiset ℕ, (r.filter (5 < ·)).card ≤ 2 → realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → realizes k (5 ::ₘ 5 ::ₘ r)

def H2 : Prop :=
  let W := Fin 15
    let closed := fun (m : ℕ) (L : List (W × W)) => ∀ h : W → W,
      let E : Multiset (Sym2 W) := (L.map (fun p => s(p.1,p.2)) : Multiset _).map (Sym2.map h)
      E.Nodup ∧ (∀ e ∈ E, ¬e.IsDiag) → ∀ {k : ℕ} (f : W ↪ Fin k),
      let F := Multiset (Cycle (completeGraph (Fin k)))
      let cov := fun P : F => P.bind fun c => (c.edges : Multiset (Sym2 (Fin k)))
      let full := (completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Multiset (Sym2 (Fin k))),
      (M = 0 ∨ ∃ g : Fin k → Fin k, Function.Involutive g ∧ (∀ a, g a ≠ a) ∧
        ∀ a b, M.count s(a,b) = if g a = b then 1 else 0) →
      (cov P + M) + E.map (Sym2.map f) = full →
      ∃ Q : F, cov Q + M = full ∧ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 2 [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)] ∧ closed 2 [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(7,8)]

def H3 : Prop :=
  let W := Fin 15
    let closed := fun (m : ℕ) (L : List (W × W)) => ∀ h : W → W,
      let E : Multiset (Sym2 W) := (L.map (fun p => s(p.1,p.2)) : Multiset _).map (Sym2.map h)
      E.Nodup ∧ (∀ e ∈ E, ¬e.IsDiag) → ∀ {k : ℕ} (f : W ↪ Fin k),
      let F := Multiset (Cycle (completeGraph (Fin k)))
      let cov := fun P : F => P.bind fun c => (c.edges : Multiset (Sym2 (Fin k)))
      let full := (completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Multiset (Sym2 (Fin k))),
      (M = 0 ∨ ∃ g : Fin k → Fin k, Function.Involutive g ∧ (∀ a, g a ≠ a) ∧
        ∀ a b, M.count s(a,b) = if g a = b then 1 else 0) →
      (cov P + M) + E.map (Sym2.map f) = full →
      ∃ Q : F, cov Q + M = full ∧ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)]

def H4 : Prop :=
  let W := Fin 15
    let closed := fun (m : ℕ) (L : List (W × W)) => ∀ h : W → W,
      let E : Multiset (Sym2 W) := (L.map (fun p => s(p.1,p.2)) : Multiset _).map (Sym2.map h)
      E.Nodup ∧ (∀ e ∈ E, ¬e.IsDiag) → ∀ {k : ℕ} (f : W ↪ Fin k),
      let F := Multiset (Cycle (completeGraph (Fin k)))
      let cov := fun P : F => P.bind fun c => (c.edges : Multiset (Sym2 (Fin k)))
      let full := (completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Multiset (Sym2 (Fin k))),
      (M = 0 ∨ ∃ g : Fin k → Fin k, Function.Involutive g ∧ (∀ a, g a ≠ a) ∧
        ∀ a b, M.count s(a,b) = if g a = b then 1 else 0) →
      (cov P + M) + E.map (Sym2.map f) = full →
      ∃ Q : F, cov Q + M = full ∧ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 3 [(0,1),(0,2),(0,6),(0,12),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11),(11,12)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H1]
  intro transfer meets tt tq
  exact transfer ⟨meets.1,meets.2,tt,tq⟩

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1
