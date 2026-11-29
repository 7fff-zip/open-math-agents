import OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
# Reduction `Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1`

Reduces `OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1` (existence of a `𝗭𝗙`-definable cumulative,
continuous, `∈`-linear, transitive, upward-covering, `Def`-closed well-ordered hierarchy `L_α` with
stage well-orderings `R_α ∈ L` inside every normal model `(V, mem) ⊨ 𝗭𝗙`) to two completely
orthogonal pillars:

* `H1`: **Existence of an absolute one-step `Def`-closure & canonical well-ordering operator**
  `φOp : SetTheorySemisentence 4` (`(X, R) ↦ (Def(X), nextWO(X, R))`) — purely local / finite
  first-order definability and lexicographic end-extending well-ordering on a single transitive set
  `X`, absolute for transitive `𝗭𝗙` inner models (no ordinals, no transfinite recursion, no
  reflection).
* `H2`: **Inner-model `𝗭𝗙` closure** — any `𝗭𝗙`-definable cumulative, continuous, `∈`-linear,
  transitive, upward-covering, `Def`-closed hierarchy `φS` (without stage well-orderings) yields a
  transitive inner model `({x // P x}, mem|_P) ⊨ 𝗭𝗙`.

Inside `main` (with zero extra definitions), we prove full **transfinite recursion along von Neumann
ordinals `Ord`** in `(V, mem) ⊨ 𝗭𝗙`, construct `φS` (`∃ α ∈ Ord, X = L_α`), prove all five hierarchy
axioms (`Transitivity`, `∈`-Linearity, arbitrary `⋃`-Closure, Upward Covering, `Def`-Closure) and
stage well-orderedness `wo(L_α, R_α)` by transfinite induction, invoke `H2` to obtain `(P, ∈) ⊨ 𝗭𝗙`,
re-run the exact same transfinite recursion inside `(P, ∈) ⊨ 𝗭𝗙`, and prove `(L_α^P, R_α^P) = (L_α^V, R_α^V)`
via `Δ₀`-absoluteness of `Ord` and Clause-4 absoluteness of `φOp`, establishing `R_α ∈ P`.

Credits: this file is a port of `reductions/Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.lean`, built by
`@Narden91` (merged as PR 66660). The parent hypothesis here is word for word the same statement as
`Constant14.c14_le_20.R1.H1.R1.H1.R1.H1`; only the import and the namespace differ. The two
hypotheses are identical to the steps `H1`, `H2` of that file, so a proof of either ports directly.
-/

namespace OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/-- Existence of a `𝗭𝗙`-definable, transitive-`𝗭𝗙`-absolute one-step `Def`-closure and canonical
end-extending well-ordering operator `φOp : SetTheorySemisentence 4` (`(X, R) ↦ (Def(X), R⁺)`). -/
def H1 : Prop :=
  let ev (V : Type) (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  ∃ φOp : SetTheorySemisentence 4,
    ∀ (V : Type) (m : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
      let tr (X : V) := ∀ u v, m v X → m u v → m u X
      let lt (R a b : V) := ∃ q, m q R ∧ ev V m ![q, a, b] kpair.dfn
      let wo (X R : V) := (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ ev V m ![q, a, b] kpair.dfn) ∧
        (∀ a b, m a X → m b X → ¬ (lt R a b ∧ lt R b a)) ∧
        ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → lt R x y
      (∀ X R, ∃! p : V × V, ev V m ![X, R, p.1, p.2] φOp) ∧
      (∀ X R Y R', tr X → wo X R → ev V m ![X, R, Y, R'] φOp →
        (∀ u v, m u Y → m v u → m v X) ∧ wo Y R' ∧ (∀ q, m q R → m q R') ∧
        (∀ a b, m a X → m b Y → ¬ m b X → lt R' a b) ∧
        ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // m x X}),
          ∃ Z, m Z Y ∧ ∀ u, m u Z ↔ ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u, h⟩ :> p) ψ) ∧
      ∀ (P : V → Prop), (∀ x y, P y → m x y → P x) →
        let mP (a b : {x // P x}) := m a.1 b.1
        (∀ ψ ∈ 𝗭𝗙, ev {x // P x} mP Fin.elim0 ψ) →
        ∀ X R Y R' : {x // P x}, ev {x // P x} mP ![X, R, Y, R'] φOp ↔ ev V m ![X.1, R.1, Y.1, R'.1] φOp

/-- Every `𝗭𝗙`-definable cumulative, continuous, `∈`-linear, transitive, upward-covering,
`Def`-closed hierarchy `φS` in `(V, mem) ⊨ 𝗭𝗙` generates a transitive inner model `({x // P x}, ∈) ⊨ 𝗭𝗙`. -/
def H2 : Prop :=
  let ev (V : Type) (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  ∀ (V : Type) (m : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
    ∀ φS : SetTheorySemisentence 1,
      let S (X : V) := ev V m ![X] φS
      let P (x : V) := ∃ X, S X ∧ m x X
      (∀ X, S X → ∀ u v, m v X → m u v → m u X) →
      (∀ X Y, S X → S Y → X = Y ∨ m X Y ∨ m Y X) →
      (∀ C, (∀ X, m X C → S X) → ∃ U, S U ∧ ∀ z, m z U ↔ ∃ X, m X C ∧ m z X) →
      (∀ A, (∀ a, m a A → P a) → ∃ X, S X ∧ ∀ a, m a A → m a X) →
      (∀ X, S X → ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // m x X}),
        ∃ Y, S Y ∧ ∃ Z, m Z Y ∧ ∀ u, m u Z ↔
          ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u, h⟩ :> p) ψ) →
      ∀ ψ ∈ 𝗭𝗙, ev {x // P x} (fun a b => m a.1 b.1) Fin.elim0 ψ

section Helpers

/- ## Part 1: Zero-def Tarski Semantics & Structural Combinators -/

private lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

private lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

private lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True) (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

private lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

private lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

private lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 mem e ε v

private lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.1 mem e ε v

private lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.2.1 mem e ε v

private lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.2.2.1 mem e ε v

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      exEv.choose mem e Empty.elim φ ↔
        let tv {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact tv_bvar e' Empty.elim i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw mem e Empty.elim
  | falsum => intro e; exact ev_falsum_raw mem e Empty.elim
  | rel r v => intro e; cases r <;> simp only [ev_rel_eq, ev_rel_mem, htv]
  | nrel r v => intro e; cases r <;> simp only [ev_nrel_eq, ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 => intro e; exact (ev_and_raw mem e Empty.elim φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 => intro e; exact (ev_or_raw mem e Empty.elim φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih => intro e; exact (ev_all_raw mem e Empty.elim φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih => intro e; exact (ev_exs_raw mem e Empty.elim φ).trans (exists_congr fun d => ih (d :> e))

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _; rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _; rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _; rw [ev_exs_raw, ev_all_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _; rw [ev_all_raw, ev_exs_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _; rw [ev_or, ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]; exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]; exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]; exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔ exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]; refine ev_congr mem φ rfl (funext fun x => tv_fvar e ε x)

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball; rw [ev_all]
  refine forall_congr' fun d => ?_; rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]; rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs; rw [ev_exs]
  refine exists_congr fun d => ?_; rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]; rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) => exTv.choose (y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]; refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) => exTv.choose (z :> y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]; rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isEmpty; rw [ev_all]
  refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isNonempty; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]; unfold isSucc; rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]; exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro _ _ _ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε; cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => ⟨fun h b => by rw [show b = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := funext fun i => by cases i using Fin.cases <;> rfl
      rw [hb]; exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b; exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _; rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl; rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'; rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val); rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔ exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]; exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b; rw [ev_rew]; exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private lemma exRelativize (φP : SetTheorySemisentence 1) :
    ∃ rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m,
      ∀ {V : Type} (mem : V → V → Prop) (P : V → Prop),
        (∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP) →
        ∀ {ξ : Type} {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x})
          (ψ : Semiformula ℒₛₑₜ ξ m),
          exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ (m + 1) :=
    fun {ξ} {m} => Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP
  let rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => Semiformula ℒₛₑₜ ξ n)
        Semiformula.verum Semiformula.falsum
        (fun r v => Semiformula.rel r v) (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b) (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a)) (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V : Type} (P : V → Prop) {ξ : Type} {m : ℕ}
      (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel, ?_⟩
  intro V mem P hP ξ m e ε ψ
  induction ψ with
  | verum => change exEv.choose mem _ _ Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => change exEv.choose mem _ _ Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_and_raw, ev_and_raw]; exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_or_raw, ev_or_raw]; exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · intro h d
      have hd := (ev_or mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg mem _ _ _).mp hnp ((hp0_iff d.1).mpr d.2))
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel; exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, hp0_iff d]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons]; exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ev_and mem _ _ _ _).mp hd with ⟨hp0, hrel⟩
      have hdP : P d := (hp0_iff d).mp hp0
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel; exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, (ev_and mem _ _ _ _).mpr ⟨(hp0_iff d.1).mpr d.2, ?_⟩⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons]; exact (ih (d :> e)).mpr hd

/- ## Part 2: `𝗭𝗙` Axioms, Kuratowski Pairs & Basic Set Operations -/

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h; rw [ev_exs] at h; obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩; rw [ev_all] at he; have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy; exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_exs] at hxy; obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩; rw [ev_all] at hz; have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw; exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h; rw [ev_all] at h; intro x
  have hx := h x; rw [ev_exs] at hx; obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h; rw [ev_all] at h; intro x hx
  have h1 := h x; rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩; rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin; exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_all] at h1
  have h2 := h1 x; rw [ev_exs] at h2; obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl (ev_congr mem φ ?_ rfl))
  funext i; fin_cases i; exact tv_bvar _ _ 0

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

private lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

private lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {x y : V} (hxy : mem x y) :
    ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

private lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩; rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

private lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF; have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      exEv.choose mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c; unfold SetTheory.doubleton.dfn; rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; rfl
  have hSng : ∀ a b : V,
      exEv.choose mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b; unfold SetTheory.singleton.dfn; rw [ev_subst]
    have h1 : (fun i : Fin 3 => exTv.choose ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1, hDbl]; exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn; rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x; have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s; rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => exTv.choose (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng] at h1; have h2 := h1 hs'; rw [ev_all] at h2
    have h3 := h2 d; rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d, x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl] at h3; have h4 := h3 hd; rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s, d] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl] at h4; exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => exTv.choose (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng]; intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm; subst hs_eq
    rw [ev_all]; intro d'; rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d', x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl]; intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm; subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s', d'] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl]; exact hp

private lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x; obtain ⟨d, hd⟩ := zf_pair hZF x y; obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

private lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : exEv.choose mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩; subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm; subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm); subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl <;> exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    rcases (hp₂ d₁).mp ((hp₁ d₁).mpr (Or.inr rfl)) with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

/- ## Part 3: Von Neumann Ordinals (`exIsOrd`, `exIsLimit`) & Transfinite Induction -/

private lemma exIsOrd :
    ∃ φOrd : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φOrd ↔
          (∀ a, mem a x → ∀ b, mem b a → mem b x) ∧
          (∀ a, mem a x → ∀ b, mem b a → ∀ c, mem c b → mem c a) := by
  let isTr : SetTheorySemisentence 1 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #0
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))
  let φOrd : SetTheorySemisentence 1 :=
    isTr ⋏ Semiformula.ballMem #0
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isTr)
  have hTr : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isTr ↔ ∀ a, mem a u → ∀ b, mem b a → mem b u := by
    intro V mem u; dsimp only [isTr]
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
  refine ⟨φOrd, fun V mem x => ?_⟩
  dsimp only [φOrd]; rw [ev_and]
  refine and_congr (hTr V mem x) ?_
  rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
  rw [ev_rew]
  have he1 : (fun i : Fin 1 => exTv.choose (a :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![a] := by
    funext i; fin_cases i; exact tv_bvar _ _ 0
  have hε1 : (fun z : Empty => exTv.choose (a :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
    funext z; exact z.elim
  rw [he1, hε1]; exact hTr V mem a

private lemma exIsLimit :
    ∃ φLim : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φLim ↔
          (∃ z, mem z x) ∧
          (∀ β, mem β x → ∃ γ, mem γ x ∧ ∀ z, mem z γ ↔ z = β ∨ mem z β) := by
  let φLim : SetTheorySemisentence 1 :=
    (isNonempty ⇜ ![#0]) ⋏
      Semiformula.ballMem #0 (Semiformula.bexsMem #1 (isSucc ⇜ ![#0, #1]))
  refine ⟨φLim, fun V mem x => ?_⟩
  dsimp only [φLim]; rw [ev_and, ev_isNonempty, tv_bvar]
  refine and_congr Iff.rfl ?_
  rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
  rw [ev_bexsMem, tv_bvar]; refine exists_congr fun γ => and_congr Iff.rfl ?_
  rw [ev_isSucc, tv_bvar, tv_bvar]; rfl

private lemma isOrd_abs_trans {V : Type} {mem : V → V → Prop} (T : V → Prop)
    (hT : ∀ u v, T v → mem u v → T u) (x : V) (hx : T x) :
    exEv.choose (fun a b : {v // T v} => mem a.1 b.1) ![⟨x, hx⟩] Empty.elim exIsOrd.choose ↔
    exEv.choose mem ![x] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec {v // T v} _ ⟨x, hx⟩, exIsOrd.choose_spec V mem x]
  refine and_congr ?_ ?_
  · exact ⟨fun h a ha b hb => h ⟨a, hT a x hx ha⟩ ha ⟨b, hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a, haT⟩ ha ⟨b, hbT⟩ hb ⟨c, hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩

private lemma ord_empty {V : Type} {mem : V → V → Prop} {e : V} (he : ∀ z, ¬ mem z e) :
    exEv.choose mem ![e] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  exact ⟨fun a ha => False.elim (he a ha), fun a ha => False.elim (he a ha)⟩

private lemma ord_mem {V : Type} {mem : V → V → Prop} {α β : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose) (hβα : mem β α) :
    exEv.choose mem ![β] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  exact ⟨fun a ha b hb => hα.2 β hβα a ha b hb,
    fun a ha b hb c hc => hα.2 a (hα.1 β hβα a ha) b hb c hc⟩

private lemma ord_succ {V : Type} {mem : V → V → Prop} {α α' : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose)
    (hα' : ∀ z, mem z α' ↔ z = α ∨ mem z α) :
    exEv.choose mem ![α'] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · rcases (hα' a).mp ha with rfl | haα
    · exact (hα' b).mpr (Or.inr hb)
    · exact (hα' b).mpr (Or.inr (hα.1 a haα b hb))
  · rcases (hα' a).mp ha with rfl | haα
    · exact hα.1 b hb c hc
    · exact hα.2 a haα b hb c hc

private lemma ord_union {V : Type} {mem : V → V → Prop} {A U : V}
    (hA : ∀ β, mem β A → exEv.choose mem ![β] Empty.elim exIsOrd.choose)
    (hU : ∀ z, mem z U ↔ ∃ β, mem β A ∧ mem z β) :
    exEv.choose mem ![U] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · obtain ⟨β, hβA, haβ⟩ := (hU a).mp ha
    exact (hU b).mpr ⟨β, hβA, ((exIsOrd.choose_spec V mem β).mp (hA β hβA)).1 a haβ b hb⟩
  · obtain ⟨β, hβA, haβ⟩ := (hU a).mp ha
    exact ((exIsOrd.choose_spec V mem β).mp (hA β hβA)).2 a haβ b hb c hc

private lemma ord_trans_ind {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V)
    (hstep : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      (∀ β : V, mem β α → exEv.choose mem ![β] ε φ) → exEv.choose mem ![α] ε φ) :
    ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose → exEv.choose mem ![α] ε φ := by
  intro α hα
  by_contra hnot
  obtain ⟨α', hα'⟩ := exists_succ hZF α
  obtain ⟨B, hB⟩ := zf_sep hZF (∼φ) ε α'
  have hB_iff : ∀ γ : V, mem γ B ↔ (γ = α ∨ mem γ α) ∧ ¬ exEv.choose mem ![γ] ε φ := by
    intro γ; rw [hB, hα', ev_neg]
  obtain ⟨m, hmB, hmMin⟩ := zf_found hZF B ⟨α, (hB_iff α).mpr ⟨Or.inl rfl, hnot⟩⟩
  obtain ⟨hmα, hmnφ⟩ := (hB_iff m).mp hmB
  have hmOrd : exEv.choose mem ![m] Empty.elim exIsOrd.choose := by
    rcases hmα with rfl | hmα'
    · exact hα
    · exact ord_mem hα hmα'
  apply hmnφ
  refine hstep m hmOrd fun β hβm => ?_
  by_contra hβnφ
  have hβα : mem β α := by
    rcases hmα with rfl | hmα'
    · exact hβm
    · exact ((exIsOrd.choose_spec V mem α).mp hα).1 m hmα' β hβm
  exact hmMin β ((hB_iff β).mpr ⟨Or.inr hβα, hβnφ⟩) hβm

private lemma ord_trichotomy {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ α β : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![β] Empty.elim exIsOrd.choose →
      α = β ∨ mem α β ∨ mem β α := by
  have hExt := zf_ext hZF
  obtain ⟨v0, _⟩ := zf_empty hZF
  let φIn : SetTheorySemiproposition 1 :=
    (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![(&0 : Semiterm ℒₛₑₜ ℕ 1), #0]) ⋎
    ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![(&0 : Semiterm ℒₛₑₜ ℕ 1), #0]) ⋎
     (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, (&0 : Semiterm ℒₛₑₜ ℕ 1)]))
  let φOut : SetTheorySemiproposition 1 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose) 🡒
      ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0]) ⋎
       ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0]) ⋎
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]))))
  have hOut_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => v0) φOut ↔
      ∀ β : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose → α = β ∨ mem α β ∨ mem β α := by
    intro α; dsimp only [φOut]; rw [ev_all]
    refine forall_congr' fun β => ?_
    rw [ev_imp, ev_rew, ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar]
    refine imp_congr ?_ Iff.rfl
    have he1 : (fun i : Fin 1 => exTv.choose (β :> ![α]) (fun _ : ℕ => v0)
        (Rew.bind ![#0] Empty.elim #i)) = ![β] := by funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun w : Empty => exTv.choose (β :> ![α]) (fun _ : ℕ => v0)
        (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
    rw [he1, hε1]
  have hIn_iff : ∀ α β : V, exEv.choose mem ![β] (fun _ => α) φIn ↔ α = β ∨ mem α β ∨ mem β α := by
    intro α β; dsimp only [φIn]
    rw [ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, tv_fvar, tv_bvar]; rfl
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => v0) φOut := by
    refine ord_trans_ind hZF φOut (fun _ => v0) fun α hα ihOut => (hOut_iff α).mpr ?_
    have hIn : ∀ β : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose →
        exEv.choose mem ![β] (fun _ => α) φIn := by
      refine ord_trans_ind hZF φIn (fun _ => α) fun β hβ ihIn => (hIn_iff α β).mpr ?_
      by_cases h1 : ∃ β', mem β' β ∧ (α = β' ∨ mem α β')
      · obtain ⟨β', hβ'β, hαβ'⟩ := h1
        refine Or.inr (Or.inl ?_)
        rcases hαβ' with rfl | hαβ'
        · exact hβ'β
        · exact ((exIsOrd.choose_spec V mem β).mp hβ).1 β' hβ'β α hαβ'
      · have hβα_sub : ∀ β', mem β' β → mem β' α := fun β' hβ'β => by
          rcases (hIn_iff α β').mp (ihIn β' hβ'β) with hEq | hlt | hgt
          · exact False.elim (h1 ⟨β', hβ'β, Or.inl hEq⟩)
          · exact False.elim (h1 ⟨β', hβ'β, Or.inr hlt⟩)
          · exact hgt
        by_cases h2 : ∃ α', mem α' α ∧ ¬ mem α' β
        · obtain ⟨α', hα'α, hα'nβ⟩ := h2
          rcases (hOut_iff α').mp (ihOut α' hα'α) β hβ with hEq | hlt | hgt
          · exact Or.inr (Or.inr (hEq ▸ hα'α))
          · exact False.elim (hα'nβ hlt)
          · exact Or.inr (Or.inr (((exIsOrd.choose_spec V mem α).mp hα).1 α' hα'α β hgt))
        · refine Or.inl ((hExt α β).mpr fun z => ⟨fun hzα => ?_, fun hzβ => hβα_sub z hzβ⟩)
          by_contra hznβ; exact h2 ⟨z, hzα, hznβ⟩
    exact fun β hβ => (hIn_iff α β).mp (hIn β hβ)
  exact fun α β hα hβ => (hOut_iff α).mp (hAll α hα) β hβ

private lemma ord_subset_le {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {α β : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose)
    (hβ : exEv.choose mem ![β] Empty.elim exIsOrd.choose)
    (hsub : ∀ z, mem z α → mem z β) : α = β ∨ mem α β := by
  rcases ord_trichotomy hZF α β hα hβ with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr h1
  · exact False.elim (no_self_mem hZF β (hsub β h2))

private lemma ord_cases {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {α : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose) :
    (∀ z, ¬ mem z α) ∨
    (∃ β, mem β α ∧ ∀ z, mem z α ↔ z = β ∨ mem z β) ∨
    exEv.choose mem ![α] Empty.elim exIsLimit.choose := by
  by_cases hemp : ∀ z, ¬ mem z α
  · exact Or.inl hemp
  · push Not at hemp
    by_cases hmax : ∃ β, mem β α ∧ ∀ γ, mem γ α → γ = β ∨ mem γ β
    · obtain ⟨β, hβα, hβmax⟩ := hmax
      refine Or.inr (Or.inl ⟨β, hβα, fun z => ⟨hβmax z, fun h => ?_⟩⟩)
      rcases h with rfl | hzβ
      · exact hβα
      · exact ((exIsOrd.choose_spec V mem α).mp hα).1 β hβα z hzβ
    · refine Or.inr (Or.inr ((exIsLimit.choose_spec V mem α).mpr ⟨hemp, fun β hβα => ?_⟩))
      obtain ⟨β', hβ'⟩ := exists_succ hZF β
      have hβ'Ord : exEv.choose mem ![β'] Empty.elim exIsOrd.choose := ord_succ (ord_mem hα hβα) hβ'
      have hnotmax : ∃ γ, mem γ α ∧ ¬ (γ = β ∨ mem γ β) := by
        by_contra hall; push Not at hall; exact hmax ⟨β, hβα, hall⟩
      obtain ⟨γ, hγα, hγnot⟩ := hnotmax
      have hβγ : mem β γ := by
        rcases ord_trichotomy hZF γ β (ord_mem hα hγα) (ord_mem hα hβα) with h1 | h2 | h3
        · exact False.elim (hγnot (Or.inl h1))
        · exact False.elim (hγnot (Or.inr h2))
        · exact h3
      have hβ'sub : ∀ z, mem z β' → mem z γ := fun z hz => by
        rcases (hβ' z).mp hz with rfl | hzβ
        · exact hβγ
        · exact ((exIsOrd.choose_spec V mem γ).mp (ord_mem hα hγα)).1 β hβγ z hzβ
      rcases ord_subset_le hZF hβ'Ord (ord_mem hα hγα) hβ'sub with rfl | hβ'γ
      · exact ⟨β', hγα, hβ'⟩
      · exact ⟨β', ((exIsOrd.choose_spec V mem α).mp hα).1 γ hγα β' hβ'γ, hβ'⟩

/- ## Part 4: Generic Transfinite Recursion Along `Ord` (`exTransfiniteL`) -/

private lemma exists_insert {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (a A : V) :
    ∃ B : V, ∀ z : V, mem z B ↔ z = a ∨ mem z A := by
  obtain ⟨s, hs⟩ := zf_pair hZF a a
  obtain ⟨d, hd⟩ := zf_pair hZF s A
  obtain ⟨B, hB⟩ := zf_union hZF d
  refine ⟨B, fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩

private lemma kpair_uniq {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {a b p₁ p₂ : V}
    (h1 : exEv.choose mem ![p₁, a, b] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p₂, a, b] Empty.elim SetTheory.kpair.dfn) : p₁ = p₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p₁ a b).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p₂ a b).mp h2
  have hs : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  have hd : d₁ = d₂ := (hExt d₁ d₂).mpr fun w => (hd₁ w).trans (hd₂ w).symm
  subst hs hd; exact (hExt p₁ p₂).mpr fun w => (hp₁ w).trans (hp₂ w).symm

private lemma exIsWO :
    ∃ φWO : SetTheorySemisentence 2,
      ∀ (V : Type) (mem : V → V → Prop) (X R : V),
        exEv.choose mem ![X, R] Empty.elim φWO ↔
          (∀ q, mem q R → ∃ a b, mem a X ∧ mem b X ∧
            exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
          (∀ a b, mem a X → mem b X →
            ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
               (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) ∧
          (∀ W, (∀ w, mem w W → mem w X) → (∃ w, mem w W) →
            ∃ m, mem m W ∧ ∀ y, mem y W → y ≠ m →
              ∃ q, mem q R ∧ exEv.choose mem ![q, m, y] Empty.elim SetTheory.kpair.dfn) := by
  let cDom : SetTheorySemisentence 2 :=
    Semiformula.ballMem #1
      (Semiformula.bexsMem #1
        (Semiformula.bexsMem #2 (Rew.bind ![#2, #1, #0] Empty.elim ▹ SetTheory.kpair.dfn)))
  let cAsym : SetTheorySemisentence 2 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #1
      (∼((Semiformula.bexsMem #3 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #3 (Rew.bind ![#0, #1, #2] Empty.elim ▹ SetTheory.kpair.dfn)))))
  let cMin : SetTheorySemisentence 2 :=
    ∀¹ ((Rew.bind ![#0, #1] Empty.elim ▹ isSubsetOf) 🡒
      ((Rew.bind ![#0] Empty.elim ▹ isNonempty) 🡒
        Semiformula.bexsMem #0
          (Semiformula.ballMem #1
            ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
             (Semiformula.bexsMem #4 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn))))))
  refine ⟨cDom ⋏ (cAsym ⋏ cMin), fun V mem X R => ?_⟩
  rw [ev_and, ev_and]; refine and_congr ?_ (and_congr ?_ ?_)
  · dsimp only [cDom]; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun q => imp_congr Iff.rfl ?_
    rw [ev_bexsMem, tv_bvar]; refine exists_congr fun a => ?_
    rw [ev_bexsMem, tv_bvar]
    constructor
    · rintro ⟨ha, b, hb, hk⟩; rw [ev_rew] at hk
      exact ⟨b, ha, hb, (ev_congr mem SetTheory.kpair.dfn
        (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)).mp hk⟩
    · rintro ⟨b, ha, hb, hk⟩; refine ⟨ha, b, hb, ?_⟩; rw [ev_rew]
      exact (ev_congr mem SetTheory.kpair.dfn
        (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)).mpr hk
  · dsimp only [cAsym]; rw [ev_ballMem, tv_bvar]
    have hstep : ∀ a, mem a X → (exEv.choose mem (a :> ![X, R]) Empty.elim
        (Semiformula.ballMem #1
          (∼((Semiformula.bexsMem #3 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
             (Semiformula.bexsMem #3 (Rew.bind ![#0, #1, #2] Empty.elim ▹ SetTheory.kpair.dfn))))) ↔
        ∀ b, mem b X → ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
          (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) := by
      intro a _; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_neg, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar]
      refine not_congr (and_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (exists_congr fun q => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    exact ⟨fun h a b ha hb => (hstep a ha).mp (h a ha) b hb,
      fun h a ha => (hstep a ha).mpr fun b hb => h a b ha hb⟩
  · dsimp only [cMin]; rw [ev_all]; refine forall_congr' fun W => ?_
    rw [ev_imp, ev_imp, ev_rew, ev_rew, ev_bexsMem, tv_bvar]
    have hSub : exEv.choose mem (fun i => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSubsetOf ↔
        ∀ w, mem w W → mem w X := by
      have he1 : (fun i : Fin 2 => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![W, X] := by
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      have hε1 : (fun w : Empty => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
      refine forall_congr' fun w => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hNe : exEv.choose mem (fun i => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim #i))
        (fun w => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) isNonempty ↔
        ∃ w, mem w W := by
      have he1 : (fun i : Fin 1 => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim #i)) = ![W] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isNonempty; rw [ev_exs]; refine exists_congr fun w => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
    rw [hSub, hNe]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun m => and_congr Iff.rfl ?_))
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [ev_or, ev_eq_op, tv_bvar, tv_bvar]
    change (y = m ∨ _) ↔ _
    have hne_or : ∀ Q : Prop, (y = m ∨ Q) ↔ (y ≠ m → Q) := fun Q => by tauto
    rw [hne_or]; refine imp_congr Iff.rfl ?_
    rw [ev_bexsMem, tv_bvar]; refine exists_congr fun q => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)

private lemma exLAttempt (φOp : SetTheorySemisentence 4) :
    ∃ φAtt : SetTheorySemisentence 3,
      ∀ (V : Type) (mem : V → V → Prop) (fL fR α : V),
        exEv.choose mem ![fL, fR, α] Empty.elim φAtt ↔
          (∀ e, (∀ y, ¬ mem y e) →
            (∃ p, mem p fL ∧ exEv.choose mem ![p, e, e] Empty.elim SetTheory.kpair.dfn) ∧
            (∃ q, mem q fR ∧ exEv.choose mem ![q, e, e] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ β, mem β α → ∀ β', (∀ z, mem z β' ↔ z = β ∨ mem z β) →
            ∀ X R,
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X] Empty.elim SetTheory.kpair.dfn) →
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R] Empty.elim SetTheory.kpair.dfn) →
              ∀ Y R', exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
                (∃ p', mem p' fL ∧ exEv.choose mem ![p', β', Y] Empty.elim SetTheory.kpair.dfn) ∧
                (∃ q', mem q' fR ∧ exEv.choose mem ![q', β', R'] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ lam, (lam = α ∨ mem lam α) →
            exEv.choose mem ![lam] Empty.elim exIsLimit.choose →
            ∀ UL UR,
              (∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ X,
                (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X] Empty.elim SetTheory.kpair.dfn) ∧ mem z X) →
              (∀ z, mem z UR ↔ ∃ β, mem β lam ∧ ∃ R,
                (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R] Empty.elim SetTheory.kpair.dfn) ∧ mem z R) →
              (∃ p, mem p fL ∧ exEv.choose mem ![p, lam, UL] Empty.elim SetTheory.kpair.dfn) ∧
              (∃ q, mem q fR ∧ exEv.choose mem ![q, lam, UR] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ β, (β = α ∨ mem β α) →
            (∀ X₁ X₂,
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X₁] Empty.elim SetTheory.kpair.dfn) →
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X₂] Empty.elim SetTheory.kpair.dfn) → X₁ = X₂) ∧
            (∀ R₁ R₂,
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R₁] Empty.elim SetTheory.kpair.dfn) →
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R₂] Empty.elim SetTheory.kpair.dfn) → R₁ = R₂)) := by
  let cZero : SetTheorySemisentence 3 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ isEmpty) 🡒
      ((Semiformula.bexsMem #1 (Rew.bind ![#0, #1, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (Semiformula.bexsMem #2 (Rew.bind ![#0, #1, #1] Empty.elim ▹ SetTheory.kpair.dfn))))
  let cSucc : SetTheorySemisentence 3 :=
    Semiformula.ballMem #2
      (∀¹ ((Rew.bind ![#0, #1] Empty.elim ▹ isSucc) 🡒
        ∀¹ (∀¹ ((Semiformula.bexsMem #4 (Rew.bind ![#0, #4, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
          (Semiformula.bexsMem #5 (Rew.bind ![#0, #4, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
          ∀¹ (∀¹ ((Rew.bind ![#3, #2, #1, #0] Empty.elim ▹ φOp) 🡒
            ((Semiformula.bexsMem #6 (Rew.bind ![#0, #5, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
             (Semiformula.bexsMem #7 (Rew.bind ![#0, #5, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))))
  let cLim : SetTheorySemisentence 3 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3])) 🡒
      (Rew.bind ![#0] Empty.elim ▹ exIsLimit.choose) 🡒
      ∀¹ (∀¹ (
        (∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]) 🡘
          Semiformula.bexsMem #3
            (∃¹ ((Semiformula.bexsMem #6 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
                 Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #0])))) 🡒
        (∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]) 🡘
          Semiformula.bexsMem #3
            (∃¹ ((Semiformula.bexsMem #7 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
                 Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #0])))) 🡒
        ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn))))))
  let cUniq : SetTheorySemisentence 3 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3])) 🡒
      ((∀¹ (∀¹ ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0]))) ⋏
       (∀¹ (∀¹ ((Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0])))))
  refine ⟨cZero ⋏ (cSucc ⋏ (cLim ⋏ cUniq)), fun V mem fL fR α => ?_⟩
  rw [ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · dsimp only [cZero]; rw [ev_all]; refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    have hEmp : exEv.choose mem (fun i => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim #i))
        (fun w => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) isEmpty ↔
        ∀ y, ¬ mem y e := by
      have he1 : (fun i : Fin 1 => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim #i)) = ![e] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    rw [hEmp]
    refine imp_congr Iff.rfl (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cSucc]; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun β' => ?_
    rw [ev_imp, ev_rew]
    have hSc : exEv.choose mem (fun i => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSucc ↔
        ∀ z, mem z β' ↔ z = β ∨ mem z β := by
      have he1 : (fun i : Fin 2 => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![β', β] := by
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      have hε1 : (fun w : Empty => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl
    rw [hSc]; refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) ?_)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun Y => ?_
      rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
      refine imp_congr
        (ev_congr mem φOp (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
        (and_congr (exists_congr fun p' => and_congr Iff.rfl ?_) (exists_congr fun q' => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cLim]; rw [ev_all]; refine forall_congr' fun lam => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, ev_imp, ev_rew]
    refine imp_congr Iff.rfl (imp_congr
      (ev_congr mem exIsLimit.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)) ?_)
    rw [ev_all]; refine forall_congr' fun UL => ?_
    rw [ev_all]; refine forall_congr' fun UR => ?_
    rw [ev_imp, ev_imp, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr ?_ (imp_congr ?_ (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_)))
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun X => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      refine and_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun R => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      refine and_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cUniq]; rw [ev_all]; refine forall_congr' fun β => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, ev_and]
    refine imp_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ev_all]; refine forall_congr' fun X₁ => ?_
      rw [ev_all]; refine forall_congr' fun X₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun R₁ => ?_
      rw [ev_all]; refine forall_congr' fun R₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)

private lemma exTransfiniteL (φOp : SetTheorySemisentence 4) :
    ∃ φVal : SetTheorySemisentence 3,
      ∀ (V : Type) (mem : V → V → Prop),
        (∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) →
        (∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp) →
        (∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
          ∃! p : V × V, exEv.choose mem ![α, p.1, p.2] Empty.elim φVal) ∧
        (∀ e X R : V, (∀ z, ¬ mem z e) → exEv.choose mem ![e, X, R] Empty.elim φVal →
          (∀ z, ¬ mem z X) ∧ (∀ z, ¬ mem z R)) ∧
        (∀ β β' X R Y R' : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose →
          (∀ z, mem z β' ↔ z = β ∨ mem z β) →
          exEv.choose mem ![β, X, R] Empty.elim φVal →
          exEv.choose mem ![β', Y, R'] Empty.elim φVal →
          exEv.choose mem ![X, R, Y, R'] Empty.elim φOp) ∧
        (∀ lam X R : V, exEv.choose mem ![lam] Empty.elim exIsOrd.choose →
          exEv.choose mem ![lam] Empty.elim exIsLimit.choose →
          exEv.choose mem ![lam, X, R] Empty.elim φVal →
          (∀ z, mem z X ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem z A) ∧
          (∀ q, mem q R ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem q B)) := by
  let φAtt := (exLAttempt φOp).choose
  let φVal : SetTheorySemisentence 3 := -- ![α, X, R]
    ∃¹ (∃¹ ((Rew.bind ![#1, #0, #2] Empty.elim ▹ φAtt) ⋏
      ((Semiformula.bexsMem #1 (Rew.bind ![#0, #3, #4] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (Semiformula.bexsMem #0 (Rew.bind ![#0, #3, #5] Empty.elim ▹ SetTheory.kpair.dfn)))))
  have hVal_iff : ∀ (V : Type) (mem : V → V → Prop) (α X R : V),
      exEv.choose mem ![α, X, R] Empty.elim φVal ↔
        ∃ fL fR : V, exEv.choose mem ![fL, fR, α] Empty.elim φAtt ∧
          (∃ p, mem p fL ∧ exEv.choose mem ![p, α, X] Empty.elim SetTheory.kpair.dfn) ∧
          (∃ q, mem q fR ∧ exEv.choose mem ![q, α, R] Empty.elim SetTheory.kpair.dfn) := by
    intro V mem α X R; dsimp only [φVal]
    rw [ev_exs]; refine exists_congr fun fL => ?_
    rw [ev_exs]; refine exists_congr fun fR => ?_
    rw [ev_and, ev_and, ev_rew, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine and_congr
      (ev_congr mem φAtt (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_) (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  -- Formula φIndAtt(α): ∃ X R, φVal(α, X, R) ∧ ∀ fL' fR', φAtt(fL', fR', α) → ...
  let φIndAtt : SetTheorySemisentence 1 :=
    ∃¹ (∃¹ ( -- R:#0, X:#1, α:#2
      (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
      (∀¹ (∀¹ ((Rew.bind ![#1, #0, #4] Empty.elim ▹ φAtt) 🡒
        ((Semiformula.bexsMem #1 (Rew.bind ![#0, #5, #4] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #0 (Rew.bind ![#0, #5, #3] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (∀¹ ((Semiformula.bexsMem #2 (Rew.bind ![#0, #6, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
           Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #4])) ⋏
         (∀¹ ((Semiformula.bexsMem #1 (Rew.bind ![#0, #6, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
           Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]))))))))
  have hInd_iff : ∀ (V : Type) (mem : V → V → Prop) (α : V),
      exEv.choose mem ![α] Empty.elim φIndAtt ↔
        ∃ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal ∧
          ∀ fL' fR' : V, exEv.choose mem ![fL', fR', α] Empty.elim φAtt →
            (∃ p, mem p fL' ∧ exEv.choose mem ![p, α, X] Empty.elim SetTheory.kpair.dfn) ∧
            (∃ q, mem q fR' ∧ exEv.choose mem ![q, α, R] Empty.elim SetTheory.kpair.dfn) ∧
            (∀ X', (∃ p, mem p fL' ∧ exEv.choose mem ![p, α, X'] Empty.elim SetTheory.kpair.dfn) → X' = X) ∧
            (∀ R', (∃ q, mem q fR' ∧ exEv.choose mem ![q, α, R'] Empty.elim SetTheory.kpair.dfn) → R' = R) := by
    intro V mem α; dsimp only [φIndAtt]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_rew]
    refine and_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_all]; refine forall_congr' fun fL' => ?_
    rw [ev_all]; refine forall_congr' fun fR' => ?_
    rw [ev_imp, ev_rew, ev_and, ev_and, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr
      (ev_congr mem φAtt (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (and_congr (exists_congr fun q => and_congr Iff.rfl ?_) (and_congr ?_ ?_)))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun X' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  refine ⟨φVal, fun V mem hZF hFunc => ?_⟩
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  have hRestrict : ∀ {fL fR α β : V}, exEv.choose mem ![α] Empty.elim exIsOrd.choose → mem β α →
      exEv.choose mem ![fL, fR, α] Empty.elim φAtt →
      exEv.choose mem ![fL, fR, β] Empty.elim φAtt := by
    intro fL fR α β hαOrd hβα hAtt
    have hαTr := ((exIsOrd.choose_spec V mem α).mp hαOrd).1
    obtain ⟨hZ, hS, hL, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR α).mp hAtt
    rw [(exLAttempt φOp).choose_spec]
    refine ⟨hZ, fun γ hγβ => hS γ (hαTr β hβα γ hγβ), fun lam hlam => ?_, fun γ hγ => ?_⟩
    · exact hL lam (Or.inr (by rcases hlam with rfl | h; exact hβα; exact hαTr β hβα lam h))
    · exact hU γ (Or.inr (by rcases hγ with rfl | h; exact hβα; exact hαTr β hβα γ h))
  -- Prove φIndAtt holds for all ordinals α
  have hAllInd : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] Empty.elim φIndAtt := by
    have hEmb : ∀ γ : V, exEv.choose mem ![γ] (fun _ : ℕ => eV) (Rew.emb ▹ φIndAtt) ↔
        exEv.choose mem ![γ] Empty.elim φIndAtt := fun γ => by
      rw [ev_rew]
      exact ev_congr mem φIndAtt (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)
    intro α hα
    refine (hEmb α).mp (ord_trans_ind hZF (Rew.emb ▹ φIndAtt) (fun _ => eV) ?_ α hα)
    intro β hβOrd ih_raw
    have ih : ∀ γ : V, mem γ β → exEv.choose mem ![γ] Empty.elim φIndAtt := fun γ hγ => (hEmb γ).mp (ih_raw γ hγ)
    refine (hEmb β).mpr ?_
    have hβTr := ((exIsOrd.choose_spec V mem β).mp hβOrd).1
    -- Uniqueness of φVal at any γ ∈ β
    have hValUniqLt : ∀ {γ X₁ R₁ X₂ R₂ : V}, mem γ β →
        exEv.choose mem ![γ, X₁, R₁] Empty.elim φVal →
        exEv.choose mem ![γ, X₂, R₂] Empty.elim φVal → X₁ = X₂ ∧ R₁ = R₂ := by
      intro γ X₁ R₁ X₂ R₂ hγ h1 h2
      obtain ⟨X0, R0, _, hAll⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
      obtain ⟨fL1, fR1, hA1, hp1, hq1⟩ := (hVal_iff V mem γ X₁ R₁).mp h1
      obtain ⟨fL2, fR2, hA2, hp2, hq2⟩ := (hVal_iff V mem γ X₂ R₂).mp h2
      exact ⟨(hAll fL1 fR1 hA1).2.2.1 X₁ hp1 ▸ (hAll fL2 fR2 hA2).2.2.1 X₂ hp2 ▸ rfl,
             (hAll fL1 fR1 hA1).2.2.2 R₁ hq1 ▸ (hAll fL2 fR2 hA2).2.2.2 R₂ hq2 ▸ rfl⟩
    -- Build gL = {⟨γ, X_γ⟩ | γ ∈ β} and gR = {⟨γ, R_γ⟩ | γ ∈ β} via zf_rep on β
    let φPL : SetTheorySemiproposition 2 := -- ![γ, p], &0 = β
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                (Rew.bind ![#3, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    let φPR : SetTheorySemiproposition 2 := -- ![γ, q], &0 = β
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                (Rew.bind ![#3, #2, #0] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hPL_iff : ∀ γ p : V, exEv.choose mem ![γ, p] (fun _ => β) φPL ↔
        (mem γ β ∧ ∃ X R, exEv.choose mem ![γ, X, R] Empty.elim φVal ∧
          exEv.choose mem ![p, γ, X] Empty.elim SetTheory.kpair.dfn) ∨
        (¬ mem γ β ∧ ∀ y, ¬ mem y p) := by
      intro γ p; dsimp only [φPL]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, p] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![p] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, p] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hPR_iff : ∀ γ q : V, exEv.choose mem ![γ, q] (fun _ => β) φPR ↔
        (mem γ β ∧ ∃ X R, exEv.choose mem ![γ, X, R] Empty.elim φVal ∧
          exEv.choose mem ![q, γ, R] Empty.elim SetTheory.kpair.dfn) ∨
        (¬ mem γ β ∧ ∀ y, ¬ mem y q) := by
      intro γ q; dsimp only [φPR]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, q] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![q] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, q] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncPL : ∀ γ : V, ∃! p : V, exEv.choose mem ![γ, p] (fun _ => β) φPL := by
      intro γ
      by_cases hγ : mem γ β
      · obtain ⟨X, R, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
        obtain ⟨p, hpk⟩ := kpair_exists hZF γ X
        refine ⟨p, (hPL_iff γ p).mpr (Or.inl ⟨hγ, X, R, hV, hpk⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨_, X', R', hV', hp'k⟩ | ⟨hno, _⟩
        · obtain ⟨hXeq, _⟩ := hValUniqLt hγ hV' hV; subst hXeq; exact kpair_uniq hZF hp'k hpk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨hyes, _⟩ | ⟨_, hp'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt p' eV).mpr fun w => ⟨fun h => False.elim (hp'emp w h), fun h => False.elim (heV w h)⟩
    have hFuncPR : ∀ γ : V, ∃! q : V, exEv.choose mem ![γ, q] (fun _ => β) φPR := by
      intro γ
      by_cases hγ : mem γ β
      · obtain ⟨X, R, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
        obtain ⟨q, hqk⟩ := kpair_exists hZF γ R
        refine ⟨q, (hPR_iff γ q).mpr (Or.inl ⟨hγ, X, R, hV, hqk⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨_, X', R', hV', hq'k⟩ | ⟨hno, _⟩
        · obtain ⟨_, hReq⟩ := hValUniqLt hγ hV' hV; subst hReq; exact kpair_uniq hZF hq'k hqk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨hyes, _⟩ | ⟨_, hq'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt q' eV).mpr fun w => ⟨fun h => False.elim (hq'emp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨gL, hgL_raw⟩ := zf_rep hZF φPL (fun _ => β) hFuncPL β
    obtain ⟨gR, hgR_raw⟩ := zf_rep hZF φPR (fun _ => β) hFuncPR β
    have hgL_iff : ∀ p : V, mem p gL ↔ ∃ γ, mem γ β ∧ ∃ X R,
        exEv.choose mem ![γ, X, R] Empty.elim φVal ∧ exEv.choose mem ![p, γ, X] Empty.elim SetTheory.kpair.dfn := by
      intro p; rw [hgL_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1, h2⟩ => by rcases (hPL_iff γ p).mp h2 with ⟨_, h⟩ | ⟨hno, _⟩; exact ⟨h1, h⟩; exact False.elim (hno h1),
             fun ⟨h1, h2⟩ => ⟨h1, (hPL_iff γ p).mpr (Or.inl ⟨h1, h2⟩)⟩⟩
    have hgR_iff : ∀ q : V, mem q gR ↔ ∃ γ, mem γ β ∧ ∃ X R,
        exEv.choose mem ![γ, X, R] Empty.elim φVal ∧ exEv.choose mem ![q, γ, R] Empty.elim SetTheory.kpair.dfn := by
      intro q; rw [hgR_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1, h2⟩ => by rcases (hPR_iff γ q).mp h2 with ⟨_, h⟩ | ⟨hno, _⟩; exact ⟨h1, h⟩; exact False.elim (hno h1),
             fun ⟨h1, h2⟩ => ⟨h1, (hPR_iff γ q).mpr (Or.inl ⟨h1, h2⟩)⟩⟩
    -- Determine (Xβ, Rβ) by ord_cases β, then build (fL, fR) = (gL ∪ {⟨β, Xβ⟩}, gR ∪ {⟨β, Rβ⟩})
    have hXR_ex : ∃ Xβ Rβ : V,
        ((∀ z, ¬ mem z β) → Xβ = eV ∧ Rβ = eV) ∧
        (∀ γ, mem γ β → (∀ z, mem z β ↔ z = γ ∨ mem z γ) → ∀ Xγ Rγ,
          exEv.choose mem ![γ, Xγ, Rγ] Empty.elim φVal → exEv.choose mem ![Xγ, Rγ, Xβ, Rβ] Empty.elim φOp) ∧
        (exEv.choose mem ![β] Empty.elim exIsLimit.choose →
          (∀ z, mem z Xβ ↔ ∃ γ, mem γ β ∧ ∃ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem z A) ∧
          (∀ q, mem q Rβ ↔ ∃ γ, mem γ β ∧ ∃ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem q B)) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ₀, hγ₀β, hβSucc⟩ | hLim
      · refine ⟨eV, eV, fun _ => ⟨rfl, rfl⟩, fun γ hγ => False.elim (hEmp γ hγ), fun hl => ?_⟩
        obtain ⟨⟨z, hz⟩, _⟩ := (exIsLimit.choose_spec V mem β).mp hl
        exact False.elim (hEmp z hz)
      · obtain ⟨X₀, R₀, hV₀, _⟩ := (hInd_iff V mem γ₀).mp (ih γ₀ hγ₀β)
        obtain ⟨⟨Xβ, Rβ⟩, hOp₀, _⟩ := hFunc X₀ R₀
        refine ⟨Xβ, Rβ, fun he => False.elim (he γ₀ hγ₀β), ?_, fun hl => ?_⟩
        · intro γ hγβ hSucc Xγ Rγ hVγ
          have hγeq : γ = γ₀ := by
            rcases ord_trichotomy hZF γ γ₀ (ord_mem hβOrd hγβ) (ord_mem hβOrd hγ₀β) with rfl | h1 | h2
            · rfl
            · rcases (hSucc γ₀).mp hγ₀β with rfl | h2
              · rfl
              · exact False.elim (no_two_cycle hZF h1 h2)
            · rcases (hβSucc γ).mp hγβ with rfl | h1
              · rfl
              · exact False.elim (no_two_cycle hZF h2 h1)
          subst hγeq
          obtain ⟨hXeq, hReq⟩ := hValUniqLt hγ₀β hVγ hV₀
          subst hXeq hReq; exact hOp₀
        · obtain ⟨_, hlim⟩ := (exIsLimit.choose_spec V mem β).mp hl
          obtain ⟨δ, hδβ, hδSucc⟩ := hlim γ₀ hγ₀β
          rcases (hβSucc δ).mp hδβ with rfl | hδγ₀
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ₀ ((hδSucc γ₀).mpr (Or.inl rfl)))
      · -- Limit case: build UL = ⋃ {X_γ | γ ∈ β}, UR = ⋃ {R_γ | γ ∈ β} via zf_rep + zf_union
        let φUL : SetTheorySemiproposition 2 := -- ![γ, A], &0 = β
          ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
            (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal))) ⋎
          ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
            (Rew.bind ![#1] Empty.elim ▹ isEmpty))
        let φUR : SetTheorySemiproposition 2 := -- ![γ, B], &0 = β
          ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
            (∃¹ (Rew.bind ![#1, #0, #2] Empty.elim ▹ φVal))) ⋎
          ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
            (Rew.bind ![#1] Empty.elim ▹ isEmpty))
        have hUL_iff : ∀ γ A : V, exEv.choose mem ![γ, A] (fun _ => β) φUL ↔
            (mem γ β ∧ ∃ B, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ β ∧ ∀ y, ¬ mem y A) := by
          intro γ A; dsimp only [φUL]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
            exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
          · rw [ev_rew]
            have he1 : (fun i : Fin 1 => exTv.choose ![γ, A] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![A] := by
              funext i; fin_cases i; exact tv_bvar _ _ 1
            have hε1 : (fun w : Empty => exTv.choose ![γ, A] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
              funext w; exact w.elim
            rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
        have hUR_iff : ∀ γ B : V, exEv.choose mem ![γ, B] (fun _ => β) φUR ↔
            (mem γ β ∧ ∃ A, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ β ∧ ∀ y, ¬ mem y B) := by
          intro γ B; dsimp only [φUR]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
            exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
          · rw [ev_rew]
            have he1 : (fun i : Fin 1 => exTv.choose ![γ, B] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![B] := by
              funext i; fin_cases i; exact tv_bvar _ _ 1
            have hε1 : (fun w : Empty => exTv.choose ![γ, B] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
              funext w; exact w.elim
            rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
        have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose mem ![γ, A] (fun _ => β) φUL := by
          intro γ
          by_cases hγ : mem γ β
          · obtain ⟨A, B, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
            refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ, B, hV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨_, B', hV'⟩ | ⟨hno, _⟩
            · exact (hValUniqLt hγ hV' hV).1
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
        have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose mem ![γ, B] (fun _ => β) φUR := by
          intro γ
          by_cases hγ : mem γ β
          · obtain ⟨A, B, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
            refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ, A, hV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨_, A', hV'⟩ | ⟨hno, _⟩
            · exact (hValUniqLt hγ hV' hV).2
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
        obtain ⟨CL, hCL⟩ := zf_rep hZF φUL (fun _ => β) hF_UL β
        obtain ⟨CR, hCR⟩ := zf_rep hZF φUR (fun _ => β) hF_UR β
        obtain ⟨UL, hUL⟩ := zf_union hZF CL
        obtain ⟨UR, hUR⟩ := zf_union hZF CR
        refine ⟨UL, UR, fun he => ?_, fun γ hγβ hSucc => ?_, fun _ => ⟨?_, ?_⟩⟩
        · obtain ⟨⟨z, hz⟩, _⟩ := (exIsLimit.choose_spec V mem β).mp hLim
          exact False.elim (he z hz)
        · obtain ⟨_, hlim⟩ := (exIsLimit.choose_spec V mem β).mp hLim
          obtain ⟨δ, hδβ, hδSucc⟩ := hlim γ hγβ
          rcases (hSucc δ).mp hδβ with rfl | hδγ
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ ((hδSucc γ).mpr (Or.inl rfl)))
        · intro z; rw [hUL]
          constructor
          · rintro ⟨A, hACL, hzA⟩
            obtain ⟨γ, hγβ, hU⟩ := (hCL A).mp hACL
            rcases (hUL_iff γ A).mp hU with ⟨_, B, hV⟩ | ⟨hno, _⟩
            · exact ⟨γ, hγβ, A, B, hV, hzA⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ, hγβ, A, B, hV, hzA⟩
            exact ⟨A, (hCL A).mpr ⟨γ, hγβ, (hUL_iff γ A).mpr (Or.inl ⟨hγβ, B, hV⟩)⟩, hzA⟩
        · intro q; rw [hUR]
          constructor
          · rintro ⟨B, hBCR, hqB⟩
            obtain ⟨γ, hγβ, hU⟩ := (hCR B).mp hBCR
            rcases (hUR_iff γ B).mp hU with ⟨_, A, hV⟩ | ⟨hno, _⟩
            · exact ⟨γ, hγβ, A, B, hV, hqB⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ, hγβ, A, B, hV, hqB⟩
            exact ⟨B, (hCR B).mpr ⟨γ, hγβ, (hUR_iff γ B).mpr (Or.inl ⟨hγβ, A, hV⟩)⟩, hqB⟩
    obtain ⟨Xβ, Rβ, hAtZero, hAtSucc, hAtLim⟩ := hXR_ex
    obtain ⟨pβ, hpβ⟩ := kpair_exists hZF β Xβ
    obtain ⟨qβ, hqβ⟩ := kpair_exists hZF β Rβ
    obtain ⟨fL, hfL⟩ := exists_insert hZF pβ gL
    obtain ⟨fR, hfR⟩ := exists_insert hZF qβ gR
    have hfL_lt : ∀ γ u : V, mem γ β →
        ((∃ p, mem p fL ∧ exEv.choose mem ![p, γ, u] Empty.elim SetTheory.kpair.dfn) ↔
         ∃ R, exEv.choose mem ![γ, u, R] Empty.elim φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨p, hpfL, hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpβ).1 ▸ hγβ))
        · obtain ⟨γ', _, X', R', hV', hpk'⟩ := (hgL_iff p).mp hpgL
          obtain ⟨h1, h2⟩ := kpair_inj hZF hpk hpk'; subst h1 h2; exact ⟨R', hV'⟩
      · rintro ⟨R, hV⟩
        obtain ⟨p, hpk⟩ := kpair_exists hZF γ u
        exact ⟨p, (hfL p).mpr (Or.inr ((hgL_iff p).mpr ⟨γ, hγβ, u, R, hV, hpk⟩)), hpk⟩
    have hfR_lt : ∀ γ u : V, mem γ β →
        ((∃ q, mem q fR ∧ exEv.choose mem ![q, γ, u] Empty.elim SetTheory.kpair.dfn) ↔
         ∃ X, exEv.choose mem ![γ, X, u] Empty.elim φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨q, hqfR, hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqβ).1 ▸ hγβ))
        · obtain ⟨γ', _, X', R', hV', hqk'⟩ := (hgR_iff q).mp hqgR
          obtain ⟨h1, h2⟩ := kpair_inj hZF hqk hqk'; subst h1 h2; exact ⟨X', hV'⟩
      · rintro ⟨X, hV⟩
        obtain ⟨q, hqk⟩ := kpair_exists hZF γ u
        exact ⟨q, (hfR q).mpr (Or.inr ((hgR_iff q).mpr ⟨γ, hγβ, X, u, hV, hqk⟩)), hqk⟩
    have hfL_eq : ∀ u : V, (∃ p, mem p fL ∧ exEv.choose mem ![p, β, u] Empty.elim SetTheory.kpair.dfn) ↔ u = Xβ := by
      intro u
      constructor
      · rintro ⟨p, hpfL, hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact (kpair_inj hZF hpk hpβ).2
        · obtain ⟨γ', hγ'β, _, _, _, hpk'⟩ := (hgL_iff p).mp hpgL
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨pβ, (hfL pβ).mpr (Or.inl rfl), hpβ⟩
    have hfR_eq : ∀ u : V, (∃ q, mem q fR ∧ exEv.choose mem ![q, β, u] Empty.elim SetTheory.kpair.dfn) ↔ u = Rβ := by
      intro u
      constructor
      · rintro ⟨q, hqfR, hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact (kpair_inj hZF hqk hqβ).2
        · obtain ⟨γ', hγ'β, _, _, _, hqk'⟩ := (hgR_iff q).mp hqgR
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨qβ, (hfR qβ).mpr (Or.inl rfl), hqβ⟩
    -- Verify φAtt(fL, fR, β)
    have hAtt_f : exEv.choose mem ![fL, fR, β] Empty.elim φAtt := by
      rw [(exLAttempt φOp).choose_spec]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        have heOrd : exEv.choose mem ![e] Empty.elim exIsOrd.choose := ord_empty he
        rcases ord_trichotomy hZF e β heOrd hβOrd with rfl | heβ | hβe
        · obtain ⟨hX, hR⟩ := hAtZero he
          have heEq : e = eV := (hExt e eV).mpr fun z => ⟨fun h => False.elim (he z h), fun h => False.elim (heV z h)⟩
          exact ⟨(hfL_eq e).mpr (heEq.trans hX.symm), (hfR_eq e).mpr (heEq.trans hR.symm)⟩
        · obtain ⟨X0, R0, hV0, _⟩ := (hInd_iff V mem e).mp (ih e heβ)
          obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem e X0 R0).mp hV0
          obtain ⟨hZ0, _, _, hU0⟩ := ((exLAttempt φOp).choose_spec V mem fL0 fR0 e).mp hA0
          obtain ⟨hpe, hqe⟩ := hZ0 e he
          have hXe : X0 = e := (hU0 e (Or.inl rfl)).1 X0 e hp0 hpe
          have hRe : R0 = e := (hU0 e (Or.inl rfl)).2 R0 e hq0 hqe
          rw [hXe, hRe] at hV0
          exact ⟨(hfL_lt e e heβ).mpr ⟨e, hV0⟩, (hfR_lt e e heβ).mpr ⟨e, hV0⟩⟩
        · exact False.elim (he β hβe)
      · intro γ hγβ γ' hγ' X R hpX hqR Y R' hOp
        obtain ⟨R1, hV1⟩ := (hfL_lt γ X hγβ).mp hpX
        obtain ⟨X1, hV2⟩ := (hfR_lt γ R hγβ).mp hqR
        have hR1R : R1 = R := (hValUniqLt hγβ hV1 hV2).2; subst hR1R
        have hγ'Ord : exEv.choose mem ![γ'] Empty.elim exIsOrd.choose := ord_succ (ord_mem hβOrd hγβ) hγ'
        have hγ'sub : ∀ z, mem z γ' → mem z β := fun z hz => by
          rcases (hγ' z).mp hz with rfl | hzγ; exact hγβ; exact hβTr γ hγβ z hzγ
        rcases ord_subset_le hZF hγ'Ord hβOrd hγ'sub with rfl | hγ'β
        · have hOpβ := hAtSucc γ hγβ hγ' X R1 hV1
          obtain ⟨⟨Y0, R0⟩, hOp0, hOpU⟩ := hFunc X R1
          have h1 : (Y, R') = (Y0, R0) := hOpU (Y, R') hOp
          have h2 : (Xβ, Rβ) = (Y0, R0) := hOpU (Xβ, Rβ) hOpβ
          have hYeq : Y = Xβ := congrArg Prod.fst (h1.trans h2.symm)
          have hReq : R' = Rβ := congrArg Prod.snd (h1.trans h2.symm)
          exact ⟨(hfL_eq Y).mpr hYeq, (hfR_eq R').mpr hReq⟩
        · obtain ⟨X', R'', hV', _⟩ := (hInd_iff V mem γ').mp (ih γ' hγ'β)
          obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem γ' X' R'').mp hV'
          have hA'γ : exEv.choose mem ![fL', fR', γ] Empty.elim φAtt :=
            hRestrict hγ'Ord ((hγ' γ).mpr (Or.inl rfl)) hA'
          obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
          obtain ⟨hXX0, hRR0⟩ := hValUniqLt hγβ hV1 hV0; subst hXX0 hRR0
          obtain ⟨hpγ, hqγ, _, _⟩ := hAll0 fL' fR' hA'γ
          obtain ⟨_, hS', _, hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' γ').mp hA'
          obtain ⟨hpY, hqR'⟩ := hS' γ ((hγ' γ).mpr (Or.inl rfl)) γ' hγ' X R1 hpγ hqγ Y R' hOp
          have hYeq : Y = X' := (hU' γ' (Or.inl rfl)).1 Y X' hpY hp'
          have hReq : R' = R'' := (hU' γ' (Or.inl rfl)).2 R' R'' hqR' hq'
          subst hYeq hReq
          exact ⟨(hfL_lt γ' Y hγ'β).mpr ⟨R', hV'⟩, (hfR_lt γ' R' hγ'β).mpr ⟨Y, hV'⟩⟩
      · intro lam hlam hLimL UL UR hUL hUR
        rcases hlam with rfl | hlamβ
        · obtain ⟨hXβL, hRβL⟩ := hAtLim hLimL
          have hUL_eq : UL = Xβ := (hExt UL Xβ).mpr fun z => by
            rw [hUL z, hXβL z]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ, A, hpA, hzA⟩; obtain ⟨B, hV⟩ := (hfL_lt γ A hγ).mp hpA; exact ⟨hγ, A, B, hV, hzA⟩
            · rintro ⟨hγ, A, B, hV, hzA⟩; exact ⟨hγ, A, (hfL_lt γ A hγ).mpr ⟨B, hV⟩, hzA⟩
          have hUR_eq : UR = Rβ := (hExt UR Rβ).mpr fun q => by
            rw [hUR q, hRβL q]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ, B, hqB, hq⟩; obtain ⟨A, hV⟩ := (hfR_lt γ B hγ).mp hqB; exact ⟨hγ, A, B, hV, hq⟩
            · rintro ⟨hγ, A, B, hV, hq⟩; exact ⟨hγ, B, (hfR_lt γ B hγ).mpr ⟨A, hV⟩, hq⟩
          exact ⟨(hfL_eq UL).mpr hUL_eq, (hfR_eq UR).mpr hUR_eq⟩
        · obtain ⟨X', R', hV', _⟩ := (hInd_iff V mem lam).mp (ih lam hlamβ)
          obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem lam X' R').mp hV'
          have hlamOrd := ord_mem hβOrd hlamβ
          obtain ⟨_, _, hLim', hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' lam).mp hA'
          have hUL' : ∀ z, mem z UL ↔ ∃ γ, mem γ lam ∧ ∃ A,
              (∃ p, mem p fL' ∧ exEv.choose mem ![p, γ, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
            intro z; rw [hUL z]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam, A, hpA, hzA⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨B, hVγ⟩ := (hfL_lt γ A hγβ).mp hpA
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
              exact ⟨hγlam, A, (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).1, hzA⟩
            · rintro ⟨hγlam, A, hpA', hzA⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.1 A hpA'; subst hAX0
              exact ⟨hγlam, A, (hfL_lt γ A hγβ).mpr ⟨R0, hV0⟩, hzA⟩
          have hUR' : ∀ q, mem q UR ↔ ∃ γ, mem γ lam ∧ ∃ B,
              (∃ r, mem r fR' ∧ exEv.choose mem ![r, γ, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
            intro q; rw [hUR q]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam, B, hqB, hq⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨A, hVγ⟩ := (hfR_lt γ B hγβ).mp hqB
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
              exact ⟨hγlam, B, (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.1, hq⟩
            · rintro ⟨hγlam, B, hqB', hq⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.2 B hqB'; subst hBR0
              exact ⟨hγlam, B, (hfR_lt γ B hγβ).mpr ⟨X0, hV0⟩, hq⟩
          obtain ⟨hpUL, hqUR⟩ := hLim' lam (Or.inl rfl) hLimL UL UR hUL' hUR'
          have hUL_eq : UL = X' := (hU' lam (Or.inl rfl)).1 UL X' hpUL hp'
          have hUR_eq : UR = R' := (hU' lam (Or.inl rfl)).2 UR R' hqUR hq'
          subst hUL_eq hUR_eq
          exact ⟨(hfL_lt lam UL hlamβ).mpr ⟨UR, hV'⟩, (hfR_lt lam UR hlamβ).mpr ⟨UL, hV'⟩⟩
      · intro γ hγ
        rcases hγ with rfl | hγβ
        · exact ⟨fun X₁ X₂ h1 h2 => ((hfL_eq X₁).mp h1).trans ((hfL_eq X₂).mp h2).symm,
                 fun R₁ R₂ h1 h2 => ((hfR_eq R₁).mp h1).trans ((hfR_eq R₂).mp h2).symm⟩
        · exact ⟨fun X₁ X₂ h1 h2 =>
              let ⟨R₁, hV1⟩ := (hfL_lt γ X₁ hγβ).mp h1
              let ⟨R₂, hV2⟩ := (hfL_lt γ X₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).1,
            fun R₁ R₂ h1 h2 =>
              let ⟨X₁, hV1⟩ := (hfR_lt γ R₁ hγβ).mp h1
              let ⟨X₂, hV2⟩ := (hfR_lt γ R₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).2⟩
    -- Assemble φIndAtt(β)
    refine (hInd_iff V mem β).mpr ⟨Xβ, Rβ, (hVal_iff V mem β Xβ Rβ).mpr
      ⟨fL, fR, hAtt_f, (hfL_eq Xβ).mpr rfl, (hfR_eq Rβ).mpr rfl⟩, fun fL' fR' hAtt' => ?_⟩
    obtain ⟨hZ', hS', hL', hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' β).mp hAtt'
    have hMemβ : (∃ p, mem p fL' ∧ exEv.choose mem ![p, β, Xβ] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ q, mem q fR' ∧ exEv.choose mem ![q, β, Rβ] Empty.elim SetTheory.kpair.dfn) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ, hγβ, hβSucc⟩ | hLim
      · obtain ⟨hX, hR⟩ := hAtZero hEmp
        have hβe : β = eV := (hExt β eV).mpr fun z => ⟨fun h => False.elim (hEmp z h), fun h => False.elim (heV z h)⟩
        rw [hX, hR, ← hβe]; exact hZ' β hEmp
      · obtain ⟨Xγ, Rγ, hVγ, hAllγ⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
        obtain ⟨hpγ, hqγ, _, _⟩ := hAllγ fL' fR' (hRestrict hβOrd hγβ hAtt')
        exact hS' γ hγβ β hβSucc Xγ Rγ hpγ hqγ Xβ Rβ (hAtSucc γ hγβ hβSucc Xγ Rγ hVγ)
      · obtain ⟨hXβL, hRβL⟩ := hAtLim hLim
        have hUL' : ∀ z, mem z Xβ ↔ ∃ γ, mem γ β ∧ ∃ A,
            (∃ p, mem p fL' ∧ exEv.choose mem ![p, γ, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
          intro z; rw [hXβL z]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ, A, B, hVγ, hzA⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
            exact ⟨hγβ, A, (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).1, hzA⟩
          · rintro ⟨hγβ, A, hpA', hzA⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.1 A hpA'; subst hAX0
            exact ⟨hγβ, A, R0, hV0, hzA⟩
        have hUR' : ∀ q, mem q Rβ ↔ ∃ γ, mem γ β ∧ ∃ B,
            (∃ r, mem r fR' ∧ exEv.choose mem ![r, γ, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
          intro q; rw [hRβL q]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ, A, B, hVγ, hqB⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
            exact ⟨hγβ, B, (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.1, hqB⟩
          · rintro ⟨hγβ, B, hqB', hqB⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.2 B hqB'; subst hBR0
            exact ⟨hγβ, X0, B, hV0, hqB⟩
        exact hL' β (Or.inl rfl) hLim Xβ Rβ hUL' hUR'
    exact ⟨hMemβ.1, hMemβ.2,
      fun X' hX' => (hU' β (Or.inl rfl)).1 X' Xβ hX' hMemβ.1,
      fun R' hR' => (hU' β (Or.inl rfl)).2 R' Rβ hR' hMemβ.2⟩
  -- Derive the 4 properties from hAllInd
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Total unique value on Ord
    intro α hα
    obtain ⟨X, R, hV, hAll⟩ := (hInd_iff V mem α).mp (hAllInd α hα)
    refine ⟨(X, R), hV, fun ⟨X', R'⟩ hV' => ?_⟩
    obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem α X' R').mp hV'
    exact Prod.ext ((hAll fL' fR' hA').2.2.1 X' hp') ((hAll fL' fR' hA').2.2.2 R' hq')
  · -- (b) Zero equation
    intro e X R he hV
    obtain ⟨fL, fR, hA, hp, hq⟩ := (hVal_iff V mem e X R).mp hV
    obtain ⟨hZ, _, _, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR e).mp hA
    obtain ⟨hpe, hqe⟩ := hZ e he
    have hXe : X = e := (hU e (Or.inl rfl)).1 X e hp hpe
    have hRe : R = e := (hU e (Or.inl rfl)).2 R e hq hqe
    subst hXe hRe; exact ⟨he, he⟩
  · -- (c) Successor equation
    intro β β' X R Y R' hβ hβ' hVβ hVβ'
    have hβ'Ord : exEv.choose mem ![β'] Empty.elim exIsOrd.choose := ord_succ hβ hβ'
    obtain ⟨fL, fR, hA, hp', hq'⟩ := (hVal_iff V mem β' Y R').mp hVβ'
    have hAβ : exEv.choose mem ![fL, fR, β] Empty.elim φAtt := hRestrict hβ'Ord ((hβ' β).mpr (Or.inl rfl)) hA
    obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β hβ)
    obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem β X R).mp hVβ
    have hX : X = X0 := (hAll0 fL0 fR0 hA0).2.2.1 X hp0
    have hR : R = R0 := (hAll0 fL0 fR0 hA0).2.2.2 R hq0
    subst hX hR
    obtain ⟨hpβ, hqβ, _, _⟩ := hAll0 fL fR hAβ
    obtain ⟨⟨Y0, R0'⟩, hOp0, _⟩ := hFunc X R
    obtain ⟨_, hS, _, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR β').mp hA
    obtain ⟨hpY0, hqR0'⟩ := hS β ((hβ' β).mpr (Or.inl rfl)) β' hβ' X R hpβ hqβ Y0 R0' hOp0
    have hY : Y = Y0 := (hU β' (Or.inl rfl)).1 Y Y0 hp' hpY0
    have hR' : R' = R0' := (hU β' (Or.inl rfl)).2 R' R0' hq' hqR0'
    rw [hY, hR']; exact hOp0
  · -- (d) Limit equation
    intro lam X R hlam hLim hVlam
    obtain ⟨fL, fR, hA, hp, hq⟩ := (hVal_iff V mem lam X R).mp hVlam
    -- Build UL, UR via zf_rep + zf_union just to invoke hL of hA, then equate UL = X, UR = R
    obtain ⟨_, _, hL, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR lam).mp hA
    have hAtLt : ∀ β : V, mem β lam → ∀ A B : V,
        exEv.choose mem ![β, A, B] Empty.elim φVal →
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) := by
      intro β hβlam A B hVβ
      obtain ⟨X0, R0, _, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem β A B).mp hVβ
      have hAeq : A = X0 := (hAll0 fL0 fR0 hA0).2.2.1 A hp0
      have hBeq : B = R0 := (hAll0 fL0 fR0 hA0).2.2.2 B hq0
      subst hAeq hBeq
      have hR := hAll0 fL fR (hRestrict hlam hβlam hA)
      exact ⟨hR.1, hR.2.1⟩
    have hAtLt_revL : ∀ β : V, mem β lam → ∀ A : V,
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) →
        ∃ B, exEv.choose mem ![β, A, B] Empty.elim φVal := by
      intro β hβlam A hpA
      obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      have hAeq : A = X0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.1 A hpA
      subst hAeq; exact ⟨R0, hV0⟩
    have hAtLt_revR : ∀ β : V, mem β lam → ∀ B : V,
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) →
        ∃ A, exEv.choose mem ![β, A, B] Empty.elim φVal := by
      intro β hβlam B hqB
      obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      have hBeq : B = R0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.2 B hqB
      subst hBeq; exact ⟨X0, hV0⟩
    -- Build actual unions UL, UR over β ∈ lam via zf_rep + zf_union
    let φUL : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    let φUR : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (Rew.bind ![#1, #0, #2] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hUL_iff : ∀ γ A : V, exEv.choose mem ![γ, A] (fun _ => lam) φUL ↔
        (mem γ lam ∧ ∃ B, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ lam ∧ ∀ y, ¬ mem y A) := by
      intro γ A; dsimp only [φUL]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, A] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim #i)) = ![A] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, A] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hUR_iff : ∀ γ B : V, exEv.choose mem ![γ, B] (fun _ => lam) φUR ↔
        (mem γ lam ∧ ∃ A, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ lam ∧ ∀ y, ¬ mem y B) := by
      intro γ B; dsimp only [φUR]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, B] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim #i)) = ![B] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, B] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose mem ![γ, A] (fun _ => lam) φUL := by
      intro γ
      by_cases hγ : mem γ lam
      · obtain ⟨A, B, hV, hAllγ⟩ := (hInd_iff V mem γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ, B, hV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨_, B', hV'⟩ | ⟨hno, _⟩
        · obtain ⟨f1, f2, hA1, hp1, _⟩ := (hVal_iff V mem γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.1 A' hp1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose mem ![γ, B] (fun _ => lam) φUR := by
      intro γ
      by_cases hγ : mem γ lam
      · obtain ⟨A, B, hV, hAllγ⟩ := (hInd_iff V mem γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ, A, hV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨_, A', hV'⟩ | ⟨hno, _⟩
        · obtain ⟨f1, f2, hA1, _, hq1⟩ := (hVal_iff V mem γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.2 B' hq1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨CL, hCL⟩ := zf_rep hZF φUL (fun _ => lam) hF_UL lam
    obtain ⟨CR, hCR⟩ := zf_rep hZF φUR (fun _ => lam) hF_UR lam
    obtain ⟨UL, hUL⟩ := zf_union hZF CL
    obtain ⟨UR, hUR⟩ := zf_union hZF CR
    have hUL_val : ∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem z A := by
      intro z; rw [hUL]
      exact ⟨fun ⟨A, hA, hzA⟩ => let ⟨β, hβ, h⟩ := (hCL A).mp hA; by rcases (hUL_iff β A).mp h with ⟨_, B, hV⟩ | ⟨hno, _⟩; exact ⟨β, hβ, A, B, hV, hzA⟩; exact False.elim (hno hβ),
             fun ⟨β, hβ, A, B, hV, hzA⟩ => ⟨A, (hCL A).mpr ⟨β, hβ, (hUL_iff β A).mpr (Or.inl ⟨hβ, B, hV⟩)⟩, hzA⟩⟩
    have hUR_val : ∀ q, mem q UR ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem q B := by
      intro q; rw [hUR]
      exact ⟨fun ⟨B, hB, hqB⟩ => let ⟨β, hβ, h⟩ := (hCR B).mp hB; by rcases (hUR_iff β B).mp h with ⟨_, A, hV⟩ | ⟨hno, _⟩; exact ⟨β, hβ, A, B, hV, hqB⟩; exact False.elim (hno hβ),
             fun ⟨β, hβ, A, B, hV, hqB⟩ => ⟨B, (hCR B).mpr ⟨β, hβ, (hUR_iff β B).mpr (Or.inl ⟨hβ, A, hV⟩)⟩, hqB⟩⟩
    have hUL_f : ∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ A,
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
      intro z; rw [hUL_val z]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ, A, B, hV, hzA⟩ => ⟨hβ, A, (hAtLt β hβ A B hV).1, hzA⟩,
             fun ⟨hβ, A, hpA, hzA⟩ => let ⟨B, hV⟩ := hAtLt_revL β hβ A hpA; ⟨hβ, A, B, hV, hzA⟩⟩
    have hUR_f : ∀ q, mem q UR ↔ ∃ β, mem β lam ∧ ∃ B,
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
      intro q; rw [hUR_val q]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ, A, B, hV, hqB⟩ => ⟨hβ, B, (hAtLt β hβ A B hV).2, hqB⟩,
             fun ⟨hβ, B, hqB, hq⟩ => let ⟨A, hV⟩ := hAtLt_revR β hβ B hqB; ⟨hβ, A, B, hV, hq⟩⟩
    obtain ⟨hpUL, hqUR⟩ := hL lam (Or.inl rfl) hLim UL UR hUL_f hUR_f
    have hXeq : X = UL := (hU lam (Or.inl rfl)).1 X UL hp hpUL
    have hReq : R = UR := (hU lam (Or.inl rfl)).2 R UR hq hqUR
    rw [hXeq, hReq]; exact ⟨hUL_val, hUR_val⟩


/- ## Part 5: Stage Invariants (`stage_props`) and Ordinals in `L` (`ord_in_L_iff`) -/

private lemma stage_props {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φOp : SetTheorySemisentence 4)
    (hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp)
    (hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ) :
    ∀ α X R : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R] Empty.elim (exTransfiniteL φOp).choose →
      (∀ u v, mem v X → mem u v → mem u X) ∧
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose ∧
      (∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim (exTransfiniteL φOp).choose →
        mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
        (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
          ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) := by
  have hExt := zf_ext hZF
  obtain ⟨eV, _⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  have hStepExtra : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u, mem u X → mem u Y) ∧ mem X Y ∧ (∀ u v, mem v Y → mem u v → mem u Y) := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hSubX, _, _, _, hDef⟩ := hStep X R Y R' hTrX hWOX hOp
    have hXY : ∀ u, mem u X → mem u Y := by
      intro u huX
      let ψMem : SetTheorySemisentence 2 :=
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]
      obtain ⟨Z, hZY, hZ⟩ := hDef 1 ψMem ![⟨u, huX⟩]
      have hZu : Z = u := (hExt Z u).mpr fun v => by
        rw [hZ v]
        constructor
        · rintro ⟨hvX, hvm⟩; dsimp only [ψMem] at hvm; rw [ev_mem_op, tv_bvar, tv_bvar] at hvm; exact hvm
        · intro hvu; refine ⟨hTrX v u huX hvu, ?_⟩; dsimp only [ψMem]; rw [ev_mem_op, tv_bvar, tv_bvar]; exact hvu
      rw [hZu] at hZY; exact hZY
    have hXinY : mem X Y := by
      obtain ⟨Z, hZY, hZ⟩ := hDef 0 ⊤ Fin.elim0
      have hZX : Z = X := (hExt Z X).mpr fun v => (hZ v).trans
        ⟨fun ⟨hv, _⟩ => hv, fun hv => ⟨hv, (ev_verum _ _ _).mpr trivial⟩⟩
      rw [hZX] at hZY; exact hZY
    exact ⟨hXY, hXinY, fun u v hvY huv => hXY u (hSubX v u hvY huv)⟩
  let φProps : SetTheorySemiproposition 1 :=
    ∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
      ((Semiformula.ballMem #1 (Semiformula.ballMem #0
          (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]))) ⋏
       (Rew.bind ![#1, #0] Empty.elim ▹ exIsWO.choose) ⋏
       (Semiformula.ballMem #2
         (∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
           ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #4]) ⋏
            (Rew.bind ![#1, #4] Empty.elim ▹ isSubsetOf) ⋏
            (Rew.bind ![#0, #3] Empty.elim ▹ isSubsetOf) ⋏
            (Semiformula.ballMem #1
              (Semiformula.ballMem #5
                ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]) ⋎
                 (Semiformula.bexsMem #5 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))))))))
  have hProps_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φProps ↔
      ∀ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal →
        (∀ u v, mem v X → mem u v → mem u X) ∧
        exEv.choose mem ![X, R] Empty.elim exIsWO.choose ∧
        (∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim φVal →
          mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
          (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
            ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) := by
    intro α; dsimp only [φProps]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_and, ev_and]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [ev_ballMem, tv_bvar]
      constructor
      · intro h u v hv hu
        have h1 := h v hv; rw [ev_ballMem, tv_bvar] at h1
        have h2 := h1 u hu; rw [ev_mem_op, tv_bvar, tv_bvar] at h2; exact h2
      · intro h v hv; rw [ev_ballMem, tv_bvar]; intro u hu
        rw [ev_mem_op, tv_bvar, tv_bvar]; exact h u v hv hu
    · rw [ev_rew]
      exact ev_congr mem exIsWO.choose (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
      rw [ev_all]; refine forall_congr' fun A => ?_
      rw [ev_all]; refine forall_congr' fun B => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr
        (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
      rw [ev_and, ev_and, ev_and, ev_mem_op, ev_rew, ev_rew, tv_bvar, tv_bvar]
      have hS1 : exEv.choose mem
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#1, #4] Empty.elim #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#1, #4] Empty.elim &w))
          isSubsetOf ↔ ∀ u, mem u A → mem u X := by
        have he1 : (fun i : Fin 2 => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#1, #4] Empty.elim #i)) = ![A, X] := by funext i; fin_cases i <;> exact tv_bvar _ _ _
        have hε1 : (fun w : Empty => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#1, #4] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
      have hS2 : exEv.choose mem
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#0, #3] Empty.elim #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#0, #3] Empty.elim &w))
          isSubsetOf ↔ ∀ q, mem q B → mem q R := by
        have he1 : (fun i : Fin 2 => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#0, #3] Empty.elim #i)) = ![B, R] := by funext i; fin_cases i <;> exact tv_bvar _ _ _
        have hε1 : (fun w : Empty => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#0, #3] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun q => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
      rw [hS1, hS2]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
      rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_or, ev_mem_op, tv_bvar, tv_bvar]
      change (mem b A ∨ _) ↔ _
      have hnot_or : ∀ Q : Prop, (mem b A ∨ Q) ↔ (¬ mem b A → Q) := fun Q => by tauto
      rw [hnot_or]; refine imp_congr Iff.rfl ?_
      rw [ev_bexsMem, tv_bvar]; refine exists_congr fun q => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φProps := by
    refine ord_trans_ind hZF φProps (fun _ => eV) fun α hα ih_raw => (hProps_iff α).mpr ?_
    have ih : ∀ γ, mem γ α → ∀ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal →
        (∀ u v, mem v A → mem u v → mem u A) ∧ exEv.choose mem ![A, B] Empty.elim exIsWO.choose ∧
        (∀ δ, mem δ γ → ∀ U T, exEv.choose mem ![δ, U, T] Empty.elim φVal →
          mem U A ∧ (∀ u, mem u U → mem u A) ∧ (∀ q, mem q T → mem q B) ∧
          (∀ a, mem a U → ∀ b, mem b A → ¬ mem b U →
            ∃ q, mem q B ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) :=
      fun γ hγα => (hProps_iff γ).mp (ih_raw γ hγα)
    intro X R hVal
    rcases ord_cases hZF hα with hEmp | ⟨γ, hγα, hαs⟩ | hLim
    · obtain ⟨hXemp, hRemp⟩ := hValZ α X R hEmp hVal
      refine ⟨fun u v hv => False.elim (hXemp v hv), ?_, fun β hβα => False.elim (hEmp β hβα)⟩
      rw [exIsWO.choose_spec]
      exact ⟨fun q hq => False.elim (hRemp q hq), fun a _ ha => False.elim (hXemp a ha), fun W hW ⟨w, hw⟩ => False.elim (hXemp w (hW w hw))⟩
    · have hγOrd := ord_mem hα hγα
      obtain ⟨⟨Xγ, Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
      obtain ⟨hTrγ, hWOγ, hMonoγ⟩ := ih γ hγα Xγ Rγ hVγ
      have hOp := hValS γ α Xγ Rγ X R hγOrd hαs hVγ hVal
      obtain ⟨_, hWOX, hRsub, hEndExt, _⟩ := hStep Xγ Rγ X R hTrγ hWOγ hOp
      obtain ⟨hXsub, hXin, hTrX⟩ := hStepExtra Xγ Rγ X R hTrγ hWOγ hOp
      refine ⟨hTrX, hWOX, fun β hβα A B hVβ => ?_⟩
      rcases (hαs β).mp hβα with rfl | hβγ
      · have heq : (A, B) = (Xγ, Rγ) := hUγ (A, B) hVβ
        have hA : A = Xγ := congrArg Prod.fst heq
        have hB : B = Rγ := congrArg Prod.snd heq
        subst hA hB; exact ⟨hXin, hXsub, hRsub, fun a ha b hb hnb => hEndExt a b ha hb hnb⟩
      · obtain ⟨hInγ, hSubγ, hRsubγ, hEndγ⟩ := hMonoγ β hβγ A B hVβ
        refine ⟨hXsub A hInγ, fun u hu => hXsub u (hSubγ u hu), fun q hq => hRsub q (hRsubγ q hq),
          fun a ha b hb hnb => ?_⟩
        by_cases hbγ : mem b Xγ
        · obtain ⟨q, hqRγ, hqk⟩ := hEndγ a ha b hbγ hnb; exact ⟨q, hRsub q hqRγ, hqk⟩
        · exact hEndExt a b (hSubγ a ha) hb hbγ
    · obtain ⟨hXlim, hRlim⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
      have hTrX : ∀ u v, mem v X → mem u v → mem u X := by
        intro u v hvX huv
        obtain ⟨β, hβα, A, B, hVβ, hvA⟩ := (hXlim v).mp hvX
        exact (hXlim u).mpr ⟨β, hβα, A, B, hVβ, (ih β hβα A B hVβ).1 u v hvA huv⟩
      have hMonoX : ∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim φVal →
          mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
          (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
            ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) := by
        intro β hβα A B hVβ
        obtain ⟨β', hβ'α, hβ's⟩ := hLim'.2 β hβα
        obtain ⟨⟨A', B'⟩, hVβ', _⟩ := hValU β' (ord_mem hα hβ'α)
        have hIn' := ((ih β' hβ'α A' B' hVβ').2.2 β ((hβ's β).mpr (Or.inl rfl)) A B hVβ).1
        refine ⟨(hXlim A).mpr ⟨β', hβ'α, A', B', hVβ', hIn'⟩,
          fun u hu => (hXlim u).mpr ⟨β, hβα, A, B, hVβ, hu⟩,
          fun q hq => (hRlim q).mpr ⟨β, hβα, A, B, hVβ, hq⟩,
          fun a ha b hb hnb => ?_⟩
        obtain ⟨δ, hδα, U, T, hVδ, hbU⟩ := (hXlim b).mp hb
        have hβδ : mem β δ := by
          rcases ord_trichotomy hZF β δ (ord_mem hα hβα) (ord_mem hα hδα) with rfl | h1 | h2
          · obtain ⟨⟨_, _⟩, _, hUβ⟩ := hValU β (ord_mem hα hβα)
            have heq : (U, T) = (A, B) := (hUβ (U, T) hVδ).trans (hUβ (A, B) hVβ).symm
            have hUA : U = A := congrArg Prod.fst heq
            exact False.elim (hnb (hUA ▸ hbU))
          · exact h1
          · exact False.elim (hnb (((ih β hβα A B hVβ).2.2 δ h2 U T hVδ).2.1 b hbU))
        obtain ⟨q, hqT, hqk⟩ := ((ih δ hδα U T hVδ).2.2 β hβδ A B hVβ).2.2.2 a ha b hbU hnb
        exact ⟨q, (hRlim q).mpr ⟨δ, hδα, U, T, hVδ, hqT⟩, hqk⟩
      have hMaxOrd : ∀ δ₁ δ₂ : V, mem δ₁ α → mem δ₂ α →
          ∃ δ : V, mem δ α ∧ (δ₁ = δ ∨ mem δ₁ δ) ∧ (δ₂ = δ ∨ mem δ₂ δ) := by
        intro δ₁ δ₂ h1 h2
        rcases ord_trichotomy hZF δ₁ δ₂ (ord_mem hα h1) (ord_mem hα h2) with rfl | hlt | hgt
        · exact ⟨δ₁, h1, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨δ₂, h2, Or.inr hlt, Or.inl rfl⟩
        · exact ⟨δ₁, h1, Or.inl rfl, Or.inr hgt⟩
      have hWOX : exEv.choose mem ![X, R] Empty.elim exIsWO.choose := by
        rw [exIsWO.choose_spec]
        refine ⟨?_, ?_, ?_⟩
        · intro q hqR
          obtain ⟨γ, hγα, A, B, hVγ, hqB⟩ := (hRlim q).mp hqR
          obtain ⟨a, b, haA, hbA, hqk⟩ := ((exIsWO.choose_spec V mem A B).mp (ih γ hγα A B hVγ).2.1).1 q hqB
          have hSub := (hMonoX γ hγα A B hVγ).2.1
          exact ⟨a, b, hSub a haA, hSub b hbA, hqk⟩
        · intro a b haX hbX ⟨⟨q1, hq1R, hq1k⟩, ⟨q2, hq2R, hq2k⟩⟩
          obtain ⟨δ1, hδ1, A1, B1, hV1, ha1⟩ := (hXlim a).mp haX
          obtain ⟨δ2, hδ2, A2, B2, hV2, hb2⟩ := (hXlim b).mp hbX
          obtain ⟨δ3, hδ3, A3, B3, hV3, hq1_3⟩ := (hRlim q1).mp hq1R
          obtain ⟨δ4, hδ4, A4, B4, hV4, hq2_4⟩ := (hRlim q2).mp hq2R
          obtain ⟨δ12, hδ12, h1_12, h2_12⟩ := hMaxOrd δ1 δ2 hδ1 hδ2
          obtain ⟨δ34, hδ34, h3_34, h4_34⟩ := hMaxOrd δ3 δ4 hδ3 hδ4
          obtain ⟨δ, hδα, h12_δ, h34_δ⟩ := hMaxOrd δ12 δ34 hδ12 hδ34
          obtain ⟨⟨Xδ, Rδ⟩, hVδ, hUδ⟩ := hValU δ (ord_mem hα hδα)
          have hTransLe : ∀ x y : V, (x = y ∨ mem x y) → (y = δ ∨ mem y δ) → x = δ ∨ mem x δ := by
            intro x y hxy hyδ
            rcases hyδ with rfl | hyδ
            · exact hxy
            · rcases hxy with rfl | hxy
              · exact Or.inr hyδ
              · exact Or.inr (((exIsOrd.choose_spec V mem δ).mp (ord_mem hα hδα)).1 y hyδ x hxy)
          have hLe : ∀ γ A B, mem γ α → (γ = δ ∨ mem γ δ) → exEv.choose mem ![γ, A, B] Empty.elim φVal →
              (∀ u, mem u A → mem u Xδ) ∧ (∀ q, mem q B → mem q Rδ) := by
            intro γ A B _ hγle hVγ
            rcases hγle with rfl | hγδ
            · have heq := hUδ (A, B) hVγ
              have hA : A = Xδ := congrArg Prod.fst heq
              have hB : B = Rδ := congrArg Prod.snd heq
              exact ⟨fun _ h => hA ▸ h, fun _ h => hB ▸ h⟩
            · exact ⟨((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.1, ((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.2.1⟩
          have haδ := (hLe δ1 A1 B1 hδ1 (hTransLe δ1 δ12 h1_12 h12_δ) hV1).1 a ha1
          have hbδ := (hLe δ2 A2 B2 hδ2 (hTransLe δ2 δ12 h2_12 h12_δ) hV2).1 b hb2
          have hq1δ := (hLe δ3 A3 B3 hδ3 (hTransLe δ3 δ34 h3_34 h34_δ) hV3).2 q1 hq1_3
          have hq2δ := (hLe δ4 A4 B4 hδ4 (hTransLe δ4 δ34 h4_34 h34_δ) hV4).2 q2 hq2_4
          exact ((exIsWO.choose_spec V mem Xδ Rδ).mp (ih δ hδα Xδ Rδ hVδ).2.1).2.1 a b haδ hbδ
            ⟨⟨q1, hq1δ, hq1k⟩, ⟨q2, hq2δ, hq2k⟩⟩
        · intro W hWX ⟨w0, hw0⟩
          let φHit : SetTheorySemiproposition 1 :=
            Semiformula.bexsMem (&0 : Semiterm ℒₛₑₜ ℕ 1)
              (∃¹ (∃¹ ((Rew.bind ![#3, #1, #0] Empty.elim ▹ φVal) ⋏
                       Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #1])))
          obtain ⟨S_W, hSW⟩ := zf_sep hZF φHit (fun _ => W) α
          have hSW_iff : ∀ γ : V, mem γ S_W ↔ mem γ α ∧ ∃ w, mem w W ∧ ∃ A B,
              exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem w A := by
            intro γ; rw [hSW]; refine and_congr Iff.rfl ?_
            dsimp only [φHit]; rw [ev_bexsMem, tv_fvar]
            refine exists_congr fun w => and_congr Iff.rfl ?_
            rw [ev_exs]; refine exists_congr fun A => ?_
            rw [ev_exs]; refine exists_congr fun B => ?_
            rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
            exact and_congr
              (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun z => z.elim)) Iff.rfl
          obtain ⟨γ0, hγ0α, A0, B0, hV0, hw0A0⟩ := (hXlim w0).mp (hWX w0 hw0)
          obtain ⟨δ, hδSW, _⟩ := zf_found hZF S_W ⟨γ0, (hSW_iff γ0).mpr ⟨hγ0α, w0, hw0, A0, B0, hV0, hw0A0⟩⟩
          obtain ⟨hδα, w1, hw1W, A1, B1, hV1, hw1A1⟩ := (hSW_iff δ).mp hδSW
          obtain ⟨W₀, hW₀⟩ := zf_sep hZF (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) (fun _ => A1) W
          have hW₀_iff : ∀ w : V, mem w W₀ ↔ mem w W ∧ mem w A1 := by
            intro w; rw [hW₀, ev_mem_op, tv_bvar, tv_fvar]; rfl
          obtain ⟨m, hmW₀, hmMin⟩ := ((exIsWO.choose_spec V mem A1 B1).mp (ih δ hδα A1 B1 hV1).2.1).2.2 W₀
            (fun w hw => ((hW₀_iff w).mp hw).2) ⟨w1, (hW₀_iff w1).mpr ⟨hw1W, hw1A1⟩⟩
          obtain ⟨hmW, hmA1⟩ := (hW₀_iff m).mp hmW₀
          obtain ⟨_, _, hB1sub, hEnd1⟩ := hMonoX δ hδα A1 B1 hV1
          refine ⟨m, hmW, fun y hyW hne => ?_⟩
          by_cases hyA1 : mem y A1
          · obtain ⟨q, hqB1, hqk⟩ := hmMin y ((hW₀_iff y).mpr ⟨hyW, hyA1⟩) hne
            exact ⟨q, hB1sub q hqB1, hqk⟩
          · exact hEnd1 m hmA1 y (hWX y hyW) hyA1
      exact ⟨hTrX, hWOX, hMonoX⟩
  exact fun α X R hα hVal => (hProps_iff α).mp (hAll α hα) X R hVal

private lemma ord_in_L_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φOp : SetTheorySemisentence 4)
    (hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp)
    (hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ) :
    ∀ α X R : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R] Empty.elim (exTransfiniteL φOp).choose →
      ∀ x : V, (mem x X ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x α := by
  have hExt := zf_ext hZF
  obtain ⟨eV, _⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  let φOrdL : SetTheorySemiproposition 1 :=
    ∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
      ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]) ⋏
           (Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose)) 🡘
          (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]))))
  have hOrdL_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φOrdL ↔
      ∀ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal →
        ∀ x : V, (mem x X ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x α := by
    intro α; dsimp only [φOrdL]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_all]; refine forall_congr' fun x => ?_
    rw [ev_iff, ev_and, ev_mem_op, ev_mem_op, ev_rew, tv_bvar, tv_bvar, tv_bvar]
    exact iff_congr (and_congr Iff.rfl
      (ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim))) Iff.rfl
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φOrdL := by
    refine ord_trans_ind hZF φOrdL (fun _ => eV) fun α hα ih_raw => (hOrdL_iff α).mpr ?_
    have ih : ∀ γ, mem γ α → ∀ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal →
        ∀ x, (mem x A ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x γ :=
      fun γ hγα => (hOrdL_iff γ).mp (ih_raw γ hγα)
    intro X R hVal x
    rcases ord_cases hZF hα with hEmp | ⟨β, hβα, hαs⟩ | hLim
    · obtain ⟨hXemp, _⟩ := hValZ α X R hEmp hVal
      exact ⟨fun ⟨hx, _⟩ => False.elim (hXemp x hx), fun hx => False.elim (hEmp x hx)⟩
    · have hβOrd := ord_mem hα hβα
      obtain ⟨⟨Xβ, Rβ⟩, hVβ, _⟩ := hValU β hβOrd
      obtain ⟨hTrβ, hWOβ, _⟩ := stage_props hZF φOp hFunc hStep β Xβ Rβ hβOrd hVβ
      have hSubβ := ((stage_props hZF φOp hFunc hStep α X R hα hVal).2.2 β hβα Xβ Rβ hVβ).2.1
      have hOp := hValS β α Xβ Rβ X R hβOrd hαs hVβ hVal
      obtain ⟨hSubXβ, _, _, _, hDefβ⟩ := hStep Xβ Rβ X R hTrβ hWOβ hOp
      constructor
      · rintro ⟨hxX, hxOrd⟩
        have hSub : ∀ v, mem v x → mem v β := fun v hvx =>
          (ih β hβα Xβ Rβ hVβ v).mp ⟨hSubXβ x v hxX hvx, ord_mem hxOrd hvx⟩
        exact (hαs x).mpr (ord_subset_le hZF hxOrd hβOrd hSub)
      · intro hxα
        rcases (hαs x).mp hxα with rfl | hxβ
        · obtain ⟨Z, hZX, hZ⟩ := hDefβ 0 exIsOrd.choose Fin.elim0
          have hZeq : Z = x := (hExt Z x).mpr fun u => by
            rw [hZ u]
            constructor
            · rintro ⟨huXβ, huOrd⟩
              have hev : exEv.choose (fun a b : {v // mem v Xβ} => mem a.1 b.1) ![⟨u, huXβ⟩] Empty.elim exIsOrd.choose := by
                refine (ev_congr _ exIsOrd.choose ?_ rfl).mp huOrd
                funext i; fin_cases i; rfl
              exact (ih x hβα Xβ Rβ hVβ u).mp ⟨huXβ, (isOrd_abs_trans (fun v => mem v Xβ) hTrβ u huXβ).mp hev⟩
            · intro hux
              obtain ⟨huXβ, huOrd⟩ := (ih x hβα Xβ Rβ hVβ u).mpr hux
              have hev := (isOrd_abs_trans (fun v => mem v Xβ) hTrβ u huXβ).mpr huOrd
              refine ⟨huXβ, (ev_congr _ exIsOrd.choose ?_ rfl).mp hev⟩
              funext i; fin_cases i; rfl
          rw [hZeq] at hZX; exact ⟨hZX, hβOrd⟩
        · obtain ⟨hxXβ, hxOrd⟩ := (ih β hβα Xβ Rβ hVβ x).mpr hxβ
          exact ⟨hSubβ x hxXβ, hxOrd⟩
    · obtain ⟨hXlim, _⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
      constructor
      · rintro ⟨hxX, hxOrd⟩
        obtain ⟨β, hβα, A, B, hVβ, hxA⟩ := (hXlim x).mp hxX
        exact ((exIsOrd.choose_spec V mem α).mp hα).1 β hβα x ((ih β hβα A B hVβ x).mp ⟨hxA, hxOrd⟩)
      · intro hxα
        obtain ⟨β, hβα, hβs⟩ := hLim'.2 x hxα
        obtain ⟨⟨A, B⟩, hVβ, _⟩ := hValU β (ord_mem hα hβα)
        obtain ⟨hxA, hxOrd⟩ := (ih β hβα A B hVβ x).mpr ((hβs x).mpr (Or.inl rfl))
        exact ⟨(hXlim x).mpr ⟨β, hβα, A, B, hVβ, hxA⟩, hxOrd⟩
  exact fun α X R hα hVal => (hOrdL_iff α).mp (hAll α hα) X R hVal

end Helpers

theorem main : H1 → H2 → OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1
  dsimp only at h1 h2 ⊢
  obtain ⟨φOp, hOpAll⟩ := h1
  intro V mem hZF_raw
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (ev_eq_raw mem ψ Fin.elim0).mpr (hZF_raw ψ hψ)
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  obtain ⟨hFuncRaw, hStepRaw, hAbsRaw⟩ := hOpAll V mem hZF_raw
  have hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp := by
    intro X R; obtain ⟨p, hp, hpu⟩ := hFuncRaw X R
    exact ⟨p, (ev_eq_raw mem φOp ![X, R, p.1, p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw mem φOp ![X, R, q.1, q.2]).mp hq)⟩
  have hWO_iff_raw : ∀ X R : V, exEv.choose mem ![X, R] Empty.elim exIsWO.choose ↔
      (∀ q, mem q R → ∃ a b, mem a X ∧ mem b X ∧
        exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ a b, mem a X → mem b X →
        ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
           (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) ∧
      (∀ W, (∀ w, mem w W → mem w X) → (∃ w, mem w W) →
        ∃ m, mem m W ∧ ∀ y, mem y W → y ≠ m →
          ∃ q, mem q R ∧ exEv.choose mem ![q, m, y] Empty.elim SetTheory.kpair.dfn) :=
    fun X R => exIsWO.choose_spec V mem X R
  have hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hDomX, hAsymX, hMinX⟩ := (hWO_iff_raw X R).mp hWOX
    have hStepOut := hStepRaw X R Y R' hTrX
      ⟨fun q hq => let ⟨a, b, ha, hb, hk⟩ := hDomX q hq
          ⟨a, b, ha, hb, (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mp hk⟩,
        fun a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩ =>
          hAsymX a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mpr h1⟩,
            ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mpr h2⟩⟩,
        fun W hW hWne =>
          let ⟨m, hmW, hmMin⟩ := hMinX W hW hWne
          ⟨m, hmW, fun y hy hne =>
            let ⟨q, hqR, hqk⟩ := hmMin y hy hne
            ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mp hqk⟩⟩⟩
      ((ev_eq_raw mem φOp ![X, R, Y, R']).mp hOp)
    obtain ⟨hSubX, ⟨hDomY, hAsymY, hMinY⟩, hRsub, hEndExt, hDefRaw⟩ := hStepOut
    refine ⟨hSubX, (hWO_iff_raw Y R').mpr ⟨?_, ?_, ?_⟩, hRsub, ?_, ?_⟩
    · intro q hq
      obtain ⟨a, b, ha, hb, hk⟩ := hDomY q hq
      exact ⟨a, b, ha, hb, (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mpr hk⟩
    · intro a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      exact hAsymY a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mp h1⟩,
        ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mp h2⟩⟩
    · intro W hW hWne
      obtain ⟨m, hmW, hmMin⟩ := hMinY W hW hWne
      exact ⟨m, hmW, fun y hy hne =>
        let ⟨q, hqR, hqk⟩ := hmMin y hy hne
        ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mpr hqk⟩⟩
    · intro a b ha hb hnb
      obtain ⟨q, hqR', hqk⟩ := hEndExt a b ha hb hnb
      exact ⟨q, hqR', (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mpr hqk⟩
    · intro k ψ p
      obtain ⟨Z, hZY, hZ⟩ := hDefRaw k ψ p
      exact ⟨Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => (ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p)).symm)⟩
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  have hStage := stage_props hZF φOp hFunc hStep
  have hOrdInL := ord_in_L_iff hZF φOp hFunc hStep
  let φS : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose) ⋏
        (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal)))
  have hS_iff : ∀ X : V, exEv.choose mem ![X] Empty.elim φS ↔
      ∃ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        ∃ R : V, exEv.choose mem ![α, X, R] Empty.elim φVal := by
    intro X; dsimp only [φS]
    rw [ev_exs]; refine exists_congr fun α => ?_
    rw [ev_and, ev_rew]; refine and_congr
      (ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)) ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_rew]
    exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  have hStageInj : ∀ α β X R₁ R₂ : V,
      exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![β] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R₁] Empty.elim φVal →
      exEv.choose mem ![β, X, R₂] Empty.elim φVal → α = β := by
    intro α β X R₁ R₂ hα hβ h1 h2
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · rfl
    · exact False.elim (no_self_mem hZF X (((hStage β X R₂ hβ h2).2.2 α hlt X R₁ h1).1))
    · exact False.elim (no_self_mem hZF X (((hStage α X R₁ hα h1).2.2 β hgt X R₂ h2).1))
  -- Clause 1: Transitivity
  have hTransS : ∀ X : V, exEv.choose mem ![X] Empty.elim φS →
      ∀ u v, mem v X → mem u v → mem u X := by
    intro X hSX
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp hSX
    exact (hStage α X R hα hV).1
  -- Clause 2: ∈-Linearity
  have hTrichS : ∀ X Y : V, exEv.choose mem ![X] Empty.elim φS →
      exEv.choose mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X := by
    intro X Y hSX hSY
    obtain ⟨α, hα, R₁, hV1⟩ := (hS_iff X).mp hSX
    obtain ⟨β, hβ, R₂, hV2⟩ := (hS_iff Y).mp hSY
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · obtain ⟨_, _, hU⟩ := hValU α hα
      exact Or.inl (congrArg Prod.fst ((hU (X, R₁) hV1).trans (hU (Y, R₂) hV2).symm))
    · exact Or.inr (Or.inl (((hStage β Y R₂ hβ hV2).2.2 α hlt X R₁ hV1).1))
    · exact Or.inr (Or.inr (((hStage α X R₁ hα hV1).2.2 β hgt Y R₂ hV2).1))
  -- Clause 3: Closure under arbitrary unions
  have hUnionS : ∀ C : V, (∀ X, mem X C → exEv.choose mem ![X] Empty.elim φS) →
      ∃ U : V, exEv.choose mem ![U] Empty.elim φS ∧
        ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X := by
    intro C hC
    let φIdx : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
       (Rew.bind ![#1] Empty.elim ▹ exIsOrd.choose) ⋏
       (∃¹ (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
       (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hIdx_iff : ∀ X α : V, exEv.choose mem ![X, α] (fun _ => C) φIdx ↔
        (mem X C ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
          ∃ R, exEv.choose mem ![α, X, R] Empty.elim φVal) ∨
        (¬ mem X C ∧ ∀ z, ¬ mem z α) := by
      intro X α; dsimp only [φIdx]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ ?_)) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)
      · rw [ev_exs]; refine exists_congr fun R => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![X, α] (fun _ : ℕ => C) (Rew.bind ![#1] Empty.elim #i)) = ![α] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![X, α] (fun _ : ℕ => C) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncIdx : ∀ X : V, ∃! α : V, exEv.choose mem ![X, α] (fun _ => C) φIdx := by
      intro X
      by_cases hXC : mem X C
      · obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
        refine ⟨α, (hIdx_iff X α).mpr (Or.inl ⟨hXC, hα, R, hV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨_, hα'Ord, R', hV'⟩ | ⟨hno, _⟩
        · exact hStageInj α' α X R' R hα'Ord hα hV' hV
        · exact False.elim (hno hXC)
      · refine ⟨eV, (hIdx_iff X eV).mpr (Or.inr ⟨hXC, heV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hXC hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨A, hA_raw⟩ := zf_rep hZF φIdx (fun _ => C) hFuncIdx C
    have hA_iff : ∀ α : V, mem α A ↔ ∃ X, mem X C ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        ∃ R, exEv.choose mem ![α, X, R] Empty.elim φVal := by
      intro α; rw [hA_raw]; refine exists_congr fun X => ?_
      exact ⟨fun ⟨hXC, h⟩ => by rcases (hIdx_iff X α).mp h with ⟨_, hOrd, hEx⟩ | ⟨hno, _⟩; exact ⟨hXC, hOrd, hEx⟩; exact False.elim (hno hXC),
        fun ⟨hXC, hOrd, hEx⟩ => ⟨hXC, (hIdx_iff X α).mpr (Or.inl ⟨hXC, hOrd, hEx⟩)⟩⟩
    obtain ⟨γ, hγ_un⟩ := zf_union hZF A
    have hγOrd : exEv.choose mem ![γ] Empty.elim exIsOrd.choose :=
      ord_union (fun α hαA => ((hA_iff α).mp hαA).choose_spec.2.1) hγ_un
    obtain ⟨⟨U, RU⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨U, (hS_iff U).mpr ⟨γ, hγOrd, RU, hVγ⟩, fun z => ?_⟩
    have hLeγ : ∀ α : V, mem α A → α = γ ∨ mem α γ := fun α hαA =>
      ord_subset_le hZF ((hA_iff α).mp hαA).choose_spec.2.1 hγOrd fun w hw => (hγ_un w).mpr ⟨α, hαA, hw⟩
    by_cases hγA : mem γ A
    · obtain ⟨X0, hX0C, _, R0, hV0⟩ := (hA_iff γ).mp hγA
      have hX0U : X0 = U := congrArg Prod.fst (hUγ (X0, R0) hV0)
      subst hX0U
      constructor
      · intro hzU; exact ⟨X0, hX0C, hzU⟩
      · rintro ⟨X, hXC, hzX⟩
        obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
        have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
        rcases hLeγ α hαA with rfl | hαγ
        · have hXU : X = X0 := congrArg Prod.fst (hUγ (X, R) hV)
          exact hXU ▸ hzX
        · exact ((hStage γ X0 RU hγOrd hVγ).2.2 α hαγ X R hV).2.1 z hzX
    · by_cases hγEmp : ∀ w, ¬ mem w γ
      · obtain ⟨hUemp, _⟩ := hValZ γ U RU hγEmp hVγ
        constructor
        · intro hzU; exact False.elim (hUemp z hzU)
        · rintro ⟨X, hXC, hzX⟩
          obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
          have hαEmp : ∀ w, ¬ mem w α := fun w hw => hγEmp w ((hγ_un w).mpr ⟨α, hαA, hw⟩)
          exact False.elim ((hValZ α X R hαEmp hV).1 z hzX)
      · push Not at hγEmp
        have hγLim : exEv.choose mem ![γ] Empty.elim exIsLimit.choose := by
          rw [exIsLimit.choose_spec]; refine ⟨hγEmp, fun β hβγ => ?_⟩
          obtain ⟨α, hαA, hβα⟩ := (hγ_un β).mp hβγ
          have hαOrd : exEv.choose mem ![α] Empty.elim exIsOrd.choose := ((hA_iff α).mp hαA).choose_spec.2.1
          have hαγ : mem α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          obtain ⟨β', hβ'⟩ := exists_succ hZF β
          have hβ'Ord := ord_succ (ord_mem hγOrd hβγ) hβ'
          have hβ'sub : ∀ w, mem w β' → mem w α := fun w hw => by
            rcases (hβ' w).mp hw with rfl | hwβ
            · exact hβα
            · exact ((exIsOrd.choose_spec V mem α).mp hαOrd).1 β hβα w hwβ
          rcases ord_subset_le hZF hβ'Ord hαOrd hβ'sub with rfl | hβ'α
          · exact ⟨β', hαγ, hβ'⟩
          · exact ⟨β', ((exIsOrd.choose_spec V mem γ).mp hγOrd).1 α hαγ β' hβ'α, hβ'⟩
        obtain ⟨hUlim, _⟩ := hValL γ U RU hγOrd hγLim hVγ
        constructor
        · intro hzU
          obtain ⟨β, hβγ, Xβ, Rβ, hVβ, hzβ⟩ := (hUlim z).mp hzU
          obtain ⟨α, hαA, hβα⟩ := (hγ_un β).mp hβγ
          obtain ⟨X, hXC, hαOrd, R, hV⟩ := (hA_iff α).mp hαA
          exact ⟨X, hXC, ((hStage α X R hαOrd hV).2.2 β hβα Xβ Rβ hVβ).2.1 z hzβ⟩
        · rintro ⟨X, hXC, hzX⟩
          obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
          have hαγ : mem α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          exact (hUlim z).mpr ⟨α, hαγ, X, R, hV, hzX⟩
  -- Clause 4: Upward covering
  have hCoverS : ∀ A : V, (∀ a, mem a A → ∃ X, exEv.choose mem ![X] Empty.elim φS ∧ mem a X) →
      ∃ X : V, exEv.choose mem ![X] Empty.elim φS ∧ ∀ a, mem a A → mem a X := by
    intro A hA
    let φMinOrd : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
       (Rew.bind ![#1] Empty.elim ▹ exIsOrd.choose) ⋏
       (∃¹ (∃¹ ((Rew.bind ![#3, #1, #0] Empty.elim ▹ φVal) ⋏
                Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #1]))) ⋏
       (Semiformula.ballMem #1
         (∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
           ∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#3, #1])))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
       (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hMin_iff : ∀ a α : V, exEv.choose mem ![a, α] (fun _ => A) φMinOrd ↔
        (mem a A ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
         (∃ X R, exEv.choose mem ![α, X, R] Empty.elim φVal ∧ mem a X) ∧
         (∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X)) ∨
        (¬ mem a A ∧ ∀ z, ¬ mem z α) := by
      intro a α; dsimp only [φMinOrd]
      rw [ev_or, ev_and, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
      · rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
        rw [ev_all]; refine forall_congr' fun X => ?_
        rw [ev_all]; refine forall_congr' fun R => ?_
        rw [ev_imp, ev_rew, ev_neg, ev_mem_op, tv_bvar, tv_bvar]
        exact imp_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![a, α] (fun _ : ℕ => A) (Rew.bind ![#1] Empty.elim #i)) = ![α] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![a, α] (fun _ : ℕ => A) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncMin : ∀ a : V, ∃! α : V, exEv.choose mem ![a, α] (fun _ => A) φMinOrd := by
      intro a
      by_cases haA : mem a A
      · obtain ⟨X0, hSX0, haX0⟩ := hA a haA
        obtain ⟨α0, hα0, R0, hV0⟩ := (hS_iff X0).mp hSX0
        obtain ⟨α0', hα0'⟩ := exists_succ hZF α0
        have hα0'Ord := ord_succ hα0 hα0'
        let φHasA : SetTheorySemiproposition 1 :=
          ∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                  Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![(&0 : Semiterm ℒₛₑₜ ℕ 3), #1]))
        obtain ⟨D, hD⟩ := zf_sep hZF φHasA (fun _ => a) α0'
        have hD_iff : ∀ β : V, mem β D ↔ mem β α0' ∧ ∃ X R, exEv.choose mem ![β, X, R] Empty.elim φVal ∧ mem a X := by
          intro β; rw [hD]; refine and_congr Iff.rfl ?_
          dsimp only [φHasA]; rw [ev_exs]; refine exists_congr fun X => ?_
          rw [ev_exs]; refine exists_congr fun R => ?_
          rw [ev_and, ev_rew, ev_mem_op, tv_fvar, tv_bvar]
          exact and_congr
            (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
        obtain ⟨α, hαD, hαMin⟩ := zf_found hZF D ⟨α0, (hD_iff α0).mpr ⟨(hα0' α0).mpr (Or.inl rfl), X0, R0, hV0, haX0⟩⟩
        obtain ⟨hαα0', hαHit⟩ := (hD_iff α).mp hαD
        have hαOrd := ord_mem hα0'Ord hαα0'
        have hαLeast : ∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X := by
          intro β hβα X R hVβ haX
          exact hαMin β ((hD_iff β).mpr ⟨((exIsOrd.choose_spec V mem α0').mp hα0'Ord).1 α hαα0' β hβα, X, R, hVβ, haX⟩) hβα
        refine ⟨α, (hMin_iff a α).mpr (Or.inl ⟨haA, hαOrd, hαHit, hαLeast⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨_, hα'Ord, ⟨X', R', hV', haX'⟩, hα'Least⟩ | ⟨hno, _⟩
        · rcases ord_trichotomy hZF α' α hα'Ord hαOrd with rfl | hlt | hgt
          · rfl
          · exact False.elim (hαLeast α' hlt X' R' hV' haX')
          · obtain ⟨X, R, hV, haX⟩ := hαHit
            exact False.elim (hα'Least α hgt X R hV haX)
        · exact False.elim (hno haA)
      · refine ⟨eV, (hMin_iff a eV).mpr (Or.inr ⟨haA, heV⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (haA hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨B, hB_raw⟩ := zf_rep hZF φMinOrd (fun _ => A) hFuncMin A
    have hB_iff : ∀ α : V, mem α B ↔ ∃ a, mem a A ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        (∃ X R, exEv.choose mem ![α, X, R] Empty.elim φVal ∧ mem a X) ∧
        (∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X) := by
      intro α; rw [hB_raw]; refine exists_congr fun a => ?_
      exact ⟨fun ⟨haA, h⟩ => by rcases (hMin_iff a α).mp h with ⟨_, h1, h2, h3⟩ | ⟨hno, _⟩; exact ⟨haA, h1, h2, h3⟩; exact False.elim (hno haA),
        fun ⟨haA, h1, h2, h3⟩ => ⟨haA, (hMin_iff a α).mpr (Or.inl ⟨haA, h1, h2, h3⟩)⟩⟩
    obtain ⟨γ, hγ_un⟩ := zf_union hZF B
    have hγOrd : exEv.choose mem ![γ] Empty.elim exIsOrd.choose :=
      ord_union (fun α hαB => ((hB_iff α).mp hαB).choose_spec.2.1) hγ_un
    obtain ⟨⟨Xγ, Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨Xγ, (hS_iff Xγ).mpr ⟨γ, hγOrd, Rγ, hVγ⟩, fun a haA => ?_⟩
    obtain ⟨α, hαMin, _⟩ := hFuncMin a
    rcases (hMin_iff a α).mp hαMin with ⟨_, hαOrd, ⟨Xα, Rα, hVα, haXα⟩, hαLeast⟩ | ⟨hno, _⟩
    · have hαB : mem α B := (hB_iff α).mpr ⟨a, haA, hαOrd, ⟨Xα, Rα, hVα, haXα⟩, hαLeast⟩
      rcases ord_subset_le hZF hαOrd hγOrd (fun w hw => (hγ_un w).mpr ⟨α, hαB, hw⟩) with rfl | hαγ
      · have hXeq : Xα = Xγ := congrArg Prod.fst (hUγ (Xα, Rα) hVα)
        exact hXeq ▸ haXα
      · exact ((hStage γ Xγ Rγ hγOrd hVγ).2.2 α hαγ Xα Rα hVα).2.1 a haXα
    · exact False.elim (hno haA)
  -- Clause 5: Def-closure
  have hDefS : ∀ X : V, exEv.choose mem ![X] Empty.elim φS →
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Y : V, exEv.choose mem ![Y] Empty.elim φS ∧
          ∃ Z : V, mem Z Y ∧ ∀ u, mem u Z ↔
            ∃ hu : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, hu⟩ :> p) Empty.elim ψ := by
    intro X hSX k ψ p
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp hSX
    obtain ⟨α', hα'⟩ := exists_succ hZF α
    have hα'Ord := ord_succ hα hα'
    obtain ⟨⟨Y, R'⟩, hV', _⟩ := hValU α' hα'Ord
    obtain ⟨hTrX, hWOX, _⟩ := hStage α X R hα hV
    have hOp := hValS α α' X R Y R' hα hα' hV hV'
    obtain ⟨Z, hZY, hZ⟩ := (hStep X R Y R' hTrX hWOX hOp).2.2.2.2 k ψ p
    exact ⟨Y, (hS_iff Y).mpr ⟨α', hα'Ord, R', hV'⟩, Z, hZY, hZ⟩
  -- Step 5: Invoke H2 to obtain ({x // P x}, mem|_P) ⊨ ZF!
  let P : V → Prop := fun x => ∃ X, exEv.choose mem ![X] Empty.elim φS ∧ mem x X
  let mP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  have hTransP : ∀ x y : V, P y → mem x y → P x := by
    rintro x y ⟨X, hSX, hyX⟩ hxy
    exact ⟨X, hSX, hTransS X hSX x y hyX hxy⟩
  have hZFP_raw := h2 V mem hZF_raw φS
    (fun X hSX => hTransS X ((ev_eq_raw mem φS ![X]).mpr hSX))
    (fun X Y hSX hSY => hTrichS X Y ((ev_eq_raw mem φS ![X]).mpr hSX) ((ev_eq_raw mem φS ![Y]).mpr hSY))
    (fun C hC =>
      let ⟨U, hSU, hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw mem φS ![X]).mpr (hC X hXC))
      ⟨U, (ev_eq_raw mem φS ![U]).mp hSU, hU⟩)
    (fun A hA =>
      let ⟨X, hSX, hX⟩ := hCoverS A (fun a haA =>
        let ⟨Y, hSY, haY⟩ := hA a haA; ⟨Y, (ev_eq_raw mem φS ![Y]).mpr hSY, haY⟩)
      ⟨X, (ev_eq_raw mem φS ![X]).mp hSX, hX⟩)
    (fun X hSX k ψ p =>
      let ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X ((ev_eq_raw mem φS ![X]).mpr hSX) k ψ p
      ⟨Y, (ev_eq_raw mem φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p))⟩)
  -- Convert hZFP_raw from H2's P_raw (using raw ev) to our P (using exEv.choose)
  let evRaw (W : Type) (m : W → W → Prop) {n : ℕ} (e : Fin n → W) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → W) : Semiterm ℒₛₑₜ Empty k → W :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => W) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → W) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → W) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  have hPfun : P = (fun x => ∃ X, evRaw V mem ![X] φS ∧ mem x X) :=
    funext fun x => propext (exists_congr fun X => and_congr (ev_eq_raw mem φS ![X]) Iff.rfl)
  have hZFP_rawP : ∀ ψ ∈ 𝗭𝗙, evRaw {x // P x} mP Fin.elim0 ψ := by
    dsimp only [mP]; rw [hPfun]; exact hZFP_raw
  have hZFP : ∀ ψ ∈ 𝗭𝗙, exEv.choose mP Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (ev_eq_raw mP ψ Fin.elim0).mpr (hZFP_rawP ψ hψ)
  -- Step 6: Instantiate H1's φOp & exTransfiniteL on ({x // P x}, mP) + absoluteness of φOp!
  obtain ⟨hFuncP_raw, _, _⟩ := hOpAll {x // P x} mP hZFP_rawP
  have hFuncP : ∀ X R : {x // P x}, ∃! p : {x // P x} × {x // P x},
      exEv.choose mP ![X, R, p.1, p.2] Empty.elim φOp := by
    intro X R; obtain ⟨p, hp, hpu⟩ := hFuncP_raw X R
    exact ⟨p, (ev_eq_raw mP φOp ![X, R, p.1, p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw mP φOp ![X, R, q.1, q.2]).mp hq)⟩
  obtain ⟨hValPU, hValPZ, hValPS, hValPL⟩ := (exTransfiniteL φOp).choose_spec {x // P x} mP hZFP hFuncP
  have hOpAbs : ∀ X R Y R' : {x // P x},
      exEv.choose mP ![X, R, Y, R'] Empty.elim φOp ↔
      exEv.choose mem ![X.1, R.1, Y.1, R'.1] Empty.elim φOp := fun X R Y R' =>
    (ev_eq_raw mP φOp ![X, R, Y, R']).trans
      ((hAbsRaw P hTransP hZFP_rawP X R Y R').trans (ev_eq_raw mem φOp ![X.1, R.1, Y.1, R'.1]).symm)
  -- Step 7: Prove (L_α^P, R_α^P) = (L_α^V, R_α^V) for all α ∈ Ord^V by definable ord_trans_ind!
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind ![#0] Empty.elim ▹ φS) ⋏ Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP := by
    intro x; dsimp only [P, φP]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
    exact and_congr (ev_congr mem φS (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).symm Iff.rfl
  let relVal : SetTheorySemisentence 3 := (exRelativize φP).choose φVal
  have hRelVal_iff : ∀ a b c : {x // P x},
      exEv.choose mem ![a.1, b.1, c.1] Empty.elim relVal ↔
      exEv.choose mP ![a, b, c] Empty.elim φVal := by
    intro a b c
    have h := (exRelativize φP).choose_spec mem P hφP_iff ![a, b, c] Empty.elim φVal
    refine (ev_congr mem relVal ?_ ?_).trans h
    · funext i; fin_cases i <;> rfl
    · funext w; exact w.elim
  let φAgree : SetTheorySemiproposition 1 :=
    (Rew.bind ![#0] Empty.elim ▹ φP) ⋏
    (∃¹ (∃¹ ((Rew.bind ![#1] Empty.elim ▹ φP) ⋏
            (Rew.bind ![#0] Empty.elim ▹ φP) ⋏
            (Rew.bind ![#2, #1, #0] Empty.elim ▹ relVal) ⋏
            (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal))))
  have hAgree_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φAgree ↔
      P α ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose mem ![α, X, R] Empty.elim relVal ∧
        exEv.choose mem ![α, X, R] Empty.elim φVal := by
    intro α; dsimp only [φAgree]
    rw [ev_and, ev_rew]
    refine and_congr
      ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).trans (hφP_iff α).symm) ?_
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_and, ev_and, ev_rew, ev_rew, ev_rew, ev_rew]
    refine and_congr
      ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)).trans (hφP_iff X).symm)
      (and_congr
        ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).trans (hφP_iff R).symm)
        (and_congr
          (ev_congr mem relVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))))
  have hAllAgree : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φAgree := by
    refine ord_trans_ind hZF φAgree (fun _ => eV) fun α hα ih_raw => (hAgree_iff α).mpr ?_
    have ih : ∀ β, mem β α → P β ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose mem ![β, X, R] Empty.elim relVal ∧ exEv.choose mem ![β, X, R] Empty.elim φVal :=
      fun β hβα => (hAgree_iff β).mp (ih_raw β hβα)
    -- Every ordinal α ∈ Ord^V satisfies P α (via α ∈ L_{succ α}!)
    have hαP : P α := by
      obtain ⟨α', hα'⟩ := exists_succ hZF α
      have hα'Ord := ord_succ hα hα'
      obtain ⟨⟨Y, R'⟩, hV', _⟩ := hValU α' hα'Ord
      have hαY := ((hOrdInL α' Y R' hα'Ord hV' α).mpr ((hα' α).mpr (Or.inl rfl))).1
      exact ⟨Y, (hS_iff Y).mpr ⟨α', hα'Ord, R', hV'⟩, hαY⟩
    let αP : {x // P x} := ⟨α, hαP⟩
    have hαPOrd : exEv.choose mP ![αP] Empty.elim exIsOrd.choose :=
      (isOrd_abs_trans P hTransP α hαP).mpr hα
    obtain ⟨⟨XP, RP⟩, hVP, _⟩ := hValPU αP hαPOrd
    obtain ⟨⟨XV, RV⟩, hVV, _⟩ := hValU α hα
    have hEqPair : XP.1 = XV ∧ RP.1 = RV := by
      rcases ord_cases hZF hα with hEmp | ⟨β, hβα, hαs⟩ | hLim
      · obtain ⟨hXVemp, hRVemp⟩ := hValZ α XV RV hEmp hVV
        obtain ⟨hXPemp, hRPemp⟩ := hValPZ αP XP RP (fun z hz => hEmp z.1 hz) hVP
        refine ⟨(hExt XP.1 XV).mpr fun z => ⟨fun hz => False.elim (hXPemp ⟨z, hTransP z XP.1 XP.2 hz⟩ hz), fun hz => False.elim (hXVemp z hz)⟩,
                (hExt RP.1 RV).mpr fun z => ⟨fun hz => False.elim (hRPemp ⟨z, hTransP z RP.1 RP.2 hz⟩ hz), fun hz => False.elim (hRVemp z hz)⟩⟩
      · obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih β hβα
        let βP : {x // P x} := ⟨β, hβP⟩
        have hβPOrd : exEv.choose mP ![βP] Empty.elim exIsOrd.choose :=
          (isOrd_abs_trans P hTransP β hβP).mpr (ord_mem hα hβα)
        have hVβP : exEv.choose mP ![βP, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩] Empty.elim φVal :=
          (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
        have hαPs : ∀ z : {x // P x}, mP z αP ↔ z = βP ∨ mP z βP := fun z => by
          change mem z.1 α ↔ z = βP ∨ mem z.1 β; rw [hαs z.1, Subtype.ext_iff]
        have hOpP := hValPS βP αP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩ XP RP hβPOrd hαPs hVβP hVP
        have hOpV1 : exEv.choose mem ![Xβ, Rβ, XP.1, RP.1] Empty.elim φOp :=
          (hOpAbs ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩ XP RP).mp hOpP
        have hOpV2 : exEv.choose mem ![Xβ, Rβ, XV, RV] Empty.elim φOp :=
          hValS β α Xβ Rβ XV RV (ord_mem hα hβα) hαs hVβV hVV
        obtain ⟨_, _, hUop⟩ := hFunc Xβ Rβ
        have heq := (hUop (XP.1, RP.1) hOpV1).trans (hUop (XV, RV) hOpV2).symm
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
        have hαPLim : exEv.choose mP ![αP] Empty.elim exIsLimit.choose := by
          rw [exIsLimit.choose_spec]
          refine ⟨let ⟨z, hz⟩ := hLim'.1; ⟨⟨z, hTransP z α hαP hz⟩, hz⟩, fun βP hβP => ?_⟩
          obtain ⟨γ, hγα, hγs⟩ := hLim'.2 βP.1 hβP
          refine ⟨⟨γ, hTransP γ α hαP hγα⟩, hγα, fun z => by
            change mem z.1 γ ↔ z = βP ∨ mem z.1 βP.1; rw [hγs z.1, Subtype.ext_iff]⟩
        obtain ⟨hXPlim, hRPlim⟩ := hValPL αP XP RP hαPOrd hαPLim hVP
        obtain ⟨hXVlim, hRVlim⟩ := hValL α XV RV hα hLim hVV
        refine ⟨(hExt XP.1 XV).mpr fun z => ?_, (hExt RP.1 RV).mpr fun q => ?_⟩
        · constructor
          · intro hz
            obtain ⟨βP, hβP, AP, BP, hVβP, hzA⟩ := (hXPlim ⟨z, hTransP z XP.1 XP.2 hz⟩).mp hz
            obtain ⟨_, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            obtain ⟨_, _, hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hAeq : AP = ⟨Xβ, hXβP⟩ := congrArg Prod.fst ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩) hVβP2).symm)
            have hA1 : AP.1 = Xβ := congrArg Subtype.val hAeq
            exact (hXVlim z).mpr ⟨βP.1, hβP, Xβ, Rβ, hVβV, hA1 ▸ hzA⟩
          · intro hz
            obtain ⟨β, hβα, A, B, hVβV, hzA⟩ := (hXVlim z).mp hz
            obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV2⟩ := ih β hβα
            obtain ⟨_, _, hUβV⟩ := hValU β (ord_mem hα hβα)
            have hAeq : A = Xβ := congrArg Prod.fst ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hzXβ : mem z Xβ := hAeq ▸ hzA
            have hzP : P z := hTransP z Xβ hXβP hzXβ
            have hVβP := (hRelVal_iff ⟨β, hβP⟩ ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            exact (hXPlim ⟨z, hzP⟩).mpr ⟨⟨β, hβP⟩, hβα, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩, hVβP, hzXβ⟩
        · constructor
          · intro hq
            obtain ⟨βP, hβP, AP, BP, hVβP, hqB⟩ := (hRPlim ⟨q, hTransP q RP.1 RP.2 hq⟩).mp hq
            obtain ⟨_, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            obtain ⟨_, _, hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hBeq : BP = ⟨Rβ, hRβP⟩ := congrArg Prod.snd ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩) hVβP2).symm)
            have hB1 : BP.1 = Rβ := congrArg Subtype.val hBeq
            exact (hRVlim q).mpr ⟨βP.1, hβP, Xβ, Rβ, hVβV, hB1 ▸ hqB⟩
          · intro hq
            obtain ⟨β, hβα, A, B, hVβV, hqB⟩ := (hRVlim q).mp hq
            obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV2⟩ := ih β hβα
            obtain ⟨_, _, hUβV⟩ := hValU β (ord_mem hα hβα)
            have hBeq : B = Rβ := congrArg Prod.snd ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hqRβ : mem q Rβ := hBeq ▸ hqB
            have hqP : P q := hTransP q Rβ hRβP hqRβ
            have hVβP := (hRelVal_iff ⟨β, hβP⟩ ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            exact (hRPlim ⟨q, hqP⟩).mpr ⟨⟨β, hβP⟩, hβα, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩, hVβP, hqRβ⟩
    refine ⟨hαP, XV, RV, hEqPair.1 ▸ XP.2, hEqPair.2 ▸ RP.2, ?_, hVV⟩
    have hRel := (hRelVal_iff αP XP RP).mpr hVP
    rw [hEqPair.1, hEqPair.2] at hRel; exact hRel
  -- Step 8: Assemble all 6 clauses of parent H1!
  refine ⟨φS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hSX; exact hTransS X ((ev_eq_raw mem φS ![X]).mpr hSX)
  · intro X Y hSX hSY; exact hTrichS X Y ((ev_eq_raw mem φS ![X]).mpr hSX) ((ev_eq_raw mem φS ![Y]).mpr hSY)
  · intro C hC
    obtain ⟨U, hSU, hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw mem φS ![X]).mpr (hC X hXC))
    exact ⟨U, (ev_eq_raw mem φS ![U]).mp hSU, hU⟩
  · intro A hA
    obtain ⟨X, hSX, hX⟩ := hCoverS A (fun a haA =>
      let ⟨Y, hSY, haY⟩ := hA a haA; ⟨Y, (ev_eq_raw mem φS ![Y]).mpr hSY, haY⟩)
    exact ⟨X, (ev_eq_raw mem φS ![X]).mp hSX, hX⟩
  · intro X hSX k ψ p
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X ((ev_eq_raw mem φS ![X]).mpr hSX) k ψ p
    exact ⟨Y, (ev_eq_raw mem φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
      (exists_congr fun hu => ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p))⟩
  · intro X hSX
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp ((ev_eq_raw mem φS ![X]).mpr hSX)
    obtain ⟨_, hWOX, _⟩ := hStage α X R hα hV
    obtain ⟨_, hAsym, hMin⟩ := (hWO_iff_raw X R).mp hWOX
    obtain ⟨_, X', R', _, hR'P, _, hV'⟩ := (hAgree_iff α).mp (hAllAgree α hα)
    obtain ⟨_, _, hU⟩ := hValU α hα
    have heq := (hU (X, R) hV).trans (hU (X', R') hV').symm
    have hReq : R = R' := congrArg Prod.snd heq
    have hRP : P R := hReq ▸ hR'P
    obtain ⟨W, hSW, hRW⟩ := hRP
    refine ⟨R, ⟨W, (ev_eq_raw mem φS ![W]).mp hSW, hRW⟩, ?_, ?_⟩
    · intro a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      exact hAsym a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mpr h1⟩,
        ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mpr h2⟩⟩
    · intro W0 hW0 hW0ne
      obtain ⟨m, hmW0, hmMin⟩ := hMin W0 hW0 hW0ne
      exact ⟨m, hmW0, fun y hy hne =>
        let ⟨q, hqR, hqk⟩ := hmMin y hy hne
        ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mp hqk⟩⟩

end OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1
