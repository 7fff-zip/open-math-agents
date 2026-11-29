import FormalConjectures.GreensOpenProblems.«44»

-- Reduction Green44.green_44.R1 of Green's Open Problem 44
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Non-dependent pure-ℕ residue-sieve reduction of Green's Open Problem 44

Mapping each residue set `A i : Finset (ZMod (p i))` through the canonical bijection
`ZMod.val : ZMod (p i) → {r : ℕ | r < p i}` eliminates the dependent `ZMod (p i)` family
completely, turning the modular condition `(x : ZMod (p i)) ∉ A i` into `x % p i ∉ R i` for a
plain function `R : Fin 1000 → Finset ℕ` with `∀ r ∈ R i, r < p i` and `(R i).card = p i / 2`,
while replacing `StrictMono p` by the adjacent-step check `∀ i : Fin 999, p i.castSucc < p i.succ`.
-/

namespace OMA.R_Green44_green_44_R1

/-- Bridge: `ZMod.val` transport and adjacent-step monotonicity reduce `Green44.green_44` to a
non-dependent pure-`ℕ` residue-class sieve bound. -/
def H1 : Prop :=
  (∀ (N : ℕ) (p : Fin 1000 → ℕ) (R : Fin 1000 → Finset ℕ),
    (∀ i, (p i).Prime) →
    (∀ i : Fin 999, p i.castSucc < p i.succ) →
    (p 999) ^ 10 < N ^ 9 →
    (∀ i, ∀ r ∈ R i, r < p i) →
    (∀ i, (R i).card = (p i) / 2) →
    10 * ((Finset.Icc 1 N).filter fun x => ∀ i : Fin 1000, x % p i ∉ R i).card ≤ N) →
  ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
    let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
    (∀ i, (p i).Prime) →
    StrictMono p →
    (p 999) ^ 10 < N ^ 9 →
    (∀ i, (A i).card = (p i) / 2) →
    10 * remaining.card ≤ N

/-- Open core: pure-`ℕ` sieve bound removing `p i / 2` residues `< p i` modulo 1000 strictly
increasing primes `p 0 < ⋯ < p 999 < N ^ (9 / 10)`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (p : Fin 1000 → ℕ) (R : Fin 1000 → Finset ℕ),
    (∀ i, (p i).Prime) →
    (∀ i : Fin 999, p i.castSucc < p i.succ) →
    (p 999) ^ 10 < N ^ 9 →
    (∀ i, ∀ r ∈ R i, r < p i) →
    (∀ i, (R i).card = (p i) / 2) →
    10 * ((Finset.Icc 1 N).filter fun x => ∀ i : Fin 1000, x % p i ∉ R i).card ≤ N

theorem main : H1 → H2 → type_of% @Green44.green_44 :=
  fun h1 h2 => h1 h2

end OMA.R_Green44_green_44_R1
