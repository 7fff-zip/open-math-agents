import Mathlib

/-!
# Joint distribution of the level and leaf counts of a uniform recursive tree

Source: https://mathoverflow.net/questions/160660
Credit: @marcusbuffett

A history is the sequence of uniformly chosen parent labels. Its profile counts vertices by (depth, isLeaf). The recurrence groups all parents of each type, and computes any rational statistic F from the profile after n attachments. For the distribution of the leaf count at level h take an indicator of P (h,true) = l. Taking F(P) = P(h,true) gives its expectation. For a uniformly sampled vertex conditional on depth h, divide the expected leaf count by the expected total count there whenever this total is positive.
-/

namespace OMA.S_mo_160660

abbrev Kind := ℕ × Bool
abbrev Profile := Kind →₀ ℕ

def History : ℕ → Type
  | 0 => Unit
  | n+1 => History n × Fin (n+1)

instance histFintype : (n : ℕ) → Fintype (History n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (histFintype n) inferInstance

def labels : (n : ℕ) → History n → Fin (n+1) → Kind
  | 0, _ => fun _ => (0, true)
  | n+1, (H,p) =>
    let L := labels n H
    Fin.lastCases ((L p).1 + 1, true) (fun i => if i=p then ((L p).1,false) else L i)

noncomputable def profile {n : ℕ} (L : Fin (n+1) → Kind) : Profile :=
  ∑ i, Finsupp.single (L i) 1

noncomputable def grow (P : Profile) (v : Kind) :=
  (P - Finsupp.single v 1) + Finsupp.single (v.1,false) 1 + Finsupp.single (v.1+1,true) 1

noncomputable def tally : ℕ → (Profile → ℚ) → ℚ
  | 0, F => F (Finsupp.single (0,true) 1)
  | n+1, F => tally n fun P => P.sum fun v c => c * F (grow P v)

theorem main : ∀ (n : ℕ) (F : Profile → ℚ),
    Fintype.card (History n) = n.factorial ∧
    (∑ H : History n, F (profile (labels n H))) / n.factorial = tally n F / n.factorial := by sorry

end OMA.S_mo_160660
