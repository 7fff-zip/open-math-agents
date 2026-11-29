import OMAReductions.R_arxiv_2511_19744_R2
import Mathlib

/-! An unbounded supply of distinct reachable products is enough, independently of
any candidate n: a counterexample would have to be divisible by every such product.
The first transitions adjoin 11 and 23; after that 47, 461 and 1013 are all available. -/
namespace OMA.R_arxiv_2511_19744_R2_H1_R1
open OMA.S_arxiv_2511_19744

def H1 : Prop := ∀ n d q : ℕ, d ∣ n → q.Prime → 3 < q → ¬ q ∣ d → (q-1) ∣ 4*d →
  d*q ∣ n ∨ ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime n p

def H2 : Prop := ∀ P : ℕ → Prop, P 5 →
  (∀ d q : ℕ, P d → q.Prime → 3 < q → ¬ q ∣ d → (q-1) ∣ 4*d → P (d*q)) →
  ∀ B : ℕ, ∃ d : ℕ, B < d ∧ P d

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2.H1 := by
  intro hc hu n _ hn _ h5 _
  by_contra hw
  have hstep (d q : ℕ) (hd : d ∣ n) (hp : q.Prime) (hq : 3 < q) (hnew : ¬ q ∣ d) (hprev : q-1 ∣ 4*d) : d*q ∣ n :=
    (hc n d q hd hp hq hnew hprev).resolve_right hw
  obtain ⟨d,hd,hr⟩ := hu (fun d => d ∣ n) h5 hstep n
  have hpos : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
  exact (Nat.not_le_of_lt hd) (Nat.le_of_dvd hpos hr)
end OMA.R_arxiv_2511_19744_R2_H1_R1
