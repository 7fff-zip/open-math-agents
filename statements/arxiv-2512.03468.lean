import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-!
# Adjacent prime-power congruences for Lucas V sequences

Ross, Shen and Cai, Cyclotomic Congruences and Lucas Sequences,
Corollary 2.4(c), its unconditional congruence:
https://arxiv.org/abs/2512.03468

The recurrence has V(0)=2, V(1)=P and V(n+2)=P*V(n+1)-Q*V(n).
With k shifted by one for indexing, the congruence is modulo p^(k+1).
-/

namespace OMA.S_arxiv_2512_03468

def V (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | n+2 => P * V P Q (n+1) - Q * V P Q n

theorem main : ∀ (P Q : ℤ) (p k n : ℕ), p.Prime → 0 < n →
    Int.ModEq ((p : ℤ)^(k+1)) (V P Q (p^(k+1)*n)) (V P Q (p^k*n)) := by
  sorry

end OMA.S_arxiv_2512_03468
