import Mathlib

/-!
The source asks for a bound for D(n,Q)/d(n,Q), where the prime sets are equal
and the cutoff is strict. The estimate below is uniform in n, with an integer
splitting parameter t. With L = ceil(log₂ Q) and t about (log₂ L)/2 it gives
exp(O(log Q / log log Q)), the order of upper bound mentioned by the author.
The denominator is positive for Q ≥ 2 since 1 divides n.
Source: https://mathoverflow.net/questions/187287
-/

namespace OMA.S_mo_187287

theorem main : ∀ (n Q L t : ℕ), 0 < n → 2 ≤ Q → Q ≤ 2^L → 0 < t →
    ((Finset.Ico 1 Q).filter (fun m => m.primeFactors = n.primeFactors)).card ≤
      ((Finset.Ico 1 Q).filter (fun d => d ∣ n)).card *
        ((L+1)^(2^t) * 2^(2*(L/t)+1)) := by sorry

end OMA.S_mo_187287
