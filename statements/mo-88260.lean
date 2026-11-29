import Mathlib

/-!
# Padé approximations of e

Source: https://mathoverflow.net/questions/88260/pad%c3%a9-approximations-of-e
Credit: @xor2k

The question reads:
  Let $R_{s,t}(z)$ be the Padé approximants of $e^z$, and define $r_{s,t} = R_{s,t}(1)$. [...]
  We focus on a secondary diagonal $s + t = n$ for $n \geq 2$. Its entries
  $r_{n,0},r_{n-1,1},\ldots,r_{0,n}$ are alternately lower bounds and upper bounds on $e$. The
  sequence of lower bounds has the property that
  $$ r_{n,0} < r_{n,2} < \cdots < r_{n-2\lfloor n/4\rfloor,2\lfloor n/4\rfloor} \geq
     r_{n-2\lfloor n/4\rfloor-2,2\lfloor n/4\rfloor+2} > \cdots, $$
  with equality when $n = 4k+3$. The sequence of upper bounds enjoys a similar property:
  $$ r_{n,1} > r_{n,3} > \cdots > r_{n-2\lfloor (n-2)/4 \rfloor - 1,2\lfloor (n-2)/4 \rfloor + 1}
     \leq r_{n - 2\lfloor (n-2)/4 \rfloor - 3,2\lfloor (n-2)/4 \rfloor + 3} < \cdots, $$
  with equality when $n = 4k+1$. [...]
  These properties of the sequence $r_{n,0},\ldots,r_{0,n}$ were observed experimentally. Why do
  they hold?
  Edit: Let $I_n = [r_{n-2\lfloor n/4\rfloor,2\lfloor n/4\rfloor}, r_{n-2\lfloor (n-2)/4 \rfloor -
  1,2\lfloor (n-2)/4 \rfloor + 1}]$ be the interval constituting of the best bounds in the
  secondary diagonal $s+t=n$. Then experimentally, $$ I_2 \supset I_3 \supset I_4 \supset \cdots, $$
  i.e. the bounds get tighter. Why is that?

What is stated: the observed properties, for every `n ≥ 2`: the chain of lower bounds, the chain
of upper bounds, and the nesting of the intervals. The bound `(-1)^t e > r_{s,t}` and the
intersection of the `I_n` (both said to be easy) are not stated.

Reading choices:
* `R_{s,t}` has numerator degree `s` and denominator degree `t` (so `r_{n,0}` is the Taylor
  polynomial, a lower bound, as in the question); it is given by the classical explicit formulas
  `P_{s,t}(z) = ∑_{j ≤ s} (s+t-j)! s! / ((s+t)! j! (s-j)!) z^j` and
  `Q_{s,t}(z) = ∑_{j ≤ t} (s+t-j)! t! / ((s+t)! j! (t-j)!) (-z)^j`, evaluated at `z = 1`.
* The question's `r_{n,2}` and `r_{n,1} > r_{n,3}` (first terms of the chains, off the diagonal
  as written) are read as `r_{n-2,2}`, `r_{n-1,1}`, `r_{n-3,3}`; the lower chain is `L i = r_{n-2i,2i}`, the upper chain `U i = r_{n-2i-1,2i+1}`.
* The chains are written as displayed: strict steps up to and after the turning index, `≥`
  (resp. `≤`) at the turning index; 'with equality when n = 4k+3' (resp. 4k+1) is read as:
  equality at the turning step holds exactly when `n % 4 = 3` (resp. `n % 4 = 1`).
* For `n = 2` the upper chain has the single entry `r_{1,1}`; the turning step is stated only
  when its second entry exists (`2M' + 3 ≤ n`).
* `⊃` is read as `⊇`, i.e. the left end does not decrease and the right end does not increase.
-/

namespace OMA.S_mo_88260

/-- Numerator of the Padé approximant `R_{s,t}` of `e^z`, evaluated at `z = 1`. -/
def padeNum (s t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (s + 1), ((s + t - j).factorial * s.factorial : ℚ) /
    ((s + t).factorial * j.factorial * (s - j).factorial)

/-- Denominator of the Padé approximant `R_{s,t}` of `e^z`, evaluated at `z = 1`. -/
def padeDen (s t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t + 1), (-1) ^ j * ((s + t - j).factorial * t.factorial : ℚ) /
    ((s + t).factorial * j.factorial * (t - j).factorial)

/-- `r_{s,t} = R_{s,t}(1)`. -/
def r (s t : ℕ) : ℚ := padeNum s t / padeDen s t

/-- The lower bounds on the diagonal `s + t = n`: `L n i = r_{n-2i,2i}`. -/
def L (n i : ℕ) : ℚ := r (n - 2 * i) (2 * i)

/-- The upper bounds on the diagonal `s + t = n`: `U n i = r_{n-2i-1,2i+1}`. -/
def U (n i : ℕ) : ℚ := r (n - 2 * i - 1) (2 * i + 1)

/-- The observed chains of lower and upper bounds and the nesting of the intervals `I_n`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    -- lower bounds, turning index `n / 4`
    (∀ i, i < n / 4 → L n i < L n (i + 1)) ∧
    L n (n / 4) ≥ L n (n / 4 + 1) ∧ (L n (n / 4) = L n (n / 4 + 1) ↔ n % 4 = 3) ∧
    (∀ i, n / 4 < i → 2 * (i + 1) ≤ n → L n i > L n (i + 1)) ∧
    -- upper bounds, turning index `(n - 2) / 4`
    (∀ i, i < (n - 2) / 4 → U n i > U n (i + 1)) ∧
    (2 * ((n - 2) / 4) + 3 ≤ n →
      U n ((n - 2) / 4) ≤ U n ((n - 2) / 4 + 1) ∧
        (U n ((n - 2) / 4) = U n ((n - 2) / 4 + 1) ↔ n % 4 = 1)) ∧
    (∀ i, (n - 2) / 4 < i → 2 * i + 3 ≤ n → U n i < U n (i + 1)) ∧
    -- nesting `I_n ⊇ I_{n+1}`
    (L n (n / 4) ≤ L (n + 1) ((n + 1) / 4) ∧
      U (n + 1) ((n + 1 - 2) / 4) ≤ U n ((n - 2) / 4)) := by
  sorry

end OMA.S_mo_88260
