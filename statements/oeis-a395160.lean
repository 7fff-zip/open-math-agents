import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
/-!
# Odd divisors in symmetric two-dense blocks
Source: https://oeis.org/A395160 (Omar E. Pol, 2026)
Credit: @NOELOO6

Cuts separate consecutive divisors with ratio greater than two. Block indices
are one-based. Region count uses the independent adjacent-divisor formula
of A237271. The symmetric parts A237270 can be read as the average of
opposite full-divisor weights (Höft, Theorem 3, March 21 2026,
https://oeis.org/A237270/a237270_4.pdf). The new assertions concern the
odd-only weights. The proof also decomposes the widths of the original
consecutive-partition paths into integer intervals, identifies their
connected blocks, and computes their areas.
-/
namespace OMA.S_oeis_a395160
open Finset

def cuts (n : ℕ) := (n.divisors ×ˢ n.divisors).filter fun p =>
  2*p.1<p.2 ∧ ∀ e∈n.divisors, e≤p.1 ∨ p.2≤e

def rank (n x : ℕ) := 1+((cuts n).filter (fun p => p.2≤x)).card

def oddDiv (n : ℕ) := n.divisors.filter fun d => ¬2∣d

def scale (n : ℕ) := 2^(n.factorization 2+1)-1

def blocks (n : ℕ) := 1+(cuts n).card

def oddWeight (n k : ℕ) := ∑ d∈oddDiv n,if rank n d=k then d else 0

def allWeight (n k : ℕ) := ∑ d∈n.divisors,if rank n d=k then d else 0

def other (n k : ℕ) := blocks n+1-k

def row (n k : ℕ) : ℚ := ((oddWeight n k:ℚ)+oddWeight n (other n k))/2

def symmetricPart (n k : ℕ) : ℚ := ((allWeight n k:ℚ)+allWeight n (other n k))/2

def oddPart (n : ℕ) := n/2^(n.factorization 2)

def leftEnd (n d : ℕ) : ℤ := (d:ℤ)-2*((n/d:ℕ):ℤ)

def rightEnd (n d : ℕ) := -leftEnd n (oddPart n/d)

noncomputable def cells (n d : ℕ) := Icc ((leftEnd n d+1)/2) ((rightEnd n d-1)/2)

def regionCount (n : ℕ) := 1+(((n.divisors ×ˢ n.divisors).filter fun p =>
  p.1<p.2 ∧ 2*p.1≤p.2 ∧ ¬2∣p.2 ∧ ∀ e∈n.divisors, e≤p.1 ∨ p.2≤e).card)

theorem main : ∀ n : ℕ, 0<n →
    blocks n=regionCount n ∧ ∀ k : ℕ, 1≤k → k≤blocks n →
    (∃ z : ℕ,row n k=(z:ℚ)) ∧
    row n k=((oddWeight n k:ℚ)+oddWeight n (regionCount n+1-k))/2 ∧
    row n k=symmetricPart n k/(scale n:ℚ) ∧
    row n k=symmetricPart n k*(∑ d∈oddDiv n,(d:ℚ))/(∑ d∈n.divisors,(d:ℚ)) ∧
    symmetricPart n k=∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ) := by
  sorry

end OMA.S_oeis_a395160
