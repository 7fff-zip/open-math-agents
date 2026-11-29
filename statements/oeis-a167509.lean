import Mathlib

/-!
# A167509: least positive integer written with n different letters in French

Source: https://oeis.org/A167509

Name (from the entry): «Least positive integer written with n different letters when spelled
out in French.» Data (offset 2): 1, 6, 2, 3, 4, 17, 14, 22, 24, 53, 74, 92, 97, i.e. a(2) = 1
(un), a(3) = 6 (six), ..., a(9) = 22 (vingt-deux), a(10) = 24 (vingt-quatre), ...,
a(14) = 97 (quatre-vingt-dix-sept).

Conjecture (M. F. Hasler, Nov 18 2009, example section of the entry):
«Here, ‹vingt-quatre› is the first term which contains a letter occurring twice, and therefore
has a length greater than n; we conjecture that this is the case for all subsequent terms.»

Since vingt-quatre is a(10), the conjecture says: for every n >= 10 for which a(n) exists, the
French spelling of a(n) has more than n letters (equivalently, some letter occurs twice in it).

Formalization notes.
* `french k` is the French spelling of k for 1 <= k <= 999999, as a list of its letters, with
  spaces and hyphens removed (they are not letters; the entry, cf. A167508, counts letters
  only). It follows standard (traditional) French: 21, 31, 41, 51, 61 and 71 use «et»
  (vingt et un, ..., soixante et onze), 81 and 91 do not (quatre-vingt-un, quatre-vingt-onze);
  70-79 and 90-99 are soixante-dix..., quatre-vingt-dix...; vingt (in quatre-vingts) and cent
  take a plural s when multiplied and not followed by another numeral, and not before mille
  (quatre-vingts, deux cents, but quatre-vingt-un, deux cent un, deux cent mille); 100 is
  cent, 1000 is mille (never un cent, un mille); mille is invariable. No accented letter
  occurs below one million. These spellings reproduce the data of A167508 and of A167509.
* `numLetters k` is the number of different letters in `french k` (A167508(k)).
* a(n) is the least positive integer whose spelling has n different letters. The statement
  quantifies over every k that is the least element of {k : 0 < k < 10^6, numLetters k = n},
  and claims that the length of `french k` (its number of letters) is greater than n.
* Why the bound 10^6 loses nothing: every integer >= 1000 is spelled with one of mille,
  million, milliard, billion, ..., each of which contains a doubled l, so its spelling always
  has a letter occurring twice. If a(n) < 10^6 then a(n) is exactly the least element above;
  if a(n) >= 10^6 (or a(n) does not exist) the claim about a(n) holds for this reason
  alone. So the statement below is equivalent to the conjecture.
-/

namespace OMA.S_oeis_a167509

/-- The French words for 0 (empty), 1, ..., 16. -/
def unit : ℕ → List Char
  | 1 => ['u', 'n']
  | 2 => ['d', 'e', 'u', 'x']
  | 3 => ['t', 'r', 'o', 'i', 's']
  | 4 => ['q', 'u', 'a', 't', 'r', 'e']
  | 5 => ['c', 'i', 'n', 'q']
  | 6 => ['s', 'i', 'x']
  | 7 => ['s', 'e', 'p', 't']
  | 8 => ['h', 'u', 'i', 't']
  | 9 => ['n', 'e', 'u', 'f']
  | 10 => ['d', 'i', 'x']
  | 11 => ['o', 'n', 'z', 'e']
  | 12 => ['d', 'o', 'u', 'z', 'e']
  | 13 => ['t', 'r', 'e', 'i', 'z', 'e']
  | 14 => ['q', 'u', 'a', 't', 'o', 'r', 'z', 'e']
  | 15 => ['q', 'u', 'i', 'n', 'z', 'e']
  | 16 => ['s', 'e', 'i', 'z', 'e']
  | _ => []

/-- 0 (empty), 1, ..., 19: dix-sept, dix-huit, dix-neuf for 17, 18, 19. -/
def small (n : ℕ) : List Char :=
  if n ≤ 16 then unit n else unit 10 ++ unit (n - 10)

/-- The words for the tens 20, 30, 40, 50, 60. -/
def tens : ℕ → List Char
  | 2 => ['v', 'i', 'n', 'g', 't']
  | 3 => ['t', 'r', 'e', 'n', 't', 'e']
  | 4 => ['q', 'u', 'a', 'r', 'a', 'n', 't', 'e']
  | 5 => ['c', 'i', 'n', 'q', 'u', 'a', 'n', 't', 'e']
  | 6 => ['s', 'o', 'i', 'x', 'a', 'n', 't', 'e']
  | _ => []

/-- The conjunction et. -/
def et : List Char := ['e', 't']

/-- 0 (empty), 1, ..., 99. `final` says whether nothing follows (then 80 is quatre-vingts). -/
def below100 (n : ℕ) (final : Bool) : List Char :=
  if n < 20 then small n
  else if n < 70 then tens (n / 10) ++ (if n % 10 = 1 then et ++ unit 1 else unit (n % 10))
  else if n < 80 then tens 6 ++ (if n = 71 then et ++ unit 11 else small (n - 60))
  else unit 4 ++ tens 2 ++ (if n = 80 then (if final then ['s'] else []) else small (n - 80))

/-- The word cent. -/
def cent : List Char := ['c', 'e', 'n', 't']

/-- 0 (empty), 1, ..., 999. `final` says whether nothing follows (plural s of cents and of
quatre-vingts). -/
def below1000 (n : ℕ) (final : Bool) : List Char :=
  (if n / 100 = 0 then []
   else if n / 100 = 1 then cent
   else unit (n / 100) ++ cent ++ (if n % 100 = 0 ∧ final = true then ['s'] else [])) ++
  below100 (n % 100) final

/-- The word mille. -/
def mille : List Char := ['m', 'i', 'l', 'l', 'e']

/-- The French spelling of k, 1 <= k <= 999999, letters only (no spaces, no hyphens). -/
def french (k : ℕ) : List Char :=
  (if k / 1000 = 0 then []
   else if k / 1000 = 1 then mille
   else below1000 (k / 1000) false ++ mille) ++
  below1000 (k % 1000) true

/-- The number of different letters in the French spelling of k (A167508(k)). -/
def numLetters (k : ℕ) : ℕ := (french k).toFinset.card

/-- Conjecture: for n >= 10, a(n) (the least positive integer whose French spelling has n
different letters) is spelled with more than n letters. -/
theorem main :
    ∀ n : ℕ, 10 ≤ n → ∀ k : ℕ,
      IsLeast {m : ℕ | 0 < m ∧ m < 10 ^ 6 ∧ numLetters m = n} k →
        n < (french k).length := by
  sorry

end OMA.S_oeis_a167509
