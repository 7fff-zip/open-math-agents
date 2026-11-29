import OMAReductions.R_wp_kusner_conjecture_R1

/-!
# Kusner's conjecture for the Manhattan distance in dimension 4

An equilateral set in `ℝ^4` with the `L^1` distance has at most 8 points
(Koolen, Laurent, Schrijver 2000). The proof below is self-contained and follows a different route
from the published one; it extends the proof used for dimension 3.

1. For `x ∈ ℝ^4` and `k < 8` put `ff k x = x0 ± x1 ± x2 ± x3` (the sign of `x_{i+1}` is `-` exactly when
   the binary digit `i` of `k` is one). Then `l1dist x y = max_k |ff k x - ff k y|` (`f_le`, `f_eq`).
2. Let `r > 0` be the common distance, `m_k` the least value of `ff k` on the set and
   `w_k = (ff k - m_k) / r`. Then `w_k ∈ [0, 1]`, every `w_k` takes the value `0` somewhere, and two
   distinct points have, in some coordinate `k`, the values `0` and `1` (`norm1`).
3. The eight forms span a space of dimension 4. Twenty integer combinations of them vanish
   identically (`F0`, ..., `F19`, each a list of terms `(coordinate, sign, magnitude)`), so the
   corresponding combinations `rv F_j` of the `w_k` are constant on the set. Each constant gets a code
   `q_j` (`2 n` if it equals `n`, `2 n + 1` if it lies strictly between `n` and `n + 1`).
4. Each point gets a type in `{0, 1, 2}^8` (`0`, `1`, or strictly between), written as a number
   `s < 3^8`. The type of a point satisfies, for each `j`, the condition `adm` relating `q_j` to the
   least and the largest value of `F_j` on the face of the cube described by the type (`rv_bounds`,
   `adm_of_real`).
5. Sets of types are bit masks (natural numbers below `2^6561`), and the set of types allowed by given
   bounds is computed with bitwise operations (`E`, `leM`, `geM`, `wM`; soundness in `E_spec`,
   `leM_sound`, `geM_sound`, `wM_sound`). There are 70 boxes of codes (`AN9`, `AN13`, `AN16`, `AN20`,
   bounding the first 9, 13, 16 or 20 codes), each with a list of at most 8 vertices of the cube
   `{0,1}^8` such that every type allowed in the box agrees with one of the vertices on all
   coordinates where the type is `0` or `1` (`hit9`, ..., `hit20`).
6. Every vector of codes that satisfies the forty relations `F_a + F_b = F_c + const` and the range
   bounds coming from step 2 lies in one of the boxes (`cover`, a finite search over about 16000
   partial vectors, organized by the level predicates `C0`, ..., `C20`).
7. Two distinct points cannot agree with the same vertex, so there are at most 8 points (`finish`).

The data (functionals, boxes, vertices) were found by computer; everything is checked here by the
kernel (`decide +kernel` on closed statements about natural numbers).
-/

namespace OMA.Kusner4

open OMA.S_wp_kusner_conjecture OMA.R_wp_kusner_conjecture_R1

/-! ### The finite part: types and bit masks -/

/-- Digit `k` in base 3 of the type index `s`. -/
def dg (s k : ℕ) : ℕ := s / 3 ^ k % 3

/-- Bit mask of the type indices `s < 3^8` whose digit `k` is `t`: the block of `3^k` ones at
position `t * 3^k`, repeated with period `3^(k+1)`. -/
def E (k t : ℕ) : ℕ :=
  (2 ^ 6561 - 1) / (2 ^ (3 ^ (k + 1)) - 1) * ((2 ^ (3 ^ k) - 1) <<< (t * 3 ^ k))

/-- Bit mask of all type indices. -/
def FULL : ℕ := 2 ^ 6561 - 1

/-- Least value of the functional `f` on the face of type `s`. A functional is a list of terms
`(k, hd, m)`: the term is `m * w_k` if `hd = 1` and `m * (1 - w_k)` if `hd = 0`. -/
def loT : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, hd, m) :: r, s => (if dg s k = hd then m else 0) + loT r s

/-- Largest value of the functional `f` on the face of type `s`. -/
def hiT : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, hd, m) :: r, s => (if dg s k = 1 - hd then 0 else m) + hiT r s

/-- Bit mask of the types `s` with `loT f s ≤ B`. -/
def leM : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => FULL
  | (k, hd, m) :: r, B =>
      ((E k (1 - hd) ||| E k 2) &&& leM r B) ||| (if m ≤ B then E k hd &&& leM r (B - m) else 0)

/-- Bit mask of the types `s` with `A ≤ hiT f s`. -/
def geM : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], A => if A = 0 then FULL else 0
  | (k, hd, m) :: r, A =>
      (E k (1 - hd) &&& geM r A) ||| ((E k hd ||| E k 2) &&& geM r (A - m))

/-- Bit mask of the types allowed by the bounds `(A, B)` on the first functionals. -/
def wM : List (List (ℕ × ℕ × ℕ)) → List (ℕ × ℕ) → ℕ
  | f :: fs, (A, B) :: bs => (leM f B &&& geM f A) &&& wM fs bs
  | _, _ => FULL

def cMl : List ℕ → ℕ → ℕ
  | [], _ => FULL
  | k :: r, v => (E k (v / 2 ^ k % 2) ||| E k 2) &&& cMl r v

/-- Bit mask of the types that agree with the vertex `v < 256` wherever they are `0` or `1`. -/
def cM (v : ℕ) : ℕ := cMl [0, 1, 2, 3, 4, 5, 6, 7] v

def hM : List ℕ → ℕ
  | [] => 0
  | v :: r => cM v ||| hM r

/-- The vertices listed in the box `a` (at most 8) meet every type allowed in the box. -/
def hitOK (fs : List (List (ℕ × ℕ × ℕ))) (a : List (ℕ × ℕ) × List ℕ) : Bool :=
  decide (a.2.length ≤ 8) && ((wM fs a.1 &&& hM a.2) == wM fs a.1)

/-- The codes `qs` lie in the box with bounds `bs`. -/
def inbox : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (A, B) :: bs, q :: qs => (decide (q / 2 ≤ B) && decide (A ≤ (q + 1) / 2)) && inbox bs qs

/-- Range check: a type with digit `kl` zero has `L ≤ loT`, one with digit `ku` zero has `hiT ≤ U`. -/
def rngOK (f : List (ℕ × ℕ × ℕ)) (kl L ku U : ℕ) : Bool :=
  ((E kl 0 &&& leM f (L - 1)) == 0) && ((E ku 0 &&& geM f (U + 1)) == 0)

/-- The code `q` is compatible with a face on which the functional ranges over `[L, H]`. -/
def adm (q L H : ℕ) : Prop := (L = H ∧ q = 2 * L) ∨ (2 * L < q ∧ q < 2 * H)

/-- Compatibility of three codes with a relation `x + y + k1 = z + k2`. -/
def relok (qa qb qc k1 k2 : ℕ) : Prop :=
  (qa % 2 = 1 ∧ qb % 2 = 1 →
      qa + qb + 2 * k1 ≤ qc + 2 * k2 + 1 ∧ qc + 2 * k2 ≤ qa + qb + 2 * k1 + 1) ∧
    (¬(qa % 2 = 1 ∧ qb % 2 = 1) → qa + qb + 2 * k1 = qc + 2 * k2)

instance relokDec (qa qb qc k1 k2 : ℕ) : Decidable (relok qa qb qc k1 k2) := by
  unfold relok
  infer_instance

/-! ### The data -/

def F0 : List (ℕ × ℕ × ℕ) := [(4, 1, 1), (5, 0, 1), (6, 0, 1), (7, 1, 1)]
def F1 : List (ℕ × ℕ × ℕ) := [(2, 1, 1), (3, 0, 1), (4, 0, 1), (5, 1, 1)]
def F2 : List (ℕ × ℕ × ℕ) := [(2, 1, 1), (3, 0, 1), (6, 0, 1), (7, 1, 1)]
def F3 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (2, 0, 1), (5, 0, 1), (6, 1, 1)]
def F4 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (3, 0, 1), (4, 0, 1), (6, 1, 1)]
def F5 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (3, 0, 1), (5, 0, 1), (7, 1, 1)]
def F6 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 0, 1), (2, 0, 1), (3, 1, 1)]
def F7 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 0, 1), (4, 0, 1), (5, 1, 1)]
def F8 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 0, 1), (6, 0, 1), (7, 1, 1)]
def F9 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (2, 0, 1), (4, 0, 1), (6, 1, 1)]
def F10 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (2, 0, 1), (5, 0, 1), (7, 1, 1)]
def F11 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (3, 0, 1), (4, 0, 1), (7, 1, 1)]
def F12 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (2, 0, 1), (4, 0, 1), (6, 1, 2), (7, 0, 1)]
def F13 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (2, 0, 1), (4, 1, 1), (5, 0, 2), (7, 1, 1)]
def F14 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (2, 1, 1), (3, 0, 2), (4, 0, 1), (7, 1, 1)]
def F15 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 0, 2), (3, 1, 1), (5, 1, 1), (6, 0, 1)]
def F16 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (2, 0, 2), (3, 1, 1), (5, 0, 1), (6, 1, 1)]
def F17 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (3, 0, 1), (4, 0, 2), (5, 1, 1), (6, 1, 1)]
def F18 : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (3, 0, 1), (5, 0, 1), (6, 0, 1), (7, 1, 2)]
def F19 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (1, 0, 1), (2, 0, 1), (4, 0, 1), (7, 1, 1)]

def FNO : List (List (ℕ × ℕ × ℕ)) :=
  [F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19]

def AN9 : List (List (ℕ × ℕ) × List ℕ) :=
  [([(1, 1), (2, 2), (1, 1), (2, 2), (2, 2), (1, 1), (3, 3), (3, 3), (2, 2)], [232, 113, 77, 43, 65, 125, 235, 40]),
   ([(1, 1), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (1, 1), (2, 2), (1, 1)], [68, 34, 238, 119, 116, 226, 46, 71]),
   ([(2, 2), (1, 1), (1, 1), (3, 3), (2, 2), (2, 2), (2, 2), (1, 1), (1, 1)], [80, 10, 250, 95, 92, 202, 58, 83]),
   ([(2, 2), (3, 3), (3, 3), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3), (3, 3)], [160, 5, 245, 175, 53, 197, 163, 172]),
   ([(3, 3), (1, 1), (2, 2), (2, 2), (1, 1), (2, 2), (3, 3), (2, 2), (3, 3)], [136, 17, 221, 187, 209, 29, 139, 184]),
   ([(3, 3), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (1, 1), (1, 1), (2, 2)], [212, 178, 142, 23, 20, 130, 190, 215]),
   ([(2, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1)], [80, 170, 10, 250, 83, 95, 92, 50]),
   ([(2, 1), (2, 2), (2, 1), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 2)], [43, 85, 40, 113, 77, 232, 235, 1]),
   ([(2, 1), (3, 2), (2, 2), (2, 1), (2, 2), (2, 1), (2, 1), (2, 2), (2, 1)], [68, 170, 34, 238, 71, 119, 116, 14]),
   ([(2, 2), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2)], [175, 85, 172, 5, 245, 160, 163, 197]),
   ([(3, 2), (2, 1), (2, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 2), (3, 2)], [187, 85, 184, 17, 221, 136, 139, 209]),
   ([(3, 2), (2, 2), (3, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (2, 2)], [212, 170, 178, 142, 215, 23, 20, 190]),
   ([(1, 1), (3, 2), (2, 1), (2, 2), (3, 2), (2, 1), (2, 2), (3, 2), (2, 1)], [34, 232, 77, 119, 108, 99, 96, 111]),
   ([(2, 1), (2, 1), (1, 1), (3, 2), (2, 2), (2, 1), (3, 2), (2, 2), (2, 1)], [10, 232, 113, 95, 120, 75, 72, 123]),
   ([(2, 1), (2, 2), (2, 1), (3, 2), (3, 2), (2, 2), (2, 1), (2, 1), (1, 1)], [2, 114, 78, 84, 87, 234]),
   ([(2, 1), (3, 2), (2, 2), (2, 1), (2, 2), (2, 1), (3, 2), (3, 3), (3, 2)], [13, 168, 33, 171, 237, 117]),
   ([(2, 1), (3, 3), (3, 2), (2, 1), (3, 2), (2, 2), (2, 1), (3, 2), (2, 2)], [160, 238, 5, 119, 36, 231, 228, 39]),
   ([(2, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (3, 3), (3, 2), (3, 2)], [49, 168, 171, 9, 249, 93]),
   ([(2, 2), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (1, 1), (2, 1), (2, 1)], [206, 84, 6, 246, 87, 162]),
   ([(3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (2, 2), (3, 2), (2, 1), (2, 2)], [136, 250, 17, 95, 24, 219, 216, 27]),
   ([(3, 2), (2, 1), (2, 2), (3, 2), (2, 2), (3, 2), (2, 1), (1, 1), (2, 1)], [242, 18, 222, 84, 87, 138]),
   ([(3, 3), (2, 1), (3, 2), (2, 2), (2, 1), (3, 2), (2, 2), (2, 1), (3, 2)], [136, 178, 23, 221, 156, 147, 144, 159]),
   ([(3, 2), (2, 2), (3, 2), (2, 1), (2, 1), (2, 2), (3, 2), (3, 2), (3, 3)], [253, 168, 177, 171, 141, 21]),
   ([(3, 2), (3, 2), (3, 3), (2, 1), (2, 2), (3, 2), (2, 1), (2, 2), (3, 2)], [160, 142, 23, 245, 180, 135, 132, 183]),
   ([(2, 1), (3, 2), (3, 2), (3, 2), (3, 3), (3, 2), (2, 1), (3, 2), (2, 2)], [206, 4, 119, 224, 7, 162, 231, 69]),
   ([(3, 2), (2, 1), (2, 1), (3, 3), (3, 2), (3, 2), (3, 2), (2, 1), (2, 2)], [242, 16, 95, 200, 19, 138, 219, 81]),
   ([(2, 1), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 2), (2, 1)], [11, 113, 232, 72, 120, 123, 93, 42]),
   ([(2, 1), (2, 1), (2, 1), (3, 2), (3, 2), (2, 2), (3, 2), (2, 2), (2, 1)], [112, 10, 93, 123, 72, 75, 234, 81]),
   ([(2, 1), (2, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 1), (2, 1), (2, 1)], [232, 114, 78, 2, 87, 126, 42, 84]),
   ([(2, 1), (3, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 2), (3, 2), (2, 1)], [35, 77, 232, 96, 108, 111, 117, 42]),
   ([(2, 1), (3, 2), (2, 1), (3, 2), (3, 2), (2, 2), (2, 2), (3, 2), (2, 1)], [76, 34, 117, 111, 96, 99, 234, 69]),
   ([(2, 1), (3, 2), (2, 2), (2, 2), (3, 2), (2, 2), (3, 2), (3, 2), (3, 2)], [117, 33, 237, 168, 13, 225, 69, 171]),
   ([(2, 1), (3, 2), (3, 2), (2, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 2)], [239, 5, 160, 228, 36, 39, 117, 174]),
   ([(2, 2), (2, 1), (2, 1), (3, 2), (2, 2), (2, 2), (3, 2), (3, 2), (3, 2)], [93, 9, 249, 168, 49, 201, 81, 171]),
   ([(2, 2), (3, 2), (3, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 1), (2, 1)], [160, 6, 246, 206, 87, 54, 174, 84]),
   ([(3, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 1), (2, 2)], [251, 17, 136, 216, 24, 27, 93, 186]),
   ([(3, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 2), (2, 1), (2, 1), (2, 1)], [136, 18, 222, 242, 87, 30, 186, 84]),
   ([(3, 2), (2, 1), (3, 2), (2, 1), (2, 1), (2, 2), (2, 2), (2, 1), (3, 2)], [179, 221, 136, 144, 156, 159, 21, 186]),
   ([(3, 2), (2, 1), (3, 2), (3, 2), (2, 2), (3, 2), (2, 2), (2, 1), (3, 2)], [220, 178, 21, 159, 144, 147, 138, 213]),
   ([(3, 2), (2, 2), (3, 2), (2, 2), (2, 2), (3, 2), (3, 2), (3, 2), (3, 2)], [21, 177, 141, 168, 253, 129, 213, 171]),
   ([(3, 2), (3, 2), (3, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 2), (3, 2)], [143, 245, 160, 132, 180, 183, 21, 174]),
   ([(3, 2), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 1), (2, 2), (3, 2)], [244, 142, 21, 183, 132, 135, 162, 213]),
   ([(2, 1), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 1), (3, 2), (2, 2)], [4, 238, 117, 39, 228, 231, 162, 69]),
   ([(3, 2), (2, 1), (2, 1), (3, 2), (2, 2), (3, 2), (3, 2), (2, 1), (2, 2)], [16, 250, 93, 27, 216, 219, 138, 81]),
   ([(3, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2), (3, 2), (3, 2)], [171, 177, 141, 253, 61, 168, 21])]

def AN13 : List (List (ℕ × ℕ) × List ℕ) :=
  [([(2, 2), (2, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 2)], [48, 12, 252, 63, 21, 170, 60]),
   ([(2, 2), (2, 2), (2, 2), (3, 3), (3, 3), (3, 3), (2, 2), (2, 2), (2, 2), (3, 3), (3, 3), (3, 3), (4, 4)], [192, 3, 243, 207, 170, 85, 195]),
   ([(1, 1), (2, 2), (1, 1), (2, 2), (2, 2), (1, 1), (2, 2), (2, 2), (1, 1), (2, 2), (1, 1), (1, 1), (4, 4)], [112, 76, 42, 127, 104, 122, 110, 232]),
   ([(2, 2), (2, 2), (2, 2), (1, 1), (1, 1), (1, 1), (3, 3), (3, 3), (3, 3), (2, 2), (2, 2), (2, 2), (2, 2)], [168, 49, 13, 253, 61, 185, 173, 43]),
   ([(1, 1), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (2, 2), (3, 3), (4, 4)], [224, 69, 35, 239, 103, 97, 227, 113]),
   ([(2, 2), (1, 1), (1, 1), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (3, 3), (2, 2), (4, 4)], [200, 81, 11, 251, 91, 73, 203, 77]),
   ([(3, 3), (2, 2), (3, 3), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3), (1, 1), (2, 2), (2, 2), (1, 1)], [176, 140, 21, 191, 148, 188, 157, 49]),
   ([(2, 1), (2, 2), (2, 1), (2, 1), (2, 1), (1, 1), (2, 2), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1), (3, 3)], [48, 12, 63, 42, 252, 84]),
   ([(3, 2), (2, 2), (3, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (3, 2), (2, 2), (3, 2), (3, 2), (3, 2)], [1, 213, 191, 176, 140, 128, 179, 143]),
   ([(2, 2), (2, 2), (2, 2), (3, 2), (3, 2), (3, 2), (2, 1), (2, 1), (2, 1), (2, 2), (2, 2), (2, 2), (4, 3)], [64, 170, 2, 51, 15, 242, 206, 87]),
   ([(2, 2), (3, 2), (3, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 1), (2, 2), (3, 2)], [32, 204, 244, 21, 191, 4, 174, 55]),
   ([(3, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 2), (2, 2), (2, 1), (2, 2), (2, 1), (2, 2), (2, 1), (3, 2)], [8, 240, 220, 21, 191, 16, 186, 31]),
   ([(3, 2), (2, 2), (3, 2), (2, 1), (2, 1), (3, 2), (2, 2), (2, 2), (3, 2), (2, 1), (3, 2), (3, 2), (2, 2)], [21, 212, 144, 159, 179, 140]),
   ([(3, 2), (2, 2), (3, 2), (3, 2), (3, 2), (3, 2), (2, 2), (2, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 3)], [3, 130, 192, 243, 207, 85])]

def AN16 : List (List (ℕ × ℕ) × List ℕ) :=
  [([(2, 2), (3, 3), (3, 3), (2, 2), (3, 3), (3, 3), (1, 1), (2, 2), (2, 2), (2, 2), (2, 2), (3, 3), (3, 3), (3, 3), (5, 5), (2, 2)], [196, 162, 7, 247, 134, 224, 199]),
   ([(3, 3), (1, 1), (2, 2), (3, 3), (2, 2), (3, 3), (2, 2), (1, 1), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (5, 5), (3, 3), (2, 2)], [208, 138, 19, 223, 146, 200, 211]),
   ([(2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (3, 3), (3, 3), (3, 3), (2, 2)], [84, 50, 14, 254, 23, 94, 112, 0]),
   ([(2, 1), (2, 2), (2, 1), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (2, 1), (3, 2), (2, 2), (2, 2), (4, 4), (3, 3), (3, 3), (3, 2)], [2, 64, 240, 204, 85, 234, 115, 79]),
   ([(2, 1), (3, 2), (2, 2), (2, 1), (2, 2), (2, 1), (2, 2), (3, 2), (2, 2), (2, 2), (2, 1), (2, 2), (3, 3), (2, 2), (3, 3), (4, 3)], [4, 170, 47, 253, 49, 32, 236, 117]),
   ([(2, 2), (2, 1), (2, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 1), (3, 3), (3, 3), (2, 2), (4, 3)], [16, 170, 59, 253, 13, 8, 248, 93]),
   ([(2, 2), (3, 2), (3, 2), (2, 2), (3, 2), (3, 2), (2, 1), (2, 2), (2, 2), (2, 2), (2, 2), (3, 2), (3, 3), (3, 3), (4, 4), (3, 2)], [142, 196, 0, 240, 85, 162, 7, 247]),
   ([(3, 2), (2, 1), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (2, 1), (2, 2), (2, 2), (3, 2), (2, 2), (3, 3), (4, 4), (3, 3), (3, 2)], [178, 208, 0, 204, 85, 138, 19, 223]),
   ([(3, 2), (2, 2), (3, 2), (2, 1), (2, 1), (2, 2), (2, 2), (2, 2), (3, 2), (2, 1), (2, 2), (2, 2), (2, 2), (3, 3), (3, 3), (4, 3)], [212, 170, 191, 13, 49, 176, 140, 21]),
   ([(2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (3, 3), (3, 3), (3, 3), (4, 3)], [128, 51, 15, 255, 170, 205, 241, 1])]

def AN20 : List (List (ℕ × ℕ) × List ℕ) :=
  [([(2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3)], [0, 240, 204, 170, 85, 51, 15, 255])]

/-! ### The finite checks -/

/-- The mask `E k t` has period `3^(k+1)` and its first period is the expected block. -/
def chkP (k t : ℕ) : Bool :=
  ((E k t >>> (3 ^ (k + 1))) == (E k t &&& (2 ^ (6561 - 3 ^ (k + 1)) - 1))) &&
    ((E k t &&& (2 ^ (3 ^ (k + 1)) - 1)) == ((2 ^ (3 ^ k) - 1) <<< (t * 3 ^ k)))

lemma P_ok : (List.range 8).all (fun k => (List.range 3).all (fun t => chkP k t)) = true := by
  decide +kernel

lemma fv_ok : ∀ f ∈ FNO, ∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2 := by decide +kernel

lemma hit9 : AN9.all (hitOK FNO) = true := by decide +kernel

lemma hit13 : AN13.all (hitOK FNO) = true := by decide +kernel

lemma hit16 : AN16.all (hitOK FNO) = true := by decide +kernel

lemma hit20 : AN20.all (hitOK FNO) = true := by decide +kernel

lemma rg0 : rngOK F0 6 1 7 3 = true := by decide +kernel

lemma rg1 : rngOK F1 4 1 5 3 = true := by decide +kernel

lemma rg2 : rngOK F2 6 1 7 3 = true := by decide +kernel

lemma rg3 : rngOK F3 5 1 6 3 = true := by decide +kernel

lemma rg4 : rngOK F4 4 1 6 3 = true := by decide +kernel

lemma rg5 : rngOK F5 5 1 7 3 = true := by decide +kernel

lemma rg6 : rngOK F6 2 1 3 3 = true := by decide +kernel

lemma rg7 : rngOK F7 4 1 5 3 = true := by decide +kernel

lemma rg8 : rngOK F8 6 1 7 3 = true := by decide +kernel

lemma rg9 : rngOK F9 4 1 6 3 = true := by decide +kernel

lemma rg10 : rngOK F10 5 1 7 3 = true := by decide +kernel

lemma rg11 : rngOK F11 4 1 7 3 = true := by decide +kernel

lemma rg12 : rngOK F12 7 1 6 4 = true := by decide +kernel

lemma rg13 : rngOK F13 5 2 7 5 = true := by decide +kernel

lemma rg14 : rngOK F14 3 2 7 5 = true := by decide +kernel

lemma rg15 : rngOK F15 1 2 5 5 = true := by decide +kernel

lemma rg16 : rngOK F16 2 2 6 5 = true := by decide +kernel

lemma rg17 : rngOK F17 4 2 6 5 = true := by decide +kernel

lemma rg18 : rngOK F18 6 1 7 4 = true := by decide +kernel

lemma rg19 : rngOK F19 4 1 0 4 = true := by decide +kernel

/-- All 20 codes are chosen: they lie in one of the boxes of `AN20`. -/
def C20 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 : ℕ) : Prop :=
  AN20.any (fun a => inbox a.1 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19]) = true

instance C20Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 : ℕ) : Decidable (C20 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19) := by
  unfold C20
  infer_instance

def C19 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 : ℕ) : Prop :=
  ∀ q19 : ℕ, q19 < 2 * 4 + 1 → 2 * 1 ≤ q19 ∧ relok q6 q11 q19 0 1 ∧ relok q7 q10 q19 0 1 ∧ relok q8 q9 q19 0 1 →
    C20 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C19Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 : ℕ) : Decidable (C19 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18) := by
  unfold C19
  infer_instance

def C18 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 : ℕ) : Prop :=
  ∀ q18 : ℕ, q18 < 2 * 4 + 1 → 2 * 1 ≤ q18 ∧ relok q0 q11 q18 0 1 ∧ relok q2 q10 q18 0 1 ∧ relok q5 q8 q18 0 1 →
    C19 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C18Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 : ℕ) : Decidable (C18 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17) := by
  unfold C18
  infer_instance

def C17 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℕ) : Prop :=
  ∀ q17 : ℕ, q17 < 2 * 5 + 1 → 2 * 2 ≤ q17 ∧ relok q0 q17 q11 0 3 ∧ relok q1 q9 q17 0 1 ∧ relok q4 q7 q17 0 1 →
    C18 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C17Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℕ) : Decidable (C17 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16) := by
  unfold C17
  infer_instance

def C16 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : ℕ) : Prop :=
  AN16.any (fun a => inbox a.1 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]) = true ∨
    ∀ q16 : ℕ, q16 < 2 * 5 + 1 → 2 * 2 ≤ q16 ∧ relok q1 q16 q9 0 3 ∧ relok q2 q16 q10 0 3 ∧ relok q3 q6 q16 0 1 →
    C17 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C16Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : ℕ) : Decidable (C16 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15) := by
  unfold C16
  infer_instance

def C15 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : ℕ) : Prop :=
  ∀ q15 : ℕ, q15 < 2 * 5 + 1 → 2 * 2 ≤ q15 ∧ relok q3 q15 q6 0 3 ∧ relok q4 q15 q7 0 3 ∧ relok q5 q15 q8 0 3 →
    C16 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C15Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : ℕ) : Decidable (C15 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14) := by
  unfold C15
  infer_instance

def C14 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : ℕ) : Prop :=
  ∀ q14 : ℕ, q14 < 2 * 5 + 1 → 2 * 2 ≤ q14 ∧ relok q1 q5 q14 0 1 ∧ relok q2 q4 q14 0 1 ∧ relok q14 q6 q11 0 3 →
    C15 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C14Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : ℕ) : Decidable (C14 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13) := by
  unfold C14
  infer_instance

def C13 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : ℕ) : Prop :=
  AN13.any (fun a => inbox a.1 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]) = true ∨
    ∀ q13 : ℕ, q13 < 2 * 5 + 1 → 2 * 2 ≤ q13 ∧ relok q0 q3 q13 0 1 ∧ relok q1 q13 q5 0 3 ∧ relok q13 q7 q10 0 3 →
    C14 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C13Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : ℕ) : Decidable (C13 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12) := by
  unfold C13
  infer_instance

def C12 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℕ) : Prop :=
  ∀ q12 : ℕ, q12 < 2 * 4 + 1 → 2 * 1 ≤ q12 ∧ relok q0 q12 q3 0 3 ∧ relok q2 q12 q4 0 3 ∧ relok q12 q8 q9 0 3 →
    C13 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C12Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℕ) : Decidable (C12 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11) := by
  unfold C12
  infer_instance

def C11 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ) : Prop :=
  ∀ q11 : ℕ, q11 < 2 * 3 + 1 → 2 * 1 ≤ q11 ∧ relok q1 q10 q11 0 2 ∧ relok q2 q9 q11 0 2 ∧ relok q4 q8 q11 0 2 ∧ relok q5 q7 q11 0 2 →
    C12 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C11Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ) : Decidable (C11 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10) := by
  unfold C11
  infer_instance

def C10 (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℕ) : Prop :=
  ∀ q10 : ℕ, q10 < 2 * 3 + 1 → 2 * 1 ≤ q10 ∧ relok q0 q9 q10 0 2 ∧ relok q3 q8 q10 0 2 ∧ relok q5 q6 q10 0 2 →
    C11 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C10Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℕ) : Decidable (C10 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9) := by
  unfold C10
  infer_instance

def C9 (q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℕ) : Prop :=
  AN9.any (fun a => inbox a.1 [q0, q1, q2, q3, q4, q5, q6, q7, q8]) = true ∨
    ∀ q9 : ℕ, q9 < 2 * 3 + 1 → 2 * 1 ≤ q9 ∧ relok q3 q7 q9 0 2 ∧ relok q4 q6 q9 0 2 →
    C10 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C9Dec (q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℕ) : Decidable (C9 q0 q1 q2 q3 q4 q5 q6 q7 q8) := by
  unfold C9
  infer_instance

def C8 (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : Prop :=
  ∀ q8 : ℕ, q8 < 2 * 3 + 1 → 2 * 1 ≤ q8 ∧ relok q0 q7 q8 0 2 ∧ relok q2 q6 q8 0 2 →
    C9 q0 q1 q2 q3 q4 q5 q6 q7 q8

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C8Dec (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : Decidable (C8 q0 q1 q2 q3 q4 q5 q6 q7) := by
  unfold C8
  infer_instance

def C7 (q0 q1 q2 q3 q4 q5 q6 : ℕ) : Prop :=
  ∀ q7 : ℕ, q7 < 2 * 3 + 1 → 2 * 1 ≤ q7 ∧ relok q1 q6 q7 0 2 →
    C8 q0 q1 q2 q3 q4 q5 q6 q7

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C7Dec (q0 q1 q2 q3 q4 q5 q6 : ℕ) : Decidable (C7 q0 q1 q2 q3 q4 q5 q6) := by
  unfold C7
  infer_instance

def C6 (q0 q1 q2 q3 q4 q5 : ℕ) : Prop :=
  ∀ q6 : ℕ, q6 < 2 * 3 + 1 → 2 * 1 ≤ q6 →
    C7 q0 q1 q2 q3 q4 q5 q6

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C6Dec (q0 q1 q2 q3 q4 q5 : ℕ) : Decidable (C6 q0 q1 q2 q3 q4 q5) := by
  unfold C6
  infer_instance

def C5 (q0 q1 q2 q3 q4 : ℕ) : Prop :=
  ∀ q5 : ℕ, q5 < 2 * 3 + 1 → 2 * 1 ≤ q5 ∧ relok q0 q4 q5 0 2 ∧ relok q2 q3 q5 0 2 →
    C6 q0 q1 q2 q3 q4 q5

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C5Dec (q0 q1 q2 q3 q4 : ℕ) : Decidable (C5 q0 q1 q2 q3 q4) := by
  unfold C5
  infer_instance

def C4 (q0 q1 q2 q3 : ℕ) : Prop :=
  ∀ q4 : ℕ, q4 < 2 * 3 + 1 → 2 * 1 ≤ q4 ∧ relok q1 q3 q4 0 2 →
    C5 q0 q1 q2 q3 q4

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C4Dec (q0 q1 q2 q3 : ℕ) : Decidable (C4 q0 q1 q2 q3) := by
  unfold C4
  infer_instance

def C3 (q0 q1 q2 : ℕ) : Prop :=
  ∀ q3 : ℕ, q3 < 2 * 3 + 1 → 2 * 1 ≤ q3 →
    C4 q0 q1 q2 q3

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C3Dec (q0 q1 q2 : ℕ) : Decidable (C3 q0 q1 q2) := by
  unfold C3
  infer_instance

def C2 (q0 q1 : ℕ) : Prop :=
  ∀ q2 : ℕ, q2 < 2 * 3 + 1 → 2 * 1 ≤ q2 ∧ relok q0 q1 q2 0 2 →
    C3 q0 q1 q2

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C2Dec (q0 q1 : ℕ) : Decidable (C2 q0 q1) := by
  unfold C2
  infer_instance

def C1 (q0 : ℕ) : Prop :=
  ∀ q1 : ℕ, q1 < 2 * 3 + 1 → 2 * 1 ≤ q1 →
    C2 q0 q1

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C1Dec (q0 : ℕ) : Decidable (C1 q0) := by
  unfold C1
  infer_instance

def C0 : Prop :=
  ∀ q0 : ℕ, q0 < 2 * 3 + 1 → 2 * 1 ≤ q0 →
    C1 q0

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance C0Dec : Decidable (C0) := by
  unfold C0
  infer_instance

/-- Every vector of codes satisfying the relations and the ranges lies in one of the boxes. -/
lemma cover : C0 := by
  decide +kernel

/-! ### Soundness of the bit mask computations -/

/-- A mask with period `p = 3 * b` whose first period is the block of `b` ones at position
`t * b` has bit `s` set exactly when the digit `s / b % 3` is `t`. -/
lemma per_spec {M b p t s : ℕ} (hb : 0 < b) (hp : p = b * 3)
    (h1 : M >>> p = M &&& (2 ^ (6561 - p) - 1))
    (h2 : M &&& (2 ^ p - 1) = (2 ^ b - 1) <<< (t * b)) (hs : s < 6561) :
    M.testBit s = decide (s / b % 3 = t) := by
  have hppos : 0 < p := by omega
  have hA : ∀ i, i + p < 6561 → M.testBit (i + p) = M.testBit i := by
    intro i hi
    have e : (M >>> p).testBit i = (M &&& (2 ^ (6561 - p) - 1)).testBit i := by rw [h1]
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : i < 6561 - p), Bool.and_true] at e
    rw [Nat.add_comm]
    exact e
  have hB : ∀ j i, i + j * p < 6561 → M.testBit (i + j * p) = M.testBit i := by
    intro j
    induction j with
    | zero =>
      intro i _
      rw [Nat.zero_mul, Nat.add_zero]
    | succ j ih =>
      intro i hi
      have e : i + (j + 1) * p = i + j * p + p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [e] at hi
      rw [e, hA (i + j * p) hi, ih i (by omega)]
  have hC : ∀ i, i < p → M.testBit i = decide (i / b = t) := by
    intro i hi
    have e : (M &&& (2 ^ p - 1)).testBit i = ((2 ^ b - 1) <<< (t * b)).testBit i := by rw [h2]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and] at e
    rw [e, decide_eq_decide]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : i / b < t + 1 := by
        rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul, Nat.one_mul]
        omega
      have h6 : t ≤ i / b := (Nat.le_div_iff_mul_le hb).mpr h3
      exact Nat.le_antisymm (Nat.lt_add_one_iff.mp h5) h6
    · intro h5
      have h6 : t * b ≤ i := (Nat.le_div_iff_mul_le hb).mp (Nat.le_of_eq h5.symm)
      have h7 : i < (t + 1) * b :=
        (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_add_one_iff.mpr (Nat.le_of_eq h5))
      rw [Nat.add_mul, Nat.one_mul] at h7
      exact ⟨h6, by omega⟩
  have hD : s % p / b = s / b % 3 := by
    rw [hp]
    exact Nat.mod_mul_right_div_self s b 3
  have hs' : s % p + s / p * p = s := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div s p
  calc M.testBit s = M.testBit (s % p + s / p * p) := by rw [hs']
    _ = M.testBit (s % p) := hB (s / p) (s % p) (by rw [hs']; exact hs)
    _ = decide (s % p / b = t) := hC (s % p) (Nat.mod_lt _ hppos)
    _ = decide (s / b % 3 = t) := by rw [hD]

lemma E_spec {s k t : ℕ} (hs : s < 6561) (hk : k < 8) (ht : t < 3) :
    (E k t).testBit s = decide (dg s k = t) := by
  have h1 : (List.range 3).all (fun t => chkP k t) = true :=
    List.all_eq_true.mp P_ok k (List.mem_range.mpr hk)
  have h2 : chkP k t = true := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  unfold chkP at h2
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
  exact per_spec (by positivity) (pow_succ 3 k) h2.1 h2.2 hs

lemma full_bit {s : ℕ} (hs : s < 6561) : FULL.testBit s = true := by
  unfold FULL
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hs

lemma leM_sound {s : ℕ} (hs : s < 6561) :
    ∀ (f : List (ℕ × ℕ × ℕ)) (B : ℕ), (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) → loT f s ≤ B →
      (leM f B).testBit s = true := by
  intro f
  induction f with
  | nil =>
    intro B _ _
    exact full_bit hs
  | cons e r ih =>
    obtain ⟨k, hd, m⟩ := e
    intro B hv hle
    have hkh := hv (k, hd, m) (List.mem_cons.mpr (Or.inl rfl))
    have hk : k < 8 := hkh.1
    have hh : hd < 2 := hkh.2
    have hv' : ∀ e ∈ r, e.1 < 8 ∧ e.2.1 < 2 := fun e he => hv e (List.mem_cons.mpr (Or.inr he))
    have hle' : (if dg s k = hd then m else 0) + loT r s ≤ B := hle
    have hd3 : dg s k < 3 := Nat.mod_lt _ (by norm_num)
    have e1 : (E k hd).testBit s = decide (dg s k = hd) := E_spec hs hk (by omega)
    have e2 : (E k (1 - hd)).testBit s = decide (dg s k = 1 - hd) := E_spec hs hk (by omega)
    have e3 : (E k 2).testBit s = decide (dg s k = 2) := E_spec hs hk (by norm_num)
    show (((E k (1 - hd) ||| E k 2) &&& leM r B) |||
      (if m ≤ B then E k hd &&& leM r (B - m) else 0)).testBit s = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hc : dg s k = hd
    · right
      rw [if_pos hc] at hle'
      have hmB : m ≤ B := by omega
      rw [if_pos hmB, Nat.testBit_and, Bool.and_eq_true, e1]
      exact ⟨decide_eq_true hc, ih (B - m) hv' (by omega)⟩
    · left
      rw [if_neg hc] at hle'
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, e2, e3]
      refine ⟨?_, ih B hv' (by omega)⟩
      simp only [decide_eq_true_eq]
      omega

lemma geM_sound {s : ℕ} (hs : s < 6561) :
    ∀ (f : List (ℕ × ℕ × ℕ)) (A : ℕ), (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) → A ≤ hiT f s →
      (geM f A).testBit s = true := by
  intro f
  induction f with
  | nil =>
    intro A _ h
    have h' : A ≤ 0 := h
    have hA : A = 0 := by omega
    subst hA
    show (if (0 : ℕ) = 0 then FULL else 0).testBit s = true
    rw [if_pos rfl]
    exact full_bit hs
  | cons e r ih =>
    obtain ⟨k, hd, m⟩ := e
    intro A hv hle
    have hkh := hv (k, hd, m) (List.mem_cons.mpr (Or.inl rfl))
    have hk : k < 8 := hkh.1
    have hh : hd < 2 := hkh.2
    have hv' : ∀ e ∈ r, e.1 < 8 ∧ e.2.1 < 2 := fun e he => hv e (List.mem_cons.mpr (Or.inr he))
    have hle' : A ≤ (if dg s k = 1 - hd then 0 else m) + hiT r s := hle
    have hd3 : dg s k < 3 := Nat.mod_lt _ (by norm_num)
    have e1 : (E k hd).testBit s = decide (dg s k = hd) := E_spec hs hk (by omega)
    have e2 : (E k (1 - hd)).testBit s = decide (dg s k = 1 - hd) := E_spec hs hk (by omega)
    have e3 : (E k 2).testBit s = decide (dg s k = 2) := E_spec hs hk (by norm_num)
    show ((E k (1 - hd) &&& geM r A) ||| ((E k hd ||| E k 2) &&& geM r (A - m))).testBit s = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hc : dg s k = 1 - hd
    · left
      rw [if_pos hc] at hle'
      rw [Nat.testBit_and, Bool.and_eq_true, e2]
      exact ⟨decide_eq_true hc, ih A hv' (by omega)⟩
    · right
      rw [if_neg hc] at hle'
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, e1, e3]
      refine ⟨?_, ih (A - m) hv' (by omega)⟩
      simp only [decide_eq_true_eq]
      omega

/-- The type `s` satisfies the bounds `bs` on the first functionals of `fs`. -/
def adms : List (List (ℕ × ℕ × ℕ)) → List (ℕ × ℕ) → ℕ → Prop
  | f :: fs, (A, B) :: bs, s => (loT f s ≤ B ∧ A ≤ hiT f s) ∧ adms fs bs s
  | _, _, _ => True

lemma wM_sound {s : ℕ} (hs : s < 6561) :
    ∀ (fs : List (List (ℕ × ℕ × ℕ))) (bs : List (ℕ × ℕ)),
      (∀ f ∈ fs, ∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) → adms fs bs s → (wM fs bs).testBit s = true := by
  intro fs
  induction fs with
  | nil =>
    intro bs _ _
    exact full_bit hs
  | cons f fs ih =>
    intro bs hv h
    cases bs with
    | nil => exact full_bit hs
    | cons b bs =>
      obtain ⟨A, B⟩ := b
      have h' : (loT f s ≤ B ∧ A ≤ hiT f s) ∧ adms fs bs s := h
      have hf := hv f (List.mem_cons.mpr (Or.inl rfl))
      show ((leM f B &&& geM f A) &&& wM fs bs).testBit s = true
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨⟨leM_sound hs f B hf h'.1.1, geM_sound hs f A hf h'.1.2⟩,
        ih bs (fun g hg => hv g (List.mem_cons.mpr (Or.inr hg))) h'.2⟩

lemma cMl_sound {s v : ℕ} (hs : s < 6561) :
    ∀ ks : List ℕ, (∀ k ∈ ks, k < 8) → (cMl ks v).testBit s = true →
      ∀ k ∈ ks, dg s k = v / 2 ^ k % 2 ∨ dg s k = 2 := by
  intro ks
  induction ks with
  | nil =>
    intro _ _ k hk
    cases hk
  | cons k0 r ih =>
    intro hv h k hk
    have hk0 : k0 < 8 := hv k0 (List.mem_cons.mpr (Or.inl rfl))
    have hb : v / 2 ^ k0 % 2 < 3 := lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)
    have e1 : (E k0 (v / 2 ^ k0 % 2)).testBit s = decide (dg s k0 = v / 2 ^ k0 % 2) :=
      E_spec hs hk0 hb
    have e3 : (E k0 2).testBit s = decide (dg s k0 = 2) := E_spec hs hk0 (by norm_num)
    have h' : ((E k0 (v / 2 ^ k0 % 2) ||| E k0 2) &&& cMl r v).testBit s = true := h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, e1, e3] at h'
    simp only [decide_eq_true_eq] at h'
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact h'.1
    · exact ih (fun k hk => hv k (List.mem_cons.mpr (Or.inr hk))) h'.2 k hk'

lemma hM_sound {s : ℕ} :
    ∀ vs : List ℕ, (hM vs).testBit s = true → ∃ v ∈ vs, (cM v).testBit s = true := by
  intro vs
  induction vs with
  | nil =>
    intro h
    have h' : (0 : ℕ).testBit s = true := h
    rw [Nat.zero_testBit] at h'
    exact Bool.noConfusion h'
  | cons v r ih =>
    intro h
    have h' : (cM v ||| hM r).testBit s = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · exact ⟨v, List.mem_cons.mpr (Or.inl rfl), h1⟩
    · obtain ⟨u, hu, h2⟩ := ih h1
      exact ⟨u, List.mem_cons.mpr (Or.inr hu), h2⟩

lemma hit_sound {fs : List (List (ℕ × ℕ × ℕ))} {a : List (ℕ × ℕ) × List ℕ} {s : ℕ}
    (h : hitOK fs a = true) (hv : ∀ f ∈ fs, ∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) (hs : s < 6561)
    (had : adms fs a.1 s) : ∃ v ∈ a.2, (cM v).testBit s = true := by
  unfold hitOK at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have hw := wM_sound hs fs a.1 hv had
  rw [← h.2, Nat.testBit_and, Bool.and_eq_true] at hw
  exact hM_sound a.2 hw.2

lemma hit_len {fs : List (List (ℕ × ℕ × ℕ))} {a : List (ℕ × ℕ) × List ℕ}
    (h : hitOK fs a = true) : a.2.length ≤ 8 := by
  unfold hitOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The codes `qs` are compatible with the type `s` for the first functionals of `fs`. -/
def admq : List (List (ℕ × ℕ × ℕ)) → List ℕ → ℕ → Prop
  | f :: fs, q :: qs, s => adm q (loT f s) (hiT f s) ∧ admq fs qs s
  | _, _, _ => True

lemma admq_nil {s : ℕ} : admq [] [] s := trivial

lemma admq_cons {f : List (ℕ × ℕ × ℕ)} {fs : List (List (ℕ × ℕ × ℕ))} {q : ℕ} {qs : List ℕ} {s : ℕ}
    (h1 : adm q (loT f s) (hiT f s)) (h2 : admq fs qs s) : admq (f :: fs) (q :: qs) s :=
  ⟨h1, h2⟩

lemma admq_take {s : ℕ} : ∀ (fs : List (List (ℕ × ℕ × ℕ))) (qs : List ℕ) (n : ℕ),
    admq fs qs s → admq fs (qs.take n) s := by
  intro fs
  induction fs with
  | nil =>
    intro qs n _
    exact trivial
  | cons f fs ih =>
    intro qs n h
    cases qs with
    | nil =>
      rw [List.take_nil]
      exact trivial
    | cons q qs =>
      cases n with
      | zero => exact trivial
      | succ n =>
        have h' : adm q (loT f s) (hiT f s) ∧ admq fs qs s := h
        show adm q (loT f s) (hiT f s) ∧ admq fs (qs.take n) s
        exact ⟨h'.1, ih qs n h'.2⟩

lemma adms_of_inbox {s : ℕ} :
    ∀ (bs : List (ℕ × ℕ)) (fs : List (List (ℕ × ℕ × ℕ))) (qs : List ℕ),
      inbox bs qs = true → admq fs qs s → adms fs bs s := by
  intro bs
  induction bs with
  | nil =>
    intro fs qs _ _
    cases fs <;> exact trivial
  | cons b bs ih =>
    obtain ⟨A, B⟩ := b
    intro fs qs hin had
    cases qs with
    | nil => exact Bool.noConfusion (show false = true from hin)
    | cons q qs =>
      cases fs with
      | nil => exact trivial
      | cons f fs =>
        have hin' : ((decide (q / 2 ≤ B) && decide (A ≤ (q + 1) / 2)) && inbox bs qs) = true := hin
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hin'
        obtain ⟨⟨c1, c2⟩, c3⟩ := hin'
        have had' : adm q (loT f s) (hiT f s) ∧ admq fs qs s := had
        obtain ⟨d1, d2⟩ := had'
        show (loT f s ≤ B ∧ A ≤ hiT f s) ∧ adms fs bs s
        refine ⟨?_, ih fs qs c3 d2⟩
        unfold adm at d1
        omega

lemma rng_sound {f : List (ℕ × ℕ × ℕ)} {kl L ku U q sl su : ℕ} (h : rngOK f kl L ku U = true)
    (hf : ∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) (hkl : kl < 8) (hku : ku < 8) (hL : 1 ≤ L)
    (hsl : sl < 6561) (hsu : su < 6561) (hdl : dg sl kl = 0) (hdu : dg su ku = 0)
    (hal : adm q (loT f sl) (hiT f sl)) (hau : adm q (loT f su) (hiT f su)) :
    2 * L ≤ q ∧ q < 2 * U + 1 := by
  unfold rngOK at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have h1 : L ≤ loT f sl := by
    by_contra hcon
    have hb := leM_sound hsl f (L - 1) hf (by omega)
    have he : (E kl 0).testBit sl = true := by
      rw [E_spec (t := 0) hsl hkl (by norm_num)]
      exact decide_eq_true hdl
    have hand : (E kl 0 &&& leM f (L - 1)).testBit sl = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨he, hb⟩
    rw [h.1, Nat.zero_testBit] at hand
    exact Bool.noConfusion hand
  have h2 : hiT f su ≤ U := by
    by_contra hcon
    have hb := geM_sound hsu f (U + 1) hf (by omega)
    have he : (E ku 0).testBit su = true := by
      rw [E_spec (t := 0) hsu hku (by norm_num)]
      exact decide_eq_true hdu
    have hand : (E ku 0 &&& geM f (U + 1)).testBit su = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨he, hb⟩
    rw [h.2, Nat.zero_testBit] at hand
    exact Bool.noConfusion hand
  unfold adm at hal hau
  omega

/-- The type index with digits `t 0, ..., t 7`. -/
def idx8 (t : ℕ → ℕ) : ℕ :=
  t 0 + 3 * t 1 + 9 * t 2 + 27 * t 3 + 81 * t 4 + 243 * t 5 + 729 * t 6 + 2187 * t 7

lemma idx8_lt (t : ℕ → ℕ) (h : ∀ k < 8, t k < 3) : idx8 t < 6561 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  have h7 := h 7 (by norm_num)
  unfold idx8
  omega

lemma dg_idx8 (t : ℕ → ℕ) (h : ∀ k < 8, t k < 3) : ∀ k < 8, dg (idx8 t) k = t k := by
  intro k hk
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  have h7 := h 7 (by norm_num)
  unfold dg idx8
  interval_cases k <;> omega

/-- Pigeonhole: points whose types pairwise conflict and all lie in one box are at most 8. -/
lemma finish {α : Type*} (S : Finset α) (sx : α → ℕ) (hs : ∀ x ∈ S, sx x < 6561)
    (hconf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ k < 8,
      (dg (sx x) k = 0 ∧ dg (sx y) k = 1) ∨ (dg (sx x) k = 1 ∧ dg (sx y) k = 0))
    (a : List (ℕ × ℕ) × List ℕ) (ha : hitOK FNO a = true)
    (had : ∀ x ∈ S, adms FNO a.1 (sx x)) : S.card ≤ 8 := by
  have hex : ∀ x ∈ S, ∃ v, v ∈ a.2 ∧ (cM v).testBit (sx x) = true := fun x hx =>
    hit_sound ha fv_ok (hs x hx) (had x hx)
  choose! vf hvf using hex
  have hinj : Set.InjOn vf (S : Set α) := by
    intro x hx0 y hy0 hxy
    have hx : x ∈ S := Finset.mem_coe.mp hx0
    have hy : y ∈ S := Finset.mem_coe.mp hy0
    by_contra hne
    obtain ⟨k, hk, hk2⟩ := hconf x hx y hy hne
    have hmem : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
      interval_cases k <;> decide
    have hall : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7], j < 8 := by decide
    have c1 := cMl_sound (hs x hx) [0, 1, 2, 3, 4, 5, 6, 7] hall (hvf x hx).2 k hmem
    have c2 := cMl_sound (hs y hy) [0, 1, 2, 3, 4, 5, 6, 7] hall (hvf y hy).2 k hmem
    rw [hxy] at c1
    generalize vf y / 2 ^ k % 2 = b at c1 c2
    omega
  have hmaps : Set.MapsTo vf (S : Set α) (a.2.toFinset : Set ℕ) := fun x hx =>
    Finset.mem_coe.mpr (List.mem_toFinset.mpr (hvf x (Finset.mem_coe.mp hx)).1)
  calc S.card ≤ a.2.toFinset.card := Finset.card_le_card_of_injOn vf hmaps hinj
    _ ≤ a.2.length := List.toFinset_card_le _
    _ ≤ 8 := hit_len ha

/-! ### Real numbers in `[0, 1]`, their types and codes -/

/-- One of `a`, `b` is `0` and the other is `1`. -/
def Opp (a b : ℝ) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

/-- `s` is the type of the real number `t ∈ [0, 1]`. -/
def IsTy (t : ℝ) (s : ℕ) : Prop :=
  (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨ (s = 2 ∧ 0 < t ∧ t < 1)

lemma exists_ty (t : ℝ) : ∃ s : ℕ, 0 ≤ t → t ≤ 1 → IsTy t s := by
  by_cases h0 : t = 0
  · exact ⟨0, fun _ _ => Or.inl ⟨rfl, h0⟩⟩
  · by_cases h1 : t = 1
    · exact ⟨1, fun _ _ => Or.inr (Or.inl ⟨rfl, h1⟩)⟩
    · exact ⟨2, fun h h' =>
        Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne h (Ne.symm h0), lt_of_le_of_ne h' h1⟩)⟩

lemma isTy_lt {t : ℝ} {s : ℕ} (h : IsTy t s) : s < 3 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

lemma isTy_zero {s : ℕ} (h : IsTy 0 s) : s = 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · norm_num at h
  · norm_num at h

lemma isTy_conflict {a b : ℝ} {s r : ℕ} (ha : IsTy a s) (hb : IsTy b r) (h : Opp a b) :
    (s = 0 ∧ r = 1) ∨ (s = 1 ∧ r = 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    constructor
    · rcases ha with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
      · norm_num at h
    · rcases hb with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · norm_num at h
      · exact h
      · norm_num at h
  · right
    constructor
    · rcases ha with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · norm_num at h
      · exact h
      · norm_num at h
    · rcases hb with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
      · norm_num at h

/-- `q` is the code of `C`: `q = 2 n` if `C = n`, and `q = 2 n + 1` if `n < C < n + 1`. -/
def Reg (C : ℝ) (q : ℕ) : Prop :=
  (∃ n : ℕ, q = 2 * n ∧ C = n) ∨ (∃ n : ℕ, q = 2 * n + 1 ∧ (n : ℝ) < C ∧ C < n + 1)

lemma exists_reg (C : ℝ) : ∃ q : ℕ, 0 ≤ C → Reg C q := by
  by_cases h : C = (⌊C⌋₊ : ℝ)
  · exact ⟨2 * ⌊C⌋₊, fun _ => Or.inl ⟨_, rfl, h⟩⟩
  · exact ⟨2 * ⌊C⌋₊ + 1, fun hC => Or.inr ⟨_, rfl, lt_of_le_of_ne (Nat.floor_le hC) (Ne.symm h),
      Nat.lt_floor_add_one C⟩⟩

/-- Value of the functional `f` at the point with coordinates `t`. -/
def rv : List (ℕ × ℕ × ℕ) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | (k, hd, m) :: r, t => (m : ℝ) * ((hd : ℝ) * t k + (1 - (hd : ℝ)) * (1 - t k)) + rv r t

lemma term_bounds (m hd d l h : ℕ) (x : ℝ) (hh : hd < 2) (hx : IsTy x d)
    (hl : l = if d = hd then m else 0) (hu : h = if d = 1 - hd then 0 else m) :
    (l : ℝ) ≤ (m : ℝ) * ((hd : ℝ) * x + (1 - (hd : ℝ)) * (1 - x)) ∧
      (m : ℝ) * ((hd : ℝ) * x + (1 - (hd : ℝ)) * (1 - x)) ≤ (h : ℝ) ∧ l ≤ h ∧
      (l < h → (l : ℝ) < (m : ℝ) * ((hd : ℝ) * x + (1 - (hd : ℝ)) * (1 - x)) ∧
        (m : ℝ) * ((hd : ℝ) * x + (1 - (hd : ℝ)) * (1 - x)) < (h : ℝ)) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hh' : hd = 0 ∨ hd = 1 := by omega
  rcases hh' with rfl | rfl
  · have e : (m : ℝ) * (((0 : ℕ) : ℝ) * x + (1 - ((0 : ℕ) : ℝ)) * (1 - x)) = (m : ℝ) * (1 - x) := by
      push_cast
      ring
    rw [e]
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
    · have hl' : l = m := by
        rw [hl]
        simp
      have hu' : h = m := by
        rw [hu]
        simp
      rw [hl', hu']
      exact ⟨by simp, by simp, le_refl _, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have hl' : l = 0 := by
        rw [hl]
        simp
      have hu' : h = 0 := by
        rw [hu]
        simp
      rw [hl', hu']
      exact ⟨by simp, by simp, le_refl _, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have hl' : l = 0 := by
        rw [hl]
        simp
      have hu' : h = m := by
        rw [hu]
        simp
      rw [hl', hu', Nat.cast_zero]
      have p1 : 0 ≤ (m : ℝ) * (1 - x) := mul_nonneg hm (by linarith)
      have p2 : (m : ℝ) * (1 - x) ≤ (m : ℝ) := by nlinarith [mul_nonneg hm h1.le]
      refine ⟨p1, p2, Nat.zero_le _, fun hlt => ?_⟩
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      exact ⟨mul_pos hm' (by linarith), by nlinarith [mul_pos hm' h1]⟩
  · have e : (m : ℝ) * (((1 : ℕ) : ℝ) * x + (1 - ((1 : ℕ) : ℝ)) * (1 - x)) = (m : ℝ) * x := by
      push_cast
      ring
    rw [e]
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
    · have hl' : l = 0 := by
        rw [hl]
        simp
      have hu' : h = 0 := by
        rw [hu]
        simp
      rw [hl', hu']
      exact ⟨by simp, by simp, le_refl _, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have hl' : l = m := by
        rw [hl]
        simp
      have hu' : h = m := by
        rw [hu]
        simp
      rw [hl', hu']
      exact ⟨by simp, by simp, le_refl _, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have hl' : l = 0 := by
        rw [hl]
        simp
      have hu' : h = m := by
        rw [hu]
        simp
      rw [hl', hu', Nat.cast_zero]
      have p1 : 0 ≤ (m : ℝ) * x := mul_nonneg hm h1.le
      have p2 : (m : ℝ) * x ≤ (m : ℝ) := by nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ 1 - x)]
      refine ⟨p1, p2, Nat.zero_le _, fun hlt => ?_⟩
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      exact ⟨mul_pos hm' h1, by nlinarith [mul_pos hm' (by linarith : (0 : ℝ) < 1 - x)]⟩

/-- A point of type `s` gives the functional `f` a value between `loT f s` and `hiT f s`, strictly
between if these differ. -/
lemma rv_bounds (t : ℕ → ℝ) (s : ℕ) (ht : ∀ k < 8, IsTy (t k) (dg s k)) :
    ∀ f : List (ℕ × ℕ × ℕ), (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) →
      (loT f s : ℝ) ≤ rv f t ∧ rv f t ≤ (hiT f s : ℝ) ∧ loT f s ≤ hiT f s ∧
        (loT f s < hiT f s → (loT f s : ℝ) < rv f t ∧ rv f t < (hiT f s : ℝ)) := by
  intro f
  induction f with
  | nil =>
    intro _
    refine ⟨?_, ?_, le_refl _, fun h => absurd (show (0 : ℕ) < 0 from h) (lt_irrefl 0)⟩
    · show ((0 : ℕ) : ℝ) ≤ (0 : ℝ)
      simp
    · show (0 : ℝ) ≤ ((0 : ℕ) : ℝ)
      simp
  | cons e r ih =>
    obtain ⟨k, hd, m⟩ := e
    intro hv
    have hkh := hv (k, hd, m) (List.mem_cons.mpr (Or.inl rfl))
    have hk : k < 8 := hkh.1
    have hh : hd < 2 := hkh.2
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun e he => hv e (List.mem_cons.mpr (Or.inr he)))
    obtain ⟨a1, a2, a3, a4⟩ := term_bounds m hd (dg s k) _ _ (t k) hh (ht k hk) rfl rfl
    have e1 : loT ((k, hd, m) :: r) s = (if dg s k = hd then m else 0) + loT r s := rfl
    have e2 : hiT ((k, hd, m) :: r) s = (if dg s k = 1 - hd then 0 else m) + hiT r s := rfl
    have e3 : rv ((k, hd, m) :: r) t =
        (m : ℝ) * ((hd : ℝ) * t k + (1 - (hd : ℝ)) * (1 - t k)) + rv r t := rfl
    rw [e1, e2, e3, Nat.cast_add, Nat.cast_add]
    refine ⟨by linarith, by linarith, Nat.add_le_add a3 i3, fun hlt => ?_⟩
    rcases Nat.lt_or_ge (if dg s k = hd then m else 0) (if dg s k = 1 - hd then 0 else m) with h1 | h1
    · have h3 := a4 h1
      constructor <;> linarith [h3.1, h3.2]
    · have h2 : loT r s < hiT r s := by
        by_contra hcon
        exact absurd hlt (not_lt.mpr (Nat.add_le_add h1 (not_lt.mp hcon)))
      have h3 := i4 h2
      constructor <;> linarith [h3.1, h3.2]

lemma adm_of_real {C : ℝ} {q L H : ℕ} (hL : (L : ℝ) ≤ C) (hU : C ≤ (H : ℝ)) (hLH : L ≤ H)
    (hS : L < H → (L : ℝ) < C ∧ C < (H : ℝ)) (hq : Reg C q) : adm q L H := by
  unfold adm
  rcases hq with ⟨n, rfl, rfl⟩ | ⟨n, rfl, hn1, hn2⟩
  · have k1 : L ≤ n := by exact_mod_cast hL
    have k2 : n ≤ H := by exact_mod_cast hU
    by_cases h : L < H
    · have h3 := hS h
      have k3 : L < n := by exact_mod_cast h3.1
      have k4 : n < H := by exact_mod_cast h3.2
      right
      omega
    · left
      omega
  · have k1 : L < n + 1 := by exact_mod_cast lt_of_le_of_lt hL hn2
    have k2 : n < H := by exact_mod_cast lt_of_lt_of_le hn1 hU
    right
    omega

lemma rel_of_real {x y z : ℝ} {qa qb qc : ℕ} (k1 k2 : ℕ) (hx : Reg x qa) (hy : Reg y qb)
    (hz : Reg z qc) (h : x + y + (k1 : ℝ) = z + (k2 : ℝ)) : relok qa qb qc k1 k2 := by
  unfold relok
  rcases hx with ⟨a, rfl, rfl⟩ | ⟨a, rfl, ha1, ha2⟩
  · rcases hy with ⟨b, rfl, rfl⟩ | ⟨b, rfl, hb1, hb2⟩
    · rcases hz with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc1, hc2⟩
      · have e : a + b + k1 = c + k2 := by exact_mod_cast h
        constructor <;> intro _ <;> omega
      · have f1 : c + k2 < a + b + k1 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1)
        have f2 : a + b + k1 < c + k2 + 1 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2 + 1)
        exfalso
        omega
    · rcases hz with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc1, hc2⟩
      · have f1 : a + b + k1 < c + k2 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2)
        have f2 : c + k2 < a + b + k1 + 1 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 1)
        exfalso
        omega
      · have f1 : a + b + k1 < c + k2 + 1 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2 + 1)
        have f2 : c + k2 < a + b + k1 + 1 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 1)
        constructor <;> intro _ <;> omega
  · rcases hy with ⟨b, rfl, rfl⟩ | ⟨b, rfl, hb1, hb2⟩
    · rcases hz with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc1, hc2⟩
      · have f1 : a + b + k1 < c + k2 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2)
        have f2 : c + k2 < a + b + k1 + 1 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 1)
        exfalso
        omega
      · have f1 : a + b + k1 < c + k2 + 1 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2 + 1)
        have f2 : c + k2 < a + b + k1 + 1 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 1)
        constructor <;> intro _ <;> omega
    · rcases hz with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc1, hc2⟩
      · have f1 : a + b + k1 < c + k2 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2)
        have f2 : c + k2 < a + b + k1 + 2 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 2)
        constructor <;> intro _ <;> omega
      · have f1 : a + b + k1 < c + k2 + 1 := by
          exact_mod_cast (by linarith : (a : ℝ) + b + k1 < c + k2 + 1)
        have f2 : c + k2 < a + b + k1 + 2 := by
          exact_mod_cast (by linarith : (c : ℝ) + k2 < a + b + k1 + 2)
        constructor <;> intro _ <;> omega

/-! ### The normalized statement -/

/-- At most 8 points of `[0,1]^8` on which the twenty functionals are constant, with every
coordinate vanishing somewhere, can be pairwise opposite in some coordinate. -/
lemma core {α : Type*} (S : Finset α) (w : ℕ → α → ℝ)
    (hb : ∀ k < 8, ∀ x ∈ S, 0 ≤ w k x ∧ w k x ≤ 1)
    (hz : ∀ k < 8, ∃ p ∈ S, w k p = 0)
    (hc : ∀ f ∈ FNO, ∀ x ∈ S, ∀ y ∈ S, rv f (fun k => w k x) = rv f (fun k => w k y))
    (hopp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ k < 8, Opp (w k x) (w k y)) : S.card ≤ 8 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp
  choose ty hty using exists_ty
  choose cd hcd using exists_reg
  have hT : ∀ k < 8, ∀ x ∈ S, IsTy (w k x) (ty (w k x)) :=
    fun k hk x hx => hty _ (hb k hk x hx).1 (hb k hk x hx).2
  obtain ⟨sx, hsx⟩ : ∃ sx : α → ℕ, ∀ x, sx x = idx8 (fun k => ty (w k x)) := ⟨_, fun _ => rfl⟩
  have hlt : ∀ x ∈ S, ∀ k < 8, ty (w k x) < 3 := fun x hx k hk => isTy_lt (hT k hk x hx)
  have hs : ∀ x ∈ S, sx x < 6561 := by
    intro x hx
    rw [hsx]
    exact idx8_lt _ (hlt x hx)
  have hdg : ∀ k < 8, ∀ x ∈ S, dg (sx x) k = ty (w k x) := by
    intro k hk x hx
    rw [hsx]
    exact dg_idx8 _ (hlt x hx) k hk
  have hbnd : ∀ x ∈ S, ∀ f : List (ℕ × ℕ × ℕ), (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) →
      (loT f (sx x) : ℝ) ≤ rv f (fun k => w k x) ∧ rv f (fun k => w k x) ≤ (hiT f (sx x) : ℝ) ∧
        loT f (sx x) ≤ hiT f (sx x) ∧
        (loT f (sx x) < hiT f (sx x) →
          (loT f (sx x) : ℝ) < rv f (fun k => w k x) ∧ rv f (fun k => w k x) < (hiT f (sx x) : ℝ)) :=
    fun x hx => rv_bounds (fun k => w k x) (sx x) (fun k hk => by
      rw [hdg k hk x hx]
      exact hT k hk x hx)
  have key : ∀ f : List (ℕ × ℕ × ℕ), (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) → f ∈ FNO →
      Reg (rv f (fun k => w k p0)) (cd (rv f (fun k => w k p0))) ∧
        ∀ x ∈ S, adm (cd (rv f (fun k => w k p0))) (loT f (sx x)) (hiT f (sx x)) := by
    intro f hf hmem
    have h0 : (0 : ℝ) ≤ rv f (fun k => w k p0) :=
      le_trans (Nat.cast_nonneg _) (hbnd p0 hp0 f hf).1
    refine ⟨hcd _ h0, fun x hx => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hbnd x hx f hf
    rw [hc f hmem x hx p0 hp0] at b1 b2 b4
    exact adm_of_real b1 b2 b3 b4 (hcd _ h0)
  have hz' : ∀ k < 8, ∃ x ∈ S, dg (sx x) k = 0 := by
    intro k hk
    obtain ⟨p, hp, hpz⟩ := hz k hk
    refine ⟨p, hp, ?_⟩
    have h1 := hT k hk p hp
    rw [hdg k hk p hp, hpz]
    rw [hpz] at h1
    exact isTy_zero h1
  have rng : ∀ (f : List (ℕ × ℕ × ℕ)) (kl L ku U q : ℕ), rngOK f kl L ku U = true →
      (∀ e ∈ f, e.1 < 8 ∧ e.2.1 < 2) → kl < 8 → ku < 8 → 1 ≤ L →
      (∀ x ∈ S, adm q (loT f (sx x)) (hiT f (sx x))) → 2 * L ≤ q ∧ q < 2 * U + 1 := by
    intro f kl L ku U q hr hf hkl hku hL hG
    obtain ⟨xl, hxl, dl⟩ := hz' kl hkl
    obtain ⟨xu, hxu, du⟩ := hz' ku hku
    exact rng_sound hr hf hkl hku hL (hs xl hxl) (hs xu hxu) dl du (hG xl hxl) (hG xu hxu)
  have hconf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ k < 8,
      (dg (sx x) k = 0 ∧ dg (sx y) k = 1) ∨ (dg (sx x) k = 1 ∧ dg (sx y) k = 0) := by
    intro x hx y hy hxy
    obtain ⟨k, hk, ho⟩ := hopp x hx y hy hxy
    refine ⟨k, hk, ?_⟩
    rw [hdg k hk x hx, hdg k hk y hy]
    exact isTy_conflict (hT k hk x hx) (hT k hk y hy) ho
  obtain ⟨R0, G0⟩ := key F0 (fv_ok F0 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R1, G1⟩ := key F1 (fv_ok F1 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R2, G2⟩ := key F2 (fv_ok F2 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R3, G3⟩ := key F3 (fv_ok F3 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R4, G4⟩ := key F4 (fv_ok F4 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R5, G5⟩ := key F5 (fv_ok F5 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R6, G6⟩ := key F6 (fv_ok F6 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R7, G7⟩ := key F7 (fv_ok F7 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R8, G8⟩ := key F8 (fv_ok F8 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R9, G9⟩ := key F9 (fv_ok F9 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R10, G10⟩ := key F10 (fv_ok F10 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R11, G11⟩ := key F11 (fv_ok F11 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R12, G12⟩ := key F12 (fv_ok F12 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R13, G13⟩ := key F13 (fv_ok F13 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R14, G14⟩ := key F14 (fv_ok F14 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R15, G15⟩ := key F15 (fv_ok F15 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R16, G16⟩ := key F16 (fv_ok F16 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R17, G17⟩ := key F17 (fv_ok F17 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R18, G18⟩ := key F18 (fv_ok F18 (by decide +kernel)) (by decide +kernel)
  obtain ⟨R19, G19⟩ := key F19 (fv_ok F19 (by decide +kernel)) (by decide +kernel)
  have r0 := rng F0 6 1 7 3 _ rg0 (fv_ok F0 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G0
  have r1 := rng F1 4 1 5 3 _ rg1 (fv_ok F1 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G1
  have r2 := rng F2 6 1 7 3 _ rg2 (fv_ok F2 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G2
  have r3 := rng F3 5 1 6 3 _ rg3 (fv_ok F3 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G3
  have r4 := rng F4 4 1 6 3 _ rg4 (fv_ok F4 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G4
  have r5 := rng F5 5 1 7 3 _ rg5 (fv_ok F5 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G5
  have r6 := rng F6 2 1 3 3 _ rg6 (fv_ok F6 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G6
  have r7 := rng F7 4 1 5 3 _ rg7 (fv_ok F7 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G7
  have r8 := rng F8 6 1 7 3 _ rg8 (fv_ok F8 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G8
  have r9 := rng F9 4 1 6 3 _ rg9 (fv_ok F9 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G9
  have r10 := rng F10 5 1 7 3 _ rg10 (fv_ok F10 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G10
  have r11 := rng F11 4 1 7 3 _ rg11 (fv_ok F11 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G11
  have r12 := rng F12 7 1 6 4 _ rg12 (fv_ok F12 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G12
  have r13 := rng F13 5 2 7 5 _ rg13 (fv_ok F13 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G13
  have r14 := rng F14 3 2 7 5 _ rg14 (fv_ok F14 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G14
  have r15 := rng F15 1 2 5 5 _ rg15 (fv_ok F15 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G15
  have r16 := rng F16 2 2 6 5 _ rg16 (fv_ok F16 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G16
  have r17 := rng F17 4 2 6 5 _ rg17 (fv_ok F17 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G17
  have r18 := rng F18 6 1 7 4 _ rg18 (fv_ok F18 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G18
  have r19 := rng F19 4 1 0 4 _ rg19 (fv_ok F19 (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) G19
  have e2_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F1 (fun k => w k p0))) (cd (rv F2 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R0 R1 R2 (by simp only [rv, F0, F1, F2]; push_cast; ring)
  have e4_0 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F3 (fun k => w k p0))) (cd (rv F4 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R1 R3 R4 (by simp only [rv, F1, F3, F4]; push_cast; ring)
  have e5_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F4 (fun k => w k p0))) (cd (rv F5 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R0 R4 R5 (by simp only [rv, F0, F4, F5]; push_cast; ring)
  have e5_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F3 (fun k => w k p0))) (cd (rv F5 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R2 R3 R5 (by simp only [rv, F2, F3, F5]; push_cast; ring)
  have e7_0 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R1 R6 R7 (by simp only [rv, F1, F6, F7]; push_cast; ring)
  have e8_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R0 R7 R8 (by simp only [rv, F0, F7, F8]; push_cast; ring)
  have e8_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R2 R6 R8 (by simp only [rv, F2, F6, F8]; push_cast; ring)
  have e9_0 : relok (cd (rv F3 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R3 R7 R9 (by simp only [rv, F3, F7, F9]; push_cast; ring)
  have e9_1 : relok (cd (rv F4 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R4 R6 R9 (by simp only [rv, F4, F6, F9]; push_cast; ring)
  have e10_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R0 R9 R10 (by simp only [rv, F0, F9, F10]; push_cast; ring)
  have e10_1 : relok (cd (rv F3 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R3 R8 R10 (by simp only [rv, F3, F8, F10]; push_cast; ring)
  have e10_2 : relok (cd (rv F5 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R5 R6 R10 (by simp only [rv, F5, F6, F10]; push_cast; ring)
  have e11_0 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R1 R10 R11 (by simp only [rv, F1, F10, F11]; push_cast; ring)
  have e11_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R2 R9 R11 (by simp only [rv, F2, F9, F11]; push_cast; ring)
  have e11_2 : relok (cd (rv F4 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R4 R8 R11 (by simp only [rv, F4, F8, F11]; push_cast; ring)
  have e11_3 : relok (cd (rv F5 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 2 :=
    rel_of_real 0 2 R5 R7 R11 (by simp only [rv, F5, F7, F11]; push_cast; ring)
  have e12_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F12 (fun k => w k p0))) (cd (rv F3 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R0 R12 R3 (by simp only [rv, F0, F3, F12]; push_cast; ring)
  have e12_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F12 (fun k => w k p0))) (cd (rv F4 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R2 R12 R4 (by simp only [rv, F2, F4, F12]; push_cast; ring)
  have e12_2 : relok (cd (rv F12 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R12 R8 R9 (by simp only [rv, F8, F9, F12]; push_cast; ring)
  have e13_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F3 (fun k => w k p0))) (cd (rv F13 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R0 R3 R13 (by simp only [rv, F0, F3, F13]; push_cast; ring)
  have e13_1 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F13 (fun k => w k p0))) (cd (rv F5 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R1 R13 R5 (by simp only [rv, F1, F5, F13]; push_cast; ring)
  have e13_2 : relok (cd (rv F13 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R13 R7 R10 (by simp only [rv, F7, F10, F13]; push_cast; ring)
  have e14_0 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F5 (fun k => w k p0))) (cd (rv F14 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R1 R5 R14 (by simp only [rv, F1, F5, F14]; push_cast; ring)
  have e14_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F4 (fun k => w k p0))) (cd (rv F14 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R2 R4 R14 (by simp only [rv, F2, F4, F14]; push_cast; ring)
  have e14_2 : relok (cd (rv F14 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R14 R6 R11 (by simp only [rv, F6, F11, F14]; push_cast; ring)
  have e15_0 : relok (cd (rv F3 (fun k => w k p0))) (cd (rv F15 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R3 R15 R6 (by simp only [rv, F3, F6, F15]; push_cast; ring)
  have e15_1 : relok (cd (rv F4 (fun k => w k p0))) (cd (rv F15 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R4 R15 R7 (by simp only [rv, F4, F7, F15]; push_cast; ring)
  have e15_2 : relok (cd (rv F5 (fun k => w k p0))) (cd (rv F15 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R5 R15 R8 (by simp only [rv, F5, F8, F15]; push_cast; ring)
  have e16_0 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F16 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R1 R16 R9 (by simp only [rv, F1, F9, F16]; push_cast; ring)
  have e16_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F16 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R2 R16 R10 (by simp only [rv, F2, F10, F16]; push_cast; ring)
  have e16_2 : relok (cd (rv F3 (fun k => w k p0))) (cd (rv F6 (fun k => w k p0))) (cd (rv F16 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R3 R6 R16 (by simp only [rv, F3, F6, F16]; push_cast; ring)
  have e17_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F17 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) 0 3 :=
    rel_of_real 0 3 R0 R17 R11 (by simp only [rv, F0, F11, F17]; push_cast; ring)
  have e17_1 : relok (cd (rv F1 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) (cd (rv F17 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R1 R9 R17 (by simp only [rv, F1, F9, F17]; push_cast; ring)
  have e17_2 : relok (cd (rv F4 (fun k => w k p0))) (cd (rv F7 (fun k => w k p0))) (cd (rv F17 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R4 R7 R17 (by simp only [rv, F4, F7, F17]; push_cast; ring)
  have e18_0 : relok (cd (rv F0 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) (cd (rv F18 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R0 R11 R18 (by simp only [rv, F0, F11, F18]; push_cast; ring)
  have e18_1 : relok (cd (rv F2 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) (cd (rv F18 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R2 R10 R18 (by simp only [rv, F2, F10, F18]; push_cast; ring)
  have e18_2 : relok (cd (rv F5 (fun k => w k p0))) (cd (rv F8 (fun k => w k p0))) (cd (rv F18 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R5 R8 R18 (by simp only [rv, F5, F8, F18]; push_cast; ring)
  have e19_0 : relok (cd (rv F6 (fun k => w k p0))) (cd (rv F11 (fun k => w k p0))) (cd (rv F19 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R6 R11 R19 (by simp only [rv, F6, F11, F19]; push_cast; ring)
  have e19_1 : relok (cd (rv F7 (fun k => w k p0))) (cd (rv F10 (fun k => w k p0))) (cd (rv F19 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R7 R10 R19 (by simp only [rv, F7, F10, F19]; push_cast; ring)
  have e19_2 : relok (cd (rv F8 (fun k => w k p0))) (cd (rv F9 (fun k => w k p0))) (cd (rv F19 (fun k => w k p0))) 0 1 :=
    rel_of_real 0 1 R8 R9 R19 (by simp only [rv, F8, F9, F19]; push_cast; ring)
  have hfull : ∀ x ∈ S, admq FNO [(cd (rv F0 (fun k => w k p0))),
      (cd (rv F1 (fun k => w k p0))),
      (cd (rv F2 (fun k => w k p0))),
      (cd (rv F3 (fun k => w k p0))),
      (cd (rv F4 (fun k => w k p0))),
      (cd (rv F5 (fun k => w k p0))),
      (cd (rv F6 (fun k => w k p0))),
      (cd (rv F7 (fun k => w k p0))),
      (cd (rv F8 (fun k => w k p0))),
      (cd (rv F9 (fun k => w k p0))),
      (cd (rv F10 (fun k => w k p0))),
      (cd (rv F11 (fun k => w k p0))),
      (cd (rv F12 (fun k => w k p0))),
      (cd (rv F13 (fun k => w k p0))),
      (cd (rv F14 (fun k => w k p0))),
      (cd (rv F15 (fun k => w k p0))),
      (cd (rv F16 (fun k => w k p0))),
      (cd (rv F17 (fun k => w k p0))),
      (cd (rv F18 (fun k => w k p0))),
      (cd (rv F19 (fun k => w k p0)))] (sx x) := fun x hx =>
    (admq_cons (G0 x hx) (admq_cons (G1 x hx) (admq_cons (G2 x hx) (admq_cons (G3 x hx) (admq_cons (G4 x hx) (admq_cons (G5 x hx) (admq_cons (G6 x hx) (admq_cons (G7 x hx) (admq_cons (G8 x hx) (admq_cons (G9 x hx) (admq_cons (G10 x hx) (admq_cons (G11 x hx) (admq_cons (G12 x hx) (admq_cons (G13 x hx) (admq_cons (G14 x hx) (admq_cons (G15 x hx) (admq_cons (G16 x hx) (admq_cons (G17 x hx) (admq_cons (G18 x hx) (admq_cons (G19 x hx) admq_nil))))))))))))))))))))
  have c9 := cover _ r0.2 r0.1 _ r1.2 r1.1 _ r2.2 ⟨r2.1, e2_0⟩ _ r3.2 r3.1 _ r4.2 ⟨r4.1, e4_0⟩ _ r5.2 ⟨r5.1, e5_0, e5_1⟩ _ r6.2 r6.1 _ r7.2 ⟨r7.1, e7_0⟩ _ r8.2 ⟨r8.1, e8_0, e8_1⟩
  rcases c9 with hd | c9
  · obtain ⟨a, ha, hin⟩ := List.any_eq_true.mp hd
    exact finish S sx hs hconf a (List.all_eq_true.mp hit9 a ha)
      (fun x hx => adms_of_inbox a.1 FNO _ hin (admq_take FNO _ 9 (hfull x hx)))
  have c13 := c9 _ r9.2 ⟨r9.1, e9_0, e9_1⟩ _ r10.2 ⟨r10.1, e10_0, e10_1, e10_2⟩ _ r11.2 ⟨r11.1, e11_0, e11_1, e11_2, e11_3⟩ _ r12.2 ⟨r12.1, e12_0, e12_1, e12_2⟩
  rcases c13 with hd | c13
  · obtain ⟨a, ha, hin⟩ := List.any_eq_true.mp hd
    exact finish S sx hs hconf a (List.all_eq_true.mp hit13 a ha)
      (fun x hx => adms_of_inbox a.1 FNO _ hin (admq_take FNO _ 13 (hfull x hx)))
  have c16 := c13 _ r13.2 ⟨r13.1, e13_0, e13_1, e13_2⟩ _ r14.2 ⟨r14.1, e14_0, e14_1, e14_2⟩ _ r15.2 ⟨r15.1, e15_0, e15_1, e15_2⟩
  rcases c16 with hd | c16
  · obtain ⟨a, ha, hin⟩ := List.any_eq_true.mp hd
    exact finish S sx hs hconf a (List.all_eq_true.mp hit16 a ha)
      (fun x hx => adms_of_inbox a.1 FNO _ hin (admq_take FNO _ 16 (hfull x hx)))
  have c20 := c16 _ r16.2 ⟨r16.1, e16_0, e16_1, e16_2⟩ _ r17.2 ⟨r17.1, e17_0, e17_1, e17_2⟩ _ r18.2 ⟨r18.1, e18_0, e18_1, e18_2⟩ _ r19.2 ⟨r19.1, e19_0, e19_1, e19_2⟩
  obtain ⟨a, ha, hin⟩ := List.any_eq_true.mp c20
  exact finish S sx hs hconf a (List.all_eq_true.mp hit20 a ha)
      (fun x hx => adms_of_inbox a.1 FNO _ hin (admq_take FNO _ 20 (hfull x hx)))

/-! ### Normalizing one linear form -/

/-- If a real function `g` varies by at most `r > 0` on a nonempty finite set and `m` is its least
value, then `(g - m) / r` takes values in `[0, 1]`, two points where `g` differs by exactly `r`
get the values `0` and `1`, and the value `0` is taken. -/
lemma norm1 {α : Type*} (S : Finset α) (hne : S.Nonempty) (g : α → ℝ) (r : ℝ) (hr : 0 < r)
    (hle : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ r) :
    ∃ m : ℝ, (∀ x ∈ S, 0 ≤ (g x - m) / r ∧ (g x - m) / r ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, |g x - g y| = r → Opp ((g x - m) / r) ((g y - m) / r)) ∧
      (∃ p ∈ S, (g p - m) / r = 0) := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S g hne
  refine ⟨g p, fun x hx => ⟨div_nonneg (by linarith [hmin x hx]) hr.le, ?_⟩, ?_,
    ⟨p, hp, by rw [sub_self, zero_div]⟩⟩
  · rw [div_le_one hr]
    have := (abs_le.mp (hle x hx p hp)).2
    linarith
  · intro x hx y hy hxy
    have hxu := (abs_le.mp (hle x hx p hp)).2
    have hyu := (abs_le.mp (hle y hy p hp)).2
    have hxl := hmin x hx
    have hyl := hmin y hy
    rcases abs_cases (g x - g y) with ⟨k, -⟩ | ⟨k, -⟩
    · right
      have e1 : g x - g p = r := by linarith
      have e2 : g y - g p = 0 := by linarith
      rw [e1, e2]
      exact ⟨div_self hr.ne', zero_div r⟩
    · left
      have e1 : g x - g p = 0 := by linarith
      have e2 : g y - g p = r := by linarith
      rw [e1, e2]
      exact ⟨zero_div r, div_self hr.ne'⟩

/-! ### The eight linear forms on `ℝ^4` -/

/-- The sign `1` or `-1` attached to the binary digit `i` of `k`. -/
def sg (k i : ℕ) : ℝ := 1 - 2 * ((k / 2 ^ i % 2 : ℕ) : ℝ)

/-- The form `x0 ± x1 ± x2 ± x3` with signs given by the binary digits of `k`. -/
def ff (k : ℕ) (x : Fin 4 → ℝ) : ℝ := x 0 + sg k 0 * x 1 + sg k 1 * x 2 + sg k 2 * x 3

lemma sg_cases (k i : ℕ) : sg k i = 1 ∨ sg k i = -1 := by
  unfold sg
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h | h
  · left
    rw [h]
    norm_num
  · right
    rw [h]
    norm_num

lemma l1dist_four (x y : Fin 4 → ℝ) :
    l1dist x y = |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3| := by
  show ∑ i, |x i - y i| = _
  rw [Fin.sum_univ_four]

lemma ff_sub (k : ℕ) (x y : Fin 4 → ℝ) :
    ff k x - ff k y =
      (x 0 - y 0) + sg k 0 * (x 1 - y 1) + sg k 1 * (x 2 - y 2) + sg k 2 * (x 3 - y 3) := by
  unfold ff
  ring

lemma f_le (k : ℕ) (x y : Fin 4 → ℝ) : |ff k x - ff k y| ≤ l1dist x y := by
  rw [l1dist_four, ff_sub]
  have a1 := le_abs_self (x 0 - y 0)
  have a2 := neg_abs_le (x 0 - y 0)
  have b1 := le_abs_self (x 1 - y 1)
  have b2 := neg_abs_le (x 1 - y 1)
  have c1 := le_abs_self (x 2 - y 2)
  have c2 := neg_abs_le (x 2 - y 2)
  have d1 := le_abs_self (x 3 - y 3)
  have d2 := neg_abs_le (x 3 - y 3)
  rcases sg_cases k 0 with h0 | h0 <;> rcases sg_cases k 1 with h1 | h1 <;>
    rcases sg_cases k 2 with h2 | h2 <;> rw [h0, h1, h2] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs4 (a b c d : ℝ) :
    ∃ k < 8, |a| + |b| + |c| + |d| = |a + sg k 0 * b + sg k 1 * c + sg k 2 * d| := by
  rcases abs_add_abs_eq a b with h1 | h1
  · rcases abs_add_abs_eq (a + b) c with h2 | h2
    · rcases abs_add_abs_eq (a + b + c) d with h3 | h3
      · refine ⟨0, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 0 0 = 1 by norm_num [sg], show sg 0 1 = 1 by norm_num [sg],
          show sg 0 2 = 1 by norm_num [sg]]
        congr 1
        ring
      · refine ⟨4, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 4 0 = 1 by norm_num [sg], show sg 4 1 = 1 by norm_num [sg],
          show sg 4 2 = -1 by norm_num [sg]]
        congr 1
        ring
    · rcases abs_add_abs_eq (a + b - c) d with h3 | h3
      · refine ⟨2, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 2 0 = 1 by norm_num [sg], show sg 2 1 = -1 by norm_num [sg],
          show sg 2 2 = 1 by norm_num [sg]]
        congr 1
        ring
      · refine ⟨6, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 6 0 = 1 by norm_num [sg], show sg 6 1 = -1 by norm_num [sg],
          show sg 6 2 = -1 by norm_num [sg]]
        congr 1
        ring
  · rcases abs_add_abs_eq (a - b) c with h2 | h2
    · rcases abs_add_abs_eq (a - b + c) d with h3 | h3
      · refine ⟨1, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 1 0 = -1 by norm_num [sg], show sg 1 1 = 1 by norm_num [sg],
          show sg 1 2 = 1 by norm_num [sg]]
        congr 1
        ring
      · refine ⟨5, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 5 0 = -1 by norm_num [sg], show sg 5 1 = 1 by norm_num [sg],
          show sg 5 2 = -1 by norm_num [sg]]
        congr 1
        ring
    · rcases abs_add_abs_eq (a - b - c) d with h3 | h3
      · refine ⟨3, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 3 0 = -1 by norm_num [sg], show sg 3 1 = -1 by norm_num [sg],
          show sg 3 2 = 1 by norm_num [sg]]
        congr 1
        ring
      · refine ⟨7, by norm_num, ?_⟩
        rw [h1, h2, h3, show sg 7 0 = -1 by norm_num [sg], show sg 7 1 = -1 by norm_num [sg],
          show sg 7 2 = -1 by norm_num [sg]]
        congr 1
        ring

lemma f_eq (x y : Fin 4 → ℝ) : ∃ k < 8, l1dist x y = |ff k x - ff k y| := by
  obtain ⟨k, hk, h⟩ := abs4 (x 0 - y 0) (x 1 - y 1) (x 2 - y 2) (x 3 - y 3)
  exact ⟨k, hk, by rw [l1dist_four, h, ff_sub]⟩

/-- Kusner's conjecture for the Manhattan distance in dimension 4. -/
lemma kusner_four (S : Finset (Fin 4 → ℝ)) (r : ℝ)
    (hr : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : S.card ≤ 8 := by
  rcases le_or_gt r 0 with h0 | h0
  · have h1 := card_le_one_of_nonpos S r h0 hr
    omega
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hle : ∀ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, |ff k x - ff k y| ≤ r := by
    intro k x hx y hy
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]
      exact h0.le
    · rw [← hr x hx y hy hxy]
      exact f_le k x y
  have hn := fun k : ℕ => norm1 S hne (ff k) r h0 (hle k)
  choose mm hb ho hz using hn
  apply core S (fun k x => (ff k x - mm k) / r)
  · intro k _ x hx
    exact hb k x hx
  · intro k _
    exact hz k
  · intro f hf x hx y hy
    have e0 : ∀ z : Fin 4 → ℝ, ff 0 z = z 0 + z 1 + z 2 + z 3 := fun z => by
      norm_num [ff, sg]
    have e1 : ∀ z : Fin 4 → ℝ, ff 1 z = z 0 - z 1 + z 2 + z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e2 : ∀ z : Fin 4 → ℝ, ff 2 z = z 0 + z 1 - z 2 + z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e3 : ∀ z : Fin 4 → ℝ, ff 3 z = z 0 - z 1 - z 2 + z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e4 : ∀ z : Fin 4 → ℝ, ff 4 z = z 0 + z 1 + z 2 - z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e5 : ∀ z : Fin 4 → ℝ, ff 5 z = z 0 - z 1 + z 2 - z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e6 : ∀ z : Fin 4 → ℝ, ff 6 z = z 0 + z 1 - z 2 - z 3 := fun z => by
      norm_num [ff, sg]
      ring
    have e7 : ∀ z : Fin 4 → ℝ, ff 7 z = z 0 - z 1 - z 2 - z 3 := fun z => by
      norm_num [ff, sg]
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F0, e4, e5, e6, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F1, e2, e3, e4, e5]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F2, e2, e3, e6, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F3, e1, e2, e5, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F4, e1, e3, e4, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F5, e1, e3, e5, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F6, e0, e1, e2, e3]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F7, e0, e1, e4, e5]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F8, e0, e1, e6, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F9, e0, e2, e4, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F10, e0, e2, e5, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F11, e0, e3, e4, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F12, e1, e2, e4, e6, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F13, e1, e2, e4, e5, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F14, e1, e2, e3, e4, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F15, e0, e1, e3, e5, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F16, e0, e2, e3, e5, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F17, e0, e3, e4, e5, e6]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F18, e0, e3, e5, e6, e7]
      push_cast
      ring
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [rv, F19, e0, e1, e2, e4, e7]
      push_cast
      ring
    cases hf
  · intro x hx y hy hxy
    obtain ⟨k, hk, hkeq⟩ := f_eq x y
    exact ⟨k, hk, ho k x hx y hy (by rw [← hkeq]; exact hr x hx y hy hxy)⟩

end OMA.Kusner4

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R1.H2 := by
  intro S hS
  obtain ⟨r, hr⟩ := hS
  exact OMA.Kusner4.kusner_four S r hr
