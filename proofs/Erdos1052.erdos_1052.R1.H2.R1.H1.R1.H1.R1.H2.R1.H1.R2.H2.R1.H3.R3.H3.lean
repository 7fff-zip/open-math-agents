import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3

/-!
No unitary perfect number has `3 ^ 11` exactly, `128 ∣ a`, `a > 1000 ^ 6` and the twelve given primes.

Step H3 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3` asks for a bound `A`
on `a = padicValNat 2 n` over the unitary perfect numbers `n` whose only repeated odd prime is `3`, with
`n.factorization 3 = 11`, `128 ∣ a`, `1000 ^ 6 < a`, and with the twelve primes
`5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367` dividing `n` (the residue conditions on `a` and `5 ∣ n` are
not used). There is no such `n`, so `A = 0` works.

Proof. The first steps are those of `main` of the reduction: the balance of `n` over the set `P` of its simple
odd primes (`kernel_balance_one`), the six forced primes `7, 17, 67, 83, 331, 661` (`E1052Strip.forced_fixed`)
and the stripped balance over `Q = P \ {7, 17, 67, 83, 331, 661}` (`E1052Strip.strip_eleven`):
`(2 ^ a + 1) * 8192 * ∏ (q + 1) = 2 ^ (a + 1) * 6561 * ∏ q`.
It says that every prime `c > 3` that divides some `q + 1` is in `Q`, divides only this `q + 1` and divides it
once (`facts` of the reduction `...R1.H2.R1.H1.R1`), that the sum of the `v_3 (q + 1)` over `Q` is at most `8`
(a 3-adic ledger), and that the sum of the `v_2 (q + 1)` is `a - 12`. In rational form the balance is
`(1 + 2 ^ (-a)) * ∏ (1 + 1 / q) = 6561 / 4096`.

The ledger is full: of the twelve primes, `5, 11, 23, 29, 47` use one unit each and `71` uses two, and the
prime `s ∣ 2 ^ a + 1` with `s % 3 = 2` and `11777 ≤ s` of `binary_source` (of the reduction) is in `Q` and uses
the eighth. It is `1` modulo `256`, because `128 ∣ a`. So a member of `Q` that is `2` modulo `3` is one of
`5, 11, 23, 29, 47, 71`, or it is at least `11777` and `1` modulo `256` (field `hS` of `Ctx`).

Then a certified frontier search, the one of my proof of the step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1`. The state `St Q a X N b m` says: the
members of the list `X` are in `Q`, every member of `Q` below `N` is in `X`, the members outside `X` have at
most `b` units of the ledger left, and `m` plus their 2-adic count is at most `a`. The least member `p` of `Q`
outside `X` has all its children below `N`, so it is `2 ^ i * 3 ^ j * e - 1` with `j ≤ b` and `e` a product of
distinct open members of `X` (members that divide no `x + 1` with `x` in `X`). A state dies
* when one of the twelve primes is below `N` and not in `X` (`kn_kill`),
* when the weight of `X` is already at least `6561 / 4096` (`up_kill`),
* when the weight of `X`, times `1 + 2 ^ (-100)`, times the largest possible weight of everything above `N`,
  is below `6561 / 4096` (`low_kill`: the unknown primes lie on disjoint Graham paths that start above an open
  member of `X`, at one of at most `b` primes `2 ^ k * 3 ^ j - 1` with `j ≥ 1`, or at a Mersenne prime).
A candidate that is `2` modulo `3` is dropped unless it passes the rule `hS`. The search starts from nothing
(`X = []`, `N = 4`, `b = 8`, `m = 12`), finds the twelve primes again and closes after 133984 states; the
largest scan position is about `2 ^ 54`.

The search is run by the kernel, so its functions are written for the kernel: recursors (also `Bool.rec` for
the tests), binary operations on numerals, small bodies. Its state does not contain `X`, only the open members
`O`, the families `F` (the numbers `3 ^ j * e` up to a cap `cp`), the two products `S = ∏ (x + 1)` and
`Pi = ∏ x`, the scan position `lo` (the `N` above), the end `hi` of the current window, `b`, `m` and the live
candidates `l` of the window. The tree of the search is cut into chunks. A chunk is given by a state without
families, `(lo, hi, b, m, S, Pi, O, l)`; its evaluation `runF cp Ch s` builds the families from `O` with a cap
`cp` of its own (`famAll`, complete by `fcomp_all`) and uses the roots `Ch` of its sub-chunks as an oracle.

Credit. The frontier search with the kills `up_kill` and `low_kill` is due to @aroth01 (merged proof of the
step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2`), in the form with a 3-adic ledger
that was used for the step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4`; the proofs of
`up_kill`, `low_kill`, `balance_q`, `weight_list`, `final_ineq`, `pow_window`, `dvd_of_primes` and the core of
`cand_mem` are taken from there, adapted to the constants `K`, `K'` of the balance. The base lemmas (`facts`,
`path_bound`, `tail_bound`, `exists_child`, ...) are those of reduction `...R1.H2.R1.H1.R1` by @adammcarter.
The stripped balance is `E1052Strip` of the reduction `...R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2`; the prime `s` and
the route to the balance are `binary_source` and `main` of the reduction of this step. That this step closes
with the rule for the last unit of the ledger was first seen in a Python search by another agent of the same
team, with another engine. New here: the search from nothing with the kill `kn_kill` for the given primes, the
rule `hS` in the search, the chunks without families with their own caps, and the tests as recursors.
-/

namespace S19E1052Z

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)

-- Section 1. The checks, as functions that the kernel evaluates cheaply: recursors (also for the tests, as
-- `Bool.rec` with the case `false` first), binary operations on numerals, small bodies.

/-- The odd primes below 1000. -/
def PL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- The product of the odd primes below 1000. -/
def PR : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

/-- `powModF v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
noncomputable def powModF (v : ℕ) (f b e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => Nat.mod 1 v)
    (fun _ ih e => Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v) f e

/-- Membership in a list, as a computation on numerals. -/
noncomputable def memF (v : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq v x)) l

/-- The number `v` has a proper divisor in the list `L`. -/
noncomputable def compL (v : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q _ ih => Bool.rec (motive := fun _ => Bool) ih
      (Bool.rec (motive := fun _ => Bool) ih true (Nat.blt q v)) (Nat.beq (Nat.mod v q) 0)) L

/-- Fermat's test to the base 3 fails for the number `v`. -/
noncomputable def fermatF (v : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false
    (Nat.beq (powModF v (Nat.succ (Nat.div (Nat.log2 v) 8)) 3 (Nat.sub v 1)) 1)

/-- A certificate that the number `v` is not prime. -/
noncomputable def compF (v : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true (fermatF v) (Nat.beq (Nat.gcd v PR) 1))
    (compL v [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) (Nat.ble v 997)

/-- A candidate `2` modulo `3` that is not a member: it is none of `5, 11, 23, 29, 47, 71`, and it is below
`11777` or not `1` modulo `256`. -/
noncomputable def chgF (v : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memF v [5, 11, 23, 29, 47, 71]))
      (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.mod v 256) 1)) (Nat.ble 11777 v))
    (Nat.beq (Nat.mod v 3) 2)

/-- A candidate that needs no attention: excluded by the rule for `2` modulo `3`, certainly not prime, or one
of the six stripped primes or `3`. -/
noncomputable def deadF (v : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (memF v [3, 7, 17, 67, 83, 331, 661]) (Nat.ble v 661))
      true (compF v))
    true (chgF v)

/-- The least `2 ^ i * w` with `i ≥ 1` above `lo` (when `0 < w`). -/
noncomputable def tOf (lo w : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.div lo w)))) w

/-- One family: its candidate `t - 1` is kept when `lo < t < 2 * lo` and the candidate is not dead. -/
noncomputable def liveT (lo t : ℕ) (ih : List ℕ) : List ℕ :=
  Bool.rec (motive := fun _ => List ℕ) ih
    (Bool.rec (motive := fun _ => List ℕ) ih
      (Bool.rec (motive := fun _ => List ℕ) (Nat.sub t 1 :: ih) ih (deadF (Nat.sub t 1)))
      (Nat.ble (Nat.succ t) (Nat.mul 2 lo)))
    (Nat.ble (Nat.succ lo) t)

/-- The candidates `2 ^ i * w - 1` in `[lo, 2 * lo - 1)` with `w` in `F` that are not dead. -/
noncomputable def liveC (lo : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun w _ ih => Bool.rec (motive := fun _ => List ℕ) ih (liveT lo (tOf lo w) ih) (Nat.ble w lo)) F

/-- The least member of a list, if any. -/
noncomputable def minF (l : List ℕ) : Option ℕ :=
  List.rec (motive := fun _ => Option ℕ) none
    (fun v _ ih => Option.rec (motive := fun _ => Option ℕ) (some v)
      (fun u => some (Bool.rec (motive := fun _ => ℕ) u v (Nat.ble v u))) ih) l

/-- The list without the number `y`. -/
noncomputable def remF (y : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun v _ ih => Bool.rec (motive := fun _ => List ℕ) (v :: ih) ih (Nat.beq v y)) l

/-- The open members that do not divide `y1`. -/
noncomputable def keepO (y1 : ℕ) (O : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun c _ ih => Bool.rec (motive := fun _ => List ℕ) (c :: ih) ih (Nat.beq (Nat.mod y1 c) 0)) O

/-- The product of the open members that divide `y1`. -/
noncomputable def closedG (y1 : ℕ) (O : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1
    (fun c _ ih => Bool.rec (motive := fun _ => ℕ) ih (Nat.mul c ih) (Nat.beq (Nat.mod y1 c) 0)) O

/-- One family `w` that stays: it is followed by `y * w` when this is at most the cap `cp`. -/
noncomputable def famK (cp yw w : ℕ) (ih : List ℕ) : List ℕ :=
  Bool.rec (motive := fun _ => List ℕ) (w :: ih) (w :: yw :: ih) (Nat.ble yw cp)

/-- One family `w`: it stays when it is coprime to `G` and not divisible by `t3`. -/
noncomputable def famT (cp y G t3 w : ℕ) (ih : List ℕ) : List ℕ :=
  Bool.rec (motive := fun _ => List ℕ) ih
    (Bool.rec (motive := fun _ => List ℕ) (famK cp (Nat.mul y w) w ih) ih (Nat.beq (Nat.mod w t3) 0))
    (Nat.beq (Nat.gcd w G) 1)

/-- The families after `y` has entered: those coprime to `G` and not divisible by `t3`, and their multiples
by `y` up to the cap `cp`. -/
noncomputable def famUpd (cp y G t3 : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun w _ ih => famT cp y G t3 w ih) F

/-- The powers `3 ^ j` with `j ≤ b`. -/
noncomputable def pow3L (b : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [1] (fun k ih => Nat.pow 3 (Nat.succ k) :: ih) b

/-- All families for the ledger `b` and the open members `O`: the numbers `3 ^ j * e` with `j ≤ b` and `e` a
product of distinct members of `O`, up to the cap `cp`. -/
noncomputable def famAll (cp b : ℕ) (O : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) (pow3L b)
    (fun c _ ih => famUpd cp c 1 (Nat.pow 3 (Nat.succ b)) ih) O

/-- The length of a list. -/
noncomputable def lenF (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-- A lower bound for the exponent of `2` in `t` (exact up to 64). -/
noncomputable def v2F (t : ℕ) : ℕ := Nat.log2 (Nat.gcd t 18446744073709551616)

/-- A lower bound for the exponent of `3` in `t` (exact up to 3). -/
noncomputable def v3F (t : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.mod t 3) 0)) 2 (Nat.beq (Nat.mod t 9) 0))
    3 (Nat.beq (Nat.mod t 27) 0)

/-- Some number of the list `L` is below `lo` and does not divide `Pi`. -/
noncomputable def knL (lo Pi : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun k _ ih => Bool.rec (motive := fun _ => Bool) ih
      (Bool.rec (motive := fun _ => Bool) true ih (Nat.beq (Nat.mod Pi k) 0)) (Nat.blt k lo)) L

/-- One of the twelve given primes is below the scan position `lo` and is not among the known members. The
test is only made up to `lo = 1000`; it is not needed above. -/
noncomputable def knF (lo Pi : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (knL lo Pi [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367]) (Nat.ble lo 1000)

/-- The weight of the known members alone is already too large. -/
noncomputable def upF (K K' Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 K) Pi) (Nat.mul K' S)

/-- The comparison of `lowF`, with `p2 = 2 ^ max m m0` and `E` the number of open members plus the ledger. -/
noncomputable def lowG (K K' S Pi N E p2 : ℕ) : Bool :=
  Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.succ p2) K') S) (Nat.pow (Nat.succ N) (Nat.succ E)))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p2) K) Pi) (Nat.pow (Nat.sub N 1) E)) (Nat.sub N 3))

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
noncomputable def lowF (K K' m0 nO S Pi N b m : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (lowG K K' S Pi N (Nat.add nO b) (Nat.pow 2 (Bool.rec (motive := fun _ => ℕ) m m0 (Nat.ble m m0))))
    (Nat.ble 5 N)

/-- Equality of two lists of numbers, as a computation on numerals. -/
noncomputable def eqF (s : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun t => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t)
    (fun a _ ih t => List.rec (motive := fun _ => Bool) false
      (fun b t' _ => Bool.rec (motive := fun _ => Bool) false (ih t') (Nat.beq a b)) t) s

/-- The lists of a listed state are those of the current state. -/
noncomputable def inChL (s : List ℕ × List ℕ) (O l : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (eqF s.2 l) (eqF s.1 O)

/-- The numbers of a listed state are those of the current state. A listed state is
`(lo, hi, b, m, S, Pi, O, l)`. -/
noncomputable def inChN (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) (S Pi lo hi b m : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq s.2.2.2.2.2.1 Pi) (Nat.beq s.2.2.2.2.1 S))
          (Nat.beq s.2.2.2.1 m))
        (Nat.beq s.2.2.1 b))
      (Nat.beq s.2.1 hi))
    (Nat.beq s.1 lo)

/-- The state is one of the listed states. The families are not compared: a listed state has none. -/
noncomputable def inChF (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    (O : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun s _ ih => Bool.rec (motive := fun _ => Bool) ih
      (Bool.rec (motive := fun _ => Bool) ih true (inChL s.2.2.2.2.2.2 O l)) (inChN s S Pi lo hi b m)) Ch

/-- The branch in which `y` is a member: the last step, with the new families `F'`. -/
noncomputable def inB3 (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F' : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  ih (y :: keepO y1 O) F' (Nat.mul y1 S) (Nat.mul y Pi) y1 (Nat.succ (Nat.mul 2 y)) b' (Nat.add m (v2F y1))
    (liveC y1 F')

/-- The branch in which `y` is a member, with `y1 = y + 1` and the new ledger `b'`. -/
noncomputable def inB2 (cp : ℕ) (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  inB3 ih O (famUpd cp y (closedG y1 O) (Nat.pow 3 (Nat.succ b')) F) S Pi m y y1 b'

/-- The two branches for the least live candidate `y`. -/
noncomputable def splitB (cp : ℕ) (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) (y y1 : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (ih O F S Pi y1 hi b m (remF y l))
    (inB2 cp ih O F S Pi m y y1 (Nat.sub b (v3F y1)))

/-- The step of the search after the kills: a new window, or the two branches. -/
noncomputable def stepB (cp : ℕ) (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Option.rec (motive := fun _ => Bool)
      (ih O F S Pi hi (Nat.sub (Nat.mul 2 hi) 1) b m (liveC hi F))
      (fun y => splitB cp ih O F S Pi hi b m l y (Nat.succ y)) (minF l))
    (Nat.ble hi cp)

/-- The search with fuel `f` from the state `(O, F, S, Pi, lo, hi, b, m, l)`. `O` holds the open members,
`F` the families `3 ^ j * e` up to the cap `cp`, `S` and `Pi` the products of the `x + 1` and of the known
members `x`, `lo` is the scan position, `hi` the end of the current window, `l` the live candidates of the
window that are still to be looked at. A state listed in `Ch` is accepted without search. -/
noncomputable def searchF (K K' m0 cp : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    (f : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih O F S Pi lo hi b m l =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (stepB cp ih O F S Pi hi b m l) true
              (lowF K K' m0 (lenF O) S Pi lo b m))
            true (upF K K' Pi S))
          true (knF lo Pi))
        true (inChF Ch O S Pi lo hi b m l)) f

/-- The evaluation of one chunk: the search from the listed state `s`, with the cap `cp` for its families and
the oracle `Ch`. -/
noncomputable def runF (cp : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  searchF 6561 8192 100 cp Ch 400 s.2.2.2.2.2.2.1 (famAll cp s.2.2.1 s.2.2.2.2.2.2.1) s.2.2.2.2.1 s.2.2.2.2.2.1
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.2.2

-- Section 2. What the functions of Section 1 compute.

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem rec_false {α : Type} (a b : α) {c : Bool} (h : c = false) :
    Bool.rec (motive := fun _ => α) a b c = a := by
  subst h
  rfl

theorem rec_true {α : Type} (a b : α) {c : Bool} (h : c = true) :
    Bool.rec (motive := fun _ => α) a b c = b := by
  subst h
  rfl

theorem rec_tt {c a b : Bool} (h : Bool.rec (motive := fun _ => Bool) b a c = true) :
    (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem rec_ff {c a : Bool} (h : Bool.rec (motive := fun _ => Bool) false a c = true) :
    c = true ∧ a = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem powModF_succ (v f b e : ℕ) :
    powModF v (f + 1) b e = (powModF v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl

theorem powModF_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powModF v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powModF_succ, powModF_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem memF_iff (v : ℕ) : ∀ l : List ℕ, memF v l = true ↔ v ∈ l
  | [] => ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | x :: t => by
    have ih := memF_iff v t
    show Bool.rec (motive := fun _ => Bool) (memF v t) true (Nat.beq v x) = true ↔ v ∈ x :: t
    rw [List.mem_cons]
    cases hb : Nat.beq v x
    · show memF v t = true ↔ _
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · rw [beq_of_eq h] at hb
          exact absurd hb.symm Bool.false_ne_true
        · exact h
    · exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true hb), fun _ => rfl⟩

theorem compL_prime {p : ℕ} (hp : p.Prime) : ∀ L : List ℕ, (∀ q ∈ L, 1 < q) → compL p L = false
  | [], _ => rfl
  | q :: t, hL => by
    have ih := compL_prime hp t (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    show Bool.rec (motive := fun _ => Bool) (compL p t)
      (Bool.rec (motive := fun _ => Bool) (compL p t) true (Nat.blt q p)) (Nat.beq (Nat.mod p q) 0) = false
    rw [ih]
    cases hb : Nat.beq (Nat.mod p q) 0
    · rfl
    · have hq1 : 1 < q := hL q List.mem_cons_self
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      have hqp : q = p := by
        rcases (Nat.dvd_prime hp).mp hdvd with h | h
        · omega
        · exact h
      have hbl : Nat.blt q p = false := by
        cases h : Nat.blt q p
        · rfl
        · rw [Nat.blt_eq] at h
          omega
      show Bool.rec (motive := fun _ => Bool) false true (Nat.blt q p) = false
      exact rec_false _ _ hbl

theorem PR_eq : PR = PL.prod := by
  decide +kernel

theorem PL_le : ∀ q ∈ PL, q ≤ 997 := by
  decide +kernel

theorem PL_pos : ∀ q ∈ PL, 0 < q := by
  decide +kernel

theorem not_compF {p : ℕ} (hp : p.Prime) : compF p = false := by
  show Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true (fermatF p) (Nat.beq (Nat.gcd p PR) 1))
    (compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) (Nat.ble p 997) = false
  cases hle : Nat.ble p 997
  · have hgt : 997 < p := by
      by_contra hc
      have hb : Nat.ble p 997 = true := Nat.ble_eq_true_of_le (by omega)
      rw [hb] at hle
      exact absurd hle.symm Bool.false_ne_true
    have hcop : Nat.gcd p PR = 1 := by
      have hc : Nat.Coprime p PR := by
        rw [Nat.Prime.coprime_iff_not_dvd hp, PR_eq]
        intro hd
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
        have h1 := Nat.le_of_dvd (PL_pos q hq) hpq
        have h2 := PL_le q hq
        omega
      exact hc
    have hfuel : p - 1 < 256 ^ (Nat.log2 p / 8 + 1) := by
      have h1 : p < 2 ^ (Nat.log2 p + 1) := Nat.lt_log2_self
      have h2 : (256 : ℕ) ^ (Nat.log2 p / 8 + 1) = 2 ^ (8 * (Nat.log2 p / 8 + 1)) := by
        rw [pow_mul]
        norm_num
      have h3 : 2 ^ (Nat.log2 p + 1) ≤ 2 ^ (8 * (Nat.log2 p / 8 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h2]
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le p 1) h1) h3
    have hfer : 3 ^ (p - 1) % p = 1 := by
      have hcop3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop3
      rw [Nat.totient_prime hp] at h
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      have h' : 3 ^ (p - 1) % p = 1 % p := h
      rw [h', h1]
    have hpm : powModF p (Nat.succ (Nat.div (Nat.log2 p) 8)) 3 (Nat.sub p 1) = 1 := by
      show powModF p (Nat.log2 p / 8 + 1) 3 (p - 1) = 1
      rw [powModF_eq p _ 3 (p - 1) hfuel, hfer]
    show Bool.rec (motive := fun _ => Bool) true (fermatF p) (Nat.beq (Nat.gcd p PR) 1) = false
    rw [rec_true _ _ (beq_of_eq hcop)]
    show Bool.rec (motive := fun _ => Bool) true false
      (Nat.beq (powModF p (Nat.succ (Nat.div (Nat.log2 p) 8)) 3 (Nat.sub p 1)) 1) = false
    exact rec_true _ _ (beq_of_eq hpm)
  · show compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] = false
    exact compL_prime hp _ (by decide)

theorem not_chgF {p : ℕ}
    (hc : p % 3 = 2 → p ∈ ([5, 11, 23, 29, 47, 71] : List ℕ) ∨ (11777 ≤ p ∧ p % 256 = 1)) :
    chgF p = false := by
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memF p [5, 11, 23, 29, 47, 71]))
      (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.mod p 256) 1)) (Nat.ble 11777 p))
    (Nat.beq (Nat.mod p 3) 2) = false
  cases h3 : Nat.beq (Nat.mod p 3) 2
  · rfl
  · have hmod : p % 3 = 2 := Nat.eq_of_beq_eq_true h3
    show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memF p [5, 11, 23, 29, 47, 71]))
      (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.mod p 256) 1)) (Nat.ble 11777 p) = false
    cases hbig : Nat.ble 11777 p
    · show Bool.rec (motive := fun _ => Bool) true false (memF p [5, 11, 23, 29, 47, 71]) = false
      rcases hc hmod with h | ⟨h, -⟩
      · exact rec_true _ _ ((memF_iff p _).mpr h)
      · rw [Nat.ble_eq_true_of_le h] at hbig
        exact absurd hbig.symm Bool.false_ne_true
    · show Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.mod p 256) 1) = false
      have hle : 11777 ≤ p := Nat.le_of_ble_eq_true hbig
      rcases hc hmod with h | ⟨-, h⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        omega
      · exact rec_true _ _ (beq_of_eq (show Nat.mod p 256 = 1 from h))

theorem not_deadF {p : ℕ} (hp : p.Prime) (hY : p ∉ ([3, 7, 17, 67, 83, 331, 661] : List ℕ))
    (hc : p % 3 = 2 → p ∈ ([5, 11, 23, 29, 47, 71] : List ℕ) ∨ (11777 ≤ p ∧ p % 256 = 1)) :
    deadF p = false := by
  show Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (memF p [3, 7, 17, 67, 83, 331, 661]) (Nat.ble p 661))
      true (compF p))
    true (chgF p) = false
  rw [rec_false _ _ (not_chgF hc), rec_false _ _ (not_compF hp)]
  have hm : memF p [3, 7, 17, 67, 83, 331, 661] = false := by
    cases h : memF p [3, 7, 17, 67, 83, 331, 661]
    · rfl
    · exact absurd ((memF_iff p _).mp h) hY
  rw [hm]
  cases Nat.ble p 661 <;> rfl

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem tOf_eq {lo w i t : ℕ} (hw : 0 < w) (hwN : w ≤ lo) (ht : t = 2 ^ i * w) (h1 : lo < t) (h2 : t < 2 * lo) :
    tOf lo w = t :=
  pow_window hw hwN ht h1 h2

theorem liveT_sub {lo t v : ℕ} {ih : List ℕ} (h : v ∈ liveT lo t ih) :
    v ∈ ih ∨ (v = t - 1 ∧ lo < t ∧ t < 2 * lo) := by
  unfold liveT at h
  cases h1 : Nat.ble (Nat.succ lo) t
  · rw [h1] at h
    exact Or.inl h
  · rw [h1] at h
    cases h2 : Nat.ble (Nat.succ t) (Nat.mul 2 lo)
    · rw [h2] at h
      exact Or.inl h
    · rw [h2] at h
      cases h3 : deadF (Nat.sub t 1)
      · rw [h3] at h
        have h' : v ∈ Nat.sub t 1 :: ih := h
        rcases List.mem_cons.mp h' with h4 | h4
        · exact Or.inr ⟨h4, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
        · exact Or.inl h4
      · rw [h3] at h
        exact Or.inl h

theorem liveT_mem {lo t : ℕ} {ih : List ℕ} (h1 : lo < t) (h2 : t < 2 * lo) (h3 : deadF (t - 1) = false) :
    t - 1 ∈ liveT lo t ih := by
  have e1 : Nat.ble (Nat.succ lo) t = true := Nat.ble_eq_true_of_le h1
  have e2 : Nat.ble (Nat.succ t) (Nat.mul 2 lo) = true := Nat.ble_eq_true_of_le h2
  have e3 : deadF (Nat.sub t 1) = false := h3
  unfold liveT
  rw [rec_true _ _ e1, rec_true _ _ e2, rec_false _ _ e3]
  exact List.mem_cons_self

theorem liveT_mono {lo t v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ liveT lo t ih := by
  unfold liveT
  cases Nat.ble (Nat.succ lo) t
  · exact h
  · cases Nat.ble (Nat.succ t) (Nat.mul 2 lo)
    · exact h
    · cases deadF (Nat.sub t 1)
      · show v ∈ Nat.sub t 1 :: ih
        exact List.mem_cons_of_mem _ h
      · exact h

theorem liveC_cons (lo w : ℕ) (t : List ℕ) :
    liveC lo (w :: t) =
      Bool.rec (motive := fun _ => List ℕ) (liveC lo t) (liveT lo (tOf lo w) (liveC lo t)) (Nat.ble w lo) := rfl

theorem liveC_mem {lo : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → w ≤ lo → lo < tOf lo w → tOf lo w < 2 * lo →
    deadF (tOf lo w - 1) = false → tOf lo w - 1 ∈ liveC lo F
  | [], _, h, _, _, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, hw, h1, h2, h3 => by
    rw [liveC_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, rec_true _ _ (Nat.ble_eq_true_of_le hw)]
      exact liveT_mem h1 h2 h3
    · have ih := liveC_mem t h hw h1 h2 h3
      cases Nat.ble x lo
      · exact ih
      · show tOf lo w - 1 ∈ liveT lo (tOf lo x) (liveC lo t)
        exact liveT_mono ih

theorem liveC_sub {lo : ℕ} : ∀ (F : List ℕ) {v : ℕ}, v ∈ liveC lo F → lo ≤ v ∧ v + 1 < 2 * lo
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [liveC_cons] at h
    cases hx : Nat.ble x lo
    · rw [hx] at h
      have h' : v ∈ liveC lo t := h
      exact liveC_sub t h'
    · rw [hx] at h
      have h' : v ∈ liveT lo (tOf lo x) (liveC lo t) := h
      rcases liveT_sub h' with h4 | ⟨hv, h1, h2⟩
      · exact liveC_sub t h4
      · omega

theorem minF_cons (v : ℕ) (t : List ℕ) : minF (v :: t) =
    Option.rec (motive := fun _ => Option ℕ) (some v)
      (fun u => some (Bool.rec (motive := fun _ => ℕ) u v (Nat.ble v u))) (minF t) := rfl

theorem minF_none : ∀ l : List ℕ, minF l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have h' : some v = none := h
      exact absurd h' (by simp)
    | some u =>
      rw [hm] at h
      have h' : some (Bool.rec (motive := fun _ => ℕ) u v (Nat.ble v u)) = none := h
      exact absurd h' (by simp)

theorem minF_some : ∀ (l : List ℕ) (y : ℕ), minF l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by
    have h' : (none : Option ℕ) = some y := h
    exact absurd h' (by simp)
  | v :: t, y, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have ht := minF_none t hm
      have e : v = y := Option.some.inj h
      rw [← e, ht]
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    | some u =>
      rw [hm] at h
      obtain ⟨hut, hmin⟩ := minF_some t u hm
      have e : Bool.rec (motive := fun _ => ℕ) u v (Nat.ble v u) = y := Option.some.inj h
      cases hb : Nat.ble v u
      · rw [hb] at e
        have e' : u = y := e
        have huv : ¬ v ≤ u := fun hle => by
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact absurd hb Bool.false_ne_true.symm
        rw [← e']
        refine ⟨List.mem_cons_of_mem _ hut, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hmin w h1
      · rw [hb] at e
        have e' : v = y := e
        have hvu : v ≤ u := Nat.le_of_ble_eq_true hb
        rw [← e']
        refine ⟨List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hvu.trans (hmin w h1)

theorem remF_cons (y v : ℕ) (t : List ℕ) :
    remF y (v :: t) = Bool.rec (motive := fun _ => List ℕ) (v :: remF y t) (remF y t) (Nat.beq v y) := rfl

theorem mem_remF {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ l → v ≠ y → v ∈ remF y l
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: t, v, h, hne => by
    rw [remF_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, rec_false _ _ (beq_false_of_ne hne)]
      exact List.mem_cons_self
    · have ih := mem_remF t h hne
      cases Nat.beq x y
      · show v ∈ x :: remF y t
        exact List.mem_cons_of_mem _ ih
      · exact ih

theorem remF_sub {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ remF y l → v ∈ l ∧ v ≠ y
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [remF_cons] at h
    cases hb : Nat.beq x y
    · rw [hb] at h
      have h' : v ∈ x :: remF y t := h
      rcases List.mem_cons.mp h' with h1 | h1
      · refine ⟨by rw [h1]; exact List.mem_cons_self, fun e => ?_⟩
        rw [← h1, e, Nat.beq_refl] at hb
        exact absurd hb Bool.false_ne_true.symm
      · exact ⟨List.mem_cons_of_mem _ (remF_sub t h1).1, (remF_sub t h1).2⟩
    · rw [hb] at h
      have h' : v ∈ remF y t := h
      exact ⟨List.mem_cons_of_mem _ (remF_sub t h').1, (remF_sub t h').2⟩

theorem keepO_eq (y1 : ℕ) : ∀ O : List ℕ, keepO y1 O = O.filter (fun c => (y1 % c != 0))
  | [] => rfl
  | c :: t => by
    show Bool.rec (motive := fun _ => List ℕ) (c :: keepO y1 t) (keepO y1 t) (Nat.beq (Nat.mod y1 c) 0) = _
    rw [keepO_eq y1 t, List.filter_cons]
    cases hb : Nat.beq (Nat.mod y1 c) 0
    · have hne : (y1 % c != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        rw [beq_of_eq (show Nat.mod y1 c = 0 from h0)] at hb
        exact absurd hb Bool.false_ne_true.symm
      exact (if_pos hne).symm
    · have h0 : y1 % c = 0 := Nat.eq_of_beq_eq_true hb
      have hne : ¬ ((y1 % c != 0) = true) := by
        rw [bne_iff_ne]
        exact fun h => h h0
      exact (if_neg hne).symm

theorem closedG_dvd {y1 c : ℕ} (hc : c.Prime) : ∀ O : List ℕ, (∀ x ∈ O, x.Prime) → c ∣ closedG y1 O →
    c ∈ O ∧ c ∣ y1
  | [], _, h => absurd (show c ∣ 1 from h) hc.not_dvd_one
  | x :: t, hO, h => by
    have hx : x.Prime := hO x List.mem_cons_self
    have ht : ∀ z ∈ t, z.Prime := fun z hz => hO z (List.mem_cons_of_mem _ hz)
    have h' : c ∣ Bool.rec (motive := fun _ => ℕ) (closedG y1 t) (Nat.mul x (closedG y1 t))
        (Nat.beq (Nat.mod y1 x) 0) := h
    cases hb : Nat.beq (Nat.mod y1 x) 0
    · rw [hb] at h'
      have h'' : c ∣ closedG y1 t := h'
      obtain ⟨h1, h2⟩ := closedG_dvd hc t ht h''
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [hb] at h'
      have hx0 : y1 % x = 0 := Nat.eq_of_beq_eq_true hb
      rcases (Nat.Prime.dvd_mul hc).mp (show c ∣ x * closedG y1 t from h') with h1 | h1
      · have e := (Nat.prime_dvd_prime_iff_eq hc hx).mp h1
        rw [e]
        exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hx0⟩
      · obtain ⟨h2, h3⟩ := closedG_dvd hc t ht h1
        exact ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem famT_mono {cp y G t3 w v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ famT cp y G t3 w ih := by
  unfold famT
  cases Nat.beq (Nat.gcd w G) 1
  · exact h
  · cases Nat.beq (Nat.mod w t3) 0
    · unfold famK
      cases Nat.ble (Nat.mul y w) cp
      · show v ∈ w :: ih
        exact List.mem_cons_of_mem _ h
      · show v ∈ w :: Nat.mul y w :: ih
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact h

theorem famT_mem {cp y G t3 w : ℕ} {ih : List ℕ} (h1 : Nat.gcd w G = 1) (h2 : w % t3 ≠ 0) :
    w ∈ famT cp y G t3 w ih ∧ (y * w ≤ cp → y * w ∈ famT cp y G t3 w ih) := by
  unfold famT
  rw [rec_true _ _ (beq_of_eq h1), rec_false _ _ (beq_false_of_ne (show Nat.mod w t3 ≠ 0 from h2))]
  unfold famK
  cases hb : Nat.ble (Nat.mul y w) cp
  · show w ∈ w :: ih ∧ (y * w ≤ cp → y * w ∈ w :: ih)
    refine ⟨List.mem_cons_self, fun hle => ?_⟩
    have hb' : Nat.ble (Nat.mul y w) cp = true := Nat.ble_eq_true_of_le hle
    rw [hb'] at hb
    exact absurd hb Bool.false_ne_true.symm
  · show w ∈ w :: Nat.mul y w :: ih ∧ (y * w ≤ cp → y * w ∈ w :: Nat.mul y w :: ih)
    exact ⟨List.mem_cons_self, fun _ => List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem famUpd_cons (cp y G t3 w : ℕ) (t : List ℕ) :
    famUpd cp y G t3 (w :: t) = famT cp y G t3 w (famUpd cp y G t3 t) := rfl

theorem famUpd_mem {cp y G t3 : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → Nat.gcd w G = 1 → w % t3 ≠ 0 →
    w ∈ famUpd cp y G t3 F ∧ (y * w ≤ cp → y * w ∈ famUpd cp y G t3 F)
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, h1, h2 => by
    rw [famUpd_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h]
      exact famT_mem h1 h2
    · obtain ⟨a, b⟩ := famUpd_mem t h h1 h2
      exact ⟨famT_mono a, fun hle => famT_mono (b hle)⟩

theorem pow3L_mem : ∀ (b j : ℕ), j ≤ b → 3 ^ j ∈ pow3L b
  | 0, j, h => by
    have e : j = 0 := by omega
    rw [e]
    show (3 : ℕ) ^ 0 ∈ [1]
    simp
  | b + 1, j, h => by
    show 3 ^ j ∈ Nat.pow 3 (Nat.succ b) :: pow3L b
    by_cases e : j = b + 1
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pow3L_mem b j (by omega))

theorem not_pow3_dvd {b j e : ℕ} (hj : j ≤ b) (h3 : ¬ 3 ∣ e) : (3 ^ j * e) % 3 ^ (b + 1) ≠ 0 := by
  intro hmod
  have hdvd : 3 ^ (b + 1) ∣ 3 ^ j * e := Nat.dvd_of_mod_eq_zero hmod
  have h1 : 3 ^ (j + 1) ∣ 3 ^ j * e := (pow_dvd_pow 3 (by omega)).trans hdvd
  rw [pow_succ] at h1
  exact h3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) h1)

/-- The list `famAll cp b O` holds every `3 ^ j * e` up to `cp` with `j ≤ b` and `e` a product of distinct
members of `O`. -/
theorem fcomp_all (cp b : ℕ) : ∀ (O : List ℕ) (j e : ℕ), j ≤ b → (∀ c ∈ O, c.Prime ∧ c ≠ 3) →
    (∀ c : ℕ, c.Prime → c ∣ e → c ∈ O) → (∀ c : ℕ, c.Prime → ¬ c * c ∣ e) → 3 ^ j * e ≤ cp →
    3 ^ j * e ∈ famAll cp b O
  | [], j, e, hj, _, hopen, _, _ => by
    have he : e = 1 := by
      by_contra hne
      obtain ⟨c, hc, hce⟩ := Nat.exists_prime_and_dvd hne
      exact absurd (hopen c hc hce) List.not_mem_nil
    rw [he, mul_one]
    exact pow3L_mem b j hj
  | c0 :: t, j, e, hj, hO, hopen, hsq, hcap => by
    show 3 ^ j * e ∈ famUpd cp c0 1 (Nat.pow 3 (Nat.succ b)) (famAll cp b t)
    have hc0 := (hO c0 List.mem_cons_self).1
    have hOt : ∀ c ∈ t, c.Prime ∧ c ≠ 3 := fun c hc => hO c (List.mem_cons_of_mem _ hc)
    have h3e : ∀ e' : ℕ, (∀ c : ℕ, c.Prime → c ∣ e' → c ∈ t) → ¬ 3 ∣ e' := fun e' h hd =>
      (hOt 3 (h 3 Nat.prime_three hd)).2 rfl
    by_cases hye : c0 ∣ e
    · obtain ⟨e0, rfl⟩ := hye
      have hyne : ¬ c0 ∣ e0 := fun hd => hsq c0 hc0 (Nat.mul_dvd_mul_left c0 hd)
      have h0 : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ t := by
        intro c hc hce
        rcases List.mem_cons.mp (hopen c hc (hce.mul_left c0)) with h | h
        · rw [h] at hce
          exact absurd hce hyne
        · exact h
      have hs0 : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e0 := fun c hc hcc => hsq c hc (hcc.mul_left c0)
      have hle : 3 ^ j * e0 ≤ 3 ^ j * (c0 * e0) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hc0.pos)
      have hmem := fcomp_all cp b t j e0 hj hOt h0 hs0 (hle.trans hcap)
      have e' : 3 ^ j * (c0 * e0) = c0 * (3 ^ j * e0) := by ring
      rw [e'] at hcap ⊢
      exact (famUpd_mem (famAll cp b t) hmem (Nat.gcd_one_right _) (not_pow3_dvd hj (h3e e0 h0))).2 hcap
    · have h0 : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ t := by
        intro c hc hce
        rcases List.mem_cons.mp (hopen c hc hce) with h | h
        · rw [h] at hce
          exact absurd hce hye
        · exact h
      have hmem := fcomp_all cp b t j e hj hOt h0 hsq hcap
      exact (famUpd_mem (famAll cp b t) hmem (Nat.gcd_one_right _) (not_pow3_dvd hj (h3e e h0))).1

theorem lenF_eq : ∀ l : List ℕ, lenF l = l.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (lenF_eq t)

theorem v2F_le {t : ℕ} (ht : t ≠ 0) : v2F t ≤ t.factorization 2 := by
  have hg : Nat.gcd t 18446744073709551616 ∣ 2 ^ 64 := by
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
  have hv : v2F t = k := by
    show Nat.log2 (Nat.gcd t 18446744073709551616) = k
    rw [hk, Nat.log2_two_pow]
  rw [hv]
  refine (Nat.prime_two.pow_dvd_iff_le_factorization ht).mp ?_
  rw [← hk]
  exact Nat.gcd_dvd_left _ _

theorem v3F_le {t : ℕ} (ht : t ≠ 0) : v3F t ≤ t.factorization 3 := by
  have key : ∀ k : ℕ, 3 ^ k ∣ t → k ≤ t.factorization 3 := fun k h =>
    (Nat.prime_three.pow_dvd_iff_le_factorization ht).mp h
  show Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.mod t 3) 0)) 2 (Nat.beq (Nat.mod t 9) 0))
    3 (Nat.beq (Nat.mod t 27) 0) ≤ _
  cases h27 : Nat.beq (Nat.mod t 27) 0
  · cases h9 : Nat.beq (Nat.mod t 9) 0
    · cases h3 : Nat.beq (Nat.mod t 3) 0
      · exact Nat.zero_le _
      · have hd : 3 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
        exact key 1 (by rw [pow_one]; exact hd)
    · have hd : 9 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h9)
      exact key 2 (by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
  · have hd : 27 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h27)
    exact key 3 (by rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact hd)

theorem knL_true {lo Pi : ℕ} : ∀ L : List ℕ, knL lo Pi L = true → ∃ k ∈ L, k < lo ∧ ¬ k ∣ Pi
  | [], h => absurd h Bool.false_ne_true
  | k :: t, h => by
    have h' : Bool.rec (motive := fun _ => Bool) (knL lo Pi t)
        (Bool.rec (motive := fun _ => Bool) true (knL lo Pi t) (Nat.beq (Nat.mod Pi k) 0))
        (Nat.blt k lo) = true := h
    rcases rec_tt h' with ⟨hlt, h2⟩ | ⟨-, h2⟩
    · cases hb : Nat.beq (Nat.mod Pi k) 0
      · refine ⟨k, List.mem_cons_self, ?_, fun hd => ?_⟩
        · rw [Nat.blt_eq] at hlt
          exact hlt
        · rw [beq_of_eq (show Nat.mod Pi k = 0 from Nat.mod_eq_zero_of_dvd hd)] at hb
          exact absurd hb Bool.false_ne_true.symm
      · rw [hb] at h2
        have h2' : knL lo Pi t = true := h2
        obtain ⟨k', hk', h3⟩ := knL_true t h2'
        exact ⟨k', List.mem_cons_of_mem _ hk', h3⟩
    · obtain ⟨k', hk', h3⟩ := knL_true t h2
      exact ⟨k', List.mem_cons_of_mem _ hk', h3⟩

theorem knF_true {lo Pi : ℕ} (h : knF lo Pi = true) :
    ∃ k ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367] : List ℕ), k < lo ∧ ¬ k ∣ Pi := by
  have h' : Bool.rec (motive := fun _ => Bool) false
      (knL lo Pi [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367]) (Nat.ble lo 1000) = true := h
  exact knL_true _ (rec_ff h').2

theorem eqF_eq : ∀ (s t : List ℕ), eqF s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | a :: s, b :: t, h => by
    have h' : Bool.rec (motive := fun _ => Bool) false (eqF s t) (Nat.beq a b) = true := h
    obtain ⟨hb, hr⟩ := rec_ff h'
    rw [Nat.eq_of_beq_eq_true hb, eqF_eq s t hr]

theorem inChF_mem : ∀ (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    {O : List ℕ} {S Pi lo hi b m : ℕ} {l : List ℕ},
    inChF Ch O S Pi lo hi b m l = true → (lo, hi, b, m, S, Pi, O, l) ∈ Ch
  | [], _, _, _, _, _, _, _, _, h => absurd h Bool.false_ne_true
  | (s1, s2, s3, s4, s5, s6, s7, s8) :: t, O, S, Pi, lo, hi, b, m, l, h => by
    have h' : Bool.rec (motive := fun _ => Bool) (inChF t O S Pi lo hi b m l)
        (Bool.rec (motive := fun _ => Bool) (inChF t O S Pi lo hi b m l) true (inChL (s7, s8) O l))
        (inChN (s1, s2, s3, s4, s5, s6, s7, s8) S Pi lo hi b m) = true := h
    rcases rec_tt h' with ⟨hn, h2⟩ | ⟨-, h2⟩
    · rcases rec_tt h2 with ⟨hl, -⟩ | ⟨-, h3⟩
      · have hn' : Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool) false
                  (Bool.rec (motive := fun _ => Bool) false (Nat.beq s6 Pi) (Nat.beq s5 S))
                  (Nat.beq s4 m))
                (Nat.beq s3 b))
              (Nat.beq s2 hi))
            (Nat.beq s1 lo) = true := hn
        obtain ⟨e1, hn'⟩ := rec_ff hn'
        obtain ⟨e2, hn'⟩ := rec_ff hn'
        obtain ⟨e3, hn'⟩ := rec_ff hn'
        obtain ⟨e4, hn'⟩ := rec_ff hn'
        obtain ⟨e5, e6⟩ := rec_ff hn'
        have hl' : Bool.rec (motive := fun _ => Bool) false (eqF s8 l) (eqF s7 O) = true := hl
        obtain ⟨f1, f3⟩ := rec_ff hl'
        rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, Nat.eq_of_beq_eq_true e3,
          Nat.eq_of_beq_eq_true e4, Nat.eq_of_beq_eq_true e5, Nat.eq_of_beq_eq_true e6,
          eqF_eq _ _ f1, eqF_eq _ _ f3]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (inChF_mem t h3)
    · exact List.mem_cons_of_mem _ (inChF_mem t h2)

theorem searchF_succ (K K' m0 cp : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) (f : ℕ)
    (O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) :
    searchF K K' m0 cp Ch (f + 1) O F S Pi lo hi b m l =
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (stepB cp (searchF K K' m0 cp Ch f) O F S Pi hi b m l) true
              (lowF K K' m0 (lenF O) S Pi lo b m))
            true (upF K K' Pi S))
          true (knF lo Pi))
        true (inChF Ch O S Pi lo hi b m l) := rfl

-- Section 3. The setting and the state of the search. The list `X` of the known members does not occur in
-- the functions of Section 1: it is only used in the proofs.

/-- The open members of `X`: those dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOkA (K K' Pi S : ℕ) : Bool := Nat.ble (2 * K * Pi) (K' * S)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (K K' m0 : ℕ) (O : List ℕ) (S Pi N b m : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ (max m m0) + 1) * K' * S * (N + 1) ^ (O.length + b + 1))
      (2 * 2 ^ (max m m0) * K * Pi * (N - 1) ^ (O.length + b) * (N - 3))

/-- What is known about the set `P` of primes: the balance with exponent `d ≥ m0` and constants `K`, `K'`,
the seven numbers that are not in `P`, the twelve primes that are in `P`, and the rule for the members that
are `2` modulo `3`. -/
structure Ctx (P : Finset ℕ) (d K K' m0 : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ d + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (d + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hK'0 : 0 < K'
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hY0 : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P
  hKN : ∀ k ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367] : List ℕ), k ∈ P
  hS : ∀ p ∈ P, p % 3 = 2 → p ∈ ([5, 11, 23, 29, 47, 71] : List ℕ) ∨ (11777 ≤ p ∧ p % 256 = 1)
  hm : m0 ≤ d

/-- The state: the members of `X` are in `P`, every member of `P` below `N` is in `X`, the members of `P`
outside `X` use at most `b` units of the 3-adic ledger, and `m` plus their 2-adic count is at most `d`. -/
def St (P : Finset ℕ) (d : ℕ) (X : List ℕ) (N b m : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ p ∈ P, p < N → p ∈ X) ∧
    ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 3 ≤ b ∧
    m + ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 2 ≤ d

theorem st_incl {P : Finset ℕ} {d : ℕ} {X : List ℕ} {b m y : ℕ} (h : St P d X y b m) (hy : y ∈ P)
    (hyX : y ∉ X) : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := by
  classical
  obtain ⟨hXP, hXn, hcl, hb, hm⟩ := h
  have hmem : y ∈ P.filter (fun p => p ∉ X) := Finset.mem_filter.mpr ⟨hy, hyX⟩
  have hset : P.filter (fun p => p ∉ y :: X) = (P.filter (fun p => p ∉ X)).erase y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
    tauto
  have hsum3 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 3) hmem
  have hsum2 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 2) hmem
  have hv3 : v3F (y + 1) ≤ (y + 1).factorization 3 := v3F_le (by omega)
  have hv2 : v2F (y + 1) ≤ (y + 1).factorization 2 := v2F_le (by omega)
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, fun p hp hpN => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]
      exact hy
    · exact hXP x h1
  · by_cases hpy : p = y
    · rw [hpy]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl p hp (by omega))
  · rw [hset]
    omega
  · rw [hset]
    omega

theorem st_mono {P : Finset ℕ} {d : ℕ} {X : List ℕ} {N N' b m : ℕ} (h : St P d X N b m)
    (hN : ∀ p ∈ P, N ≤ p → p < N' → p ∈ X) : St P d X N' b m := by
  refine ⟨h.1, h.2.1, fun p hp hpN' => ?_, h.2.2.2⟩
  by_cases hpN : p < N
  · exact h.2.2.1 p hp hpN
  · exact hN p hp (by omega) hpN'

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && X.all (fun x => (x + 1) % c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem opens_cons_keep {X : List ℕ} {y : ℕ} (hy : 2 ≤ y) (hX : ∀ x ∈ X, ¬ y ∣ x + 1) :
    opens (y :: X) = y :: keepO (y + 1) (opens X) := by
  have hall : ((y :: X).all (fun x => (x + 1) % y != 0)) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [bne_iff_ne]
    intro h0
    have hd : y ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1] at hd
      have h2 := (Nat.dvd_add_right (dvd_refl y)).mp hd
      have h3 := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hX x h1 hd
  rw [opens_cons, keepO_eq]
  unfold opensCons
  rw [if_pos hall]
  rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem upF_eq (K K' Pi S : ℕ) : upF K K' Pi S = upOkA K K' Pi S := rfl

theorem lowF_eq (K K' m0 : ℕ) (O : List ℕ) (S Pi N b m : ℕ) :
    lowF K K' m0 (lenF O) S Pi N b m = lowOkA K K' m0 O S Pi N b m := by
  have hmax : Bool.rec (motive := fun _ => ℕ) m m0 (Nat.ble m m0) = max m m0 := by
    cases h : Nat.ble m m0
    · have hn : ¬ m ≤ m0 := fun hle => by
        rw [Nat.ble_eq_true_of_le hle] at h
        exact absurd h Bool.false_ne_true.symm
      show m = max m m0
      rw [Nat.max_def, if_neg hn]
    · show m0 = max m m0
      rw [Nat.max_def, if_pos (Nat.le_of_ble_eq_true h)]
  unfold lowF lowOkA lowG
  rw [hmax, lenF_eq]
  cases Nat.ble 5 N <;> rfl

/-- The list `F` holds every family `3 ^ j * e` up to the cap `cp` with `j ≤ b` and `e` a product of
distinct open members of `X`. -/
def Fcomp (cp : ℕ) (F X : List ℕ) (b : ℕ) : Prop :=
  ∀ j e : ℕ, j ≤ b → (∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X) → (∀ c : ℕ, c.Prime → ¬ c * c ∣ e) →
    3 ^ j * e ≤ cp → 3 ^ j * e ∈ F

theorem fcomp_incl {cp : ℕ} {X F : List ℕ} {b b' y : ℕ} (hF : Fcomp cp F X b) (hb : b' ≤ b)
    (hXp : ∀ x ∈ X, x.Prime) (h3 : ∀ x ∈ X, x ≠ 3) (hO : opens (y :: X) = y :: keepO (y + 1) (opens X))
    (hyp : y.Prime) :
    Fcomp cp (famUpd cp y (closedG (y + 1) (opens X)) (3 ^ (b' + 1)) F) (y :: X) b' := by
  intro j e hj hopen hsq hcap
  rw [hO] at hopen
  have hOp : ∀ c ∈ opens X, c.Prime := fun c hc => hXp c (List.mem_filter.mp hc).1
  have hO3 : ∀ c ∈ opens X, c ≠ 3 := fun c hc => h3 c (List.mem_filter.mp hc).1
  have key : ∀ e0 : ℕ, (∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X)) →
      (∀ c : ℕ, c.Prime → ¬ c * c ∣ e0) → 3 ^ j * e0 ≤ cp →
      3 ^ j * e0 ∈ F ∧ Nat.gcd (3 ^ j * e0) (closedG (y + 1) (opens X)) = 1 ∧
        (3 ^ j * e0) % 3 ^ (b' + 1) ≠ 0 := by
    intro e0 h0 hs0 hc0
    have hk : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ opens X ∧ ¬ c ∣ y + 1 := by
      intro c hc hce
      have hm := h0 c hc hce
      rw [keepO_eq, List.mem_filter, bne_iff_ne] at hm
      exact ⟨hm.1, fun hd => hm.2 (Nat.mod_eq_zero_of_dvd hd)⟩
    refine ⟨hF j e0 (hj.trans hb) (fun c hc hce => (hk c hc hce).1) hs0 hc0, ?_,
      not_pow3_dvd hj fun h3e => hO3 3 (hk 3 Nat.prime_three h3e).1 rfl⟩
    refine Nat.coprime_of_dvd fun c hc hcw hcG => ?_
    obtain ⟨hcO, hcy⟩ := closedG_dvd hc (opens X) hOp hcG
    rcases (Nat.Prime.dvd_mul hc).mp hcw with h | h
    · exact hO3 c hcO ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
    · exact (hk c hc h).2 hcy
  by_cases hye : y ∣ e
  · obtain ⟨e0, rfl⟩ := hye
    have hyne : ¬ y ∣ e0 := fun hd => hsq y hyp (Nat.mul_dvd_mul_left y hd)
    have h0 : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc (hce.mul_left y)) with h | h
      · rw [h] at hce
        exact absurd hce hyne
      · exact h
    have hs0 : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e0 := fun c hc hcc => hsq c hc (hcc.mul_left y)
    have hle : 3 ^ j * e0 ≤ 3 ^ j * (y * e0) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hyp.pos)
    obtain ⟨hmem, hg, hm⟩ := key e0 h0 hs0 (hle.trans hcap)
    have e' : 3 ^ j * (y * e0) = y * (3 ^ j * e0) := by ring
    rw [e'] at hcap ⊢
    exact (famUpd_mem F hmem hg hm).2 hcap
  · have h0 : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc hce) with h | h
      · rw [h] at hce
        exact absurd hce hye
      · exact h
    obtain ⟨hmem, hg, hm⟩ := key e h0 hsq hcap
    exact (famUpd_mem F hmem hg hm).1

-- Section 4. The window lemma: a member of `P` in the window `[N, 2 * N - 1)` outside `X` is a live
-- candidate.

theorem cand_mem {d K K' m0 cp : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X F : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hF : Fcomp cp F X b) (hNcap : N ≤ cp) {p : ℕ} (hp : p ∈ P)
    (hpN : N ≤ p) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ liveC N F := by
  obtain ⟨hXP, hXn, hcl, hb, -⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, e, he, hje⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : e ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hje]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ e → c ≠ 2 ∧ c ≠ 3 := fun c _ hce =>
    ⟨fun h2 => hu (by rw [hje]; exact (h2 ▸ hce).mul_left _), fun hz => he (hz ▸ hce)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X := fun c hc hce => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hce
    have hcp : c ∣ p + 1 := hce.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e := fun c hc hcc => by
    obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
    exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd)
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * e, by rw [hiu, hje]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * e := Nat.pos_of_ne_zero (by rw [← hje]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * e) := by rw [hiu, hje]
  have hwN : 3 ^ j * e ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * e) ≤ 2 ^ i * (3 ^ j * e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hjb : j ≤ b := by
    have h1 : j ≤ (p + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hjdvd
    have h2 : (p + 1).factorization 3 ≤ ∑ q ∈ P.filter (fun q => q ∉ X), (q + 1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hp, hpX⟩)
    omega
  have hwF : 3 ^ j * e ∈ F := hF j e hjb hopen hsq (hwN.trans hNcap)
  have ht : tOf N (3 ^ j * e) = p + 1 := tOf_eq hw0 hwN hpw (by omega) hpN'
  have hdead : deadF p = false := not_deadF hpp (fun hm => C.hY0 p hm hp) (C.hS p hp)
  have hres := liveC_mem F hwF hwN (by rw [ht]; omega) (by rw [ht]; exact hpN')
    (by rw [ht, Nat.add_sub_cancel]; exact hdead)
  rw [ht, Nat.add_sub_cancel] at hres
  exact hres

-- Section 5. The three contradictions.

theorem kn_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : knF N X.prod = true) : False := by
  obtain ⟨k, hk, hlt, hnd⟩ := knF_true hchk
  exact hnd (List.dvd_prod (h.2.2.1 k (C.hKN k hk) hlt))

theorem up_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : upOkA K K' X.prod (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -, -⟩ := h
  simp only [upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (d + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ d + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (d + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ d * ((∏ p ∈ P \ X.toFinset, p) * (2 * K * X.prod)) := by ring
      _ ≤ 2 ^ d * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (K' * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ d + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (K' * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos C.hK'0 hSpos))
      _ = (2 ^ d + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) :
    (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ d + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (d + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {K K' mm S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi) (hK : 0 < K)
    (h : (2 ^ mm + 1) * K' * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ mm * K * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have h2 : (0 : ℚ) < (2 : ℚ) ^ mm := by positivity
  have e : (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3))) =
      (((2 : ℚ) ^ mm + 1) * K' * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ mm * (K : ℚ) * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ)) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, pow_succ]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : lowOkA K K' m0 (opens X) (succProd X) X.prod N b m = true) : False := by
  obtain ⟨hXP, hXn, hcl, hb, hm2⟩ := h
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with 3 | q + 1: at most b of them, by the ledger
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ b := by
    have hsub : (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1) ⊆ P.filter (fun p => p ∉ X) :=
      fun q hq => hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card
        = ∑ _q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 :=
          Finset.sum_le_sum fun q hq => Nat.one_le_of_lt
            (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ P.filter (fun p => p ∉ X), (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ b := hb
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    exact mul_le_mul hprodA
      (mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _))
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq (K := K) (K' := K') (mm := max m m0) (E := (opens X).length + b) hN5 hPipos C.hK0 hnum
  have hmd : max m m0 ≤ d := max_le (by omega) C.hm
  have hm16 : (1 : ℚ) / 2 ^ d ≤ 1 / 2 ^ (max m m0) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hmd)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hchain : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) :=
      mul_le_mul_of_nonneg_right (by linarith) hKq0
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search is sound.

/-- The state `(O, F, S, Pi, lo, hi, b, l)` of the search, with the cap `cp`, describes the list `X` of the
known members. -/
def Link (cp : ℕ) (P : Finset ℕ) (X O F : List ℕ) (S Pi lo hi b : ℕ) (l : List ℕ) : Prop :=
  O = opens X ∧ S = succProd X ∧ Pi = X.prod ∧ (∀ x ∈ X, x < lo) ∧ Fcomp cp F X b ∧
    (∀ p ∈ P, lo ≤ p → p < hi → p ∉ X → p ∈ l) ∧ (∀ v ∈ l, lo ≤ v ∧ v < hi) ∧ 1 ≤ lo ∧ lo ≤ hi

/-- The same without the families: what a listed state says about `X`. -/
def Link0 (P : Finset ℕ) (X O : List ℕ) (S Pi lo hi : ℕ) (l : List ℕ) : Prop :=
  O = opens X ∧ S = succProd X ∧ Pi = X.prod ∧ (∀ x ∈ X, x < lo) ∧
    (∀ p ∈ P, lo ≤ p → p < hi → p ∉ X → p ∈ l) ∧ (∀ v ∈ l, lo ≤ v ∧ v < hi) ∧ 1 ≤ lo ∧ lo ≤ hi

/-- The listed state `s = (lo, hi, b, m, S, Pi, O, l)` cannot occur. -/
def Dead (P : Finset ℕ) (d : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) : Prop :=
  ∀ X : List ℕ, Link0 P X s.2.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.1 s.2.1 s.2.2.2.2.2.2.2 →
    St P d X s.1 s.2.2.1 s.2.2.2.1 → False

theorem sound {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) (cp : ℕ)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s) :
    ∀ (f : ℕ) (X O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ),
      Link cp P X O F S Pi lo hi b l → searchF K K' m0 cp Ch f O F S Pi lo hi b m l = true →
      St P d X lo b m → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => absurd h Bool.false_ne_true
  | f + 1, X, O, F, S, Pi, lo, hi, b, m, l, hL, h, hs => by
    rw [searchF_succ] at h
    obtain ⟨hO, hS, hPi, hXlo, hF, hI, hII, hlo1, hlohi⟩ := hL
    rcases rec_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact hCh _ (inChF_mem Ch hc) X ⟨hO, hS, hPi, hXlo, hI, hII, hlo1, hlohi⟩ hs
    subst hO hS hPi
    rcases rec_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact kn_kill C hs hc
    rcases rec_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact up_kill C hs (by rw [← upF_eq]; exact hc)
    rcases rec_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact low_kill C hs (by rw [← lowF_eq]; exact hc)
    unfold stepB at h
    obtain ⟨hcap, h⟩ := rec_ff h
    have hhi : hi ≤ cp := Nat.le_of_ble_eq_true hcap
    cases hmin : minF l with
    | none =>
      rw [hmin] at h
      have hl : l = [] := minF_none l hmin
      have hs' : St P d X hi b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have hpl := hI p hp h1 h2 hpX
        rw [hl] at hpl
        exact absurd hpl List.not_mem_nil
      refine sound C cp Ch hCh f X (opens X) F (succProd X) X.prod hi (Nat.sub (Nat.mul 2 hi) 1) b m
        (liveC hi F)
        ⟨rfl, rfl, rfl, fun x hx => lt_of_lt_of_le (hXlo x hx) hlohi, hF, fun p hp h1 h2 hpX => ?_,
          fun v hv => ?_, by omega, ?_⟩ h hs'
      · have h2' : p < 2 * hi - 1 := h2
        exact cand_mem C hs' hF hhi hp h1 (by omega) hpX
      · have hv' := liveC_sub F hv
        refine ⟨hv'.1, ?_⟩
        show v < 2 * hi - 1
        omega
      · show hi ≤ 2 * hi - 1
        omega
    | some y =>
      rw [hmin] at h
      have h' : splitB cp (searchF K K' m0 cp Ch f) (opens X) F (succProd X) X.prod hi b m l y (Nat.succ y) =
          true := h
      unfold splitB at h'
      obtain ⟨hin, hout⟩ := rec_ff h'
      obtain ⟨hyl, hymin⟩ := minF_some l y hmin
      obtain ⟨hloy, hyhi⟩ := hII y hyl
      have hyX : y ∉ X := fun hm => by
        have := hXlo y hm
        omega
      have hsy : St P d X y b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have := hymin p (hI p hp h1 (by omega) hpX)
        omega
      by_cases hy : y ∈ P
      · have hyp := (C.hP y hy).1
        have hy2 := (C.hP y hy).2
        have hXp : ∀ x ∈ X, x.Prime := fun x hx => (C.hP x (hs.1 x hx)).1
        have hX3 : ∀ x ∈ X, x ≠ 3 := fun x hx e => C.hY0 3 (by decide) (e ▸ hs.1 x hx)
        have hOc : opens (y :: X) = y :: keepO (y + 1) (opens X) :=
          opens_cons_keep hyp.two_le (fun x hx hd => by
            have hxlt := hXlo x hx
            have hxp := C.hP x (hs.1 x hx)
            have hle := Nat.le_of_dvd (Nat.succ_pos x) hd
            rcases hxp.1.eq_two_or_odd with h2 | h2
            · exact hxp.2 h2
            · rcases hyp.eq_two_or_odd with h3 | h3
              · exact hy2 h3
              · omega)
        have hs2 : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := st_incl hsy hy hyX
        have hF2 : Fcomp cp (famUpd cp y (closedG (y + 1) (opens X)) (3 ^ (b - v3F (y + 1) + 1)) F) (y :: X)
            (b - v3F (y + 1)) := fcomp_incl hF (Nat.sub_le b (v3F (y + 1))) hXp hX3 hOc hyp
        unfold inB2 inB3 at hin
        refine sound C cp Ch hCh f (y :: X) (y :: keepO (Nat.succ y) (opens X))
          (famUpd cp y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y))))) F)
          (Nat.mul (Nat.succ y) (succProd X)) (Nat.mul y X.prod) (Nat.succ y) (Nat.succ (Nat.mul 2 y))
          (Nat.sub b (v3F (Nat.succ y))) (Nat.add m (v2F (Nat.succ y)))
          (liveC (Nat.succ y)
            (famUpd cp y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y)))))
              F))
          ⟨hOc.symm, ?_, ?_, fun x hx => ?_, hF2, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hin hs2
        · unfold succProd
          rw [List.map_cons, List.prod_cons]
          rfl
        · rw [List.prod_cons]
          rfl
        · show x < y + 1
          rcases List.mem_cons.mp hx with h1 | h1
          · omega
          · have := hXlo x h1
            omega
        · have h1' : y + 1 ≤ p := h1
          have h2' : p < 2 * y + 1 := h2
          exact cand_mem C hs2 hF2 (by omega) hp h1' (by omega) hpX
        · have hv' := liveC_sub _ hv
          refine ⟨hv'.1, ?_⟩
          show v < 2 * y + 1
          have h3 : v + 1 < 2 * (y + 1) := hv'.2
          omega
        · show y + 1 ≤ 2 * y + 1
          omega
      · have hs3 : St P d X (y + 1) b m := st_mono hsy fun p hp h1 h2 => by
          have e : p = y := by omega
          rw [e] at hp
          exact absurd hp hy
        refine sound C cp Ch hCh f X (opens X) F (succProd X) X.prod (Nat.succ y) hi b m (remF y l)
          ⟨rfl, rfl, rfl, fun x hx => ?_, hF, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hout hs3
        · show x < y + 1
          have := hXlo x hx
          omega
        · have h1' : y + 1 ≤ p := h1
          exact mem_remF l (hI p hp (by omega) h2 hpX) (by omega)
        · obtain ⟨hvl, hvy⟩ := remF_sub l hv
          have h3 := hymin v hvl
          have h4 := (hII v hvl).2
          refine ⟨?_, h4⟩
          show y + 1 ≤ v
          omega
        · show y + 1 ≤ hi
          omega

/-- A chunk whose evaluation succeeds is dead, when the listed roots of its sub-chunks are dead. -/
theorem dead_of_run {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) (cp : ℕ)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s)
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) (h : runF cp Ch s = true) : Dead P d s := by
  intro X hL hs
  obtain ⟨hO, hS, hPi, hXlo, hI, hII, hlo1, hlohi⟩ := hL
  have hF : Fcomp cp (famAll cp s.2.2.1 s.2.2.2.2.2.2.1) X s.2.2.1 := by
    intro j e hj hopen hsq hcap
    refine fcomp_all cp s.2.2.1 s.2.2.2.2.2.2.1 j e hj (fun c hc => ?_) (fun c hc hce => ?_) hsq hcap
    · rw [hO] at hc
      have hcX := (List.mem_filter.mp hc).1
      exact ⟨(C.hP c (hs.1 c hcX)).1, fun e3 => C.hY0 3 (by decide) (e3 ▸ hs.1 c hcX)⟩
    · rw [hO]
      exact hopen c hc hce
  exact sound C cp Ch hCh 400 X s.2.2.2.2.2.2.1 (famAll cp s.2.2.1 s.2.2.2.2.2.2.1) s.2.2.2.2.1 s.2.2.2.2.2.1
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.2.2 ⟨hO, hS, hPi, hXlo, hF, hI, hII, hlo1, hlohi⟩ h hs

-- Section 7. The evaluation. The tree of the search is cut into chunks (a chunk comes after its
-- sub-chunks); the chunks are evaluated one after the other inside one theorem.

/-- The root of chunk 0. -/
noncomputable def c0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (488, 975, 1, 54, 47374757714572667969863680, 29605396879470825999084895, [487, 463, 367, 283, 127, 47, 43], [733, 751])

/-- The root of chunk 1. -/
noncomputable def c1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (44728352, 89456703, 1, 89, 14520296425650667288960658061468408535422009245517742080, 9064949761953126033243290652320286540567072026182507555, [44728351, 131071, 6007, 733, 463, 283, 61], [67108351, 49209343, 54399391])

/-- The root of chunk 2. -/
noncomputable def c2 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (44728352, 44728353, 1, 84, 324632940324979272407815473761886164181099479040, 202666755185164908790026501364208274536368935805, [1397761, 131071, 6007, 733, 463, 283, 61], [])

/-- The root of chunk 3. -/
noncomputable def c3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1397762, 2795523, 1, 84, 324632940324979272407815473761886164181099479040, 202666755185164908790026501364208274536368935805, [1397761, 131071, 6007, 733, 463, 283, 61], [2795521, 2209663])

/-- The root of chunk 4. -/
noncomputable def c4 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (12458792, 24917583, 1, 108, 43532112498716582154128469285896531564067172470534164352860160, 27176884111585902417038217757114375412626599582334050702448555, [12458791, 7995391, 1881631, 131071, 6007, 733], [15990781, 15053047])

/-- The root of chunk 5. -/
noncomputable def c5 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15990782, 31981563, 1, 106, 55873195488491351730710228756083825044764948988049021584015360, 34881362251822807545148546820018665468832135372990467022502505, [15990781, 1881631, 131071, 6007, 5503, 733, 283], [26552191])

/-- The root of chunk 6. -/
noncomputable def c6 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15990782, 15990783, 1, 105, 3494087749335295280162673017247300666394235690790420480, 2181342002734125840704625172467727840737243251157680605, [7995391, 1881631, 131071, 6007, 5503, 733, 283], [])

/-- The root of chunk 7. -/
noncomputable def c7 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (12458792, 15990783, 1, 105, 3494087749335295280162673017247300666394235690790420480, 2181342002734125840704625172467727840737243251157680605, [7995391, 1881631, 131071, 6007, 5503, 733, 283], [15990781, 15053047])

/-- The root of chunk 8. -/
noncomputable def c8 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (11725664, 15053049, 1, 88, 437012687975185616935689084068335944803486269440, 272824931605486941252107016713470028012043845155, [1881631, 131071, 6007, 5503, 733, 283, 61], [15053047, 12458791])

/-- The root of chunk 9. -/
noncomputable def c9 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6799922, 13599843, 1, 90, 22521325180113413170238001226631790559254176820048807969423360, 14059953545329124470529418058016096331409584925885667853821755, [6799921, 4194271, 5503, 733, 463, 127, 61], [13599841, 7995391, 7173721])

/-- The root of chunk 10. -/
noncomputable def c10 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6799922, 8388543, 1, 89, 3311997575871225165558958062553039661227610672600186880, 2067664248647759947583128989000915794670200569372154155, [4194271, 3399961, 5503, 733, 463, 127, 61], [7995391, 7173721])

/-- The root of chunk 11. -/
noncomputable def c11 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 84, 789647780561495574335416983579758218166969303040, 492973450844678359501121646407901586394918346805, [3399961, 131071, 5503, 733, 463, 127, 61], [6799921, 4194271, 3615103])

/-- The root of chunk 12. -/
noncomputable def c12 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4600448, 9200895, 1, 95, 4481424387661281529159848698590162538115202188595691520, 2797732029778824318155109134505453463978892757524694685, [4600447, 4194271, 6007, 5503, 733, 463, 61], [8806261, 7995391])

/-- The root of chunk 13. -/
noncomputable def c13 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4600448, 8388543, 1, 88, 974127821390717062590393087497166045158037258240, 608143519483829357920025844120246024783872688355, [4194271, 6007, 5503, 733, 463, 283, 127, 61], [7995391, 7173721])

/-- The root of chunk 14. -/
noncomputable def c14 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 4194273, 1, 83, 232251942980979073982420092806848493649920, 144993854589708046504392740507288638427005, [131071, 6007, 5503, 733, 463, 283, 127, 61], [4194271, 3615103])

/-- The root of chunk 15. -/
noncomputable def c15 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1397762, 2097137, 1, 83, 232251942980979073982420092806848493649920, 144993854589708046504392740507288638427005, [131071, 6007, 5503, 733, 463, 283, 127, 61], [1881631])

/-- The root of chunk 16. -/
noncomputable def c16 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 99, 121656844618834715094246612190081949875685125552865280, 75949794182240726328108126201407577880476393688496965, [579583, 524287, 225943, 6007, 5503, 733, 127], [1048573, 744727])

/-- The root of chunk 17. -/
noncomputable def c17 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 88, 209903732019577343567535701796602304196950097920, 131042135780795375861797406413589732411883015355, [524287, 225943, 6007, 5503, 733, 283, 127], [1048573, 744727])

/-- The root of chunk 18. -/
noncomputable def c18 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 88, 332309796048272554719230387509523734290203934720, 207460134171883387986760013217317146594175478955, [524287, 357703, 6007, 5503, 463, 283, 127], [1048573, 579583])

/-- The root of chunk 19. -/
noncomputable def c19 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 109, 269063950085716518912545423072665046809290644851261440, 167975762031139250138952035921588994349153278333351805, [579583, 524287, 499711, 6007, 5503, 733, 463, 127], [1048573, 678757, 744727])

/-- The root of chunk 20. -/
noncomputable def c20 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 98, 464236331723644060071612437666783497835155292160, 289821754660056023276997489439112248546201800835, [524287, 499711, 6007, 5503, 733, 463, 283, 127], [1048573, 678757, 744727])

/-- The root of chunk 21. -/
noncomputable def c21 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 96, 538438040482751102460107868277457909374380933120, 336145816344125404761856424856745187416633370755, [579583, 524287, 6007, 5503, 733, 463, 127, 61], [1048573, 678757, 744727])

/-- The root of chunk 22. -/
noncomputable def c22 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 85, 929007771923916295929680371227393974599680, 579978737030115453285994283574130344431485, [524287, 6007, 5503, 733, 463, 283, 127, 61], [1048573, 678757, 744727])

/-- The root of chunk 23. -/
noncomputable def c23 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6008, 12015, 1, 66, 1771941703651268569812165014700687360, 1106223761089089474440514991930241155, [6007, 5503, 733, 463, 283, 127, 61], [8191])

/-- The root of chunk 24. -/
noncomputable def c24 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 125, 6300748386101005478818090564436941803605248566831045135417999360, 3933526307047401178325886983131229278940016650968090876130044285, [4636663, 524287, 59263, 31231, 8191, 5503, 751, 733, 127], [6152191])

/-- The root of chunk 25. -/
noncomputable def c25 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 30105603, 1, 136, 125844355554125016639325192960594404502337206951386170247908377661276160, 78564012756294251630616388029754655962846508158397764070489252597228245, [15052801, 6152191, 579583, 524287, 31231, 8191, 5503, 733], [30105601, 16777183])

/-- The root of chunk 26. -/
noncomputable def c26 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2147483648, 4294967295, 1, 174, 14824672987975498138882399753013923245041079977900540684008877667157939395532936634695680, 9254970366791050645481027093567912146915713811775731241742944500963780415948655674214115, [2147483647, 49217527, 16777183, 579583, 59263, 31231, 8191, 5503, 733, 127], [2885156863, 3398674711, 4261412863])

/-- The root of chunk 27. -/
noncomputable def c27 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2147483648, 3149921729, 1, 143, 6903276307496939850450679544831590375416483719786880856384000585953676791644160, 4309681417001752211937112410322308799828413227388702551429926907827010063350045, [49217527, 16777183, 579583, 59263, 31231, 8191, 5503, 733, 127], [2885156863])

/-- The root of chunk 28. -/
noncomputable def c28 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 24608765, 1, 135, 8360194703559178991348268113843150564415662077491364747102126080, 5219228817035065542327729439175782365212063067757141283571692245, [6152191, 579583, 524287, 59263, 31231, 8191, 5503, 733, 127], [16777183])

/-- The root of chunk 29. -/
noncomputable def c29 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 4636665, 1, 122, 1358896910817994463005749513968866798112877829152823050240, 848352857873734014813215233268242544032209511661315665195, [579583, 524287, 59263, 31231, 8191, 5503, 751, 733, 127], [])

/-- The root of chunk 30. -/
noncomputable def c30 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 119, 5154582513709064465381676411645453247453047872442844882214584320, 3217982218142911536778051371583577784851851555468074964513961215, [2096893, 524287, 59263, 31231, 5503, 751, 733, 283, 127], [])

/-- The root of chunk 31. -/
noncomputable def c31 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 2096895, 1, 118, 2458198894989000142773872409213557407982019058876054241280, 1534643025725638617124503430353183393168774732648768899755, [1048447, 524287, 59263, 31231, 5503, 751, 733, 283, 127], [])

/-- The root of chunk 32. -/
noncomputable def c32 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048448, 2096895, 1, 118, 2458198894989000142773872409213557407982019058876054241280, 1534643025725638617124503430353183393168774732648768899755, [1048447, 524287, 59263, 31231, 5503, 751, 733, 283, 127], [2096893, 1048573, 1397761])

/-- The root of chunk 33. -/
noncomputable def c33 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048448, 1048575, 1, 111, 2344607357722080773461223073737140428501956280975360, 1463729712351352635969680327525552930352010862398165, [524287, 59263, 31231, 8191, 5503, 751, 733, 283, 127], [1048573])

/-- The root of chunk 34. -/
noncomputable def c34 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1159167, 1, 103, 2591890164981831480037211444795354458070521982484480, 1618107749903648220942375518119355513358541241078485, [579583, 59263, 31231, 8191, 5503, 751, 733, 127], [1048447])

/-- The root of chunk 35. -/
noncomputable def c35 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (59264, 118527, 1, 92, 4471983638233338877603956363176613671306526720, 2791848190688215874072178649338154351246570795, [59263, 31231, 8191, 5503, 751, 733, 283, 127], [71881])

/-- The root of chunk 36. -/
noncomputable def c36 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (26552192, 33554169, 1, 133, 570061198094671873769908066206846568021040156912448033209183120772783144960, 355886402895068082166857309778865022732322752771514614182896409878752677665, [4194271, 524287, 524221, 190753, 31231, 5503, 733, 463, 283], [33554167])

/-- The root of chunk 37. -/
noncomputable def c37 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 109, 259235797488891547418916019343391304698858044261582993998479360, 161839980942606611609559868732345568227119479197762105494630145, [524221, 190753, 131071, 31231, 5503, 733, 463, 283], [524287, 678757, 579583])

/-- The root of chunk 38. -/
noncomputable def c38 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 108, 494515295979359026173865307719613645934085262086640762880, 308724719045224459931135663646335358993858466558497476245, [262111, 190753, 131071, 31231, 5503, 733, 463, 283], [])

/-- The root of chunk 39. -/
noncomputable def c39 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 134, 389129442574513765741800813492886364596009199227874317836242009456640, 242932268697428656577337001207988139971938970218486650305036760118615, [678757, 579583, 524287, 190753, 131071, 31231, 8191, 5503], [1357513, 1048573, 1048447])

/-- The root of chunk 40. -/
noncomputable def c40 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1159167, 1, 133, 573296289066963138175610178433088618618136654342010433521582080, 357907570304878854401998065888069132210701282223957396100573195, [579583, 524287, 190753, 131071, 31231, 8191, 5503, 733, 463], [1048573, 1048447])

/-- The root of chunk 41. -/
noncomputable def c41 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1357514, 2715027, 1, 141, 398993653414424216095387349832876175429036135902901317277840262982252571269880495472640, 249089923330413942696426741009768574786041732935019087158748793831950210067118612721145, [1357513, 1048573, 579583, 524221, 131071, 31231, 5503, 751, 127], [1397761])

/-- The root of chunk 42. -/
noncomputable def c42 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1357514, 2097147, 1, 140, 293914945565514768978726812270721462488811265226657933014201152240236617279733760, 183489899050995417868135878632299340622183163575611494813492610260049229780575665, [1048573, 678757, 579583, 524221, 131071, 31231, 5503, 751, 127], [1397761])

/-- The root of chunk 43. -/
noncomputable def c43 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 145, 6893958615941850217670799879519263982243351317086039669268417325418125844415587211946740729574850560, 4303865570002377264071731855215490642617379533383945069663042709247910510937680460101146073908911595, [4636663, 2795521, 1357513, 524287, 524221, 131071, 31231, 751], [5591041, 6152191])

/-- The root of chunk 44. -/
noncomputable def c44 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 5591043, 1, 142, 1486835926852118294030104376663753073814136913325192351498494893185731345729513118040630231040, 928224796583745090827548142967364814440337702650364080732855225675860098294329447730220219565, [2795521, 1357513, 579583, 524287, 524221, 131071, 31231, 751], [5591041])

/-- The root of chunk 45. -/
noncomputable def c45 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2795522, 5591043, 1, 142, 1486835926852118294030104376663753073814136913325192351498494893185731345729513118040630231040, 928224796583745090827548142967364814440337702650364080732855225675860098294329447730220219565, [2795521, 1357513, 579583, 524287, 524221, 131071, 31231, 751], [5591041, 4636663, 4194271])

/-- The root of chunk 46. -/
noncomputable def c46 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2795522, 2795523, 1, 141, 531863432608335149582118966212304204300354965307084813318762969200647086923126742712320, 332040001339194050349665820062651940171559327456443389526623203930809354783716326126765, [1397761, 1357513, 579583, 524287, 524221, 131071, 31231, 751], [])

/-- The root of chunk 47. -/
noncomputable def c47 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 139, 280299669422963728815254633693684434755020880955142825412609078844446474240, 174990104695615296091102744999441470095246743503419880936751766696309393605, [678757, 579583, 524287, 524221, 131071, 31231, 5503, 751, 127], [1357513, 1048573])

/-- The root of chunk 48. -/
noncomputable def c48 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 139, 433018757149845407315607053280729600960594593694155992289153353979233566720, 270332238269359163689119786068209006495967133415362927842353906125534218845, [1048573, 579583, 524221, 131071, 31231, 5503, 751, 733, 463, 127], [1397761, 1881631])

/-- The root of chunk 49. -/
noncomputable def c49 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 1159167, 1, 138, 412959654873995929057564896021386760458102712535458625036624362209280, 257809650133428157781212930399894910984706962143182141674784594039265, [579583, 524287, 524221, 131071, 31231, 5503, 751, 733, 463, 127], [])

/-- The root of chunk 50. -/
noncomputable def c50 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1159167, 1, 138, 412959654873995929057564896021386760458102712535458625036624362209280, 257809650133428157781212930399894910984706962143182141674784594039265, [579583, 524287, 524221, 131071, 31231, 5503, 751, 733, 463, 127], [1048573, 744727])

/-- The root of chunk 51. -/
noncomputable def c51 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 128, 483622165937920523712274033951393473172173284554340398307422356111360, 301924150114160173937301033673246920795204040669619158837908921925435, [678757, 524287, 524221, 131071, 31231, 5503, 751, 283, 127], [1357513, 1048573])

/-- The root of chunk 52. -/
noncomputable def c52 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1048575, 1, 127, 712510446930895140406851976627006198338985742421216985004113920, 444819206452618792789320822729263817235334649468983979300263455, [524287, 524221, 131071, 31231, 5503, 751, 733, 463, 283, 127], [1048573, 744727])

/-- The root of chunk 53. -/
noncomputable def c53 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 139, 560668849391125837867786571854522439899148195281117414023450279156991918080, 350023938474413306350062051372034582022053987870786356924832485268711535365, [1048573, 678757, 579583, 262111, 131071, 31231, 5503, 751, 127], [1357513, 1397761])

/-- The root of chunk 54. -/
noncomputable def c54 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 1357515, 1, 138, 534696501526001825210034362719772223895641314090486140247088216145920, 333809795287894411118789108027800240919853923256450773503449435822505, [678757, 579583, 524287, 262111, 131071, 31231, 5503, 751, 127], [1357513])

/-- The root of chunk 55. -/
noncomputable def c55 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1489455, 1, 140, 586664844006930728308201849377201489717031938570123022128554673438720, 366253559691270574166104299556718516375551269018230110627077714103555, [744727, 579583, 524287, 262111, 131071, 31231, 5503, 751, 463], [1048573])

/-- The root of chunk 56. -/
noncomputable def c56 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1159167, 1, 137, 787757199953447068336630084241765436128401159309335787198218240, 491795731444234698307036403348768765434248078850679659294046965, [579583, 524287, 262111, 131071, 31231, 5503, 751, 733, 463, 127], [1048573])

/-- The root of chunk 57. -/
noncomputable def c57 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 126, 1359176926818972001188145435763867594910144447240323727360, 848533741404138317216061208401158704506943921493003865355, [524287, 262111, 131071, 31231, 5503, 751, 733, 463, 283, 127], [1048573, 678757, 579583, 744727])

/-- The root of chunk 58. -/
noncomputable def c58 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048445, 1, 107, 2592424253118461611152926322486624898739136595230720, 1618452758516114870702613660840643968869996626834165, [262111, 131071, 31231, 5503, 751, 733, 463, 283, 127], [678757, 579583, 744727])

/-- The root of chunk 59. -/
noncomputable def c59 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 107, 2592424253118461611152926322486624898739136595230720, 1618452758516114870702613660840643968869996626834165, [262111, 131071, 31231, 5503, 751, 733, 463, 283, 127], [524221])

/-- The root of chunk 60. -/
noncomputable def c60 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 133, 2039954300169400199952823078377839335458282391078951517851484160, 1273543633376296344368565638328037514334972295159114930328942455, [678757, 579583, 524287, 131071, 31231, 8191, 5503, 751, 127], [1357513, 1048573, 1048447])

/-- The root of chunk 61. -/
noncomputable def c61 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1159167, 1, 132, 3005422109454916479736258104328552054573621807888749035520, 1876288028523162699417561274989484475791737389314754662315, [579583, 524287, 131071, 31231, 8191, 5503, 751, 733, 463, 127], [1048573, 1048447, 744727])

/-- The root of chunk 62. -/
noncomputable def c62 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 122, 3519687051694664103827612698725015417020280737699714826240, 2197344700200482664896254097045699260218074538347596341385, [678757, 524287, 131071, 31231, 8191, 5503, 751, 283, 127], [1357513, 1048573, 1048447])

/-- The root of chunk 63. -/
noncomputable def c63 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1048575, 1, 121, 5185481499584040414739292500014755504937371990753280, 3237306871532054424331909795472752782244712818206805, [524287, 131071, 31231, 8191, 5503, 751, 733, 463, 283, 127], [1048573, 1048447, 744727])

/-- The root of chunk 64. -/
noncomputable def c64 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 102, 9890521048706131772497735023526679048418754560, 6174684612687429641268827560997607764916377515, [131071, 31231, 8191, 5503, 751, 733, 463, 283, 127], [])

/-- The root of chunk 65. -/
noncomputable def c65 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 102, 9890521048706131772497735023526679048418754560, 6174684612687429641268827560997607764916377515, [131071, 31231, 8191, 5503, 751, 733, 463, 283, 127], [262111, 190753])

/-- The root of chunk 66. -/
noncomputable def c66 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 90, 19778627419421856774543200092213629903710453760, 12347908831977438721781428850322679836653391115, [262111, 31231, 5503, 751, 733, 463, 283, 127], [524221])

/-- The root of chunk 67. -/
noncomputable def c67 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 499697, 1, 85, 75458687200211576633436088741506035220480, 47109464432921314716976505565667521914965, [31231, 8191, 5503, 751, 733, 463, 283, 127], [])

/-- The root of chunk 68. -/
noncomputable def c68 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 249849, 1, 85, 75458687200211576633436088741506035220480, 47109464432921314716976505565667521914965, [31231, 8191, 5503, 751, 733, 463, 283, 127], [190753])

/-- The root of chunk 69. -/
noncomputable def c69 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (59264, 62463, 1, 85, 75458687200211576633436088741506035220480, 47109464432921314716976505565667521914965, [31231, 8191, 5503, 751, 733, 463, 283, 127], [])

/-- The root of chunk 70. -/
noncomputable def c70 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 101, 1349057585871690975265269891348401705635066769571840, 842222098323846452620800319202425402316721582208195, [131071, 71881, 59263, 8191, 5503, 751, 733, 61], [262111])

/-- The root of chunk 71. -/
noncomputable def c71 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 143763, 1, 84, 10292492567990806390878829127108777661400350720, 6425693695202191580294651900133709228713610045, [71881, 59263, 8191, 5503, 751, 733, 61], [])

/-- The root of chunk 72. -/
noncomputable def c72 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 84, 10292492567990806390878829127108777661400350720, 6425693695202191580294651900133709228713610045, [71881, 59263, 8191, 5503, 751, 733, 61], [131071, 91621])

/-- The root of chunk 73. -/
noncomputable def c73 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 107, 236271996530229894596374245976358610384982823805340405947432960, 147505159477187314036030441397237946658312934178458825278715845, [524221, 131071, 91621, 59263, 5503, 733, 283, 127], [524287, 732967, 579583, 744727])

/-- The root of chunk 74. -/
noncomputable def c74 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 106, 450709807162289821099408735185395901707640701468729671680, 281379722439939098273496180803969979566467070526474187945, [262111, 131071, 91621, 59263, 5503, 733, 283, 127], [])

/-- The root of chunk 75. -/
noncomputable def c75 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 101, 1719531372704377598505252469117766075981415202160640, 1073513597063607014865824710920068137416846567013495, [131071, 91621, 59263, 8191, 5503, 733, 283, 127], [262111])

/-- The root of chunk 76. -/
noncomputable def c76 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 183243, 1, 84, 13118983251223583972970981362287644012309381120, 8190321253851782735050657360667639198730814345, [91621, 59263, 8191, 5503, 733, 283, 127], [])

/-- The root of chunk 77. -/
noncomputable def c77 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 999423, 1, 118, 2458198894989000142773872409213557407982019058876054241280, 1534675920151323460094815053380039974014023272828881401995, [499711, 262111, 131071, 59263, 5503, 751, 733, 283, 127], [524287, 524221, 579583, 744727])

/-- The root of chunk 78. -/
noncomputable def c78 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 524223, 1, 105, 4919231267187900516245101997177489049656640342589440, 3071126951680718375410617443642505316100752780765045, [262111, 131071, 59263, 5503, 751, 733, 283, 127, 61], [524221])

/-- The root of chunk 79. -/
noncomputable def c79 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 105, 4919231267187900516245101997177489049656640342589440, 3071126951680718375410617443642505316100752780765045, [262111, 131071, 59263, 5503, 751, 733, 283, 127, 61], [524221, 499711, 357703])

/-- The root of chunk 80. -/
noncomputable def c80 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 100, 18767669039143192666665784081528083604171653120, 11716894566350585726698297452768122345497719595, [131071, 59263, 8191, 5503, 751, 733, 283, 127, 61], [])

/-- The root of chunk 81. -/
noncomputable def c81 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 381507, 1, 84, 27313292998449101058480567754270996550217891840, 17052077036225200686077624600467514871868884085, [190753, 59263, 8191, 5503, 733, 283, 61], [262111, 357703])

/-- The root of chunk 82. -/
noncomputable def c82 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 237053, 1, 83, 143185951531549016316725037243103665192960, 89393493345977262145694298912559775583445, [59263, 8191, 5503, 751, 733, 283, 127, 61], [])

/-- The root of chunk 83. -/
noncomputable def c83 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 118527, 1, 83, 143185951531549016316725037243103665192960, 89393493345977262145694298912559775583445, [59263, 8191, 5503, 751, 733, 283, 127, 61], [91621])

/-- The root of chunk 84. -/
noncomputable def c84 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (91622, 183243, 1, 78, 15912168501357546961816618559057107635205570560, 9934166040330729034611415246311367518417388015, [91621, 71881, 8191, 5503, 733, 463], [131071])

/-- The root of chunk 85. -/
noncomputable def c85 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (91622, 143763, 1, 77, 173671918331378347578273979601592495636480, 108426736668784765879126130977738373499715, [71881, 8191, 5503, 751, 733, 463, 61], [131071])

/-- The root of chunk 86. -/
noncomputable def c86 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (91622, 183243, 1, 77, 221365133153745679889494150956527470510080, 138202947097713290502516871583747687405815, [91621, 8191, 5503, 733, 463, 283, 127], [131071])

/-- The root of chunk 87. -/
noncomputable def c87 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (225944, 451887, 1, 96, 71551738211733422041663301810825818740904427520, 44671216593911047210694588889708382415820853795, [225943, 131071, 8191, 5503, 751, 733, 283, 127], [262111])

/-- The root of chunk 88. -/
noncomputable def c88 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (225944, 262143, 1, 93, 316679080709084649478026864226648278958080, 197710115356134278161724810636790617172565, [131071, 8191, 5503, 751, 733, 463, 283, 127, 61], [262111])

/-- The root of chunk 89. -/
noncomputable def c89 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (91622, 131057, 1, 76, 2416069646523167796920981324971376640, 1508419981202052919118071965856601515, [8191, 5503, 751, 733, 463, 283, 127, 61], [])

/-- The root of chunk 90. -/
noncomputable def c90 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6008, 11007, 1, 63, 294930376772847631460080728145920, 184155778440001577233313632750165, [5503, 751, 733, 463, 283, 127, 61], [8191])

/-- The root of chunk 91. -/
noncomputable def c91 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 2017215, 1, 97, 21608112178242874598063236717419271298486220651233280, 13489845753435643374504094599636285362912106437853295, [1008607, 524287, 15493, 8191, 6007, 463, 283], [1048573, 1983103, 1048447])

/-- The root of chunk 92. -/
noncomputable def c92 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1983104, 3966207, 1, 106, 44543752794233775537858693095930082653818505613420496158720, 27808448473012369921428361305184505823042604540476074185585, [1983103, 1048447, 524287, 6007, 733, 463, 283, 43], [2096893, 3399961])

/-- The root of chunk 93. -/
noncomputable def c93 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 100, 47099661929839301681950450607077195515866087461750749265920, 29404090934217903659897484307326575558000404498753971239635, [2096893, 524287, 15493, 6007, 733, 463, 283, 43], [3399961])

/-- The root of chunk 94. -/
noncomputable def c94 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 2096895, 1, 99, 22461632266504316232461178584648148888721169244487680, 14022694975002493527279400669145528912538887057543695, [1048447, 524287, 15493, 6007, 733, 463, 283, 43], [])

/-- The root of chunk 95. -/
noncomputable def c95 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 1048575, 1, 92, 21423696994514097248944323976628453570154332160, 13374729456999250822673345118203904358101923185, [524287, 15493, 8191, 6007, 733, 463, 283, 43], [1048573, 1048447])

/-- The root of chunk 96. -/
noncomputable def c96 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 84, 23683227536904255943168920646038485782631546880, 14785348144958766457221875391997080796551863665, [579583, 15493, 8191, 6007, 733, 463, 43], [1048447, 678757, 1008607])

/-- The root of chunk 97. -/
noncomputable def c97 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 991553, 1, 73, 40862459172275728700531623795754344120320, 25510320601119712719699983250021275290255, [15493, 8191, 6007, 733, 463, 283, 43], [678757])

/-- The root of chunk 98. -/
noncomputable def c98 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1032814592, 1574698977, 1, 116, 7637550965309611204152970922119238179303745263327704584514770662462586880, 4768085476283330609958930495961435384074933618423855656878662029764302745, [49209343, 16777183, 1807543, 16381, 733, 283, 127, 43], [1177714687, 1177499041, 1442576383])

/-- The root of chunk 99. -/
noncomputable def c99 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (49209344, 98418687, 1, 116, 7637550965309611204152970922119238179303745263327704584514770662462586880, 4768085476283330609958930495961435384074933618423855656878662029764302745, [49209343, 16777183, 1807543, 16381, 733, 283, 127, 43], [66572383])

/-- The root of chunk 100. -/
noncomputable def c100 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (49209344, 67108733, 1, 103, 155205299329119510395281248254787509041041987134144779180855787520, 96893906433242374521418229378950159608408785673563161712576858215, [16777183, 1807543, 16381, 6007, 733, 283, 127, 43], [54399391, 66572383, 65608453])

/-- The root of chunk 101. -/
noncomputable def c101 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24412448, 48824895, 1, 103, 225838930966994516678738393665771968377647129382915419311376957440, 140990138536635650106354141189701732828557704507974907733956992935, [24412447, 1807543, 524287, 16381, 733, 283, 43], [33548287, 26552191, 24922111])

/-- The root of chunk 102. -/
noncomputable def c102 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24412448, 28920689, 1, 98, 9250974378603674513868432762899155724884580578847128289280, 5775338233673816070398602040577977817158505434050708138105, [1807543, 524287, 16381, 6007, 733, 283, 127, 43], [26552191, 24922111])

/-- The root of chunk 103. -/
noncomputable def c103 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 1048575, 1, 95, 5117980186708414574620829569238234712341486889861120, 3195131863349207222400021488052000874755679634758735, [524287, 225943, 16381, 6007, 733, 283, 127, 43], [1048573])

/-- The root of chunk 104. -/
noncomputable def c104 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 87, 5657767159525317674287870187868829779658753085276160, 3532119069813906447385252073977883912806384804033615, [579583, 225943, 16381, 6007, 733, 127, 43], [744727, 1008607, 699007])

/-- The root of chunk 105. -/
noncomputable def c105 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 903773, 1, 76, 9761772511879758023492488039471120285685514240, 6094242015058941424067393408671206561970217905, [225943, 16381, 6007, 733, 283, 127, 43], [744727, 699007])

/-- The root of chunk 106. -/
noncomputable def c106 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 999423, 1, 89, 5443899078862800991410432208181017815142120858583040, 3398602797012802174738017432231930333178712695829935, [499711, 252151, 16381, 6007, 463, 283, 127], [524287, 579583])

/-- The root of chunk 107. -/
noncomputable def c107 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (970978598, 1941957195, 1, 129, 785866414048198423137175940474126180841818630191187913202151869590408068078298096838010952241643520, 490612534222079568959329023364496533322386609110482393386088883071269423034918184142921278363110845, [970978597, 511705021, 129101311, 16381, 6007, 283, 127], [1023410041, 1032810487, 1177714687, 1177499041])

/-- The root of chunk 108. -/
noncomputable def c108 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1032810488, 2065620975, 1, 132, 855479062105512772776517459300971714054354698568706958782101759120877204276756749746428492610490032235479040, 534071367278894667620483746362862043277743175861128341378077727501540180389235596027576439860187752769548295, [1032810487, 1023410041, 1048573, 16381, 6007, 463, 283, 127], [1073389567, 1177714687, 1177499041])

/-- The root of chunk 109. -/
noncomputable def c109 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1032810488, 2046820083, 1, 129, 828302067073424967753152269790827021553594737090534811437838302742794382115876373387901239642030080, 517104903562907633044283511775439634239251460913107809465995214571770881320684726962475585184668785, [1023410041, 129101311, 1048573, 16381, 6007, 463, 283, 127], [1073389567, 1177714687, 1177499041])

/-- The root of chunk 110. -/
noncomputable def c110 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (970978598, 1023410043, 1, 128, 809355031786394145772073897425003986382219549386183188769060664291189730299594200569610240, 505276363184429253654629241394593307727035932915092250366141575282600614352077406442483385, [511705021, 129101311, 1048573, 16381, 6007, 463, 283, 127], [1023410041])

/-- The root of chunk 111. -/
noncomputable def c111 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (255852512, 511705023, 1, 127, 1581682799639191631330274295070342276965613891094825308884814236376968233662545920, 987436789650788385863091308995760875535821511735942591749830759004025122419264685, [255852511, 129101311, 1048573, 16381, 6007, 463, 283, 127], [511705021, 294428671])

/-- The root of chunk 112. -/
noncomputable def c112 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (255852512, 258202623, 1, 122, 6182010046628706273285580620253367991030761859765618829979727681458012160, 3859398470593037821946923589097630062093944083808278871063457176717038835, [129101311, 7995391, 1048573, 16381, 6007, 463, 283, 127], [])

/-- The root of chunk 113. -/
noncomputable def c113 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (8068832, 16137663, 1, 101, 48324788567501648709700386018075849119020382769894356258421473280, 30168928121979428144918194084950816929314630619612485336309075885, [8068831, 1048573, 16381, 6007, 463, 283, 127, 61], [11725663])

/-- The root of chunk 114. -/
noncomputable def c114 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (8068832, 8388585, 1, 96, 5989068624492571999231163323028146963404416248831845335040, 3738946586188188616779579853011026867375785986794429742835, [1048573, 252151, 16381, 6007, 463, 283, 127, 61], [])

/-- The root of chunk 115. -/
noncomputable def c115 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 96, 5989068624492571999231163323028146963404416248831845335040, 3738946586188188616779579853011026867375785986794429742835, [1048573, 252151, 16381, 6007, 463, 283, 127, 61], [1881631])

/-- The root of chunk 116. -/
noncomputable def c116 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6799922, 13599843, 1, 102, 248469387236361726315352909322002250849951620770730963143716849665966080, 155118234205503042017223735071174347964992878687243735014082449394964345, [6799921, 1881631, 524287, 252151, 16381, 61], [13599841, 8068831, 7995391])

/-- The root of chunk 117. -/
noncomputable def c117 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6799922, 6799923, 1, 101, 36540034905747702152370705034852201370832139070232123713142128640, 22811770049314255565207850954617612170052104824047769821749759945, [3399961, 1881631, 524287, 252151, 16381, 61], [])

/-- The root of chunk 118. -/
noncomputable def c118 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 15990783, 1, 117, 85927990596699590115256439945510276886253528146791452398311178240, 53644445023444902784991582153998550214524539675969260354130425295, [7995391, 1881631, 524287, 252151, 16381, 6007, 283], [15990781, 15053047, 8068831])

/-- The root of chunk 119. -/
noncomputable def c119 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 15053049, 1, 100, 10747189205569857002040230165764264827322228622035223838720, 6709421093157908448128625873831379880549248895516086749745, [1881631, 524287, 252151, 16381, 6007, 283, 61], [15053047, 8068831, 11725663])

/-- The root of chunk 120. -/
noncomputable def c120 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 96, 19419331147507962318014736693919002956386870052290843115520, 12123402542429549452154992639161244776500868036319432355095, [3399961, 524287, 252151, 16381, 463, 127, 61], [6799921, 3615103])

/-- The root of chunk 121. -/
noncomputable def c121 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 4194297, 1, 95, 5711631820446217433610945267599756396214684179496960, 3565747531348021183817988688447086533198724348990895, [524287, 252151, 16381, 6007, 463, 283, 127, 61], [3615103])

/-- The root of chunk 122. -/
noncomputable def c122 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 1048575, 1, 95, 5711631820446217433610945267599756396214684179496960, 3565747531348021183817988688447086533198724348990895, [524287, 252151, 16381, 6007, 463, 283, 127, 61], [])

/-- The root of chunk 123. -/
noncomputable def c123 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 504303, 1, 76, 10894073143856463305684938941192162315778129920, 6801136651009888064777476245733894857585109585, [252151, 16381, 6007, 463, 283, 127, 61], [])

/-- The root of chunk 124. -/
noncomputable def c124 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 113, 20437513685028830341578695455815580350904044745332184757431173120, 12759040982235710169834953923338705895563114978627397653512864815, [4636663, 524287, 335743, 16381, 6007, 733, 463, 127], [8806261])

/-- The root of chunk 125. -/
noncomputable def c125 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 4636665, 1, 110, 4407805630304208012825319120776398796829799343953364910080, 2751772337613432369321417994652340680261454192083271450505, [579583, 524287, 335743, 16381, 6007, 733, 463, 127], [])

/-- The root of chunk 126. -/
noncomputable def c126 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 99, 7605119586296736992093154953857247261535513996165120, 4747848604278304176142878577619324031694259824879735, [524287, 335743, 16381, 6007, 733, 463, 283, 127], [1048573, 678757, 579583, 744727])

/-- The root of chunk 127. -/
noncomputable def c127 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 671487, 1, 80, 14505614445298646911798772723879332087584522240, 9055819816776506333635734965046480327939200905, [335743, 16381, 6007, 733, 463, 283, 127], [579583])

/-- The root of chunk 128. -/
noncomputable def c128 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2861624, 5723247, 1, 109, 13438492127640995175452827987924485710195654894153491953714462720, 8389586074543525087642995809003578428553550246576690646596127415, [2861623, 579583, 524287, 16381, 6007, 463, 127, 43], [4636663])

/-- The root of chunk 129. -/
noncomputable def c129 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2861624, 4636665, 1, 106, 4696106870658407664826975167920203950692213545229384417280, 2931757982985014129269647262760880251715040816549451359105, [579583, 524287, 357703, 16381, 6007, 463, 127, 43], [4636663])

/-- The root of chunk 130. -/
noncomputable def c130 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 106, 4696106870658407664826975167920203950692213545229384417280, 2931757982985014129269647262760880251715040816549451359105, [579583, 524287, 357703, 16381, 6007, 463, 127, 43], [1048573, 699007])

/-- The root of chunk 131. -/
noncomputable def c131 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1881632, 3763263, 1, 101, 15986572409686363753476680712930278880226030043312551881143746560, 9980346238619389036475526382345855701187963952045763233677885405, [1881631, 1048573, 357703, 16381, 6007, 283, 43], [2861623, 3399961])

/-- The root of chunk 132. -/
noncomputable def c132 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1881632, 2097147, 1, 96, 8496120606838299812862813086156208482969055608807966638080, 5304093224771163440906068396165802806813856676492767834755, [1048573, 357703, 16381, 6007, 463, 283, 127, 43], [])

/-- The root of chunk 133. -/
noncomputable def c133 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 95, 8102547466214401475587620030781049771374319417425920, 5058391952464123566891449995532788663081975862903935, [524287, 357703, 16381, 6007, 463, 283, 127, 43], [1048573, 699007])

/-- The root of chunk 134. -/
noncomputable def c134 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (32275424, 64550847, 1, 134, 16613189220320055853503818801478189981195542139759317759902435935538808688097917665280, 10371532622407785891735989355857228188633910812412306640649746465568374494534636486065, [32275423, 16777183, 4636663, 499711, 16381, 6007, 463, 127], [63963007, 33548287, 49209343])

/-- The root of chunk 135. -/
noncomputable def c135 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (32275424, 33554367, 1, 129, 514731865964644054048796347384257135745003447197450225902607381255124911390720, 321344591592425787625958902408722209113538521630291464829128543584645644908655, [16777183, 4636663, 1008607, 499711, 16381, 6007, 463, 127], [33548287])

/-- The root of chunk 136. -/
noncomputable def c136 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 124, 30680468543746319647492472359143056173491537506976750442899558188974080, 19153667906729382854437416722981576174828546701212680628752070212540785, [4636663, 1008607, 524287, 499711, 16381, 6007, 463, 127], [])

/-- The root of chunk 137. -/
noncomputable def c137 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 8068857, 1, 121, 6616927287322592201525163859003597451420145498353288149173534720, 4130916546388940247423074897395298337366452274235302550293620695, [1008607, 579583, 524287, 499711, 16381, 6007, 463, 127], [])

/-- The root of chunk 138. -/
noncomputable def c138 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 67096575, 1, 132, 9423248174339641550881043931120857201268442999354117754068324345046993199844231741440, 5882887571342626647779296465566886083420675911343947568397209795184149024421030424305, [33548287, 8806261, 4636663, 1048573, 499711, 463, 127, 43], [63963007, 40773631])

/-- The root of chunk 139. -/
noncomputable def c139 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 35225045, 1, 121, 280886111814100366340036306207960811629745249574408022074578719040655463546880, 175355825808412413062380695192183317241225339205663394032524217858996765600015, [8806261, 4636663, 1048573, 499711, 16381, 463, 127, 43], [])

/-- The root of chunk 140. -/
noncomputable def c140 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 67096575, 1, 143, 267696837931492754721927740019559552369664336752914772990951956831210137429439605210810941440, 167121818213378015917670925329817743077583522397842461494246194157103940773207709876928303655, [33548287, 22368253, 4636663, 1048573, 499711, 6007, 733, 463], [63963007, 49209343, 43440511])

/-- The root of chunk 141. -/
noncomputable def c141 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 44736507, 1, 132, 7979448546867510935935918399757375171265500545151954489926638188846183072872141946880, 4981530598369389647753726600998070127323744499915672639090222226759415190802669295065, [22368253, 4636663, 1048573, 499711, 16381, 6007, 733, 463], [43440511])

/-- The root of chunk 142. -/
noncomputable def c142 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (43440512, 86881023, 1, 149, 519883568048049981433998319826507557068559399257851561909602974472199124237645921019829944320, 324560759503133662142937981172250076756416375393385519414854536650216244751070994511440505485, [43440511, 33548287, 11184127, 4636663, 1048573, 499711, 6007], [63963007, 49209343])

/-- The root of chunk 143. -/
noncomputable def c143 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (43440512, 67096575, 1, 142, 11967712720514205298362927210123756300767343609068225575002499382884785617573888655360, 7471384475728972482458550756280239814776036483396466478372101484952979598952484571635, [33548287, 11184127, 4636663, 1048573, 499711, 6007, 733, 463], [63963007, 49209343])

/-- The root of chunk 144. -/
noncomputable def c144 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 67096575, 1, 131, 1070062209634421682080438207620992562027843709323447082776815446218496928645120, 668034659811085164041730816922969474039058791392163776249330992481843205013005, [33548287, 4636663, 1048573, 499711, 6007, 733, 463, 127, 43], [63963007, 49209343, 43440511, 40773631, 65608453])

/-- The root of chunk 145. -/
noncomputable def c145 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 37093305, 1, 120, 31896179311278765762367313873691335964083881398760112074178433373962240, 19912631002920809758236860705375790842586352960202223626181896932080115, [4636663, 1048573, 499711, 16381, 6007, 733, 463, 127, 43], [])

/-- The root of chunk 146. -/
noncomputable def c146 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 120, 31896179311278765762367313873691335964083881398760112074178433373962240, 19912631002920809758236860705375790842586352960202223626181896932080115, [4636663, 1048573, 499711, 16381, 6007, 733, 463, 127, 43], [8806261])

/-- The root of chunk 147. -/
noncomputable def c147 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 8388585, 1, 117, 6879122427520899888878580348649661904352759095496268885167964160, 4294603900029139438910453639907793782422046407125603828913573605, [1048573, 579583, 499711, 16381, 6007, 733, 463, 127, 43], [])

/-- The root of chunk 148. -/
noncomputable def c148 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 116, 6560454891615565414437684272783477279002492046814310563840, 4095665156387909510268196529862769480448234321430748101385, [579583, 524287, 499711, 16381, 6007, 733, 463, 127, 43], [1048573, 678757, 744727, 1008607, 699007])

/-- The root of chunk 149. -/
noncomputable def c149 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1398015, 1, 113, 5370499412293724382203527496594392305390845509174465774894448640, 3352776866338866563107241426877477002587982412096163986243931405, [699007, 678757, 524287, 499711, 16381, 6007, 283], [1357513, 1048573])

/-- The root of chunk 150. -/
noncomputable def c150 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1357515, 1, 106, 7683029968603684624787595416067330138411642655269275566080, 4796485394765526758826794906027374550738379461287460620915, [678757, 524287, 499711, 16381, 6007, 283, 127, 43], [1357513, 1048573])

/-- The root of chunk 151. -/
noncomputable def c151 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 2017215, 1, 110, 11416683841035280824738370726251237873060929042819139502080, 7127394258266616252414364978605822353944909140253082906665, [1008607, 524287, 499711, 16381, 6007, 463, 283, 127], [1048573, 1881631])

/-- The root of chunk 152. -/
noncomputable def c152 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 1048575, 1, 105, 11319247756348631802185160861554972668331927808245760, 7066572270732422293732211831373193279389206242127095, [524287, 499711, 16381, 6007, 733, 463, 283, 127, 43], [1048573])

/-- The root of chunk 153. -/
noncomputable def c153 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 105, 11319247756348631802185160861554972668331927808245760, 7066572270732422293732211831373193279389206242127095, [524287, 499711, 16381, 6007, 733, 463, 283, 127, 43], [1048573, 678757, 744727, 1008607, 699007])

/-- The root of chunk 154. -/
noncomputable def c154 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 999423, 1, 86, 21589751732537520985002824519262261711753707520, 13478442667341403265257791689233555818452882185, [499711, 16381, 6007, 733, 463, 283, 127, 43], [524287, 678757, 579583, 744727, 699007])

/-- The root of chunk 155. -/
noncomputable def c155 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (511705022, 1023410043, 1, 141, 52003727681977307744048217899034339438774389790673855200992674787834778872159183566198843375512892094514462720, 32465671258901437718928540289617430344189918884259984223890393372335818360977006394372780378908555044540618545, [511705021, 116746117, 33548287, 1048573, 579583, 6007, 127], [1023410041])

/-- The root of chunk 156. -/
noncomputable def c156 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (511705022, 511705023, 1, 140, 101628331648418544823365477736183600400103928998910343312973533388215953198440924361689855323547893760, 63446067414885572754480633266284542367603461300138354952531125099778566294304558708586094524385280645, [255852511, 116746117, 33548287, 1048573, 579583, 6007, 127], [])

/-- The root of chunk 157. -/
noncomputable def c157 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 67096575, 1, 134, 3402378790141021713291207151304966239412843336318923681260977447128433570262401679360, 2124088364746624088419539892682897687572448143952080133815505489794247081484783746335, [33548287, 7995391, 1357513, 1048573, 579583, 6007, 127, 43], [49209343, 65608453])

/-- The root of chunk 158. -/
noncomputable def c158 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 63963129, 1, 123, 101417359662019764266099276103298214186453965588912426209676554795536319774720, 63314361318854345332730100129490894350952945643754631460482780828548625492705, [7995391, 1357513, 1048573, 579583, 16381, 6007, 127, 43], [49209343])

/-- The root of chunk 159. -/
noncomputable def c159 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 15990783, 1, 123, 101417359662019764266099276103298214186453965588912426209676554795536319774720, 63314361318854345332730100129490894350952945643754631460482780828548625492705, [7995391, 1357513, 1048573, 579583, 16381, 6007, 127, 43], [15990781, 11184127])

/-- The root of chunk 160. -/
noncomputable def c160 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 10860105, 1, 106, 12684476216052917013462163719214544350852836932687281150152056934236160, 7918857416585923731901304155042685761203291451756972418294837716948255, [1357513, 1048573, 579583, 16381, 6007, 127, 61, 43], [10659871])

/-- The root of chunk 161. -/
noncomputable def c161 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 105, 9343900848207029182359934202678237094315665939863074082589245440, 5833356598858297292107923942564591102408073772963479847555668135, [1048573, 678757, 579583, 16381, 6007, 127, 61, 43], [1357513])

/-- The root of chunk 162. -/
noncomputable def c162 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 1357515, 1, 104, 8911055250470667003339711076832190283485634719021331906560, 5563138283036371613714947783859198265078419693205413306995, [678757, 579583, 524287, 16381, 6007, 127, 61, 43], [1357513])

/-- The root of chunk 163. -/
noncomputable def c163 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 104, 8911055250470667003339711076832190283485634719021331906560, 5563138283036371613714947783859198265078419693205413306995, [678757, 579583, 524287, 16381, 6007, 127, 61, 43], [1357513, 1048573, 699007])

/-- The root of chunk 164. -/
noncomputable def c164 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 2017215, 1, 108, 13241481668086001940167864407906148844574766061958264258560, 8266611194048040262117653798686237319903808950043730376745, [1008607, 579583, 524287, 16381, 6007, 463, 127, 61], [1048573, 1881631])

/-- The root of chunk 165. -/
noncomputable def c165 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 1159167, 1, 103, 13128471782978126229583608704180562562040719548088320, 8196067639871664842815540442101073381310866323596535, [579583, 524287, 16381, 6007, 733, 463, 127, 61, 43], [1048573])

/-- The root of chunk 166. -/
noncomputable def c166 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1159167, 1, 103, 13128471782978126229583608704180562562040719548088320, 8196067639871664842815540442101073381310866323596535, [579583, 524287, 16381, 6007, 733, 463, 127, 61, 43], [1048573, 744727, 1008607, 699007])

/-- The root of chunk 167. -/
noncomputable def c167 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1398015, 1, 100, 10747189205569857002040230165764264827322228622035223838720, 6709431784249029065014060981001973145654152924582736794355, [699007, 678757, 524287, 16381, 6007, 283, 61], [1357513, 1048573])

/-- The root of chunk 168. -/
noncomputable def c168 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1357515, 1, 93, 15374915888759294603266672435457483787484876599459840, 9598518733358934982073228137918465974810199217722765, [678757, 524287, 16381, 6007, 283, 127, 61, 43], [1357513, 1048573])

/-- The root of chunk 169. -/
noncomputable def c169 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1398015, 1, 99, 15833609630486649147472634084260170528114922582179840, 9884880427382743846493017355256701802934117695409015, [699007, 524287, 16381, 6007, 733, 463, 283, 61], [1048573])

/-- The root of chunk 170. -/
noncomputable def c170 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1048575, 1, 92, 22651542801350841689183291298898110648397332480, 14141318223397968613322924312999300154267579145, [524287, 16381, 6007, 733, 463, 283, 127, 61, 43], [1048573, 744727, 1008607])

/-- The root of chunk 171. -/
noncomputable def c171 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 524193, 1, 73, 43204389193250354174009878728672238632960, 26972475425478733238327336579009779289335, [16381, 6007, 733, 463, 283, 127, 61, 43], [])

/-- The root of chunk 172. -/
noncomputable def c172 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 109, 3780362761519050208497694321431382215661366164262281744671047680, 2360062201821989328787740029961557166511672573580457263725908655, [2096893, 524287, 59263, 20983, 6007, 733, 283, 127], [3399961])

/-- The root of chunk 173. -/
noncomputable def c173 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 2096895, 1, 108, 1802839228649159284397634940741583606830562805874918686720, 1125504354214539954488731675846863510208519258531769271835, [1048447, 524287, 59263, 20983, 6007, 733, 283, 127], [])

/-- The root of chunk 174. -/
noncomputable def c174 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 101, 1719531372704377598505252469117766075981415202160640, 1073496661456935786442930997796611092605080903976805, [524287, 59263, 20983, 8191, 6007, 733, 283, 127], [1048573, 1048447, 579583, 744727])

/-- The root of chunk 175. -/
noncomputable def c175 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 948209, 1, 82, 3279745812805895993242745340571911003077345280, 2047536294924222394304895978341273181683087515, [59263, 20983, 8191, 6007, 733, 283, 127], [579583, 744727])

/-- The root of chunk 176. -/
noncomputable def c176 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 76, 3978042125339386740454154639764276908801392640, 2483488119323153230937182184822723412121593805, [71881, 20983, 8191, 6007, 733, 463], [131071])

/-- The root of chunk 177. -/
noncomputable def c177 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 107, 1070354453040777809655475745602906858793120140760569852937595652250177372160, 668217163447205972690506407917881644445442688824610038811086713566551586865, [3399961, 1881631, 524221, 167863, 131071, 733], [6799921, 4194271])

/-- The root of chunk 178. -/
noncomputable def c178 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 3763263, 1, 106, 314813651752807181273048271010942727828464006586123566362681598279680, 196536714229135561463942206371744159549313268247668146431999282805465, [1881631, 524221, 167863, 131071, 6007, 733, 283], [])

/-- The root of chunk 179. -/
noncomputable def c179 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 101, 167308831776249118463678482833488550273626302372686883706634240, 104450189345910840894916275492774172805036305337055005169451015, [524221, 167863, 131071, 6007, 733, 463, 283, 127], [524287, 678757, 579583, 744727])

/-- The root of chunk 180. -/
noncomputable def c180 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24412448, 48824895, 1, 132, 92034129225910548689466204937054889606398991154555880611210141834362525919876218880, 57456454123443495996066552672384367505226573535813712428543524793222872436037331865, [24412447, 21486463, 1048573, 262111, 131071, 733, 463, 283], [43440511, 26552191])

/-- The root of chunk 181. -/
noncomputable def c181 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (67108352, 134216703, 1, 143, 10990288311711914745920540042867365903660491052579156311191440481883831993460911150402109440, 6861182948293465435147605640964542551828610834112756366009036736682450019311373082585751495, [67108351, 43440511, 21486463, 1048573, 262111, 6007, 283, 127], [97649791])

/-- The root of chunk 182. -/
noncomputable def c182 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (67108352, 86881023, 1, 134, 163769307160335493649442323406591267561755816214636835534143953972880037248730398720, 102240374648655357887539296576733684781326408007145882127382875741984034435764530745, [43440511, 21486463, 1048573, 262111, 131071, 6007, 283, 127], [])

/-- The root of chunk 183. -/
noncomputable def c183 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (43440512, 86881023, 1, 134, 163769307160335493649442323406591267561755816214636835534143953972880037248730398720, 102240374648655357887539296576733684781326408007145882127382875741984034435764530745, [43440511, 21486463, 1048573, 262111, 131071, 6007, 283, 127], [67108351, 49209343, 54399391])

/-- The root of chunk 184. -/
noncomputable def c184 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (384303104, 768606207, 1, 171, 822414076153544400446334519904243817073111077950296547754435273932536941099212786135854757437002761088532480, 513429060586647142215819254700907459309237946328089331304386849055077231425631814482618722384896568440332415, [384303103, 171891703, 67108351, 49209343, 1048573, 262111, 463, 283, 127], [536866807])

/-- The root of chunk 185. -/
noncomputable def c185 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (384303104, 687566813, 1, 152, 2140014138822944298795813316939130986236091077604974399984121059642903485627877692436891577740165120, 1336000299187402455649230744569105025699565965586516045654689520045528311608849576430869262028562305, [171891703, 67108351, 49209343, 1048573, 262111, 733, 463, 283, 127], [536866807])

/-- The root of chunk 186. -/
noncomputable def c186 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (173762048, 347524095, 1, 158, 2163299512760843366522705806540939820508399853661159160588762578114189026417694909414292567034429440, 1350537243670309597819488984594339740898047820212966205188532608537589115756259426411702936932693945, [173762047, 67108351, 49209343, 21486463, 1048573, 262111, 283, 127], [294428671])

/-- The root of chunk 187. -/
noncomputable def c187 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (173762048, 268433405, 1, 149, 12449781397378807174986253652701767307141775019025783815512824630808846281655790045788897280, 7772337325597399286044834546604643423071827763475681229679186551811219833041328216003940935, [67108351, 49209343, 21486463, 1048573, 262111, 733, 463, 283, 127], [190650367])

/-- The root of chunk 188. -/
noncomputable def c188 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (54399392, 108798783, 1, 132, 205083925755375474638731779505405777626857594462514285141515512906492872719094251520, 128032888851116195156387184817938656874688347192929190816549392436764949773003800345, [54399391, 21486463, 1048573, 262111, 131071, 733, 463, 127], [67108351])

/-- The root of chunk 189. -/
noncomputable def c189 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (54399392, 85945853, 1, 127, 3769967240725327860993957055722346632603128992002599682391956014995404226560, 2353572098833168833753804060378886537069658503951435611044788946934441780295, [21486463, 1048573, 262111, 131071, 6007, 733, 463, 283, 127], [67108351])

/-- The root of chunk 190. -/
noncomputable def c190 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (43440512, 85945853, 1, 127, 3769967240725327860993957055722346632603128992002599682391956014995404226560, 2353572098833168833753804060378886537069658503951435611044788946934441780295, [21486463, 1048573, 262111, 131071, 6007, 733, 463, 283, 127], [67108351, 49209343, 54399391])

/-- The root of chunk 191. -/
noncomputable def c191 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24412448, 42972927, 1, 127, 3769967240725327860993957055722346632603128992002599682391956014995404226560, 2353572098833168833753804060378886537069658503951435611044788946934441780295, [21486463, 1048573, 262111, 131071, 6007, 733, 463, 283, 127], [26552191, 33292033])

/-- The root of chunk 192. -/
noncomputable def c192 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (42637202, 85274403, 1, 121, 7481028743314322474159883532449031599071834093505158744746537717256505262080, 4670369741447984483611682771472937236679344601032596867463690339960659323465, [42637201, 1048573, 262111, 131071, 6007, 733, 463, 283], [67108351, 49209343, 43440511, 54399391])

/-- The root of chunk 193. -/
noncomputable def c193 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (42637202, 67108673, 1, 120, 175457778475105436659748065373732347612111932051853654579550921687040, 109537437540704993360415069729200498801019902808174412468203303025465, [1048573, 262111, 167863, 131071, 6007, 733, 463, 283, 127], [67108351, 49209343, 43440511, 54399391])

/-- The root of chunk 194. -/
noncomputable def c194 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 125, 1070489211585632263179817076945753576124098897717145879144610774303522160640, 668301292722430573754175306002701940062240564563015070777683877211455916155, [3399961, 1881631, 524287, 262111, 167863, 131071, 733], [6799921, 4194271])

/-- The root of chunk 195. -/
noncomputable def c195 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15053048, 30106095, 1, 132, 19878759035612167623855527840453222493397542007691244127294266495399839830187704320, 12410214016987192260646069511759867908869608444036862568917324410423316384369086635, [15053047, 4194271, 524287, 262111, 167863, 6007, 733, 283], [30106093, 16777183, 21486463, 26552191])

/-- The root of chunk 196. -/
noncomputable def c196 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15053048, 16777085, 1, 129, 1320580326031788885802764187057214093344918717305043080131961745913508003840, 824432024757990343127611938749667619377632212537226686990170455883338196205, [4194271, 1881631, 524287, 262111, 167863, 6007, 733, 283], [])

/-- The root of chunk 197. -/
noncomputable def c197 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 3763263, 1, 124, 314853287061923710670830167203560973953267388787623473187232908574720, 196561458417443780606358515877888581681448865020220840997200814130355, [1881631, 524287, 262111, 167863, 131071, 6007, 733, 283], [])

/-- The root of chunk 198. -/
noncomputable def c198 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 120, 568915288210251666202433354102052673489874161215979468431983923691520, 355171281044174215749089649353514020582271744334045873382020107668005, [3399961, 524287, 262111, 167863, 131071, 733, 463, 127], [6799921, 4194271])

/-- The root of chunk 199. -/
noncomputable def c199 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 4194297, 1, 119, 167329896101853981368742754801980926107372423931790846024744960, 104463339739536487550618859849720046960030348681660134743316205, [524287, 262111, 167863, 131071, 6007, 733, 463, 283, 127], [4194271])

/-- The root of chunk 200. -/
noncomputable def c200 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 111, 184977971081346393466227342222502351907759359268346911816417280, 115480978617169176546529535632736066271403390852648694083460845, [579583, 262111, 167863, 131071, 6007, 733, 463, 127], [678757, 744727])

/-- The root of chunk 201. -/
noncomputable def c201 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048445, 1, 100, 319156448558528864610181340793573238577599380363065425920, 199248388267373571251278135543547802940050675835296573715, [262111, 167863, 131071, 6007, 733, 463, 283, 127], [678757, 744727])

/-- The root of chunk 202. -/
noncomputable def c202 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 100, 319156448558528864610181340793573238577599380363065425920, 199248388267373571251278135543547802940050675835296573715, [262111, 167863, 131071, 6007, 733, 463, 283, 127], [])

/-- The root of chunk 203. -/
noncomputable def c203 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 134, 552130017424765123326009574945983571046191696935208873403217116098335083719557120, 344692131979531279191692727679587246566386890631251007724340023637564596136437155, [2096893, 678757, 579583, 524287, 167863, 131071, 6007, 127], [])

/-- The root of chunk 204. -/
noncomputable def c204 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 2096895, 1, 133, 263308501729112260002656107054521387846115109745751990040134177549430292480, 164382318019818502513811018339794756607221680186471607146544923197113346335, [1048447, 678757, 579583, 524287, 167863, 131071, 6007, 127], [])

/-- The root of chunk 205. -/
noncomputable def c205 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 126, 251141212276729279852368555287931674099349810143900307921932396789760, 156786483265075394859073485202203598853563108279647523572049825310305, [678757, 579583, 524287, 167863, 131071, 8191, 6007, 127], [1357513, 1048573, 1048447])

/-- The root of chunk 206. -/
noncomputable def c206 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4194272, 8388543, 1, 141, 2540859619873986754596451504577414525886649440329630356518925261481153375458742753034240, 1586246350104407507998125364293971277333879349866409391872182915849648595384291972785055, [4194271, 2096893, 744727, 579583, 524287, 167863, 6007, 463], [4636663])

/-- The root of chunk 207. -/
noncomputable def c207 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4194272, 8387573, 1, 136, 605792762098878364254023464519567287454568859704289649435927202976143029221457920, 378193576453311554736955567318843078411928878669597026961820758804008752744944705, [2096893, 744727, 579583, 524287, 167863, 131071, 6007, 463], [4636663])

/-- The root of chunk 208. -/
noncomputable def c208 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 9273327, 1, 142, 7441591023370776365196352591590952001897749680357517600528698358772408934960429315466230497280, 4645748665362005367618403037549629433793543961971933092983258236193918700206825338287179517635, [4636663, 2096893, 1881631, 1048573, 167863, 131071, 6007, 733], [8806261])

/-- The root of chunk 209. -/
noncomputable def c209 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4636664, 8387573, 1, 139, 1604945068991580232079864443830942246817485519838728361711933053327221669493504233963520, 1001959526789418460564937119119856119324079399769173022275558572230485308120694848490645, [2096893, 1881631, 1048573, 579583, 167863, 131071, 6007, 733], [])

/-- The root of chunk 210. -/
noncomputable def c210 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 134, 852953749187715893479630684337289250404694180285373740302000100618623444697743360, 532495227166972940265619092755091789688881294881500688644882324021280106524974795, [2096893, 1048573, 579583, 167863, 131071, 6007, 733, 463, 127], [])

/-- The root of chunk 211. -/
noncomputable def c211 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 2097147, 1, 133, 406770084318862037604013690886277155833673128105366194143337765580245565440, 253944873280121084035102932173979210998787870855356324163837794308665299815, [1048573, 1048447, 579583, 167863, 131071, 6007, 733, 463, 127], [])

/-- The root of chunk 212. -/
noncomputable def c212 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 133, 406770084318862037604013690886277155833673128105366194143337765580245565440, 253944873280121084035102932173979210998787870855356324163837794308665299815, [1048573, 1048447, 579583, 167863, 131071, 6007, 733, 463, 127], [2096893, 1881631])

/-- The root of chunk 213. -/
noncomputable def c213 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2096895, 1, 132, 387926922009187751750485603196605252308061355808332262809623131586560, 242181396316823992259101590613127756483132667783126519721409758127155, [1048447, 579583, 524287, 167863, 131071, 6007, 733, 463, 127], [2096893, 1881631])

/-- The root of chunk 214. -/
noncomputable def c214 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1159167, 1, 125, 370001108313609975650185419969903373660936313301501135783198720, 230990594962667633422673335526858063863154425338740556004652365, [579583, 524287, 167863, 131071, 8191, 6007, 733, 463, 127], [1048573, 1048447, 744727])

/-- The root of chunk 215. -/
noncomputable def c215 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1357514, 2715027, 1, 124, 646683672684741418265788888695736935800689986416554246528471063030485934323793920, 403721733898985133269676247153682231731546974558138695052729787968933889172288005, [1357513, 1048573, 1048447, 167863, 131071, 6007, 283, 127], [2096893])

/-- The root of chunk 216. -/
noncomputable def c216 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1357514, 2097147, 1, 123, 476373483208822463905189109427775283202007483102608331500427298009807585280, 297398060938631993409769370277619611548137641818633556402575730743597953885, [1048573, 1048447, 678757, 167863, 131071, 6007, 283, 127], [2096893])

/-- The root of chunk 217. -/
noncomputable def c217 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1489455, 1, 117, 475427522830475185557246727727725747535752848133144355002122240, 296808106543433086608763965035051796423662194576521806284305685, [744727, 524287, 167863, 131071, 8191, 6007, 463, 283], [1048573, 1048447])

/-- The root of chunk 218. -/
noncomputable def c218 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1048575, 1, 114, 638390825684646187006862542737382974100279361234093998080, 398546187453164833031116053312222863443466121916516799155, [524287, 167863, 131071, 8191, 6007, 733, 463, 283, 127], [1048573, 1048447])

/-- The root of chunk 219. -/
noncomputable def c219 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 114, 638390825684646187006862542737382974100279361234093998080, 398546187453164833031116053312222863443466121916516799155, [524287, 167863, 131071, 8191, 6007, 733, 463, 283, 127], [1048573, 1048447, 678757, 579583, 744727])

/-- The root of chunk 220. -/
noncomputable def c220 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 671453, 1, 95, 1217633868569652914060330472445264766884382936924160, 760167975656777362458188078880885590227234552671565, [167863, 131071, 8191, 6007, 733, 463, 283, 127], [579583])

/-- The root of chunk 221. -/
noncomputable def c221 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 128, 302863965635127873752178942296935016703159313588017018947758687518720, 189077120163823689961888732971364410197841395986474611431849360595505, [579583, 524287, 524221, 131071, 20983, 6007, 733, 463, 127], [1048573, 678757, 744727])

/-- The root of chunk 222. -/
noncomputable def c222 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 117, 522554048481545166450728353952032866164627238826498003650478080, 326229582585796495000524054313815985282248437215160919888694735, [524287, 524221, 131071, 20983, 6007, 733, 463, 283, 127], [1048573, 678757, 744727])

/-- The root of chunk 223. -/
noncomputable def c223 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 98, 996692749941912014867264469055238468484167554524417884160, 622234735146582873503489604575005646301068760459749945905, [524221, 131071, 20983, 6007, 733, 463, 283, 127], [524287, 678757, 579583, 744727])

/-- The root of chunk 224. -/
noncomputable def c224 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 97, 1901279896574184248023288738464311815383878499041280, 1186970257098786339165141428090453542115002566588805, [262111, 131071, 20983, 6007, 733, 463, 283, 127], [])

/-- The root of chunk 225. -/
noncomputable def c225 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 111, 3803024029480092140106649089366290414265592153374720, 2374234866844777187534573153775536380521414021651685, [524287, 131071, 20983, 8191, 6007, 733, 463, 283, 127], [1048573, 1048447, 678757, 579583, 744727])

/-- The root of chunk 226. -/
noncomputable def c226 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524288, 1048569, 1, 92, 7253692683181938438618944338543492153674301440, 4528502264684756989081501455835327560136745755, [131071, 20983, 8191, 6007, 733, 463, 283, 127], [1048447, 678757, 579583, 744727])

/-- The root of chunk 227. -/
noncomputable def c227 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 83, 2434970463245612065202189184521280201550288241295360, 1520156161678583143878341780741337160318077040957165, [262111, 167863, 6007, 733, 463, 283, 127], [524221])

/-- The root of chunk 228. -/
noncomputable def c228 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 335727, 1, 78, 9289809177930091202242511539041631827426017280, 5799665644244549614012161949484520528776270515, [167863, 8191, 6007, 733, 463, 283, 127], [])

/-- The root of chunk 229. -/
noncomputable def c229 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 83933, 1, 75, 55341283288436419972373537739131867627520, 34549994008474467953105579844781283122405, [20983, 8191, 6007, 733, 463, 283, 127], [])

/-- The root of chunk 230. -/
noncomputable def c230 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (225944, 451887, 1, 77, 705900818702836146652383756845003226786744332451840, 440691266552346215851096258457800669278098140430005, [225943, 48673, 8191, 6007, 733, 127], [262111])

/-- The root of chunk 231. -/
noncomputable def c231 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 999423, 1, 92, 409213125704626123077887693185177679132258707556888739840, 255469883490061914766057253849428894870439544646292181235, [499711, 262111, 48673, 6007, 733, 463, 127], [524287, 524221, 678757, 744727])

/-- The root of chunk 232. -/
noncomputable def c232 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1881632, 3763263, 1, 103, 807856799628429703574339122259317767072514325421832050699141120, 504341085831324953430412647003563334074752712437786886856404845, [1881631, 524287, 262111, 48673, 6007, 733, 61], [])

/-- The root of chunk 233. -/
noncomputable def c233 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1881632, 2097149, 1, 98, 429338361395017571753849383013956909253517332518702940160, 268034001263438449637794364040326362647486522297829322995, [524287, 262111, 48673, 6007, 733, 463, 127, 61], [])

/-- The root of chunk 234. -/
noncomputable def c234 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 524223, 1, 79, 818897936620745795734118238475717371470484414136320, 511235260960959263986698819616596182334268296367885, [262111, 48673, 6007, 733, 463, 127, 61], [524221])

/-- The root of chunk 235. -/
noncomputable def c235 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 107, 555581185522977146392392267273658341261643352096051287063265280, 346846944771130272355915330772057283529843445810869612331561215, [678757, 524287, 499711, 48673, 8191, 6007, 127], [1357513, 1048573, 1048447])

/-- The root of chunk 236. -/
noncomputable def c236 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 115, 1886926685086681187950055009588636762468674274869185418716749944638752686080, 1177999141264077873990530484696446171461054682478186627176846109245250240085, [2096893, 1048573, 499711, 48673, 6007, 733, 463, 127], [])

/-- The root of chunk 237. -/
noncomputable def c237 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 114, 899867463537346755701554303454841666993502902325623240238538497720320, 561783143567210093214355946963648679956990977831575873054488764684345, [1048573, 1048447, 499711, 48673, 6007, 733, 463, 127], [2096893, 1881631])

/-- The root of chunk 238. -/
noncomputable def c238 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1048574, 2096895, 1, 113, 858182124997708083265038331538681740147574613070344334532935680, 535759688230776582283118053739366434150975638159265852787062765, [1048447, 524287, 499711, 48673, 6007, 733, 463, 127], [2096893, 1881631])

/-- The root of chunk 239. -/
noncomputable def c239 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1048575, 1, 106, 818526169154510365096827245164931155524713302968143708160, 511003120072618436871981181442043741029327794499164814995, [524287, 499711, 48673, 8191, 6007, 733, 463, 127], [1048573, 1048447, 744727])

/-- The root of chunk 240. -/
noncomputable def c240 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1357515, 1, 94, 1111802769441152396565206093257032733377712266457582141440, 694095076496475507555197565737110616996310759240580280065, [678757, 524287, 48673, 8191, 6007, 127, 61], [1357513, 1048573, 1048447])

/-- The root of chunk 241. -/
noncomputable def c241 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (678758, 1048575, 1, 93, 1637995823903589197571455648783561642555538596167680, 1022597301385437656709540477279955296219870674248045, [524287, 48673, 8191, 6007, 733, 463, 127, 61], [1048573, 1048447, 744727])

/-- The root of chunk 242. -/
noncomputable def c242 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (225944, 389385, 1, 74, 3124229095275095362799559876982806477652623360, 1950453284909672863735969950198946943601254035, [48673, 8191, 6007, 733, 463, 127, 61], [262111, 357703])

/-- The root of chunk 243. -/
noncomputable def c243 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4194272, 8388543, 1, 115, 1045016365041928433966645097684417331341290706786032360808775680, 652398690141723807865252610070638572166753239686624795816162835, [4194271, 499711, 59263, 24337, 8191, 6007, 733, 127], [])

/-- The root of chunk 244. -/
noncomputable def c244 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4194272, 7995377, 1, 110, 249153217779373496513017061765287833345403137132268093440, 155545192511815237466833356755116341353897552086316023885, [499711, 131071, 59263, 24337, 8191, 6007, 733, 127], [])

/-- The root of chunk 245. -/
noncomputable def c245 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33554168, 67108335, 1, 143, 133298152904255204338085421857309526224486531270879989926781956683386634155423492002734407680, 83217382316124994524351387960926499081301243916803523498869060841502851942799164294033983915, [33554167, 30105601, 7995391, 524287, 24337, 8191, 6007, 733], [60211201, 49209343])

/-- The root of chunk 246. -/
noncomputable def c246 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33554168, 60211203, 1, 140, 3972625782414131214282691254848265831669154522647677925638983409851993175793346805760, 2480090842848967000860172984205702352298039284265454228050693698982390233165352139245, [30105601, 7995391, 4194271, 524287, 24337, 8191, 6007, 733], [60211201, 49209343])

/-- The root of chunk 247. -/
noncomputable def c247 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15990782, 31981563, 1, 139, 140178915106271461457050873340909876664077153286730193843632529406693558190080, 87513014227819017235301882628241934226846935676359375703041414656267282252345, [15990781, 4194271, 524287, 59263, 24337, 8191, 6007, 733, 127], [16777183, 24412447])

/-- The root of chunk 248. -/
noncomputable def c248 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15990782, 15990783, 1, 138, 8766232639921641196600070799596284701028201953270965350139382139453440, 5472716700192380674546282800586283698516472439736331558980228336331245, [7995391, 4194271, 524287, 59263, 24337, 8191, 6007, 733, 127], [])

/-- The root of chunk 249. -/
noncomputable def c249 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 15990783, 1, 138, 8766232639921641196600070799596284701028201953270965350139382139453440, 5472716700192380674546282800586283698516472439736331558980228336331245, [7995391, 4194271, 524287, 59263, 24337, 8191, 6007, 733, 127], [15990781, 8806261, 15052801])

/-- The root of chunk 250. -/
noncomputable def c250 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 30105603, 1, 122, 16504051860706486992440638174126365979329934094363490090855931985264640, 10303400473769521466828946862879878150213348522584510429489832339826195, [15052801, 4194271, 524287, 24337, 8191, 6007, 733, 61], [30105601, 16777183])

/-- The root of chunk 251. -/
noncomputable def c251 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 16777085, 1, 121, 1096410612503006881538775184455782118128567298923050345766584320, 684483935831578552511851240369143134903155135219319675420530195, [4194271, 524287, 59263, 24337, 8191, 6007, 733, 127, 61], [])

/-- The root of chunk 252. -/
noncomputable def c252 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 8388543, 1, 121, 1096410612503006881538775184455782118128567298923050345766584320, 684483935831578552511851240369143134903155135219319675420530195, [4194271, 524287, 59263, 24337, 8191, 6007, 733, 127, 61], [])

/-- The root of chunk 253. -/
noncomputable def c253 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 15990783, 1, 133, 2090048675889794747837067028460787641103915519372841186775531520, 1304807605467644001674255860097328879921319447345279205606940595, [7995391, 524287, 131071, 59263, 24337, 8191, 6007, 733, 127], [15990781, 8806261, 15052801])

/-- The root of chunk 254. -/
noncomputable def c254 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (7995392, 8388593, 1, 116, 261406654719342684866116261524236415313209848794510786560, 163194971386345458486552547598651383018206295019878228045, [524287, 131071, 59263, 24337, 8191, 6007, 733, 127, 61], [])

/-- The root of chunk 255. -/
noncomputable def c255 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (499712, 524285, 1, 97, 498593625487027520878059886024926024080676744069120, 311270299256600790190396762839153713554229448794035, [131071, 59263, 24337, 8191, 6007, 733, 127, 61], [])

/-- The root of chunk 256. -/
noncomputable def c256 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (357704, 715407, 1, 88, 356654326202156975551758760902875291650128476989638574080, 222658305799983808719342303128146711182143569487611956805, [357703, 262111, 59263, 24337, 6007, 127], [524287, 524221])

/-- The root of chunk 257. -/
noncomputable def c257 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (357704, 524223, 1, 85, 997065524014707622927780401960490493956255666667520, 622466979030043943493183739381964118786097878652435, [262111, 59263, 24337, 6007, 733, 127, 61], [524221, 499711])

/-- The root of chunk 258. -/
noncomputable def c258 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (59264, 118527, 1, 80, 3803967479606838385605315292548568909306920960, 2374822037343125406767299882042203947129643085, [59263, 24337, 8191, 6007, 733, 127, 61], [])

/-- The root of chunk 259. -/
noncomputable def c259 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 95, 2205172994797107140125371774530328867842777111592960, 1376699954582908217903161937541694126409608609973395, [262111, 131071, 24337, 6007, 733, 463, 127, 61], [524221, 499711, 357703])

/-- The root of chunk 260. -/
noncomputable def c260 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 90, 8413094382542985975939185441835279833974702080, 5252354745061856304783705901475688263405994445, [131071, 24337, 8191, 6007, 733, 463, 127, 61], [])

/-- The root of chunk 261. -/
noncomputable def c261 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (59264, 97349, 1, 73, 64186816273063552672875865492517698928640, 40072592297776444101164299513055429983795, [24337, 8191, 6007, 733, 463, 127, 61], [])

/-- The root of chunk 262. -/
noncomputable def c262 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 114, 22167983802452289630610217254485870260760628460712258247611950039040, 13839388090803771179796162507123804615643062201586890385322154781105, [524221, 252151, 131071, 59263, 31231, 6007, 283, 127], [524287, 579583])

/-- The root of chunk 263. -/
noncomputable def c263 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 30105603, 1, 144, 193425891399688515143054944386812847722303000972222315603699876660079372407930880, 120754833001666195120876739565699362227872998839929603677092407002164285923065605, [15052801, 579583, 524287, 262111, 252151, 131071, 31231, 6007], [30105601, 16777183])

/-- The root of chunk 264. -/
noncomputable def c264 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15052802, 18546657, 1, 143, 12849826324672875863447545804881566084660052060222562922418024010418749440, 8022083929872333735155120935013979273882183046193834866819298747267321605, [579583, 524287, 262111, 252151, 131071, 59263, 31231, 6007, 127], [16777183])

/-- The root of chunk 265. -/
noncomputable def c265 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 6799923, 1, 134, 79041289734301942936309913962022416832878487187478371932349632374966684043182080, 49345115410475092476497914677678713414644830771740818241435235758973398329032055, [3399961, 1048573, 262111, 252151, 131071, 59263, 31231, 127], [6799921, 4194271])

/-- The root of chunk 266. -/
noncomputable def c266 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (3399962, 4194293, 1, 133, 23247697984360396656289074396132197016577975632515413975906093178384547840, 14513435716020005075498782097111911993886056567043215566718334639418922255, [1048573, 262111, 252151, 131071, 59263, 31231, 6007, 283, 127], [4194271])

/-- The root of chunk 267. -/
noncomputable def c267 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 113, 42287396947194680174830925170034585081817681174602092715704320, 26399911660928828070214971371089301297817260662176620900960005, [262111, 252151, 131071, 59263, 31231, 6007, 283, 127], [])

/-- The root of chunk 268. -/
noncomputable def c268 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 138, 49024181741671025605266244219576234909733442422409362877006867333120, 30605674427522437956267081255704565141799401956399521068628553350555, [579583, 524287, 252151, 131071, 59263, 31231, 8191, 6007, 127], [1048573, 1048447])

/-- The root of chunk 269. -/
noncomputable def c269 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 127, 84585119226326167743185188375759570501831386688399546704199680, 52806370144608171661810441741225269101749709629853741515242085, [524287, 252151, 131071, 59263, 31231, 8191, 6007, 283, 127], [1048573, 1048447])

/-- The root of chunk 270. -/
noncomputable def c270 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1398015, 1, 148, 18673779650919036726282157016746112756914554979786674647751362960202928981278720, 11657956916353059359881146379703677616853881442967256320790521864131114829310185, [699007, 579583, 524287, 524221, 131071, 59263, 31231, 6007, 733], [1048573])

/-- The root of chunk 271. -/
noncomputable def c271 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 2017215, 1, 146, 26944646622290657323552797427706497344130647244455969521263285531158950675742720, 16821429472855221967436153581571840010332003542950035544627687399147206443778185, [1008607, 579583, 524287, 524221, 131071, 59263, 31231, 6007, 127], [1048573])

/-- The root of chunk 272. -/
noncomputable def c272 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1008608, 1159167, 1, 141, 26714686600037534228910337244704084584031305764435706955787863601279139840, 16677882934438509714324958662364865612009438307437917389654927438682466455, [579583, 524287, 524221, 131071, 59263, 31231, 6007, 733, 127, 43], [1048573])

/-- The root of chunk 273. -/
noncomputable def c273 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1159167, 1, 141, 26714686600037534228910337244704084584031305764435706955787863601279139840, 16677882934438509714324958662364865612009438307437917389654927438682466455, [579583, 524287, 524221, 131071, 59263, 31231, 6007, 733, 127, 43], [1048573, 744727, 1008607])

/-- The root of chunk 274. -/
noncomputable def c274 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1398015, 1, 137, 32219280813340321206731305585982554309495353529059937209707933552691118080, 20114387268696734307046870559874388339295461466204592475608363019845500695, [699007, 524287, 524221, 131071, 59263, 31231, 6007, 733, 283], [1048573])

/-- The root of chunk 275. -/
noncomputable def c275 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (699008, 1048575, 1, 130, 46092864192312993852332599320726736045217441758978348187299621109760, 28775659283378756302936695283272396899166190705106805047171720769385, [524287, 524221, 131071, 59263, 31231, 6007, 733, 283, 127, 43], [1048573, 744727, 1008607])

/-- The root of chunk 276. -/
noncomputable def c276 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 140, 50960636142774500553029703531526880947444605080358525502149592350720, 31814602876341294443230924862538634682718621168243770069598370608355, [579583, 524287, 262111, 131071, 59263, 31231, 6007, 733, 127, 43], [1048573, 744727, 1008607, 699007])

/-- The root of chunk 277. -/
noncomputable def c277 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 129, 87926230093954457944024858401071942889114615103865057527726080, 54892229199857991768617997530187453190860707039792005751718685, [524287, 262111, 131071, 59263, 31231, 6007, 733, 283, 127, 43], [1048573, 744727, 1008607, 699007])

/-- The root of chunk 278. -/
noncomputable def c278 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 110, 167705974758061328781175343324798475054005842406969180160, 104698818013526926604356006405246464609766610729985686755, [262111, 131071, 59263, 31231, 6007, 733, 283, 127, 43], [524221])

/-- The root of chunk 279. -/
noncomputable def c279 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1159167, 1, 135, 194423132640911139333680653810305827079434001802124761560514560, 121378358315146233630907992654023046277030041349824196884519805, [579583, 524287, 131071, 59263, 31231, 8191, 6007, 733, 127, 43], [1048573, 1048447, 744727, 1008607, 699007])

/-- The root of chunk 280. -/
noncomputable def c280 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (579584, 1048575, 1, 124, 335452898356254036228882532661884777839681567817822371840, 209423599924680733615216444674918081236043916660468296835, [524287, 131071, 59263, 31231, 8191, 6007, 733, 283, 127, 43], [1048573, 1048447, 744727, 1008607, 699007])

/-- The root of chunk 281. -/
noncomputable def c281 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 105, 639825627052791664560093941997308307341921935687680, 399444578875083176991259452694646407856849238414205, [131071, 59263, 31231, 8191, 6007, 733, 283, 127, 43], [])

/-- The root of chunk 282. -/
noncomputable def c282 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 93, 1279495046677103643655207392309558678085371722465280, 798794683900534264668431662268895977064084433093405, [262111, 59263, 31231, 6007, 733, 283, 127, 43], [524221])

/-- The root of chunk 283. -/
noncomputable def c283 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 474105, 1, 88, 4881482139990170780640365158060518702254653440, 3047543536519010131846552270865762890775604355, [59263, 31231, 8191, 6007, 733, 283, 127, 43], [])

/-- The root of chunk 284. -/
noncomputable def c284 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (252152, 504303, 1, 102, 195683063886167472360060671712948920879091214217568583680, 122165254525084711657331543088484351000131250055208891085, [252151, 131071, 71881, 31231, 8191, 6007, 463], [262111])

/-- The root of chunk 285. -/
noncomputable def c285 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (252152, 262143, 1, 99, 776051999929278658745759191729389102125270528163840, 484492445102675427253239301404651780084676444095835, [131071, 71881, 31231, 8191, 6007, 733, 463, 43], [262111])

/-- The root of chunk 286. -/
noncomputable def c286 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 82, 5920806884226063985792230161509621445657886720, 3696412212485411931344380537301552441689438885, [71881, 31231, 8191, 6007, 733, 463, 43], [131071])

/-- The root of chunk 287. -/
noncomputable def c287 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (252152, 504303, 1, 101, 2722281849227448768259935334478018431305350633226240, 1699548622377049730211482075770848360486515909005285, [252151, 131071, 31231, 8191, 6007, 463, 283, 127], [262111])

/-- The root of chunk 288. -/
noncomputable def c288 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 104, 1483449674332148115151277349291517720534574964873552199680, 926131297400892614134655856668827209628207523133891748585, [524221, 131071, 31231, 6007, 733, 463, 283, 127, 43], [524287, 678757, 579583, 744727, 1008607, 699007])

/-- The root of chunk 289. -/
noncomputable def c289 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 103, 2829811939087157950546290215388743167082981952061440, 1766681032238106855953225560725013323823745182153885, [262111, 131071, 31231, 6007, 733, 463, 283, 127, 43], [])

/-- The root of chunk 290. -/
noncomputable def c290 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (252152, 262143, 1, 98, 10796193761014978141200289248064732507794309120, 6740201793278827885717217364876000335063180035, [131071, 31231, 8191, 6007, 733, 463, 283, 127, 43], [262111])

/-- The root of chunk 291. -/
noncomputable def c291 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 124925, 1, 81, 82368421638603043679811777100103244840960, 51424051035536677722129360154999964409085, [31231, 8191, 6007, 733, 463, 283, 127, 43], [])

/-- The root of chunk 292. -/
noncomputable def c292 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (31232, 62463, 1, 81, 82368421638603043679811777100103244840960, 51424051035536677722129360154999964409085, [31231, 8191, 6007, 733, 463, 283, 127, 43], [59263])

/-- The root of chunk 293. -/
noncomputable def c293 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 80, 11234973718838801743531977724503912825162301440, 7014199895889435730116295468672213581116237605, [71881, 59263, 8191, 6007, 733, 61, 43], [131071])

/-- The root of chunk 294. -/
noncomputable def c294 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 101, 5369684130317025127471034302151590517866478048378880, 3352400435897887566980116115566151087373654725432605, [262111, 131071, 59263, 6007, 733, 283, 127, 61, 43], [524221, 499711, 357703, 335743])

/-- The root of chunk 295. -/
noncomputable def c295 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 96, 20486220128483339669572680007598242422576906240, 12790002845732867247006482427544632187789351555, [131071, 59263, 8191, 6007, 733, 283, 127, 61, 43], [])

/-- The root of chunk 296. -/
noncomputable def c296 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 118527, 1, 79, 156297455814234464031773986874376239185920, 97580722247734947066906351729555982542205, [59263, 8191, 6007, 733, 283, 127, 61, 43], [])

/-- The root of chunk 297. -/
noncomputable def c297 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (31232, 32765, 1, 72, 2637308582178632289952989789321953280, 1646570748152050133589361856969036035, [8191, 6007, 733, 463, 283, 127, 61, 43], [])

/-- The root of chunk 298. -/
noncomputable def c298 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (8192, 16383, 1, 72, 2637308582178632289952989789321953280, 1646570748152050133589361856969036035, [8191, 6007, 733, 463, 283, 127, 61, 43], [16381, 15493])

/-- The root of chunk 299. -/
noncomputable def c299 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (8192, 12015, 1, 59, 321937082785477574457152073891840, 201021944591875245219065053957885, [6007, 733, 463, 283, 127, 61, 43], [])

/-- The root of chunk 300. -/
noncomputable def c300 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (16382, 32763, 1, 70, 7191143341086943104861830680537989120, 4490174034539492798123412115699979905, [16381, 751, 733, 463, 283, 127, 61, 43], [31231, 24337, 20983])

/-- The root of chunk 301. -/
noncomputable def c301 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (16382, 16383, 1, 69, 438966142173540660777794572124160, 274108664583327806490654545858005, [8191, 751, 733, 463, 283, 127, 61, 43], [])

/-- The root of chunk 302. -/
noncomputable def c302 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1952, 3903, 1, 60, 142503271205434585253349949440, 89071575181103765348429542585, [1951, 751, 463, 367, 283, 127, 43], [])

/-- The root of chunk 303. -/
noncomputable def c303 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (1952, 3005, 1, 55, 73003725002784111297822720, 45654318391134682392839335, [751, 463, 367, 283, 127, 61, 43], [])

/-- The root of chunk 304. -/
noncomputable def c304 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (488, 927, 1, 51, 97079421546255467151360, 60791369362363092400585, [463, 367, 283, 127, 61, 47, 43], [733, 751])

/-- The root of chunk 305. -/
noncomputable def c305 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 381507, 1, 89, 574264875900074691020108722234022776504683142840320, 358520431985253502078719688675114881514028849595685, [190753, 131071, 9973, 8191, 733, 487, 283], [262111, 275641])

/-- The root of chunk 306. -/
noncomputable def c306 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 262143, 1, 88, 3010499784539641061367566196431124781156270080, 1879500883263977510596004721682567936095520645, [131071, 9973, 8191, 751, 733, 487, 283, 127], [262111])

/-- The root of chunk 307. -/
noncomputable def c307 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (9974, 19947, 1, 71, 22968290592496040812435655185173986672640, 14339563162438506691762515901172402255995, [9973, 8191, 751, 733, 487, 283, 127], [16381, 15583])

/-- The root of chunk 308. -/
noncomputable def c308 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 381507, 1, 94, 14699032540402090194499048148159902683709687660900515840, 9176552909729155659711735386761747444982352403247872435, [190753, 131071, 16381, 15583, 4987, 733, 283], [])

/-- The root of chunk 309. -/
noncomputable def c309 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1489455, 1, 126, 17438096864707962932500872842205635100841952763894647935583869992960, 10886543776856598004980349437045803435523221816105361155107142414965, [744727, 579583, 524287, 131071, 16381, 15583, 4987, 751], [1048573])

/-- The root of chunk 310. -/
noncomputable def c310 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (744728, 1159167, 1, 123, 23415390403889692521968924012801499474763877232888582053560320, 14618167163076668369725213987200414964843790833560970872691795, [579583, 524287, 131071, 16381, 15583, 4987, 751, 733, 127], [1048573])

/-- The root of chunk 311. -/
noncomputable def c311 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 262143, 1, 93, 77057532426067553993620307559264302104855927848960, 48106991290984444070141677387835302432896742925395, [131071, 16381, 15583, 4987, 751, 733, 283, 127], [])

/-- The root of chunk 312. -/
noncomputable def c312 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (9974, 16383, 1, 70, 2302816381842394306440310325363343360, 1437838480140229288254538844998736815, [8191, 4987, 751, 733, 487, 283, 127], [16381, 15583])

/-- The root of chunk 313. -/
noncomputable def c313 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4988, 9975, 1, 57, 281105515361620398735389444014080, 175538820673938382157799883408465, [4987, 751, 733, 487, 283, 127], [8191, 9973, 6007])

/-- The root of chunk 314. -/
noncomputable def c314 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6008, 12015, 1, 65, 1863593860736679013078311480978309120, 1163565813499755019551902378121009595, [6007, 5503, 733, 487, 283, 127, 29], [8191])

/-- The root of chunk 315. -/
noncomputable def c315 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 524223, 1, 104, 20042355953890466523524667514934407920264607409803100160, 12512537936679653791302457653316669251503376445420101055, [262111, 131071, 15583, 14731, 5503, 751, 733, 283], [524221, 471391])

/-- The root of chunk 316. -/
noncomputable def c316 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (262112, 262143, 1, 99, 76464854542678192999651551683762696558206443847680, 47737553695494099031717316912745627812275625385505, [131071, 15583, 14731, 8191, 5503, 751, 733, 283], [])

/-- The root of chunk 317. -/
noncomputable def c317 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15584, 31167, 1, 82, 583380543080735725400173581571675846543933440, 364211409812194146925844137244284607672754655, [15583, 14731, 8191, 5503, 751, 733, 283], [16381])

/-- The root of chunk 318. -/
noncomputable def c318 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15584, 29463, 1, 77, 37434583103229961845493684649106509660160, 23372355118539058392212291422979182934785, [14731, 8191, 5503, 751, 733, 487, 283], [16381])

/-- The root of chunk 319. -/
noncomputable def c319 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6152192, 12304383, 1, 119, 13410212690701228082452283204139467449415188661156585820884765478978846720, 8371930317205913887162540302199376439093264438150740173944680905817038285, [6152191, 4194271, 85027, 71881, 16381, 15583, 5503], [])

/-- The root of chunk 320. -/
noncomputable def c320 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 82, 46631276483790644499001674871826479693403604910080, 29112254428906650897486112578484111525616466524305, [71881, 16381, 15583, 5503, 751, 733, 29], [131071, 85027])

/-- The root of chunk 321. -/
noncomputable def c321 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 381507, 1, 99, 16219622113547134007723087611762651237196896729269534720, 10126041841235120031159751320102245075142948721691005015, [190753, 131071, 16381, 15583, 5503, 733, 283, 29], [340111])

/-- The root of chunk 322. -/
noncomputable def c322 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190754, 262143, 1, 98, 85029001297729714751581029030912333357082403143680, 53084574508579786588728624556899472486110041371255, [131071, 16381, 15583, 5503, 751, 733, 283, 127, 29], [])

/-- The root of chunk 323. -/
noncomputable def c323 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 98, 85029001297729714751581029030912333357082403143680, 53084574508579786588728624556899472486110041371255, [131071, 16381, 15583, 5503, 751, 733, 283, 127, 29], [190753, 131311])

/-- The root of chunk 324. -/
noncomputable def c324 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262097, 1, 81, 648719797498548238766334755179690043312701440, 405006252401978977719927554965625290766912905, [16381, 15583, 5503, 751, 733, 283, 127, 29], [190753, 131311])

/-- The root of chunk 325. -/
noncomputable def c325 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 131049, 1, 81, 648719797498548238766334755179690043312701440, 405006252401978977719927554965625290766912905, [16381, 15583, 5503, 751, 733, 283, 127, 29], [85027])

/-- The root of chunk 326. -/
noncomputable def c326 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (6008, 11007, 1, 62, 310185396261098371018360765808640, 193701650324580492683852568357085, [5503, 751, 733, 487, 283, 127, 29], [8191])

/-- The root of chunk 327. -/
noncomputable def c327 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24338, 48675, 1, 79, 15498452120322250740809386476521622836690225725440, 9675617876641906106683945573334858452311376166215, [24337, 15583, 14731, 8191, 6007, 733], [48673])

/-- The root of chunk 328. -/
noncomputable def c328 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (24338, 31167, 1, 78, 636800563740744956069084825233035698771066880, 397568224376131244881618341345887268451796695, [15583, 14731, 8191, 6007, 733, 283, 43], [])

/-- The root of chunk 329. -/
noncomputable def c329 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (16382, 32763, 1, 74, 669408806160220987572109061022047665379082240, 417927554611140725303586603965024664346331365, [16381, 14731, 6007, 733, 487, 283, 43], [24337])

/-- The root of chunk 330. -/
noncomputable def c330 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (16382, 29463, 1, 73, 40862459172275728700531623795754344120320, 25512945156653484238055466941274932198665, [14731, 8191, 6007, 733, 487, 283, 43], [24337])

/-- The root of chunk 331. -/
noncomputable def c331 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 67096575, 1, 111, 317856002700697923781792635004579281666326216235540590351723507220480, 198435942952723139653513836252862923373315247378522988020266327878655, [33548287, 4194271, 24337, 15583, 6007, 733, 127, 29], [33554167, 49209343])

/-- The root of chunk 332. -/
noncomputable def c332 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190650368, 381300735, 1, 127, 2982577607662237701102041410239945749266593008246594131560711364899526559529707765760, 1862008519105902816223275433050139080994456290491888905004296200363589677004618603255, [190650367, 49209343, 33554167, 24337, 16381, 15583, 29], [])

/-- The root of chunk 333. -/
noncomputable def c333 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (190650368, 196837373, 1, 116, 15644226858572010210345051157939258471646868304217457013042384292169457336320, 9766613872324215437903014543109371937345687304613942363951999108208323968265, [49209343, 33554167, 24337, 16381, 15583, 733, 127, 29], [])

/-- The root of chunk 334. -/
noncomputable def c334 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (33548288, 33554169, 1, 100, 9474581913112762230424176488665510492408024404569931865128960, 5914935178440650029419202126560528213357517997223613474520065, [4194271, 24337, 16381, 15583, 6007, 733, 127, 29], [33554167])

/-- The root of chunk 335. -/
noncomputable def c335 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (28922042, 57844083, 1, 101, 6831254323633882692410830245119416358105771548433098469492100376746094755840, 4264718669007234020907678275045274162324419807123009364719464641899307750565, [28922041, 131071, 24337, 16381, 6007, 733, 127], [33548287, 49209343, 33292033])

/-- The root of chunk 336. -/
noncomputable def c336 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (28922042, 28922043, 1, 100, 236195436118718128284677487333688830066209417316837395834363990507520, 147455660857656415773274032598365867828083772065844501248008902341965, [14461021, 131071, 24337, 16381, 6007, 733, 127], [])

/-- The root of chunk 337. -/
noncomputable def c337 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 95, 2258933591601298683162221355378361368172599298416967680, 1410241536238514399622533242740044268326371375913386015, [131071, 24337, 16381, 15583, 6007, 733, 127, 29], [])

/-- The root of chunk 338. -/
noncomputable def c338 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (131072, 194697, 1, 78, 17234295590219869103715678065325632996922296893440, 10759371151807145742555815113488447241009615978465, [24337, 16381, 15583, 6007, 733, 127, 29], [])

/-- The root of chunk 339. -/
noncomputable def c339 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 143763, 1, 78, 50901291626928450608648630565031520711840272220160, 31778541223776531335853003499719072857419246667545, [71881, 16381, 15583, 6007, 733, 43, 29], [131071, 85027])

/-- The root of chunk 340. -/
noncomputable def c340 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (71882, 131049, 1, 77, 708122918490421115281275292354574451348602880, 442099320039739727269417558182538819123540945, [16381, 15583, 6007, 733, 283, 127, 43, 29], [85027])

/-- The root of chunk 341. -/
noncomputable def c341 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15584, 31167, 1, 76, 43225669545258278310418464922144698531840, 26988542826429383265332858688879727679845, [15583, 8191, 6007, 733, 283, 127, 43, 29], [16381, 24337])

/-- The root of chunk 342. -/
noncomputable def c342 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (15584, 16383, 1, 71, 2773721095049940856674696157735157760, 1731922147624294632954685149770886715, [8191, 6007, 733, 487, 283, 127, 43, 29], [16381])

/-- The root of chunk 343. -/
noncomputable def c343 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4988, 6009, 1, 55, 56356358332321651711184732160, 35199282268686260709404428195, [751, 733, 487, 283, 127, 43, 29], [6007, 5503])

/-- The root of chunk 344. -/
noncomputable def c344 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (488, 975, 1, 50, 102100770936579025797120, 63942541856308479479665, [487, 367, 283, 127, 47, 43, 29], [733, 751])

/-- The root of chunk 345. -/
noncomputable def c345 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (488, 735, 1, 47, 209222891263481610240, 131298853914391128295, [367, 283, 127, 61, 47, 43, 29], [733])

/-- The root of chunk 346. -/
noncomputable def cRoot : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  (4, 7, 8, 12, 1, 1, [], [5])

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Every chunk is evaluated by the kernel, with the roots of its sub-chunks as an oracle. -/
theorem evalAll :
    runF 65525 [] c0 = true ∧
    runF 14260474216445 [] c1 = true ∧
    runF 393397274405 [] c2 = true ∧
    runF 424750452609 [c1, c2] c3 = true ∧
    runF 26755049946348545 [] c4 = true ∧
    runF 4398012891135 [] c5 = true ∧
    runF 2046820083 [] c6 = true ∧
    runF 549751619577 [c5, c6] c7 = true ∧
    runF 68719476705 [] c8 = true ∧
    runF 1611961954013 [] c9 = true ∧
    runF 111409922033 [] c10 = true ∧
    runF 88966166273 [c9, c10] c11 = true ∧
    runF 46162509809 [] c12 = true ∧
    runF 268433337 [] c13 = true ∧
    runF 17179869177 [c12, c13] c14 = true ∧
    runF 1477200313857 [c4, c7, c8, c11, c14] c15 = true ∧
    runF 1550747337053 [] c16 = true ∧
    runF 34359738353 [] c17 = true ∧
    runF 11540627453 [] c18 = true ∧
    runF 8589934589 [] c19 = true ∧
    runF 1023408113 [] c20 = true ∧
    runF 750442433 [] c21 = true ∧
    runF 15990783 [] c22 = true ∧
    runF 196837373 [c3, c15, c16, c17, c18, c19, c20, c21, c22] c23 = true ∧
    runF 75967086465 [] c24 = true ∧
    runF 8589934589 [] c25 = true ∧
    runF 31812696997377 [] c26 = true ∧
    runF 127266073104449 [] c27 = true ∧
    runF 22350594555005 [c26, c27] c28 = true ∧
    runF 768606207 [c25, c28] c29 = true ∧
    runF 588857213 [] c30 = true ∧
    runF 67108733 [] c31 = true ∧
    runF 4294967295 [c30, c31] c32 = true ∧
    runF 787480425 [] c33 = true ∧
    runF 6451040874465 [] c34 = true ∧
    runF 1741070265 [c24, c29, c32, c33, c34] c35 = true ∧
    runF 144807903225 [] c36 = true ∧
    runF 536866809 [c36] c37 = true ∧
    runF 353274555 [] c38 = true ∧
    runF 536866673 [] c39 = true ∧
    runF 18546653 [] c40 = true ∧
    runF 296746433 [] c41 = true ∧
    runF 274875744255 [] c42 = true ∧
    runF 4397484474353 [] c43 = true ∧
    runF 1073733615 [] c44 = true ∧
    runF 77790313381377 [c43, c44] c45 = true ∧
    runF 393740223 [] c46 = true ∧
    runF 98435057 [c41, c42, c45, c46] c47 = true ∧
    runF 49217529 [] c48 = true ∧
    runF 24608765 [] c49 = true ∧
    runF 67108335 [c48, c49] c50 = true ∧
    runF 67108335 [] c51 = true ∧
    runF 16777085 [] c52 = true ∧
    runF 67108335 [] c53 = true ∧
    runF 24608765 [] c54 = true ∧
    runF 12304383 [] c55 = true ∧
    runF 12304383 [] c56 = true ∧
    runF 12304383 [c53, c54, c55, c56] c57 = true ∧
    runF 9273327 [] c58 = true ∧
    runF 24608765 [c47, c50, c51, c52, c57, c58] c59 = true ∧
    runF 12304383 [] c60 = true ∧
    runF 8388543 [] c61 = true ∧
    runF 5591045 [] c62 = true ∧
    runF 5591043 [] c63 = true ∧
    runF 5591043 [c60, c61, c62, c63] c64 = true ∧
    runF 33554169 [c37, c38, c39, c40, c59, c64] c65 = true ∧
    runF 4194293 [] c66 = true ∧
    runF 2795523 [] c67 = true ∧
    runF 10860105 [c66, c67] c68 = true ∧
    runF 347524089 [c65, c68] c69 = true ∧
    runF 16777085 [] c70 = true ∧
    runF 2097149 [] c71 = true ∧
    runF 3074424825 [c70, c71] c72 = true ∧
    runF 9273327 [] c73 = true ∧
    runF 5957817 [] c74 = true ∧
    runF 4194293 [c73, c74] c75 = true ∧
    runF 2978909 [] c76 = true ∧
    runF 2978909 [] c77 = true ∧
    runF 2318333 [] c78 = true ∧
    runF 2795523 [c77, c78] c79 = true ∧
    runF 2097149 [] c80 = true ∧
    runF 2097147 [] c81 = true ∧
    runF 1489455 [] c82 = true ∧
    runF 4194293 [c75, c76, c79, c80, c81, c82] c83 = true ∧
    runF 4194293 [] c84 = true ∧
    runF 2097149 [] c85 = true ∧
    runF 2097147 [] c86 = true ∧
    runF 1159167 [] c87 = true ∧
    runF 1357515 [] c88 = true ∧
    runF 1357515 [c87, c88] c89 = true ∧
    runF 287525 [c35, c69, c72, c83, c84, c85, c86, c89] c90 = true ∧
    runF 8979490383 [] c91 = true ∧
    runF 1099376361465 [] c92 = true ∧
    runF 274877906817 [] c93 = true ∧
    runF 4294967295 [] c94 = true ∧
    runF 2780192697 [c92, c93, c94] c95 = true ∧
    runF 1215473383425 [] c96 = true ∧
    runF 68719476705 [] c97 = true ∧
    runF 9646072139769 [] c98 = true ∧
    runF 1090721939393 [c98] c99 = true ∧
    runF 272730423233 [] c100 = true ∧
    runF 399973531617 [] c101 = true ∧
    runF 59229569009 [] c102 = true ∧
    runF 3790694514687 [c99, c100, c101, c102] c103 = true ∧
    runF 236918276033 [] c104 = true ∧
    runF 2147090369 [] c105 = true ∧
    runF 1057597938689 [] c106 = true ∧
    runF 2095943763905 [] c107 = true ∧
    runF 8793207341009 [] c108 = true ∧
    runF 562948342546425 [] c109 = true ∧
    runF 6449967136767 [c108, c109] c110 = true ∧
    runF 51599737094129 [c107, c110] c111 = true ∧
    runF 8589934589 [] c112 = true ∧
    runF 574724758685 [] c113 = true ∧
    runF 2355429369 [] c114 = true ∧
    runF 1099150917377 [c111, c112, c113, c114] c115 = true ∧
    runF 493258276833 [] c116 = true ∧
    runF 261992970495 [] c117 = true ∧
    runF 787349489 [] c118 = true ∧
    runF 196837373 [] c119 = true ∧
    runF 268434929 [] c120 = true ∧
    runF 67108733 [] c121 = true ∧
    runF 123314569089 [c116, c117, c118, c119, c120, c121] c122 = true ∧
    runF 393674745 [c115, c122] c123 = true ∧
    runF 34359738353 [] c124 = true ∧
    runF 173762045 [] c125 = true ∧
    runF 17179869177 [c124, c125] c126 = true ∧
    runF 1215473646585 [] c127 = true ∧
    runF 8589934589 [] c128 = true ∧
    runF 393674745 [] c129 = true ∧
    runF 3946066198013 [c128, c129] c130 = true ∧
    runF 549755813633 [] c131 = true ∧
    runF 134193149 [] c132 = true ∧
    runF 1782558490097 [c131, c132] c133 = true ∧
    runF 2181443878785 [] c134 = true ∧
    runF 1049338585017 [] c135 = true ∧
    runF 261992474609 [c134, c135] c136 = true ∧
    runF 196837373 [] c137 = true ∧
    runF 17894322345 [] c138 = true ∧
    runF 130996237305 [] c139 = true ∧
    runF 45550547942457 [] c140 = true ∧
    runF 288563591153 [] c141 = true ∧
    runF 177932333049 [] c142 = true ∧
    runF 261992474609 [] c143 = true ∧
    runF 511704057 [] c144 = true ∧
    runF 381300735 [] c145 = true ∧
    runF 9495885809 [c138, c139, c140, c141, c142, c143, c144, c145] c146 = true ∧
    runF 268386297 [] c147 = true ∧
    runF 134193149 [c136, c137, c146, c147] c148 = true ∧
    runF 45810120689 [] c149 = true ∧
    runF 8589934589 [] c150 = true ∧
    runF 7130233438193 [] c151 = true ∧
    runF 30106095 [] c152 = true ∧
    runF 695048175 [c149, c150, c151, c152] c153 = true ∧
    runF 22905060345 [c148, c153] c154 = true ∧
    runF 6553166610955257 [] c155 = true ∧
    runF 17045651453 [] c156 = true ∧
    runF 70368542851065 [c155, c156] c157 = true ∧
    runF 34359738353 [] c158 = true ∧
    runF 1215473646585 [c157, c158] c159 = true ∧
    runF 9723789172673 [] c160 = true ∧
    runF 98418687 [c159, c160] c161 = true ∧
    runF 67108733 [] c162 = true ∧
    runF 34359738353 [c161, c162] c163 = true ∧
    runF 134193149 [] c164 = true ∧
    runF 30106095 [] c165 = true ∧
    runF 98418687 [c164, c165] c166 = true ∧
    runF 27852480509 [] c167 = true ∧
    runF 31981563 [] c168 = true ∧
    runF 17677305 [] c169 = true ∧
    runF 15990783 [] c170 = true ∧
    runF 23451327 [c163, c166, c167, c168, c169, c170] c171 = true ∧
    runF 4457156782337 [] c172 = true ∧
    runF 323433399859455 [] c173 = true ∧
    runF 8589934589 [c172, c173] c174 = true ∧
    runF 17179869177 [] c175 = true ∧
    runF 85945853 [] c176 = true ∧
    runF 31568529717233 [] c177 = true ∧
    runF 2750267249 [] c178 = true ∧
    runF 173762045 [c177, c178] c179 = true ∧
    runF 1125758172921855 [] c180 = true ∧
    runF 5693834641407 [] c181 = true ∧
    runF 8589934589 [] c182 = true ∧
    runF 35184271425533 [c181, c182] c183 = true ∧
    runF 11265094647807 [] c184 = true ∧
    runF 18843435005 [] c185 = true ∧
    runF 274877906817 [] c186 = true ∧
    runF 18843434943 [] c187 = true ∧
    runF 1099373215743 [] c188 = true ∧
    runF 4294967295 [] c189 = true ∧
    runF 2199023254529 [c184, c185, c186, c187, c188, c189] c190 = true ∧
    runF 17179869177 [c183, c190] c191 = true ∧
    runF 5457561725 [] c192 = true ∧
    runF 1177714685 [] c193 = true ∧
    runF 549685559427 [] c194 = true ∧
    runF 17179869177 [] c195 = true ∧
    runF 481697535 [] c196 = true ∧
    runF 8589934589 [c195, c196] c197 = true ∧
    runF 268433337 [] c198 = true ∧
    runF 98418687 [] c199 = true ∧
    runF 68718934017 [] c200 = true ∧
    runF 2750267249 [] c201 = true ∧
    runF 8589934589 [c180, c191, c192, c193, c194, c197, c198, c199, c200, c201] c202 = true ∧
    runF 516276756977 [] c203 = true ∧
    runF 393674745 [] c204 = true ∧
    runF 268433337 [c203, c204] c205 = true ∧
    runF 8589934589 [] c206 = true ∧
    runF 311122758017885 [] c207 = true ∧
    runF 180219263825405 [] c208 = true ∧
    runF 4747943933 [] c209 = true ∧
    runF 343783407 [] c210 = true ∧
    runF 67108335 [] c211 = true ∧
    runF 137438953409 [c208, c209, c210, c211] c212 = true ∧
    runF 85945853 [] c213 = true ∧
    runF 134217465 [c206, c207, c212, c213] c214 = true ∧
    runF 10915123445 [] c215 = true ∧
    runF 171891705 [] c216 = true ∧
    runF 85945853 [] c217 = true ∧
    runF 30106095 [] c218 = true ∧
    runF 85945853 [c205, c214, c215, c216, c217, c218] c219 = true ∧
    runF 42972927 [] c220 = true ∧
    runF 268433405 [] c221 = true ∧
    runF 27199685 [] c222 = true ∧
    runF 10860105 [c221, c222] c223 = true ∧
    runF 18546653 [] c224 = true ∧
    runF 9273327 [] c225 = true ∧
    runF 4193789 [] c226 = true ∧
    runF 18546653 [] c227 = true ∧
    runF 5430053 [] c228 = true ∧
    runF 4194293 [c179, c202, c219, c220, c223, c224, c225, c226, c227, c228] c229 = true ∧
    runF 24998345727 [] c230 = true ∧
    runF 261992474609 [] c231 = true ∧
    runF 246629138429 [] c232 = true ∧
    runF 134217465 [] c233 = true ∧
    runF 68719476705 [c232, c233] c234 = true ∧
    runF 353083959293 [] c235 = true ∧
    runF 17179869177 [] c236 = true ∧
    runF 13065558949887 [c236] c237 = true ∧
    runF 127926015 [] c238 = true ∧
    runF 511704057 [c237, c238] c239 = true ∧
    runF 197807069 [] c240 = true ∧
    runF 63963129 [] c241 = true ∧
    runF 4294967295 [c231, c234, c235, c239, c240, c241] c242 = true ∧
    runF 68719476705 [] c243 = true ∧
    runF 134216703 [] c244 = true ∧
    runF 523985944545 [] c245 = true ∧
    runF 9133578729 [] c246 = true ∧
    runF 17179869177 [] c247 = true ∧
    runF 4566789363 [] c248 = true ∧
    runF 1047971883005 [c245, c246, c247, c248] c249 = true ∧
    runF 2283394685 [] c250 = true ∧
    runF 281800383 [] c251 = true ∧
    runF 4400594421233 [c250, c251] c252 = true ∧
    runF 1073733617 [] c253 = true ∧
    runF 134217465 [] c254 = true ∧
    runF 1525200893 [c249, c252, c253, c254] c255 = true ∧
    runF 481689609 [] c256 = true ∧
    runF 17179869177 [] c257 = true ∧
    runF 11446493 [c243, c244, c255, c256, c257] c258 = true ∧
    runF 5723247 [] c259 = true ∧
    runF 2978909 [] c260 = true ∧
    runF 8388543 [c259, c260] c261 = true ∧
    runF 77790313381373 [] c262 = true ∧
    runF 16764904736697 [] c263 = true ∧
    runF 272730423233 [] c264 = true ∧
    runF 2147466689 [] c265 = true ∧
    runF 196837373 [] c266 = true ∧
    runF 33554367 [c263, c264, c265, c266] c267 = true ∧
    runF 48824895 [] c268 = true ∧
    runF 16137663 [] c269 = true ∧
    runF 2198742237177 [] c270 = true ∧
    runF 8589934589 [] c271 = true ∧
    runF 89473013 [] c272 = true ∧
    runF 196837373 [c271, c272] c273 = true ∧
    runF 67108335 [] c274 = true ∧
    runF 33554169 [] c275 = true ∧
    runF 37093305 [] c276 = true ∧
    runF 13599845 [] c277 = true ∧
    runF 18546653 [c270, c273, c274, c275, c276, c277] c278 = true ∧
    runF 9273327 [] c279 = true ∧
    runF 8388543 [] c280 = true ∧
    runF 4636665 [c279, c280] c281 = true ∧
    runF 4636665 [] c282 = true ∧
    runF 2978909 [] c283 = true ∧
    runF 16777169 [] c284 = true ∧
    runF 10860105 [] c285 = true ∧
    runF 4194293 [c284, c285] c286 = true ∧
    runF 2318333 [] c287 = true ∧
    runF 2715029 [] c288 = true ∧
    runF 2318333 [] c289 = true ∧
    runF 2097147 [c288, c289] c290 = true ∧
    runF 1489455 [c287, c290] c291 = true ∧
    runF 196837373 [c262, c267, c268, c269, c278, c281, c282, c283, c286, c291] c292 = true ∧
    runF 2097149 [] c293 = true ∧
    runF 1489455 [] c294 = true ∧
    runF 1159167 [] c295 = true ∧
    runF 1159167 [c294, c295] c296 = true ∧
    runF 1048575 [c293, c296] c297 = true ∧
    runF 4489747455 [c91, c95, c96, c97, c103, c104, c105, c106, c123, c126, c127, c130, c133, c154, c171, c174, c175, c176, c229, c230, c242, c258, c261, c292, c297] c298 = true ∧
    runF 524285 [] c299 = true ∧
    runF 763013 [] c300 = true ∧
    runF 262143 [] c301 = true ∧
    runF 65525 [] c302 = true ∧
    runF 32765 [] c303 = true ∧
    runF 2097149 [c23, c90, c298, c299, c300, c301, c302, c303] c304 = true ∧
    runF 2553087 [] c305 = true ∧
    runF 2205125 [] c306 = true ∧
    runF 5106173 [c305, c306] c307 = true ∧
    runF 147974659243889 [] c308 = true ∧
    runF 196870109 [] c309 = true ∧
    runF 24608765 [] c310 = true ∧
    runF 16777085 [c309, c310] c311 = true ∧
    runF 98435055 [c308, c311] c312 = true ∧
    runF 4194297 [c307, c312] c313 = true ∧
    runF 2097149 [] c314 = true ∧
    runF 4636665 [] c315 = true ∧
    runF 4193787 [] c316 = true ∧
    runF 2318333 [c315, c316] c317 = true ∧
    runF 2855765 [] c318 = true ∧
    runF 140736376733693 [] c319 = true ∧
    runF 255421107 [c319] c320 = true ∧
    runF 2553389 [] c321 = true ∧
    runF 2318333 [] c322 = true ∧
    runF 8388585 [c321, c322] c323 = true ∧
    runF 2100969 [] c324 = true ∧
    runF 9273327 [c323, c324] c325 = true ∧
    runF 525245 [c317, c318, c320, c325] c326 = true ∧
    runF 1127201409 [] c327 = true ∧
    runF 2097149 [] c328 = true ∧
    runF 17179869177 [] c329 = true ∧
    runF 1427883 [] c330 = true ∧
    runF 549751488509 [] c331 = true ∧
    runF 5920453033469 [] c332 = true ∧
    runF 91784366847 [] c333 = true ∧
    runF 356633276415 [c332, c333] c334 = true ∧
    runF 584549038593 [] c335 = true ∧
    runF 9133578725 [] c336 = true ∧
    runF 24998345727 [c331, c334, c335, c336] c337 = true ∧
    runF 16777169 [] c338 = true ∧
    runF 2097149 [] c339 = true ∧
    runF 1489455 [] c340 = true ∧
    runF 2097147 [c337, c338, c339, c340] c341 = true ∧
    runF 1048575 [] c342 = true ∧
    runF 389385 [c314, c326, c327, c328, c329, c330, c341, c342] c343 = true ∧
    runF 32763 [c313, c343] c344 = true ∧
    runF 24029 [] c345 = true ∧
    runF 927 [c0, c304, c344, c345] cRoot = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem d0 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c0 :=
  dead_of_run C 65525 []
    (fun _ h => absurd h List.not_mem_nil)
    c0 evalAll.1

theorem d1 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c1 :=
  dead_of_run C 14260474216445 []
    (fun _ h => absurd h List.not_mem_nil)
    c1 evalAll.2.1

theorem d2 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c2 :=
  dead_of_run C 393397274405 []
    (fun _ h => absurd h List.not_mem_nil)
    c2 evalAll.2.2.1

theorem d3 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c3 :=
  dead_of_run C 424750452609 [c1, c2]
    (List.forall_mem_cons.mpr ⟨d1 C, List.forall_mem_cons.mpr ⟨d2 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c3 evalAll.2.2.2.1

theorem d4 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c4 :=
  dead_of_run C 26755049946348545 []
    (fun _ h => absurd h List.not_mem_nil)
    c4 evalAll.2.2.2.2.1

theorem d5 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c5 :=
  dead_of_run C 4398012891135 []
    (fun _ h => absurd h List.not_mem_nil)
    c5 evalAll.2.2.2.2.2.1

theorem d6 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c6 :=
  dead_of_run C 2046820083 []
    (fun _ h => absurd h List.not_mem_nil)
    c6 evalAll.2.2.2.2.2.2.1

theorem d7 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c7 :=
  dead_of_run C 549751619577 [c5, c6]
    (List.forall_mem_cons.mpr ⟨d5 C, List.forall_mem_cons.mpr ⟨d6 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c7 evalAll.2.2.2.2.2.2.2.1

theorem d8 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c8 :=
  dead_of_run C 68719476705 []
    (fun _ h => absurd h List.not_mem_nil)
    c8 evalAll.2.2.2.2.2.2.2.2.1

theorem d9 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c9 :=
  dead_of_run C 1611961954013 []
    (fun _ h => absurd h List.not_mem_nil)
    c9 evalAll.2.2.2.2.2.2.2.2.2.1

theorem d10 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c10 :=
  dead_of_run C 111409922033 []
    (fun _ h => absurd h List.not_mem_nil)
    c10 evalAll.2.2.2.2.2.2.2.2.2.2.1

theorem d11 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c11 :=
  dead_of_run C 88966166273 [c9, c10]
    (List.forall_mem_cons.mpr ⟨d9 C, List.forall_mem_cons.mpr ⟨d10 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c11 evalAll.2.2.2.2.2.2.2.2.2.2.2.1

theorem d12 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c12 :=
  dead_of_run C 46162509809 []
    (fun _ h => absurd h List.not_mem_nil)
    c12 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d13 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c13 :=
  dead_of_run C 268433337 []
    (fun _ h => absurd h List.not_mem_nil)
    c13 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d14 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c14 :=
  dead_of_run C 17179869177 [c12, c13]
    (List.forall_mem_cons.mpr ⟨d12 C, List.forall_mem_cons.mpr ⟨d13 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c14 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d15 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c15 :=
  dead_of_run C 1477200313857 [c4, c7, c8, c11, c14]
    (List.forall_mem_cons.mpr ⟨d4 C, List.forall_mem_cons.mpr ⟨d7 C, List.forall_mem_cons.mpr ⟨d8 C, List.forall_mem_cons.mpr ⟨d11 C, List.forall_mem_cons.mpr ⟨d14 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩)
    c15 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d16 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c16 :=
  dead_of_run C 1550747337053 []
    (fun _ h => absurd h List.not_mem_nil)
    c16 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d17 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c17 :=
  dead_of_run C 34359738353 []
    (fun _ h => absurd h List.not_mem_nil)
    c17 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d18 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c18 :=
  dead_of_run C 11540627453 []
    (fun _ h => absurd h List.not_mem_nil)
    c18 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d19 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c19 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c19 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d20 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c20 :=
  dead_of_run C 1023408113 []
    (fun _ h => absurd h List.not_mem_nil)
    c20 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d21 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c21 :=
  dead_of_run C 750442433 []
    (fun _ h => absurd h List.not_mem_nil)
    c21 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d22 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c22 :=
  dead_of_run C 15990783 []
    (fun _ h => absurd h List.not_mem_nil)
    c22 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d23 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c23 :=
  dead_of_run C 196837373 [c3, c15, c16, c17, c18, c19, c20, c21, c22]
    (List.forall_mem_cons.mpr ⟨d3 C, List.forall_mem_cons.mpr ⟨d15 C, List.forall_mem_cons.mpr ⟨d16 C, List.forall_mem_cons.mpr ⟨d17 C, List.forall_mem_cons.mpr ⟨d18 C, List.forall_mem_cons.mpr ⟨d19 C, List.forall_mem_cons.mpr ⟨d20 C, List.forall_mem_cons.mpr ⟨d21 C, List.forall_mem_cons.mpr ⟨d22 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c23 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d24 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c24 :=
  dead_of_run C 75967086465 []
    (fun _ h => absurd h List.not_mem_nil)
    c24 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d25 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c25 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c25 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d26 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c26 :=
  dead_of_run C 31812696997377 []
    (fun _ h => absurd h List.not_mem_nil)
    c26 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d27 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c27 :=
  dead_of_run C 127266073104449 []
    (fun _ h => absurd h List.not_mem_nil)
    c27 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d28 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c28 :=
  dead_of_run C 22350594555005 [c26, c27]
    (List.forall_mem_cons.mpr ⟨d26 C, List.forall_mem_cons.mpr ⟨d27 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c28 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d29 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c29 :=
  dead_of_run C 768606207 [c25, c28]
    (List.forall_mem_cons.mpr ⟨d25 C, List.forall_mem_cons.mpr ⟨d28 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c29 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d30 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c30 :=
  dead_of_run C 588857213 []
    (fun _ h => absurd h List.not_mem_nil)
    c30 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d31 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c31 :=
  dead_of_run C 67108733 []
    (fun _ h => absurd h List.not_mem_nil)
    c31 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d32 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c32 :=
  dead_of_run C 4294967295 [c30, c31]
    (List.forall_mem_cons.mpr ⟨d30 C, List.forall_mem_cons.mpr ⟨d31 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c32 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d33 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c33 :=
  dead_of_run C 787480425 []
    (fun _ h => absurd h List.not_mem_nil)
    c33 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d34 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c34 :=
  dead_of_run C 6451040874465 []
    (fun _ h => absurd h List.not_mem_nil)
    c34 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d35 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c35 :=
  dead_of_run C 1741070265 [c24, c29, c32, c33, c34]
    (List.forall_mem_cons.mpr ⟨d24 C, List.forall_mem_cons.mpr ⟨d29 C, List.forall_mem_cons.mpr ⟨d32 C, List.forall_mem_cons.mpr ⟨d33 C, List.forall_mem_cons.mpr ⟨d34 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩)
    c35 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d36 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c36 :=
  dead_of_run C 144807903225 []
    (fun _ h => absurd h List.not_mem_nil)
    c36 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d37 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c37 :=
  dead_of_run C 536866809 [c36]
    (List.forall_mem_cons.mpr ⟨d36 C, fun _ h => absurd h List.not_mem_nil⟩)
    c37 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d38 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c38 :=
  dead_of_run C 353274555 []
    (fun _ h => absurd h List.not_mem_nil)
    c38 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d39 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c39 :=
  dead_of_run C 536866673 []
    (fun _ h => absurd h List.not_mem_nil)
    c39 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d40 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c40 :=
  dead_of_run C 18546653 []
    (fun _ h => absurd h List.not_mem_nil)
    c40 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d41 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c41 :=
  dead_of_run C 296746433 []
    (fun _ h => absurd h List.not_mem_nil)
    c41 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d42 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c42 :=
  dead_of_run C 274875744255 []
    (fun _ h => absurd h List.not_mem_nil)
    c42 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d43 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c43 :=
  dead_of_run C 4397484474353 []
    (fun _ h => absurd h List.not_mem_nil)
    c43 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d44 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c44 :=
  dead_of_run C 1073733615 []
    (fun _ h => absurd h List.not_mem_nil)
    c44 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d45 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c45 :=
  dead_of_run C 77790313381377 [c43, c44]
    (List.forall_mem_cons.mpr ⟨d43 C, List.forall_mem_cons.mpr ⟨d44 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c45 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d46 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c46 :=
  dead_of_run C 393740223 []
    (fun _ h => absurd h List.not_mem_nil)
    c46 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d47 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c47 :=
  dead_of_run C 98435057 [c41, c42, c45, c46]
    (List.forall_mem_cons.mpr ⟨d41 C, List.forall_mem_cons.mpr ⟨d42 C, List.forall_mem_cons.mpr ⟨d45 C, List.forall_mem_cons.mpr ⟨d46 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c47 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d48 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c48 :=
  dead_of_run C 49217529 []
    (fun _ h => absurd h List.not_mem_nil)
    c48 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d49 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c49 :=
  dead_of_run C 24608765 []
    (fun _ h => absurd h List.not_mem_nil)
    c49 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d50 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c50 :=
  dead_of_run C 67108335 [c48, c49]
    (List.forall_mem_cons.mpr ⟨d48 C, List.forall_mem_cons.mpr ⟨d49 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c50 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d51 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c51 :=
  dead_of_run C 67108335 []
    (fun _ h => absurd h List.not_mem_nil)
    c51 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d52 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c52 :=
  dead_of_run C 16777085 []
    (fun _ h => absurd h List.not_mem_nil)
    c52 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d53 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c53 :=
  dead_of_run C 67108335 []
    (fun _ h => absurd h List.not_mem_nil)
    c53 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d54 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c54 :=
  dead_of_run C 24608765 []
    (fun _ h => absurd h List.not_mem_nil)
    c54 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d55 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c55 :=
  dead_of_run C 12304383 []
    (fun _ h => absurd h List.not_mem_nil)
    c55 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d56 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c56 :=
  dead_of_run C 12304383 []
    (fun _ h => absurd h List.not_mem_nil)
    c56 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d57 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c57 :=
  dead_of_run C 12304383 [c53, c54, c55, c56]
    (List.forall_mem_cons.mpr ⟨d53 C, List.forall_mem_cons.mpr ⟨d54 C, List.forall_mem_cons.mpr ⟨d55 C, List.forall_mem_cons.mpr ⟨d56 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c57 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d58 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c58 :=
  dead_of_run C 9273327 []
    (fun _ h => absurd h List.not_mem_nil)
    c58 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d59 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c59 :=
  dead_of_run C 24608765 [c47, c50, c51, c52, c57, c58]
    (List.forall_mem_cons.mpr ⟨d47 C, List.forall_mem_cons.mpr ⟨d50 C, List.forall_mem_cons.mpr ⟨d51 C, List.forall_mem_cons.mpr ⟨d52 C, List.forall_mem_cons.mpr ⟨d57 C, List.forall_mem_cons.mpr ⟨d58 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c59 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d60 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c60 :=
  dead_of_run C 12304383 []
    (fun _ h => absurd h List.not_mem_nil)
    c60 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d61 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c61 :=
  dead_of_run C 8388543 []
    (fun _ h => absurd h List.not_mem_nil)
    c61 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d62 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c62 :=
  dead_of_run C 5591045 []
    (fun _ h => absurd h List.not_mem_nil)
    c62 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d63 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c63 :=
  dead_of_run C 5591043 []
    (fun _ h => absurd h List.not_mem_nil)
    c63 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d64 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c64 :=
  dead_of_run C 5591043 [c60, c61, c62, c63]
    (List.forall_mem_cons.mpr ⟨d60 C, List.forall_mem_cons.mpr ⟨d61 C, List.forall_mem_cons.mpr ⟨d62 C, List.forall_mem_cons.mpr ⟨d63 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c64 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d65 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c65 :=
  dead_of_run C 33554169 [c37, c38, c39, c40, c59, c64]
    (List.forall_mem_cons.mpr ⟨d37 C, List.forall_mem_cons.mpr ⟨d38 C, List.forall_mem_cons.mpr ⟨d39 C, List.forall_mem_cons.mpr ⟨d40 C, List.forall_mem_cons.mpr ⟨d59 C, List.forall_mem_cons.mpr ⟨d64 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c65 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d66 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c66 :=
  dead_of_run C 4194293 []
    (fun _ h => absurd h List.not_mem_nil)
    c66 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d67 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c67 :=
  dead_of_run C 2795523 []
    (fun _ h => absurd h List.not_mem_nil)
    c67 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d68 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c68 :=
  dead_of_run C 10860105 [c66, c67]
    (List.forall_mem_cons.mpr ⟨d66 C, List.forall_mem_cons.mpr ⟨d67 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c68 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d69 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c69 :=
  dead_of_run C 347524089 [c65, c68]
    (List.forall_mem_cons.mpr ⟨d65 C, List.forall_mem_cons.mpr ⟨d68 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c69 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d70 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c70 :=
  dead_of_run C 16777085 []
    (fun _ h => absurd h List.not_mem_nil)
    c70 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d71 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c71 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c71 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d72 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c72 :=
  dead_of_run C 3074424825 [c70, c71]
    (List.forall_mem_cons.mpr ⟨d70 C, List.forall_mem_cons.mpr ⟨d71 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c72 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d73 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c73 :=
  dead_of_run C 9273327 []
    (fun _ h => absurd h List.not_mem_nil)
    c73 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d74 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c74 :=
  dead_of_run C 5957817 []
    (fun _ h => absurd h List.not_mem_nil)
    c74 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d75 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c75 :=
  dead_of_run C 4194293 [c73, c74]
    (List.forall_mem_cons.mpr ⟨d73 C, List.forall_mem_cons.mpr ⟨d74 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c75 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d76 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c76 :=
  dead_of_run C 2978909 []
    (fun _ h => absurd h List.not_mem_nil)
    c76 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d77 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c77 :=
  dead_of_run C 2978909 []
    (fun _ h => absurd h List.not_mem_nil)
    c77 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d78 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c78 :=
  dead_of_run C 2318333 []
    (fun _ h => absurd h List.not_mem_nil)
    c78 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d79 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c79 :=
  dead_of_run C 2795523 [c77, c78]
    (List.forall_mem_cons.mpr ⟨d77 C, List.forall_mem_cons.mpr ⟨d78 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c79 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d80 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c80 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c80 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d81 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c81 :=
  dead_of_run C 2097147 []
    (fun _ h => absurd h List.not_mem_nil)
    c81 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d82 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c82 :=
  dead_of_run C 1489455 []
    (fun _ h => absurd h List.not_mem_nil)
    c82 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d83 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c83 :=
  dead_of_run C 4194293 [c75, c76, c79, c80, c81, c82]
    (List.forall_mem_cons.mpr ⟨d75 C, List.forall_mem_cons.mpr ⟨d76 C, List.forall_mem_cons.mpr ⟨d79 C, List.forall_mem_cons.mpr ⟨d80 C, List.forall_mem_cons.mpr ⟨d81 C, List.forall_mem_cons.mpr ⟨d82 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c83 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d84 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c84 :=
  dead_of_run C 4194293 []
    (fun _ h => absurd h List.not_mem_nil)
    c84 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d85 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c85 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c85 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d86 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c86 :=
  dead_of_run C 2097147 []
    (fun _ h => absurd h List.not_mem_nil)
    c86 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d87 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c87 :=
  dead_of_run C 1159167 []
    (fun _ h => absurd h List.not_mem_nil)
    c87 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d88 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c88 :=
  dead_of_run C 1357515 []
    (fun _ h => absurd h List.not_mem_nil)
    c88 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d89 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c89 :=
  dead_of_run C 1357515 [c87, c88]
    (List.forall_mem_cons.mpr ⟨d87 C, List.forall_mem_cons.mpr ⟨d88 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c89 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d90 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c90 :=
  dead_of_run C 287525 [c35, c69, c72, c83, c84, c85, c86, c89]
    (List.forall_mem_cons.mpr ⟨d35 C, List.forall_mem_cons.mpr ⟨d69 C, List.forall_mem_cons.mpr ⟨d72 C, List.forall_mem_cons.mpr ⟨d83 C, List.forall_mem_cons.mpr ⟨d84 C, List.forall_mem_cons.mpr ⟨d85 C, List.forall_mem_cons.mpr ⟨d86 C, List.forall_mem_cons.mpr ⟨d89 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩)
    c90 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d91 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c91 :=
  dead_of_run C 8979490383 []
    (fun _ h => absurd h List.not_mem_nil)
    c91 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d92 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c92 :=
  dead_of_run C 1099376361465 []
    (fun _ h => absurd h List.not_mem_nil)
    c92 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d93 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c93 :=
  dead_of_run C 274877906817 []
    (fun _ h => absurd h List.not_mem_nil)
    c93 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d94 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c94 :=
  dead_of_run C 4294967295 []
    (fun _ h => absurd h List.not_mem_nil)
    c94 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d95 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c95 :=
  dead_of_run C 2780192697 [c92, c93, c94]
    (List.forall_mem_cons.mpr ⟨d92 C, List.forall_mem_cons.mpr ⟨d93 C, List.forall_mem_cons.mpr ⟨d94 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩)
    c95 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d96 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c96 :=
  dead_of_run C 1215473383425 []
    (fun _ h => absurd h List.not_mem_nil)
    c96 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d97 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c97 :=
  dead_of_run C 68719476705 []
    (fun _ h => absurd h List.not_mem_nil)
    c97 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d98 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c98 :=
  dead_of_run C 9646072139769 []
    (fun _ h => absurd h List.not_mem_nil)
    c98 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d99 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c99 :=
  dead_of_run C 1090721939393 [c98]
    (List.forall_mem_cons.mpr ⟨d98 C, fun _ h => absurd h List.not_mem_nil⟩)
    c99 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d100 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c100 :=
  dead_of_run C 272730423233 []
    (fun _ h => absurd h List.not_mem_nil)
    c100 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d101 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c101 :=
  dead_of_run C 399973531617 []
    (fun _ h => absurd h List.not_mem_nil)
    c101 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d102 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c102 :=
  dead_of_run C 59229569009 []
    (fun _ h => absurd h List.not_mem_nil)
    c102 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d103 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c103 :=
  dead_of_run C 3790694514687 [c99, c100, c101, c102]
    (List.forall_mem_cons.mpr ⟨d99 C, List.forall_mem_cons.mpr ⟨d100 C, List.forall_mem_cons.mpr ⟨d101 C, List.forall_mem_cons.mpr ⟨d102 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c103 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d104 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c104 :=
  dead_of_run C 236918276033 []
    (fun _ h => absurd h List.not_mem_nil)
    c104 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d105 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c105 :=
  dead_of_run C 2147090369 []
    (fun _ h => absurd h List.not_mem_nil)
    c105 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d106 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c106 :=
  dead_of_run C 1057597938689 []
    (fun _ h => absurd h List.not_mem_nil)
    c106 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d107 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c107 :=
  dead_of_run C 2095943763905 []
    (fun _ h => absurd h List.not_mem_nil)
    c107 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d108 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c108 :=
  dead_of_run C 8793207341009 []
    (fun _ h => absurd h List.not_mem_nil)
    c108 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d109 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c109 :=
  dead_of_run C 562948342546425 []
    (fun _ h => absurd h List.not_mem_nil)
    c109 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d110 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c110 :=
  dead_of_run C 6449967136767 [c108, c109]
    (List.forall_mem_cons.mpr ⟨d108 C, List.forall_mem_cons.mpr ⟨d109 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c110 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d111 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c111 :=
  dead_of_run C 51599737094129 [c107, c110]
    (List.forall_mem_cons.mpr ⟨d107 C, List.forall_mem_cons.mpr ⟨d110 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c111 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d112 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c112 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c112 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d113 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c113 :=
  dead_of_run C 574724758685 []
    (fun _ h => absurd h List.not_mem_nil)
    c113 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d114 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c114 :=
  dead_of_run C 2355429369 []
    (fun _ h => absurd h List.not_mem_nil)
    c114 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d115 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c115 :=
  dead_of_run C 1099150917377 [c111, c112, c113, c114]
    (List.forall_mem_cons.mpr ⟨d111 C, List.forall_mem_cons.mpr ⟨d112 C, List.forall_mem_cons.mpr ⟨d113 C, List.forall_mem_cons.mpr ⟨d114 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c115 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d116 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c116 :=
  dead_of_run C 493258276833 []
    (fun _ h => absurd h List.not_mem_nil)
    c116 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d117 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c117 :=
  dead_of_run C 261992970495 []
    (fun _ h => absurd h List.not_mem_nil)
    c117 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d118 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c118 :=
  dead_of_run C 787349489 []
    (fun _ h => absurd h List.not_mem_nil)
    c118 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d119 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c119 :=
  dead_of_run C 196837373 []
    (fun _ h => absurd h List.not_mem_nil)
    c119 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d120 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c120 :=
  dead_of_run C 268434929 []
    (fun _ h => absurd h List.not_mem_nil)
    c120 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d121 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c121 :=
  dead_of_run C 67108733 []
    (fun _ h => absurd h List.not_mem_nil)
    c121 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d122 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c122 :=
  dead_of_run C 123314569089 [c116, c117, c118, c119, c120, c121]
    (List.forall_mem_cons.mpr ⟨d116 C, List.forall_mem_cons.mpr ⟨d117 C, List.forall_mem_cons.mpr ⟨d118 C, List.forall_mem_cons.mpr ⟨d119 C, List.forall_mem_cons.mpr ⟨d120 C, List.forall_mem_cons.mpr ⟨d121 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c122 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d123 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c123 :=
  dead_of_run C 393674745 [c115, c122]
    (List.forall_mem_cons.mpr ⟨d115 C, List.forall_mem_cons.mpr ⟨d122 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c123 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d124 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c124 :=
  dead_of_run C 34359738353 []
    (fun _ h => absurd h List.not_mem_nil)
    c124 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d125 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c125 :=
  dead_of_run C 173762045 []
    (fun _ h => absurd h List.not_mem_nil)
    c125 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d126 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c126 :=
  dead_of_run C 17179869177 [c124, c125]
    (List.forall_mem_cons.mpr ⟨d124 C, List.forall_mem_cons.mpr ⟨d125 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c126 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d127 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c127 :=
  dead_of_run C 1215473646585 []
    (fun _ h => absurd h List.not_mem_nil)
    c127 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d128 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c128 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c128 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d129 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c129 :=
  dead_of_run C 393674745 []
    (fun _ h => absurd h List.not_mem_nil)
    c129 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d130 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c130 :=
  dead_of_run C 3946066198013 [c128, c129]
    (List.forall_mem_cons.mpr ⟨d128 C, List.forall_mem_cons.mpr ⟨d129 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c130 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d131 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c131 :=
  dead_of_run C 549755813633 []
    (fun _ h => absurd h List.not_mem_nil)
    c131 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d132 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c132 :=
  dead_of_run C 134193149 []
    (fun _ h => absurd h List.not_mem_nil)
    c132 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d133 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c133 :=
  dead_of_run C 1782558490097 [c131, c132]
    (List.forall_mem_cons.mpr ⟨d131 C, List.forall_mem_cons.mpr ⟨d132 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c133 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d134 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c134 :=
  dead_of_run C 2181443878785 []
    (fun _ h => absurd h List.not_mem_nil)
    c134 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d135 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c135 :=
  dead_of_run C 1049338585017 []
    (fun _ h => absurd h List.not_mem_nil)
    c135 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d136 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c136 :=
  dead_of_run C 261992474609 [c134, c135]
    (List.forall_mem_cons.mpr ⟨d134 C, List.forall_mem_cons.mpr ⟨d135 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c136 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d137 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c137 :=
  dead_of_run C 196837373 []
    (fun _ h => absurd h List.not_mem_nil)
    c137 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d138 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c138 :=
  dead_of_run C 17894322345 []
    (fun _ h => absurd h List.not_mem_nil)
    c138 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d139 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c139 :=
  dead_of_run C 130996237305 []
    (fun _ h => absurd h List.not_mem_nil)
    c139 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d140 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c140 :=
  dead_of_run C 45550547942457 []
    (fun _ h => absurd h List.not_mem_nil)
    c140 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d141 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c141 :=
  dead_of_run C 288563591153 []
    (fun _ h => absurd h List.not_mem_nil)
    c141 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d142 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c142 :=
  dead_of_run C 177932333049 []
    (fun _ h => absurd h List.not_mem_nil)
    c142 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d143 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c143 :=
  dead_of_run C 261992474609 []
    (fun _ h => absurd h List.not_mem_nil)
    c143 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d144 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c144 :=
  dead_of_run C 511704057 []
    (fun _ h => absurd h List.not_mem_nil)
    c144 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d145 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c145 :=
  dead_of_run C 381300735 []
    (fun _ h => absurd h List.not_mem_nil)
    c145 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d146 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c146 :=
  dead_of_run C 9495885809 [c138, c139, c140, c141, c142, c143, c144, c145]
    (List.forall_mem_cons.mpr ⟨d138 C, List.forall_mem_cons.mpr ⟨d139 C, List.forall_mem_cons.mpr ⟨d140 C, List.forall_mem_cons.mpr ⟨d141 C, List.forall_mem_cons.mpr ⟨d142 C, List.forall_mem_cons.mpr ⟨d143 C, List.forall_mem_cons.mpr ⟨d144 C, List.forall_mem_cons.mpr ⟨d145 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩)
    c146 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d147 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c147 :=
  dead_of_run C 268386297 []
    (fun _ h => absurd h List.not_mem_nil)
    c147 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d148 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c148 :=
  dead_of_run C 134193149 [c136, c137, c146, c147]
    (List.forall_mem_cons.mpr ⟨d136 C, List.forall_mem_cons.mpr ⟨d137 C, List.forall_mem_cons.mpr ⟨d146 C, List.forall_mem_cons.mpr ⟨d147 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c148 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d149 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c149 :=
  dead_of_run C 45810120689 []
    (fun _ h => absurd h List.not_mem_nil)
    c149 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d150 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c150 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c150 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d151 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c151 :=
  dead_of_run C 7130233438193 []
    (fun _ h => absurd h List.not_mem_nil)
    c151 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d152 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c152 :=
  dead_of_run C 30106095 []
    (fun _ h => absurd h List.not_mem_nil)
    c152 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d153 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c153 :=
  dead_of_run C 695048175 [c149, c150, c151, c152]
    (List.forall_mem_cons.mpr ⟨d149 C, List.forall_mem_cons.mpr ⟨d150 C, List.forall_mem_cons.mpr ⟨d151 C, List.forall_mem_cons.mpr ⟨d152 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c153 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d154 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c154 :=
  dead_of_run C 22905060345 [c148, c153]
    (List.forall_mem_cons.mpr ⟨d148 C, List.forall_mem_cons.mpr ⟨d153 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c154 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d155 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c155 :=
  dead_of_run C 6553166610955257 []
    (fun _ h => absurd h List.not_mem_nil)
    c155 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d156 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c156 :=
  dead_of_run C 17045651453 []
    (fun _ h => absurd h List.not_mem_nil)
    c156 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d157 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c157 :=
  dead_of_run C 70368542851065 [c155, c156]
    (List.forall_mem_cons.mpr ⟨d155 C, List.forall_mem_cons.mpr ⟨d156 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c157 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d158 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c158 :=
  dead_of_run C 34359738353 []
    (fun _ h => absurd h List.not_mem_nil)
    c158 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d159 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c159 :=
  dead_of_run C 1215473646585 [c157, c158]
    (List.forall_mem_cons.mpr ⟨d157 C, List.forall_mem_cons.mpr ⟨d158 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c159 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d160 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c160 :=
  dead_of_run C 9723789172673 []
    (fun _ h => absurd h List.not_mem_nil)
    c160 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d161 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c161 :=
  dead_of_run C 98418687 [c159, c160]
    (List.forall_mem_cons.mpr ⟨d159 C, List.forall_mem_cons.mpr ⟨d160 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c161 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d162 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c162 :=
  dead_of_run C 67108733 []
    (fun _ h => absurd h List.not_mem_nil)
    c162 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d163 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c163 :=
  dead_of_run C 34359738353 [c161, c162]
    (List.forall_mem_cons.mpr ⟨d161 C, List.forall_mem_cons.mpr ⟨d162 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c163 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d164 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c164 :=
  dead_of_run C 134193149 []
    (fun _ h => absurd h List.not_mem_nil)
    c164 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d165 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c165 :=
  dead_of_run C 30106095 []
    (fun _ h => absurd h List.not_mem_nil)
    c165 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d166 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c166 :=
  dead_of_run C 98418687 [c164, c165]
    (List.forall_mem_cons.mpr ⟨d164 C, List.forall_mem_cons.mpr ⟨d165 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c166 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d167 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c167 :=
  dead_of_run C 27852480509 []
    (fun _ h => absurd h List.not_mem_nil)
    c167 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d168 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c168 :=
  dead_of_run C 31981563 []
    (fun _ h => absurd h List.not_mem_nil)
    c168 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d169 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c169 :=
  dead_of_run C 17677305 []
    (fun _ h => absurd h List.not_mem_nil)
    c169 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d170 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c170 :=
  dead_of_run C 15990783 []
    (fun _ h => absurd h List.not_mem_nil)
    c170 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d171 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c171 :=
  dead_of_run C 23451327 [c163, c166, c167, c168, c169, c170]
    (List.forall_mem_cons.mpr ⟨d163 C, List.forall_mem_cons.mpr ⟨d166 C, List.forall_mem_cons.mpr ⟨d167 C, List.forall_mem_cons.mpr ⟨d168 C, List.forall_mem_cons.mpr ⟨d169 C, List.forall_mem_cons.mpr ⟨d170 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c171 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d172 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c172 :=
  dead_of_run C 4457156782337 []
    (fun _ h => absurd h List.not_mem_nil)
    c172 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d173 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c173 :=
  dead_of_run C 323433399859455 []
    (fun _ h => absurd h List.not_mem_nil)
    c173 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d174 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c174 :=
  dead_of_run C 8589934589 [c172, c173]
    (List.forall_mem_cons.mpr ⟨d172 C, List.forall_mem_cons.mpr ⟨d173 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c174 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d175 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c175 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c175 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d176 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c176 :=
  dead_of_run C 85945853 []
    (fun _ h => absurd h List.not_mem_nil)
    c176 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d177 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c177 :=
  dead_of_run C 31568529717233 []
    (fun _ h => absurd h List.not_mem_nil)
    c177 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d178 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c178 :=
  dead_of_run C 2750267249 []
    (fun _ h => absurd h List.not_mem_nil)
    c178 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d179 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c179 :=
  dead_of_run C 173762045 [c177, c178]
    (List.forall_mem_cons.mpr ⟨d177 C, List.forall_mem_cons.mpr ⟨d178 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c179 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d180 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c180 :=
  dead_of_run C 1125758172921855 []
    (fun _ h => absurd h List.not_mem_nil)
    c180 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d181 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c181 :=
  dead_of_run C 5693834641407 []
    (fun _ h => absurd h List.not_mem_nil)
    c181 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d182 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c182 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c182 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d183 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c183 :=
  dead_of_run C 35184271425533 [c181, c182]
    (List.forall_mem_cons.mpr ⟨d181 C, List.forall_mem_cons.mpr ⟨d182 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c183 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d184 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c184 :=
  dead_of_run C 11265094647807 []
    (fun _ h => absurd h List.not_mem_nil)
    c184 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d185 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c185 :=
  dead_of_run C 18843435005 []
    (fun _ h => absurd h List.not_mem_nil)
    c185 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d186 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c186 :=
  dead_of_run C 274877906817 []
    (fun _ h => absurd h List.not_mem_nil)
    c186 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d187 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c187 :=
  dead_of_run C 18843434943 []
    (fun _ h => absurd h List.not_mem_nil)
    c187 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d188 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c188 :=
  dead_of_run C 1099373215743 []
    (fun _ h => absurd h List.not_mem_nil)
    c188 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d189 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c189 :=
  dead_of_run C 4294967295 []
    (fun _ h => absurd h List.not_mem_nil)
    c189 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d190 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c190 :=
  dead_of_run C 2199023254529 [c184, c185, c186, c187, c188, c189]
    (List.forall_mem_cons.mpr ⟨d184 C, List.forall_mem_cons.mpr ⟨d185 C, List.forall_mem_cons.mpr ⟨d186 C, List.forall_mem_cons.mpr ⟨d187 C, List.forall_mem_cons.mpr ⟨d188 C, List.forall_mem_cons.mpr ⟨d189 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c190 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d191 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c191 :=
  dead_of_run C 17179869177 [c183, c190]
    (List.forall_mem_cons.mpr ⟨d183 C, List.forall_mem_cons.mpr ⟨d190 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c191 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d192 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c192 :=
  dead_of_run C 5457561725 []
    (fun _ h => absurd h List.not_mem_nil)
    c192 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d193 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c193 :=
  dead_of_run C 1177714685 []
    (fun _ h => absurd h List.not_mem_nil)
    c193 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d194 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c194 :=
  dead_of_run C 549685559427 []
    (fun _ h => absurd h List.not_mem_nil)
    c194 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d195 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c195 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c195 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d196 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c196 :=
  dead_of_run C 481697535 []
    (fun _ h => absurd h List.not_mem_nil)
    c196 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d197 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c197 :=
  dead_of_run C 8589934589 [c195, c196]
    (List.forall_mem_cons.mpr ⟨d195 C, List.forall_mem_cons.mpr ⟨d196 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c197 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d198 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c198 :=
  dead_of_run C 268433337 []
    (fun _ h => absurd h List.not_mem_nil)
    c198 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d199 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c199 :=
  dead_of_run C 98418687 []
    (fun _ h => absurd h List.not_mem_nil)
    c199 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d200 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c200 :=
  dead_of_run C 68718934017 []
    (fun _ h => absurd h List.not_mem_nil)
    c200 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d201 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c201 :=
  dead_of_run C 2750267249 []
    (fun _ h => absurd h List.not_mem_nil)
    c201 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d202 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c202 :=
  dead_of_run C 8589934589 [c180, c191, c192, c193, c194, c197, c198, c199, c200, c201]
    (List.forall_mem_cons.mpr ⟨d180 C, List.forall_mem_cons.mpr ⟨d191 C, List.forall_mem_cons.mpr ⟨d192 C, List.forall_mem_cons.mpr ⟨d193 C, List.forall_mem_cons.mpr ⟨d194 C, List.forall_mem_cons.mpr ⟨d197 C, List.forall_mem_cons.mpr ⟨d198 C, List.forall_mem_cons.mpr ⟨d199 C, List.forall_mem_cons.mpr ⟨d200 C, List.forall_mem_cons.mpr ⟨d201 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c202 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d203 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c203 :=
  dead_of_run C 516276756977 []
    (fun _ h => absurd h List.not_mem_nil)
    c203 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d204 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c204 :=
  dead_of_run C 393674745 []
    (fun _ h => absurd h List.not_mem_nil)
    c204 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d205 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c205 :=
  dead_of_run C 268433337 [c203, c204]
    (List.forall_mem_cons.mpr ⟨d203 C, List.forall_mem_cons.mpr ⟨d204 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c205 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d206 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c206 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c206 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d207 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c207 :=
  dead_of_run C 311122758017885 []
    (fun _ h => absurd h List.not_mem_nil)
    c207 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d208 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c208 :=
  dead_of_run C 180219263825405 []
    (fun _ h => absurd h List.not_mem_nil)
    c208 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d209 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c209 :=
  dead_of_run C 4747943933 []
    (fun _ h => absurd h List.not_mem_nil)
    c209 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d210 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c210 :=
  dead_of_run C 343783407 []
    (fun _ h => absurd h List.not_mem_nil)
    c210 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d211 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c211 :=
  dead_of_run C 67108335 []
    (fun _ h => absurd h List.not_mem_nil)
    c211 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d212 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c212 :=
  dead_of_run C 137438953409 [c208, c209, c210, c211]
    (List.forall_mem_cons.mpr ⟨d208 C, List.forall_mem_cons.mpr ⟨d209 C, List.forall_mem_cons.mpr ⟨d210 C, List.forall_mem_cons.mpr ⟨d211 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c212 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d213 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c213 :=
  dead_of_run C 85945853 []
    (fun _ h => absurd h List.not_mem_nil)
    c213 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d214 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c214 :=
  dead_of_run C 134217465 [c206, c207, c212, c213]
    (List.forall_mem_cons.mpr ⟨d206 C, List.forall_mem_cons.mpr ⟨d207 C, List.forall_mem_cons.mpr ⟨d212 C, List.forall_mem_cons.mpr ⟨d213 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c214 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d215 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c215 :=
  dead_of_run C 10915123445 []
    (fun _ h => absurd h List.not_mem_nil)
    c215 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d216 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c216 :=
  dead_of_run C 171891705 []
    (fun _ h => absurd h List.not_mem_nil)
    c216 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d217 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c217 :=
  dead_of_run C 85945853 []
    (fun _ h => absurd h List.not_mem_nil)
    c217 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d218 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c218 :=
  dead_of_run C 30106095 []
    (fun _ h => absurd h List.not_mem_nil)
    c218 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d219 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c219 :=
  dead_of_run C 85945853 [c205, c214, c215, c216, c217, c218]
    (List.forall_mem_cons.mpr ⟨d205 C, List.forall_mem_cons.mpr ⟨d214 C, List.forall_mem_cons.mpr ⟨d215 C, List.forall_mem_cons.mpr ⟨d216 C, List.forall_mem_cons.mpr ⟨d217 C, List.forall_mem_cons.mpr ⟨d218 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c219 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d220 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c220 :=
  dead_of_run C 42972927 []
    (fun _ h => absurd h List.not_mem_nil)
    c220 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d221 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c221 :=
  dead_of_run C 268433405 []
    (fun _ h => absurd h List.not_mem_nil)
    c221 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d222 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c222 :=
  dead_of_run C 27199685 []
    (fun _ h => absurd h List.not_mem_nil)
    c222 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d223 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c223 :=
  dead_of_run C 10860105 [c221, c222]
    (List.forall_mem_cons.mpr ⟨d221 C, List.forall_mem_cons.mpr ⟨d222 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c223 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d224 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c224 :=
  dead_of_run C 18546653 []
    (fun _ h => absurd h List.not_mem_nil)
    c224 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d225 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c225 :=
  dead_of_run C 9273327 []
    (fun _ h => absurd h List.not_mem_nil)
    c225 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d226 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c226 :=
  dead_of_run C 4193789 []
    (fun _ h => absurd h List.not_mem_nil)
    c226 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d227 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c227 :=
  dead_of_run C 18546653 []
    (fun _ h => absurd h List.not_mem_nil)
    c227 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d228 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c228 :=
  dead_of_run C 5430053 []
    (fun _ h => absurd h List.not_mem_nil)
    c228 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d229 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c229 :=
  dead_of_run C 4194293 [c179, c202, c219, c220, c223, c224, c225, c226, c227, c228]
    (List.forall_mem_cons.mpr ⟨d179 C, List.forall_mem_cons.mpr ⟨d202 C, List.forall_mem_cons.mpr ⟨d219 C, List.forall_mem_cons.mpr ⟨d220 C, List.forall_mem_cons.mpr ⟨d223 C, List.forall_mem_cons.mpr ⟨d224 C, List.forall_mem_cons.mpr ⟨d225 C, List.forall_mem_cons.mpr ⟨d226 C, List.forall_mem_cons.mpr ⟨d227 C, List.forall_mem_cons.mpr ⟨d228 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c229 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d230 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c230 :=
  dead_of_run C 24998345727 []
    (fun _ h => absurd h List.not_mem_nil)
    c230 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d231 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c231 :=
  dead_of_run C 261992474609 []
    (fun _ h => absurd h List.not_mem_nil)
    c231 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d232 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c232 :=
  dead_of_run C 246629138429 []
    (fun _ h => absurd h List.not_mem_nil)
    c232 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d233 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c233 :=
  dead_of_run C 134217465 []
    (fun _ h => absurd h List.not_mem_nil)
    c233 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d234 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c234 :=
  dead_of_run C 68719476705 [c232, c233]
    (List.forall_mem_cons.mpr ⟨d232 C, List.forall_mem_cons.mpr ⟨d233 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c234 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d235 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c235 :=
  dead_of_run C 353083959293 []
    (fun _ h => absurd h List.not_mem_nil)
    c235 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d236 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c236 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c236 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d237 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c237 :=
  dead_of_run C 13065558949887 [c236]
    (List.forall_mem_cons.mpr ⟨d236 C, fun _ h => absurd h List.not_mem_nil⟩)
    c237 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d238 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c238 :=
  dead_of_run C 127926015 []
    (fun _ h => absurd h List.not_mem_nil)
    c238 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d239 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c239 :=
  dead_of_run C 511704057 [c237, c238]
    (List.forall_mem_cons.mpr ⟨d237 C, List.forall_mem_cons.mpr ⟨d238 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c239 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d240 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c240 :=
  dead_of_run C 197807069 []
    (fun _ h => absurd h List.not_mem_nil)
    c240 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d241 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c241 :=
  dead_of_run C 63963129 []
    (fun _ h => absurd h List.not_mem_nil)
    c241 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d242 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c242 :=
  dead_of_run C 4294967295 [c231, c234, c235, c239, c240, c241]
    (List.forall_mem_cons.mpr ⟨d231 C, List.forall_mem_cons.mpr ⟨d234 C, List.forall_mem_cons.mpr ⟨d235 C, List.forall_mem_cons.mpr ⟨d239 C, List.forall_mem_cons.mpr ⟨d240 C, List.forall_mem_cons.mpr ⟨d241 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c242 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d243 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c243 :=
  dead_of_run C 68719476705 []
    (fun _ h => absurd h List.not_mem_nil)
    c243 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d244 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c244 :=
  dead_of_run C 134216703 []
    (fun _ h => absurd h List.not_mem_nil)
    c244 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d245 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c245 :=
  dead_of_run C 523985944545 []
    (fun _ h => absurd h List.not_mem_nil)
    c245 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d246 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c246 :=
  dead_of_run C 9133578729 []
    (fun _ h => absurd h List.not_mem_nil)
    c246 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d247 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c247 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c247 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d248 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c248 :=
  dead_of_run C 4566789363 []
    (fun _ h => absurd h List.not_mem_nil)
    c248 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d249 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c249 :=
  dead_of_run C 1047971883005 [c245, c246, c247, c248]
    (List.forall_mem_cons.mpr ⟨d245 C, List.forall_mem_cons.mpr ⟨d246 C, List.forall_mem_cons.mpr ⟨d247 C, List.forall_mem_cons.mpr ⟨d248 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c249 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d250 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c250 :=
  dead_of_run C 2283394685 []
    (fun _ h => absurd h List.not_mem_nil)
    c250 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d251 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c251 :=
  dead_of_run C 281800383 []
    (fun _ h => absurd h List.not_mem_nil)
    c251 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d252 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c252 :=
  dead_of_run C 4400594421233 [c250, c251]
    (List.forall_mem_cons.mpr ⟨d250 C, List.forall_mem_cons.mpr ⟨d251 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c252 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d253 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c253 :=
  dead_of_run C 1073733617 []
    (fun _ h => absurd h List.not_mem_nil)
    c253 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d254 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c254 :=
  dead_of_run C 134217465 []
    (fun _ h => absurd h List.not_mem_nil)
    c254 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d255 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c255 :=
  dead_of_run C 1525200893 [c249, c252, c253, c254]
    (List.forall_mem_cons.mpr ⟨d249 C, List.forall_mem_cons.mpr ⟨d252 C, List.forall_mem_cons.mpr ⟨d253 C, List.forall_mem_cons.mpr ⟨d254 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c255 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d256 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c256 :=
  dead_of_run C 481689609 []
    (fun _ h => absurd h List.not_mem_nil)
    c256 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d257 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c257 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c257 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d258 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c258 :=
  dead_of_run C 11446493 [c243, c244, c255, c256, c257]
    (List.forall_mem_cons.mpr ⟨d243 C, List.forall_mem_cons.mpr ⟨d244 C, List.forall_mem_cons.mpr ⟨d255 C, List.forall_mem_cons.mpr ⟨d256 C, List.forall_mem_cons.mpr ⟨d257 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩)
    c258 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d259 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c259 :=
  dead_of_run C 5723247 []
    (fun _ h => absurd h List.not_mem_nil)
    c259 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d260 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c260 :=
  dead_of_run C 2978909 []
    (fun _ h => absurd h List.not_mem_nil)
    c260 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d261 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c261 :=
  dead_of_run C 8388543 [c259, c260]
    (List.forall_mem_cons.mpr ⟨d259 C, List.forall_mem_cons.mpr ⟨d260 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c261 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d262 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c262 :=
  dead_of_run C 77790313381373 []
    (fun _ h => absurd h List.not_mem_nil)
    c262 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d263 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c263 :=
  dead_of_run C 16764904736697 []
    (fun _ h => absurd h List.not_mem_nil)
    c263 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d264 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c264 :=
  dead_of_run C 272730423233 []
    (fun _ h => absurd h List.not_mem_nil)
    c264 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d265 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c265 :=
  dead_of_run C 2147466689 []
    (fun _ h => absurd h List.not_mem_nil)
    c265 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d266 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c266 :=
  dead_of_run C 196837373 []
    (fun _ h => absurd h List.not_mem_nil)
    c266 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d267 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c267 :=
  dead_of_run C 33554367 [c263, c264, c265, c266]
    (List.forall_mem_cons.mpr ⟨d263 C, List.forall_mem_cons.mpr ⟨d264 C, List.forall_mem_cons.mpr ⟨d265 C, List.forall_mem_cons.mpr ⟨d266 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c267 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d268 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c268 :=
  dead_of_run C 48824895 []
    (fun _ h => absurd h List.not_mem_nil)
    c268 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d269 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c269 :=
  dead_of_run C 16137663 []
    (fun _ h => absurd h List.not_mem_nil)
    c269 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d270 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c270 :=
  dead_of_run C 2198742237177 []
    (fun _ h => absurd h List.not_mem_nil)
    c270 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d271 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c271 :=
  dead_of_run C 8589934589 []
    (fun _ h => absurd h List.not_mem_nil)
    c271 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d272 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c272 :=
  dead_of_run C 89473013 []
    (fun _ h => absurd h List.not_mem_nil)
    c272 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d273 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c273 :=
  dead_of_run C 196837373 [c271, c272]
    (List.forall_mem_cons.mpr ⟨d271 C, List.forall_mem_cons.mpr ⟨d272 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c273 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d274 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c274 :=
  dead_of_run C 67108335 []
    (fun _ h => absurd h List.not_mem_nil)
    c274 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d275 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c275 :=
  dead_of_run C 33554169 []
    (fun _ h => absurd h List.not_mem_nil)
    c275 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d276 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c276 :=
  dead_of_run C 37093305 []
    (fun _ h => absurd h List.not_mem_nil)
    c276 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d277 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c277 :=
  dead_of_run C 13599845 []
    (fun _ h => absurd h List.not_mem_nil)
    c277 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d278 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c278 :=
  dead_of_run C 18546653 [c270, c273, c274, c275, c276, c277]
    (List.forall_mem_cons.mpr ⟨d270 C, List.forall_mem_cons.mpr ⟨d273 C, List.forall_mem_cons.mpr ⟨d274 C, List.forall_mem_cons.mpr ⟨d275 C, List.forall_mem_cons.mpr ⟨d276 C, List.forall_mem_cons.mpr ⟨d277 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c278 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d279 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c279 :=
  dead_of_run C 9273327 []
    (fun _ h => absurd h List.not_mem_nil)
    c279 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d280 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c280 :=
  dead_of_run C 8388543 []
    (fun _ h => absurd h List.not_mem_nil)
    c280 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d281 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c281 :=
  dead_of_run C 4636665 [c279, c280]
    (List.forall_mem_cons.mpr ⟨d279 C, List.forall_mem_cons.mpr ⟨d280 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c281 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d282 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c282 :=
  dead_of_run C 4636665 []
    (fun _ h => absurd h List.not_mem_nil)
    c282 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d283 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c283 :=
  dead_of_run C 2978909 []
    (fun _ h => absurd h List.not_mem_nil)
    c283 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d284 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c284 :=
  dead_of_run C 16777169 []
    (fun _ h => absurd h List.not_mem_nil)
    c284 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d285 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c285 :=
  dead_of_run C 10860105 []
    (fun _ h => absurd h List.not_mem_nil)
    c285 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d286 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c286 :=
  dead_of_run C 4194293 [c284, c285]
    (List.forall_mem_cons.mpr ⟨d284 C, List.forall_mem_cons.mpr ⟨d285 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c286 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d287 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c287 :=
  dead_of_run C 2318333 []
    (fun _ h => absurd h List.not_mem_nil)
    c287 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d288 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c288 :=
  dead_of_run C 2715029 []
    (fun _ h => absurd h List.not_mem_nil)
    c288 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d289 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c289 :=
  dead_of_run C 2318333 []
    (fun _ h => absurd h List.not_mem_nil)
    c289 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d290 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c290 :=
  dead_of_run C 2097147 [c288, c289]
    (List.forall_mem_cons.mpr ⟨d288 C, List.forall_mem_cons.mpr ⟨d289 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c290 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d291 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c291 :=
  dead_of_run C 1489455 [c287, c290]
    (List.forall_mem_cons.mpr ⟨d287 C, List.forall_mem_cons.mpr ⟨d290 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c291 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d292 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c292 :=
  dead_of_run C 196837373 [c262, c267, c268, c269, c278, c281, c282, c283, c286, c291]
    (List.forall_mem_cons.mpr ⟨d262 C, List.forall_mem_cons.mpr ⟨d267 C, List.forall_mem_cons.mpr ⟨d268 C, List.forall_mem_cons.mpr ⟨d269 C, List.forall_mem_cons.mpr ⟨d278 C, List.forall_mem_cons.mpr ⟨d281 C, List.forall_mem_cons.mpr ⟨d282 C, List.forall_mem_cons.mpr ⟨d283 C, List.forall_mem_cons.mpr ⟨d286 C, List.forall_mem_cons.mpr ⟨d291 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c292 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d293 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c293 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c293 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d294 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c294 :=
  dead_of_run C 1489455 []
    (fun _ h => absurd h List.not_mem_nil)
    c294 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d295 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c295 :=
  dead_of_run C 1159167 []
    (fun _ h => absurd h List.not_mem_nil)
    c295 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d296 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c296 :=
  dead_of_run C 1159167 [c294, c295]
    (List.forall_mem_cons.mpr ⟨d294 C, List.forall_mem_cons.mpr ⟨d295 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c296 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d297 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c297 :=
  dead_of_run C 1048575 [c293, c296]
    (List.forall_mem_cons.mpr ⟨d293 C, List.forall_mem_cons.mpr ⟨d296 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c297 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d298 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c298 :=
  dead_of_run C 4489747455 [c91, c95, c96, c97, c103, c104, c105, c106, c123, c126, c127, c130, c133, c154, c171, c174, c175, c176, c229, c230, c242, c258, c261, c292, c297]
    (List.forall_mem_cons.mpr ⟨d91 C, List.forall_mem_cons.mpr ⟨d95 C, List.forall_mem_cons.mpr ⟨d96 C, List.forall_mem_cons.mpr ⟨d97 C, List.forall_mem_cons.mpr ⟨d103 C, List.forall_mem_cons.mpr ⟨d104 C, List.forall_mem_cons.mpr ⟨d105 C, List.forall_mem_cons.mpr ⟨d106 C, List.forall_mem_cons.mpr ⟨d123 C, List.forall_mem_cons.mpr ⟨d126 C, List.forall_mem_cons.mpr ⟨d127 C, List.forall_mem_cons.mpr ⟨d130 C, List.forall_mem_cons.mpr ⟨d133 C, List.forall_mem_cons.mpr ⟨d154 C, List.forall_mem_cons.mpr ⟨d171 C, List.forall_mem_cons.mpr ⟨d174 C, List.forall_mem_cons.mpr ⟨d175 C, List.forall_mem_cons.mpr ⟨d176 C, List.forall_mem_cons.mpr ⟨d229 C, List.forall_mem_cons.mpr ⟨d230 C, List.forall_mem_cons.mpr ⟨d242 C, List.forall_mem_cons.mpr ⟨d258 C, List.forall_mem_cons.mpr ⟨d261 C, List.forall_mem_cons.mpr ⟨d292 C, List.forall_mem_cons.mpr ⟨d297 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c298 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d299 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c299 :=
  dead_of_run C 524285 []
    (fun _ h => absurd h List.not_mem_nil)
    c299 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d300 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c300 :=
  dead_of_run C 763013 []
    (fun _ h => absurd h List.not_mem_nil)
    c300 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d301 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c301 :=
  dead_of_run C 262143 []
    (fun _ h => absurd h List.not_mem_nil)
    c301 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d302 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c302 :=
  dead_of_run C 65525 []
    (fun _ h => absurd h List.not_mem_nil)
    c302 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d303 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c303 :=
  dead_of_run C 32765 []
    (fun _ h => absurd h List.not_mem_nil)
    c303 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d304 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c304 :=
  dead_of_run C 2097149 [c23, c90, c298, c299, c300, c301, c302, c303]
    (List.forall_mem_cons.mpr ⟨d23 C, List.forall_mem_cons.mpr ⟨d90 C, List.forall_mem_cons.mpr ⟨d298 C, List.forall_mem_cons.mpr ⟨d299 C, List.forall_mem_cons.mpr ⟨d300 C, List.forall_mem_cons.mpr ⟨d301 C, List.forall_mem_cons.mpr ⟨d302 C, List.forall_mem_cons.mpr ⟨d303 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩)
    c304 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d305 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c305 :=
  dead_of_run C 2553087 []
    (fun _ h => absurd h List.not_mem_nil)
    c305 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d306 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c306 :=
  dead_of_run C 2205125 []
    (fun _ h => absurd h List.not_mem_nil)
    c306 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d307 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c307 :=
  dead_of_run C 5106173 [c305, c306]
    (List.forall_mem_cons.mpr ⟨d305 C, List.forall_mem_cons.mpr ⟨d306 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c307 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d308 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c308 :=
  dead_of_run C 147974659243889 []
    (fun _ h => absurd h List.not_mem_nil)
    c308 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d309 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c309 :=
  dead_of_run C 196870109 []
    (fun _ h => absurd h List.not_mem_nil)
    c309 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d310 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c310 :=
  dead_of_run C 24608765 []
    (fun _ h => absurd h List.not_mem_nil)
    c310 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d311 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c311 :=
  dead_of_run C 16777085 [c309, c310]
    (List.forall_mem_cons.mpr ⟨d309 C, List.forall_mem_cons.mpr ⟨d310 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c311 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d312 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c312 :=
  dead_of_run C 98435055 [c308, c311]
    (List.forall_mem_cons.mpr ⟨d308 C, List.forall_mem_cons.mpr ⟨d311 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c312 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d313 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c313 :=
  dead_of_run C 4194297 [c307, c312]
    (List.forall_mem_cons.mpr ⟨d307 C, List.forall_mem_cons.mpr ⟨d312 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c313 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d314 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c314 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c314 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d315 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c315 :=
  dead_of_run C 4636665 []
    (fun _ h => absurd h List.not_mem_nil)
    c315 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d316 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c316 :=
  dead_of_run C 4193787 []
    (fun _ h => absurd h List.not_mem_nil)
    c316 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d317 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c317 :=
  dead_of_run C 2318333 [c315, c316]
    (List.forall_mem_cons.mpr ⟨d315 C, List.forall_mem_cons.mpr ⟨d316 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c317 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d318 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c318 :=
  dead_of_run C 2855765 []
    (fun _ h => absurd h List.not_mem_nil)
    c318 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d319 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c319 :=
  dead_of_run C 140736376733693 []
    (fun _ h => absurd h List.not_mem_nil)
    c319 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d320 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c320 :=
  dead_of_run C 255421107 [c319]
    (List.forall_mem_cons.mpr ⟨d319 C, fun _ h => absurd h List.not_mem_nil⟩)
    c320 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d321 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c321 :=
  dead_of_run C 2553389 []
    (fun _ h => absurd h List.not_mem_nil)
    c321 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d322 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c322 :=
  dead_of_run C 2318333 []
    (fun _ h => absurd h List.not_mem_nil)
    c322 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d323 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c323 :=
  dead_of_run C 8388585 [c321, c322]
    (List.forall_mem_cons.mpr ⟨d321 C, List.forall_mem_cons.mpr ⟨d322 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c323 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d324 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c324 :=
  dead_of_run C 2100969 []
    (fun _ h => absurd h List.not_mem_nil)
    c324 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d325 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c325 :=
  dead_of_run C 9273327 [c323, c324]
    (List.forall_mem_cons.mpr ⟨d323 C, List.forall_mem_cons.mpr ⟨d324 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c325 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d326 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c326 :=
  dead_of_run C 525245 [c317, c318, c320, c325]
    (List.forall_mem_cons.mpr ⟨d317 C, List.forall_mem_cons.mpr ⟨d318 C, List.forall_mem_cons.mpr ⟨d320 C, List.forall_mem_cons.mpr ⟨d325 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c326 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d327 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c327 :=
  dead_of_run C 1127201409 []
    (fun _ h => absurd h List.not_mem_nil)
    c327 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d328 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c328 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c328 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d329 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c329 :=
  dead_of_run C 17179869177 []
    (fun _ h => absurd h List.not_mem_nil)
    c329 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d330 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c330 :=
  dead_of_run C 1427883 []
    (fun _ h => absurd h List.not_mem_nil)
    c330 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d331 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c331 :=
  dead_of_run C 549751488509 []
    (fun _ h => absurd h List.not_mem_nil)
    c331 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d332 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c332 :=
  dead_of_run C 5920453033469 []
    (fun _ h => absurd h List.not_mem_nil)
    c332 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d333 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c333 :=
  dead_of_run C 91784366847 []
    (fun _ h => absurd h List.not_mem_nil)
    c333 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d334 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c334 :=
  dead_of_run C 356633276415 [c332, c333]
    (List.forall_mem_cons.mpr ⟨d332 C, List.forall_mem_cons.mpr ⟨d333 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c334 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d335 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c335 :=
  dead_of_run C 584549038593 []
    (fun _ h => absurd h List.not_mem_nil)
    c335 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d336 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c336 :=
  dead_of_run C 9133578725 []
    (fun _ h => absurd h List.not_mem_nil)
    c336 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d337 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c337 :=
  dead_of_run C 24998345727 [c331, c334, c335, c336]
    (List.forall_mem_cons.mpr ⟨d331 C, List.forall_mem_cons.mpr ⟨d334 C, List.forall_mem_cons.mpr ⟨d335 C, List.forall_mem_cons.mpr ⟨d336 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c337 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d338 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c338 :=
  dead_of_run C 16777169 []
    (fun _ h => absurd h List.not_mem_nil)
    c338 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d339 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c339 :=
  dead_of_run C 2097149 []
    (fun _ h => absurd h List.not_mem_nil)
    c339 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d340 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c340 :=
  dead_of_run C 1489455 []
    (fun _ h => absurd h List.not_mem_nil)
    c340 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d341 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c341 :=
  dead_of_run C 2097147 [c337, c338, c339, c340]
    (List.forall_mem_cons.mpr ⟨d337 C, List.forall_mem_cons.mpr ⟨d338 C, List.forall_mem_cons.mpr ⟨d339 C, List.forall_mem_cons.mpr ⟨d340 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c341 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d342 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c342 :=
  dead_of_run C 1048575 []
    (fun _ h => absurd h List.not_mem_nil)
    c342 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d343 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c343 :=
  dead_of_run C 389385 [c314, c326, c327, c328, c329, c330, c341, c342]
    (List.forall_mem_cons.mpr ⟨d314 C, List.forall_mem_cons.mpr ⟨d326 C, List.forall_mem_cons.mpr ⟨d327 C, List.forall_mem_cons.mpr ⟨d328 C, List.forall_mem_cons.mpr ⟨d329 C, List.forall_mem_cons.mpr ⟨d330 C, List.forall_mem_cons.mpr ⟨d341 C, List.forall_mem_cons.mpr ⟨d342 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩)
    c343 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d344 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c344 :=
  dead_of_run C 32763 [c313, c343]
    (List.forall_mem_cons.mpr ⟨d313 C, List.forall_mem_cons.mpr ⟨d343 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c344 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem d345 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d c345 :=
  dead_of_run C 24029 []
    (fun _ h => absurd h List.not_mem_nil)
    c345 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
theorem dRoot {d : ℕ} {P : Finset ℕ} (C : Ctx P d 6561 8192 100) : Dead P d cRoot :=
  dead_of_run C 927 [c0, c304, c344, c345]
    (List.forall_mem_cons.mpr ⟨d0 C, List.forall_mem_cons.mpr ⟨d304 C, List.forall_mem_cons.mpr ⟨d344 C, List.forall_mem_cons.mpr ⟨d345 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    cRoot evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


-- Section 8. From the step to the search.

/-- The exponents of 2 and of 3 on the two sides of the balance. -/
theorem vals {d u v : ℕ} {T : Finset ℕ} (hd : 1 ≤ d) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ d + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ u * 3 ^ v * (∏ r ∈ T, r)) :
    ∑ r ∈ T, (r + 1).factorization 2 = u ∧
      (2 ^ d + 1).factorization 3 + ∑ r ∈ T, (r + 1).factorization 3 = v := by
  have num : (∏ r ∈ T, (r + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have den : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have den2 : ¬ 2 ∣ ∏ r ∈ T, r := by
    intro h
    obtain ⟨q, mq, dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT q mq).1).mp dv
    have h2 := (hT q mq).2
    omega
  have den3 : ¬ 3 ∣ ∏ r ∈ T, r := by
    intro h
    obtain ⟨q, mq, dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q mq).1).mp dv
    have h2 := (hT q mq).2
    omega
  have odd2 : ¬ 2 ∣ 2 ^ d + 1 := by
    have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    omega
  have val2 := congrArg (fun x : ℕ => x.factorization 2) E
  have val3 := congrArg (fun x : ℕ => x.factorization 3) E
  constructor
  · simpa [Nat.factorization_mul (by positivity : 2 ^ d + 1 ≠ 0) num,
      Nat.factorization_mul (by positivity : 2 ^ u * 3 ^ v ≠ 0) den,
      Nat.factorization_mul (by positivity : (2 : ℕ) ^ u ≠ 0) (by positivity : (3 : ℕ) ^ v ≠ 0),
      Finsupp.add_apply, Nat.factorization_prod_apply (fun q (_ : q ∈ T) => Nat.succ_ne_zero q),
      Nat.factorization_eq_zero_of_not_dvd odd2, Nat.factorization_eq_zero_of_not_dvd den2,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] using val2
  · simpa [Nat.factorization_mul (by positivity : 2 ^ d + 1 ≠ 0) num,
      Nat.factorization_mul (by positivity : 2 ^ u * 3 ^ v ≠ 0) den,
      Nat.factorization_mul (by positivity : (2 : ℕ) ^ u ≠ 0) (by positivity : (3 : ℕ) ^ v ≠ 0),
      Finsupp.add_apply, Nat.factorization_prod_apply (fun q (_ : q ∈ T) => Nat.succ_ne_zero q),
      Nat.factorization_eq_zero_of_not_dvd den3,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] using val3

/-- A prime factor of `2 ^ a + 1` is `1` modulo `256` when `128` divides `a`. -/
theorem mod256 {a s : ℕ} (ha : 128 ∣ a) (hpos : 0 < a) (hs : s.Prime) (hsd : s ∣ 2 ^ a + 1) :
    s % 256 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hodd : s ≠ 2 := by
    intro h
    rw [h] at hsd
    have hpow : 2 ∣ (2 : ℕ) ^ (128 * k) := dvd_pow_self _ (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hsd
    omega
  have hd' : s ∣ (2 ^ k) ^ (2 ^ 7) + 1 := by
    have e : (2 : ℕ) ^ (128 * k) = (2 ^ k) ^ (2 ^ 7) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [← e]
    exact hsd
  obtain ⟨v, hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hs hodd hd'
  norm_num at hv
  omega

/-- The stripped balance of the step has no solution. -/
theorem step_false {a s : ℕ} {T : Finset ℕ} (ha : 100 ≤ a) (h128 : 128 ∣ a)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (h12 : ∀ k ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367] : List ℕ), k ∈ T)
    (hsT : s ∈ T) (hs3 : s % 3 = 2) (hsbig : 11777 ≤ s) (hsd : s ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ T, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ T, p) : False := by
  have hP : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hT p hp).1, by have := (hT p hp).2.1; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) := fun c hc hcd => by
    have h6561 : (6561 : ℕ) = 3 ^ 8 := by norm_num
    rw [h6561] at hcd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hcd))
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP hK E
  have E' : (2 ^ a + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (a - 12) * 3 ^ 8 * (∏ r ∈ T, r) := by
    have pw : 2 ^ (a + 1) = 8192 * 2 ^ (a - 12) := by
      rw [show a + 1 = 13 + (a - 12) by omega, pow_add]
      norm_num
    have h := E
    rw [pw] at h
    have e1 : (2 ^ a + 1) * 8192 * ∏ p ∈ T, (p + 1) = 8192 * ((2 ^ a + 1) * ∏ p ∈ T, (p + 1)) := by ring
    have e2 : 8192 * 2 ^ (a - 12) * 6561 * ∏ p ∈ T, p = 8192 * (2 ^ (a - 12) * 3 ^ 8 * ∏ p ∈ T, p) := by ring
    rw [e1, e2] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  obtain ⟨h2sum, h3sum⟩ := vals (by omega) (fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩) E'
  have hs256 : s % 256 = 1 := mod256 h128 (by omega) (hT s hsT).1 hsd
  have hf : ∀ x : ℕ, 3 ∣ x + 1 → 1 ≤ (x + 1).factorization 3 := fun x hx =>
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero x) hx
  have h71 : 2 ≤ ((71 : ℕ) + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
  have hS : ∀ p ∈ T, p % 3 = 2 → p ∈ ([5, 11, 23, 29, 47, 71] : List ℕ) ∨ (11777 ≤ p ∧ p % 256 = 1) := by
    intro p hp hp3
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hnl, hns⟩ := hcon
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnl
    have hps : p ≠ s := fun e => hns (e ▸ ⟨hsbig, hs256⟩)
    have hsub : ({5, 11, 23, 29, 47, 71, s, p} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h | h | h
      · rw [h]
        exact h12 5 (by simp)
      · rw [h]
        exact h12 11 (by simp)
      · rw [h]
        exact h12 23 (by simp)
      · rw [h]
        exact h12 29 (by simp)
      · rw [h]
        exact h12 47 (by simp)
      · rw [h]
        exact h12 71 (by simp)
      · rw [h]
        exact hsT
      · rw [h]
        exact hp
    have hle := Finset.sum_le_sum_of_subset (f := fun q => (q + 1).factorization 3) hsub
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at hle
    have h5 := hf 5 (by norm_num)
    have h11 := hf 11 (by norm_num)
    have h23 := hf 23 (by norm_num)
    have h29 := hf 29 (by norm_num)
    have h47 := hf 47 (by norm_num)
    have hs1 := hf s (by omega)
    have hp1 := hf p (by omega)
    omega
  have C : Ctx T a 6561 8192 100 :=
    { hP := hP
      E := E
      hK0 := by norm_num
      hK'0 := by norm_num
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hY0 := by
        intro y hy hyT
        obtain ⟨-, h3, hnot⟩ := hT y hyT
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      hKN := h12
      hS := hS
      hm := ha }
  have hfil : T.filter (fun p => p ∉ ([] : List ℕ)) = T :=
    Finset.filter_true_of_mem fun p _ => List.not_mem_nil
  have hSt : St T a [] 4 8 12 := by
    refine ⟨fun x hx => absurd hx List.not_mem_nil, List.nodup_nil, fun p hp hp4 => ?_, ?_, ?_⟩
    · have h3 := (hT p hp).2.1
      exact absurd hp4 (by omega)
    · rw [hfil]
      omega
    · rw [hfil]
      omega
  have hL : Link0 T [] [] 1 1 4 7 [5] := by
    refine ⟨rfl, rfl, rfl, fun x hx => absurd hx List.not_mem_nil,
      fun p hp h1 h2 _ => ?_, fun v hv => ?_, by norm_num, by norm_num⟩
    · have hpp := (hT p hp).1
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact List.mem_cons_self
      · exact absurd hpp (by norm_num)
    · rw [List.mem_singleton] at hv
      omega
  exact dRoot C [] hL hSt

/-- The balance of a unitary perfect number with `3 ^ 11` exactly, `128 ∣ a`, `a` large and the twelve
primes has no solution. -/
theorem step_main {a : ℕ} {P : Finset ℕ} (hbig : 1000 ^ 6 < a) (h128 : 128 ∣ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p))
    (h12 : ∀ k ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367] : List ℕ), k ∈ P) : False := by
  obtain ⟨advance, seed, -, -, -, -, from3, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 11) (by decide : Nat.Prime 3)) E
  have fixed := E1052Strip.forced_fixed advance from3
  have stripped := E1052Strip.strip_eleven fixed E
  have ha : 100 ≤ a := by
    have h6 : (1000 : ℕ) ^ 6 = 1000000000000000000 := by norm_num
    rw [h6] at hbig
    omega
  obtain ⟨s, hsp, hsd, hs3, hsbig⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.binary_source h128 (by omega)
  have hsP : s ∈ P := seed s hsp (by omega) (by simpa using (show s ≠ 3 by omega)) hsd
  refine step_false (T := P \ {7, 17, 67, 83, 331, 661}) (s := s) ha h128 (fun r hr => ?_) (fun k hk => ?_) ?_
    hs3 hsbig hsd stripped
  · obtain ⟨hrP, hrn⟩ := Finset.mem_sdiff.mp hr
    have hr2 := hP r hrP
    refine ⟨hr2.1, ?_, hrn⟩
    have h2 := hr2.1.two_le
    have hne3 : r ≠ 3 := fun e => h3P (e ▸ hrP)
    have hne2 := hr2.2
    omega
  · refine Finset.mem_sdiff.mpr ⟨h12 k hk, ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · refine Finset.mem_sdiff.mpr ⟨hsP, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end S19E1052Z

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hperfect unique he _ _ _ _ lower _ even twelve
  exfalso
  have hn0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hperfect h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  refine S19E1052Z.step_main lower even hP ?_ E (fun k hk => ?_)
  · simp
  · have hkmem : k ∈ ({5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367} : Finset ℕ) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hk
    have hkn : k ∣ n := twelve k hkmem
    have hk23 : k ≠ 2 ∧ k ≠ 3 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      omega
    have hkp : k.Prime := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨hk23.1, hkp, hkn, hn0⟩, hk23.2⟩
