import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3.R1.H2.R1.H2.

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3

There is no unitary perfect number `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a ≥ 64`,
`a ≡ 8 (mod 16)`, `¬ 47 ∣ n`, and `¬ 61 ∣ n`.

Adapts the window-by-window kernel-checked search engine of `@aroth01` (from the merged proof
of sibling step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`) to the
`a ≡ 8 (mod 16)` forced chain `{547, 137, 23, 257, 43, 11}` (all closed, consuming 4 of the 7
available factors of `3`) with `47` and `61` excluded via `isBad`.
-/

namespace OMA.P_Erdos1052_z3_e7_even

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

end OMA.P_Erdos1052_z3_e7_even

namespace OMA.P_Erdos1052_z3_e7_mod16_h3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.P_Erdos1052_z3_e7_even (dvd17 dvd257)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 47) (Nat.beq v 61))

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 257)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 8)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 7 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 8) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  h47 : 47 ∉ P
  h61 : 61 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 257 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) :
    3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 8 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 7 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 8 1 (2 * PN) [] := by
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.h47 (e ▸ hp), fun e => C.h61 (e ▸ hp)⟩

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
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
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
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

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 8 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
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
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 8 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega

-- Section 8. The pieces of the search (each `c` step is one kernel evaluation).

def x0 : List ℕ := [11, 23, 43, 137, 257, 547]
def x1 : List ℕ := [313, 157, 79, 103, 67, 31, 17, 13, 7, 5] ++ x0
def q1 : List (ℕ × ℕ) := [(313, 256), (103, 64), (67, 64), (31, 16)]
def x2 : List ℕ := [1048447, 1048573, 524287, 131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q2 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (131071, 65536), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def x3 : List ℕ := [1048447, 524287, 131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q3 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def x4 : List ℕ := [524287, 131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q4 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def x5 : List ℕ := [8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q5 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def x6 : List ℕ := [24571, 8191, 6143, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q6 : List (ℕ × ℕ) := [(24571, 16384), (8191, 4096), (823, 512), (383, 256), (73, 64), (31, 16)]
def x7 : List ℕ := [823, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q7 : List (ℕ × ℕ) := [(823, 512), (383, 256), (73, 64), (31, 16)]
def x8 : List ℕ := [8191, 7927, 6143, 991, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q8 : List (ℕ × ℕ) := [(8191, 4096), (7927, 4096), (6143, 4096), (383, 256), (103, 64), (73, 64)]
def x9 : List ℕ := [131071, 126943, 49141, 24571, 8191, 6143, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q9 : List (ℕ × ℕ) := [(131071, 65536), (126943, 65536), (49141, 32768), (8191, 4096), (3061, 2048), (103, 64), (73, 64)]
def x10 : List ℕ := [49141, 24571, 8191, 6143, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q10 : List (ℕ × ℕ) := [(49141, 32768), (8191, 4096), (3967, 2048), (3061, 2048), (103, 64), (73, 64)]
def x11 : List ℕ := [131071, 9343, 8191, 7933, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q11 : List (ℕ × ℕ) := [(131071, 65536), (9343, 8192), (8191, 4096), (7933, 4096), (3061, 2048), (103, 64)]
def x12 : List ℕ := [8191, 7933, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q12 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (3061, 2048), (103, 64), (73, 64)]
def x13 : List ℕ := [131071, 126943, 16381, 8191, 6121, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q13 : List (ℕ × ℕ) := [(131071, 65536), (126943, 65536), (16381, 8192), (6121, 4096), (103, 64), (73, 64)]
def x14 : List ℕ := [16381, 8191, 6121, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q14 : List (ℕ × ℕ) := [(16381, 8192), (6121, 4096), (3967, 2048), (103, 64), (73, 64)]
def x15 : List ℕ := [9343, 12241, 6121, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q15 : List (ℕ × ℕ) := [(9343, 8192), (12241, 8192), (3967, 2048), (103, 64)]
def x16 : List ℕ := [3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q16 : List (ℕ × ℕ) := [(3967, 2048), (3061, 2048), (103, 64), (73, 64)]
def x17 : List ℕ := [12241, 8191, 6121, 4943, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q17 : List (ℕ × ℕ) := [(12241, 8192), (8191, 4096), (4943, 4096), (73, 64), (31, 16)]
def x18 : List ℕ := [12241, 16381, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q18 : List (ℕ × ℕ) := [(12241, 8192), (16381, 8192), (6143, 4096), (103, 64), (73, 64), (31, 16)]
def x19 : List ℕ := [524287, 253951, 131071, 13183, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q19 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (6143, 4096), (73, 64)]
def x20 : List ℕ := [524287, 391711, 131071, 13183, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q20 : List (ℕ × ℕ) := [(524287, 262144), (391711, 262144), (131071, 65536), (13183, 8192), (8191, 4096), (6143, 4096), (73, 64), (31, 16)]
def x21 : List ℕ := [13183, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q21 : List (ℕ × ℕ) := [(13183, 8192), (12241, 8192), (8191, 4096), (6143, 4096), (73, 64), (31, 16)]
def x22 : List ℕ := [24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q22 : List (ℕ × ℕ) := [(24571, 16384), (24481, 16384), (8191, 4096), (103, 64), (73, 64), (31, 16)]
def x23 : List ℕ := [524287, 391711, 131071, 63487, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q23 : List (ℕ × ℕ) := [(524287, 262144), (391711, 262144), (131071, 65536), (63487, 32768), (49141, 32768), (8191, 4096), (103, 64), (73, 64)]
def x24 : List ℕ := [63487, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q24 : List (ℕ × ℕ) := [(63487, 32768), (49141, 32768), (12241, 8192), (8191, 4096), (103, 64), (73, 64)]
def x25 : List ℕ := [253951, 262111, 131071, 97927, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q25 : List (ℕ × ℕ) := [(253951, 131072), (262111, 131072), (131071, 65536), (97927, 65536), (49141, 32768), (103, 64), (73, 64)]
def x26 : List ℕ := [253951, 240607, 131071, 97927, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q26 : List (ℕ × ℕ) := [(253951, 131072), (240607, 131072), (131071, 65536), (97927, 65536), (49141, 32768), (8191, 4096)]
def x27 : List ℕ := [524287, 253951, 210943, 131071, 97927, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q27 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (210943, 131072), (131071, 65536), (97927, 65536), (49141, 32768), (8191, 4096), (73, 64)]
def x28 : List ℕ := [131071, 97927, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q28 : List (ℕ × ℕ) := [(131071, 65536), (97927, 65536), (49141, 32768), (8191, 4096), (103, 64), (73, 64), (31, 16)]
def x29 : List ℕ := [253951, 210943, 262111, 131071, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q29 : List (ℕ × ℕ) := [(253951, 131072), (210943, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (12241, 8192), (73, 64)]
def x30 : List ℕ := [253951, 149503, 262111, 131071, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q30 : List (ℕ × ℕ) := [(253951, 131072), (149503, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (12241, 8192), (103, 64)]
def x31 : List ℕ := [131071, 49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q31 : List (ℕ × ℕ) := [(131071, 65536), (49141, 32768), (12241, 8192), (8191, 4096), (103, 64), (73, 64), (31, 16)]
def x32 : List ℕ := [49141, 24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q32 : List (ℕ × ℕ) := [(49141, 32768), (12241, 8192), (8191, 4096), (103, 64), (73, 64), (31, 16)]
def x33 : List ℕ := [24571, 12241, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q33 : List (ℕ × ℕ) := [(24571, 16384), (12241, 8192), (8191, 4096), (103, 64), (73, 64), (31, 16)]
def x34 : List ℕ := [24571, 9343, 8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q34 : List (ℕ × ℕ) := [(24571, 16384), (9343, 8192), (8191, 4096), (6121, 4096), (103, 64), (31, 16)]
def x35 : List ℕ := [8191, 6121, 6143, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q35 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (6143, 4096), (103, 64), (73, 64), (31, 16)]
def x36 : List ℕ := [9343, 13183, 12241, 16381, 8191, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q36 : List (ℕ × ℕ) := [(9343, 8192), (13183, 8192), (12241, 8192), (16381, 8192), (31, 16)]
def x37 : List ℕ := [8191, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q37 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (103, 64), (73, 64), (31, 16)]
def x38 : List ℕ := [3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q38 : List (ℕ × ℕ) := [(3061, 2048), (103, 64), (73, 64), (31, 16)]
def x39 : List ℕ := [383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q39 : List (ℕ × ℕ) := [(383, 256), (103, 64), (73, 64), (31, 16)]
def x40 : List ℕ := [383, 103, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q40 : List (ℕ × ℕ) := [(383, 256), (103, 64), (73, 64), (31, 16)]
def x41 : List ℕ := [8191, 1523, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q41 : List (ℕ × ℕ) := [(8191, 4096), (1523, 1024), (191, 128), (73, 64), (31, 16), (13, 8)]
def x42 : List ℕ := [131071, 8191, 1487, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q42 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (1487, 1024), (191, 128), (127, 64), (73, 64), (13, 8)]
def x43 : List ℕ := [253951, 242797, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q43 : List (ℕ × ℕ) := [(253951, 131072), (242797, 131072), (131071, 65536), (16381, 8192), (191, 128), (127, 64)]
def x44 : List ℕ := [253951, 223087, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q44 : List (ℕ × ℕ) := [(253951, 131072), (223087, 131072), (131071, 65536), (16381, 8192), (1663, 1024), (127, 64)]
def x45 : List ℕ := [2147483647, 16777183, 8126431, 4194271, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q45 : List (ℕ × ℕ) := [(2147483647, 1073741824), (16777183, 8388608), (8126431, 4194304), (4194271, 2097152), (149503, 131072), (16381, 8192), (1663, 1024), (191, 128), (127, 64)]
def x46 : List ℕ := [33554167, 8126431, 4194271, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q46 : List (ℕ × ℕ) := [(33554167, 16777216), (8126431, 4194304), (524287, 262144), (149503, 131072), (16381, 8192), (1663, 1024), (191, 128), (127, 64)]
def x47 : List ℕ := [8126431, 4194271, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q47 : List (ℕ × ℕ) := [(8126431, 4194304), (4194271, 2097152), (524287, 262144), (149503, 131072), (16381, 8192), (1663, 1024), (191, 128), (127, 64)]
def x48 : List ℕ := [3405823, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q48 : List (ℕ × ℕ) := [(3405823, 2097152), (524287, 262144), (253951, 131072), (149503, 131072), (131071, 65536), (16381, 8192), (191, 128), (127, 64)]
def x49 : List ℕ := [524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q49 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (149503, 131072), (131071, 65536), (16381, 8192), (1663, 1024), (191, 128), (127, 64)]
def x50 : List ℕ := [524287, 388111, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q50 : List (ℕ × ℕ) := [(524287, 262144), (388111, 262144), (149503, 131072), (131071, 65536), (16381, 8192), (1663, 1024), (31, 16)]
def x51 : List ℕ := [776221, 1048573, 524287, 388111, 507901, 253951, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q51 : List (ℕ × ℕ) := [(776221, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (16381, 8192), (1663, 1024), (73, 64)]
def x52 : List ℕ := [253951, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q52 : List (ℕ × ℕ) := [(253951, 131072), (131071, 65536), (16381, 8192), (1663, 1024), (191, 128), (127, 64), (73, 64)]
def x53 : List ℕ := [131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q53 : List (ℕ × ℕ) := [(131071, 65536), (16381, 8192), (1663, 1024), (191, 128), (127, 64), (73, 64), (31, 16)]
def x54 : List ℕ := [16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q54 : List (ℕ × ℕ) := [(16381, 8192), (1663, 1024), (191, 128), (127, 64), (73, 64), (31, 16)]
def x55 : List ℕ := [524287, 131071, 63487, 18541, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q55 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (63487, 32768), (18541, 16384), (8191, 4096), (1663, 1024), (191, 128)]
def x56 : List ℕ := [18541, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q56 : List (ℕ × ℕ) := [(18541, 16384), (8191, 4096), (1663, 1024), (191, 128), (31, 16)]
def x57 : List ℕ := [8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q57 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (191, 128), (127, 64), (73, 64), (31, 16)]
def x58 : List ℕ := [52813, 26407, 16381, 8191, 3967, 3301, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q58 : List (ℕ × ℕ) := [(52813, 32768), (16381, 8192), (3967, 2048), (191, 128), (73, 64)]
def x59 : List ℕ := [8191, 3967, 3301, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q59 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (3301, 2048), (191, 128), (73, 64)]
def x60 : List ℕ := [26407, 24571, 9343, 8191, 6143, 3301, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q60 : List (ℕ × ℕ) := [(26407, 16384), (24571, 16384), (9343, 8192), (8191, 4096), (191, 128), (31, 16)]
def x61 : List ℕ := [3301, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q61 : List (ℕ × ℕ) := [(3301, 2048), (191, 128), (73, 64), (31, 16)]
def x62 : List ℕ := [8191, 7933, 4583, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q62 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (4583, 4096), (127, 64), (73, 64), (13, 8)]
def x63 : List ℕ := [149503, 131071, 49141, 24571, 16381, 8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q63 : List (ℕ × ℕ) := [(149503, 131072), (131071, 65536), (49141, 32768), (16381, 8192), (7933, 4096), (191, 128), (127, 64), (13, 8)]
def x64 : List ℕ := [16381, 8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q64 : List (ℕ × ℕ) := [(16381, 8192), (7933, 4096), (6143, 4096), (191, 128), (127, 64), (73, 64), (13, 8)]
def x65 : List ℕ := [524287, 131071, 63463, 49141, 18541, 24571, 8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q65 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (63463, 32768), (49141, 32768), (18541, 16384), (8191, 4096), (191, 128), (13, 8)]
def x66 : List ℕ := [8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q66 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (6143, 4096), (191, 128), (127, 64), (73, 64), (13, 8)]
def x67 : List ℕ := [8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q67 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (6143, 4096), (191, 128), (127, 64), (73, 64), (13, 8)]
def x68 : List ℕ := [24571, 16381, 8191, 7591, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q68 : List (ℕ × ℕ) := [(24571, 16384), (16381, 8192), (7591, 4096), (3967, 2048), (191, 128), (127, 64)]
def x69 : List ℕ := [9931, 16381, 8191, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q69 : List (ℕ × ℕ) := [(9931, 8192), (16381, 8192), (6143, 4096), (3967, 2048), (127, 64), (73, 64)]
def x70 : List ℕ := [9343, 9931, 8191, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q70 : List (ℕ × ℕ) := [(9343, 8192), (9931, 8192), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64)]
def x71 : List ℕ := [3967, 191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q71 : List (ℕ × ℕ) := [(3967, 2048), (191, 128), (127, 64), (73, 64), (13, 8)]
def x72 : List ℕ := [191, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q72 : List (ℕ × ℕ) := [(191, 128), (127, 64), (73, 64), (31, 16), (13, 8)]
def x73 : List ℕ := [8191, 383, 311, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q73 : List (ℕ × ℕ) := [(8191, 4096), (383, 256), (311, 256), (127, 64), (73, 64), (31, 16)]
def x74 : List ℕ := [3967, 3061, 1663, 1531, 761, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q74 : List (ℕ × ℕ) := [(3967, 2048), (3061, 2048), (1663, 1024), (761, 512), (73, 64)]
def x75 : List ℕ := [131071, 9343, 12241, 8191, 6121, 3061, 1663, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q75 : List (ℕ × ℕ) := [(131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (1663, 1024), (743, 512), (127, 64)]
def x76 : List ℕ := [8191, 6121, 3061, 1663, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q76 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (1663, 1024), (743, 512), (127, 64), (73, 64)]
def x77 : List ℕ := [1663, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q77 : List (ℕ × ℕ) := [(1663, 1024), (1531, 1024), (743, 512), (127, 64), (73, 64)]
def x78 : List ℕ := [52813, 26407, 12241, 8191, 6121, 3301, 2971, 3061, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q78 : List (ℕ × ℕ) := [(52813, 32768), (12241, 8192), (8191, 4096), (2971, 2048), (73, 64)]
def x79 : List ℕ := [8191, 6121, 3301, 2971, 3061, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q79 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (3301, 2048), (2971, 2048), (73, 64)]
def x80 : List ℕ := [3061, 1531, 1523, 991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q80 : List (ℕ × ℕ) := [(3061, 2048), (1523, 1024), (991, 512), (73, 64), (13, 8)]
def x81 : List ℕ := [1048573, 524287, 131071, 49141, 24571, 24481, 12241, 16381, 8191, 7927, 6121, 6143, 3061, 1663, 1531, 991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q81 : List (ℕ × ℕ) := [(1048573, 524288), (131071, 65536), (49141, 32768), (24481, 16384), (16381, 8192), (7927, 4096), (1663, 1024), (127, 64), (73, 64)]
def x82 : List ℕ := [524287, 131071, 49141, 24571, 24481, 12241, 16381, 8191, 7927, 6121, 6143, 3061, 1663, 1531, 991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q82 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (16381, 8192), (7927, 4096), (1663, 1024), (127, 64), (73, 64)]
def x83 : List ℕ := [24571, 9343, 12241, 8191, 7927, 6121, 6143, 3061, 1663, 1531, 991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q83 : List (ℕ × ℕ) := [(24571, 16384), (9343, 8192), (12241, 8192), (8191, 4096), (7927, 4096), (1663, 1024), (127, 64)]
def x84 : List ℕ := [8191, 7927, 6121, 6143, 3061, 1663, 1531, 991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q84 : List (ℕ × ℕ) := [(8191, 4096), (7927, 4096), (6121, 4096), (6143, 4096), (1663, 1024), (127, 64), (73, 64)]
def x85 : List ℕ := [991, 383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q85 : List (ℕ × ℕ) := [(991, 512), (383, 256), (127, 64), (73, 64), (13, 8)]
def x86 : List ℕ := [383, 127, 73, 37, 31, 19, 13, 7, 5] ++ x0
def q86 : List (ℕ × ℕ) := [(383, 256), (127, 64), (73, 64), (31, 16), (13, 8)]
def x87 : List ℕ := [3967, 1531, 823, 383, 191, 127, 103, 37, 31, 19, 13, 7, 5] ++ x0
def q87 : List (ℕ × ℕ) := [(3967, 2048), (1531, 1024), (823, 512), (191, 128), (127, 64), (37, 32)]
def x88 : List ℕ := [1531, 823, 383, 191, 127, 103, 37, 31, 19, 13, 7, 5] ++ x0
def q88 : List (ℕ × ℕ) := [(1531, 1024), (823, 512), (191, 128), (127, 64), (37, 32), (31, 16)]
def x89 : List ℕ := [1531, 991, 383, 191, 127, 103, 37, 31, 19, 13, 7, 5] ++ x0
def q89 : List (ℕ × ℕ) := [(1531, 1024), (991, 512), (191, 128), (127, 64), (103, 64), (37, 32)]
def x90 : List ℕ := [37, 31, 19, 13, 7, 5] ++ x0
def q90 : List (ℕ × ℕ) := [(37, 32), (31, 16), (13, 8)]
def x91 : List ℕ := [13, 7, 5] ++ x0
def q91 : List (ℕ × ℕ) := [(13, 8), (5, 4)]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have c1 : search []
      100000 513 512 2 [547] q1 (succProd x1) x1.prod
      (genZ 513 q1 (succProd x1) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d1 : ∀ X, Inv P X 513 512 2 [547] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c1
  have c2 : search []
      100000 1048577 1048576 3 [] q2 (succProd x2) x2.prod
      (genZ 1048577 q2 (succProd x2) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d2 : ∀ X, Inv P X 1048577 1048576 3 [] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c2
  have c3 : search []
      100000 1048577 1048576 3 [] q3 (succProd x3) x3.prod
      (genZ 1048577 q3 (succProd x3) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d3 : ∀ X, Inv P X 1048577 1048576 3 [] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c3
  have c4 : search [(x2.prod, 1048577, succProd x2, 1048576, 3, [], q2),
      (x3.prod, 1048577, succProd x3, 1048576, 3, [], q3)]
      100000 524289 524288 3 [] q4 (succProd x4) x4.prod
      (genZ 524289 q4 (succProd x4) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d4 : ∀ X, Inv P X 524289 524288 3 [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d2
      · exact d3
      ) _ _ _ _ _ _ _ _ (by norm_num) c4
  have c5 : search [(x4.prod, 524289, succProd x4, 524288, 3, [], q4)]
      100000 65537 65536 3 [] q5 (succProd x5) x5.prod
      (genZ 65537 q5 (succProd x5) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d5 : ∀ X, Inv P X 65537 65536 3 [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d4
      ) _ _ _ _ _ _ _ _ (by norm_num) c5
  have c6 : search []
      100000 32769 32768 3 [] q6 (succProd x6) x6.prod
      (genZ 32769 q6 (succProd x6) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d6 : ∀ X, Inv P X 32769 32768 3 [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c6
  have c7 : search [(x5.prod, 65537, succProd x5, 65536, 3, [], q5),
      (x6.prod, 32769, succProd x6, 32768, 3, [], q6)]
      100000 2049 2048 2 [] q7 (succProd x7) x7.prod
      (genZ 2049 q7 (succProd x7) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d7 : ∀ X, Inv P X 2049 2048 2 [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      · exact d6
      ) _ _ _ _ _ _ _ _ (by norm_num) c7
  have c8 : search []
      100000 8193 8192 2 [] q8 (succProd x8) x8.prod
      (genZ 8193 q8 (succProd x8) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d8 : ∀ X, Inv P X 8193 8192 2 [] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c8
  have c9 : search []
      100000 131073 131072 3 [] q9 (succProd x9) x9.prod
      (genZ 131073 q9 (succProd x9) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d9 : ∀ X, Inv P X 131073 131072 3 [] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c9
  have c10 : search [(x9.prod, 131073, succProd x9, 131072, 3, [], q9)]
      100000 65537 65536 3 [] q10 (succProd x10) x10.prod
      (genZ 65537 q10 (succProd x10) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d10 : ∀ X, Inv P X 65537 65536 3 [] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d9
      ) _ _ _ _ _ _ _ _ (by norm_num) c10
  have c11 : search []
      100000 262145 262144 3 [] q11 (succProd x11) x11.prod
      (genZ 262145 q11 (succProd x11) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d11 : ∀ X, Inv P X 262145 262144 3 [] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c11
  have c12 : search [(x11.prod, 262145, succProd x11, 262144, 3, [], q11)]
      100000 8193 8192 2 [] q12 (succProd x12) x12.prod
      (genZ 8193 q12 (succProd x12) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d12 : ∀ X, Inv P X 8193 8192 2 [] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d11
      ) _ _ _ _ _ _ _ _ (by norm_num) c12
  have c13 : search []
      100000 131073 131072 3 [] q13 (succProd x13) x13.prod
      (genZ 131073 q13 (succProd x13) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d13 : ∀ X, Inv P X 131073 131072 3 [] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c13
  have c14 : search [(x13.prod, 131073, succProd x13, 131072, 3, [], q13)]
      100000 65537 65536 3 [] q14 (succProd x14) x14.prod
      (genZ 65537 q14 (succProd x14) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d14 : ∀ X, Inv P X 65537 65536 3 [] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d13
      ) _ _ _ _ _ _ _ _ (by norm_num) c14
  have c15 : search []
      100000 65537 65536 3 [] q15 (succProd x15) x15.prod
      (genZ 65537 q15 (succProd x15) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d15 : ∀ X, Inv P X 65537 65536 3 [] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c15
  have c16 : search [(x10.prod, 65537, succProd x10, 65536, 3, [], q10),
      (x12.prod, 8193, succProd x12, 8192, 2, [], q12),
      (x14.prod, 65537, succProd x14, 65536, 3, [], q14),
      (x15.prod, 65537, succProd x15, 65536, 3, [], q15)]
      100000 4097 4096 2 [] q16 (succProd x16) x16.prod
      (genZ 4097 q16 (succProd x16) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d16 : ∀ X, Inv P X 4097 4096 2 [] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d10
      · exact d12
      · exact d14
      · exact d15
      ) _ _ _ _ _ _ _ _ (by norm_num) c16
  have c17 : search []
      100000 16385 16384 2 [] q17 (succProd x17) x17.prod
      (genZ 16385 q17 (succProd x17) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d17 : ∀ X, Inv P X 16385 16384 2 [] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c17
  have c18 : search []
      100000 65537 65536 3 [] q18 (succProd x18) x18.prod
      (genZ 65537 q18 (succProd x18) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d18 : ∀ X, Inv P X 65537 65536 3 [] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c18
  have c19 : search []
      100000 524289 524288 3 [] q19 (succProd x19) x19.prod
      (genZ 524289 q19 (succProd x19) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d19 : ∀ X, Inv P X 524289 524288 3 [] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c19
  have c20 : search []
      100000 524289 524288 3 [] q20 (succProd x20) x20.prod
      (genZ 524289 q20 (succProd x20) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d20 : ∀ X, Inv P X 524289 524288 3 [] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c20
  have c21 : search [(x19.prod, 524289, succProd x19, 524288, 3, [], q19),
      (x20.prod, 524289, succProd x20, 524288, 3, [], q20)]
      100000 65537 65536 3 [] q21 (succProd x21) x21.prod
      (genZ 65537 q21 (succProd x21) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d21 : ∀ X, Inv P X 65537 65536 3 [] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d19
      · exact d20
      ) _ _ _ _ _ _ _ _ (by norm_num) c21
  have c22 : search []
      100000 65537 65536 3 [] q22 (succProd x22) x22.prod
      (genZ 65537 q22 (succProd x22) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d22 : ∀ X, Inv P X 65537 65536 3 [] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c22
  have c23 : search []
      100000 524289 524288 3 [] q23 (succProd x23) x23.prod
      (genZ 524289 q23 (succProd x23) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d23 : ∀ X, Inv P X 524289 524288 3 [] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c23
  have c24 : search [(x23.prod, 524289, succProd x23, 524288, 3, [], q23)]
      100000 65537 65536 3 [] q24 (succProd x24) x24.prod
      (genZ 65537 q24 (succProd x24) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d24 : ∀ X, Inv P X 65537 65536 3 [] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d23
      ) _ _ _ _ _ _ _ _ (by norm_num) c24
  have c25 : search []
      100000 262145 262144 3 [] q25 (succProd x25) x25.prod
      (genZ 262145 q25 (succProd x25) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d25 : ∀ X, Inv P X 262145 262144 3 [] q25 (succProd x25) x25.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c25
  have c26 : search []
      100000 262145 262144 3 [] q26 (succProd x26) x26.prod
      (genZ 262145 q26 (succProd x26) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d26 : ∀ X, Inv P X 262145 262144 3 [] q26 (succProd x26) x26.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c26
  have c27 : search []
      100000 524289 524288 3 [] q27 (succProd x27) x27.prod
      (genZ 524289 q27 (succProd x27) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d27 : ∀ X, Inv P X 524289 524288 3 [] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c27
  have c28 : search [(x25.prod, 262145, succProd x25, 262144, 3, [], q25),
      (x26.prod, 262145, succProd x26, 262144, 3, [], q26),
      (x27.prod, 524289, succProd x27, 524288, 3, [], q27)]
      100000 131073 131072 3 [] q28 (succProd x28) x28.prod
      (genZ 131073 q28 (succProd x28) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d28 : ∀ X, Inv P X 131073 131072 3 [] q28 (succProd x28) x28.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d25
      · exact d26
      · exact d27
      ) _ _ _ _ _ _ _ _ (by norm_num) c28
  have c29 : search []
      100000 262145 262144 3 [] q29 (succProd x29) x29.prod
      (genZ 262145 q29 (succProd x29) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d29 : ∀ X, Inv P X 262145 262144 3 [] q29 (succProd x29) x29.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c29
  have c30 : search []
      100000 262145 262144 3 [] q30 (succProd x30) x30.prod
      (genZ 262145 q30 (succProd x30) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d30 : ∀ X, Inv P X 262145 262144 3 [] q30 (succProd x30) x30.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c30
  have c31 : search [(x29.prod, 262145, succProd x29, 262144, 3, [], q29),
      (x30.prod, 262145, succProd x30, 262144, 3, [], q30)]
      100000 131073 131072 3 [] q31 (succProd x31) x31.prod
      (genZ 131073 q31 (succProd x31) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d31 : ∀ X, Inv P X 131073 131072 3 [] q31 (succProd x31) x31.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d29
      · exact d30
      ) _ _ _ _ _ _ _ _ (by norm_num) c31
  have c32 : search [(x28.prod, 131073, succProd x28, 131072, 3, [], q28),
      (x31.prod, 131073, succProd x31, 131072, 3, [], q31)]
      100000 65537 65536 3 [] q32 (succProd x32) x32.prod
      (genZ 65537 q32 (succProd x32) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d32 : ∀ X, Inv P X 65537 65536 3 [] q32 (succProd x32) x32.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d28
      · exact d31
      ) _ _ _ _ _ _ _ _ (by norm_num) c32
  have c33 : search [(x24.prod, 65537, succProd x24, 65536, 3, [], q24),
      (x32.prod, 65537, succProd x32, 65536, 3, [], q32)]
      100000 32769 32768 3 [] q33 (succProd x33) x33.prod
      (genZ 32769 q33 (succProd x33) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d33 : ∀ X, Inv P X 32769 32768 3 [] q33 (succProd x33) x33.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d24
      · exact d32
      ) _ _ _ _ _ _ _ _ (by norm_num) c33
  have c34 : search []
      100000 65537 65536 3 [] q34 (succProd x34) x34.prod
      (genZ 65537 q34 (succProd x34) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d34 : ∀ X, Inv P X 65537 65536 3 [] q34 (succProd x34) x34.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c34
  have c35 : search [(x18.prod, 65537, succProd x18, 65536, 3, [], q18),
      (x21.prod, 65537, succProd x21, 65536, 3, [], q21),
      (x22.prod, 65537, succProd x22, 65536, 3, [], q22),
      (x33.prod, 32769, succProd x33, 32768, 3, [], q33),
      (x34.prod, 65537, succProd x34, 65536, 3, [], q34)]
      100000 8193 8192 2 [] q35 (succProd x35) x35.prod
      (genZ 8193 q35 (succProd x35) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d35 : ∀ X, Inv P X 8193 8192 2 [] q35 (succProd x35) x35.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d18
      · exact d21
      · exact d22
      · exact d33
      · exact d34
      ) _ _ _ _ _ _ _ _ (by norm_num) c35
  have c36 : search []
      100000 65537 65536 3 [] q36 (succProd x36) x36.prod
      (genZ 65537 q36 (succProd x36) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d36 : ∀ X, Inv P X 65537 65536 3 [] q36 (succProd x36) x36.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c36
  have c37 : search [(x36.prod, 65537, succProd x36, 65536, 3, [], q36)]
      100000 8193 8192 2 [] q37 (succProd x37) x37.prod
      (genZ 8193 q37 (succProd x37) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d37 : ∀ X, Inv P X 8193 8192 2 [] q37 (succProd x37) x37.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d36
      ) _ _ _ _ _ _ _ _ (by norm_num) c37
  have c38 : search [(x17.prod, 16385, succProd x17, 16384, 2, [], q17),
      (x35.prod, 8193, succProd x35, 8192, 2, [], q35),
      (x37.prod, 8193, succProd x37, 8192, 2, [], q37)]
      100000 4097 4096 2 [] q38 (succProd x38) x38.prod
      (genZ 4097 q38 (succProd x38) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d38 : ∀ X, Inv P X 4097 4096 2 [] q38 (succProd x38) x38.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d17
      · exact d35
      · exact d37
      ) _ _ _ _ _ _ _ _ (by norm_num) c38
  have c39 : search [(x16.prod, 4097, succProd x16, 4096, 2, [], q16),
      (x38.prod, 4097, succProd x38, 4096, 2, [], q38)]
      100000 1025 1024 2 [] q39 (succProd x39) x39.prod
      (genZ 1025 q39 (succProd x39) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d39 : ∀ X, Inv P X 1025 1024 2 [] q39 (succProd x39) x39.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d16
      · exact d38
      ) _ _ _ _ _ _ _ _ (by norm_num) c39
  have c40 : search [(x7.prod, 2049, succProd x7, 2048, 2, [], q7),
      (x8.prod, 8193, succProd x8, 8192, 2, [], q8),
      (x39.prod, 1025, succProd x39, 1024, 2, [], q39)]
      100000 513 512 2 [547] q40 (succProd x40) x40.prod
      (genZ 513 q40 (succProd x40) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d40 : ∀ X, Inv P X 513 512 2 [547] q40 (succProd x40) x40.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      · exact d8
      · exact d39
      ) _ _ _ _ _ _ _ _ (by norm_num) c40
  have c41 : search []
      100000 32769 32768 3 [] q41 (succProd x41) x41.prod
      (genZ 32769 q41 (succProd x41) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d41 : ∀ X, Inv P X 32769 32768 3 [] q41 (succProd x41) x41.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c41
  have c42 : search []
      100000 262145 262144 3 [] q42 (succProd x42) x42.prod
      (genZ 262145 q42 (succProd x42) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d42 : ∀ X, Inv P X 262145 262144 3 [] q42 (succProd x42) x42.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c42
  have c43 : search []
      100000 262145 262144 3 [] q43 (succProd x43) x43.prod
      (genZ 262145 q43 (succProd x43) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d43 : ∀ X, Inv P X 262145 262144 3 [] q43 (succProd x43) x43.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c43
  have c44 : search []
      100000 262145 262144 3 [] q44 (succProd x44) x44.prod
      (genZ 262145 q44 (succProd x44) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d44 : ∀ X, Inv P X 262145 262144 3 [] q44 (succProd x44) x44.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c44
  have c45 : search []
      100000 68719476737 68719476736 5 [] q45 (succProd x45) x45.prod
      (genZ 68719476737 q45 (succProd x45) 8 1 (2 * 68719476736) []) = true := by
    decide +kernel
  have d45 : ∀ X, Inv P X 68719476737 68719476736 5 [] q45 (succProd x45) x45.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c45
  have c46 : search []
      100000 33554433 33554432 4 [] q46 (succProd x46) x46.prod
      (genZ 33554433 q46 (succProd x46) 8 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d46 : ∀ X, Inv P X 33554433 33554432 4 [] q46 (succProd x46) x46.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c46
  have c47 : search [(x46.prod, 33554433, succProd x46, 33554432, 4, [], q46)]
      100000 16777217 16777216 4 [] q47 (succProd x47) x47.prod
      (genZ 16777217 q47 (succProd x47) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d47 : ∀ X, Inv P X 16777217 16777216 4 [] q47 (succProd x47) x47.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d46
      ) _ _ _ _ _ _ _ _ (by norm_num) c47
  have c48 : search []
      100000 4194305 4194304 3 [] q48 (succProd x48) x48.prod
      (genZ 4194305 q48 (succProd x48) 8 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d48 : ∀ X, Inv P X 4194305 4194304 3 [] q48 (succProd x48) x48.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c48
  have c49 : search [(x45.prod, 68719476737, succProd x45, 68719476736, 5, [], q45),
      (x47.prod, 16777217, succProd x47, 16777216, 4, [], q47),
      (x48.prod, 4194305, succProd x48, 4194304, 3, [], q48)]
      100000 2097153 2097152 3 [] q49 (succProd x49) x49.prod
      (genZ 2097153 q49 (succProd x49) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d49 : ∀ X, Inv P X 2097153 2097152 3 [] q49 (succProd x49) x49.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d45
      · exact d47
      · exact d48
      ) _ _ _ _ _ _ _ _ (by norm_num) c49
  have c50 : search []
      100000 524289 524288 3 [] q50 (succProd x50) x50.prod
      (genZ 524289 q50 (succProd x50) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d50 : ∀ X, Inv P X 524289 524288 3 [] q50 (succProd x50) x50.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c50
  have c51 : search []
      100000 2097153 2097152 3 [] q51 (succProd x51) x51.prod
      (genZ 2097153 q51 (succProd x51) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d51 : ∀ X, Inv P X 2097153 2097152 3 [] q51 (succProd x51) x51.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c51
  have c52 : search [(x51.prod, 2097153, succProd x51, 2097152, 3, [], q51)]
      100000 262145 262144 3 [] q52 (succProd x52) x52.prod
      (genZ 262145 q52 (succProd x52) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d52 : ∀ X, Inv P X 262145 262144 3 [] q52 (succProd x52) x52.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d51
      ) _ _ _ _ _ _ _ _ (by norm_num) c52
  have c53 : search [(x43.prod, 262145, succProd x43, 262144, 3, [], q43),
      (x44.prod, 262145, succProd x44, 262144, 3, [], q44),
      (x49.prod, 2097153, succProd x49, 2097152, 3, [], q49),
      (x50.prod, 524289, succProd x50, 524288, 3, [], q50),
      (x52.prod, 262145, succProd x52, 262144, 3, [], q52)]
      100000 131073 131072 3 [] q53 (succProd x53) x53.prod
      (genZ 131073 q53 (succProd x53) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d53 : ∀ X, Inv P X 131073 131072 3 [] q53 (succProd x53) x53.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d43
      · exact d44
      · exact d49
      · exact d50
      · exact d52
      ) _ _ _ _ _ _ _ _ (by norm_num) c53
  have c54 : search [(x53.prod, 131073, succProd x53, 131072, 3, [], q53)]
      100000 65537 65536 3 [] q54 (succProd x54) x54.prod
      (genZ 65537 q54 (succProd x54) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d54 : ∀ X, Inv P X 65537 65536 3 [] q54 (succProd x54) x54.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d53
      ) _ _ _ _ _ _ _ _ (by norm_num) c54
  have c55 : search []
      100000 524289 524288 3 [] q55 (succProd x55) x55.prod
      (genZ 524289 q55 (succProd x55) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d55 : ∀ X, Inv P X 524289 524288 3 [] q55 (succProd x55) x55.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c55
  have c56 : search [(x55.prod, 524289, succProd x55, 524288, 3, [], q55)]
      100000 32769 32768 3 [] q56 (succProd x56) x56.prod
      (genZ 32769 q56 (succProd x56) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d56 : ∀ X, Inv P X 32769 32768 3 [] q56 (succProd x56) x56.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d55
      ) _ _ _ _ _ _ _ _ (by norm_num) c56
  have c57 : search [(x54.prod, 65537, succProd x54, 65536, 3, [], q54),
      (x56.prod, 32769, succProd x56, 32768, 3, [], q56)]
      100000 8193 8192 2 [] q57 (succProd x57) x57.prod
      (genZ 8193 q57 (succProd x57) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d57 : ∀ X, Inv P X 8193 8192 2 [] q57 (succProd x57) x57.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d54
      · exact d56
      ) _ _ _ _ _ _ _ _ (by norm_num) c57
  have c58 : search []
      100000 65537 65536 3 [] q58 (succProd x58) x58.prod
      (genZ 65537 q58 (succProd x58) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d58 : ∀ X, Inv P X 65537 65536 3 [] q58 (succProd x58) x58.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c58
  have c59 : search [(x58.prod, 65537, succProd x58, 65536, 3, [], q58)]
      100000 8193 8192 2 [] q59 (succProd x59) x59.prod
      (genZ 8193 q59 (succProd x59) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d59 : ∀ X, Inv P X 8193 8192 2 [] q59 (succProd x59) x59.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d58
      ) _ _ _ _ _ _ _ _ (by norm_num) c59
  have c60 : search []
      100000 32769 32768 3 [] q60 (succProd x60) x60.prod
      (genZ 32769 q60 (succProd x60) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d60 : ∀ X, Inv P X 32769 32768 3 [] q60 (succProd x60) x60.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c60
  have c61 : search [(x60.prod, 32769, succProd x60, 32768, 3, [], q60)]
      100000 4097 4096 2 [] q61 (succProd x61) x61.prod
      (genZ 4097 q61 (succProd x61) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d61 : ∀ X, Inv P X 4097 4096 2 [] q61 (succProd x61) x61.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d60
      ) _ _ _ _ _ _ _ _ (by norm_num) c61
  have c62 : search []
      100000 8193 8192 2 [] q62 (succProd x62) x62.prod
      (genZ 8193 q62 (succProd x62) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d62 : ∀ X, Inv P X 8193 8192 2 [] q62 (succProd x62) x62.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c62
  have c63 : search []
      100000 262145 262144 3 [] q63 (succProd x63) x63.prod
      (genZ 262145 q63 (succProd x63) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d63 : ∀ X, Inv P X 262145 262144 3 [] q63 (succProd x63) x63.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c63
  have c64 : search [(x63.prod, 262145, succProd x63, 262144, 3, [], q63)]
      100000 16385 16384 2 [] q64 (succProd x64) x64.prod
      (genZ 16385 q64 (succProd x64) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d64 : ∀ X, Inv P X 16385 16384 2 [] q64 (succProd x64) x64.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d63
      ) _ _ _ _ _ _ _ _ (by norm_num) c64
  have c65 : search []
      100000 524289 524288 3 [] q65 (succProd x65) x65.prod
      (genZ 524289 q65 (succProd x65) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d65 : ∀ X, Inv P X 524289 524288 3 [] q65 (succProd x65) x65.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c65
  have c66 : search [(x65.prod, 524289, succProd x65, 524288, 3, [], q65)]
      100000 16385 16384 2 [] q66 (succProd x66) x66.prod
      (genZ 16385 q66 (succProd x66) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d66 : ∀ X, Inv P X 16385 16384 2 [] q66 (succProd x66) x66.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d65
      ) _ _ _ _ _ _ _ _ (by norm_num) c66
  have c67 : search [(x64.prod, 16385, succProd x64, 16384, 2, [], q64),
      (x66.prod, 16385, succProd x66, 16384, 2, [], q66)]
      100000 8193 8192 2 [] q67 (succProd x67) x67.prod
      (genZ 8193 q67 (succProd x67) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d67 : ∀ X, Inv P X 8193 8192 2 [] q67 (succProd x67) x67.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d64
      · exact d66
      ) _ _ _ _ _ _ _ _ (by norm_num) c67
  have c68 : search []
      100000 32769 32768 3 [] q68 (succProd x68) x68.prod
      (genZ 32769 q68 (succProd x68) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d68 : ∀ X, Inv P X 32769 32768 3 [] q68 (succProd x68) x68.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c68
  have c69 : search []
      100000 16385 16384 2 [] q69 (succProd x69) x69.prod
      (genZ 16385 q69 (succProd x69) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d69 : ∀ X, Inv P X 16385 16384 2 [] q69 (succProd x69) x69.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c69
  have c70 : search []
      100000 16385 16384 2 [] q70 (succProd x70) x70.prod
      (genZ 16385 q70 (succProd x70) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d70 : ∀ X, Inv P X 16385 16384 2 [] q70 (succProd x70) x70.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c70
  have c71 : search [(x62.prod, 8193, succProd x62, 8192, 2, [], q62),
      (x67.prod, 8193, succProd x67, 8192, 2, [], q67),
      (x68.prod, 32769, succProd x68, 32768, 3, [], q68),
      (x69.prod, 16385, succProd x69, 16384, 2, [], q69),
      (x70.prod, 16385, succProd x70, 16384, 2, [], q70)]
      100000 4097 4096 2 [] q71 (succProd x71) x71.prod
      (genZ 4097 q71 (succProd x71) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d71 : ∀ X, Inv P X 4097 4096 2 [] q71 (succProd x71) x71.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d62
      · exact d67
      · exact d68
      · exact d69
      · exact d70
      ) _ _ _ _ _ _ _ _ (by norm_num) c71
  have c72 : search [(x41.prod, 32769, succProd x41, 32768, 3, [], q41),
      (x42.prod, 262145, succProd x42, 262144, 3, [], q42),
      (x57.prod, 8193, succProd x57, 8192, 2, [], q57),
      (x59.prod, 8193, succProd x59, 8192, 2, [], q59),
      (x61.prod, 4097, succProd x61, 4096, 2, [], q61),
      (x71.prod, 4097, succProd x71, 4096, 2, [], q71)]
      100000 1025 1024 2 [] q72 (succProd x72) x72.prod
      (genZ 1025 q72 (succProd x72) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d72 : ∀ X, Inv P X 1025 1024 2 [] q72 (succProd x72) x72.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d41
      · exact d42
      · exact d57
      · exact d59
      · exact d61
      · exact d71
      ) _ _ _ _ _ _ _ _ (by norm_num) c72
  have c73 : search []
      100000 8193 8192 2 [] q73 (succProd x73) x73.prod
      (genZ 8193 q73 (succProd x73) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d73 : ∀ X, Inv P X 8193 8192 2 [] q73 (succProd x73) x73.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c73
  have c74 : search []
      100000 4097 4096 2 [] q74 (succProd x74) x74.prod
      (genZ 4097 q74 (succProd x74) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d74 : ∀ X, Inv P X 4097 4096 2 [] q74 (succProd x74) x74.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c74
  have c75 : search []
      100000 131073 131072 3 [] q75 (succProd x75) x75.prod
      (genZ 131073 q75 (succProd x75) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d75 : ∀ X, Inv P X 131073 131072 3 [] q75 (succProd x75) x75.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c75
  have c76 : search [(x75.prod, 131073, succProd x75, 131072, 3, [], q75)]
      100000 8193 8192 2 [] q76 (succProd x76) x76.prod
      (genZ 8193 q76 (succProd x76) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d76 : ∀ X, Inv P X 8193 8192 2 [] q76 (succProd x76) x76.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d75
      ) _ _ _ _ _ _ _ _ (by norm_num) c76
  have c77 : search [(x76.prod, 8193, succProd x76, 8192, 2, [], q76)]
      100000 2049 2048 2 [] q77 (succProd x77) x77.prod
      (genZ 2049 q77 (succProd x77) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d77 : ∀ X, Inv P X 2049 2048 2 [] q77 (succProd x77) x77.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d76
      ) _ _ _ _ _ _ _ _ (by norm_num) c77
  have c78 : search []
      100000 65537 65536 3 [] q78 (succProd x78) x78.prod
      (genZ 65537 q78 (succProd x78) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d78 : ∀ X, Inv P X 65537 65536 3 [] q78 (succProd x78) x78.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c78
  have c79 : search [(x78.prod, 65537, succProd x78, 65536, 3, [], q78)]
      100000 8193 8192 2 [] q79 (succProd x79) x79.prod
      (genZ 8193 q79 (succProd x79) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d79 : ∀ X, Inv P X 8193 8192 2 [] q79 (succProd x79) x79.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d78
      ) _ _ _ _ _ _ _ _ (by norm_num) c79
  have c80 : search []
      100000 4097 4096 2 [] q80 (succProd x80) x80.prod
      (genZ 4097 q80 (succProd x80) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d80 : ∀ X, Inv P X 4097 4096 2 [] q80 (succProd x80) x80.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c80
  have c81 : search []
      100000 2097153 2097152 3 [] q81 (succProd x81) x81.prod
      (genZ 2097153 q81 (succProd x81) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d81 : ∀ X, Inv P X 2097153 2097152 3 [] q81 (succProd x81) x81.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c81
  have c82 : search []
      100000 1048577 1048576 3 [] q82 (succProd x82) x82.prod
      (genZ 1048577 q82 (succProd x82) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d82 : ∀ X, Inv P X 1048577 1048576 3 [] q82 (succProd x82) x82.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c82
  have c83 : search []
      100000 32769 32768 3 [] q83 (succProd x83) x83.prod
      (genZ 32769 q83 (succProd x83) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d83 : ∀ X, Inv P X 32769 32768 3 [] q83 (succProd x83) x83.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c83
  have c84 : search [(x81.prod, 2097153, succProd x81, 2097152, 3, [], q81),
      (x82.prod, 1048577, succProd x82, 1048576, 3, [], q82),
      (x83.prod, 32769, succProd x83, 32768, 3, [], q83)]
      100000 8193 8192 2 [] q84 (succProd x84) x84.prod
      (genZ 8193 q84 (succProd x84) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d84 : ∀ X, Inv P X 8193 8192 2 [] q84 (succProd x84) x84.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d81
      · exact d82
      · exact d83
      ) _ _ _ _ _ _ _ _ (by norm_num) c84
  have c85 : search [(x80.prod, 4097, succProd x80, 4096, 2, [], q80),
      (x84.prod, 8193, succProd x84, 8192, 2, [], q84)]
      100000 1025 1024 2 [] q85 (succProd x85) x85.prod
      (genZ 1025 q85 (succProd x85) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d85 : ∀ X, Inv P X 1025 1024 2 [] q85 (succProd x85) x85.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d80
      · exact d84
      ) _ _ _ _ _ _ _ _ (by norm_num) c85
  have c86 : search [(x74.prod, 4097, succProd x74, 4096, 2, [], q74),
      (x77.prod, 2049, succProd x77, 2048, 2, [], q77),
      (x79.prod, 8193, succProd x79, 8192, 2, [], q79),
      (x85.prod, 1025, succProd x85, 1024, 2, [], q85)]
      100000 513 512 2 [547] q86 (succProd x86) x86.prod
      (genZ 513 q86 (succProd x86) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d86 : ∀ X, Inv P X 513 512 2 [547] q86 (succProd x86) x86.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d74
      · exact d77
      · exact d79
      · exact d85
      ) _ _ _ _ _ _ _ _ (by norm_num) c86
  have c87 : search []
      100000 65537 65536 3 [] q87 (succProd x87) x87.prod
      (genZ 65537 q87 (succProd x87) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d87 : ∀ X, Inv P X 65537 65536 3 [] q87 (succProd x87) x87.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c87
  have c88 : search []
      100000 4097 4096 2 [] q88 (succProd x88) x88.prod
      (genZ 4097 q88 (succProd x88) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d88 : ∀ X, Inv P X 4097 4096 2 [] q88 (succProd x88) x88.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c88
  have c89 : search []
      100000 2049 2048 2 [] q89 (succProd x89) x89.prod
      (genZ 2049 q89 (succProd x89) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d89 : ∀ X, Inv P X 2049 2048 2 [] q89 (succProd x89) x89.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ (by norm_num) c89
  have c90 : search [(x40.prod, 513, succProd x40, 512, 2, [547], q40),
      (x72.prod, 1025, succProd x72, 1024, 2, [], q72),
      (x73.prod, 8193, succProd x73, 8192, 2, [], q73),
      (x86.prod, 513, succProd x86, 512, 2, [547], q86),
      (x87.prod, 65537, succProd x87, 65536, 3, [], q87),
      (x88.prod, 4097, succProd x88, 4096, 2, [], q88),
      (x89.prod, 2049, succProd x89, 2048, 2, [], q89)]
      100000 65 64 1 [137, 257, 547] q90 (succProd x90) x90.prod
      (genZ 65 q90 (succProd x90) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d90 : ∀ X, Inv P X 65 64 1 [137, 257, 547] q90 (succProd x90) x90.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d40
      · exact d72
      · exact d73
      · exact d86
      · exact d87
      · exact d88
      · exact d89
      ) _ _ _ _ _ _ _ _ (by norm_num) c90
  have c91 : search [(x1.prod, 513, succProd x1, 512, 2, [547], q1),
      (x90.prod, 65, succProd x90, 64, 1, [137, 257, 547], q90)]
      100000 17 16 1 [23, 43, 137, 257, 547] q91 (succProd x91) x91.prod
      (genZ 17 q91 (succProd x91) 8 1 (2 * 16) []) = true := by
    decide +kernel
  have d91 : ∀ X, Inv P X 17 16 1 [23, 43, 137, 257, 547] q91 (succProd x91) x91.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1
      · exact d90
      ) _ _ _ _ _ _ _ _ (by norm_num) c91
  have cRoot : search [(x91.prod, 17, succProd x91, 16, 1, [23, 43, 137, 257, 547], q91)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 8 1 (2 * 2 ^ Nat.log2 3) []) = true := by
    decide +kernel
  have dRoot : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d91
      ) _ _ _ _ _ _ _ _ (by norm_num) cRoot
  exact dRoot

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H3 := by
  refine ⟨63, fun n h hS he hcls hn47 hn61 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h47P : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => hn47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have h61P : 61 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => hn61 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h47P h61P
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      h47 := h47P
      h61 := h61P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_mod16_h3


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H3 :=
  OMA.P_Erdos1052_z3_e7_mod16_h3.step_proof

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1.H2 := by
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro n h0 h1 h2 h3 h4 h5 _ _
  exact hA n h0 h1 h2 h3 h4 h5
