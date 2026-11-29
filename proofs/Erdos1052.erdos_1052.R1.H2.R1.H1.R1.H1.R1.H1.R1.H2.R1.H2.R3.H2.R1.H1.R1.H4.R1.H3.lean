import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1

-- uses note #308481
-- Finite search and certificate adapted from Saevarl, commit 07133d5ada70614083a777d1b049ead4a4d51a2f.

/-! Finite search for the case with both 19 and 47 absent. Search definitions and soundness proof adapted from @aroth01, with closed root 17 and a new certificate. -/
namespace OMA.BoundNeitherResidue

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

end OMA.BoundNeitherResidue

namespace OMA.BoundNeitherSearch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.BoundNeitherResidue (dvd17)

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
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 19) (Nat.beq v 47))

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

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
  hno47 : 47 ∉ P
  hno19 : 19 ∉ P
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.hno19 (e ▸ hp), fun e => C.hno47 (e ▸ hp)⟩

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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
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

def x0 : List ℕ := [17,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 236722818618279192940415729050350307369837469368320 118415903141573955169519269668704918784754878843815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)] 37727546394130245504458424996671126133621947105280 18872564087683871808711419260046461120508996129245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d2 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 210277767620147790293514982690652160 105194714476900096283004926732570995 → False := by
    refine chunk_sound C [(118415903141573955169519269668704918784754878843815,524289,236722818618279192940415729050350307369837469368320,524288,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]), (18872564087683871808711419260046461120508996129245,131073,37727546394130245504458424996671126133621947105280,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
    · exact d1
  have d3 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)] 24018682493793664602155023073280 12017007170110111493299944403435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)] 587804346001538081095680 294184662079901492955055 → False := by
    refine chunk_sound C [(105194714476900096283004926732570995,8193,210277767620147790293514982690652160,8192,2,[],[(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]), (12017007170110111493299944403435,8193,24018682493793664602155023073280,8192,2,[],[(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
    · exact d3
  have d5 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (59, 32)] 10353679312062609084737130768445478501468370426954686901780480 5179207341528743925778280505747206979434878977952293584212585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d6 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 768289964635831764332707968621946107231322767360 384320951403819904054385971344074745333755415145 → False := by
    refine chunk_sound C [(5179207341528743925778280505747206979434878977952293584212585,8388609,10353679312062609084737130768445478501468370426954686901780480,8388608,4,[],[(7995391, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (59, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d5
  have d7 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 682461874996068263178473759047680 341411344910999645071077976773085 → False := by
    refine chunk_sound C [(384320951403819904054385971344074745333755415145,1048577,768289964635831764332707968621946107231322767360,1048576,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
  have d8 : ∀ X, Inv P X 262145 262144 3 [] [(210943, 131072), (131071, 65536), (15607, 8192), (191, 128), (127, 64), (79, 64), (43, 32)] 3961201663527571646073095892465045177630720 1981520419828612669359455598306863414827465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 8193 8192 2 [] [(1951, 1024), (191, 128), (127, 64), (79, 64), (103, 64), (43, 32)] 9179152667160018674390138880 4592058274251712504077252415 → False := by
    refine chunk_sound C [(1981520419828612669359455598306863414827465,262145,3961201663527571646073095892465045177630720,262144,3,[],[(210943, 131072), (131071, 65536), (15607, 8192), (191, 128), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
  have d10 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)] 170331671531685580781143123375996942638120960 85205955539538103705097577579915925093724305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)] 83260348749520328107773798603816960 41652771890849608453497370041269065 → False := by
    refine chunk_sound C [(85205955539538103705097577579915925093724305,131073,170331671531685580781143123375996942638120960,131072,3,[],[(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
  have d12 : ∀ X, Inv P X 513 512 2 [547] [(257, 256), (127, 64), (79, 64), (103, 64), (61, 32)] 6318896719516534371778560 3167013228503278258559455 → False := by
    refine chunk_sound C [(41652771890849608453497370041269065,8193,83260348749520328107773798603816960,8192,2,[],[(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
  have d13 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 17275864959106734159208545013917167533424640 8641955027539964792286678027169040344313815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 65537 65536 3 [] [(6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 131804389641622422479313240157449093120 65933387458247551268294878555660980265 → False := by
    refine chunk_sound C [(8641955027539964792286678027169040344313815,262145,17275864959106734159208545013917167533424640,262144,3,[],[(131071, 65536), (6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d13
  have d15 : ∀ X, Inv P X 65537 65536 3 [] [(16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (127, 64)] 1317164157882337278034728679487027346703643867873280 658893501344331179171215109227360620970315089250855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (48991, 32768), (10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (127, 64), (103, 64)] 320812164442734234479118895505671490514747332613352980480 160481219890473687602132069817374173633497749395451944285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64)] 317029540745358024478097297301244477440 158619332773911505401690659280602441245 → False := by
    refine chunk_sound C [(658893501344331179171215109227360620970315089250855,65537,1317164157882337278034728679487027346703643867873280,65536,3,[],[(16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (127, 64)]), (160481219890473687602132069817374173633497749395451944285,131073,320812164442734234479118895505671490514747332613352980480,131072,3,[],[(131071, 65536), (48991, 32768), (10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d15
    · exact d16
  have d18 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 7031230943044574304582846382080 3519003347457950992152373425565 → False := by
    refine chunk_sound C [(65933387458247551268294878555660980265,65537,131804389641622422479313240157449093120,65536,3,[],[(6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)]), (158619332773911505401690659280602441245,8193,317029540745358024478097297301244477440,8192,2,[],[(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d14
    · exact d17
  have d19 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 1734937089373493642583054722339130861961746981369769754442470522880 867865218203659670631821927930908599509386571187936893870758962745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X 2097153 2097152 3 [] [(210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 12327660502125624578932046522478392986179539860193280 6166650483639019529623469375818321262686682284688785 → False := by
    refine chunk_sound C [(867865218203659670631821927930908599509386571187936893870758962745,33554433,1734937089373493642583054722339130861961746981369769754442470522880,33554432,4,[],[(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d19
  have d21 : ∀ X, Inv P X 1048577 1048576 3 [] [(699007, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)] 22454968387063741492166035956909230199155719383388621336781783040 11232626319929253134762846464542656066187641219921474912093418385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 30639622218875338759287416599557947616135555380674560 15326864044389482619132656161331071426168266285170065 → False := by
    refine chunk_sound C [(11232626319929253134762846464542656066187641219921474912093418385,1048577,22454968387063741492166035956909230199155719383388621336781783040,1048576,3,[],[(699007, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
  have d23 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 58440441549063375013899644087901969177504645120 29233728939282268336107239281788546018055504495 → False := by
    refine chunk_sound C [(6166650483639019529623469375818321262686682284688785,2097153,12327660502125624578932046522478392986179539860193280,2097152,3,[],[(210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)]), (15326864044389482619132656161331071426168266285170065,524289,30639622218875338759287416599557947616135555380674560,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d20
    · exact d22
  have d24 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 445865185158259391890713837340560677928960 223037353337368817939187457803698346835345 → False := by
    refine chunk_sound C [(29233728939282268336107239281788546018055504495,131073,58440441549063375013899644087901969177504645120,131072,3,[],[(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 16777217 16777216 4 [] [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)] 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640 3278062946326540854811484158253380778600419951824147684361329225207795900529994541145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d26 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1445180163990815988843568145073183043039194530020868839644510489764699433861120 722920699311240683822100562172165348196166642553044816994381312662005314518495 → False := by
    refine chunk_sound C [(3278062946326540854811484158253380778600419951824147684361329225207795900529994541145,16777217,6553128988571763358563472133926286459536022498932789169040522769544316171259100528640,16777216,4,[],[(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d25
  have d27 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1315909658211576196001186105080248858791345566786854668206080 658258603402820353327556083606203270365104775428098847237345 → False := by
    refine chunk_sound C [(722920699311240683822100562172165348196166642553044816994381312662005314518495,4194305,1445180163990815988843568145073183043039194530020868839644510489764699433861120,4194304,3,[],[(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
  have d28 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (13183, 8192), (16381, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64)] 22688241872946689012772791126435962005702177780683243520 11349456415234704770430511728972431742301655813716750855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)] 21702993456065270824392427980227925631217395048520449944198689585286546723543506743434047595527633085022689464156160 10856458551544259506125927713263102261705043336694275316497608880077147094151150007102362090398117063307299131438465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 777718897388920059718093235760540437565843997509218296988251669647320772771840 389037415770971653197479078140765929992068632692248894294916102717949743740735 → False := by
    refine chunk_sound C [(10856458551544259506125927713263102261705043336694275316497608880077147094151150007102362090398117063307299131438465,1073741825,21702993456065270824392427980227925631217395048520449944198689585286546723543506743434047595527633085022689464156160,1073741824,4,[],[(82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
  have d31 : ∀ X, Inv P X 2097153 2097152 3 [] [(1397761, 1048576), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (1531, 1024), (631, 512)] 2174401420620934498668228062812212943519394857438108480830053498121583752920810127360 1087698542631174043988594831742685455445117232121655840766333508669569087549469625855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d32 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 5665889266447230753781723582422599919759993452814465037762560 2834257658303466262035201831132687902529463536669254612009035 → False := by
    refine chunk_sound C [(389037415770971653197479078140765929992068632692248894294916102717949743740735,2097153,777718897388920059718093235760540437565843997509218296988251669647320772771840,2097152,3,[],[(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (1087698542631174043988594831742685455445117232121655840766333508669569087549469625855,2097153,2174401420620934498668228062812212943519394857438108480830053498121583752920810127360,2097152,3,[],[(1397761, 1048576), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (1531, 1024), (631, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
    · exact d31
  have d33 : ∀ X, Inv P X 33554433 33554432 4 [] [(16777183, 8388608), (1048447, 524288), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 19510645049843657702413558451899364663940614618966318684699863875876575263251297730560 9759783346812798703173481674002596072120709188509377909137251785140991798949692372395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 262145 262144 3 [] [(195967, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)] 4236101314579763293390217948816506154146038323163934060707840 2119029611594917317366506545858737138826647416134629292748395 → False := by
    refine chunk_sound C [(9759783346812798703173481674002596072120709188509377909137251785140991798949692372395,33554433,19510645049843657702413558451899364663940614618966318684699863875876575263251297730560,33554432,4,[],[(16777183, 8388608), (1048447, 524288), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 164919212337094739766241519487601263788852028375040 82498769052734472897837186219187715478613430592235 → False := by
    refine chunk_sound C [(2834257658303466262035201831132687902529463536669254612009035,262145,5665889266447230753781723582422599919759993452814465037762560,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (2119029611594917317366506545858737138826647416134629292748395,262145,4236101314579763293390217948816506154146038323163934060707840,262144,3,[],[(195967, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d32
    · exact d34
  have d36 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (15607, 8192), (5503, 4096), (631, 512)] 28820488314124537591077243868182555568314058210971606270539548506193920 14416895742775304007788741088276160086177021292203881763228537375928795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)] 801450679004265085880629967577546038968320 400971759364763346984432727962676250452435 → False := by
    refine chunk_sound C [(658258603402820353327556083606203270365104775428098847237345,262145,1315909658211576196001186105080248858791345566786854668206080,262144,3,[],[(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)]), (11349456415234704770430511728972431742301655813716750855,131073,22688241872946689012772791126435962005702177780683243520,131072,3,[],[(131071, 65536), (13183, 8192), (16381, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64)]), (82498769052734472897837186219187715478613430592235,65537,164919212337094739766241519487601263788852028375040,65536,3,[],[(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (14416895742775304007788741088276160086177021292203881763228537375928795,262145,28820488314124537591077243868182555568314058210971606270539548506193920,262144,3,[],[(262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (15607, 8192), (5503, 4096), (631, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
    · exact d28
    · exact d35
    · exact d36
  have d38 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (5503, 4096), (6121, 4096), (631, 512), (127, 64)] 3567707614729382102110026741216863155845247331957374337473799509770240 1784672290567784301839093380851699785442087734793739461149525710898485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 19271000174836809832961131032293384344073088612239782392534904553028557961961361249402880 9639909351645756693994204184344928444173840449398568685684358326611619545084456193742935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 4194305 4194304 3 [] [(2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)] 71812709703830541673846790887718013607680146890601118201660078009308065427326758393132802375680 35922781529575311859503981339107571710381205880844409403337136760466824766974359747777543220195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 8764531240975553580174308634539712839114260259881660069546482267222158868480 4384277244267436705150293563798412841836873115277378667386265717872110008415 → False := by
    refine chunk_sound C [(35922781529575311859503981339107571710381205880844409403337136760466824766974359747777543220195,4194305,71812709703830541673846790887718013607680146890601118201660078009308065427326758393132802375680,4194304,3,[],[(2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
  have d42 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 15944535808850001239814284713716593478094227925617279327818219520 7975950293779820682154745049872645595101321269956701151899584735 → False := by
    refine chunk_sound C [(9639909351645756693994204184344928444173840449398568685684358326611619545084456193742935,2097153,19271000174836809832961131032293384344073088612239782392534904553028557961961361249402880,2097152,3,[],[(2096893, 1048576), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (4384277244267436705150293563798412841836873115277378667386265717872110008415,1048577,8764531240975553580174308634539712839114260259881660069546482267222158868480,1048576,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d39
    · exact d41
  have d43 : ∀ X, Inv P X 16777217 16777216 4 [] [(6267367, 4194304), (4194271, 2097152), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 49579295372688038591005597319780557768300892589592083724929132281862505087528508327166041535567821816183767695360 24800983920377417380308312039231325548820481251338721744574994483158326965442108337376218705958334116901672854085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 42676805100985331314539271657561512026491241218440040837892014080 21348395309290824581782985078345798498653103019490241665991524855 → False := by
    refine chunk_sound C [(24800983920377417380308312039231325548820481251338721744574994483158326965442108337376218705958334116901672854085,16777217,49579295372688038591005597319780557768300892589592083724929132281862505087528508327166041535567821816183767695360,16777216,4,[],[(6267367, 4194304), (4194271, 2097152), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
  have d45 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 1242210137073768429975030875341678071074172036678942720 621403043265267171445405042182728247021757069706354455 → False := by
    refine chunk_sound C [(7975950293779820682154745049872645595101321269956701151899584735,262145,15944535808850001239814284713716593478094227925617279327818219520,262144,3,[],[(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (21348395309290824581782985078345798498653103019490241665991524855,262145,42676805100985331314539271657561512026491241218440040837892014080,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d42
    · exact d44
  have d46 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 94221035882415687953203191394241358546281252782080 47136694475101810774892288719011472883392025313385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 7696539444732534549354941299970704014563082240 3850722528804984133231949082510536139481416985 → False := by
    refine chunk_sound C [(1784672290567784301839093380851699785442087734793739461149525710898485,524289,3567707614729382102110026741216863155845247331957374337473799509770240,524288,3,[],[(524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (5503, 4096), (6121, 4096), (631, 512), (127, 64)]), (621403043265267171445405042182728247021757069706354455,65537,1242210137073768429975030875341678071074172036678942720,65536,3,[],[(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (47136694475101810774892288719011472883392025313385,16385,94221035882415687953203191394241358546281252782080,16384,2,[],[(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d38
    · exact d45
    · exact d46
  have d48 : ∀ X, Inv P X 1025 1024 2 [] [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)] 5943877546767553076039516160 2978138474599504928330113495 → False := by
    refine chunk_sound C [(223037353337368817939187457803698346835345,8193,445865185158259391890713837340560677928960,8192,2,[],[(8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]), (400971759364763346984432727962676250452435,8193,801450679004265085880629967577546038968320,8192,2,[],[(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)]), (3850722528804984133231949082510536139481416985,8193,7696539444732534549354941299970704014563082240,8192,2,[],[(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d24
    · exact d37
    · exact d47
  have d49 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)] 27219448964915329758529867105231194731485346465739245128431697920 13615957445527433714647249813517224801254470050706341093218479485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 33554433 33554432 4 [] [(1685503, 1048576), (1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (127, 64), (79, 64)] 27712343860024064875599621010488147501297643061551084825480087314968984056202526720 13862508179460502375978360861905726005933948995124055075345355894866635828358213715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 15679939647297998106255143517270146365042771790818899631326707916472320 7843567074911457233982049894692744793905508289028841658701962783087985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 59883208353736204402940111192015574244702091445953479311360 29955459543294409825973507273904660506700579816186260283985 → False := by
    refine chunk_sound C [(13862508179460502375978360861905726005933948995124055075345355894866635828358213715,33554433,27712343860024064875599621010488147501297643061551084825480087314968984056202526720,33554432,4,[],[(1685503, 1048576), (1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (127, 64), (79, 64)]), (7843567074911457233982049894692744793905508289028841658701962783087985,1048577,15679939647297998106255143517270146365042771790818899631326707916472320,1048576,3,[],[(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d50
    · exact d51
  have d53 : ∀ X, Inv P X 8388609 8388608 4 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 382316310775123058569930063032438381770613116245127760015470331665338859520 191245593900333353181955828971608674100182006421156587249666257967821049645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 524289 524288 3 [] [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 729210492658849827899799467148663295308328850260024566679897940951040 364772717805960005077287495153625159693416022943839132478330109210835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 524289 524288 3 [] [(391711, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 571939875737616501782626082999089344388367620685138765985047138795520 286101132836273859131096008822424407623733155588257189641284372984595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 802698595291203238164176823529057561764630609969922542429802707830723051520 401533301695865519101168687569948965560757408087035291050160479425441001895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 765514494247619374659467833008502558488605105571874319246712876564480 382933092589515006681622250019740128308431943304887014113619632992115 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d58 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 1460103024001349210089622179047589413621149264472721708768296960 730388303714406435180773603045164439149610696631591121110421645 → False := by
    refine chunk_sound C [(191245593900333353181955828971608674100182006421156587249666257967821049645,8388609,382316310775123058569930063032438381770613116245127760015470331665338859520,8388608,4,[],[(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (364772717805960005077287495153625159693416022943839132478330109210835,524289,729210492658849827899799467148663295308328850260024566679897940951040,524288,3,[],[(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (286101132836273859131096008822424407623733155588257189641284372984595,524289,571939875737616501782626082999089344388367620685138765985047138795520,524288,3,[],[(391711, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (401533301695865519101168687569948965560757408087035291050160479425441001895,1048577,802698595291203238164176823529057561764630609969922542429802707830723051520,1048576,3,[],[(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (382933092589515006681622250019740128308431943304887014113619632992115,1048577,765514494247619374659467833008502558488605105571874319246712876564480,1048576,3,[],[(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
    · exact d54
    · exact d55
    · exact d56
    · exact d57
  have d59 : ∀ X, Inv P X 262145 262144 3 [] [(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 11139702026377481156079270775204387005776590457708142919680 5572463044566734328575913840934794417907933079259264986995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d60 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)] 16647673361602581715488506111497607293091349504676520263680 8327908417925537091622425171840834023857158275645324836495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 65537 65536 3 [] [(10111, 8192), (12241, 8192), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (43, 32)] 440551269543603919933005136022339315904212175798927360 220384713175006583284987474493409228810375654171161335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 70961657670497795572005298849877852160 35514945532126992840689101925375506735 → False := by
    refine chunk_sound C [(13615957445527433714647249813517224801254470050706341093218479485,1048577,27219448964915329758529867105231194731485346465739245128431697920,1048576,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)]), (29955459543294409825973507273904660506700579816186260283985,262145,59883208353736204402940111192015574244702091445953479311360,262144,3,[],[(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]), (730388303714406435180773603045164439149610696631591121110421645,262145,1460103024001349210089622179047589413621149264472721708768296960,262144,3,[],[(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (5572463044566734328575913840934794417907933079259264986995,262145,11139702026377481156079270775204387005776590457708142919680,262144,3,[],[(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (8327908417925537091622425171840834023857158275645324836495,65537,16647673361602581715488506111497607293091349504676520263680,65536,3,[],[(24481, 16384), (15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)]), (220384713175006583284987474493409228810375654171161335,65537,440551269543603919933005136022339315904212175798927360,65536,3,[],[(10111, 8192), (12241, 8192), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
    · exact d52
    · exact d58
    · exact d59
    · exact d60
    · exact d61
  have d63 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (127, 64), (79, 64), (103, 64), (43, 32), (61, 32)] 9404869536024609297530880 4719712321076869933962145 → False := by
    refine chunk_sound C [(2978138474599504928330113495,1025,5943877546767553076039516160,1024,2,[],[(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)]), (35514945532126992840689101925375506735,4097,70961657670497795572005298849877852160,4096,2,[],[(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
    · exact d62
  have d64 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 11952021702031274315612160 6001305222883644015246905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (79, 64), (103, 64), (43, 32), (61, 32)] 24491847750064086712320 12323008671218981550815 → False := by
    refine chunk_sound C [(4592058274251712504077252415,8193,9179152667160018674390138880,8192,2,[],[(1951, 1024), (191, 128), (127, 64), (79, 64), (103, 64), (43, 32)]), (3167013228503278258559455,513,6318896719516534371778560,512,2,[547],[(257, 256), (127, 64), (79, 64), (103, 64), (61, 32)]), (3519003347457950992152373425565,2049,7031230943044574304582846382080,2048,2,[],[(1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)]), (4719712321076869933962145,513,9404869536024609297530880,512,2,[547],[(383, 256), (127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]), (6001305222883644015246905,513,11952021702031274315612160,512,2,[547],[(487, 256), (127, 64), (79, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d12
    · exact d18
    · exact d63
    · exact d64
  have d66 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)] 1389054845746078784499176932888072100260085760 694850547950597204197581529753296570117355285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)] 20063558659113875408171386798080 10037534993179966757792130939115 → False := by
    refine chunk_sound C [(694850547950597204197581529753296570117355285,131073,1389054845746078784499176932888072100260085760,131072,3,[],[(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)] 2581075579171542832595601800346218653348148879032320 1291144280639524449523634229849260457212192915084215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)] 10901044673322731887467630459617280 5454918384508855633804215681233335 → False := by
    refine chunk_sound C [(1291144280639524449523634229849260457212192915084215,131073,2581075579171542832595601800346218653348148879032320,131072,3,[],[(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
  have d70 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)] 12045293403662024175761143512951016830436138615693828423680 6025411396812854608233236343330926128735529629910306712235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 24104470982610031729798651048906203634165556591984640 12057792197515873391286636362479365330632164650988885 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d72 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 45975629773349822482678701494038016575175393280 22998457328745273850556348645835897763309341355 → False := by
    refine chunk_sound C [(6025411396812854608233236343330926128735529629910306712235,524289,12045293403662024175761143512951016830436138615693828423680,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)]), (12057792197515873391286636362479365330632164650988885,524289,24104470982610031729798651048906203634165556591984640,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
    · exact d71
  have d73 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 42818141890084205644837302615901470720 21421760867749340112235768638256720555 → False := by
    refine chunk_sound C [(22998457328745273850556348645835897763309341355,131073,45975629773349822482678701494038016575175393280,131072,3,[],[(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
  have d74 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)] 405872039339572891670069502106918832197758943491448007324168355840 203029055884063882705944714809119988819617682945779489205546792005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)] 4720143331339874704096585094122658321431265280 2361310702771575243534836715420470649391121605 → False := by
    refine chunk_sound C [(203029055884063882705944714809119988819617682945779489205546792005,524289,405872039339572891670069502106918832197758943491448007324168355840,524288,3,[],[(524287, 262144), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
  have d76 : ∀ X, Inv P X 32769 32768 3 [] [(13183, 8192), (12241, 8192), (16381, 8192), (313, 256), (43, 32), (61, 32)] 2267478889706753386682270891465324306167192716281118720 1134292820186314162948635071252046454170080514206757505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d77 : ∀ X, Inv P X 65537 65536 3 [] [(40063, 32768), (20983, 16384), (13183, 8192), (12241, 8192), (8191, 4096)] 116364073409452041233174453967346547735312786603776105512960 58209761578186513481543307137193869509257467648378031490045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 16385 16384 2 [] [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)] 138412824423559601189248619916086210851373014056960 69244418545040849944974975352667508343207405787605 → False := by
    refine chunk_sound C [(58209761578186513481543307137193869509257467648378031490045,65537,116364073409452041233174453967346547735312786603776105512960,65536,3,[],[(40063, 32768), (20983, 16384), (13183, 8192), (12241, 8192), (8191, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
  have d79 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)] 857584180839366770366385373205424840376320 429095166776590086050306508344624868143035 → False := by
    refine chunk_sound C [(1134292820186314162948635071252046454170080514206757505,32769,2267478889706753386682270891465324306167192716281118720,32768,3,[],[(13183, 8192), (12241, 8192), (16381, 8192), (313, 256), (43, 32), (61, 32)]), (69244418545040849944974975352667508343207405787605,16385,138412824423559601189248619916086210851373014056960,16384,2,[],[(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d76
    · exact d78
  have d80 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)] 17099896920960146024296047370567680 8558434226028501842683087750002685 → False := by
    refine chunk_sound C [(2361310702771575243534836715420470649391121605,8193,4720143331339874704096585094122658321431265280,8192,2,[],[(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)]), (429095166776590086050306508344624868143035,8193,857584180839366770366385373205424840376320,8192,2,[],[(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d75
    · exact d79
  have d81 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (31231, 16384), (20023, 16384), (16381, 8192), (5503, 4096), (1531, 1024), (103, 64)] 846678399083076010824028921434073601678487083724620703989760 423536006130515532588173406963323697990723487647690768986245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 560394731123419152792502976465864242426251120455581960894792335360 280326194883226895338231787479976203059080506151238306812521404745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X 65537 65536 3 [] [(48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 8154816621731430536492596387191795546477822360692981760 4079321927617508580748657671785903614321247501497850185 → False := by
    refine chunk_sound C [(280326194883226895338231787479976203059080506151238306812521404745,524289,560394731123419152792502976465864242426251120455581960894792335360,524288,3,[],[(524287, 262144), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d82
  have d84 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 630508578012112426121606641212989720494080 315448361614617723378260524201415312563615 → False := by
    refine chunk_sound C [(423536006130515532588173406963323697990723487647690768986245,131073,846678399083076010824028921434073601678487083724620703989760,131072,3,[],[(131071, 65536), (31231, 16384), (20023, 16384), (16381, 8192), (5503, 4096), (1531, 1024), (103, 64)]), (4079321927617508580748657671785903614321247501497850185,65537,8154816621731430536492596387191795546477822360692981760,65536,3,[],[(48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
    · exact d83
  have d85 : ∀ X, Inv P X 513 512 2 [547] [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)] 3645268651728538409914859520 1826231363543609963975069035 → False := by
    refine chunk_sound C [(5454918384508855633804215681233335,4097,10901044673322731887467630459617280,4096,2,[],[(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)]), (21421760867749340112235768638256720555,4097,42818141890084205644837302615901470720,4096,2,[],[(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)]), (8558434226028501842683087750002685,4097,17099896920960146024296047370567680,4096,2,[],[(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)]), (315448361614617723378260524201415312563615,8193,630508578012112426121606641212989720494080,8192,2,[],[(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d69
    · exact d73
    · exact d80
    · exact d84
  have d86 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)] 1080727333099153366085653224304801134327520493756743680 540614692712179700515848767733846549575134560541842685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d87 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (823, 512), (157, 128), (43, 32)] 704902704999145299624646760995129560054256390012152221416668329410560 352614657041051492086621187129676323022659368454726013077153927024395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d88 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 27462203938270093952943808159088543596204970190601935912960 13737656821574585780067134940904476136890737672717633204035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (823, 512), (487, 256), (157, 128), (43, 32)] 1098232134158214811355311959205031189214658560 549462530157265441147121082591162913024270195 → False := by
    refine chunk_sound C [(352614657041051492086621187129676323022659368454726013077153927024395,262145,704902704999145299624646760995129560054256390012152221416668329410560,262144,3,[],[(262111, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (823, 512), (157, 128), (43, 32)]), (13737656821574585780067134940904476136890737672717633204035,131073,27462203938270093952943808159088543596204970190601935912960,131072,3,[],[(131071, 65536), (15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
    · exact d88
  have d90 : ∀ X, Inv P X 1025 1024 2 [] [(823, 512), (487, 256), (383, 256), (157, 128), (43, 32)] 4668172828292566997094535004160 2338515516740071620355180972195 → False := by
    refine chunk_sound C [(540614692712179700515848767733846549575134560541842685,262145,1080727333099153366085653224304801134327520493756743680,262144,3,[],[(131071, 65536), (12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)]), (549462530157265441147121082591162913024270195,8193,1098232134158214811355311959205031189214658560,8192,2,[],[(8191, 4096), (6121, 4096), (823, 512), (487, 256), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d86
    · exact d89
  have d91 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)] 15814679914249464317705141695033817442437946453503508480 7911039503707215183758370755700164447226919705686977155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d92 : ∀ X, Inv P X 262145 262144 3 [] [(160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 77449776483106520516142178808332743646825912359075147574432235520 38742727891118240833763289617593266901322126793383221573633091185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d93 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)] 126732481480922041561748107000759826841362642587661096495465103360 63395585987707142600516469319197347913152107127101312810264155145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 483505072186401391625519270391129848466924988507436120801280 241865415750224685726720623396947659247998394295170034108695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d95 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 3688850953570567257885126269463576114402198703822602240 1845300758750789157988575835973996225312986047982925545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)] 481083902562402376989744917935662689157120 240693360438901836222544858385521914863155 → False := by
    refine chunk_sound C [(38742727891118240833763289617593266901322126793383221573633091185,262145,77449776483106520516142178808332743646825912359075147574432235520,262144,3,[],[(160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)]), (63395585987707142600516469319197347913152107127101312810264155145,262145,126732481480922041561748107000759826841362642587661096495465103360,262144,3,[],[(262111, 131072), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)]), (241865415750224685726720623396947659247998394295170034108695,262145,483505072186401391625519270391129848466924988507436120801280,262144,3,[],[(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)]), (1845300758750789157988575835973996225312986047982925545,131073,3688850953570567257885126269463576114402198703822602240,131072,3,[],[(20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d92
    · exact d93
    · exact d94
    · exact d95
  have d97 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (15583, 8192), (8191, 4096), (5503, 4096), (823, 512)] 134486230095513857311387986993100016379834893598720 67276490130831245096416995376058677091945893250795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d98 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)] 430970996045485462719979822317364492369920 215617053963092431179010964625675907128755 → False := by
    refine chunk_sound C [(67276490130831245096416995376058677091945893250795,32769,134486230095513857311387986993100016379834893598720,32768,3,[],[(20023, 16384), (15583, 8192), (8191, 4096), (5503, 4096), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d97
  have d99 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (823, 512), (487, 256), (43, 32)] 9558278373130209783509272693309440 4783509811799804099685228787664435 → False := by
    refine chunk_sound C [(7911039503707215183758370755700164447226919705686977155,131073,15814679914249464317705141695033817442437946453503508480,131072,3,[],[(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)]), (240693360438901836222544858385521914863155,8193,481083902562402376989744917935662689157120,8192,2,[],[(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)]), (215617053963092431179010964625675907128755,8193,430970996045485462719979822317364492369920,8192,2,[],[(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d91
    · exact d96
    · exact d98
  have d100 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (313, 256), (103, 64), (43, 32)] 4632528911571684229266800640 2322127086281300398057072115 → False := by
    refine chunk_sound C [(4783509811799804099685228787664435,4097,9558278373130209783509272693309440,4096,2,[],[(2503, 2048), (823, 512), (487, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
  have d101 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (103, 64), (43, 32), (61, 32)] 30232124566485357035520 15233955601428189791165 → False := by
    refine chunk_sound C [(10037534993179966757792130939115,8193,20063558659113875408171386798080,8192,2,[],[(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)]), (1826231363543609963975069035,513,3645268651728538409914859520,512,2,[547],[(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)]), (2338515516740071620355180972195,1025,4668172828292566997094535004160,1024,2,[],[(823, 512), (487, 256), (383, 256), (157, 128), (43, 32)]), (2322127086281300398057072115,513,4632528911571684229266800640,512,2,[547],[(487, 256), (313, 256), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d67
    · exact d85
    · exact d90
    · exact d100
  have d102 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (107671, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)] 1085832201820396603488389794667034487203247184835554479964160 543164579084254379580439870619559472332934338315481914479695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 2097153 2097152 3 [] [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d104 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 → False := by
    refine chunk_sound C [(655250379062742875759287019743936222092662883627926055962461728835,2097153,1309901068645454472886075708407625397505038785110787953478682542080,2097152,3,[],[(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d103
  have d105 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d106 : ∀ X, Inv P X 131073 131072 3 [] [(107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1024711616481241038807111658478984461285817983023889317879034975176622080 512590280787375872163770439456209341285774359675570002367320665137033535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d108 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (15607, 8192), (313, 256), (43, 32), (13, 8)] 2051786891461445663018020076085619556300494135291634598815905873920 1026364986769483728550287911161899514611410286822132745923436976545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d109 : ∀ X, Inv P X 67108865 67108864 4 [] [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d110 : ∀ X, Inv P X 16777217 16777216 4 [] [(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 → False := by
    refine chunk_sound C [(3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115,67108865,6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960,67108864,4,[],[(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d109
  have d111 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 → False := by
    refine chunk_sound C [(512590280787375872163770439456209341285774359675570002367320665137033535,2097153,1024711616481241038807111658478984461285817983023889317879034975176622080,2097152,3,[],[(524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (43, 32), (13, 8)]), (1026364986769483728550287911161899514611410286822132745923436976545,524289,2051786891461445663018020076085619556300494135291634598815905873920,524288,3,[],[(524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (15607, 8192), (313, 256), (43, 32), (13, 8)]), (795866109586493154396746381400078005925805135857356352281186409674551279555555,16777217,1591004650148203961724199597538300570398246397986644436180329803438379415633920,16777216,4,[],[(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d107
    · exact d108
    · exact d110
  have d112 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d113 : ∀ X, Inv P X 131073 131072 3 [] [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d114 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 35871202234930636522247370445946880 17945314828642066830077557254765955 → False := by
    refine chunk_sound C [(543164579084254379580439870619559472332934338315481914479695,2097153,1085832201820396603488389794667034487203247184835554479964160,2097152,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (107671, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)]), (844154408425877264025692450660232359202679241643714941959135,524289,1687534067116694029396326963687740617381417668026399604080640,524288,3,[],[(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)]), (3952536341678603367031195097940026919916026783085,262145,7901433607030277268267377850213823986810602127360,262144,3,[],[(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)]), (30155689219420034691359607372645565532543635,131073,60283154350511758943690321733198730368122880,131072,3,[],[(107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)]), (9621933975292515228203634946421584233508648532485,262145,19234903833920796821272930223969516985204143554560,262144,3,[],[(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (36709386387036466337557885576803660409172635,262145,73384293103409217514928466548534660699258880,262144,3,[],[(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (280072528530616737017020436075132259685,131073,559877724482797374839236957920338903040,131072,3,[],[(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d102
    · exact d104
    · exact d105
    · exact d106
    · exact d111
    · exact d112
    · exact d113
  have d115 : ∀ X, Inv P X 67108865 67108864 4 [] [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 168281555917455830553729350927058958968503603472691317787057450649313607680 84179253149310696227505490424309795176081004709101905935451139841682872895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d116 : ∀ X, Inv P X 67108865 67108864 4 [] [(31981567, 16777216), (33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 10763751889974267879437185266392244056615020544463661548091318258736395029294612480 5384336916273908097128770078885007296532640232641595274219530525696552381090127785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d117 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 336561105758612832223772932784041234520303086592366626554749231142650511360 168357507819235627107601390478615613066509224912012449990944174989816864855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d118 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 10030381494144418428845350383417083520601765080045096828350779883520 5017484350579635224072211075262741973791488398803416874897957532065 → False := by
    refine chunk_sound C [(5384336916273908097128770078885007296532640232641595274219530525696552381090127785,67108865,10763751889974267879437185266392244056615020544463661548091318258736395029294612480,67108864,4,[],[(31981567, 16777216), (33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)]), (168357507819235627107601390478615613066509224912012449990944174989816864855,33554433,336561105758612832223772932784041234520303086592366626554749231142650511360,33554432,4,[],[(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d116
    · exact d117
  have d119 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 19120560601513285249655407110642772391478470568163420689125836062720 9564653599937929679276789645031532252583274237739347326581247508865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d120 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 2391447548977371622261348425523448055014497171391148887900160 1196270901565405579198914680349157690047087658094438073958015 → False := by
    refine chunk_sound C [(84179253149310696227505490424309795176081004709101905935451139841682872895,67108865,168281555917455830553729350927058958968503603472691317787057450649313607680,67108864,4,[],[(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (5017484350579635224072211075262741973791488398803416874897957532065,16777217,10030381494144418428845350383417083520601765080045096828350779883520,16777216,4,[],[(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (9564653599937929679276789645031532252583274237739347326581247508865,8388609,19120560601513285249655407110642772391478470568163420689125836062720,8388608,4,[],[(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d115
    · exact d118
    · exact d119
  have d121 : ∀ X, Inv P X 524289 524288 3 [] [(524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561324212984793896219918108984848127392763464720056320 2281710020590641345673104006677941070534054168984617345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d122 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (776221, 524288), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 10994495579433168751002230351991282561243784490474903166649871892480 5499761578375008786291653902075729176470124056932665049163464984945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d123 : ∀ X, Inv P X 33554433 33554432 4 [] [(5591041, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)] 104504165224606894475482846982044616356733923895961397471197520782679279518351360 52275976003931963118582496238554057121893301078640084171697461765017495937740095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d124 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)] 149444730803936040407873836558098413365826899752564654254078736680151508435599360 74756537835807961796496649404515002005149238291124894492033297648660598601073345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d125 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4783488144758133904035067517091659680133171360595897451806720 2392840744775852215758894746905899089364494835023891096549695 → False := by
    refine chunk_sound C [(52275976003931963118582496238554057121893301078640084171697461765017495937740095,33554433,104504165224606894475482846982044616356733923895961397471197520782679279518351360,33554432,4,[],[(5591041, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)]), (74756537835807961796496649404515002005149238291124894492033297648660598601073345,8388609,149444730803936040407873836558098413365826899752564654254078736680151508435599360,8388608,4,[],[(7995391, 4194304), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d123
    · exact d124
  have d126 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524287, 262144), (262111, 131072), (2503, 2048), (191, 128), (127, 64)] 87553764035011465742971900434503925525445693120272110255890366020074864640 43796904096606050427452671041698884867802778603790711501117946901532072765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d127 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561898487620457787466661882796693109053983181535969280 2281997290389750847827375630409994429919991106984340715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d128 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 8701130843392291617329906240075479715450254786560 4352572713780335670782177758384233120256636359445 → False := by
    refine chunk_sound C [(1196270901565405579198914680349157690047087658094438073958015,2097153,2391447548977371622261348425523448055014497171391148887900160,2097152,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (2281710020590641345673104006677941070534054168984617345,524289,4561324212984793896219918108984848127392763464720056320,524288,3,[],[(524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (5499761578375008786291653902075729176470124056932665049163464984945,16777217,10994495579433168751002230351991282561243784490474903166649871892480,16777216,4,[],[(4194271, 2097152), (776221, 524288), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (2392840744775852215758894746905899089364494835023891096549695,1048577,4783488144758133904035067517091659680133171360595897451806720,1048576,3,[],[(1048573, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (43796904096606050427452671041698884867802778603790711501117946901532072765,8388609,87553764035011465742971900434503925525445693120272110255890366020074864640,8388608,4,[],[(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524287, 262144), (262111, 131072), (2503, 2048), (191, 128), (127, 64)]), (2281997290389750847827375630409994429919991106984340715,1048577,4561898487620457787466661882796693109053983181535969280,1048576,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d120
    · exact d121
    · exact d122
    · exact d125
    · exact d126
    · exact d127
  have d129 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440 2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d130 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (851863, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048)] 404677346231221649340546733908701446269070784122913991619564849318155469549731840 202431197038943592493480133473823666808613402553199786601577231061381213772416715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d131 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 474665660595362128753953198321842470114165940928383229159993886749452061439426560 237441355091364280566588689056117785173576116337178281527677591414184247208437905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d132 : ∀ X, Inv P X 33554433 33554432 4 [] [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 7420940250267187696268962183921094988437159505199993551897901467508408320 3712166863752423030496184912884376826961498485166250572423488336221970415 → False := by
    refine chunk_sound C [(237441355091364280566588689056117785173576116337178281527677591414184247208437905,67108865,474665660595362128753953198321842470114165940928383229159993886749452061439426560,67108864,4,[],[(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d131
  have d133 : ∀ X, Inv P X 33554433 33554432 4 [] [(6209773, 4194304), (1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 68234527940724986721120564720498144718442083368756015502931849885776157721231360 34132865037201939627054158504228802415391961704375240713647008151017770528664905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d134 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 3375480180153816991530877911495536842287528637888478954127360 1688514282349352883685458698446286850524059381007270357123365 → False := by
    refine chunk_sound C [(2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765,67108865,4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440,67108864,4,[],[(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]), (202431197038943592493480133473823666808613402553199786601577231061381213772416715,33554433,404677346231221649340546733908701446269070784122913991619564849318155469549731840,33554432,4,[],[(33554167, 16777216), (851863, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048)]), (3712166863752423030496184912884376826961498485166250572423488336221970415,33554433,7420940250267187696268962183921094988437159505199993551897901467508408320,33554432,4,[],[(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)]), (34132865037201939627054158504228802415391961704375240713647008151017770528664905,33554433,68234527940724986721120564720498144718442083368756015502931849885776157721231360,33554432,4,[],[(6209773, 4194304), (1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d129
    · exact d130
    · exact d132
    · exact d133
  have d135 : ∀ X, Inv P X 16777217 16777216 4 [] [(851863, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32)] 4683506004196696162590576091352557669855693379085605712236702657685749760 2342823885706308280696289801344963509818939122138659922265556725584994485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d136 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360 173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d137 : ∀ X, Inv P X 268435457 268435456 4 [] [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720 405806798399695306761090838455807570932547360861585500248759903304828244600428873366005 → False := by
    refine chunk_sound C [(173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965,1073741825,346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360,1073741824,4,[],[(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d136
  have d138 : ∀ X, Inv P X 268435457 268435456 4 [] [(31981567, 16777216), (4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (13, 8)] 773221738729599227044695369640940661586607484325674644727679592010167446786548663582720 386787647330817309002645771035251340582721541025529687637134055941751912010839197477005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d139 : ∀ X, Inv P X 67108865 67108864 4 [] [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 24177105347980412562782893247790122785305820037518943559230103790100830790615040 12094080547423373876666073649088280776946343530494602957920543916492644403910515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d140 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 7426116603353475463051432496773912887103381612414379807262438850560 3714761886509473448140869201416145867542659706293405409935211963665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d141 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 5497289730708792541948121005776263963299834901448552722795782471680 2749905048392691771950406535732316358946712207808873050045461942705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d142 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048)] 100630802429759232039238560587472684834785604784142960731698011700225107904430080 50338411291721896216929335775125189488876716769329153056125848925829389476011065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d143 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)] 8499081784129488034762187590860835271161084045890470330257812069097144320 4251485218378248581692822618829224464170614934520116690155427903711409415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d144 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 6754851154572667839737444591075533191693472716061409280 3378981616072795843368384323031285784231404513823530715 → False := by
    refine chunk_sound C [(2342823885706308280696289801344963509818939122138659922265556725584994485,16777217,4683506004196696162590576091352557669855693379085605712236702657685749760,16777216,4,[],[(851863, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32)]), (405806798399695306761090838455807570932547360861585500248759903304828244600428873366005,268435457,811242654599833223840927747562415408678779416916676935368924853230480013287869875486720,268435456,4,[],[(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (386787647330817309002645771035251340582721541025529687637134055941751912010839197477005,268435457,773221738729599227044695369640940661586607484325674644727679592010167446786548663582720,268435456,4,[],[(31981567, 16777216), (4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (13, 8)]), (12094080547423373876666073649088280776946343530494602957920543916492644403910515,67108865,24177105347980412562782893247790122785305820037518943559230103790100830790615040,67108864,4,[],[(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (3714761886509473448140869201416145867542659706293405409935211963665,1048577,7426116603353475463051432496773912887103381612414379807262438850560,1048576,3,[],[(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (2749905048392691771950406535732316358946712207808873050045461942705,1048577,5497289730708792541948121005776263963299834901448552722795782471680,1048576,3,[],[(1048447, 524288), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (50338411291721896216929335775125189488876716769329153056125848925829389476011065,8388609,100630802429759232039238560587472684834785604784142960731698011700225107904430080,8388608,4,[],[(7995391, 4194304), (4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048)]), (4251485218378248581692822618829224464170614934520116690155427903711409415,2097153,8499081784129488034762187590860835271161084045890470330257812069097144320,2097152,3,[],[(2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d135
    · exact d137
    · exact d138
    · exact d139
    · exact d140
    · exact d141
    · exact d142
    · exact d143
  have d145 : ∀ X, Inv P X 524289 524288 3 [] [(388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 12883856114526115111803902799750391372096009666560 6444908258401974192319062503993587070118855729445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d146 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 8697180659587482457462994989836791550602734875212513280 4350596304534921410847563450781572412335799245595384715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d147 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 17404386245652460732307799272054286370154678845440 8706224807008293615404830893819772653265185768565 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d148 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 33196232310585900749793623489483425846394880 16605837655727289853467339250867888490969995 → False := by
    refine chunk_sound C [(1688514282349352883685458698446286850524059381007270357123365,524289,3375480180153816991530877911495536842287528637888478954127360,524288,3,[],[(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]), (3378981616072795843368384323031285784231404513823530715,524289,6754851154572667839737444591075533191693472716061409280,524288,3,[],[(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (6444908258401974192319062503993587070118855729445,524289,12883856114526115111803902799750391372096009666560,524288,3,[],[(388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (4350596304534921410847563450781572412335799245595384715,524289,8697180659587482457462994989836791550602734875212513280,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)]), (8706224807008293615404830893819772653265185768565,524289,17404386245652460732307799272054286370154678845440,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d134
    · exact d144
    · exact d145
    · exact d146
    · exact d147
  have d149 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 253267153248488622663830745616786391040 126693453591773083698662093452158665845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d150 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)] 9819392447924434881740817535606779884667619952116252016640 4911956837628048146302307726563417284023247376747440142945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d151 : ∀ X, Inv P X 65537 65536 3 [] [(31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)] 285816822741393884675253837237755114617055477760 142975848211005507832346979310692240065998369345 → False := by
    refine chunk_sound C [(4911956837628048146302307726563417284023247376747440142945,262145,9819392447924434881740817535606779884667619952116252016640,262144,3,[],[(262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d150
  have d152 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 46015107784972496850259946514677760 23022615590000560366829382782511115 → False := by
    refine chunk_sound C [(142975848211005507832346979310692240065998369345,65537,285816822741393884675253837237755114617055477760,65536,3,[],[(31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d151
  have d153 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 5617078587032775494416497377280 2810720985227757339376069195765 → False := by
    refine chunk_sound C [(4352572713780335670782177758384233120256636359445,262145,8701130843392291617329906240075479715450254786560,262144,3,[],[(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (16605837655727289853467339250867888490969995,262145,33196232310585900749793623489483425846394880,262144,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (126693453591773083698662093452158665845,131073,253267153248488622663830745616786391040,131072,3,[],[(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (23022615590000560366829382782511115,8193,46015107784972496850259946514677760,8192,2,[],[(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d128
    · exact d148
    · exact d149
    · exact d152
  have d154 : ∀ X, Inv P X 2049 2048 2 [] [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 2243242247217562098409144320 1122940865053039288604102755 → False := by
    refine chunk_sound C [(2810720985227757339376069195765,4097,5617078587032775494416497377280,4096,2,[],[(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d153
  have d155 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (1951, 1024), (127, 64)] 35638578686748337249671350554861262156058405509383889879040 17827500467371532179804113048850069000292824059112392218695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d156 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (127, 64)] 17802075061434475292469079292134564696520862751473682105635962880 8905120456542674941303251663221644421511286557449335179920052505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d157 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 18753313567408101150613570074402646895194517257799223550798725120 9380959782575124193553711526168100444130573249807806344995727865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d158 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 135966986199595353320990075062802398043807248463953920 68015079364740633471331279682463036653527795701486745 → False := by
    refine chunk_sound C [(17827500467371532179804113048850069000292824059112392218695,262145,35638578686748337249671350554861262156058405509383889879040,262144,3,[],[(262111, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (1951, 1024), (127, 64)]), (8905120456542674941303251663221644421511286557449335179920052505,524289,17802075061434475292469079292134564696520862751473682105635962880,524288,3,[],[(524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (127, 64)]), (9380959782575124193553711526168100444130573249807806344995727865,524289,18753313567408101150613570074402646895194517257799223550798725120,524288,3,[],[(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d155
    · exact d156
    · exact d157
  have d159 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (257, 256), (127, 64), (61, 32), (13, 8)] 3014356769698599069737287680 1510972787008539775765729885 → False := by
    refine chunk_sound C [(68015079364740633471331279682463036653527795701486745,131073,135966986199595353320990075062802398043807248463953920,131072,3,[],[(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d158
  have d160 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(67108351, 33554432), (1554733, 1048576), (1048573, 524288), (524221, 262144), (487, 256), (313, 256), (43, 32), (13, 8)] 532092282278128677541216935859901705346308433987221087884804990063808279475435979407360 266167790323194316976164698167045775824457796289623939062160519147597878227288391801865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d161 : ∀ X, Inv P X 67108865 67108864 4 [] [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)] 7928853360579152316856431459677354397650957573614996355219764449942211060039680 3966239467323438136278519169202142604047263749479165999208660620309354319066615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d162 : ∀ X, Inv P X 268435457 268435456 4 [] [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)] 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320 60570072272232907240766598018253510473799182384546697975523133171736758906166601301835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d163 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 5099813447560259386400780750711925253870409712281970005942987321266667520 2551074343519715691555089632240482837919606613791027783682896433219951155 → False := by
    refine chunk_sound C [(266167790323194316976164698167045775824457796289623939062160519147597878227288391801865,1073741825,532092282278128677541216935859901705346308433987221087884804990063808279475435979407360,1073741824,4,[],[(67108351, 33554432), (1554733, 1048576), (1048573, 524288), (524221, 262144), (487, 256), (313, 256), (43, 32), (13, 8)]), (3966239467323438136278519169202142604047263749479165999208660620309354319066615,67108865,7928853360579152316856431459677354397650957573614996355219764449942211060039680,67108864,4,[],[(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)]), (60570072272232907240766598018253510473799182384546697975523133171736758906166601301835,268435457,121084778103491508617525800794561905370365469839354823639617371599937744449418108600320,268435456,4,[],[(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d160
    · exact d161
    · exact d162
  have d164 : ∀ X, Inv P X 134217729 134217728 4 [] [(33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 8997247914866772848799153380932720017474787463974362827605423009178886918707265877809939087360 4500680980456084567645869627938254846522799908555724939588579543592837007316354957807228016295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d165 : ∀ X, Inv P X 2097153 2097152 3 [] [(783487, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 3810549029827263031633794952777567337454885935238119690185203190585098240 1906146338100667753250772727025394681374705268035025682670030105461612945 → False := by
    refine chunk_sound C [(4500680980456084567645869627938254846522799908555724939588579543592837007316354957807228016295,134217729,8997247914866772848799153380932720017474787463974362827605423009178886918707265877809939087360,134217728,4,[],[(33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d164
  have d166 : ∀ X, Inv P X 2097153 2097152 3 [] [(810367, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (313, 256), (127, 64), (43, 32)] 3941281801639667089245802294728766347561980535205446129482522692304240640 1971542718089290345849476688804521340828342759920381138919043055561369745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d167 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 4863570379925746190922892185684486983150840772593989557191945748480 2432901041243400022273212863806795366578775739782569056882922250735 → False := by
    refine chunk_sound C [(2551074343519715691555089632240482837919606613791027783682896433219951155,1048577,5099813447560259386400780750711925253870409712281970005942987321266667520,1048576,3,[],[(1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (1906146338100667753250772727025394681374705268035025682670030105461612945,2097153,3810549029827263031633794952777567337454885935238119690185203190585098240,2097152,3,[],[(783487, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (1971542718089290345849476688804521340828342759920381138919043055561369745,2097153,3941281801639667089245802294728766347561980535205446129482522692304240640,2097152,3,[],[(810367, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (313, 256), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d163
    · exact d165
    · exact d166
  have d168 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 9277692237116615080868205046114979880948988734913814294691840 4640983557017746374664908242529000872873798912639075994443035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d169 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 17695793604119520341621790020208320390603997678592327680 8851990526215119533127672901538662741730767523587416805 → False := by
    refine chunk_sound C [(2432901041243400022273212863806795366578775739782569056882922250735,524289,4863570379925746190922892185684486983150840772593989557191945748480,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (4640983557017746374664908242529000872873798912639075994443035,524289,9277692237116615080868205046114979880948988734913814294691840,524288,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d167
    · exact d168
  have d170 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)] 7170927793088180939687047509089725018470033900712899316285440 3587111947990669051622169331932627077216811944216240618631835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d171 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 35395907997789552103178050017225384114229751918698168320 17706176226933422766175048901148753287247764926458927685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d172 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 67512336726740936476093387636614578464946273648640 33771915433595383380047662637350827480459681293755 → False := by
    refine chunk_sound C [(17706176226933422766175048901148753287247764926458927685,524289,35395907997789552103178050017225384114229751918698168320,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d171
  have d173 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d174 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405 → False := by
    refine chunk_sound C [(8851990526215119533127672901538662741730767523587416805,262145,17695793604119520341621790020208320390603997678592327680,262144,3,[],[(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (3587111947990669051622169331932627077216811944216240618631835,524289,7170927793088180939687047509089725018470033900712899316285440,524288,3,[],[(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)]), (33771915433595383380047662637350827480459681293755,262145,67512336726740936476093387636614578464946273648640,262144,3,[],[(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (257661232718109905166266089656375761842510405,131073,515078252614905826386210537999073627204485120,131072,3,[],[(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d169
    · exact d170
    · exact d172
    · exact d173
  have d175 : ∀ X, Inv P X 32769 32768 3 [] [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 769725093812460586745604175559650798857093120 385060572543326010150196948294920730156778155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d176 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 10270461166065909242900272143799418880 5139132023744046703573847516989476355 → False := by
    refine chunk_sound C [(257661232718109905166266089656375761842510405,65537,515078252614905826386210537999073627204485120,65536,3,[],[(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (385060572543326010150196948294920730156778155,32769,769725093812460586745604175559650798857093120,32768,3,[],[(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d174
    · exact d175
  have d177 : ∀ X, Inv P X 65537 65536 3 [] [(48991, 32768), (15583, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (13, 8)] 52530693602957814480497545587822590707643669544960 26277956885308529700754151841746584120442284275295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d178 : ∀ X, Inv P X 262145 262144 3 [] [(160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (8191, 4096), (127, 64), (43, 32)] 71775527572987202664350516278499161395194863373937296233715466240 35904297526210526184662514962291546977894487427994135445540231545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d179 : ∀ X, Inv P X 65537 65536 3 [] [(50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)] 3418592478293288650761819271764318558072034726646906880 1710107446582746400594767038678710808035526686925894065 → False := by
    refine chunk_sound C [(35904297526210526184662514962291546977894487427994135445540231545,262145,71775527572987202664350516278499161395194863373937296233715466240,262144,3,[],[(160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (8191, 4096), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d178
  have d180 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)] 926436828875637229848293002287741766787357424050673045995520 463439599839218618045670190022181591036889296819301395595645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d181 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 1377716511150244888122007396069021960560967680 689212853291942062971168083138018944750834345 → False := by
    refine chunk_sound C [(1710107446582746400594767038678710808035526686925894065,65537,3418592478293288650761819271764318558072034726646906880,65536,3,[],[(50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)]), (463439599839218618045670190022181591036889296819301395595645,131073,926436828875637229848293002287741766787357424050673045995520,131072,3,[],[(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d179
    · exact d180
  have d182 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 68803261643539996410407880347034656440320 34421058447382613143443444196075460458015 → False := by
    refine chunk_sound C [(26277956885308529700754151841746584120442284275295,65537,52530693602957814480497545587822590707643669544960,65536,3,[],[(48991, 32768), (15583, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (13, 8)]), (689212853291942062971168083138018944750834345,32769,1377716511150244888122007396069021960560967680,32768,3,[],[(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d177
    · exact d181
  have d183 : ∀ X, Inv P X 32769 32768 3 [] [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)] 611692482864335641363812629953878966159227363147120640 305998601688839950079590617639022425537481143949880305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d184 : ∀ X, Inv P X 4097 4096 2 [] [(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)] 11075461388095895597667112546971156480 5542069523155536807741676136420209555 → False := by
    refine chunk_sound C [(305998601688839950079590617639022425537481143949880305,32769,611692482864335641363812629953878966159227363147120640,32768,3,[],[(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d183
  have d185 : ∀ X, Inv P X 1025 1024 2 [] [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)] 2189404433284340608047324856320 1096607607803968278270815968405 → False := by
    refine chunk_sound C [(5139132023744046703573847516989476355,4097,10270461166065909242900272143799418880,4096,2,[],[(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (34421058447382613143443444196075460458015,8193,68803261643539996410407880347034656440320,8192,2,[],[(8191, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)]), (5542069523155536807741676136420209555,4097,11075461388095895597667112546971156480,4096,2,[],[(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d176
    · exact d182
    · exact d184
  have d186 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)] 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760 7588248503163768500153722037293451001780457607246451522191354534724850170609408850555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d187 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)] 70813591467779188069229927977388927898111978514650237929635164070462095360 35423596604382389973855661681107286118714768085208476510222218064800642065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d188 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)] 5767788584017422574420230348933370581189577471426560 2885967334639976875587348923254977693162741341480815 → False := by
    refine chunk_sound C [(7588248503163768500153722037293451001780457607246451522191354534724850170609408850555,524289,15169526761268707173193313313878560834134096215347962167387116189162643328545335541760,524288,3,[],[(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)]), (35423596604382389973855661681107286118714768085208476510222218064800642065,131073,70813591467779188069229927977388927898111978514650237929635164070462095360,131072,3,[],[(131071, 65536), (20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d186
    · exact d187
  have d189 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)] 4486484494435124196818288640 2251761001650858887619745315 → False := by
    refine chunk_sound C [(2885967334639976875587348923254977693162741341480815,8193,5767788584017422574420230348933370581189577471426560,8192,2,[],[(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d188
  have d190 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 37208768697212747120640 18783615159042525276485 → False := by
    refine chunk_sound C [(1510972787008539775765729885,1025,3014356769698599069737287680,1024,2,[],[(313, 256), (257, 256), (127, 64), (61, 32), (13, 8)]), (1096607607803968278270815968405,1025,2189404433284340608047324856320,1024,2,[],[(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)]), (2251761001650858887619745315,1025,4486484494435124196818288640,1024,2,[],[(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d159
    · exact d185
    · exact d189
  have d191 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (79, 64), (43, 32), (61, 32), (13, 8)] 235498536058308526080 119640860885621180105 → False := by
    refine chunk_sound C [(17945314828642066830077557254765955,8193,35871202234930636522247370445946880,8192,2,[],[(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (1122940865053039288604102755,2049,2243242247217562098409144320,2048,2,[],[(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)]), (18783615159042525276485,257,37208768697212747120640,256,2,[547],[(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d114
    · exact d154
    · exact d190
  have d192 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (61, 32), (13, 8), (5, 4)] 22997903911944192 11924734464828185 → False := by
    refine chunk_sound C [(12323008671218981550815,129,24491847750064086712320,128,2,[137, 547],[(127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]), (15233955601428189791165,257,30232124566485357035520,256,2,[547],[(157, 128), (103, 64), (43, 32), (61, 32)]), (119640860885621180105,129,235498536058308526080,128,2,[137, 547],[(127, 64), (79, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
    · exact d101
    · exact d191
  have d193 : ∀ X, Inv P X 33 32 1 [137, 547] [(31, 16), (13, 8), (11, 8), (5, 4)] 8430316683264 4546219773095 → False := by
    refine chunk_sound C [(341411344910999645071077976773085,8193,682461874996068263178473759047680,8192,2,[],[(8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)]), (11924734464828185,65,22997903911944192,64,1,[137, 547],[(43, 32), (61, 32), (13, 8), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d192
  have d194 : ∀ X, Inv P X 5 4 1 [17, 23, 137, 547] [] 32669568 29301149 → False := by
    refine chunk_sound C [(294184662079901492955055,4097,587804346001538081095680,4096,2,[],[(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)]), (4546219773095,33,8430316683264,32,1,[137, 547],[(31, 16), (13, 8), (11, 8), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
    · exact d193
  have d195 : ∀ X, Inv P X 3 2 1 [17, 23, 137, 547] [] 32669568 29301149 → False := by
    refine chunk_sound C [(29301149,5,32669568,4,1,[17, 23, 137, 547],[])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d194
  exact d195

theorem exponent_bound :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 →
      ¬ 19 ∣ n → ¬ 47 ∣ n → padicValNat 2 n ≤ A := by
  refine ⟨63, fun n h hS he hcls hno19 hno47 => ?_⟩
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
  have hn19 : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h19 => hno19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h19).1).2)
  have hn47 : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h47 => hno47 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h47).1).2)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hn47 hn19
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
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
      hno47 := hn47
      hno19 := hn19
      hz := h3P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.BoundNeitherSearch


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1.H3 := by
  obtain ⟨A, hA⟩ := OMA.BoundNeitherSearch.exponent_bound
  refine ⟨A, ?_⟩
  intro n hPerfect hSupport hThree hResidue _ _ _ hNo19 hNo47 _ _ _ _
  exact hA n hPerfect hSupport hThree hResidue hNo19 hNo47
