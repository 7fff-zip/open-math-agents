import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R2

Certified window branch-and-bound search (21 chunks, 111,164 steps) proving that any unitary
perfect number `n = 2 ^ m * 5 ^ 4 * (simple odd primes)` with `m % 4 = 2`, `128 ≤ m`, and
`¬ 5 ∣ m` satisfies `3 ∣ n ∧ 7 ∣ n` and either `11 ∣ n` (`H1`) or
`¬ 11 ∣ n ∧ 13 ∣ n ∧ 19 ∣ n ∧ 23 ∣ n ∧ 31 ∣ n ∧ 37 ∣ n ∧ ¬ 61 ∣ n ∧ 127 ∣ n` with either
`73 ∣ n` (`H2`), `¬ 73 ∣ n ∧ 103 ∣ n ∧ (¬ 367 ∣ n ∨ 733 ∣ n)` (`H3`), or
`¬ 73 ∣ n ∧ 103 ∣ n ∧ 367 ∣ n ∧ ¬ 733 ∣ n` (`H4`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  prime_dvd_prime_pow)

-- Section 1. Computable kernel functions.

private def PRIM : ℕ := 307444891294245705
private def C_NUM : ℕ := 11547661790142179312242
private def C_DEN : ℕ := 23058430092136939520000

private def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

private def cheapDead (c3 : Bool) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))

private def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

private def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

private def emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) : List ℕ :=
  let p := Nat.mul pw w
  cond (and (Nat.blt N p) (Nat.blt p (Nat.mul 2 N)))
    (let v := Nat.sub p 1
     cond (cheapDead c3 v) acc (v :: acc))
    acc

private def genInc (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => emitLeaf N c3 w pw acc
  | e :: t, w, pw, acc =>
    let cw := Nat.mul e.1 w
    cond (Nat.ble cw N)
      (genInc N c3 t cw (stepP N cw e.2 pw) (genInc N c3 t w pw acc))
      (emitLeaf N c3 w pw acc)

private def genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 625) 0)))
      (let w5 := Nat.mul 5 w
       genZ N c3 OQ S k w5 (stepP N w5 4 pw) (genInc N c3 OQ w pw acc))
      acc

private def insertLe (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: t => cond (Nat.beq x y) (y :: t) (cond (Nat.ble x y) (x :: y :: t) (y :: insertLe x t))

private def isort : List ℕ → List ℕ
  | [] => []
  | x :: t => insertLe x (isort t)

private def isBad (v : ℕ) : Bool := Nat.beq v 5

private def isClosed (y : ℕ) : Bool := Nat.beq y 313

private def deadFast (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (or (isBad v) (or (memB v F)
      (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))))

private def firstLive (fu : ℕ) (c3 : Bool) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (deadFast fu c3 F v) (firstLive fu c3 F r) (some (v, r))

private def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

private def snocO (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => a :: snocO e t

private def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ (snocO (y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) OQ)

private def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) 625) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

private def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

private def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 1250 Pi) (Nat.mul 626 S)

private def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 5 (Nat.succ r)) S) 625) 0) r (ledgerGo S k (Nat.succ r))

private def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 3 0

private def nextMers (N : ℕ) : ℕ :=
  cond (Nat.ble N 3) 3
    (cond (Nat.ble N 7) 7
      (cond (Nat.ble N 31) 31
        (cond (Nat.ble N 127) 127
          (cond (Nat.ble N 8191) 8191
            (cond (Nat.ble N 131071) 131071
              (cond (Nat.ble N 524287) 524287
                (cond (Nat.ble N 2147483647) 2147483647
                  (cond (Nat.ble N 2305843009213693951) 2305843009213693951 N))))))))

private def align3 (step q1 : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod q1 3) 2) q1
    (cond (Nat.beq (Nat.mod (Nat.add q1 step) 3) 2) (Nat.add q1 step)
      (Nat.add q1 (Nat.mul 2 step)))

private def minChildFast (N c : ℕ) (c3 : Bool) : ℕ :=
  let s2 := Nat.mul 2 c
  let q0 := Nat.mul (Nat.div (Nat.add N s2) s2) s2
  cond c3 (Nat.sub (align3 s2 q0) 1) (Nat.sub q0 1)

private def openRatioFast (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], num, den => (num, den)
  | e :: t, num, den =>
    let q := minChildFast N e.1 c3
    openRatioFast N c3 t (Nat.mul num (Nat.succ q)) (Nat.mul den (Nat.sub q 1))

private def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) (c3 : Bool) : Bool :=
  cond (Nat.ble 5 N)
    (let r := ledgerLeftA S
     let M := nextMers N
     let p := openRatioFast N c3 OQ 1 1
     Nat.blt
       (Nat.mul (Nat.mul C_NUM S) (Nat.mul p.1 (Nat.mul (Nat.pow (Nat.succ N) r) (Nat.succ M))))
       (Nat.mul (Nat.mul C_DEN Pi) (Nat.mul p.2 (Nat.mul (Nat.pow (Nat.sub N 1) r) (Nat.sub M 3)))))
    false

private def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
private def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
private def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

private def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

private def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

private def eqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

private def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)) →
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, c3, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqBool h.2.2.2.2.2.1 c3)
          (and (eqL h.2.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2.2 OQ))))))))
      (isHole t Pi N S PN fu c3 F OQ)

private def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l =>
    or (and chkUp (upOkA Pi S)) (or (lowOkFast OQ S Pi lowN c3)
      (match firstLive fu c3 F l with
      | none =>
        let N' := advN winN
        let PN' := advP PN N'
        let fu' := advFu fu N'
        let F' := keepGe N' F
        or (isHole holes Pi N' S PN' fu' c3 F' OQ)
          (search holes f N' N' PN' fu' c3 false F' OQ S Pi
            (isort (genZ N' c3 OQ S 4 1 (Nat.mul 2 PN') [])))
      | some (y, r) =>
        let low' := Nat.succ y
        let c3' := or c3 (Nat.beq (Nat.mod low' 3) 0)
        let c3e := or c3 (Nat.beq y 3)
        and (search holes f winN low' PN fu c3' true F (consO y PN (keepO low' OQ))
              (Nat.mul low' S) (Nat.mul y Pi)
              (keepR y (Nat.gcd low' Pi) (Nat.mul low' S) r))
            (search holes f winN low' PN fu c3e false F OQ S Pi r)))

-- Section 2. Unfolding equations.

private theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
private theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
private theorem cheapDead_eq (c3 : Bool) (v : ℕ) : cheapDead c3 v =
    ((c3 && !(Nat.beq (v % 3) 1)) || (Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1))) := rfl
private theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
private theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
private theorem emitLeaf_eq (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) : emitLeaf N c3 w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (cheapDead c3 (pw * w - 1)) acc ((pw * w - 1) :: acc)) acc := rfl
private theorem genInc_nil (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) :
    genInc N c3 [] w pw acc = emitLeaf N c3 w pw acc := rfl
private theorem genInc_cons (N : ℕ) (c3 : Bool) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) :
    genInc N c3 (e :: t) w pw acc =
      cond (Nat.ble (e.1 * w) N) (genInc N c3 t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (genInc N c3 t w pw acc))
        (emitLeaf N c3 w pw acc) := rfl
private theorem genZ_zero (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) :
    genZ N c3 OQ S 0 w pw acc = acc := rfl
private theorem genZ_succ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) :
    genZ N c3 OQ S (k + 1) w pw acc =
      cond (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
        (genZ N c3 OQ S k (5 * w) (stepP N (5 * w) 4 pw) (genInc N c3 OQ w pw acc)) acc := rfl
private theorem insertLe_nil (x : ℕ) : insertLe x [] = [x] := rfl
private theorem insertLe_cons (x y : ℕ) (t : List ℕ) :
    insertLe x (y :: t) = cond (Nat.beq x y) (y :: t) (cond (Nat.ble x y) (x :: y :: t) (y :: insertLe x t)) := rfl
private theorem isort_nil : isort [] = [] := rfl
private theorem isort_cons (x : ℕ) (t : List ℕ) : isort (x :: t) = insertLe x (isort t) := rfl
private theorem deadFast_eq (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) :
    deadFast fu c3 F v = ((c3 && !(Nat.beq (v % 3) 1)) || (isBad v || (memB v F ||
      (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))))) := rfl
private theorem firstLive_cons (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu c3 F (v :: r) = cond (deadFast fu c3 F v) (firstLive fu c3 F r) (some (v, r)) := rfl
private theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
private theorem snocO_nil (e : ℕ × ℕ) : snocO e [] = [e] := rfl
private theorem snocO_cons (e a : ℕ × ℕ) (t : List (ℕ × ℕ)) : snocO e (a :: t) = a :: snocO e t := rfl
private theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ (snocO (y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) OQ) := rfl
private theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 625) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
private theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
private theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (1250 * Pi) (626 * S) := rfl
private theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (5 ^ (r + 1) * S % 625) 0) r (ledgerGo S k (r + 1)) := rfl
private theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
private theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
private theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl
private theorem align3_eq (step q1 : ℕ) : align3 step q1 =
    cond (Nat.beq (q1 % 3) 2) q1
      (cond (Nat.beq ((q1 + step) % 3) 2) (q1 + step) (q1 + 2 * step)) := rfl
private theorem minChildFast_eq (N c : ℕ) (c3 : Bool) : minChildFast N c c3 =
    cond c3
      (align3 (2 * c) ((N + 2 * c) / (2 * c) * (2 * c)) - 1)
      ((N + 2 * c) / (2 * c) * (2 * c) - 1) := rfl
private theorem openRatioFast_nil (N : ℕ) (c3 : Bool) (num den : ℕ) :
    openRatioFast N c3 [] num den = (num, den) := rfl
private theorem openRatioFast_cons (N : ℕ) (c3 : Bool) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (num den : ℕ) :
    openRatioFast N c3 (e :: t) num den =
      openRatioFast N c3 t (num * (minChildFast N e.1 c3 + 1)) (den * (minChildFast N e.1 c3 - 1)) := rfl
private theorem lowOkFast_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) (c3 : Bool) : lowOkFast OQ S Pi N c3 =
    cond (Nat.ble 5 N)
      (let r := ledgerLeftA S
       let M := nextMers N
       let p := openRatioFast N c3 OQ 1 1
       Nat.blt (C_NUM * S * (p.1 * ((N + 1) ^ r * (M + 1))))
         (C_DEN * Pi * (p.2 * ((N - 1) ^ r * (M - 3)))))
      false := rfl

private theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

private theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [Nat.blt_eq]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb; exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

private def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

private def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

private structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 5 ∉ P
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

private structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oqs : (OQ.map Prod.fst).Pairwise (· < ·)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu
  hc3 : c3 = true → ∀ q ∈ P, q ∉ X → q ≠ 3 ∧ ¬ 3 ∣ q + 1

private structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu c3 F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  oqlt : ∀ e ∈ OQ, e.1 < N

private structure Win (P : Finset ℕ) (X : List ℕ) (winN lowN PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X winN PN fu c3 F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * winN → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * winN
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, lowN ≤ v ∧ v + 1 < 2 * winN
  cl : ∀ p ∈ P, p < lowN → p ∈ X
  srt : l.Pairwise (· < ·)
  hlow : winN ≤ lowN
  hlow2 : lowN ≤ 2 * winN - 1
  oqlt : ∀ e ∈ OQ, e.1 < lowN

-- Section 4. Elementary lemmas.

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by have he : e = 0 := by rw [pow_zero] at h; omega
                     rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

private theorem not_fermat {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) :
    (Nat.blt 3 p && !(Nat.beq (powMod p fu 3 (p - 1)) 1)) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases h3 : 3 < p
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
  · left; rw [blt_false]; omega

private theorem not_cheapDead {p : ℕ} {c3 : Bool} (hp : p.Prime)
    (hc3 : c3 = true → p ≠ 3 ∧ ¬ 3 ∣ p + 1) : cheapDead c3 p = false := by
  rw [cheapDead_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · cases c3
    · left; rfl
    · right
      obtain ⟨hp3, h3np⟩ := hc3 rfl
      have hp0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hp2 : (p + 1) % 3 ≠ 0 := fun h0 => h3np (Nat.dvd_of_mod_eq_zero h0)
      have h1 : p % 3 = 1 := by omega
      rw [h1]; rfl
  · by_cases h47 : 47 < p
    · right; rw [prim_coprime hp h47]; rfl
    · left; rw [blt_false]; omega

private theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h); exact Or.inl (Nat.eq_of_beq_eq_true h); exact Or.inr h
    · rintro (h | h); exact Or.inl (h ▸ Nat.beq_refl v); exact Or.inr h

private theorem mem_insertLe (x : ℕ) : ∀ (l : List ℕ) (v : ℕ), v ∈ insertLe x l ↔ v = x ∨ v ∈ l
  | [], v => by simp [insertLe_nil]
  | y :: t, v => by
    rw [insertLe_cons]
    cases heq : Nat.beq x y
    · rw [cond_false]
      cases hle : Nat.ble x y
      · rw [cond_false, List.mem_cons, mem_insertLe x t v, List.mem_cons]; tauto
      · rw [cond_true, List.mem_cons, List.mem_cons]
    · have hxy : x = y := Nat.eq_of_beq_eq_true heq
      rw [cond_true, hxy, List.mem_cons]; tauto

private theorem mem_isort : ∀ (l : List ℕ) (v : ℕ), v ∈ isort l ↔ v ∈ l
  | [], v => by simp [isort_nil]
  | x :: t, v => by rw [isort_cons, mem_insertLe, mem_isort t v, List.mem_cons]

private theorem sorted_insertLe (x : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (insertLe x l).Pairwise (· < ·)
  | [], _ => by simp [insertLe_nil]
  | y :: t, hp => by
    rw [insertLe_cons]
    cases heq : Nat.beq x y
    · have hne : x ≠ y := beq_false_iff.mp heq
      rw [cond_false]
      cases hle : Nat.ble x y
      · have hyx : y < x := ble_false.mp hle
        rw [cond_false, List.pairwise_cons]; rw [List.pairwise_cons] at hp
        refine ⟨fun z hz => ?_, sorted_insertLe x t hp.2⟩
        rcases (mem_insertLe x t z).mp hz with rfl | hzt
        · exact hyx
        · exact hp.1 z hzt
      · have hxy : x < y := by have := Nat.le_of_ble_eq_true hle; omega
        rw [cond_true, List.pairwise_cons]; rw [List.pairwise_cons] at hp
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hxy
        · exact lt_trans hxy (hp.1 z hzt)
    · rw [cond_true]; exact hp

private theorem sorted_isort : ∀ (l : List ℕ), (isort l).Pairwise (· < ·)
  | [] => by simp [isort_nil]
  | x :: t => sorted_insertLe x (isort t) (sorted_isort t)

private theorem firstLive_none (fu : ℕ) (c3 : Bool) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu c3 F l = none → ∀ v ∈ l, deadFast fu c3 F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : deadFast fu c3 F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu c3 F r h v hv

private theorem firstLive_some (fu : ℕ) (c3 : Bool) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu c3 F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, deadFast fu c3 F v = true) ∧ deadFast fu c3 F y = false
  | [], y, r, h => by
    have h0 : firstLive fu c3 F [] = none := rfl
    rw [h0] at h; exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : deadFast fu c3 F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu c3 F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

private theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by have h0 : keepO y1 [] = [] := rfl; rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, hna⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd ha h2; exact ⟨h, h2⟩

private theorem sorted_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Pairwise (· < ·) → ((keepO y1 t).map Prod.fst).Pairwise (· < ·)
  | [], _ => by have h0 : keepO y1 [] = [] := rfl; rw [h0]; simp
  | a :: t, hp => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, List.map_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, sorted_keepO y1 t hp.2⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact hp.1 e.1 (List.mem_map.mpr ⟨e, ((mem_keepO y1 t e).mp he).1, rfl⟩)
    · rw [cond_true]; exact sorted_keepO y1 t hp.2

private theorem mem_snocO (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ snocO e t ↔ x ∈ t ∨ x = e
  | [], x => by simp [snocO_nil]
  | a :: t, x => by rw [snocO_cons, List.mem_cons, List.mem_cons, mem_snocO e t x]; tauto

private theorem sorted_snocO (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Pairwise (· < ·) → (∀ x ∈ t, x.1 < e.1) →
    ((snocO e t).map Prod.fst).Pairwise (· < ·)
  | [], _, _ => by simp [snocO_nil]
  | a :: t, hp, hlt => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [snocO_cons, List.map_cons, List.pairwise_cons]
    refine ⟨fun z hz => ?_, sorted_snocO e t hp.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rcases (mem_snocO e t x).mp hx with hxt | rfl
    · exact hp.1 x.1 (List.mem_map.mpr ⟨x, hxt, rfl⟩)
    · exact hlt a List.mem_cons_self

private theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 625 ∣ (v + 1) * S2
  | [], v => by have h0 : keepR y D S2 [] = [] := rfl; rw [h0]; simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 625) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 625 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 625) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd h2 hna; exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 625 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, ha⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩

private theorem sorted_keepR (y D S2 : ℕ) : ∀ (t : List ℕ), t.Pairwise (· < ·) → (keepR y D S2 t).Pairwise (· < ·)
  | [], _ => by have h0 : keepR y D S2 [] = [] := rfl; rw [h0]; simp
  | a :: t, hp => by
    rw [List.pairwise_cons] at hp
    rw [keepR_cons]
    cases (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 625) 0)))
    · rw [cond_false]; exact sorted_keepR y D S2 t hp.2
    · rw [cond_true, List.pairwise_cons]
      exact ⟨fun z hz => hp.1 z ((mem_keepR y D S2 t z).mp hz).1, sorted_keepR y D S2 t hp.2⟩

private theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by have h0 : keepGe N [] = [] := rfl; rw [h0]; simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd h2 hna; exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, ha⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩

private theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqL [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqL (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

private theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

private theorem eqBool_eq : ∀ (a b : Bool), eqBool a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by cases h
  | false, true, h => by cases h

private theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (Pi N S PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)),
    isHole hs Pi N S PN fu c3 F OQ = true → (Pi, N, S, PN, fu, c3, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, c3, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu c3 F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7, a8) :: t, Pi, N, S, PN, fu, c3, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7, a8) :: t) Pi N S PN fu c3 F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqBool a6 c3 && (eqL a7 F && eqP a8 OQ))))))) || isHole t Pi N S PN fu c3 F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqBool_eq _ _ h6, eqL_eq _ _ h7, eqP_eq _ _ h8]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ _ h)

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 313 := by
  unfold isClosed; exact beq_false_iff

private theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4; exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

private theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

private theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 625 ∣ 5 ^ a * s) :
    625 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

private theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 625 ∣ 5 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (5 ^ (r + 1) * S % 625) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

private theorem ledger_spec {S c : ℕ} (h : ¬ 625 ∣ 5 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 3 0 c h ?_
  by_contra hlt
  have h4 : 5 ^ 4 ∣ 5 ^ c := pow_dvd_pow 5 (by omega)
  exact h (Dvd.dvd.mul_right h4 S)

-- Mersenne lower bound up to 2^61 - 1.

private def mersWitness (k : ℕ) : ℕ :=
  match k with
  | 4 => 3 | 6 => 3 | 8 => 3 | 9 => 7 | 10 => 3 | 11 => 23 | 12 => 3
  | 14 => 3 | 15 => 7 | 16 => 3 | 18 => 3 | 20 => 3 | 21 => 7 | 22 => 3
  | 23 => 47 | 24 => 3 | 25 => 31 | 26 => 3 | 27 => 7 | 28 => 3 | 29 => 233
  | 30 => 3 | 32 => 3 | 33 => 7 | 34 => 3 | 35 => 31 | 36 => 3 | 37 => 223
  | 38 => 3 | 39 => 7 | 40 => 3 | 41 => 13367 | 42 => 3 | 43 => 431 | 44 => 3
  | 45 => 7 | 46 => 3 | 47 => 2351 | 48 => 3 | 49 => 127 | 50 => 3 | 51 => 7
  | 52 => 3 | 53 => 6361 | 54 => 3 | 55 => 31 | 56 => 3 | 57 => 7 | 58 => 3
  | 59 => 179951 | 60 => 3
  | _ => 1

private theorem mers_exp_valid (k : ℕ) (hk : k < 61) (hp : (2 ^ k - 1).Prime) :
    k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19 ∨ k = 31 := by
  have hchk : ∀ i : Fin 61,
      (i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 7 ∨ i.1 = 13 ∨ i.1 = 17 ∨ i.1 = 19 ∨ i.1 = 31) ∨
      i.1 ≤ 1 ∨ (1 < mersWitness i.1 ∧ mersWitness i.1 < 2 ^ i.1 - 1 ∧ (2 ^ i.1 - 1) % mersWitness i.1 = 0) := by
    decide +kernel
  rcases hchk ⟨k, hk⟩ with h | h | ⟨h1, h2, h3⟩
  · exact h
  · have : 2 ^ k - 1 ≤ 1 := by interval_cases k <;> norm_num
    exact absurd hp.two_le (by omega)
  · dsimp only at h1 h2 h3
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with he | he
    · exact absurd he (by omega)
    · exact absurd he (by omega)

private theorem nextMers_ge (N : ℕ) : N ≤ nextMers N := by
  unfold nextMers
  cases h1 : Nat.ble N 3
  · rw [cond_false]; cases h2 : Nat.ble N 7
    · rw [cond_false]; cases h3 : Nat.ble N 31
      · rw [cond_false]; cases h4 : Nat.ble N 127
        · rw [cond_false]; cases h5 : Nat.ble N 8191
          · rw [cond_false]; cases h6 : Nat.ble N 131071
            · rw [cond_false]; cases h7 : Nat.ble N 524287
              · rw [cond_false]; cases h8 : Nat.ble N 2147483647
                · rw [cond_false]; cases h9 : Nat.ble N 2305843009213693951
                  · rw [cond_false]
                  · rw [cond_true]; exact Nat.le_of_ble_eq_true h9
                · rw [cond_true]; exact Nat.le_of_ble_eq_true h8
              · rw [cond_true]; exact Nat.le_of_ble_eq_true h7
            · rw [cond_true]; exact Nat.le_of_ble_eq_true h6
          · rw [cond_true]; exact Nat.le_of_ble_eq_true h5
        · rw [cond_true]; exact Nat.le_of_ble_eq_true h4
      · rw [cond_true]; exact Nat.le_of_ble_eq_true h3
    · rw [cond_true]; exact Nat.le_of_ble_eq_true h2
  · rw [cond_true]; exact Nat.le_of_ble_eq_true h1

private theorem nextMers_le_of_mem {N q : ℕ} (hqN : N ≤ q)
    (hq : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 ∨ q = 2147483647 ∨ 2305843009213693951 ≤ q) :
    nextMers N ≤ q := by
  unfold nextMers
  cases h1 : Nat.ble N 3
  · have := ble_false.mp h1; rw [cond_false]; cases h2 : Nat.ble N 7
    · have := ble_false.mp h2; rw [cond_false]; cases h3 : Nat.ble N 31
      · have := ble_false.mp h3; rw [cond_false]; cases h4 : Nat.ble N 127
        · have := ble_false.mp h4; rw [cond_false]; cases h5 : Nat.ble N 8191
          · have := ble_false.mp h5; rw [cond_false]; cases h6 : Nat.ble N 131071
            · have := ble_false.mp h6; rw [cond_false]; cases h7 : Nat.ble N 524287
              · have := ble_false.mp h7; rw [cond_false]; cases h8 : Nat.ble N 2147483647
                · have := ble_false.mp h8; rw [cond_false]; cases h9 : Nat.ble N 2305843009213693951
                  · rw [cond_false]; exact hqN
                  · rw [cond_true]; omega
                · rw [cond_true]; omega
              · rw [cond_true]; omega
            · rw [cond_true]; omega
          · rw [cond_true]; omega
        · rw [cond_true]; omega
      · rw [cond_true]; omega
    · rw [cond_true]; omega
  · rw [cond_true]; omega

private theorem mersenne_ge_nextMers {q N k : ℕ} (hq : q.Prime) (hqN : N ≤ q) (hk : q + 1 = 2 ^ k) :
    nextMers N ≤ q := by
  refine nextMers_le_of_mem hqN ?_
  by_cases h61 : 61 ≤ k
  · right; right; right; right; right; right; right; right
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h61
    norm_num at this; omega
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [hqeq] at hq
    rcases mers_exp_valid k (by omega) hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hqeq <;> omega

-- Per-open-prime minChildFast lower bound.

private theorem align3_ge (step q1 : ℕ) : q1 ≤ align3 step q1 := by
  rw [align3_eq]
  cases Nat.beq (q1 % 3) 2
  · rw [cond_false]
    cases Nat.beq ((q1 + step) % 3) 2
    · rw [cond_false]; omega
    · rw [cond_true]; omega
  · rw [cond_true]

private theorem minChildFast_ge {N c : ℕ} {c3 : Bool} (hc : 0 < c) : N ≤ minChildFast N c c3 := by
  rw [minChildFast_eq]
  have hs2 : 0 < 2 * c := by omega
  have hq0 : N + 1 ≤ (N + 2 * c) / (2 * c) * (2 * c) := by
    have hdm := Nat.div_add_mod (N + 2 * c) (2 * c)
    have hlt := Nat.mod_lt (N + 2 * c) hs2
    rw [mul_comm] at hdm; omega
  cases c3
  · rw [cond_false]; omega
  · rw [cond_true]
    have h1 := align3_ge (2 * c) ((N + 2 * c) / (2 * c) * (2 * c))
    omega

private theorem align3_le {step q0 T : ℕ} (hstep : step % 3 ≠ 0) (hd : step ∣ T) (hd0 : step ∣ q0)
    (hle : q0 ≤ T) (hT3 : T % 3 = 2) : align3 step q0 ≤ T := by
  obtain ⟨a, rfl⟩ := hd0
  obtain ⟨b, rfl⟩ := hd
  have hs : 0 < step := by omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left hle hs
  rw [align3_eq]
  cases h0 : Nat.beq (step * a % 3) 2
  · rw [cond_false]
    have h0' : step * a % 3 ≠ 2 := beq_false_iff.mp h0
    cases h1 : Nat.beq ((step * a + step) % 3) 2
    · rw [cond_false]
      have h1' : (step * a + step) % 3 ≠ 2 := beq_false_iff.mp h1
      have hba : a + 2 ≤ b := by
        by_contra hlt
        have : b = a ∨ b = a + 1 := by omega
        rcases this with rfl | rfl
        · exact h0' hT3
        · rw [mul_add, mul_one] at hT3; exact h1' hT3
      have hle2 := Nat.mul_le_mul_left step hba
      linarith
    · rw [cond_true]
      have hba : a + 1 ≤ b := by
        by_contra hlt
        have : b = a := by omega
        subst this; exact h0' hT3
      have hle1 := Nat.mul_le_mul_left step hba
      linarith
  · rw [cond_true]; exact hle

private theorem minChildFast_le {N c q : ℕ} {c3 : Bool} (hc : c.Prime) (hc2 : c ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hNq : N ≤ q) (hcd : c ∣ q + 1)
    (hc3q : c3 = true → q ≠ 3 ∧ ¬ 3 ∣ q + 1) :
    minChildFast N c c3 ≤ q := by
  have h2q : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm
  have hs2d : 2 * c ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2q hcd
  have hs2pos : 0 < 2 * c := by have := hc.pos; omega
  have hq0le : (N + 2 * c) / (2 * c) * (2 * c) ≤ q + 1 := by
    obtain ⟨m, hm⟩ := hs2d
    have hlt : (N + 2 * c) / (2 * c) ≤ m := by
      rw [Nat.div_le_iff_le_mul_add_pred hs2pos]; omega
    calc (N + 2 * c) / (2 * c) * (2 * c) ≤ m * (2 * c) := Nat.mul_le_mul_right _ hlt
      _ = q + 1 := by rw [hm, mul_comm]
  rw [minChildFast_eq]
  cases c3
  · rw [cond_false]; omega
  · rw [cond_true]
    obtain ⟨hq3, h3nq⟩ := hc3q rfl
    have hc3ne : c ≠ 3 := fun h => h3nq (h ▸ hcd)
    have hs2m3 : (2 * c) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ 2 * c := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h32 | h3c
      · omega
      · exact hc3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hc).mp h3c).symm
    have hq3m : (q + 1) % 3 = 2 := by
      have hqmod : q % 3 ≠ 0 := fun h0 =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hqmod2 : (q + 1) % 3 ≠ 0 := fun h0 => h3nq (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hal := align3_le hs2m3 hs2d (dvd_mul_left (2 * c) _) hq0le hq3m
    omega

private theorem openRatioFast_eq (N : ℕ) (c3 : Bool) : ∀ (L : List (ℕ × ℕ)) (num den : ℕ),
    (openRatioFast N c3 L num den).1 = num * (L.map (fun e => minChildFast N e.1 c3 + 1)).prod ∧
    (openRatioFast N c3 L num den).2 = den * (L.map (fun e => minChildFast N e.1 c3 - 1)).prod
  | [], num, den => by simp [openRatioFast_nil]
  | e :: t, num, den => by
    rw [openRatioFast_cons]
    obtain ⟨h1, h2⟩ := openRatioFast_eq N c3 t (num * (minChildFast N e.1 c3 + 1)) (den * (minChildFast N e.1 c3 - 1))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

-- Section 5. The candidates.

private theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

private theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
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
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]; exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

private theorem acc_sub_emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) (v : ℕ) (h : v ∈ acc) :
    v ∈ emitLeaf N c3 w pw acc := by
  rw [emitLeaf_eq]
  cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
  · rw [cond_false]; exact h
  · rw [cond_true]
    cases cheapDead c3 (pw * w - 1)
    · rw [cond_false]; exact List.mem_cons_of_mem _ h
    · rw [cond_true]; exact h

private theorem emitLeaf_bounds (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) (v : ℕ)
    (h : v ∈ emitLeaf N c3 w pw acc) : v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N) := by
  rw [emitLeaf_eq] at h
  cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
  · rw [hb, cond_false] at h; exact Or.inl h
  · rw [hb, cond_true] at h
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
    cases hd : cheapDead c3 (pw * w - 1)
    · rw [hd, cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · right; omega
      · exact Or.inl h
    · rw [hd, cond_true] at h; exact Or.inl h

private theorem acc_sub_genInc (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genInc N c3 t w pw acc
  | [], w, pw, acc, v, h => by rw [genInc_nil]; exact acc_sub_emitLeaf N c3 w pw acc v h
  | e :: t, w, pw, acc, v, h => by
    rw [genInc_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]; exact acc_sub_emitLeaf N c3 w pw acc v h
    · rw [cond_true]; exact acc_sub_genInc N c3 t _ _ _ v (acc_sub_genInc N c3 t w pw acc v h)

private theorem genInc_bounds (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genInc N c3 t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by rw [genInc_nil] at h; exact emitLeaf_bounds N c3 w pw acc v h
  | e :: t, w, pw, acc, v, h => by
    rw [genInc_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h; exact emitLeaf_bounds N c3 w pw acc v h
    · rw [hb, cond_true] at h
      rcases genInc_bounds N c3 t _ _ _ v h with h | h
      · exact genInc_bounds N c3 t w pw acc v h
      · exact Or.inr h

private theorem mem_emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) {a T i : ℕ}
    (ha : pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hT : T = 2 ^ i * w) (hNT : N < T) (hT2 : T < 2 * N) (hcd : cheapDead c3 (T - 1) = false) :
    T - 1 ∈ emitLeaf N c3 w pw acc := by
  have hEq : pw * w = T := by
    rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
  have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
  rw [emitLeaf_eq, hEq, hg, cond_true, hcd, cond_false]
  exact List.mem_cons_self

private theorem mem_genInc (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    (t.map Prod.fst).Pairwise (· < ·) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N →
    cheapDead c3 (T - 1) = false → T - 1 ∈ genInc N c3 t w pw acc
  | [], _, _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hcd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    rw [genInc_nil]
    exact mem_emitLeaf N c3 w pw acc ha h1 h2 hT hNT hT2 hcd
  | e :: t, hl, hsrt, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hcd => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.pairwise_cons] at hsrt
    rw [genInc_cons]
    cases hg : Nat.ble (e.1 * w) N
    · rw [cond_false]
      have hgt : N < e.1 * w := ble_false.mp hg
      have hd1 : d = 1 := by
        by_contra hne
        have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul, mul_zero] at hT; omega
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hqp : q ∣ ((e :: t).map Prod.fst).prod := hqd.trans hd
        obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hq)).mp hqp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hyP := (hl y hy).1
        have hqe : q = y.1 := (Nat.prime_dvd_prime_iff_eq hq hyP).mp hqx
        subst hqe
        have hey : e.1 ≤ y.1 := by
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact le_rfl
          · exact le_of_lt (hsrt.1 y.1 (List.mem_map.mpr ⟨y, hyt, rfl⟩))
        have hqd_le : y.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd
        have := Nat.mul_le_mul_right w (hey.trans hqd_le)
        omega
      subst hd1; rw [one_mul] at hT
      obtain ⟨a, ha⟩ := hpw
      exact mem_emitLeaf N c3 w pw acc ha h1 h2 hT hNT hT2 hcd
    · rw [cond_true]
      have hcw_le : e.1 * w ≤ N := Nat.le_of_ble_eq_true hg
      rw [List.map_cons, List.prod_cons] at hd
      by_cases hcd' : e.1 ∣ d
      · obtain ⟨d', rfl⟩ := hcd'
        have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
        obtain ⟨k, hk, hk1, hk2⟩ := he.2
        obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw_le
        refine mem_genInc N c3 t ht hsrt.2 (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hcd
        · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
          rw [e2]; exact hle
        · rw [hT]; ring
      · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd').symm
        rw [mul_comm] at hd
        have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
        have ih := mem_genInc N c3 t ht hsrt.2 w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hcd
        exact acc_sub_genInc N c3 t _ _ _ _ ih

private theorem acc_sub_genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N c3 OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
    · rw [cond_false]; exact h
    · rw [cond_true]; exact acc_sub_genZ N c3 OQ S k _ _ _ v (acc_sub_genInc N c3 OQ w pw acc v h)

private theorem genZ_bounds (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N c3 OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N c3 OQ S k _ _ _ v h with h | h
      · exact genInc_bounds N c3 OQ w pw acc v h
      · exact Or.inr h

private theorem mem_genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2)
    (hOQs : (OQ.map Prod.fst).Pairwise (· < ·)) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 5 ^ j * w * d ≤ N →
    ¬ 625 ∣ 5 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (5 ^ j * w * d) → N < T → T < 2 * N →
    cheapDead c3 (T - 1) = false → T - 1 ∈ genZ N c3 OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hcd => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 5 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 5 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 625) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 5 ^ j * w * S = 5 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · rw [pow_zero, one_mul] at hle hT
      have hm := mem_genInc N c3 OQ hOQ hOQs w pw acc hpw h1 h2 d hd (by rw [mul_comm]; exact hle) T i
        (by rw [hT]; ring) hNT hT2 hcd
      exact acc_sub_genZ N c3 OQ S k _ _ _ _ hm
    · have h5w : 5 * w ≤ N := by
        have h3 : 5 * w ≤ 5 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (by rw [pow_succ]; exact Nat.le_mul_of_pos_left 5 (by positivity))
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 (c := 5) (pc := 4) (k := 2) (by norm_num) (by norm_num) (by norm_num) h5w
      refine mem_genZ N c3 OQ S hOQ hOQs k (5 * w) (stepP N (5 * w) 4 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_ T i ?_ hNT hT2 hcd
      · have e : 5 ^ j * (5 * w) * d = 5 ^ (j + 1) * w * d := by rw [pow_succ]; ring
        rw [e]; exact hle
      · have e : 5 ^ j * (5 * w) * S = 5 ^ (j + 1) * w * S := by rw [pow_succ]; ring
        rw [e]; exact hled
      · rw [hT, pow_succ]; ring

private theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hp2 : p + 1 < 2 * N)
    (hpX : p ∉ X) : p ∈ genZ N c3 OQ S 4 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2' := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2'
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ OQ.map Prod.fst := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2' hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc313 p hp (e ▸ hcp)),
      fun x hx hcx => hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op c hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (5 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 5 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * 1 * d) ≤ 2 ^ i * (5 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 625 ∣ 5 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2 := fun e he =>
    ⟨(C.hP e.1 (b.xP e.1 (b.oq e he).1)).1, (b.oq e he).2⟩
  have hcd : cheapDead c3 ((p + 1) - 1) = false := by
    rw [Nat.add_sub_cancel]
    exact not_cheapDead hpp (fun hc3t => b.hc3 hc3t p hp hpX)
  have hm := mem_genZ N c3 OQ S hOQ b.oqs 4 1 (2 * PN) [] ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
    (by have := b.pn2; omega) (by have := b.pn1; omega) j d hjL hdD hwN hled (p + 1) i hpw (by omega) hp2 hcd
  simpa only [Nat.add_sub_cancel] using hm

private theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi p : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hp : p ∈ P) (hp2 : p + 1 < 2 * N) (hd : deadFast fu c3 F p = true) : p ∈ X := by
  by_contra hpX
  rw [deadFast_eq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hc3 | hb | hm | hc
  · rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff] at hc3
    obtain ⟨hp3, h3np⟩ := b.hc3 hc3.1 p hp hpX
    have hpp := (C.hP p hp).1
    have hp0 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hp2' : (p + 1) % 3 ≠ 0 := fun h0 => h3np (Nat.dvd_of_mod_eq_zero h0)
    omega
  · exact C.hz ((Nat.eq_of_beq_eq_true hb) ▸ hp)
  · exact hpX (b.fX p ((memB_iff p F).mp hm))
  · have hfu := b.hfu
    have hnf := not_fermat (fu := fu) (C.hP p hp).1 (by omega)
    rw [hnf] at hc; exact absurd hc (by simp)

-- Section 6. The two contradictions.

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hPi, b.hS, Nat.ble_eq] at hchk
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
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (1250 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

private theorem list_div_prod (f : ℕ → ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ f x) →
    (l.map (fun x => ((f x : ℚ) + 1) / ((f x : ℚ) - 1))).prod =
      ((l.map (fun x => f x + 1)).prod : ℚ) / ((l.map (fun x => f x - 1)).prod : ℚ)
  | [], _ => by simp
  | a :: t, h => by
    have ha : 2 ≤ f a := h a List.mem_cons_self
    have hsub : ((f a - 1 : ℕ) : ℚ) = (f a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ha0 : (0 : ℚ) < (f a : ℚ) - 1 := by
      have : (2 : ℚ) ≤ f a := by exact_mod_cast ha
      linarith
    have ht := list_div_prod f t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht0 : (0 : ℚ) < ((t.map (fun x => f x - 1)).prod : ℚ) := by
      exact_mod_cast List.prod_pos fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := h x (List.mem_cons_of_mem _ hx); omega
    rw [List.map_cons, List.prod_cons, ht, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    push_cast; rw [hsub]; field_simp

private theorem final_ineq {S Pi N M r A B : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M) (hPi : 0 < Pi) (hB : 0 < B)
    (h : C_NUM * S * (A * ((N + 1) ^ r * (M + 1))) <
      C_DEN * Pi * (B * ((N - 1) ^ r * (M - 3)))) :
    (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) * (((A : ℚ) / B) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) < 2 := by
  have hcn : C_NUM = (2 ^ 64 + 1) * 626 := by decide
  have hcd : C_DEN = 1250 * 2 ^ 64 := by decide
  rw [hcn, hcd] at h
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  rw [hN1, hM3] at hq
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hM5q : (5 : ℚ) ≤ M := by exact_mod_cast hM
  have hNpos : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by linarith
  have hPipos : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
  have hden : (0 : ℚ) < (2 : ℚ) ^ 64 * 625 * Pi * ((N : ℚ) - 1) ^ r * ((M : ℚ) - 3) * B := by positivity
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) * (((A : ℚ) / B) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * 626 * S * (A * (((N : ℚ) + 1) ^ r * ((M : ℚ) + 1)))) /
        ((2 : ℚ) ^ 64 * 625 * Pi * ((N : ℚ) - 1) ^ r * ((M : ℚ) - 3) * B) := by
    rw [div_pow]; field_simp
  rw [e, div_lt_iff₀ hden]
  linarith

private theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X winN PN fu c3 F OQ S Pi)
    (hcl : ∀ p ∈ P, p < lowN → p ∈ X) (hchk : lowOkFast OQ S Pi lowN c3 = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkFast_eq] at hchk
  cases hN5b : Nat.ble 5 lowN
  · rw [hN5b, cond_false] at hchk; exact absurd hchk (by simp)
  rw [hN5b, cond_true] at hchk
  have hN5 : 5 ≤ lowN := Nat.le_of_ble_eq_true hN5b
  dsimp only at hchk
  rw [Nat.blt_eq] at hchk
  let r := ledgerLeftA S
  let M := nextMers lowN
  obtain ⟨hnum, hden⟩ := openRatioFast_eq lowN c3 OQ 1 1
  rw [one_mul] at hnum hden
  change C_NUM * S * ((openRatioFast lowN c3 OQ 1 1).1 * ((lowN + 1) ^ r * (M + 1))) <
    C_DEN * Pi * ((openRatioFast lowN c3 OQ 1 1).2 * ((lowN - 1) ^ r * (M - 3))) at hchk
  rw [hnum, hden] at hchk
  have hMge : lowN ≤ M := nextMers_ge lowN
  have hM5 : 5 ≤ M := le_trans hN5 hMge
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), lowN ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc313 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((lowN : ℚ) + 1) / ((lowN : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hBN1 : (1 : ℚ) ≤ ((lowN : ℚ) + 1) / ((lowN : ℚ) - 1) := by
    have : (5 : ℚ) ≤ lowN := by exact_mod_cast hN5
    rw [le_div_iff₀ (by linarith)]; linarith
  let mc := fun c : ℕ => minChildFast lowN c c3
  have hmc_ge : ∀ c ∈ OQ.map Prod.fst, lowN ≤ mc c := fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact minChildFast_ge (C.hP e.1 (hXP e.1 (b.oq e he).1)).1.pos
  have hmc_ge2 : ∀ c, 0 < c → 2 ≤ mc c := fun c hc => le_trans (by omega) (minChildFast_ge hc)
  have hprodA_le : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ q ∈ R.filter (fun q => g q ≠ 1), (((mc (g q) : ℚ) + 1) / ((mc (g q) : ℚ) - 1)) := by
    refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hRP q hqR) h1
    have hle := minChildFast_le hc hc2 (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2
      (hQN q (hRQ q hqR)) (hg q).1
      (fun hc3t => b.hc3 hc3t q (hRP q hqR) (hQX q (hRQ q hqR)))
    exact B_anti (hmc_ge2 _ hc.pos) hle
  have hprodA_img : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((mc (g q) : ℚ) + 1) / ((mc (g q) : ℚ) - 1)) =
      ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) := by
    rw [Finset.prod_image]
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hsubA : (R.filter (fun q => g q ≠ 1)).image g ⊆ (OQ.map Prod.fst).toFinset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hqR h1)
  have hprodA_sub : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
      ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsubA (fun c hc => ?_) (fun c hc _ => ?_)
    · have h2 : (2 : ℚ) ≤ mc c := by exact_mod_cast le_trans (by omega) (hmc_ge c (List.mem_toFinset.mp (hsubA hc)))
      exact div_nonneg (by linarith) (by linarith)
    · have h2 : (2 : ℚ) ≤ mc c := by exact_mod_cast le_trans (by omega) (hmc_ge c (List.mem_toFinset.mp hc))
      rw [le_div_iff₀ (by linarith)]; linarith
  have hOQ_pos : ∀ c ∈ OQ.map Prod.fst, 2 ≤ mc c := fun c hc => le_trans (by omega) (hmc_ge c hc)
  have hprodA_list : ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
      ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) := by
    have h1 : ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
        ((OQ.map Prod.fst).map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod := by
      have : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ mc x) →
          ∏ c ∈ l.toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
            (l.map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.toFinset_cons, List.map_cons, List.prod_cons]
          have ha2 : (2 : ℚ) ≤ mc a := by exact_mod_cast hl a List.mem_cons_self
          have ha1 : (1 : ℚ) ≤ ((mc a : ℚ) + 1) / ((mc a : ℚ) - 1) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          by_cases h : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem h]
            have htn : (0 : ℚ) ≤ (t.map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod :=
              List.prod_nonneg fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                have : (2 : ℚ) ≤ mc x := by exact_mod_cast hl x (List.mem_cons_of_mem _ hx)
                exact div_nonneg (by linarith) (by linarith)
            calc _ ≤ (t.map _).prod := ht
              _ = 1 * (t.map _).prod := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right ha1 htn
          · rw [Finset.prod_insert h]
            exact mul_le_mul_of_nonneg_left ht (by linarith)
      exact this (OQ.map Prod.fst) hOQ_pos
    rw [list_div_prod mc (OQ.map Prod.fst) hOQ_pos, List.map_map, List.map_map] at h1
    exact h1
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) :=
    hprodA_le.trans (hprodA_img.le.trans (hprodA_sub.trans hprodA_list))
  have hledB : ¬ 625 ∣
      5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ r :=
    ledger_spec (b.hS ▸ hledB)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r := by
    have h1 : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    exact h1.trans (pow_le_pow_right₀ hBN1 hcardB)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    refine tail_bound _ _ M rfl (by omega)
      (fun q hq => by
        obtain ⟨k, hk⟩ := hpow q hq
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact mersenne_ge_nextMers (C.hP q (hRP q hqR)).1 (hQN q (hRQ q hqR)) hk)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hA0 : (0 : ℚ) ≤ ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) := by
    positivity
  have hB0 : (0 : ℚ) ≤ (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r := pow_nonneg (le_trans zero_le_one hBN1) r
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ)) *
        (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hprodA hprodB ?_ hA0) hprodC ?_ (mul_nonneg hA0 hB0)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hDenPos : 0 < (OQ.map (fun e => mc e.1 - 1)).prod :=
    List.prod_pos fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      have := hOQ_pos e.1 (List.mem_map.mpr ⟨e, he, rfl⟩); omega
  have hfin := final_ineq hN5 hM5 (b.hPi ▸ hPipos) hDenPos hchk
  rw [b.hS, b.hPi] at hfin
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (succProd X : ℚ) / (X.prod : ℚ) *
        ((((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ)) *
          (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) :=
    mul_le_mul_of_nonneg_left hQle hSq
  have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
  rw [hbal] at hchain
  linarith

-- Section 7. The search is sound.

private theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu c3 F OQ S Pi) :
    Win P X N N PN fu c3 F OQ S Pi (isort (genZ N c3 OQ S 4 1 (2 * PN) [])) := by
  have hbnd : ∀ v ∈ isort (genZ N c3 OQ S 4 1 (2 * PN) []), N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N c3 OQ S _ _ _ _ v ((mem_isort _ v).mp hv) with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1,
    hbnd, i.cl, sorted_isort _, le_rfl, by omega, i.oqlt⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr ((mem_isort _ p).mpr (cand_mem C i.base i.cl hp hpN hp2 hpX))
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right; omega

private theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ winN)
    (w : Win P X winN lowN PN fu c3 F OQ S Pi l) (hall : ∀ v ∈ l, deadFast fu c3 F v = true) :
    Inv P X (advN winN) (advP PN (advN winN)) (advFu fu (advN winN)) c3 (keepGe (advN winN) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oqs, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1,
    ?_, ?_, ?_, ?_, b.hc3⟩, fun p hp hpN => ?_, fun x hx hxN => ?_,
    fun e he => lt_of_lt_of_le (w.oqlt e he) w.hlow2⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; exact ⟨kp, hkp⟩
    · rw [cond_true]; exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * winN - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact live_of_mem C b hp (by omega) (hall p h)
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

private theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X winN lowN PN fu c3 F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, deadFast fu c3 F v = true) (hy : deadFast fu c3 F y = false) (hyP : y ∈ P) :
    Win P (y :: X) winN (y + 1) PN fu (c3 || Nat.beq ((y + 1) % 3) 0) F
      (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [deadFast_eq, (memB_iff y F).mpr hF, Bool.true_or, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hsr : (y :: r).Pairwise (· < ·) := (List.pairwise_append.mp w.srt).2.1
  rw [List.pairwise_cons] at hsr
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hlow_y : winN ≤ y := le_trans w.hlow hyN
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu, ?_⟩,
    fun p hp hpb => ?_, fun x hx => ?_, fun v hv hvX => ?_, fun v hv => ?_, fun p hp hpv => ?_,
    sorted_keepR _ _ _ r hsr.2, by omega, by omega, fun e he => ?_⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases (mem_snocO _ _ e).mp he with he | rfl
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false]
      exact sorted_snocO _ _ (sorted_keepO (y + 1) OQ b.oqs)
        (fun x hx => lt_of_lt_of_le (w.oqlt x ((mem_keepO _ OQ x).mp hx).1) hyN)
    · rw [cond_true]; exact sorted_keepO (y + 1) OQ b.oqs
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, (mem_snocO _ _ _).mpr (Or.inr rfl), rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, (mem_snocO _ _ e).mpr (Or.inl hk), hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · intro hc3' q hq hqX'
    have hqX : q ∉ X := fun h => hqX' (List.mem_cons_of_mem _ h)
    have hqy : q ≠ y := fun h => hqX' (h ▸ List.mem_cons_self)
    rw [Bool.or_eq_true] at hc3'
    rcases hc3' with hc3t | h3y
    · exact b.hc3 hc3t q hq hqX
    · have h3dy : 3 ∣ y + 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3y)
      have h3P : 3 ∈ P := C.s1 3 Nat.prime_three (by decide) (by decide) y hyP h3dy
      have h3y' : 3 < y := by
        have := two_mul_le Nat.prime_three (by decide) (C.hP y hyP).1 (C.hP y hyP).2 h3dy; omega
      have h3X : 3 ∈ X := by
        rcases w.cov 3 h3P (by omega) with h | h
        · exact h
        · rcases List.mem_append.mp h with h | h
          · exact live_of_mem C b h3P (by omega) (hpre 3 h)
          · rcases List.mem_cons.mp h with he | h
            · omega
            · have := hsr.1 3 h; omega
      refine ⟨fun hq3 => hqX (hq3 ▸ h3X), fun h3q =>
        hqy (C.s3 3 Nat.prime_three (by decide) (by decide) q hq y hyP h3q h3dy)⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (live_of_mem C b hp hpb (hpre p h)))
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
  · have hvr := ((mem_keepR _ _ _ r v).mp hv).1
    exact ⟨hsr.1 v hvr, (w.lb v (hrl v hvr)).2⟩
  · rcases w.cov p hp (by omega) with h | h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ (live_of_mem C b hp (by omega) (hpre p h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · have := hsr.1 p h; omega
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases (mem_snocO _ _ e).mp he with he | rfl
      · exact lt_of_lt_of_le (w.oqlt e ((mem_keepO _ OQ e).mp he).1) (by omega)
      · exact Nat.lt_succ_self y
    · rw [hcl, cond_true] at he
      exact lt_of_lt_of_le (w.oqlt e ((mem_keepO _ OQ e).mp he).1) (by omega)

private theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X winN lowN PN fu c3 F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, deadFast fu c3 F v = true) (hyP : y ∉ P) :
    Win P X winN (y + 1) PN fu (c3 || Nat.beq y 3) F OQ S Pi r := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hsr : (y :: r).Pairwise (· < ·) := (List.pairwise_append.mp w.srt).2.1
  rw [List.pairwise_cons] at hsr
  have hlow_y : winN ≤ y := le_trans w.hlow hyN
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oqs, b.op, b.fX, b.pn, b.pn1, b.pn2, b.hfu, ?_⟩,
    fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX,
    fun v hv => ⟨hsr.1 v hv, (w.lb v (hrl v hv)).2⟩, fun p hp hpv => ?_, hsr.2, by omega, by omega,
    fun e he => lt_of_lt_of_le (w.oqlt e he) (by omega)⟩
  · intro hc3' q hq hqX
    rw [Bool.or_eq_true] at hc3'
    rcases hc3' with hc3t | hy3
    · exact b.hc3 hc3t q hq hqX
    · have h3nP : 3 ∉ P := (Nat.eq_of_beq_eq_true hy3) ▸ hyP
      exact ⟨fun hq3 => h3nP (hq3 ▸ hq), fun h3q => h3nP (C.s1 3 Nat.prime_three (by decide) (by decide) q hq h3q)⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (live_of_mem C b hp hpb (hpre p h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hp hyP
        · exact Or.inr h
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · rcases List.mem_append.mp h with h | h
      · exact live_of_mem C b hp (by omega) (hpre p h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hp hyP
        · have := hsr.1 p h; omega

private theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu c3 F OQ, (Pi, N, S, PN, fu, c3, F, OQ) ∈ holes →
      ∀ X, Inv P X N PN fu c3 F OQ S Pi → False) :
    ∀ (f winN lowN PN fu : ℕ) (c3 chkUp : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ),
      1 ≤ winN → Win P X winN lowN PN fu c3 F OQ S Pi l →
      search holes f winN lowN PN fu c3 chkUp F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · rw [Bool.and_eq_true] at h; exact up_kill C w.base h.2
    · exact low_kill C w.base w.cl h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu c3 F l hnone)
        have hN' : 1 ≤ advN winN := by rw [advN_eq]; omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu c3 F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

private theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu c3 F OQ, (Pi, N, S, PN, fu, c3, F, OQ) ∈ holes →
      ∀ X, Inv P X N PN fu c3 F OQ S Pi → False)
    (f N PN fu : ℕ) (c3 chkUp : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N N PN fu c3 chkUp F OQ S Pi (isort (genZ N c3 OQ S 4 1 (2 * PN) [])) = true) :
    ∀ X, Inv P X N PN fu c3 F OQ S Pi → False :=
  fun X i => sound C holes hh f N N PN fu c3 chkUp F OQ S Pi _ X hN (win_of_inv C hN i) h

private theorem mem_P_of_dvd_Pi {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X : List ℕ} {N PN fu : ℕ} {c3 : Bool} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi p : ℕ}
    (i : Inv P X N PN fu c3 F OQ S Pi) (hp : p.Prime) (hd : p ∣ Pi) : p ∈ P := by
  rw [i.base.hPi] at hd
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have hxP := i.base.xP x hx
  have heq : p = x := (Nat.prime_dvd_prime_iff_eq hp (C.hP x hxP).1).mp hpx
  exact heq ▸ hxP

private theorem not_mem_P_of_not_dvd_Pi {P : Finset ℕ}
    {X : List ℕ} {N PN fu : ℕ} {c3 : Bool} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi p : ℕ}
    (i : Inv P X N PN fu c3 F OQ S Pi) (hpN : p < N) (hnd : ¬ p ∣ Pi) : p ∉ P := fun hpP =>
  hnd (i.base.hPi ▸ List.dvd_prod (i.cl p hpP hpN))

-- Section 8. Certified search eliminating all branches outside H1..H4 (21 chunks, 111164 total steps).

private def x0 : List ℕ := [13, 11, 7, 3, 79, 157, 313]
private def q0 : List (ℕ × ℕ) := [(11, 8), (13, 8)]
private def x1 : List ℕ := [11, 7, 3, 79, 157, 313]
private def q1 : List (ℕ × ℕ) := [(7, 4), (11, 8)]
private def x2 : List ℕ := [15583, 8191, 1663, 487, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q2 : List (ℕ × ℕ) := [(37, 32), (367, 256), (1663, 1024), (8191, 4096), (15583, 8192)]
private def x3 : List ℕ := [487, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q3 : List (ℕ × ℕ) := [(13, 8), (37, 32), (367, 256), (487, 256)]
private def x4 : List ℕ := [524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q4 : List (ℕ × ℕ) := [(13, 8), (37, 32), (733, 512), (1279, 1024), (8191, 4096), (131071, 65536), (499423, 262144), (524287, 262144)]
private def x5 : List ℕ := [131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q5 : List (ℕ × ℕ) := [(13, 8), (37, 32), (733, 512), (1279, 1024), (8191, 4096), (15607, 8192), (131071, 65536)]
private def x6 : List ℕ := [8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q6 : List (ℕ × ℕ) := [(13, 8), (37, 32), (733, 512), (1279, 1024), (1951, 1024), (8191, 4096)]
private def x7 : List ℕ := [8191, 5113, 2557, 1279, 733, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q7 : List (ℕ × ℕ) := [(13, 8), (37, 32), (61, 32), (733, 512), (5113, 4096), (8191, 4096)]
private def x8 : List ℕ := [733, 367, 61, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q8 : List (ℕ × ℕ) := [(13, 8), (37, 32), (61, 32), (733, 512)]
private def x9 : List ℕ := [127, 73, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q9 : List (ℕ × ℕ) := [(13, 8), (23, 16), (31, 16), (73, 64), (127, 64)]
private def x10 : List ℕ := [127, 103, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q10 : List (ℕ × ℕ) := [(23, 16), (31, 16), (37, 32), (103, 64), (127, 64)]
private def x11 : List ℕ := [229, 151, 127, 103, 61, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q11 : List (ℕ × ℕ) := [(61, 32), (103, 64), (127, 64), (151, 128), (229, 128)]
private def x12 : List ℕ := [823, 733, 487, 367, 151, 127, 103, 61, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q12 : List (ℕ × ℕ) := [(127, 64), (151, 128), (487, 256), (733, 512), (823, 512)]
private def x13 : List ℕ := [151, 127, 103, 61, 31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q13 : List (ℕ × ℕ) := [(23, 16), (61, 32), (103, 64), (127, 64), (151, 128)]
private def x14 : List ℕ := [31, 23, 19, 13, 7, 3, 79, 157, 313]
private def q14 : List (ℕ × ℕ) := [(13, 8), (19, 16), (23, 16), (31, 16)]
private def x15 : List ℕ := [524287, 131071, 9343, 8191, 5119, 751, 487, 103, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q15 : List (ℕ × ℕ) := [(103, 64), (487, 256), (751, 512), (5119, 4096), (8191, 4096), (9343, 8192), (131071, 65536), (524287, 262144)]
private def x16 : List ℕ := [16381, 15583, 8191, 6007, 751, 487, 103, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q16 : List (ℕ × ℕ) := [(73, 64), (103, 64), (6007, 4096), (15583, 8192), (16381, 8192)]
private def x17 : List ℕ := [8191, 6007, 751, 487, 103, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q17 : List (ℕ × ℕ) := [(73, 64), (103, 64), (487, 256), (6007, 4096), (8191, 4096)]
private def x18 : List ℕ := [751, 487, 103, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q18 : List (ℕ × ℕ) := [(73, 64), (103, 64), (487, 256), (751, 512)]
private def x19 : List ℕ := [103, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q19 : List (ℕ × ℕ) := [(47, 32), (61, 32), (73, 64), (103, 64)]
private def x20 : List ℕ := [751, 487, 127, 73, 61, 47, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q20 : List (ℕ × ℕ) := [(13, 8), (73, 64), (127, 64), (487, 256), (751, 512)]
private def x21 : List ℕ := [131071, 13183, 8191, 127, 103, 73, 61, 59, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q21 : List (ℕ × ℕ) := [(59, 32), (61, 32), (73, 64), (127, 64), (8191, 4096), (13183, 8192), (131071, 65536)]
private def x22 : List ℕ := [8191, 127, 103, 73, 61, 59, 37, 31, 19, 13, 7, 3, 79, 157, 313]
private def q22 : List (ℕ × ℕ) := [(59, 32), (61, 32), (73, 64), (103, 64), (127, 64), (8191, 4096)]
private def x23 : List ℕ := [13, 7, 3, 79, 157, 313]
private def q23 : List (ℕ × ℕ) := [(3, 2), (13, 8)]
private def x24 : List ℕ := [79, 157, 313]
private def q24 : List (ℕ × ℕ) := []

private theorem c2 : search []
    60 65537 65537 65536 3 true false [] q2 (succProd x2) x2.prod
    (isort (genZ 65537 true q2 (succProd x2) 4 1 (2 * 65536) [])) = true := by
  decide +kernel

private theorem c3 : search [(x2.prod, 65537, succProd x2, 65536, 3, true, [], q2)]
    78 1025 1025 1024 2 true false [] q3 (succProd x3) x3.prod
    (isort (genZ 1025 true q3 (succProd x3) 4 1 (2 * 1024) [])) = true := by
  decide +kernel

private theorem c4 : search []
    70 524289 524289 524288 3 true false [] q4 (succProd x4) x4.prod
    (isort (genZ 524289 true q4 (succProd x4) 4 1 (2 * 524288) [])) = true := by
  decide +kernel

private theorem c5 : search [(x4.prod, 524289, succProd x4, 524288, 3, true, [], q4)]
    68 131073 131073 131072 3 true false [] q5 (succProd x5) x5.prod
    (isort (genZ 131073 true q5 (succProd x5) 4 1 (2 * 131072) [])) = true := by
  decide +kernel

private theorem c6 : search [(x5.prod, 131073, succProd x5, 131072, 3, true, [], q5)]
    81 8193 8193 8192 2 true false [] q6 (succProd x6) x6.prod
    (isort (genZ 8193 true q6 (succProd x6) 4 1 (2 * 8192) [])) = true := by
  decide +kernel

private theorem c7 : search []
    55 262145 262145 262144 3 true false [] q7 (succProd x7) x7.prod
    (isort (genZ 262145 true q7 (succProd x7) 4 1 (2 * 262144) [])) = true := by
  decide +kernel

private theorem c8 : search [(x6.prod, 8193, succProd x6, 8192, 2, true, [], q6), (x7.prod, 262145, succProd x7, 262144, 3, true, [], q7)]
    81 1025 1025 1024 2 true false [] q8 (succProd x8) x8.prod
    (isort (genZ 1025 true q8 (succProd x8) 4 1 (2 * 1024) [])) = true := by
  decide +kernel

private theorem c11 : search []
    72 257 257 256 2 true false [313] q11 (succProd x11) x11.prod
    (isort (genZ 257 true q11 (succProd x11) 4 1 (2 * 256) [])) = true := by
  decide +kernel

private theorem c12 : search []
    63 2049 2049 2048 2 true false [] q12 (succProd x12) x12.prod
    (isort (genZ 2049 true q12 (succProd x12) 4 1 (2 * 2048) [])) = true := by
  decide +kernel

private theorem c13 : search [(x12.prod, 2049, succProd x12, 2048, 2, true, [], q12)]
    70 257 257 256 2 true false [313] q13 (succProd x13) x13.prod
    (isort (genZ 257 true q13 (succProd x13) 4 1 (2 * 256) [])) = true := by
  decide +kernel

private theorem c14 : search [(x3.prod, 1025, succProd x3, 1024, 2, true, [], q3), (x8.prod, 1025, succProd x8, 1024, 2, true, [], q8), (x9.prod, 129, succProd x9, 128, 2, true, [157, 313], q9), (x10.prod, 129, succProd x10, 128, 2, true, [157, 313], q10), (x11.prod, 257, succProd x11, 256, 2, true, [313], q11), (x13.prod, 257, succProd x13, 256, 2, true, [313], q13)]
    77 33 33 32 1 true false [79, 157, 313] q14 (succProd x14) x14.prod
    (isort (genZ 33 true q14 (succProd x14) 4 1 (2 * 32) [])) = true := by
  decide +kernel

private theorem c15 : search []
    67 524289 524289 524288 3 true false [] q15 (succProd x15) x15.prod
    (isort (genZ 524289 true q15 (succProd x15) 4 1 (2 * 524288) [])) = true := by
  decide +kernel

private theorem c16 : search []
    76 65537 65537 65536 3 true false [] q16 (succProd x16) x16.prod
    (isort (genZ 65537 true q16 (succProd x16) 4 1 (2 * 65536) [])) = true := by
  decide +kernel

private theorem c17 : search [(x16.prod, 65537, succProd x16, 65536, 3, true, [], q16)]
    62 8193 8193 8192 2 true false [] q17 (succProd x17) x17.prod
    (isort (genZ 8193 true q17 (succProd x17) 4 1 (2 * 8192) [])) = true := by
  decide +kernel

private theorem c18 : search [(x15.prod, 524289, succProd x15, 524288, 3, true, [], q15), (x17.prod, 8193, succProd x17, 8192, 2, true, [], q17)]
    70 4097 4097 4096 2 true false [] q18 (succProd x18) x18.prod
    (isort (genZ 4097 true q18 (succProd x18) 4 1 (2 * 4096) [])) = true := by
  decide +kernel

private theorem c19 : search []
    75 513 513 512 2 true false [] q19 (succProd x19) x19.prod
    (isort (genZ 513 true q19 (succProd x19) 4 1 (2 * 512) [])) = true := by
  decide +kernel

private theorem c20 : search []
    59 1025 1025 1024 2 true false [] q20 (succProd x20) x20.prod
    (isort (genZ 1025 true q20 (succProd x20) 4 1 (2 * 1024) [])) = true := by
  decide +kernel

private theorem c21 : search []
    65 131073 131073 131072 3 true false [] q21 (succProd x21) x21.prod
    (isort (genZ 131073 true q21 (succProd x21) 4 1 (2 * 131072) [])) = true := by
  decide +kernel

private theorem c22 : search [(x21.prod, 131073, succProd x21, 131072, 3, true, [], q21)]
    60 8193 8193 8192 2 true false [] q22 (succProd x22) x22.prod
    (isort (genZ 8193 true q22 (succProd x22) 4 1 (2 * 8192) [])) = true := by
  decide +kernel

private theorem c23 : search [(x14.prod, 33, succProd x14, 32, 1, true, [79, 157, 313], q14), (x18.prod, 4097, succProd x18, 4096, 2, true, [], q18), (x19.prod, 513, succProd x19, 512, 2, true, [], q19), (x20.prod, 1025, succProd x20, 1024, 2, true, [], q20), (x22.prod, 8193, succProd x22, 8192, 2, true, [], q22)]
    103 17 17 16 1 false false [79, 157, 313] q23 (succProd x23) x23.prod
    (isort (genZ 17 false q23 (succProd x23) 4 1 (2 * 16) [])) = true := by
  decide +kernel

private theorem c24 : search [(x0.prod, 17, succProd x0, 16, 1, true, [79, 157, 313], q0), (x1.prod, 17, succProd x1, 16, 1, true, [79, 157, 313], q1), (x23.prod, 17, succProd x23, 16, 1, false, [79, 157, 313], q23)]
    32 3 3 2 1 false true [79, 157, 313] q24 (succProd x24) x24.prod
    (isort (genZ 3 false q24 (succProd x24) 4 1 (2 * 2) [])) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (e1 : 3 ∈ P → 7 ∈ P → 11 ∈ P → False)
    (e2 : 3 ∈ P → 7 ∈ P → 11 ∉ P → 13 ∈ P → 19 ∈ P → 23 ∈ P → 31 ∈ P → 37 ∈ P → 61 ∉ P → 73 ∈ P → 127 ∈ P → False)
    (e3 : 3 ∈ P → 7 ∈ P → 11 ∉ P → 13 ∈ P → 19 ∈ P → 23 ∈ P → 31 ∈ P → 37 ∈ P → 61 ∉ P → 73 ∉ P → 103 ∈ P → 127 ∈ P → False) :
    ∀ X, Inv P X 3 2 1 false [79, 157, 313] [] (succProd [79, 157, 313]) ([79, 157, 313] : List ℕ).prod → False := by
  have d0 : ∀ X, Inv P X 17 16 1 true [79, 157, 313] q0 (succProd x0) x0.prod → False := fun X hi =>
    e1 (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
  have d1 : ∀ X, Inv P X 17 16 1 true [79, 157, 313] q1 (succProd x1) x1.prod → False := fun X hi =>
    e1 (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
  have d2 : ∀ X, Inv P X 65537 65536 3 true [] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c2
  have d3 : ∀ X, Inv P X 1025 1024 2 true [] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d2
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c3
  have d4 : ∀ X, Inv P X 524289 524288 3 true [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c4
  have d5 : ∀ X, Inv P X 131073 131072 3 true [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d4
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c5
  have d6 : ∀ X, Inv P X 8193 8192 2 true [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c6
  have d7 : ∀ X, Inv P X 262145 262144 3 true [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c7
  have d8 : ∀ X, Inv P X 1025 1024 2 true [] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d6
      · exact d7
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c8
  have d9 : ∀ X, Inv P X 129 128 2 true [157, 313] q9 (succProd x9) x9.prod → False := fun X hi =>
    e2 (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (not_mem_P_of_not_dvd_Pi hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (not_mem_P_of_not_dvd_Pi hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
  have d10 : ∀ X, Inv P X 129 128 2 true [157, 313] q10 (succProd x10) x10.prod → False := fun X hi =>
    e3 (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (not_mem_P_of_not_dvd_Pi hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide))
      (not_mem_P_of_not_dvd_Pi hi (by decide) (by decide))
      (not_mem_P_of_not_dvd_Pi hi (by decide) (by decide))
      (mem_P_of_dvd_Pi C hi (by decide) (by decide)) (mem_P_of_dvd_Pi C hi (by decide) (by decide))
  have d11 : ∀ X, Inv P X 257 256 2 true [313] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c11
  have d12 : ∀ X, Inv P X 2049 2048 2 true [] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c12
  have d13 : ∀ X, Inv P X 257 256 2 true [313] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d12
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c13
  have d14 : ∀ X, Inv P X 33 32 1 true [79, 157, 313] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d3
      · exact d8
      · exact d9
      · exact d10
      · exact d11
      · exact d13
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c14
  have d15 : ∀ X, Inv P X 524289 524288 3 true [] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c15
  have d16 : ∀ X, Inv P X 65537 65536 3 true [] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c16
  have d17 : ∀ X, Inv P X 8193 8192 2 true [] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d16
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c17
  have d18 : ∀ X, Inv P X 4097 4096 2 true [] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d15
      · exact d17
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c18
  have d19 : ∀ X, Inv P X 513 512 2 true [] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c19
  have d20 : ∀ X, Inv P X 1025 1024 2 true [] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c20
  have d21 : ∀ X, Inv P X 131073 131072 3 true [] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c21
  have d22 : ∀ X, Inv P X 8193 8192 2 true [] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d21
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c22
  have d23 : ∀ X, Inv P X 17 16 1 false [79, 157, 313] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d14
      · exact d18
      · exact d19
      · exact d20
      · exact d22
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c23
  have d24 : ∀ X, Inv P X 3 2 1 false [79, 157, 313] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu c3 F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d0
      · exact d1
      · exact d23
      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c24
  exact d24

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    3 ∣ n → 7 ∣ n → 11 ∣ n → False

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    3 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → 19 ∣ n → 23 ∣ n → 31 ∣ n → 37 ∣ n →
    ¬ 61 ∣ n → 73 ∣ n → 127 ∣ n → False

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    3 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → 19 ∣ n → 23 ∣ n → 31 ∣ n → 37 ∣ n →
    ¬ 61 ∣ n → ¬ 73 ∣ n → 103 ∣ n → 127 ∣ n → (¬ 367 ∣ n ∨ 733 ∣ n) → False

def H4 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    3 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → 19 ∣ n → 23 ∣ n → 31 ∣ n → 37 ∣ n →
    ¬ 61 ∣ n → ¬ 73 ∣ n → 103 ∣ n → 127 ∣ n → 367 ∣ n → ¬ 733 ∣ n → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4
  refine ⟨0, fun n hn hS he h4m h128 _ h5m _ _ _ _ => False.elim ?_⟩
  classical
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have h5n : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp, hr2, hsq⟩)
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h5pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  change (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no5 : 5 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP (prime_dvd_prime_pow (z := 5) (e := 4) (by norm_num)) E
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by decide)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have h79 := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
  have h5pow : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one h4m
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hl : 5 ^ 4 * 5 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      rw [mul_comm (5 ^ 4) 5]
      exact mul_dvd_mul (h5pow.trans (dvd_mul_right _ _)) hd
    rw [E, show 2 ^ (m + 1) * 5 ^ 4 * (∏ p ∈ P, p) = 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) by ring] at hl
    have hv : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by decide) hl
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hv with ht | hp
    · exact (by decide : ¬ 5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) ht)
    · obtain ⟨p, hmem, hdvd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by decide : Nat.Prime 5)) _).mp hp
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide) (hP p hmem).1).mp hdvd
      exact no5 (eq ▸ hmem)
  have C : Ctx P m :=
    { hP := hP
      hz := no5
      E := by simpa only [show 1 + 5 ^ 4 = 626 by norm_num, show 5 ^ 4 = 625 by norm_num] using E
      s1 := fun c hc hc2 hc5 => S1 c hc hc2 (hns hc5)
      s3 := fun c hc hc2 hc5 => S3 c hc hc2 (hns hc5)
      s6 := fun c hc hc2 hc5 => S6 c hc hc2 (hns hc5)
      hc313 := S8 313 (by norm_num) (by decide) (by decide) (by decide)
      led := hled
      hm := by dsimp [m]; omega }
  have dvd_of_P : ∀ {p : ℕ}, p ∈ P → p ∣ n := fun hpP =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1)
  have ndvd_of_nP : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 5 → p ∉ P → ¬ p ∣ n :=
    fun hp hp2 hp5 hnp hd => hnp (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩,
        fun hm => hp5 (Finset.mem_singleton.mp hm)⟩)
  have e1 : 3 ∈ P → 7 ∈ P → 11 ∈ P → False := fun p3 p7 p11 =>
    h1 n hn hS he h4m h128 h5m (dvd_of_P p3) (dvd_of_P p7) (dvd_of_P p11)
  have e2 : 3 ∈ P → 7 ∈ P → 11 ∉ P → 13 ∈ P → 19 ∈ P → 23 ∈ P → 31 ∈ P → 37 ∈ P → 61 ∉ P → 73 ∈ P → 127 ∈ P → False :=
    fun p3 p7 n11 p13 p19 p23 p31 p37 n61 p73 p127 =>
      h2 n hn hS he h4m h128 h5m (dvd_of_P p3) (dvd_of_P p7)
        (ndvd_of_nP (by decide) (by decide) (by decide) n11)
        (dvd_of_P p13) (dvd_of_P p19) (dvd_of_P p23) (dvd_of_P p31) (dvd_of_P p37)
        (ndvd_of_nP (by decide) (by decide) (by decide) n61)
        (dvd_of_P p73) (dvd_of_P p127)
  have e3 : 3 ∈ P → 7 ∈ P → 11 ∉ P → 13 ∈ P → 19 ∈ P → 23 ∈ P → 31 ∈ P → 37 ∈ P → 61 ∉ P → 73 ∉ P → 103 ∈ P → 127 ∈ P → False :=
    fun p3 p7 n11 p13 p19 p23 p31 p37 n61 n73 p103 p127 => by
      by_cases h367 : 367 ∣ n
      · by_cases h733 : 733 ∣ n
        · exact h3 n hn hS he h4m h128 h5m (dvd_of_P p3) (dvd_of_P p7)
            (ndvd_of_nP (by decide) (by decide) (by decide) n11)
            (dvd_of_P p13) (dvd_of_P p19) (dvd_of_P p23) (dvd_of_P p31) (dvd_of_P p37)
            (ndvd_of_nP (by decide) (by decide) (by decide) n61)
            (ndvd_of_nP (by decide) (by decide) (by decide) n73)
            (dvd_of_P p103) (dvd_of_P p127) (Or.inr h733)
        · exact h4 n hn hS he h4m h128 h5m (dvd_of_P p3) (dvd_of_P p7)
            (ndvd_of_nP (by decide) (by decide) (by decide) n11)
            (dvd_of_P p13) (dvd_of_P p19) (dvd_of_P p23) (dvd_of_P p31) (dvd_of_P p37)
            (ndvd_of_nP (by decide) (by decide) (by decide) n61)
            (ndvd_of_nP (by decide) (by decide) (by decide) n73)
            (dvd_of_P p103) (dvd_of_P p127) h367 h733
      · exact h3 n hn hS he h4m h128 h5m (dvd_of_P p3) (dvd_of_P p7)
          (ndvd_of_nP (by decide) (by decide) (by decide) n11)
          (dvd_of_P p13) (dvd_of_P p19) (dvd_of_P p23) (dvd_of_P p31) (dvd_of_P p37)
          (ndvd_of_nP (by decide) (by decide) (by decide) n61)
          (ndvd_of_nP (by decide) (by decide) (by decide) n73)
          (dvd_of_P p103) (dvd_of_P p127) (Or.inl h367)
  have hop0 : opens [79, 157, 313] = [] := by decide
  refine root_false C e1 e2 e3 [79, 157, 313] ⟨⟨fun x hx => ?_, by decide, rfl, rfl,
    fun e he => absurd he List.not_mem_nil, by simp, fun c hc => by rw [hop0] at hc; exact absurd hc List.not_mem_nil,
    fun x hx => hx, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    fun h => absurd h (by simp)⟩, fun p hp hp3 => ?_, fun x hx _ => hx,
    fun e he => absurd he List.not_mem_nil⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2
