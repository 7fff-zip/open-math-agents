import OMAStatements.S_oeis_a397757
import Mathlib

/-!
Proof that for all `n > 6`, the maximum size `a n` of a snake polyomino in the `6 × n` grid
satisfies `a n = 2 + 15 * n / 4 + (n % 4) / 4` over `ℚ`, equivalently `a n = (15 * n + 11) / 4`.
-/

namespace OeisA397757Proof

open OMA.S_oeis_a397757 Finset SimpleGraph

/-! ### Automaton states, transitions, and potential BST -/

private structure St where
  (m0 m1 m2 m3 m4 m5 : Bool)
  (d0 d1 d2 d3 d4 d5 : Nat)
  (c0 c1 c2 c3 c4 c5 : Nat)
  (st en : Bool)
  deriving DecidableEq

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def stMask (s : St) : Fin 6 → Bool
  | 0 => s.m0 | 1 => s.m1 | 2 => s.m2 | 3 => s.m3 | 4 => s.m4 | 5 => s.m5

private def stDeg (s : St) : Fin 6 → Nat
  | 0 => s.d0 | 1 => s.d1 | 2 => s.d2 | 3 => s.d3 | 4 => s.d4 | 5 => s.d5

private def stComp (s : St) : Fin 6 → Nat
  | 0 => s.c0 | 1 => s.c1 | 2 => s.c2 | 3 => s.c3 | 4 => s.c4 | 5 => s.c5

private def stKey (s : St) : Nat :=
  let mval := b2n s.m0 + 2 * (b2n s.m1 + 2 * (b2n s.m2 + 2 * (b2n s.m3 + 2 * (b2n s.m4 + 2 * b2n s.m5))))
  let k1 := (((((mval * 3 + s.d0) * 3 + s.d1) * 3 + s.d2) * 3 + s.d3) * 3 + s.d4) * 3 + s.d5
  let k2 := (((((k1 * 4 + s.c0) * 4 + s.c1) * 4 + s.c2) * 4 + s.c3) * 4 + s.c4) * 4 + s.c5
  (k2 * 2 + b2n s.st) * 2 + b2n s.en

private def initSt : St :=
  ⟨false,false,false,false,false,false,0,0,0,0,0,0,0,0,0,0,0,0,false,false⟩

private def endSt : St :=
  ⟨false,false,false,false,false,false,0,0,0,0,0,0,0,0,0,0,0,0,true,true⟩

private def maxC (s : St) : Nat :=
  max s.c0 (max s.c1 (max s.c2 (max s.c3 (max s.c4 s.c5))))

private def isValidEnd (s : St) : Bool :=
  s.en || maxC s ≤ 1

private def isCanonComp (s : St) : Bool :=
  let mc := maxC s
  mc ≤ 3 &&
  (s.c0 == 0) == !s.m0 && (s.c1 == 0) == !s.m1 && (s.c2 == 0) == !s.m2 &&
  (s.c3 == 0) == !s.m3 && (s.c4 == 0) == !s.m4 && (s.c5 == 0) == !s.m5 &&
  (mc < 1 || s.c0 == 1 || s.c1 == 1 || s.c2 == 1 || s.c3 == 1 || s.c4 == 1 || s.c5 == 1) &&
  (mc < 2 || s.c0 == 2 || s.c1 == 2 || s.c2 == 2 || s.c3 == 2 || s.c4 == 2 || s.c5 == 2) &&
  (mc < 3 || s.c0 == 3 || s.c1 == 3 || s.c2 == 3 || s.c3 == 3 || s.c4 == 3 || s.c5 == 3)

private inductive StBST where
  | leaf (k : Nat) (s : St) (p : Int)
  | node (mkey : Nat) (l r : StBST)

private def bstLookup (t : StBST) (k : Nat) (s : St) : Option Int :=
  match t with
  | .leaf tk ts p => if k == tk && s == ts then some p else none
  | .node mkey l r => if k < mkey then bstLookup l k s else bstLookup r k s

private def bstAll (t : StBST) (f : St → Int → Bool) : Bool :=
  match t with
  | .leaf _ ts p => f ts p
  | .node _ l r => bstAll l f && bstAll r f

private lemma bstLookup_sound (t : StBST) (f : St → Int → Bool) (hall : bstAll t f = true)
    (k : Nat) (s : St) (p : Int) (hl : bstLookup t k s = some p) : f s p = true := by
  induction t with
  | leaf tk ts tp =>
      simp only [bstLookup] at hl
      split_ifs at hl with h
      · rcases Bool.and_eq_true_iff.mp h with ⟨_, hs⟩
        have hss : s = ts := beq_iff_eq.mp hs
        have hpp : tp = p := Option.some.inj hl
        subst hss; subst hpp
        exact hall
  | node mkey l r ihl ihr =>
      simp only [bstAll, Bool.and_eq_true] at hall
      simp only [bstLookup] at hl
      split_ifs at hl
      · exact ihl hall.1 hl
      · exact ihr hall.2 hl

private def stLookup (t : StBST) (s : St) : Option Int :=
  bstLookup t (stKey s) s

private structure UF where
  (o1 o2 o3 l0 l1 l2 l3 l4 l5 : Nat)

private def ufGet (u : UF) : Nat → Nat
  | 1 => u.o1 | 2 => u.o2 | 3 => u.o3
  | 4 => u.l0 | 5 => u.l1 | 6 => u.l2 | 7 => u.l3 | 8 => u.l4 | _ => u.l5

private def ufRep (u : UF) (a b : Nat) : UF :=
  ⟨if u.o1 == b then a else u.o1, if u.o2 == b then a else u.o2, if u.o3 == b then a else u.o3,
   if u.l0 == b then a else u.l0, if u.l1 == b then a else u.l1, if u.l2 == b then a else u.l2,
   if u.l3 == b then a else u.l3, if u.l4 == b then a else u.l4, if u.l5 == b then a else u.l5⟩

private def ufEdge (cond : Bool) (i j : Nat) (ou : Option UF) : Option UF :=
  if !cond then ou else
  match ou with
  | none => none
  | some u =>
    let a := ufGet u i
    let b := ufGet u j
    if a == b then none else some (ufRep u a b)

private def mkCol (nm : Nat) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (nm % 2 == 1, (nm / 2) % 2 == 1, (nm / 4) % 2 == 1, (nm / 8) % 2 == 1, (nm / 16) % 2 == 1, (nm / 32) % 2 == 1)

private def stepLab (acc : List (Bool × Nat × Nat)) (b : Bool) (l : Nat) (nxt : Nat) : Nat × Nat :=
  if !b then (0, nxt)
  else match acc.find? (fun p => p.1 && p.2.1 == l) with
  | some p => (p.2.2, nxt)
  | none => (nxt, nxt + 1)

private def stepFull (s : St) (nm : Nat) : Option St :=
  if s.en then
    if nm == 0 then some endSt else none
  else if nm == 0 then
    if !s.st then some s
    else if maxC s ≤ 1 then some endSt
    else none
  else if s.st && !(s.m0 || s.m1 || s.m2 || s.m3 || s.m4 || s.m5) then none
  else
    let (n0, n1, n2, n3, n4, n5) := mkCol nm
    if (s.m0 && s.d0 + b2n n0 > 2) || (s.m1 && s.d1 + b2n n1 > 2) ||
       (s.m2 && s.d2 + b2n n2 > 2) || (s.m3 && s.d3 + b2n n3 > 2) ||
       (s.m4 && s.d4 + b2n n4 > 2) || (s.m5 && s.d5 + b2n n5 > 2) then none
    else
      let nd0 := if n0 then b2n s.m0 + b2n n1 else 0
      let nd1 := if n1 then b2n s.m1 + b2n n0 + b2n n2 else 0
      let nd2 := if n2 then b2n s.m2 + b2n n1 + b2n n3 else 0
      let nd3 := if n3 then b2n s.m3 + b2n n2 + b2n n4 else 0
      let nd4 := if n4 then b2n s.m4 + b2n n3 + b2n n5 else 0
      let nd5 := if n5 then b2n s.m5 + b2n n4 else 0
      if nd0 > 2 || nd1 > 2 || nd2 > 2 || nd3 > 2 || nd4 > 2 || nd5 > 2 then none
      else
        let uf0 : Option UF := some ⟨1, 2, 3, 4, 5, 6, 7, 8, 9⟩
        let uf1 := uf0 |> ufEdge (s.m0 && n0) s.c0 4 |> ufEdge (s.m1 && n1) s.c1 5
                       |> ufEdge (s.m2 && n2) s.c2 6 |> ufEdge (s.m3 && n3) s.c3 7
                       |> ufEdge (s.m4 && n4) s.c4 8 |> ufEdge (s.m5 && n5) s.c5 9
                       |> ufEdge (n0 && n1) 4 5 |> ufEdge (n1 && n2) 5 6
                       |> ufEdge (n2 && n3) 6 7 |> ufEdge (n3 && n4) 7 8
                       |> ufEdge (n4 && n5) 8 9
        match uf1 with
        | none => none
        | some u =>
          let mc := maxC s
          let hasNew (x : Nat) : Bool :=
            (n0 && u.l0 == x) || (n1 && u.l1 == x) || (n2 && u.l2 == x) ||
            (n3 && u.l3 == x) || (n4 && u.l4 == x) || (n5 && u.l5 == x)
          if (mc ≥ 1 && !hasNew u.o1) || (mc ≥ 2 && !hasNew u.o2) || (mc ≥ 3 && !hasNew u.o3) then none
          else
            let p0 := stepLab [] n0 u.l0 1
            let a0 := [(n0, u.l0, p0.1)]
            let p1 := stepLab a0 n1 u.l1 p0.2
            let a1 := a0 ++ [(n1, u.l1, p1.1)]
            let p2 := stepLab a1 n2 u.l2 p1.2
            let a2 := a1 ++ [(n2, u.l2, p2.1)]
            let p3 := stepLab a2 n3 u.l3 p2.2
            let a3 := a2 ++ [(n3, u.l3, p3.1)]
            let p4 := stepLab a3 n4 u.l4 p3.2
            let a4 := a3 ++ [(n4, u.l4, p4.1)]
            let p5 := stepLab a4 n5 u.l5 p4.2
            some ⟨n0,n1,n2,n3,n4,n5,nd0,nd1,nd2,nd3,nd4,nd5,p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,true,false⟩

private def popCol (nm : Nat) : Int :=
  let (n0, n1, n2, n3, n4, n5) := mkCol nm
  ↑(b2n n0 + b2n n1 + b2n n2 + b2n n3 + b2n n4 + b2n n5)

private def cols64 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

private def checkRow (full : StBST) (s : St) (p : Int) : Bool :=
  isCanonComp s && (!isValidEnd s || decide (p ≤ 11)) &&
  (cols64.all fun nm =>
    match stepFull s nm with
    | none => true
    | some ns =>
      match stLookup full ns with
      | none => false
      | some np => decide (p + 4 * popCol nm - 15 ≤ np))

private def bstChunk0 : StBST := (.node 107499650 (.node 60166658 (.node 41145346 (.node 15929346 (.node 3 (.leaf 0 ⟨false,false,false,false,false,false,0,0,0,0,0,0,0,0,0,0,0,0,false,false⟩ (0)) (.node 11948034 (.leaf 3 ⟨false,false,false,false,false,false,0,0,0,0,0,0,0,0,0,0,0,0,true,true⟩ (-4)) (.leaf 11948034 ⟨true,false,false,false,false,false,0,0,0,0,0,0,1,0,0,0,0,0,true,false⟩ (-11)))) (.node 23888898 (.leaf 15929346 ⟨true,false,false,false,false,false,1,0,0,0,0,0,1,0,0,0,0,0,true,false⟩ (-2)) (.node 25216002 (.leaf 23888898 ⟨false,true,false,false,false,false,0,0,0,0,0,0,0,1,0,0,0,0,true,false⟩ (-11)) (.leaf 25216002 ⟨false,true,false,false,false,false,0,1,0,0,0,0,0,1,0,0,0,0,true,false⟩ (0))))) (.node 47776002 (.node 42472450 (.leaf 41145346 ⟨true,true,false,false,false,false,1,1,0,0,0,0,1,1,0,0,0,0,true,false⟩ (-7)) (.node 45126658 (.leaf 42472450 ⟨true,true,false,false,false,false,1,2,0,0,0,0,1,1,0,0,0,0,true,false⟩ (1)) (.leaf 45126658 ⟨true,true,false,false,false,false,2,1,0,0,0,0,1,1,0,0,0,0,true,false⟩ (1)))) (.node 48218370 (.leaf 47776002 ⟨false,false,true,false,false,false,0,0,0,0,0,0,0,0,1,0,0,0,true,false⟩ (-11)) (.node 59724290 (.leaf 48218370 ⟨false,false,true,false,false,false,0,0,1,0,0,0,0,0,1,0,0,0,true,false⟩ (-4)) (.leaf 59724290 ⟨true,false,true,false,false,false,0,0,0,0,0,0,1,0,2,0,0,0,true,false⟩ (-7)))))) (.node 74761474 (.node 64147970 (.node 63705602 (.leaf 60166658 ⟨true,false,true,false,false,false,0,0,1,0,0,0,1,0,2,0,0,0,true,false⟩ (-3)) (.node 64147714 (.leaf 63705602 ⟨true,false,true,false,false,false,1,0,0,0,0,0,1,0,2,0,0,0,true,false⟩ (2)) (.leaf 64147714 ⟨true,false,true,false,false,false,1,0,1,0,0,0,1,0,1,0,0,0,true,false⟩ (0)))) (.node 73434370 (.leaf 64147970 ⟨true,false,true,false,false,false,1,0,1,0,0,0,1,0,2,0,0,0,true,false⟩ (0)) (.node 73876738 (.leaf 73434370 ⟨false,true,true,false,false,false,0,1,1,0,0,0,0,1,1,0,0,0,true,false⟩ (-7)) (.leaf 73876738 ⟨false,true,true,false,false,false,0,1,2,0,0,0,0,1,1,0,0,0,true,false⟩ (0))))) (.node 94672130 (.node 90690818 (.leaf 74761474 ⟨false,true,true,false,false,false,0,2,1,0,0,0,0,1,1,0,0,0,true,false⟩ (4)) (.node 91133186 (.leaf 90690818 ⟨true,true,true,false,false,false,1,2,1,0,0,0,1,1,1,0,0,0,true,false⟩ (-3)) (.leaf 91133186 ⟨true,true,true,false,false,false,1,2,2,0,0,0,1,1,1,0,0,0,true,false⟩ (0)))) (.node 95551554 (.node 95114498 (.leaf 94672130 ⟨true,true,true,false,false,false,2,2,1,0,0,0,1,1,1,0,0,0,true,false⟩ (4)) (.leaf 95114498 ⟨true,true,true,false,false,false,2,2,2,0,0,0,1,1,1,0,0,0,true,false⟩ (4))) (.node 95699010 (.leaf 95551554 ⟨false,false,false,true,false,false,0,0,0,0,0,0,0,0,0,1,0,0,true,false⟩ (-11)) (.leaf 95699010 ⟨false,false,false,true,false,false,0,0,0,1,0,0,0,0,0,1,0,0,true,false⟩ (-4))))))) (.node 138171458 (.node 119587970 (.node 111628354 (.node 107647106 (.leaf 107499650 ⟨true,false,false,true,false,false,0,0,0,0,0,0,1,0,0,2,0,0,true,false⟩ (-7)) (.node 111480962 (.leaf 107647106 ⟨true,false,false,true,false,false,0,0,0,1,0,0,1,0,0,2,0,0,true,false⟩ (-3)) (.leaf 111480962 ⟨true,false,false,true,false,false,1,0,0,0,0,0,1,0,0,2,0,0,true,false⟩ (-2)))) (.node 111628418 (.leaf 111628354 ⟨true,false,false,true,false,false,1,0,0,1,0,0,1,0,0,1,0,0,true,false⟩ (-4)) (.node 119440514 (.leaf 111628418 ⟨true,false,false,true,false,false,1,0,0,1,0,0,1,0,0,2,0,0,true,false⟩ (1)) (.leaf 119440514 ⟨false,true,false,true,false,false,0,0,0,0,0,0,0,1,0,2,0,0,true,false⟩ (-7))))) (.node 120915074 (.node 120767618 (.leaf 119587970 ⟨false,true,false,true,false,false,0,0,0,1,0,0,0,1,0,2,0,0,true,false⟩ (-3)) (.node 120915010 (.leaf 120767618 ⟨false,true,false,true,false,false,0,1,0,0,0,0,0,1,0,2,0,0,true,false⟩ (-4)) (.leaf 120915010 ⟨false,true,false,true,false,false,0,1,0,1,0,0,0,1,0,1,0,0,true,false⟩ (0)))) (.node 136844418 (.node 136696962 (.leaf 120915074 ⟨false,true,false,true,false,false,0,1,0,1,0,0,0,1,0,2,0,0,true,false⟩ (1)) (.leaf 136696962 ⟨true,true,false,true,false,false,1,1,0,0,0,0,1,1,0,2,0,0,true,false⟩ (-3))) (.node 138024066 (.leaf 136844418 ⟨true,true,false,true,false,false,1,1,0,1,0,0,1,1,0,2,0,0,true,false⟩ (1)) (.leaf 138024066 ⟨true,true,false,true,false,false,1,2,0,0,0,0,1,1,0,2,0,0,true,false⟩ (-2)))))) (.node 144064834 (.node 140825666 (.node 138171522 (.leaf 138171458 ⟨true,true,false,true,false,false,1,2,0,1,0,0,1,1,0,1,0,0,true,false⟩ (0)) (.node 140678274 (.leaf 138171522 ⟨true,true,false,true,false,false,1,2,0,1,0,0,1,1,0,2,0,0,true,false⟩ (4)) (.leaf 140678274 ⟨true,true,false,true,false,false,2,1,0,0,0,0,1,1,0,2,0,0,true,false⟩ (-1)))) (.node 140825730 (.leaf 140825666 ⟨true,true,false,true,false,false,2,1,0,1,0,0,1,1,0,1,0,0,true,false⟩ (0)) (.node 143917378 (.leaf 140825730 ⟨true,true,false,true,false,false,2,1,0,1,0,0,1,1,0,2,0,0,true,false⟩ (3)) (.leaf 143917378 ⟨false,false,true,true,false,false,0,0,1,1,0,0,0,0,1,1,0,0,true,false⟩ (-7))))) (.node 156013186 (.node 144359746 (.leaf 144064834 ⟨false,false,true,true,false,false,0,0,1,2,0,0,0,0,1,1,0,0,true,false⟩ (0)) (.node 155865730 (.leaf 144359746 ⟨false,false,true,true,false,false,0,0,2,1,0,0,0,0,1,1,0,0,true,false⟩ (0)) (.leaf 155865730 ⟨true,false,true,true,false,false,0,0,1,1,0,0,1,0,2,2,0,0,true,false⟩ (-3)))) (.node 159847042 (.node 156308098 (.leaf 156013186 ⟨true,false,true,true,false,false,0,0,1,2,0,0,1,0,2,2,0,0,true,false⟩ (1)) (.leaf 156308098 ⟨true,false,true,true,false,false,0,0,2,1,0,0,1,0,2,2,0,0,true,false⟩ (1))) (.node 159994178 (.leaf 159847042 ⟨true,false,true,true,false,false,1,0,1,1,0,0,1,0,2,2,0,0,true,false⟩ (-1)) (.leaf 159994178 ⟨true,false,true,true,false,false,1,0,1,2,0,0,1,0,1,1,0,0,true,false⟩ (0))))))))
private def bstChunk1 : StBST := (.node 233575458 (.node 191152146 (.node 171050306 (.node 169575746 (.node 160289090 (.leaf 159994498 ⟨true,false,true,true,false,false,1,0,1,2,0,0,1,0,2,2,0,0,true,false⟩ (5)) (.node 160289410 (.leaf 160289090 ⟨true,false,true,true,false,false,1,0,2,1,0,0,1,0,1,1,0,0,true,false⟩ (-3)) (.leaf 160289410 ⟨true,false,true,true,false,false,1,0,2,1,0,0,1,0,2,2,0,0,true,false⟩ (4)))) (.node 169723202 (.leaf 169575746 ⟨false,true,true,true,false,false,0,1,2,1,0,0,0,1,1,1,0,0,true,false⟩ (-3)) (.node 170902850 (.leaf 169723202 ⟨false,true,true,true,false,false,0,1,2,2,0,0,0,1,1,1,0,0,true,false⟩ (1)) (.leaf 170902850 ⟨false,true,true,true,false,false,0,2,2,1,0,0,0,1,1,1,0,0,true,false⟩ (0))))) (.node 190813506 (.node 186832194 (.leaf 171050306 ⟨false,true,true,true,false,false,0,2,2,2,0,0,0,1,1,1,0,0,true,false⟩ (5)) (.node 186979650 (.leaf 186832194 ⟨true,true,true,true,false,false,1,2,2,1,0,0,1,1,1,1,0,0,true,false⟩ (1)) (.leaf 186979650 ⟨true,true,true,true,false,false,1,2,2,2,0,0,1,1,1,1,0,0,true,false⟩ (5)))) (.node 190960962 (.leaf 190813506 ⟨true,true,true,true,false,false,2,2,2,1,0,0,1,1,1,1,0,0,true,false⟩ (3)) (.node 191102994 (.leaf 190960962 ⟨true,true,true,true,false,false,2,2,2,2,0,0,1,1,1,1,0,0,true,false⟩ (7)) (.leaf 191102994 ⟨false,false,false,false,true,false,0,0,0,0,0,0,0,0,0,0,1,0,true,false⟩ (-11)))))) (.node 214991906 (.node 207032354 (.node 203051042 (.leaf 191152146 ⟨false,false,false,false,true,false,0,0,0,0,1,0,0,0,0,0,1,0,true,false⟩ (0)) (.node 203100194 (.leaf 203051042 ⟨true,false,false,false,true,false,0,0,0,0,0,0,1,0,0,0,2,0,true,false⟩ (-7)) (.leaf 203100194 ⟨true,false,false,false,true,false,0,0,0,0,1,0,1,0,0,0,2,0,true,false⟩ (-4)))) (.node 207081490 (.leaf 207032354 ⟨true,false,false,false,true,false,1,0,0,0,0,0,1,0,0,0,2,0,true,false⟩ (-2)) (.node 207081506 (.leaf 207081490 ⟨true,false,false,false,true,false,1,0,0,0,1,0,1,0,0,0,1,0,true,false⟩ (-2)) (.leaf 207081506 ⟨true,false,false,false,true,false,1,0,0,0,1,0,1,0,0,0,2,0,true,false⟩ (2))))) (.node 216368146 (.node 215041058 (.leaf 214991906 ⟨false,true,false,false,true,false,0,0,0,0,0,0,0,1,0,0,2,0,true,false⟩ (-7)) (.node 216319010 (.leaf 215041058 ⟨false,true,false,false,true,false,0,0,0,0,1,0,0,1,0,0,2,0,true,false⟩ (-5)) (.leaf 216319010 ⟨false,true,false,false,true,false,0,1,0,0,0,0,0,1,0,0,2,0,true,false⟩ (-5)))) (.node 232248354 (.node 216368162 (.leaf 216368146 ⟨false,true,false,false,true,false,0,1,0,0,1,0,0,1,0,0,1,0,true,false⟩ (-4)) (.leaf 216368162 ⟨false,true,false,false,true,false,0,1,0,0,1,0,0,1,0,0,2,0,true,false⟩ (0))) (.node 232297506 (.leaf 232248354 ⟨true,true,false,false,true,false,1,1,0,0,0,0,1,1,0,0,2,0,true,false⟩ (-3)) (.leaf 232297506 ⟨true,true,false,false,true,false,1,1,0,0,1,0,1,1,0,0,2,0,true,false⟩ (-2))))))) (.node 251269682 (.node 238879010 (.node 236229666 (.node 233624594 (.leaf 233575458 ⟨true,true,false,false,true,false,1,2,0,0,0,0,1,1,0,0,2,0,true,false⟩ (-2)) (.node 233624610 (.leaf 233624594 ⟨true,true,false,false,true,false,1,2,0,0,1,0,1,1,0,0,1,0,true,false⟩ (-2)) (.leaf 233624610 ⟨true,true,false,false,true,false,1,2,0,0,1,0,1,1,0,0,2,0,true,false⟩ (4)))) (.node 236278802 (.leaf 236229666 ⟨true,true,false,false,true,false,2,1,0,0,0,0,1,1,0,0,2,0,true,false⟩ (-1)) (.node 236278818 (.leaf 236278802 ⟨true,true,false,false,true,false,2,1,0,0,1,0,1,1,0,0,1,0,true,false⟩ (-1)) (.leaf 236278818 ⟨true,true,false,false,true,false,2,1,0,0,1,0,1,1,0,0,2,0,true,false⟩ (4))))) (.node 239370514 (.node 238928162 (.leaf 238879010 ⟨false,false,true,false,true,false,0,0,0,0,0,0,0,0,1,0,2,0,true,false⟩ (-7)) (.node 239321378 (.leaf 238928162 ⟨false,false,true,false,true,false,0,0,0,0,1,0,0,0,1,0,2,0,true,false⟩ (-4)) (.leaf 239321378 ⟨false,false,true,false,true,false,0,0,1,0,0,0,0,0,1,0,2,0,true,false⟩ (-3)))) (.node 250827314 (.node 239370530 (.leaf 239370514 ⟨false,false,true,false,true,false,0,0,1,0,1,0,0,0,1,0,1,0,true,false⟩ (0)) (.leaf 239370530 ⟨false,false,true,false,true,false,0,0,1,0,1,0,0,0,1,0,2,0,true,false⟩ (1))) (.node 250876466 (.leaf 250827314 ⟨true,false,true,false,true,false,0,0,0,0,0,0,1,0,2,0,3,0,true,false⟩ (-3)) (.leaf 250876466 ⟨true,false,true,false,true,false,0,0,0,0,1,0,1,0,2,0,3,0,true,false⟩ (-2)))))) (.node 255250722 (.node 254808626 (.node 251318818 (.leaf 251269682 ⟨true,false,true,false,true,false,0,0,1,0,0,0,1,0,2,0,3,0,true,false⟩ (1)) (.node 251318834 (.leaf 251318818 ⟨true,false,true,false,true,false,0,0,1,0,1,0,1,0,2,0,2,0,true,false⟩ (0)) (.leaf 251318834 ⟨true,false,true,false,true,false,0,0,1,0,1,0,1,0,2,0,3,0,true,false⟩ (5)))) (.node 254857746 (.leaf 254808626 ⟨true,false,true,false,true,false,1,0,0,0,0,0,1,0,2,0,3,0,true,false⟩ (-1)) (.node 254857778 (.leaf 254857746 ⟨true,false,true,false,true,false,1,0,0,0,1,0,1,0,2,0,1,0,true,false⟩ (-1)) (.leaf 254857778 ⟨true,false,true,false,true,false,1,0,0,0,1,0,1,0,2,0,3,0,true,false⟩ (3))))) (.node 255300114 (.node 255250994 (.leaf 255250722 ⟨true,false,true,false,true,false,1,0,1,0,0,0,1,0,1,0,2,0,true,false⟩ (-3)) (.node 255299874 (.leaf 255250994 ⟨true,false,true,false,true,false,1,0,1,0,0,0,1,0,2,0,3,0,true,false⟩ (3)) (.leaf 255299874 ⟨true,false,true,false,true,false,1,0,1,0,1,0,1,0,1,0,2,0,true,false⟩ (4)))) (.node 255300146 (.node 255300130 (.leaf 255300114 ⟨true,false,true,false,true,false,1,0,1,0,1,0,1,0,2,0,1,0,true,false⟩ (1)) (.leaf 255300130 ⟨true,false,true,false,true,false,1,0,1,0,1,0,1,0,2,0,2,0,true,false⟩ (4))) (.node 264537378 (.leaf 255300146 ⟨true,false,true,false,true,false,1,0,1,0,1,0,1,0,2,0,3,0,true,false⟩ (7)) (.leaf 264537378 ⟨false,true,true,false,true,false,0,1,1,0,0,0,0,1,1,0,2,0,true,false⟩ (-3))))))))
private def bstChunk2 : StBST := (.node 302829650 (.node 285775138 (.node 265913634 (.node 265028898 (.node 264979746 (.leaf 264586530 ⟨false,true,true,false,true,false,0,1,1,0,1,0,0,1,1,0,2,0,true,false⟩ (-1)) (.node 265028882 (.leaf 264979746 ⟨false,true,true,false,true,false,0,1,2,0,0,0,0,1,1,0,2,0,true,false⟩ (-3)) (.leaf 265028882 ⟨false,true,true,false,true,false,0,1,2,0,1,0,0,1,1,0,1,0,true,false⟩ (-3)))) (.node 265864482 (.leaf 265028898 ⟨false,true,true,false,true,false,0,1,2,0,1,0,0,1,1,0,2,0,true,false⟩ (4)) (.node 265913618 (.leaf 265864482 ⟨false,true,true,false,true,false,0,2,1,0,0,0,0,1,1,0,2,0,true,false⟩ (-1)) (.leaf 265913618 ⟨false,true,true,false,true,false,0,2,1,0,1,0,0,1,1,0,1,0,true,false⟩ (0))))) (.node 282236194 (.node 281793826 (.leaf 265913634 ⟨false,true,true,false,true,false,0,2,1,0,1,0,0,1,1,0,2,0,true,false⟩ (4)) (.node 281842978 (.leaf 281793826 ⟨true,true,true,false,true,false,1,2,1,0,0,0,1,1,1,0,2,0,true,false⟩ (1)) (.leaf 281842978 ⟨true,true,true,false,true,false,1,2,1,0,1,0,1,1,1,0,2,0,true,false⟩ (2)))) (.node 282285330 (.leaf 282236194 ⟨true,true,true,false,true,false,1,2,2,0,0,0,1,1,1,0,2,0,true,false⟩ (1)) (.node 282285346 (.leaf 282285330 ⟨true,true,true,false,true,false,1,2,2,0,1,0,1,1,1,0,1,0,true,false⟩ (1)) (.leaf 282285346 ⟨true,true,true,false,true,false,1,2,2,0,1,0,1,1,1,0,2,0,true,false⟩ (4)))))) (.node 286851154 (.node 286217506 (.node 285824274 (.leaf 285775138 ⟨true,true,true,false,true,false,2,2,1,0,0,0,1,1,1,0,2,0,true,false⟩ (3)) (.node 285824290 (.leaf 285824274 ⟨true,true,true,false,true,false,2,2,1,0,1,0,1,1,1,0,1,0,true,false⟩ (3)) (.leaf 285824290 ⟨true,true,true,false,true,false,2,2,1,0,1,0,1,1,1,0,2,0,true,false⟩ (7)))) (.node 286266642 (.leaf 286217506 ⟨true,true,true,false,true,false,2,2,2,0,0,0,1,1,1,0,2,0,true,false⟩ (7)) (.node 286266658 (.leaf 286266642 ⟨true,true,true,false,true,false,2,2,2,0,1,0,1,1,1,0,1,0,true,false⟩ (8)) (.leaf 286266658 ⟨true,true,true,false,true,false,2,2,2,0,1,0,1,1,1,0,2,0,true,false⟩ (11))))) (.node 298799266 (.node 286900306 (.leaf 286851154 ⟨false,false,false,true,true,false,0,0,0,1,1,0,0,0,0,1,1,0,true,false⟩ (-7)) (.node 286998610 (.leaf 286900306 ⟨false,false,false,true,true,false,0,0,0,1,2,0,0,0,0,1,1,0,true,false⟩ (4)) (.leaf 286998610 ⟨false,false,false,true,true,false,0,0,0,2,1,0,0,0,0,1,1,0,true,false⟩ (0)))) (.node 298946722 (.node 298848418 (.leaf 298799266 ⟨true,false,false,true,true,false,0,0,0,1,1,0,1,0,0,2,2,0,true,false⟩ (-3)) (.leaf 298848418 ⟨true,false,false,true,true,false,0,0,0,1,2,0,1,0,0,2,2,0,true,false⟩ (0))) (.node 302780578 (.leaf 298946722 ⟨true,false,false,true,true,false,0,0,0,2,1,0,1,0,0,2,2,0,true,false⟩ (0)) (.leaf 302780578 ⟨true,false,false,true,true,false,1,0,0,1,1,0,1,0,0,2,2,0,true,false⟩ (-1))))))) (.node 328045730 (.node 310887586 (.node 302928034 (.node 302829730 (.leaf 302829650 ⟨true,false,false,true,true,false,1,0,0,1,2,0,1,0,0,1,1,0,true,false⟩ (-1)) (.node 302927954 (.leaf 302829730 ⟨true,false,false,true,true,false,1,0,0,1,2,0,1,0,0,2,2,0,true,false⟩ (6)) (.leaf 302927954 ⟨true,false,false,true,true,false,1,0,0,2,1,0,1,0,0,1,1,0,true,false⟩ (-2)))) (.node 310740130 (.leaf 302928034 ⟨true,false,false,true,true,false,1,0,0,2,1,0,1,0,0,2,2,0,true,false⟩ (3)) (.node 310789282 (.leaf 310740130 ⟨false,true,false,true,true,false,0,0,0,1,1,0,0,1,0,2,2,0,true,false⟩ (-3)) (.leaf 310789282 ⟨false,true,false,true,true,false,0,0,0,1,2,0,0,1,0,2,2,0,true,false⟩ (-1))))) (.node 312116386 (.node 312067234 (.leaf 310887586 ⟨false,true,false,true,true,false,0,0,0,2,1,0,0,1,0,2,2,0,true,false⟩ (-3)) (.node 312116306 (.leaf 312067234 ⟨false,true,false,true,true,false,0,1,0,1,1,0,0,1,0,2,2,0,true,false⟩ (-1)) (.leaf 312116306 ⟨false,true,false,true,true,false,0,1,0,1,2,0,0,1,0,1,1,0,true,false⟩ (0)))) (.node 312214690 (.node 312214610 (.leaf 312116386 ⟨false,true,false,true,true,false,0,1,0,1,2,0,0,1,0,2,2,0,true,false⟩ (4)) (.leaf 312214610 ⟨false,true,false,true,true,false,0,1,0,2,1,0,0,1,0,1,1,0,true,false⟩ (-3))) (.node 327996578 (.leaf 312214690 ⟨false,true,false,true,true,false,0,1,0,2,1,0,0,1,0,2,2,0,true,false⟩ (4)) (.leaf 327996578 ⟨true,true,false,true,true,false,1,1,0,1,1,0,1,1,0,2,2,0,true,false⟩ (1)))))) (.node 329471138 (.node 329372754 (.node 328144034 (.leaf 328045730 ⟨true,true,false,true,true,false,1,1,0,1,2,0,1,1,0,2,2,0,true,false⟩ (2)) (.node 329323682 (.leaf 328144034 ⟨true,true,false,true,true,false,1,1,0,2,1,0,1,1,0,2,2,0,true,false⟩ (1)) (.leaf 329323682 ⟨true,true,false,true,true,false,1,2,0,1,1,0,1,1,0,2,2,0,true,false⟩ (1)))) (.node 329372834 (.leaf 329372754 ⟨true,true,false,true,true,false,1,2,0,1,2,0,1,1,0,1,1,0,true,false⟩ (0)) (.node 329471058 (.leaf 329372834 ⟨true,true,false,true,true,false,1,2,0,1,2,0,1,1,0,2,2,0,true,false⟩ (8)) (.leaf 329471058 ⟨true,true,false,true,true,false,1,2,0,2,1,0,1,1,0,1,1,0,true,false⟩ (1))))) (.node 332027042 (.node 331977890 (.leaf 329471138 ⟨true,true,false,true,true,false,1,2,0,2,1,0,1,1,0,2,2,0,true,false⟩ (5)) (.node 332026962 (.leaf 331977890 ⟨true,true,false,true,true,false,2,1,0,1,1,0,1,1,0,2,2,0,true,false⟩ (3)) (.leaf 332026962 ⟨true,true,false,true,true,false,2,1,0,1,2,0,1,1,0,1,1,0,true,false⟩ (3)))) (.node 332125346 (.node 332125266 (.leaf 332027042 ⟨true,true,false,true,true,false,2,1,0,1,2,0,1,1,0,2,2,0,true,false⟩ (8)) (.leaf 332125266 ⟨true,true,false,true,true,false,2,1,0,2,1,0,1,1,0,1,1,0,true,false⟩ (-2))) (.node 335216978 (.leaf 332125346 ⟨true,true,false,true,true,false,2,1,0,2,1,0,1,1,0,2,2,0,true,false⟩ (7)) (.leaf 335216978 ⟨false,false,true,true,true,false,0,0,1,2,1,0,0,0,1,1,1,0,true,false⟩ (-3))))))))
private def bstChunk3 : StBST := (.node 394170378 (.node 351637842 (.node 347656866 (.node 347165346 (.node 335659346 (.leaf 335266130 ⟨false,false,true,true,true,false,0,0,1,2,2,0,0,0,1,1,1,0,true,false⟩ (0)) (.node 335708498 (.leaf 335659346 ⟨false,false,true,true,true,false,0,0,2,2,1,0,0,0,1,1,1,0,true,false⟩ (1)) (.leaf 335708498 ⟨false,false,true,true,true,false,0,0,2,2,2,0,0,0,1,1,1,0,true,false⟩ (5)))) (.node 347214498 (.leaf 347165346 ⟨true,false,true,true,true,false,0,0,1,2,1,0,1,0,2,2,2,0,true,false⟩ (1)) (.node 347607714 (.leaf 347214498 ⟨true,false,true,true,true,false,0,0,1,2,2,0,1,0,2,2,2,0,true,false⟩ (2)) (.leaf 347607714 ⟨true,false,true,true,true,false,0,0,2,2,1,0,1,0,2,2,2,0,true,false⟩ (5))))) (.node 351195810 (.node 351146658 (.leaf 347656866 ⟨true,false,true,true,true,false,0,0,2,2,2,0,1,0,2,2,2,0,true,false⟩ (9)) (.node 351195474 (.leaf 351146658 ⟨true,false,true,true,true,false,1,0,1,2,1,0,1,0,2,2,2,0,true,false⟩ (3)) (.leaf 351195474 ⟨true,false,true,true,true,false,1,0,1,2,2,0,1,0,1,1,1,0,true,false⟩ (3)))) (.node 351588690 (.leaf 351195810 ⟨true,false,true,true,true,false,1,0,1,2,2,0,1,0,2,2,2,0,true,false⟩ (7)) (.node 351589026 (.leaf 351588690 ⟨true,false,true,true,true,false,1,0,2,2,1,0,1,0,1,1,1,0,true,false⟩ (1)) (.leaf 351589026 ⟨true,false,true,true,true,false,1,0,2,2,1,0,1,0,2,2,2,0,true,false⟩ (4)))))) (.node 378131794 (.node 360924498 (.node 351638178 (.leaf 351637842 ⟨true,false,true,true,true,false,1,0,2,2,2,0,1,0,1,1,1,0,true,false⟩ (8)) (.node 360875346 (.leaf 351638178 ⟨true,false,true,true,true,false,1,0,2,2,2,0,1,0,2,2,2,0,true,false⟩ (11)) (.leaf 360875346 ⟨false,true,true,true,true,false,0,1,2,2,1,0,0,1,1,1,1,0,true,false⟩ (1)))) (.node 362202450 (.leaf 360924498 ⟨false,true,true,true,true,false,0,1,2,2,2,0,0,1,1,1,1,0,true,false⟩ (3)) (.node 362251602 (.leaf 362202450 ⟨false,true,true,true,true,false,0,2,2,2,1,0,0,1,1,1,1,0,true,false⟩ (3)) (.leaf 362251602 ⟨false,true,true,true,true,false,0,2,2,2,2,0,0,1,1,1,1,0,true,false⟩ (8))))) (.node 382162258 (.node 378180946 (.leaf 378131794 ⟨true,true,true,true,true,false,1,2,2,2,1,0,1,1,1,1,1,0,true,false⟩ (5)) (.node 382113106 (.leaf 378180946 ⟨true,true,true,true,true,false,1,2,2,2,2,0,1,1,1,1,1,0,true,false⟩ (6)) (.leaf 382113106 ⟨true,true,true,true,true,false,2,2,2,2,1,0,1,1,1,1,1,0,true,false⟩ (7)))) (.node 382222342 (.node 382205958 (.leaf 382162258 ⟨true,true,true,true,true,false,2,2,2,2,2,0,1,1,1,1,1,0,true,false⟩ (11)) (.leaf 382205958 ⟨false,false,false,false,false,true,0,0,0,0,0,0,0,0,0,0,0,1,true,false⟩ (-11))) (.node 394153994 (.leaf 382222342 ⟨false,false,false,false,false,true,0,0,0,0,0,1,0,0,0,0,0,1,true,false⟩ (-2)) (.leaf 394153994 ⟨true,false,false,false,false,true,0,0,0,0,0,0,1,0,0,0,0,2,true,false⟩ (-7))))))) (.node 424694794 (.node 407421962 (.node 398151690 (.node 398135306 (.leaf 394170378 ⟨true,false,false,false,false,true,0,0,0,0,0,1,1,0,0,0,0,2,true,false⟩ (1)) (.node 398151686 (.leaf 398135306 ⟨true,false,false,false,false,true,1,0,0,0,0,0,1,0,0,0,0,2,true,false⟩ (1)) (.leaf 398151686 ⟨true,false,false,false,false,true,1,0,0,0,0,1,1,0,0,0,0,1,true,false⟩ (2)))) (.node 406094858 (.leaf 398151690 ⟨true,false,false,false,false,true,1,0,0,0,0,1,1,0,0,0,0,2,true,false⟩ (2)) (.node 406111242 (.leaf 406094858 ⟨false,true,false,false,false,true,0,0,0,0,0,0,0,1,0,0,0,2,true,false⟩ (-7)) (.leaf 406111242 ⟨false,true,false,false,false,true,0,0,0,0,0,1,0,1,0,0,0,2,true,false⟩ (-2))))) (.node 423351306 (.node 407438342 (.leaf 407421962 ⟨false,true,false,false,false,true,0,1,0,0,0,0,0,1,0,0,0,2,true,false⟩ (-4)) (.node 407438346 (.leaf 407438342 ⟨false,true,false,false,false,true,0,1,0,0,0,1,0,1,0,0,0,1,true,false⟩ (-2)) (.leaf 407438346 ⟨false,true,false,false,false,true,0,1,0,0,0,1,0,1,0,0,0,2,true,false⟩ (2)))) (.node 424678410 (.node 423367690 (.leaf 423351306 ⟨true,true,false,false,false,true,1,1,0,0,0,0,1,1,0,0,0,2,true,false⟩ (-3)) (.leaf 423367690 ⟨true,true,false,false,false,true,1,1,0,0,0,1,1,1,0,0,0,2,true,false⟩ (2))) (.node 424694790 (.leaf 424678410 ⟨true,true,false,false,false,true,1,2,0,0,0,0,1,1,0,0,0,2,true,false⟩ (0)) (.leaf 424694790 ⟨true,true,false,false,false,true,1,2,0,0,0,1,1,1,0,0,0,1,true,false⟩ (2)))))) (.node 430424330 (.node 427349002 (.node 427332618 (.leaf 424694794 ⟨true,true,false,false,false,true,1,2,0,0,0,1,1,1,0,0,0,2,true,false⟩ (2)) (.node 427348998 (.leaf 427332618 ⟨true,true,false,false,false,true,2,1,0,0,0,0,1,1,0,0,0,2,true,false⟩ (5)) (.leaf 427348998 ⟨true,true,false,false,false,true,2,1,0,0,0,1,1,1,0,0,0,1,true,false⟩ (2)))) (.node 429981962 (.leaf 427349002 ⟨true,true,false,false,false,true,2,1,0,0,0,1,1,1,0,0,0,2,true,false⟩ (6)) (.node 429998346 (.leaf 429981962 ⟨false,false,true,false,false,true,0,0,0,0,0,0,0,0,1,0,0,2,true,false⟩ (-7)) (.leaf 429998346 ⟨false,false,true,false,false,true,0,0,0,0,0,1,0,0,1,0,0,2,true,false⟩ (-2))))) (.node 441930254 (.node 430440710 (.leaf 430424330 ⟨false,false,true,false,false,true,0,0,1,0,0,0,0,0,1,0,0,2,true,false⟩ (-3)) (.node 430440714 (.leaf 430440710 ⟨false,false,true,false,false,true,0,0,1,0,0,1,0,0,1,0,0,1,true,false⟩ (-4)) (.leaf 430440714 ⟨false,false,true,false,false,true,0,0,1,0,0,1,0,0,1,0,0,2,true,false⟩ (1)))) (.node 442372622 (.node 441946638 (.leaf 441930254 ⟨true,false,true,false,false,true,0,0,0,0,0,0,1,0,2,0,0,3,true,false⟩ (-3)) (.leaf 441946638 ⟨true,false,true,false,false,true,0,0,0,0,0,1,1,0,2,0,0,3,true,false⟩ (-2))) (.node 442389002 (.leaf 442372622 ⟨true,false,true,false,false,true,0,0,1,0,0,0,1,0,2,0,0,3,true,false⟩ (1)) (.leaf 442389002 ⟨true,false,true,false,false,true,0,0,1,0,0,1,1,0,2,0,0,2,true,false⟩ (-2))))))))
private def bstChunk4 : StBST := (.node 476894474 (.node 456082698 (.node 446370058 (.node 445927950 (.node 445911566 (.leaf 442389006 ⟨true,false,true,false,false,true,0,0,1,0,0,1,1,0,2,0,0,3,true,false⟩ (5)) (.node 445927942 (.leaf 445911566 ⟨true,false,true,false,false,true,1,0,0,0,0,0,1,0,2,0,0,3,true,false⟩ (-2)) (.leaf 445927942 ⟨true,false,true,false,false,true,1,0,0,0,0,1,1,0,2,0,0,1,true,false⟩ (2)))) (.node 446353674 (.leaf 445927950 ⟨true,false,true,false,false,true,1,0,0,0,0,1,1,0,2,0,0,3,true,false⟩ (3)) (.node 446353934 (.leaf 446353674 ⟨true,false,true,false,false,true,1,0,1,0,0,0,1,0,1,0,0,2,true,false⟩ (0)) (.leaf 446353934 ⟨true,false,true,false,false,true,1,0,1,0,0,0,1,0,2,0,0,3,true,false⟩ (4))))) (.node 446370318 (.node 446370310 (.leaf 446370058 ⟨true,false,true,false,false,true,1,0,1,0,0,1,1,0,1,0,0,2,true,false⟩ (3)) (.node 446370314 (.leaf 446370310 ⟨true,false,true,false,false,true,1,0,1,0,0,1,1,0,2,0,0,1,true,false⟩ (0)) (.leaf 446370314 ⟨true,false,true,false,false,true,1,0,1,0,0,1,1,0,2,0,0,2,true,false⟩ (3)))) (.node 455640330 (.leaf 446370318 ⟨true,false,true,false,false,true,1,0,1,0,0,1,1,0,2,0,0,3,true,false⟩ (6)) (.node 455656714 (.leaf 455640330 ⟨false,true,true,false,false,true,0,1,1,0,0,0,0,1,1,0,0,2,true,false⟩ (-3)) (.leaf 455656714 ⟨false,true,true,false,false,true,0,1,1,0,0,1,0,1,1,0,0,2,true,false⟩ (-1)))))) (.node 472896778 (.node 456967434 (.node 456099078 (.leaf 456082698 ⟨false,true,true,false,false,true,0,1,2,0,0,0,0,1,1,0,0,2,true,false⟩ (0)) (.node 456099082 (.leaf 456099078 ⟨false,true,true,false,false,true,0,1,2,0,0,1,0,1,1,0,0,1,true,false⟩ (-2)) (.leaf 456099082 ⟨false,true,true,false,false,true,0,1,2,0,0,1,0,1,1,0,0,2,true,false⟩ (3)))) (.node 456983814 (.leaf 456967434 ⟨false,true,true,false,false,true,0,2,1,0,0,0,0,1,1,0,0,2,true,false⟩ (0)) (.node 456983818 (.leaf 456983814 ⟨false,true,true,false,false,true,0,2,1,0,0,1,0,1,1,0,0,1,true,false⟩ (-1)) (.leaf 456983818 ⟨false,true,true,false,false,true,0,2,1,0,0,1,0,1,1,0,0,2,true,false⟩ (6))))) (.node 473355526 (.node 472913162 (.leaf 472896778 ⟨true,true,true,false,false,true,1,2,1,0,0,0,1,1,1,0,0,2,true,false⟩ (1)) (.node 473339146 (.leaf 472913162 ⟨true,true,true,false,false,true,1,2,1,0,0,1,1,1,1,0,0,2,true,false⟩ (2)) (.leaf 473339146 ⟨true,true,true,false,false,true,1,2,2,0,0,0,1,1,1,0,0,2,true,false⟩ (1)))) (.node 476878090 (.node 473355530 (.leaf 473355526 ⟨true,true,true,false,false,true,1,2,2,0,0,1,1,1,1,0,0,1,true,false⟩ (2)) (.leaf 473355530 ⟨true,true,true,false,false,true,1,2,2,0,0,1,1,1,1,0,0,2,true,false⟩ (5))) (.node 476894470 (.leaf 476878090 ⟨true,true,true,false,false,true,2,2,1,0,0,0,1,1,1,0,0,2,true,false⟩ (0)) (.leaf 476894470 ⟨true,true,true,false,false,true,2,2,1,0,0,1,1,1,1,0,0,1,true,false⟩ (3))))))) (.node 489869454 (.node 477904970 (.node 477336842 (.node 477320458 (.leaf 476894474 ⟨true,true,true,false,false,true,2,2,1,0,0,1,1,1,1,0,0,2,true,false⟩ (6)) (.node 477336838 (.leaf 477320458 ⟨true,true,true,false,false,true,2,2,2,0,0,0,1,1,1,0,0,2,true,false⟩ (8)) (.leaf 477336838 ⟨true,true,true,false,false,true,2,2,2,0,0,1,1,1,1,0,0,1,true,false⟩ (7)))) (.node 477757514 (.leaf 477336842 ⟨true,true,true,false,false,true,2,2,2,0,0,1,1,1,1,0,0,2,true,false⟩ (10)) (.node 477773898 (.leaf 477757514 ⟨false,false,false,true,false,true,0,0,0,0,0,0,0,0,0,1,0,2,true,false⟩ (-7)) (.leaf 477773898 ⟨false,false,false,true,false,true,0,0,0,0,0,1,0,0,0,1,0,2,true,false⟩ (2))))) (.node 489705614 (.node 477921350 (.leaf 477904970 ⟨false,false,false,true,false,true,0,0,0,1,0,0,0,0,0,1,0,2,true,false⟩ (-3)) (.node 477921354 (.leaf 477921350 ⟨false,false,false,true,false,true,0,0,0,1,0,1,0,0,0,1,0,1,true,false⟩ (0)) (.leaf 477921354 ⟨false,false,false,true,false,true,0,0,0,1,0,1,0,0,0,1,0,2,true,false⟩ (0)))) (.node 489853070 (.node 489721998 (.leaf 489705614 ⟨true,false,false,true,false,true,0,0,0,0,0,0,1,0,0,2,0,3,true,false⟩ (-3)) (.leaf 489721998 ⟨true,false,false,true,false,true,0,0,0,0,0,1,1,0,0,2,0,3,true,false⟩ (-2))) (.node 489869450 (.leaf 489853070 ⟨true,false,false,true,false,true,0,0,0,1,0,0,1,0,0,2,0,3,true,false⟩ (1)) (.leaf 489869450 ⟨true,false,false,true,false,true,0,0,0,1,0,1,1,0,0,2,0,2,true,false⟩ (0)))))) (.node 493850698 (.node 493703310 (.node 493686926 (.leaf 489869454 ⟨true,false,false,true,false,true,0,0,0,1,0,1,1,0,0,2,0,3,true,false⟩ (4)) (.node 493703302 (.leaf 493686926 ⟨true,false,false,true,false,true,1,0,0,0,0,0,1,0,0,2,0,3,true,false⟩ (-2)) (.leaf 493703302 ⟨true,false,false,true,false,true,1,0,0,0,0,1,1,0,0,2,0,1,true,false⟩ (2)))) (.node 493834314 (.leaf 493703310 ⟨true,false,false,true,false,true,1,0,0,0,0,1,1,0,0,2,0,3,true,false⟩ (3)) (.node 493834382 (.leaf 493834314 ⟨true,false,false,true,false,true,1,0,0,1,0,0,1,0,0,1,0,2,true,false⟩ (-2)) (.leaf 493834382 ⟨true,false,false,true,false,true,1,0,0,1,0,0,1,0,0,2,0,3,true,false⟩ (5))))) (.node 493850766 (.node 493850758 (.leaf 493850698 ⟨true,false,false,true,false,true,1,0,0,1,0,1,1,0,0,1,0,2,true,false⟩ (3)) (.node 493850762 (.leaf 493850758 ⟨true,false,false,true,false,true,1,0,0,1,0,1,1,0,0,2,0,1,true,false⟩ (0)) (.leaf 493850762 ⟨true,false,false,true,false,true,1,0,0,1,0,1,1,0,0,2,0,2,true,false⟩ (3)))) (.node 501662862 (.node 501646478 (.leaf 493850766 ⟨true,false,false,true,false,true,1,0,0,1,0,1,1,0,0,2,0,3,true,false⟩ (6)) (.leaf 501646478 ⟨false,true,false,true,false,true,0,0,0,0,0,0,0,1,0,2,0,3,true,false⟩ (-3))) (.node 501793934 (.leaf 501662862 ⟨false,true,false,true,false,true,0,0,0,0,0,1,0,1,0,2,0,3,true,false⟩ (-1)) (.leaf 501793934 ⟨false,true,false,true,false,true,0,0,0,1,0,0,0,1,0,2,0,3,true,false⟩ (1))))))))
private def bstChunk5 : StBST := (.node 522884238 (.node 518919310 (.node 503121038 (.node 502989958 (.node 501810318 (.leaf 501810314 ⟨false,true,false,true,false,true,0,0,0,1,0,1,0,1,0,2,0,2,true,false⟩ (-3)) (.node 502973582 (.leaf 501810318 ⟨false,true,false,true,false,true,0,0,0,1,0,1,0,1,0,2,0,3,true,false⟩ (3)) (.leaf 502973582 ⟨false,true,false,true,false,true,0,1,0,0,0,0,0,1,0,2,0,3,true,false⟩ (-2)))) (.node 502989966 (.leaf 502989958 ⟨false,true,false,true,false,true,0,1,0,0,0,1,0,1,0,2,0,1,true,false⟩ (-1)) (.node 503120970 (.leaf 502989966 ⟨false,true,false,true,false,true,0,1,0,0,0,1,0,1,0,2,0,3,true,false⟩ (3)) (.leaf 503120970 ⟨false,true,false,true,false,true,0,1,0,1,0,0,0,1,0,1,0,2,true,false⟩ (0))))) (.node 503137418 (.node 503137354 (.leaf 503121038 ⟨false,true,false,true,false,true,0,1,0,1,0,0,0,1,0,2,0,3,true,false⟩ (5)) (.node 503137414 (.leaf 503137354 ⟨false,true,false,true,false,true,0,1,0,1,0,1,0,1,0,1,0,2,true,false⟩ (4)) (.leaf 503137414 ⟨false,true,false,true,false,true,0,1,0,1,0,1,0,1,0,2,0,1,true,false⟩ (1)))) (.node 503137422 (.leaf 503137418 ⟨false,true,false,true,false,true,0,1,0,1,0,1,0,1,0,2,0,2,true,false⟩ (4)) (.node 518902926 (.leaf 503137422 ⟨false,true,false,true,false,true,0,1,0,1,0,1,0,1,0,2,0,3,true,false⟩ (7)) (.leaf 518902926 ⟨true,true,false,true,false,true,1,1,0,0,0,0,1,1,0,2,0,3,true,false⟩ (1)))))) (.node 520246414 (.node 519066766 (.node 519050382 (.leaf 518919310 ⟨true,true,false,true,false,true,1,1,0,0,0,1,1,1,0,2,0,3,true,false⟩ (2)) (.node 519066762 (.leaf 519050382 ⟨true,true,false,true,false,true,1,1,0,1,0,0,1,1,0,2,0,3,true,false⟩ (5)) (.leaf 519066762 ⟨true,true,false,true,false,true,1,1,0,1,0,1,1,1,0,2,0,2,true,false⟩ (1)))) (.node 520230030 (.leaf 519066766 ⟨true,true,false,true,false,true,1,1,0,1,0,1,1,1,0,2,0,3,true,false⟩ (6)) (.node 520246406 (.leaf 520230030 ⟨true,true,false,true,false,true,1,2,0,0,0,0,1,1,0,2,0,3,true,false⟩ (1)) (.leaf 520246406 ⟨true,true,false,true,false,true,1,2,0,0,0,1,1,1,0,2,0,1,true,false⟩ (2))))) (.node 520393802 (.node 520377418 (.leaf 520246414 ⟨true,true,false,true,false,true,1,2,0,0,0,1,1,1,0,2,0,3,true,false⟩ (6)) (.node 520377486 (.leaf 520377418 ⟨true,true,false,true,false,true,1,2,0,1,0,0,1,1,0,1,0,2,true,false⟩ (1)) (.leaf 520377486 ⟨true,true,false,true,false,true,1,2,0,1,0,0,1,1,0,2,0,3,true,false⟩ (5)))) (.node 520393866 (.node 520393862 (.leaf 520393802 ⟨true,true,false,true,false,true,1,2,0,1,0,1,1,1,0,1,0,2,true,false⟩ (5)) (.leaf 520393862 ⟨true,true,false,true,false,true,1,2,0,1,0,1,1,1,0,2,0,1,true,false⟩ (2))) (.node 520393870 (.leaf 520393866 ⟨true,true,false,true,false,true,1,2,0,1,0,1,1,1,0,2,0,2,true,false⟩ (5)) (.leaf 520393870 ⟨true,true,false,true,false,true,1,2,0,1,0,1,1,1,0,2,0,3,true,false⟩ (8))))))) (.node 526287178 (.node 523048070 (.node 523031626 (.node 522900614 (.leaf 522884238 ⟨true,true,false,true,false,true,2,1,0,0,0,0,1,1,0,2,0,3,true,false⟩ (1)) (.node 522900622 (.leaf 522900614 ⟨true,true,false,true,false,true,2,1,0,0,0,1,1,1,0,2,0,1,true,false⟩ (3)) (.leaf 522900622 ⟨true,true,false,true,false,true,2,1,0,0,0,1,1,1,0,2,0,3,true,false⟩ (6)))) (.node 523031694 (.leaf 523031626 ⟨true,true,false,true,false,true,2,1,0,1,0,0,1,1,0,1,0,2,true,false⟩ (0)) (.node 523048010 (.leaf 523031694 ⟨true,true,false,true,false,true,2,1,0,1,0,0,1,1,0,2,0,3,true,false⟩ (7)) (.leaf 523048010 ⟨true,true,false,true,false,true,2,1,0,1,0,1,1,1,0,1,0,2,true,false⟩ (7))))) (.node 526123338 (.node 523048074 (.leaf 523048070 ⟨true,true,false,true,false,true,2,1,0,1,0,1,1,1,0,2,0,1,true,false⟩ (4)) (.node 523048078 (.leaf 523048074 ⟨true,true,false,true,false,true,2,1,0,1,0,1,1,1,0,2,0,2,true,false⟩ (7)) (.leaf 523048078 ⟨true,true,false,true,false,true,2,1,0,1,0,1,1,1,0,2,0,3,true,false⟩ (10)))) (.node 526270794 (.node 526139722 (.leaf 526123338 ⟨false,false,true,true,false,true,0,0,1,1,0,0,0,0,1,1,0,2,true,false⟩ (-3)) (.leaf 526139722 ⟨false,false,true,true,false,true,0,0,1,1,0,1,0,0,1,1,0,2,true,false⟩ (-1))) (.node 526287174 (.leaf 526270794 ⟨false,false,true,true,false,true,0,0,1,2,0,0,0,0,1,1,0,2,true,false⟩ (1)) (.leaf 526287174 ⟨false,false,true,true,false,true,0,0,1,2,0,1,0,0,1,1,0,1,true,false⟩ (-3)))))) (.node 538219150 (.node 526582090 (.node 526565706 (.leaf 526287178 ⟨false,false,true,true,false,true,0,0,1,2,0,1,0,0,1,1,0,2,true,false⟩ (4)) (.node 526582086 (.leaf 526565706 ⟨false,false,true,true,false,true,0,0,2,1,0,0,0,0,1,1,0,2,true,false⟩ (1)) (.leaf 526582086 ⟨false,false,true,true,false,true,0,0,2,1,0,1,0,0,1,1,0,1,true,false⟩ (0)))) (.node 538071694 (.leaf 526582090 ⟨false,false,true,true,false,true,0,0,2,1,0,1,0,0,1,1,0,2,true,false⟩ (5)) (.node 538088078 (.leaf 538071694 ⟨true,false,true,true,false,true,0,0,1,1,0,0,1,0,2,2,0,3,true,false⟩ (1)) (.leaf 538088078 ⟨true,false,true,true,false,true,0,0,1,1,0,1,1,0,2,2,0,3,true,false⟩ (2))))) (.node 538514062 (.node 538235530 (.leaf 538219150 ⟨true,false,true,true,false,true,0,0,1,2,0,0,1,0,2,2,0,3,true,false⟩ (5)) (.node 538235534 (.leaf 538235530 ⟨true,false,true,true,false,true,0,0,1,2,0,1,1,0,2,2,0,2,true,false⟩ (1)) (.leaf 538235534 ⟨true,false,true,true,false,true,0,0,1,2,0,1,1,0,2,2,0,3,true,false⟩ (5)))) (.node 538530446 (.node 538530442 (.leaf 538514062 ⟨true,false,true,true,false,true,0,0,2,1,0,0,1,0,2,2,0,3,true,false⟩ (5)) (.leaf 538530442 ⟨true,false,true,true,false,true,0,0,2,1,0,1,1,0,2,2,0,2,true,false⟩ (1))) (.node 542053006 (.leaf 538530446 ⟨true,false,true,true,false,true,0,0,2,1,0,1,1,0,2,2,0,3,true,false⟩ (9)) (.leaf 542053006 ⟨true,false,true,true,false,true,1,0,1,1,0,0,1,0,2,2,0,3,true,false⟩ (2))))))))
private def bstChunk6 : StBST := (.node 569038154 (.node 542511754 (.node 542216842 (.node 542200462 (.node 542069390 (.leaf 542069382 ⟨true,false,true,true,false,true,1,0,1,1,0,1,1,0,2,2,0,1,true,false⟩ (3)) (.node 542200138 (.leaf 542069390 ⟨true,false,true,true,false,true,1,0,1,1,0,1,1,0,2,2,0,3,true,false⟩ (6)) (.leaf 542200138 ⟨true,false,true,true,false,true,1,0,1,2,0,0,1,0,1,1,0,2,true,false⟩ (1)))) (.node 542216522 (.leaf 542200462 ⟨true,false,true,true,false,true,1,0,1,2,0,0,1,0,2,2,0,3,true,false⟩ (9)) (.node 542216838 (.leaf 542216522 ⟨true,false,true,true,false,true,1,0,1,2,0,1,1,0,1,1,0,2,true,false⟩ (6)) (.leaf 542216838 ⟨true,false,true,true,false,true,1,0,1,2,0,1,1,0,2,2,0,1,true,false⟩ (3))))) (.node 542495374 (.node 542216846 (.leaf 542216842 ⟨true,false,true,true,false,true,1,0,1,2,0,1,1,0,2,2,0,2,true,false⟩ (6)) (.node 542495050 (.leaf 542216846 ⟨true,false,true,true,false,true,1,0,1,2,0,1,1,0,2,2,0,3,true,false⟩ (9)) (.leaf 542495050 ⟨true,false,true,true,false,true,1,0,2,1,0,0,1,0,1,1,0,2,true,false⟩ (1)))) (.node 542511434 (.leaf 542495374 ⟨true,false,true,true,false,true,1,0,2,1,0,0,1,0,2,2,0,3,true,false⟩ (5)) (.node 542511750 (.leaf 542511434 ⟨true,false,true,true,false,true,1,0,2,1,0,1,1,0,1,1,0,2,true,false⟩ (6)) (.leaf 542511750 ⟨true,false,true,true,false,true,1,0,2,1,0,1,1,0,2,2,0,1,true,false⟩ (3)))))) (.node 551945546 (.node 551798090 (.node 542511758 (.leaf 542511754 ⟨true,false,true,true,false,true,1,0,2,1,0,1,1,0,2,2,0,2,true,false⟩ (6)) (.node 551781706 (.leaf 542511758 ⟨true,false,true,true,false,true,1,0,2,1,0,1,1,0,2,2,0,3,true,false⟩ (9)) (.leaf 551781706 ⟨false,true,true,true,false,true,0,1,2,1,0,0,0,1,1,1,0,2,true,false⟩ (1)))) (.node 551929162 (.leaf 551798090 ⟨false,true,true,true,false,true,0,1,2,1,0,1,0,1,1,1,0,2,true,false⟩ (3)) (.node 551945542 (.leaf 551929162 ⟨false,true,true,true,false,true,0,1,2,2,0,0,0,1,1,1,0,2,true,false⟩ (5)) (.leaf 551945542 ⟨false,true,true,true,false,true,0,1,2,2,0,1,0,1,1,1,0,1,true,false⟩ (1))))) (.node 553125194 (.node 553108810 (.leaf 551945546 ⟨false,true,true,true,false,true,0,1,2,2,0,1,0,1,1,1,0,2,true,false⟩ (4)) (.node 553125190 (.leaf 553108810 ⟨false,true,true,true,false,true,0,2,2,1,0,0,0,1,1,1,0,2,true,false⟩ (2)) (.leaf 553125190 ⟨false,true,true,true,false,true,0,2,2,1,0,1,0,1,1,1,0,1,true,false⟩ (3)))) (.node 553272646 (.node 553256266 (.leaf 553125194 ⟨false,true,true,true,false,true,0,2,2,1,0,1,0,1,1,1,0,2,true,false⟩ (7)) (.leaf 553256266 ⟨false,true,true,true,false,true,0,2,2,2,0,0,0,1,1,1,0,2,true,false⟩ (9))) (.node 553272650 (.leaf 553272646 ⟨false,true,true,true,false,true,0,2,2,2,0,1,0,1,1,1,0,1,true,false⟩ (8)) (.leaf 553272650 ⟨false,true,true,true,false,true,0,2,2,2,0,1,0,1,1,1,0,2,true,false⟩ (11))))))) (.node 573423638 (.node 573035846 (.node 569201990 (.node 569054538 (.leaf 569038154 ⟨true,true,true,true,false,true,1,2,2,1,0,0,1,1,1,1,0,2,true,false⟩ (5)) (.node 569185610 (.leaf 569054538 ⟨true,true,true,true,false,true,1,2,2,1,0,1,1,1,1,1,0,2,true,false⟩ (6)) (.leaf 569185610 ⟨true,true,true,true,false,true,1,2,2,2,0,0,1,1,1,1,0,2,true,false⟩ (9)))) (.node 569201994 (.leaf 569201990 ⟨true,true,true,true,false,true,1,2,2,2,0,1,1,1,1,1,0,1,true,false⟩ (5)) (.node 573019466 (.leaf 569201994 ⟨true,true,true,true,false,true,1,2,2,2,0,1,1,1,1,1,0,2,true,false⟩ (7)) (.leaf 573019466 ⟨true,true,true,true,false,true,2,2,2,1,0,0,1,1,1,1,0,2,true,false⟩ (3))))) (.node 573183302 (.node 573035850 (.leaf 573035846 ⟨true,true,true,true,false,true,2,2,2,1,0,1,1,1,1,1,0,1,true,false⟩ (7)) (.node 573166922 (.leaf 573035850 ⟨true,true,true,true,false,true,2,2,2,1,0,1,1,1,1,1,0,2,true,false⟩ (7)) (.leaf 573166922 ⟨true,true,true,true,false,true,2,2,2,2,0,0,1,1,1,1,0,2,true,false⟩ (11)))) (.node 573374486 (.node 573183306 (.leaf 573183302 ⟨true,true,true,true,false,true,2,2,2,2,0,1,1,1,1,1,0,1,true,false⟩ (8)) (.leaf 573183306 ⟨true,true,true,true,false,true,2,2,2,2,0,1,1,1,1,1,0,2,true,false⟩ (11))) (.node 573390870 (.leaf 573374486 ⟨false,false,false,false,true,true,0,0,0,0,1,1,0,0,0,0,1,1,true,false⟩ (-7)) (.leaf 573390870 ⟨false,false,false,false,true,true,0,0,0,0,1,2,0,0,0,0,1,1,true,false⟩ (1)))))) (.node 589320234 (.node 585371690 (.node 585322538 (.leaf 573423638 ⟨false,false,false,false,true,true,0,0,0,0,2,1,0,0,0,0,1,1,true,false⟩ (1)) (.node 585338922 (.leaf 585322538 ⟨true,false,false,false,true,true,0,0,0,0,1,1,1,0,0,0,2,2,true,false⟩ (-3)) (.leaf 585338922 ⟨true,false,false,false,true,true,0,0,0,0,1,2,1,0,0,0,2,2,true,false⟩ (5)))) (.node 589303850 (.leaf 585371690 ⟨true,false,false,false,true,true,0,0,0,0,2,1,1,0,0,0,2,2,true,false⟩ (0)) (.node 589320214 (.leaf 589303850 ⟨true,false,false,false,true,true,1,0,0,0,1,1,1,0,0,0,2,2,true,false⟩ (2)) (.leaf 589320214 ⟨true,false,false,false,true,true,1,0,0,0,1,2,1,0,0,0,1,1,true,false⟩ (2))))) (.node 597263402 (.node 589352982 (.leaf 589320234 ⟨true,false,false,false,true,true,1,0,0,0,1,2,1,0,0,0,2,2,true,false⟩ (6)) (.node 589353002 (.leaf 589352982 ⟨true,false,false,false,true,true,1,0,0,0,2,1,1,0,0,0,1,1,true,false⟩ (2)) (.leaf 589353002 ⟨true,false,false,false,true,true,1,0,0,0,2,1,1,0,0,0,2,2,true,false⟩ (2)))) (.node 597312554 (.node 597279786 (.leaf 597263402 ⟨false,true,false,false,true,true,0,0,0,0,1,1,0,1,0,0,2,2,true,false⟩ (-3)) (.leaf 597279786 ⟨false,true,false,false,true,true,0,0,0,0,1,2,0,1,0,0,2,2,true,false⟩ (-1))) (.node 598590506 (.leaf 597312554 ⟨false,true,false,false,true,true,0,0,0,0,2,1,0,1,0,0,2,2,true,false⟩ (-2)) (.leaf 598590506 ⟨false,true,false,false,true,true,0,1,0,0,1,1,0,1,0,0,2,2,true,false⟩ (-2))))))))
private def bstChunk7 : StBST := (.node 633098814 (.node 618501162 (.node 614569002 (.node 598639658 (.node 598606890 (.leaf 598606870 ⟨false,true,false,false,true,true,0,1,0,0,1,2,0,1,0,0,1,1,true,false⟩ (-1)) (.node 598639638 (.leaf 598606890 ⟨false,true,false,false,true,true,0,1,0,0,1,2,0,1,0,0,2,2,true,false⟩ (4)) (.leaf 598639638 ⟨false,true,false,false,true,true,0,1,0,0,2,1,0,1,0,0,1,1,true,false⟩ (-2)))) (.node 614519850 (.leaf 598639658 ⟨false,true,false,false,true,true,0,1,0,0,2,1,0,1,0,0,2,2,true,false⟩ (4)) (.node 614536234 (.leaf 614519850 ⟨true,true,false,false,true,true,1,1,0,0,1,1,1,1,0,0,2,2,true,false⟩ (1)) (.leaf 614536234 ⟨true,true,false,false,true,true,1,1,0,0,1,2,1,1,0,0,2,2,true,false⟩ (1))))) (.node 615863338 (.node 615846954 (.leaf 614569002 ⟨true,true,false,false,true,true,1,1,0,0,2,1,1,1,0,0,2,2,true,false⟩ (2)) (.node 615863318 (.leaf 615846954 ⟨true,true,false,false,true,true,1,2,0,0,1,1,1,1,0,0,2,2,true,false⟩ (2)) (.leaf 615863318 ⟨true,true,false,false,true,true,1,2,0,0,1,2,1,1,0,0,1,1,true,false⟩ (2)))) (.node 615896086 (.leaf 615863338 ⟨true,true,false,false,true,true,1,2,0,0,1,2,1,1,0,0,2,2,true,false⟩ (6)) (.node 615896106 (.leaf 615896086 ⟨true,true,false,false,true,true,1,2,0,0,2,1,1,1,0,0,1,1,true,false⟩ (2)) (.leaf 615896106 ⟨true,true,false,false,true,true,1,2,0,0,2,1,1,1,0,0,2,2,true,false⟩ (5)))))) (.node 621166890 (.node 618550294 (.node 618517526 (.leaf 618501162 ⟨true,true,false,false,true,true,2,1,0,0,1,1,1,1,0,0,2,2,true,false⟩ (1)) (.node 618517546 (.leaf 618517526 ⟨true,true,false,false,true,true,2,1,0,0,1,2,1,1,0,0,1,1,true,false⟩ (3)) (.leaf 618517546 ⟨true,true,false,false,true,true,2,1,0,0,1,2,1,1,0,0,2,2,true,false⟩ (7)))) (.node 618550314 (.leaf 618550294 ⟨true,true,false,false,true,true,2,1,0,0,2,1,1,1,0,0,1,1,true,false⟩ (2)) (.node 621150506 (.leaf 618550314 ⟨true,true,false,false,true,true,2,1,0,0,2,1,1,1,0,0,2,2,true,false⟩ (6)) (.leaf 621150506 ⟨false,false,true,false,true,true,0,0,0,0,1,1,0,0,1,0,2,2,true,false⟩ (-3))))) (.node 621609238 (.node 621199658 (.leaf 621166890 ⟨false,false,true,false,true,true,0,0,0,0,1,2,0,0,1,0,2,2,true,false⟩ (-1)) (.node 621592874 (.leaf 621199658 ⟨false,false,true,false,true,true,0,0,0,0,2,1,0,0,1,0,2,2,true,false⟩ (-2)) (.leaf 621592874 ⟨false,false,true,false,true,true,0,0,1,0,1,1,0,0,1,0,2,2,true,false⟩ (1)))) (.node 621642006 (.node 621609258 (.leaf 621609238 ⟨false,false,true,false,true,true,0,0,1,0,1,2,0,0,1,0,1,1,true,false⟩ (0)) (.leaf 621609258 ⟨false,false,true,false,true,true,0,0,1,0,1,2,0,0,1,0,2,2,true,false⟩ (3))) (.node 621642026 (.leaf 621642006 ⟨false,false,true,false,true,true,0,0,1,0,2,1,0,0,1,0,1,1,true,false⟩ (0)) (.leaf 621642026 ⟨false,false,true,false,true,true,0,0,1,0,2,1,0,0,1,0,2,2,true,false⟩ (4))))))) (.node 637522218 (.node 633590314 (.node 633541182 (.node 633115198 (.leaf 633098814 ⟨true,false,true,false,true,true,0,0,0,0,1,1,1,0,2,0,3,3,true,false⟩ (1)) (.node 633147966 (.leaf 633115198 ⟨true,false,true,false,true,true,0,0,0,0,1,2,1,0,2,0,3,3,true,false⟩ (1)) (.leaf 633147966 ⟨true,false,true,false,true,true,0,0,0,0,2,1,1,0,2,0,3,3,true,false⟩ (1)))) (.node 633557546 (.leaf 633541182 ⟨true,false,true,false,true,true,0,0,1,0,1,1,1,0,2,0,3,3,true,false⟩ (5)) (.node 633557566 (.leaf 633557546 ⟨true,false,true,false,true,true,0,0,1,0,1,2,1,0,2,0,2,2,true,false⟩ (0)) (.leaf 633557566 ⟨true,false,true,false,true,true,0,0,1,0,1,2,1,0,2,0,3,3,true,false⟩ (7))))) (.node 637096470 (.node 633590334 (.leaf 633590314 ⟨true,false,true,false,true,true,0,0,1,0,2,1,1,0,2,0,2,2,true,false⟩ (1)) (.node 637080126 (.leaf 633590334 ⟨true,false,true,false,true,true,0,0,1,0,2,1,1,0,2,0,3,3,true,false⟩ (5)) (.leaf 637080126 ⟨true,false,true,false,true,true,1,0,0,0,1,1,1,0,2,0,3,3,true,false⟩ (2)))) (.node 637129238 (.node 637096510 (.leaf 637096470 ⟨true,false,true,false,true,true,1,0,0,0,1,2,1,0,2,0,1,1,true,false⟩ (3)) (.leaf 637096510 ⟨true,false,true,false,true,true,1,0,0,0,1,2,1,0,2,0,3,3,true,false⟩ (6))) (.node 637129278 (.leaf 637129238 ⟨true,false,true,false,true,true,1,0,0,0,2,1,1,0,2,0,1,1,true,false⟩ (2)) (.leaf 637129278 ⟨true,false,true,false,true,true,1,0,0,0,2,1,1,0,2,0,3,3,true,false⟩ (6)))))) (.node 637571370 (.node 637538838 (.node 637522494 (.leaf 637522218 ⟨true,false,true,false,true,true,1,0,1,0,1,1,1,0,1,0,2,2,true,false⟩ (1)) (.node 637538602 (.leaf 637522494 ⟨true,false,true,false,true,true,1,0,1,0,1,1,1,0,2,0,3,3,true,false⟩ (6)) (.leaf 637538602 ⟨true,false,true,false,true,true,1,0,1,0,1,2,1,0,1,0,2,2,true,false⟩ (7)))) (.node 637538858 (.leaf 637538838 ⟨true,false,true,false,true,true,1,0,1,0,1,2,1,0,2,0,1,1,true,false⟩ (4)) (.node 637538878 (.leaf 637538858 ⟨true,false,true,false,true,true,1,0,1,0,1,2,1,0,2,0,2,2,true,false⟩ (7)) (.leaf 637538878 ⟨true,false,true,false,true,true,1,0,1,0,1,2,1,0,2,0,3,3,true,false⟩ (10))))) (.node 637571646 (.node 637571606 (.leaf 637571370 ⟨true,false,true,false,true,true,1,0,1,0,2,1,1,0,1,0,2,2,true,false⟩ (5)) (.node 637571626 (.leaf 637571606 ⟨true,false,true,false,true,true,1,0,1,0,2,1,1,0,2,0,1,1,true,false⟩ (2)) (.leaf 637571626 ⟨true,false,true,false,true,true,1,0,1,0,2,1,1,0,2,0,2,2,true,false⟩ (5)))) (.node 646825258 (.node 646808874 (.leaf 637571646 ⟨true,false,true,false,true,true,1,0,1,0,2,1,1,0,2,0,3,3,true,false⟩ (8)) (.leaf 646808874 ⟨false,true,true,false,true,true,0,1,1,0,1,1,0,1,1,0,2,2,true,false⟩ (1))) (.node 646858026 (.leaf 646825258 ⟨false,true,true,false,true,true,0,1,1,0,1,2,0,1,1,0,2,2,true,false⟩ (3)) (.leaf 646858026 ⟨false,true,true,false,true,true,0,1,1,0,2,1,0,1,1,0,2,2,true,false⟩ (1))))))))
private def bstChunk8 : StBST := (.node 668505386 (.node 664114474 (.node 648152342 (.node 647300374 (.node 647267606 (.leaf 647251242 ⟨false,true,true,false,true,true,0,1,2,0,1,1,0,1,1,0,2,2,true,false⟩ (1)) (.node 647267626 (.leaf 647267606 ⟨false,true,true,false,true,true,0,1,2,0,1,2,0,1,1,0,1,1,true,false⟩ (-2)) (.leaf 647267626 ⟨false,true,true,false,true,true,0,1,2,0,1,2,0,1,1,0,2,2,true,false⟩ (7)))) (.node 647300394 (.leaf 647300374 ⟨false,true,true,false,true,true,0,1,2,0,2,1,0,1,1,0,1,1,true,false⟩ (1)) (.node 648135978 (.leaf 647300394 ⟨false,true,true,false,true,true,0,1,2,0,2,1,0,1,1,0,2,2,true,false⟩ (5)) (.leaf 648135978 ⟨false,true,true,false,true,true,0,2,1,0,1,1,0,1,1,0,2,2,true,false⟩ (2))))) (.node 648185130 (.node 648152362 (.leaf 648152342 ⟨false,true,true,false,true,true,0,2,1,0,1,2,0,1,1,0,1,1,true,false⟩ (3)) (.node 648185110 (.leaf 648152362 ⟨false,true,true,false,true,true,0,2,1,0,1,2,0,1,1,0,2,2,true,false⟩ (8)) (.leaf 648185110 ⟨false,true,true,false,true,true,0,2,1,0,2,1,0,1,1,0,1,1,true,false⟩ (0)))) (.node 664065322 (.leaf 648185130 ⟨false,true,true,false,true,true,0,2,1,0,2,1,0,1,1,0,2,2,true,false⟩ (8)) (.node 664081706 (.leaf 664065322 ⟨true,true,true,false,true,true,1,2,1,0,1,1,1,1,1,0,2,2,true,false⟩ (5)) (.leaf 664081706 ⟨true,true,true,false,true,true,1,2,1,0,1,2,1,1,1,0,2,2,true,false⟩ (5)))))) (.node 668046634 (.node 664524074 (.node 664507690 (.leaf 664114474 ⟨true,true,true,false,true,true,1,2,1,0,2,1,1,1,1,0,2,2,true,false⟩ (5)) (.node 664524054 (.leaf 664507690 ⟨true,true,true,false,true,true,1,2,2,0,1,1,1,1,1,0,2,2,true,false⟩ (5)) (.leaf 664524054 ⟨true,true,true,false,true,true,1,2,2,0,1,2,1,1,1,0,1,1,true,false⟩ (2)))) (.node 664556822 (.leaf 664524074 ⟨true,true,true,false,true,true,1,2,2,0,1,2,1,1,1,0,2,2,true,false⟩ (9)) (.node 664556842 (.leaf 664556822 ⟨true,true,true,false,true,true,1,2,2,0,2,1,1,1,1,0,1,1,true,false⟩ (5)) (.leaf 664556842 ⟨true,true,true,false,true,true,1,2,2,0,2,1,1,1,1,0,2,2,true,false⟩ (6))))) (.node 668095766 (.node 668062998 (.leaf 668046634 ⟨true,true,true,false,true,true,2,2,1,0,1,1,1,1,1,0,2,2,true,false⟩ (3)) (.node 668063018 (.leaf 668062998 ⟨true,true,true,false,true,true,2,2,1,0,1,2,1,1,1,0,1,1,true,false⟩ (7)) (.leaf 668063018 ⟨true,true,true,false,true,true,2,2,1,0,1,2,1,1,1,0,2,2,true,false⟩ (8)))) (.node 668489002 (.node 668095786 (.leaf 668095766 ⟨true,true,true,false,true,true,2,2,1,0,2,1,1,1,1,0,1,1,true,false⟩ (3)) (.leaf 668095786 ⟨true,true,true,false,true,true,2,2,1,0,2,1,1,1,1,0,2,2,true,false⟩ (8))) (.node 668505366 (.leaf 668489002 ⟨true,true,true,false,true,true,2,2,2,0,1,1,1,1,1,0,2,2,true,false⟩ (10)) (.leaf 668505366 ⟨true,true,true,false,true,true,2,2,2,0,1,2,1,1,1,0,1,1,true,false⟩ (11))))))) (.node 685068458 (.node 669286486 (.node 669122646 (.node 668538134 (.leaf 668505386 ⟨true,true,true,false,true,true,2,2,2,0,1,2,1,1,1,0,2,2,true,false⟩ (14)) (.node 668538154 (.leaf 668538134 ⟨true,true,true,false,true,true,2,2,2,0,2,1,1,1,1,0,1,1,true,false⟩ (9)) (.leaf 668538154 ⟨true,true,true,false,true,true,2,2,2,0,2,1,1,1,1,0,2,2,true,false⟩ (12)))) (.node 669139030 (.leaf 669122646 ⟨false,false,false,true,true,true,0,0,0,1,2,1,0,0,0,1,1,1,true,false⟩ (-3)) (.node 669270102 (.leaf 669139030 ⟨false,false,false,true,true,true,0,0,0,1,2,2,0,0,0,1,1,1,true,false⟩ (4)) (.leaf 669270102 ⟨false,false,false,true,true,true,0,0,0,2,2,1,0,0,0,1,1,1,true,false⟩ (0))))) (.node 681218218 (.node 681070762 (.leaf 669286486 ⟨false,false,false,true,true,true,0,0,0,2,2,2,0,0,0,1,1,1,true,false⟩ (4)) (.node 681087146 (.leaf 681070762 ⟨true,false,false,true,true,true,0,0,0,1,2,1,1,0,0,2,2,2,true,false⟩ (1)) (.leaf 681087146 ⟨true,false,false,true,true,true,0,0,0,1,2,2,1,0,0,2,2,2,true,false⟩ (0)))) (.node 685052074 (.node 681234602 (.leaf 681218218 ⟨true,false,false,true,true,true,0,0,0,2,2,1,1,0,0,2,2,2,true,false⟩ (1)) (.leaf 681234602 ⟨true,false,false,true,true,true,0,0,0,2,2,2,1,0,0,2,2,2,true,false⟩ (8))) (.node 685068374 (.leaf 685052074 ⟨true,false,false,true,true,true,1,0,0,1,2,1,1,0,0,2,2,2,true,false⟩ (2)) (.leaf 685068374 ⟨true,false,false,true,true,true,1,0,0,1,2,2,1,0,0,1,1,1,true,false⟩ (3)))))) (.node 693028010 (.node 685215830 (.node 685199446 (.leaf 685068458 ⟨true,false,false,true,true,true,1,0,0,1,2,2,1,0,0,2,2,2,true,false⟩ (6)) (.node 685199530 (.leaf 685199446 ⟨true,false,false,true,true,true,1,0,0,2,2,1,1,0,0,1,1,1,true,false⟩ (2)) (.leaf 685199530 ⟨true,false,false,true,true,true,1,0,0,2,2,1,1,0,0,2,2,2,true,false⟩ (5)))) (.node 685215914 (.leaf 685215830 ⟨true,false,false,true,true,true,1,0,0,2,2,2,1,0,0,1,1,1,true,false⟩ (7)) (.node 693011626 (.leaf 685215914 ⟨true,false,false,true,true,true,1,0,0,2,2,2,1,0,0,2,2,2,true,false⟩ (10)) (.leaf 693011626 ⟨false,true,false,true,true,true,0,0,0,1,2,1,0,1,0,2,2,2,true,false⟩ (1))))) (.node 694338730 (.node 693159082 (.leaf 693028010 ⟨false,true,false,true,true,true,0,0,0,1,2,2,0,1,0,2,2,2,true,false⟩ (3)) (.node 693175466 (.leaf 693159082 ⟨false,true,false,true,true,true,0,0,0,2,2,1,0,1,0,2,2,2,true,false⟩ (1)) (.leaf 693175466 ⟨false,true,false,true,true,true,0,0,0,2,2,2,0,1,0,2,2,2,true,false⟩ (7)))) (.node 694355114 (.node 694355030 (.leaf 694338730 ⟨false,true,false,true,true,true,0,1,0,1,2,1,0,1,0,2,2,2,true,false⟩ (2)) (.leaf 694355030 ⟨false,true,false,true,true,true,0,1,0,1,2,2,0,1,0,1,1,1,true,false⟩ (3))) (.node 694486102 (.leaf 694355114 ⟨false,true,false,true,true,true,0,1,0,1,2,2,0,1,0,2,2,2,true,false⟩ (7)) (.leaf 694486102 ⟨false,true,false,true,true,true,0,1,0,2,2,1,0,1,0,1,1,1,true,false⟩ (1))))))))
private def bstChunk9 : StBST := (.node 717504854 (.node 711742634 (.node 710415530 (.node 694502570 (.node 694502486 (.leaf 694486186 ⟨false,true,false,true,true,true,0,1,0,2,2,1,0,1,0,2,2,2,true,false⟩ (4)) (.leaf 694502486 ⟨false,true,false,true,true,true,0,1,0,2,2,2,0,1,0,1,1,1,true,false⟩ (8))) (.node 710268074 (.leaf 694502570 ⟨false,true,false,true,true,true,0,1,0,2,2,2,0,1,0,2,2,2,true,false⟩ (11)) (.node 710284458 (.leaf 710268074 ⟨true,true,false,true,true,true,1,1,0,1,2,1,1,1,0,2,2,2,true,false⟩ (5)) (.leaf 710284458 ⟨true,true,false,true,true,true,1,1,0,1,2,2,1,1,0,2,2,2,true,false⟩ (3))))) (.node 711611478 (.node 710431914 (.leaf 710415530 ⟨true,true,false,true,true,true,1,1,0,2,2,1,1,1,0,2,2,2,true,false⟩ (5)) (.node 711595178 (.leaf 710431914 ⟨true,true,false,true,true,true,1,1,0,2,2,2,1,1,0,2,2,2,true,false⟩ (10)) (.leaf 711595178 ⟨true,true,false,true,true,true,1,2,0,1,2,1,1,1,0,2,2,2,true,false⟩ (5)))) (.node 711611562 (.leaf 711611478 ⟨true,true,false,true,true,true,1,2,0,1,2,2,1,1,0,1,1,1,true,false⟩ (3)) (.node 711742550 (.leaf 711611562 ⟨true,true,false,true,true,true,1,2,0,1,2,2,1,1,0,2,2,2,true,false⟩ (8)) (.leaf 711742550 ⟨true,true,false,true,true,true,1,2,0,2,2,1,1,1,0,1,1,1,true,false⟩ (5)))))) (.node 714265770 (.node 711759018 (.node 711758934 (.leaf 711742634 ⟨true,true,false,true,true,true,1,2,0,2,2,1,1,1,0,2,2,2,true,false⟩ (6)) (.leaf 711758934 ⟨true,true,false,true,true,true,1,2,0,2,2,2,1,1,0,1,1,1,true,false⟩ (9))) (.node 714249386 (.leaf 711759018 ⟨true,true,false,true,true,true,1,2,0,2,2,2,1,1,0,2,2,2,true,false⟩ (12)) (.node 714265686 (.leaf 714249386 ⟨true,true,false,true,true,true,2,1,0,1,2,1,1,1,0,2,2,2,true,false⟩ (5)) (.leaf 714265686 ⟨true,true,false,true,true,true,2,1,0,1,2,2,1,1,0,1,1,1,true,false⟩ (7))))) (.node 714413142 (.node 714396758 (.leaf 714265770 ⟨true,true,false,true,true,true,2,1,0,1,2,2,1,1,0,2,2,2,true,false⟩ (8)) (.node 714396842 (.leaf 714396758 ⟨true,true,false,true,true,true,2,1,0,2,2,1,1,1,0,1,1,1,true,false⟩ (2)) (.leaf 714396842 ⟨true,true,false,true,true,true,2,1,0,2,2,1,1,1,0,2,2,2,true,false⟩ (9)))) (.node 714413226 (.leaf 714413142 ⟨true,true,false,true,true,true,2,1,0,2,2,2,1,1,0,1,1,1,true,false⟩ (11)) (.node 717488470 (.leaf 714413226 ⟨true,true,false,true,true,true,2,1,0,2,2,2,1,1,0,2,2,2,true,false⟩ (14)) (.leaf 717488470 ⟨false,false,true,true,true,true,0,0,1,2,2,1,0,0,1,1,1,1,true,false⟩ (1))))))) (.node 733860522 (.node 729879210 (.node 717947222 (.node 717930838 (.leaf 717504854 ⟨false,false,true,true,true,true,0,0,1,2,2,2,0,0,1,1,1,1,true,false⟩ (3)) (.leaf 717930838 ⟨false,false,true,true,true,true,0,0,2,2,2,1,0,0,1,1,1,1,true,false⟩ (5))) (.node 729436842 (.leaf 717947222 ⟨false,false,true,true,true,true,0,0,2,2,2,2,0,0,1,1,1,1,true,false⟩ (7)) (.node 729453226 (.leaf 729436842 ⟨true,false,true,true,true,true,0,0,1,2,2,1,1,0,2,2,2,2,true,false⟩ (5)) (.leaf 729453226 ⟨true,false,true,true,true,true,0,0,1,2,2,2,1,0,2,2,2,2,true,false⟩ (3))))) (.node 733434198 (.node 729895594 (.leaf 729879210 ⟨true,false,true,true,true,true,0,0,2,2,2,1,1,0,2,2,2,2,true,false⟩ (9)) (.node 733418154 (.leaf 729895594 ⟨true,false,true,true,true,true,0,0,2,2,2,2,1,0,2,2,2,2,true,false⟩ (11)) (.leaf 733418154 ⟨true,false,true,true,true,true,1,0,1,2,2,1,1,0,2,2,2,2,true,false⟩ (6)))) (.node 733434538 (.leaf 733434198 ⟨true,false,true,true,true,true,1,0,1,2,2,2,1,0,1,1,1,1,true,false⟩ (7)) (.node 733860182 (.leaf 733434538 ⟨true,false,true,true,true,true,1,0,1,2,2,2,1,0,2,2,2,2,true,false⟩ (7)) (.leaf 733860182 ⟨true,false,true,true,true,true,1,0,2,2,2,1,1,0,1,1,1,1,true,false⟩ (5)))))) (.node 744473942 (.node 733876906 (.node 733876566 (.leaf 733860522 ⟨true,false,true,true,true,true,1,0,2,2,2,1,1,0,2,2,2,2,true,false⟩ (7)) (.leaf 733876566 ⟨true,false,true,true,true,true,1,0,2,2,2,2,1,0,1,1,1,1,true,false⟩ (8))) (.node 743146838 (.leaf 733876906 ⟨true,false,true,true,true,true,1,0,2,2,2,2,1,0,2,2,2,2,true,false⟩ (11)) (.node 743163222 (.leaf 743146838 ⟨false,true,true,true,true,true,0,1,2,2,2,1,0,1,1,1,1,1,true,false⟩ (5)) (.leaf 743163222 ⟨false,true,true,true,true,true,0,1,2,2,2,2,0,1,1,1,1,1,true,false⟩ (7))))) (.node 760419670 (.node 744490326 (.leaf 744473942 ⟨false,true,true,true,true,true,0,2,2,2,2,1,0,1,1,1,1,1,true,false⟩ (6)) (.node 760403286 (.leaf 744490326 ⟨false,true,true,true,true,true,0,2,2,2,2,2,0,1,1,1,1,1,true,false⟩ (11)) (.leaf 760403286 ⟨true,true,true,true,true,true,1,2,2,2,2,1,1,1,1,1,1,1,true,false⟩ (9)))) (.node 764384598 (.leaf 760419670 ⟨true,true,true,true,true,true,1,2,2,2,2,2,1,1,1,1,1,1,true,false⟩ (7)) (.node 764400982 (.leaf 764384598 ⟨true,true,true,true,true,true,2,2,2,2,2,1,1,1,1,1,1,1,true,false⟩ (7)) (.leaf 764400982 ⟨true,true,true,true,true,true,2,2,2,2,2,2,1,1,1,1,1,1,true,false⟩ (11))))))))

private def fullBST : StBST := (.node 501810314 (.node 264586530 (.node 159994498 bstChunk0 bstChunk1) (.node 335266130 bstChunk2 (.node 442389006 bstChunk3 bstChunk4))) (.node 598606870 (.node 542069382 bstChunk5 bstChunk6) (.node 647251242 bstChunk7 (.node 694486186 bstChunk8 bstChunk9))))

private theorem ok0 : bstAll bstChunk0 (checkRow fullBST) = true := by decide +kernel
private theorem ok1 : bstAll bstChunk1 (checkRow fullBST) = true := by decide +kernel
private theorem ok2 : bstAll bstChunk2 (checkRow fullBST) = true := by decide +kernel
private theorem ok3 : bstAll bstChunk3 (checkRow fullBST) = true := by decide +kernel
private theorem ok4 : bstAll bstChunk4 (checkRow fullBST) = true := by decide +kernel
private theorem ok5 : bstAll bstChunk5 (checkRow fullBST) = true := by decide +kernel
private theorem ok6 : bstAll bstChunk6 (checkRow fullBST) = true := by decide +kernel
private theorem ok7 : bstAll bstChunk7 (checkRow fullBST) = true := by decide +kernel
private theorem ok8 : bstAll bstChunk8 (checkRow fullBST) = true := by decide +kernel
private theorem ok9 : bstAll bstChunk9 (checkRow fullBST) = true := by decide +kernel

private theorem fullBST_ok : bstAll fullBST (checkRow fullBST) = true := by
  conv_lhs => arg 1; unfold fullBST
  simp only [bstAll, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, Bool.and_self]

private theorem init_ok : stLookup fullBST initSt = some 0 := by rfl

private lemma checkRow_sound {s : St} {p : Int} (hs : stLookup fullBST s = some p) :
    isCanonComp s = true ∧ (isValidEnd s = true → p ≤ 11) ∧
    ∀ nm ∈ cols64, ∀ ns, stepFull s nm = some ns →
      ∃ np, stLookup fullBST ns = some np ∧ p + 4 * popCol nm - 15 ≤ np := by
  have hcr := bstLookup_sound fullBST (checkRow fullBST) fullBST_ok (stKey s) s p hs
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hcr
  rcases hcr with ⟨⟨hcanon, hend⟩, hall⟩
  refine ⟨hcanon, fun he => ?_, fun nm hnm ns hstep => ?_⟩
  · rcases hend with hf | hp
    · simp [he] at hf
    · exact hp
  · have hnm_ok := List.all_eq_true.mp hall nm hnm
    rw [hstep] at hnm_ok
    dsimp only at hnm_ok
    cases hlu : stLookup fullBST ns with
    | none => simp [hlu] at hnm_ok
    | some np =>
        rw [hlu] at hnm_ok
        exact ⟨np, rfl, decide_eq_true_eq.mp hnm_ok⟩

/-! ### Graph structure, acyclicity, and prefix invariants -/

private lemma grid_adj_iff {n : ℕ} (u v : Fin 6 × Fin n) :
    (grid n).Adj u v ↔
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨
      ((u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1) ∧ u.1 = v.1) := by
  rw [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]

private lemma adj_col_bound {n : ℕ} {u v : Fin 6 × Fin n} (h : (grid n).Adj u v) :
    u.2.1 ≤ v.2.1 + 1 ∧ v.2.1 ≤ u.2.1 + 1 := by
  rw [grid_adj_iff] at h
  rcases h with ⟨_, heq⟩ | ⟨hcol, _⟩
  · rw [heq]; omega
  · rcases hcol with h | h <;> omega

private lemma cycle_second_edge {V : Type*} {G : SimpleGraph V} {x y : V}
    (h1 : G.Adj x y) (q1 : G.Walk y x) :
    ∃ (z : V) (h2 : G.Adj y z) (q2 : G.Walk z x), q1 = Walk.cons h2 q2 := by
  cases q1 with
  | nil => exact absurd rfl h1.ne
  | cons h2 q2 => exact ⟨_, h2, q2, rfl⟩

private lemma walk_rev_first_edge {V : Type*} {G : SimpleGraph V} {x y z : V}
    (h2 : G.Adj y z) (q2 : G.Walk z x) :
    ∃ (c : V) (hz : G.Adj x c), s(x, c) ∈ (Walk.cons h2 q2).edges ∧ c ∈ (Walk.cons h2 q2).support := by
  induction q2 generalizing y with
  | nil => exact ⟨y, h2.symm, by simp [Sym2.eq_swap], List.mem_cons_self⟩
  | cons h3 q3 ih =>
      obtain ⟨c, hz, he, hs⟩ := ih h3
      exact ⟨c, hz, List.mem_cons_of_mem _ he, List.mem_cons_of_mem _ hs⟩

private lemma snake_acyclic {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S) :
    ((grid n).induce (S : Set (Fin 6 × Fin n))).IsAcyclic := by
  classical
  intro v w hw
  rcases hs with ⟨_, hconn, hdeg, hleaf⟩
  let G := (grid n).induce (S : Set (Fin 6 × Fin n))
  change G.Walk v v at w
  have hw' : w.IsCycle := hw
  have hsupport_deg : ∀ x ∈ w.support,
      ∃ y z, y ∈ w.support ∧ z ∈ w.support ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
    intro x hx
    let q := w.rotate x hx
    have hq : q.IsCycle := hw'.rotate hx
    cases hq_match : q with
    | nil => exact absurd hq_match hq.ne_nil
    | cons h1 q1 =>
        rename_i y1
        obtain ⟨b, h2, q2, hq1_eq⟩ := cycle_second_edge h1 q1
        have hq_cons : (Walk.cons h1 (Walk.cons h2 q2)).IsCycle := by
          rwa [← hq1_eq, ← hq_match]
        rw [Walk.cons_isCycle_iff] at hq_cons
        rcases hq_cons with ⟨_, hnot_edge⟩
        obtain ⟨c, hz, hce_mem, hcs_mem⟩ := walk_rev_first_edge h2 q2
        have hzc_mem_q : c ∈ q.support := by
          have hc3 : c ∈ (Walk.cons h1 (Walk.cons h2 q2)).support := List.mem_cons_of_mem _ hcs_mem
          rwa [← hq1_eq, ← hq_match] at hc3
        have hy1_mem_q : y1 ∈ q.support := by
          have hb3 : y1 ∈ (Walk.cons h1 (Walk.cons h2 q2)).support :=
            List.mem_cons_of_mem _ List.mem_cons_self
          rwa [← hq1_eq, ← hq_match] at hb3
        have hy1_mem : y1 ∈ w.support := (Walk.mem_support_rotate_iff w x hx).mp hy1_mem_q
        have hzc_mem : c ∈ w.support := (Walk.mem_support_rotate_iff w x hx).mp hzc_mem_q
        have hbc : y1 ≠ c := by
          intro hbc_eq
          subst hbc_eq
          exact hnot_edge hce_mem
        exact ⟨y1, c, hy1_mem, hzc_mem, hbc, h1, hz⟩
  have hclosed : ∀ x ∈ w.support, ∀ y, G.Adj x y → y ∈ w.support := by
    intro x hx y hxy
    by_contra hy
    obtain ⟨a, b, ha, hb, hab, hxa, hxb⟩ := hsupport_deg x hx
    have hya : a.1 ≠ y.1 := fun e => hy (Subtype.ext e ▸ ha)
    have hyb : b.1 ≠ y.1 := fun e => hy (Subtype.ext e ▸ hb)
    have hsub : ({a.1, b.1, y.1} : Finset (Fin 6 × Fin n)) ⊆
        S.filter (fun z => (grid n).Adj x.1 z) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨a.2, hxa⟩
      · exact ⟨b.2, hxb⟩
      · exact ⟨y.2, hxy⟩
    have hcard3 : ({a.1, b.1, y.1} : Finset (Fin 6 × Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact fun e => hyb (Finset.mem_singleton.mp e)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hab (Subtype.ext e), hya⟩
    have hle := Finset.card_le_card hsub
    rw [hcard3] at hle
    have hdegx := hdeg x.1 x.2
    rw [← Set.ncard_coe_finset] at hle
    have hset : ((S.filter (fun z => (grid n).Adj x.1 z) : Finset _) : Set _) =
        {z | z ∈ S ∧ (grid n).Adj x.1 z} := by
      ext z; simp
    rw [hset] at hle
    omega
  have hwalk_closed : ∀ {u z : (S : Set (Fin 6 × Fin n))},
      G.Walk u z → u ∈ w.support → z ∈ w.support := by
    intro u z p hu
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)
  obtain ⟨v0, hv0, hdeg0⟩ := hleaf
  have hv0_mem : (⟨v0, hv0⟩ : (S : Set (Fin 6 × Fin n))) ∈ w.support := by
    obtain ⟨p⟩ := hconn v ⟨v0, hv0⟩
    exact hwalk_closed p (Walk.start_mem_support w)
  obtain ⟨a, b, _, _, hab, hxa, hxb⟩ := hsupport_deg ⟨v0, hv0⟩ hv0_mem
  have hsub : ({a.1, b.1} : Finset (Fin 6 × Fin n)) ⊆
      S.filter (fun z => (grid n).Adj v0 z) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter]
    rcases hz with rfl | rfl
    · exact ⟨a.2, hxa⟩
    · exact ⟨b.2, hxb⟩
  have hcard2 : ({a.1, b.1} : Finset (Fin 6 × Fin n)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    exact fun e => hab (Subtype.ext (Finset.mem_singleton.mp e))
  have hle := Finset.card_le_card hsub
  rw [hcard2, ← Set.ncard_coe_finset] at hle
  have hset : ((S.filter (fun z => (grid n).Adj v0 z) : Finset _) : Set _) =
      {z | z ∈ S ∧ (grid n).Adj v0 z} := by
    ext z; simp
  rw [hset] at hle
  omega

private lemma induce_subset_acyclic {V : Type*} {G : SimpleGraph V} {T S : Finset V}
    (hTS : T ⊆ S) (hS : (G.induce (S : Set V)).IsAcyclic) :
    (G.induce (T : Set V)).IsAcyclic := by
  intro v w hw
  let f : (G.induce (T : Set V)) →g (G.induce (S : Set V)) :=
    { toFun := fun x => ⟨x.1, hTS x.2⟩,
       map_rel' := fun h => h }
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext (congr_arg (fun z : (S : Set V) => z.1) h)
  exact hS (w.map f) (hw.map hinj)

private def prefS {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) : Finset (Fin 6 × Fin n) :=
  S.filter (fun v => v.2.1 < c)

private def inS {n : ℕ} (S : Finset (Fin 6 × Fin n)) (r : Fin 6) (c : ℕ) : Bool :=
  if hc : c < n then decide ((r, ⟨c, hc⟩) ∈ S) else false

private lemma inS_lt {n : ℕ} {S : Finset (Fin 6 × Fin n)} {r : Fin 6} {c : ℕ}
    (h : inS S r c = true) : c < n := by
  by_contra hge
  simp [inS, hge] at h

private lemma inS_mem {n : ℕ} {S : Finset (Fin 6 × Fin n)} {r : Fin 6} {c : ℕ}
    (h : inS S r c = true) : (r, ⟨c, inS_lt h⟩) ∈ S := by
  have hc := inS_lt h
  simpa [inS, hc] using h

private lemma mem_inS {n : ℕ} {S : Finset (Fin 6 × Fin n)} {r : Fin 6} {c : ℕ}
    (hc : c < n) (hm : (r, ⟨c, hc⟩) ∈ S) : inS S r c = true := by
  simp [inS, hc, hm]

private def colCode {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) : Nat :=
  ∑ r : Fin 6, if inS S r c then 2 ^ r.1 else 0

private lemma colCode_lt {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) : colCode S c < 64 := by
  unfold colCode
  have hle : ∑ r : Fin 6, (if inS S r c then 2 ^ r.1 else 0) ≤ ∑ r : Fin 6, 2 ^ r.1 :=
    Finset.sum_le_sum fun r _ => by split_ifs <;> simp
  have h63 : ∑ r : Fin 6, 2 ^ r.1 = 63 := by decide
  omega

private lemma colCode_mem_cols64 {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) :
    colCode S c ∈ cols64 := by
  have hlt := colCode_lt S c
  have hmem : colCode S c ∈ List.range 64 := List.mem_range.mpr hlt
  have hcols : cols64 = List.range 64 := by decide
  rwa [hcols]

private lemma mkCol_colCode {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) :
    mkCol (colCode S c) =
      (inS S 0 c, inS S 1 c, inS S 2 c, inS S 3 c, inS S 4 c, inS S 5 c) := by
  unfold mkCol colCode
  rw [Fin.sum_univ_six]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
  cases inS S 0 c <;> cases inS S 1 c <;> cases inS S 2 c <;>
    cases inS S 3 c <;> cases inS S 4 c <;> cases inS S 5 c <;> decide

private lemma colCode_eq_zero_iff {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) :
    colCode S c = 0 ↔ ∀ r : Fin 6, inS S r c = false := by
  unfold colCode
  rw [Fin.sum_univ_six]
  cases h0 : inS S 0 c <;> cases h1 : inS S 1 c <;> cases h2 : inS S 2 c <;>
    cases h3 : inS S 3 c <;> cases h4 : inS S 4 c <;> cases h5 : inS S 5 c <;>
    simp [Fin.forall_fin_succ, h0, h1, h2, h3, h4, h5]

private lemma popCol_colCode {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) (hc : c < n) :
    popCol (colCode S c) = ((S.filter (fun v => v.2.1 = c)).card : Int) := by
  rw [popCol, mkCol_colCode]
  have hcard : (S.filter (fun v => v.2.1 = c)).card =
      ∑ r : Fin 6, b2n (inS S r c) := by
    have hbij : (S.filter (fun v => v.2.1 = c)).card =
        (Finset.univ.filter (fun r : Fin 6 => inS S r c = true)).card := by
      refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_)
        (fun v₁ hv₁ v₂ hv₂ he => ?_) (fun r hr => ?_)
      · rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [inS, hc, ↓reduceDIte, decide_eq_true_eq]
        convert hv.1 using 2
        ext; exact hv.2.symm
      · rw [Finset.mem_filter] at hv₁ hv₂
        exact Prod.ext he (Fin.ext (hv₁.2.trans hv₂.2.symm))
      · rw [Finset.mem_filter] at hr
        simp only [inS, hc, ↓reduceDIte, decide_eq_true_eq] at hr
        exact ⟨(r, ⟨c, hc⟩), Finset.mem_filter.mpr ⟨hr.2, rfl⟩, rfl⟩
    rw [hbij, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases inS S r c <;> simp [b2n]
  rw [hcard, Fin.sum_univ_six]

private lemma prefS_succ {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) :
    (prefS S (c + 1)).card = (prefS S c).card + (S.filter (fun v => v.2.1 = c)).card := by
  have hdisj : Disjoint (prefS S c) (S.filter (fun v => v.2.1 = c)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [prefS, Finset.mem_filter] at hv1
    rw [Finset.mem_filter] at hv2
    omega
  have hunion : prefS S (c + 1) = prefS S c ∪ S.filter (fun v => v.2.1 = c) := by
    ext v
    simp only [prefS, Finset.mem_union, Finset.mem_filter]
    by_cases hv : v ∈ S
    · simp only [hv, true_and, Nat.lt_succ_iff]
      omega
    · simp [hv]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma walk_col_intermediate {n : ℕ} {S : Finset (Fin 6 × Fin n)}
    {u v : (S : Set (Fin 6 × Fin n))}
    (w : ((grid n).induce (S : Set (Fin 6 × Fin n))).Walk u v) (c : ℕ)
    (h1 : u.1.2.1 ≤ c) (h2 : c ≤ v.1.2.1) :
    ∃ x ∈ S, x.2.1 = c := by
  induction w with
  | nil => exact ⟨_, Subtype.prop _, Nat.le_antisymm h1 h2⟩
  | cons hadj p ih =>
      rename_i a b _
      by_cases hb : b.1.2.1 ≤ c
      · exact ih hb h2
      · have hbound : a.1.2.1 ≤ b.1.2.1 + 1 ∧ b.1.2.1 ≤ a.1.2.1 + 1 := adj_col_bound hadj
        have hac : a.1.2.1 = c := by omega
        exact ⟨a.1, a.2, hac⟩

private lemma prefS_empty_col_all {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S)
    {c : ℕ} (hp : (prefS S c).Nonempty) (hem : ∀ r : Fin 6, inS S r c = false) :
    ∀ v ∈ S, v.2.1 < c := by
  intro v hv
  by_contra hvc
  have hle : c ≤ v.2.1 := Nat.le_of_not_lt hvc
  obtain ⟨u, hu⟩ := hp
  rw [prefS, Finset.mem_filter] at hu
  obtain ⟨w⟩ := hs.2.1 ⟨u, hu.1⟩ ⟨v, hv⟩
  obtain ⟨x, hx, hxc⟩ := walk_col_intermediate w c (Nat.le_of_lt hu.2) hle
  have hlt : c < n := hxc ▸ x.2.isLt
  have hin := hem x.1
  simp only [inS, hlt, ↓reduceDIte, decide_eq_false_iff_not] at hin
  apply hin
  convert hx using 2
  ext; exact hxc.symm

private lemma comp_reaches_col {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S)
    {c : ℕ} (hc : c < n) (hc_ne : ∃ r : Fin 6, inS S r c = true)
    {v : Fin 6 × Fin n} (hv : v ∈ prefS S c) :
    ∃ r : Fin 6, ∃ hr : inS S r c = true,
      ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).Reachable
        ⟨v, Finset.mem_coe.mpr (by rw [prefS, Finset.mem_filter] at hv ⊢; exact ⟨hv.1, Nat.lt_succ_of_lt hv.2⟩)⟩
        ⟨(r, ⟨c, hc⟩), Finset.mem_coe.mpr (by
          rw [prefS, Finset.mem_filter]
          exact ⟨inS_mem hr, Nat.lt_succ_self c⟩)⟩ := by
  obtain ⟨r0, hr0⟩ := hc_ne
  have hr0_mem : (r0, ⟨c, hc⟩) ∈ S := inS_mem hr0
  rw [prefS, Finset.mem_filter] at hv
  have hvc : v.2.1 < c := hv.2
  obtain ⟨w⟩ := hs.2.1 ⟨v, hv.1⟩ ⟨(r0, ⟨c, hc⟩), hr0_mem⟩
  have hstep : ∀ {u t : (S : Set (Fin 6 × Fin n))}
      (p : ((grid n).induce (S : Set (Fin 6 × Fin n))).Walk u t)
      (hu_lt : u.1.2.1 < c) (ht_eq : t.1.2.1 = c),
      ∃ r : Fin 6, ∃ hr : inS S r c = true,
        ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).Reachable
          ⟨u.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨u.2, Nat.lt_succ_of_lt hu_lt⟩)⟩
          ⟨(r, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hr, Nat.lt_succ_self c⟩)⟩ := by
    intro u t p hu_lt ht_eq
    induction p with
    | nil => exfalso; omega
    | cons hadj q ih =>
        rename_i a b _
        have hbound : a.1.2.1 ≤ b.1.2.1 + 1 ∧ b.1.2.1 ≤ a.1.2.1 + 1 := adj_col_bound hadj
        by_cases hbc : b.1.2.1 < c
        · obtain ⟨r, hr, hreach⟩ := ih hbc ht_eq
          refine ⟨r, hr, ?_⟩
          have hadj' : ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).Adj
              ⟨a.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨a.2, Nat.lt_succ_of_lt hu_lt⟩)⟩
              ⟨b.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨b.2, Nat.lt_succ_of_lt hbc⟩)⟩ := hadj
          exact (Adj.reachable hadj').trans hreach
        · have hbc_eq : b.1.2.1 = c := by omega
          have hb_eq : (b.1.1, ⟨c, hc⟩) = b.1 := Prod.ext rfl (Fin.ext hbc_eq.symm)
          have hbin : inS S b.1.1 c = true := by
            simp only [inS, hc, ↓reduceDIte, decide_eq_true_eq]
            rw [hb_eq]; exact b.2
          refine ⟨b.1.1, hbin, ?_⟩
          have hadj' : ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).Adj
              ⟨a.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨a.2, Nat.lt_succ_of_lt hu_lt⟩)⟩
              ⟨(b.1.1, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hbin, Nat.lt_succ_self c⟩)⟩ := by
            change (grid n).Adj a.1 (b.1.1, ⟨c, hc⟩)
            rw [hb_eq]; exact hadj
          exact Adj.reachable hadj'
  exact hstep w hvc rfl

/-! ### UF step soundness -/

private lemma walk_adj_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {x y : V} (he : s(x, y) ∈ p.edges) : G.Adj x y := by
  induction p with
  | nil => simp at he
  | cons h q ih =>
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
      · exact ih hmem

private lemma ufRep_get (u : UF) (a b k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ufGet (ufRep u a b) k = if ufGet u k = b then a else ufGet u k := by
  interval_cases k <;> simp [ufGet, ufRep]

private lemma ufRep_eq_iff (u : UF) (ui uj : Nat) (hne : ui ≠ uj) (x y : Nat)
    (hx1 : 1 ≤ x) (hx9 : x ≤ 9) (hy1 : 1 ≤ y) (hy9 : y ≤ 9) :
    ufGet (ufRep u ui uj) x = ufGet (ufRep u ui uj) y ↔
      ufGet u x = ufGet u y ∨ (ufGet u x = ui ∧ ufGet u y = uj) ∨ (ufGet u x = uj ∧ ufGet u y = ui) := by
  rw [ufRep_get u ui uj x hx1 hx9, ufRep_get u ui uj y hy1 hy9]
  by_cases hxu : ufGet u x = uj <;> by_cases hyu : ufGet u y = uj
  · rw [if_pos hxu, if_pos hyu]
    constructor
    · intro _; exact Or.inl (hxu.trans hyu.symm)
    · intro _; rfl
  · rw [if_pos hxu, if_neg hyu]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hxu, h.symm⟩)
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exfalso; exact hyu (hxu ▸ h.symm)
      · exfalso; exact hyu h
      · exact h.symm
  · rw [if_neg hxu, if_pos hyu]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨h, hyu⟩)
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exfalso; exact hxu (hyu ▸ h)
      · exact h
      · exfalso; exact hxu h
  · rw [if_neg hxu, if_neg hyu]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h hyu
      · exact absurd h hxu

private lemma g1_reachable_iff {V : Type*} {G₀ G₁ : SimpleGraph V} (va vb : V)
    (hiff : ∀ x y : V, G₁.Adj x y ↔ G₀.Adj x y ∨ (x = va ∧ y = vb) ∨ (x = vb ∧ y = va))
    (x y : V) :
    G₁.Reachable x y ↔
      G₀.Reachable x y ∨ (G₀.Reachable x va ∧ G₀.Reachable vb y) ∨ (G₀.Reachable x vb ∧ G₀.Reachable va y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | cons hadj q ih =>
        rw [hiff] at hadj
        rcases hadj with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ((Adj.reachable h0).trans h)
          · exact Or.inr (Or.inl ⟨(Adj.reachable h0).trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨(Adj.reachable h0).trans h1, h2⟩)
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h⟩)
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h2⟩)
  · have hG01 : G₀ ≤ G₁ := fun a b h => (hiff a b).mpr (Or.inl h)
    have h1ab : G₁.Reachable va vb := Adj.reachable ((hiff va vb).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h1ba : G₁.Reachable vb va := h1ab.symm
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hG01
    · exact ((h1.mono hG01).trans h1ab).trans (h2.mono hG01)
    · exact ((h1.mono hG01).trans h1ba).trans (h2.mono hG01)

private lemma ufEdge_step {V : Type*} {H G₀ G₁ : SimpleGraph V}
    (hH_acyc : H.IsAcyclic) (hG₀ : G₀ ≤ H)
    {cond : Bool} {u : UF} {i j : Nat} {act : Nat → Option V}
    (hinv : (∀ k, 1 ≤ k → k ≤ 9 → ufGet u k ≠ 0) ∧
      (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
        act a = some va → act b = some vb → (ufGet u a = ufGet u b ↔ G₀.Reachable va vb)))
    (hact : cond = true → ∃ va va' vb vb',
      act i = some va' ∧ act j = some vb' ∧ G₀.Reachable va va' ∧ G₀.Reachable vb vb' ∧
      1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧ H.Adj va vb ∧ ¬ G₀.Adj va vb ∧
      (∀ x y : V, G₁.Adj x y ↔ G₀.Adj x y ∨ (x = va ∧ y = vb) ∨ (x = vb ∧ y = va)))
    (hno_cond : cond = false → G₁ = G₀) :
    ∃ u', ufEdge cond i j (some u) = some u' ∧
      (∀ k, 1 ≤ k → k ≤ 9 → ufGet u' k ≠ 0) ∧
      (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
        act a = some va → act b = some vb → (ufGet u' a = ufGet u' b ↔ G₁.Reachable va vb)) := by
  classical
  by_cases hc : cond = true
  · obtain ⟨va, va', vb, vb', hai, haj, hva, hvb, hi1, hi9, hj1, hj9, hadjH, hnadjG0, hG1_iff⟩ := hact hc
    have hne : ufGet u i ≠ ufGet u j := by
      intro heq
      have hreach' : G₀.Reachable va' vb' :=
        (hinv.2 i j va' vb' hi1 hi9 hj1 hj9 hai haj).mp heq
      have hreach0 : G₀.Reachable va vb := (hva.trans hreach').trans hvb.symm
      obtain ⟨p0⟩ := hreach0
      let path0 := p0.toPath
      have hp0_path : path0.1.IsPath := path0.2
      let pH : H.Walk va vb := path0.1.map (Hom.ofLE hG₀)
      have hpH_path : pH.IsPath := hp0_path.map (fun _ _ h => h)
      have hnot_edge : s(vb, va) ∉ pH.edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he0, heq_e⟩ := List.mem_map.mp he
        induction e using Sym2.ind with
        | _ x y =>
            change s(x, y) = s(vb, va) at heq_e
            rw [heq_e] at he0
            exact hnadjG0 (walk_adj_of_mem_edges path0.1 he0).symm
      have hcyc : (Walk.cons hadjH.symm pH).IsCycle :=
        (Walk.cons_isCycle_iff pH hadjH.symm).mpr ⟨hpH_path, hnot_edge⟩
      exact hH_acyc (Walk.cons hadjH.symm pH) hcyc
    refine ⟨ufRep u (ufGet u i) (ufGet u j), ?_, ?_, ?_⟩
    · simp [ufEdge, hc, hne]
    · intro k hk1 hk9
      rw [ufRep_get u (ufGet u i) (ufGet u j) k hk1 hk9]
      split_ifs
      · exact hinv.1 i hi1 hi9
      · exact hinv.1 k hk1 hk9
    · intro a b vwa vwb ha1 ha9 hb1 hb9 hawa hbwb
      rw [ufRep_eq_iff u (ufGet u i) (ufGet u j) hne a b ha1 ha9 hb1 hb9]
      rw [g1_reachable_iff va vb hG1_iff vwa vwb]
      have h_ab := hinv.2 a b vwa vwb ha1 ha9 hb1 hb9 hawa hbwb
      have h_ai : ufGet u a = ufGet u i ↔ G₀.Reachable vwa va := by
        rw [hinv.2 a i vwa va' ha1 ha9 hi1 hi9 hawa hai]
        exact ⟨fun h => h.trans hva.symm, fun h => h.trans hva⟩
      have h_bj : ufGet u b = ufGet u j ↔ G₀.Reachable vb vwb := by
        rw [hinv.2 b j vwb vb' hb1 hb9 hj1 hj9 hbwb haj]
        exact ⟨fun h => (h.trans hvb.symm).symm, fun h => h.symm.trans hvb⟩
      have h_aj : ufGet u a = ufGet u j ↔ G₀.Reachable vwa vb := by
        rw [hinv.2 a j vwa vb' ha1 ha9 hj1 hj9 hawa haj]
        exact ⟨fun h => h.trans hvb.symm, fun h => h.trans hvb⟩
      have h_bi : ufGet u b = ufGet u i ↔ G₀.Reachable va vwb := by
        rw [hinv.2 b i vwb va' hb1 hb9 hi1 hi9 hbwb hai]
        exact ⟨fun h => (h.trans hva.symm).symm, fun h => h.symm.trans hva⟩
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (h_ab.mp h)
        · exact Or.inr (Or.inl ⟨h_ai.mp h1, h_bj.mp h2⟩)
        · exact Or.inr (Or.inr ⟨h_aj.mp h1, h_bi.mp h2⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (h_ab.mpr h)
        · exact Or.inr (Or.inl ⟨h_ai.mpr h1, h_bj.mpr h2⟩)
        · exact Or.inr (Or.inr ⟨h_aj.mpr h1, h_bi.mpr h2⟩)
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    subst hcf
    rw [hno_cond rfl]
    exact ⟨u, by simp [ufEdge], hinv.1, hinv.2⟩

/-! ### Component relabeling correctness -/

private lemma stepLab_spec (acc : List (Bool × Nat × Nat)) (b : Bool) (l nxt : Nat)
    (hnx : 0 < nxt)
    (hbnd : ∀ p ∈ acc, p.1 = true → 0 < p.2.2 ∧ p.2.2 < nxt)
    (heq : ∀ p ∈ acc, ∀ q ∈ acc, p.1 = true → q.1 = true → (p.2.2 = q.2.2 ↔ p.2.1 = q.2.1)) :
    let res := stepLab acc b l nxt
    let acc' := acc ++ [(b, l, res.1)]
    0 < res.2 ∧
    (∀ p ∈ acc', p.1 = true → 0 < p.2.2 ∧ p.2.2 < res.2) ∧
    (∀ p ∈ acc', ∀ q ∈ acc', p.1 = true → q.1 = true → (p.2.2 = q.2.2 ↔ p.2.1 = q.2.1)) := by
  dsimp only
  unfold stepLab
  by_cases hb : b = true
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfind : acc.find? (fun p => p.1 && p.2.1 == l) with
    | some p =>
        have hpmem := List.mem_of_find?_eq_some hfind
        have hpcond := List.find?_some (p := fun p : Bool × Nat × Nat => p.1 && p.2.1 == l) hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpcond
        have hp_bnd := hbnd p hpmem hpcond.1
        refine ⟨hnx, ?_, ?_⟩
        · intro q hq hqb
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hbnd q hq hqb
          · exact hp_bnd
        · intro x hx y hy hxb hyb
          rw [List.mem_append, List.mem_singleton] at hx hy
          rcases hx with hx | rfl <;> rcases hy with hy | rfl
          · exact heq x hx y hy hxb hyb
          · dsimp only; rw [heq x hx p hpmem hxb hpcond.1, hpcond.2]
          · dsimp only; rw [heq p hpmem y hy hpcond.1 hyb, hpcond.2]
          · simp
    | none =>
        have hnone : ∀ p ∈ acc, p.1 = true → p.2.1 ≠ l := by
          intro p hp hp1 heql
          have h := List.find?_eq_none.mp hfind p hp
          simp [hp1, heql] at h
        refine ⟨Nat.lt_succ_of_lt hnx, ?_, ?_⟩
        · intro q hq hqb
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · have := hbnd q hq hqb; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
          · exact ⟨hnx, Nat.lt_succ_self _⟩
        · intro x hx y hy hxb hyb
          rw [List.mem_append, List.mem_singleton] at hx hy
          rcases hx with hx | rfl <;> rcases hy with hy | rfl
          · exact heq x hx y hy hxb hyb
          · dsimp only
            have := (hbnd x hx hxb).2
            have := hnone x hx hxb
            constructor <;> intro e <;> omega
          · dsimp only
            have := (hbnd y hy hyb).2
            have := hnone y hy hyb
            constructor <;> intro e <;> omega
          · simp
  · have hbf : b = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.not_false, ↓reduceIte]
    refine ⟨hnx, ?_, ?_⟩
    · intro q hq hqb
      rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hbnd q hq hqb
      · simp at hqb
    · intro x hx y hy hxb hyb
      rw [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact heq x hx y hy hxb hyb
      · simp at hyb
      · simp at hxb
      · simp

private lemma canon_labels_eq (n0 n1 n2 n3 n4 n5 : Bool) (l0 l1 l2 l3 l4 l5 : Nat) :
    let p0 := stepLab [] n0 l0 1
    let a0 := [(n0, l0, p0.1)]
    let p1 := stepLab a0 n1 l1 p0.2
    let a1 := a0 ++ [(n1, l1, p1.1)]
    let p2 := stepLab a1 n2 l2 p1.2
    let a2 := a1 ++ [(n2, l2, p2.1)]
    let p3 := stepLab a2 n3 l3 p2.2
    let a3 := a2 ++ [(n3, l3, p3.1)]
    let p4 := stepLab a3 n4 l4 p3.2
    let a4 := a3 ++ [(n4, l4, p4.1)]
    let p5 := stepLab a4 n5 l5 p4.2
    let getN : Fin 6 → Bool | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5
    let getL : Fin 6 → Nat  | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5
    let getR : Fin 6 → Nat  | 0 => p0.1 | 1 => p1.1 | 2 => p2.1 | 3 => p3.1 | 4 => p4.1 | 5 => p5.1
    ∀ a b : Fin 6, getN a = true → getN b = true → (getR a = getR b ↔ getL a = getL b) := by
  dsimp only
  obtain ⟨h0x, h0b, h0e⟩ := stepLab_spec [] n0 l0 1 Nat.one_pos (by simp) (by simp)
  set p0 := stepLab [] n0 l0 1
  set a0 := [(n0, l0, p0.1)]
  have ha0 : a0 = [] ++ [(n0, l0, p0.1)] := rfl
  rw [← ha0] at h0b h0e
  obtain ⟨h1x, h1b, h1e⟩ := stepLab_spec a0 n1 l1 p0.2 h0x h0b h0e
  set p1 := stepLab a0 n1 l1 p0.2
  set a1 := a0 ++ [(n1, l1, p1.1)]
  obtain ⟨h2x, h2b, h2e⟩ := stepLab_spec a1 n2 l2 p1.2 h1x h1b h1e
  set p2 := stepLab a1 n2 l2 p1.2
  set a2 := a1 ++ [(n2, l2, p2.1)]
  obtain ⟨h3x, h3b, h3e⟩ := stepLab_spec a2 n3 l3 p2.2 h2x h2b h2e
  set p3 := stepLab a2 n3 l3 p2.2
  set a3 := a2 ++ [(n3, l3, p3.1)]
  obtain ⟨h4x, h4b, h4e⟩ := stepLab_spec a3 n4 l4 p3.2 h3x h3b h3e
  set p4 := stepLab a3 n4 l4 p3.2
  set a4 := a3 ++ [(n4, l4, p4.1)]
  obtain ⟨_, _, h5e⟩ := stepLab_spec a4 n5 l5 p4.2 h4x h4b h4e
  set p5 := stepLab a4 n5 l5 p4.2
  let getN : Fin 6 → Bool | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5
  let getL : Fin 6 → Nat  | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5
  let getR : Fin 6 → Nat  | 0 => p0.1 | 1 => p1.1 | 2 => p2.1 | 3 => p3.1 | 4 => p4.1 | 5 => p5.1
  have hmem : ∀ i : Fin 6, (getN i, getL i, getR i) ∈ a4 ++ [(n5, l5, p5.1)] := by
    intro i; fin_cases i <;> simp [getN, getL, getR, a4, a3, a2, a1, a0]
  intro a b ha hb
  exact h5e _ (hmem a) _ (hmem b) ha hb

/-! ### Prefix state matching and upper bound -/

section UpperBound
open Classical

private def Matches {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) (s : St) : Prop :=
  isCanonComp s = true ∧
  s.st = decide (prefS S c).Nonempty ∧
  s.en = decide ((prefS S c).Nonempty ∧ (c = 0 ∨ ∀ r : Fin 6, inS S r (c - 1) = false)) ∧
  (∀ r : Fin 6, stMask s r = (decide (0 < c) && inS S r (c - 1))) ∧
  (∀ r : Fin 6, stDeg s r =
    if hm : 0 < c ∧ c - 1 < n then
      if (r, ⟨c - 1, hm.2⟩) ∈ S then
        ((prefS S c).filter (fun w => (grid n).Adj (r, ⟨c - 1, hm.2⟩) w)).card
      else 0
    else 0) ∧
  (∀ r₁ r₂ : Fin 6, ∀ (h1 : inS S r₁ (c - 1) = true) (h2 : inS S r₂ (c - 1) = true)
    (hc0 : 0 < c),
    (stComp s r₁ = stComp s r₂ ↔
      ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))).Reachable
        ⟨(r₁, ⟨c - 1, inS_lt h1⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem h1, Nat.sub_lt hc0 zero_lt_one⟩)⟩
        ⟨(r₂, ⟨c - 1, inS_lt h2⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem h2, Nat.sub_lt hc0 zero_lt_one⟩)⟩))

private lemma matches_init {n : ℕ} (S : Finset (Fin 6 × Fin n)) : Matches S 0 initSt := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initSt, prefS]
  · simp [initSt, prefS]
  · intro r; fin_cases r <;> rfl
  · intro r; fin_cases r <;> rfl
  · intro r₁ r₂ _ _ h0; omega

private lemma isCanonComp_props {s : St} (hc : isCanonComp s = true) :
    maxC s ≤ 3 ∧
    (∀ r : Fin 6, (stComp s r == 0) = !(stMask s r)) ∧
    (1 ≤ maxC s → ∃ r : Fin 6, stMask s r = true ∧ stComp s r = 1) ∧
    (2 ≤ maxC s → ∃ r : Fin 6, stMask s r = true ∧ stComp s r = 2) ∧
    (3 ≤ maxC s → ∃ r : Fin 6, stMask s r = true ∧ stComp s r = 3) := by
  unfold isCanonComp at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmc, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hc1⟩, hc2⟩, hc3⟩
  have hmask : ∀ r : Fin 6, (stComp s r == 0) = !(stMask s r) := by
    intro r
    fin_cases r <;> simp [stComp, stMask, h0, h1, h2, h3, h4, h5]
  refine ⟨hmc, hmask, ?_, ?_, ?_⟩
  · intro hge
    have hc1' : s.c0 = 1 ∨ s.c1 = 1 ∨ s.c2 = 1 ∨ s.c3 = 1 ∨ s.c4 = 1 ∨ s.c5 = 1 := by omega
    rcases hc1' with e | e | e | e | e | e
    · exact ⟨0, by have := h0; simp [e] at this; exact this, e⟩
    · exact ⟨1, by have := h1; simp [e] at this; exact this, e⟩
    · exact ⟨2, by have := h2; simp [e] at this; exact this, e⟩
    · exact ⟨3, by have := h3; simp [e] at this; exact this, e⟩
    · exact ⟨4, by have := h4; simp [e] at this; exact this, e⟩
    · exact ⟨5, by have := h5; simp [e] at this; exact this, e⟩
  · intro hge
    have hc2' : s.c0 = 2 ∨ s.c1 = 2 ∨ s.c2 = 2 ∨ s.c3 = 2 ∨ s.c4 = 2 ∨ s.c5 = 2 := by omega
    rcases hc2' with e | e | e | e | e | e
    · exact ⟨0, by have := h0; simp [e] at this; exact this, e⟩
    · exact ⟨1, by have := h1; simp [e] at this; exact this, e⟩
    · exact ⟨2, by have := h2; simp [e] at this; exact this, e⟩
    · exact ⟨3, by have := h3; simp [e] at this; exact this, e⟩
    · exact ⟨4, by have := h4; simp [e] at this; exact this, e⟩
    · exact ⟨5, by have := h5; simp [e] at this; exact this, e⟩
  · intro hge
    have hc3' : s.c0 = 3 ∨ s.c1 = 3 ∨ s.c2 = 3 ∨ s.c3 = 3 ∨ s.c4 = 3 ∨ s.c5 = 3 := by omega
    rcases hc3' with e | e | e | e | e | e
    · exact ⟨0, by have := h0; simp [e] at this; exact this, e⟩
    · exact ⟨1, by have := h1; simp [e] at this; exact this, e⟩
    · exact ⟨2, by have := h2; simp [e] at this; exact this, e⟩
    · exact ⟨3, by have := h3; simp [e] at this; exact this, e⟩
    · exact ⟨4, by have := h4; simp [e] at this; exact this, e⟩
    · exact ⟨5, by have := h5; simp [e] at this; exact this, e⟩

private lemma old_deg_succ {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) (hc0 : 0 < c) (hc : c < n)
    (r : Fin 6) :
    ((prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c - 1, by omega⟩) w)).card =
      ((prefS S c).filter (fun w => (grid n).Adj (r, ⟨c - 1, by omega⟩) w)).card +
      b2n (inS S r c) := by
  have hsplit : (prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c - 1, by omega⟩) w) =
      (prefS S c).filter (fun w => (grid n).Adj (r, ⟨c - 1, by omega⟩) w) ∪
      (if (r, ⟨c, hc⟩) ∈ S then {(r, ⟨c, hc⟩)} else ∅) := by
    ext w
    simp only [prefS, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hwS, hwc⟩, hadj⟩
      by_cases hlt : w.2.1 < c
      · exact Or.inl ⟨⟨hwS, hlt⟩, hadj⟩
      · right
        have hwc_eq : w.2.1 = c := by omega
        rw [grid_adj_iff] at hadj
        have hwr : w.1 = r := by
          rcases hadj with ⟨_, hcol⟩ | ⟨_, hrow⟩
          · exfalso; have := congr_arg Fin.val hcol; simp at this; omega
          · exact hrow.symm
        have hw_eq : w = (r, ⟨c, hc⟩) := Prod.ext hwr (Fin.ext hwc_eq)
        subst hw_eq
        simp [hwS]
    · rintro (⟨⟨hwS, hwc⟩, hadj⟩ | hif)
      · exact ⟨⟨hwS, Nat.lt_succ_of_lt hwc⟩, hadj⟩
      · split_ifs at hif with hmem
        · rw [Finset.mem_singleton] at hif
          subst hif
          refine ⟨⟨hmem, Nat.lt_succ_self c⟩, ?_⟩
          rw [grid_adj_iff]
          right
          exact ⟨Or.inl (by simp; omega), rfl⟩
        · simp at hif
  have hdisj : Disjoint
      ((prefS S c).filter (fun w => (grid n).Adj (r, ⟨c - 1, by omega⟩) w))
      (if (r, ⟨c, hc⟩) ∈ S then {(r, ⟨c, hc⟩)} else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter, prefS, Finset.mem_filter] at hw1
    split_ifs at hw2 with hmem
    · rw [Finset.mem_singleton] at hw2
      rw [hw2] at hw1
      simp at hw1
    · simp at hw2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hmem <;> simp [inS, hc, hmem, b2n]

private lemma new_deg_succ {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) (hc : c < n) (r : Fin 6) :
    ((prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c, hc⟩) w)).card =
      b2n (decide (0 < c) && inS S r (c - 1)) +
      (if h0 : 0 < r.1 then b2n (inS S ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) r.isLt⟩ c) else 0) +
      (if h5 : r.1 < 5 then b2n (inS S ⟨r.1 + 1, Nat.succ_lt_succ h5⟩ c) else 0) := by
  let A : Finset (Fin 6 × Fin n) :=
    if h0 : 0 < c then
      if hin : inS S r (c - 1) = true then {(r, ⟨c - 1, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) hc⟩)}
      else ∅
    else ∅
  let B : Finset (Fin 6 × Fin n) :=
    if h0 : 0 < r.1 then
      if hin : inS S ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) r.isLt⟩ c = true then
        {(⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) r.isLt⟩, ⟨c, hc⟩)}
      else ∅
    else ∅
  let C : Finset (Fin 6 × Fin n) :=
    if h5 : r.1 < 5 then
      if hin : inS S ⟨r.1 + 1, Nat.succ_lt_succ h5⟩ c = true then
        {(⟨r.1 + 1, Nat.succ_lt_succ h5⟩, ⟨c, hc⟩)}
      else ∅
    else ∅
  have heq : (prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c, hc⟩) w) = A ∪ B ∪ C := by
    ext w
    simp only [prefS, Finset.mem_union, Finset.mem_filter, A, B, C]
    constructor
    · rintro ⟨⟨hwS, hwc⟩, hadj⟩
      rw [grid_adj_iff] at hadj
      dsimp only at hadj
      have hwr6 : w.1.1 < 6 := w.1.isLt
      have hr6 : r.1 < 6 := r.isLt
      rcases hadj with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
      · have hwc_eq : w.2.1 = c := (congr_arg Fin.val hcol).symm
        rcases hrow with hplus | hminus
        · right
          have hr5 : r.1 < 5 := by omega
          have hw_eq : w = (⟨r.1 + 1, Nat.succ_lt_succ hr5⟩, ⟨c, hc⟩) :=
            Prod.ext (Fin.ext hplus.symm) (Fin.ext hwc_eq)
          have hin : inS S ⟨r.1 + 1, Nat.succ_lt_succ hr5⟩ c = true :=
            mem_inS hc (hw_eq ▸ hwS)
          rw [hw_eq]
          simp [hr5, hin]
        · left; right
          have hr0 : 0 < r.1 := by omega
          have hr1_lt : r.1 - 1 < 6 := Nat.lt_trans (Nat.sub_lt hr0 zero_lt_one) hr6
          have hwr1 : r.1 - 1 = w.1.1 := by omega
          have hw_eq : w = (⟨r.1 - 1, hr1_lt⟩, ⟨c, hc⟩) :=
            Prod.ext (Fin.ext hwr1.symm) (Fin.ext hwc_eq)
          have hin : inS S ⟨r.1 - 1, hr1_lt⟩ c = true :=
            mem_inS hc (hw_eq ▸ hwS)
          rw [hw_eq]
          simp [hr0, hin]
      · left; left
        have hc0 : 0 < c := by rcases hcol with h | h <;> omega
        have hwc_eq : w.2.1 = c - 1 := by rcases hcol with h | h <;> omega
        have hc1_lt : c - 1 < n := Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) hc
        have hw_eq : w = (r, ⟨c - 1, hc1_lt⟩) := Prod.ext hrow.symm (Fin.ext hwc_eq)
        have hin : inS S r (c - 1) = true := mem_inS hc1_lt (hw_eq ▸ hwS)
        rw [hw_eq]
        simp [hc0, hin]
    · rintro ((hA | hB) | hC)
      · split_ifs at hA with h0 hin
        · rw [Finset.mem_singleton] at hA; subst hA
          refine ⟨⟨inS_mem hin, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) (Nat.lt_succ_self c)⟩, ?_⟩
          rw [grid_adj_iff]; right; exact ⟨Or.inr (Nat.sub_add_cancel h0), rfl⟩
        · simp at hA
        · simp at hA
      · split_ifs at hB with h0 hin
        · rw [Finset.mem_singleton] at hB; subst hB
          refine ⟨⟨inS_mem hin, Nat.lt_succ_self c⟩, ?_⟩
          rw [grid_adj_iff]; left; exact ⟨Or.inr (Nat.sub_add_cancel h0), rfl⟩
        · simp at hB
        · simp at hB
      · split_ifs at hC with h5 hin
        · rw [Finset.mem_singleton] at hC; subst hC
          refine ⟨⟨inS_mem hin, Nat.lt_succ_self c⟩, ?_⟩
          rw [grid_adj_iff]; left; exact ⟨Or.inl rfl, rfl⟩
        · simp at hC
        · simp at hC
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    dsimp only [A, B] at hw1 hw2
    split_ifs at hw1 with h1a h1b <;> split_ifs at hw2 with h2a h2b
    · rw [Finset.mem_singleton] at hw1 hw2; rw [hw1] at hw2
      have hcol := congr_arg (fun p : Fin 6 × Fin n => p.2.1) hw2; dsimp at hcol; omega
    all_goals simp at hw1 hw2
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    dsimp only [A, B, C] at hw1 hw2
    rw [Finset.mem_union] at hw1
    rcases hw1 with hw1 | hw1
    · split_ifs at hw1 with h1a h1b <;> split_ifs at hw2 with h2a h2b
      · rw [Finset.mem_singleton] at hw1 hw2; rw [hw1] at hw2
        have hcol := congr_arg (fun p : Fin 6 × Fin n => p.2.1) hw2; dsimp at hcol; omega
      all_goals simp at hw1 hw2
    · split_ifs at hw1 with h1a h1b <;> split_ifs at hw2 with h2a h2b
      · rw [Finset.mem_singleton] at hw1 hw2; rw [hw1] at hw2
        have hrow := congr_arg (fun p : Fin 6 × Fin n => p.1.1) hw2; dsimp at hrow; omega
      all_goals simp at hw1 hw2
  rw [heq, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
  have hcA : A.card = b2n (decide (0 < c) && inS S r (c - 1)) := by
    dsimp only [A, b2n]
    split_ifs with h0 hin <;> simp_all [Bool.and_eq_true]
  have hcB : B.card = if h0 : 0 < r.1 then b2n (inS S ⟨r.1 - 1, by omega⟩ c) else 0 := by
    dsimp only [B, b2n]
    split_ifs with h0 hin <;> simp_all
  have hcC : C.card = if h5 : r.1 < 5 then b2n (inS S ⟨r.1 + 1, by omega⟩ c) else 0 := by
    dsimp only [C, b2n]
    split_ifs with h5 hin <;> simp_all
  rw [hcA, hcB, hcC]

private def edgeTag {n : ℕ} (c : ℕ) (u v : Fin 6 × Fin n) : ℕ :=
  if u.2.1 < c ∧ v.2.1 < c then 0
  else if ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1 then u.1.1 + 1
  else if u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 + 1 = v.1.1 then 7 + u.1.1
  else if u.2.1 = c ∧ v.2.1 = c ∧ v.1.1 + 1 = u.1.1 then 7 + v.1.1
  else 100

private lemma edgeTag_symm {n : ℕ} (c : ℕ) (u v : Fin 6 × Fin n) :
    edgeTag c u v = edgeTag c v u := by
  unfold edgeTag
  split_ifs with h1 h2 h3 h4 <;> try rfl
  all_goals
    first
    | omega
    | (simp_all [Fin.ext_iff]; omega)
    | (rcases h2 with ⟨_, hrow⟩; rw [hrow])

private lemma edgeTag_le_eleven {n : ℕ} (c : ℕ) {u v : Fin 6 × Fin n}
    (hu : u.2.1 < c + 1) (hv : v.2.1 < c + 1) (hadj : (grid n).Adj u v) :
    edgeTag c u v ≤ 11 := by
  rw [grid_adj_iff] at hadj
  have hu6 : u.1.1 < 6 := u.1.isLt
  have hv6 : v.1.1 < 6 := v.1.isLt
  unfold edgeTag
  by_cases h1 : u.2.1 < c ∧ v.2.1 < c
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 + 1 = v.1.1
      · simp [h3]; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : u.2.1 = c ∧ v.2.1 = c ∧ v.1.1 + 1 = u.1.1
        · simp [h4]; omega
        · simp only [h4, ↓reduceIte]
          exfalso
          rcases hadj with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
          · have hvc : v.2.1 = u.2.1 := (congr_arg Fin.val hcol).symm
            have huc : u.2.1 = c := by omega
            rcases hrow with hrp | hrm
            · exact h3 ⟨huc, hvc ▸ huc, hrp⟩
            · exact h4 ⟨huc, hvc ▸ huc, hrm⟩
          · have hc2 : (u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c) := by
              rcases hcol with h | h <;> omega
            exact h2 ⟨hc2, hrow⟩

private lemma edgeTag_horiz_eq {n : ℕ} (c : ℕ) {u v : Fin 6 × Fin n}
    (hc1 : u.2.1 + 1 = c) (hc2 : v.2.1 = c) (hrow : u.1 = v.1) :
    edgeTag c u v = u.1.1 + 1 := by
  unfold edgeTag
  have h1 : ¬ (u.2.1 < c ∧ v.2.1 < c) := by omega
  have h2 : ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1 :=
    ⟨Or.inl ⟨hc1, hc2⟩, hrow⟩
  simp [h1, h2]

private lemma edgeTag_horiz_tag_iff {n : ℕ} (c : ℕ) {u v : Fin 6 × Fin n} (r : Fin 6)
    (heq : edgeTag c u v = r.1 + 1) :
    ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = r ∧ v.1 = r := by
  have hr6 : r.1 < 6 := r.isLt
  have hu6 : u.1.1 < 6 := u.1.isLt
  have hv6 : v.1.1 < 6 := v.1.isLt
  unfold edgeTag at heq
  by_cases h1 : u.2.1 < c ∧ v.2.1 < c
  · rw [if_pos h1] at heq; omega
  · rw [if_neg h1] at heq
    by_cases h2 : ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1
    · rw [if_pos h2] at heq
      have hur : u.1 = r := Fin.ext (by omega)
      exact ⟨h2.1, hur, h2.2.symm.trans hur⟩
    · rw [if_neg h2] at heq
      by_cases h3 : u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 + 1 = v.1.1
      · rw [if_pos h3] at heq; omega
      · rw [if_neg h3] at heq
        by_cases h4 : u.2.1 = c ∧ v.2.1 = c ∧ v.1.1 + 1 = u.1.1
        · rw [if_pos h4] at heq; omega
        · rw [if_neg h4] at heq; omega

private lemma edgeTag_vert_eq {n : ℕ} (c : ℕ) {u v : Fin 6 × Fin n}
    (hc1 : u.2.1 = c) (hc2 : v.2.1 = c) (hr : u.1.1 + 1 = v.1.1) :
    edgeTag c u v = 7 + u.1.1 := by
  unfold edgeTag
  have h1 : ¬ (u.2.1 < c ∧ v.2.1 < c) := by omega
  have h2 : ¬ (((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1) := by
    rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ <;> omega
  have h3 : u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 + 1 = v.1.1 := ⟨hc1, hc2, hr⟩
  simp [h1, h2, h3]

private lemma edgeTag_vert_tag_iff {n : ℕ} (c : ℕ) {u v : Fin 6 × Fin n} (r : ℕ) (hr : r < 5)
    (heq : edgeTag c u v = 7 + r) :
    (u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 = r ∧ v.1.1 = r + 1) ∨
    (u.2.1 = c ∧ v.2.1 = c ∧ v.1.1 = r ∧ u.1.1 = r + 1) := by
  have hu6 : u.1.1 < 6 := u.1.isLt
  have hv6 : v.1.1 < 6 := v.1.isLt
  unfold edgeTag at heq
  by_cases h1 : u.2.1 < c ∧ v.2.1 < c
  · rw [if_pos h1] at heq; omega
  · rw [if_neg h1] at heq
    by_cases h2 : ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) ∧ u.1 = v.1
    · rw [if_pos h2] at heq; omega
    · rw [if_neg h2] at heq
      by_cases h3 : u.2.1 = c ∧ v.2.1 = c ∧ u.1.1 + 1 = v.1.1
      · rw [if_pos h3] at heq
        left; exact ⟨h3.1, h3.2.1, by omega, by omega⟩
      · rw [if_neg h3] at heq
        by_cases h4 : u.2.1 = c ∧ v.2.1 = c ∧ v.1.1 + 1 = u.1.1
        · rw [if_pos h4] at heq
          right; exact ⟨h4.1, h4.2.1, by omega, by omega⟩
        · rw [if_neg h4] at heq; omega

private def subGraphK {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c k : ℕ) :
    SimpleGraph (prefS S (c + 1) : Set (Fin 6 × Fin n)) where
  Adj x y := (grid n).Adj x.1 y.1 ∧ edgeTag c x.1 y.1 ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [edgeTag_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => (grid n).loopless.irrefl _ h.1⟩

private lemma subGraphK_le_H {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c k : ℕ) :
    subGraphK S c k ≤ (grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n)) :=
  fun _ _ h => h.1

private lemma subGraphK_mono {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) {j k : ℕ} (h : j ≤ k) :
    subGraphK S c j ≤ subGraphK S c k :=
  fun _ _ hx => ⟨hx.1, Nat.le_trans hx.2 h⟩

private lemma subGraphK_eleven {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) :
    subGraphK S c 11 = (grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n)) := by
  ext x y
  simp only [subGraphK, SimpleGraph.induce_adj]
  constructor
  · exact fun h => h.1
  · intro h
    have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
    have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2
    exact ⟨h, edgeTag_le_eleven c hx hy h⟩

private lemma subGraph0_reachable_iff {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ)
    {a b : Fin 6 × Fin n} (ha : a ∈ prefS S c) (hb : b ∈ prefS S c) :
    (subGraphK S c 0).Reachable
      ⟨a, Finset.mem_coe.mpr (by rw [prefS, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, Nat.lt_succ_of_lt ha.2⟩)⟩
      ⟨b, Finset.mem_coe.mpr (by rw [prefS, Finset.mem_filter] at hb ⊢; exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩)⟩ ↔
    ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))).Reachable
      ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩ := by
  constructor
  · rintro ⟨w⟩
    have hwalk : ∀ {u v : (prefS S (c + 1) : Set (Fin 6 × Fin n))}
        (p : (subGraphK S c 0).Walk u v) (hu : u.1 ∈ prefS S c) (hv : v.1 ∈ prefS S c),
        ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))).Reachable
          ⟨u.1, Finset.mem_coe.mpr hu⟩ ⟨v.1, Finset.mem_coe.mpr hv⟩ := by
      intro u v p hu hv
      induction p with
      | nil => exact Reachable.refl _
      | cons hadj q ih =>
          rename_i x y _
          have htag : edgeTag c x.1 y.1 = 0 := Nat.le_zero.mp hadj.2
          have hyc : y.1.2.1 < c := by
            by_contra hge
            unfold edgeTag at htag
            split_ifs at htag with h1 <;> omega
          have hy_mem : y.1 ∈ prefS S c := by
            rw [prefS, Finset.mem_filter] at hu ⊢
            have hy1 := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1
            exact ⟨hy1, hyc⟩
          exact (Adj.reachable (show ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))).Adj
            ⟨x.1, Finset.mem_coe.mpr (by rw [prefS, Finset.mem_filter] at hu ⊢; exact hu)⟩
            ⟨y.1, Finset.mem_coe.mpr hy_mem⟩ from hadj.1)).trans (ih hy_mem hv)
    exact hwalk w ha hb
  · rintro ⟨w⟩
    let f : ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))) →g subGraphK S c 0 :=
      { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr (by
           have hx := Finset.mem_filter.mp (Finset.mem_coe.mp x.2)
           exact Finset.mem_filter.mpr ⟨hx.1, Nat.lt_succ_of_lt hx.2⟩)⟩,
         map_rel' := by
           intro x y hadj
           refine ⟨hadj, ?_⟩
           have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
           have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2
           unfold edgeTag
           simp [hx, hy] }
    exact ⟨w.map f⟩

private noncomputable def ufAct {n : ℕ} (S : Finset (Fin 6 × Fin n)) (c : ℕ) (hc : c < n) (s : St)
    (hmask : ∀ r : Fin 6, stMask s r = (decide (0 < c) && inS S r (c - 1)))
    (k : Nat) : Option (prefS S (c + 1) : Set (Fin 6 × Fin n)) :=
  if k = 0 then none
  else if k ≤ 3 then
    if hex : ∃ r : Fin 6, stMask s r = true ∧ stComp s r = k then
      let r := Classical.choose hex
      let hr := Classical.choose_spec hex
      have hand : decide (0 < c) = true ∧ inS S r (c - 1) = true :=
        Bool.and_eq_true_iff.mp ((hmask r).symm.trans hr.1)
      have hc0 : 0 < c := of_decide_eq_true hand.1
      have hin : inS S r (c - 1) = true := hand.2
      some ⟨(r, ⟨c - 1, inS_lt hin⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin, Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) (Nat.lt_succ_self c)⟩)⟩
    else none
  else if hk9 : k ≤ 9 then
    let r : Fin 6 := ⟨k - 4, by omega⟩
    if hin : inS S r c = true then
      some ⟨(r, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin, Nat.lt_succ_self c⟩)⟩
    else none
  else none

private lemma stepFull_sound_nonempty_uf {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S)
    {c : ℕ} (hc : c < n) {s : St} (hm : Matches S c s) :
    ∃ u11,
      (some ⟨1, 2, 3, 4, 5, 6, 7, 8, 9⟩ |>
        ufEdge (s.m0 && inS S 0 c) s.c0 4 |> ufEdge (s.m1 && inS S 1 c) s.c1 5 |>
        ufEdge (s.m2 && inS S 2 c) s.c2 6 |> ufEdge (s.m3 && inS S 3 c) s.c3 7 |>
        ufEdge (s.m4 && inS S 4 c) s.c4 8 |> ufEdge (s.m5 && inS S 5 c) s.c5 9 |>
        ufEdge (inS S 0 c && inS S 1 c) 4 5 |> ufEdge (inS S 1 c && inS S 2 c) 5 6 |>
        ufEdge (inS S 2 c && inS S 3 c) 6 7 |> ufEdge (inS S 3 c && inS S 4 c) 7 8 |>
        ufEdge (inS S 4 c && inS S 5 c) 8 9) = some u11 ∧
      (∀ k, 1 ≤ k → k ≤ 9 → ufGet u11 k ≠ 0) ∧
      (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
        ufAct S c hc s hm.2.2.2.1 a = some va → ufAct S c hc s hm.2.2.2.1 b = some vb →
        (ufGet u11 a = ufGet u11 b ↔ (subGraphK S c 11).Reachable va vb)) := by
  rcases hm with ⟨hcanon, _, _, hmask, _, hcomp⟩
  have hS_acyc : ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).IsAcyclic :=
    induce_subset_acyclic (Finset.filter_subset _ _) (snake_acyclic hs)
  let V := (prefS S (c + 1) : Set (Fin 6 × Fin n))
  let H := (grid n).induce V
  let act := ufAct S c hc s hmask
  have hact_old : ∀ (r : Fin 6) (hmr : stMask s r = true),
      ∃ va', act (stComp s r) = some va' ∧
        (subGraphK S c 0).Reachable
          ⟨(r, ⟨c - 1, inS_lt (Bool.and_eq_true_iff.mp ((hmask r).symm.trans hmr)).2⟩),
           Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem (Bool.and_eq_true_iff.mp ((hmask r).symm.trans hmr)).2,
             Nat.lt_trans (Nat.sub_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp ((hmask r).symm.trans hmr)).1) zero_lt_one) (Nat.lt_succ_self c)⟩)⟩
          va' := by
    intro r hmr
    obtain ⟨hmc, hcmask, _, _, _⟩ := isCanonComp_props hcanon
    have hne0 : stComp s r ≠ 0 := by have := hcmask r; simp [hmr] at this; exact this
    have hle3 : stComp s r ≤ 3 := by
      have hrc : stComp s r ≤ maxC s := by fin_cases r <;> simp [stComp, maxC] <;> omega
      omega
    have hex : ∃ r', stMask s r' = true ∧ stComp s r' = stComp s r := ⟨r, hmr, rfl⟩
    have hchoose := Classical.choose_spec hex
    let r' := Classical.choose hex
    have hand1 := Bool.and_eq_true_iff.mp ((hmask r).symm.trans hmr)
    have hand2 := Bool.and_eq_true_iff.mp ((hmask r').symm.trans hchoose.1)
    have hc0 : 0 < c := of_decide_eq_true hand1.1
    have hin1 : inS S r (c - 1) = true := hand1.2
    have hin2 : inS S r' (c - 1) = true := hand2.2
    have hact_eq : act (stComp s r) = some ⟨(r', ⟨c - 1, inS_lt hin2⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin2, Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) (Nat.lt_succ_self c)⟩)⟩ := by
      dsimp only [act, ufAct]
      simp only [hne0, ↓reduceIte, hle3, hex, ↓reduceDIte]
      rfl
    refine ⟨_, hact_eq, ?_⟩
    rw [subGraph0_reachable_iff S c (Finset.mem_filter.mpr ⟨inS_mem hin1, Nat.sub_lt hc0 zero_lt_one⟩)
        (Finset.mem_filter.mpr ⟨inS_mem hin2, Nat.sub_lt hc0 zero_lt_one⟩)]
    exact (hcomp r r' hin1 hin2 hc0).mp hchoose.2.symm
  have hinv0 : (∀ k, 1 ≤ k → k ≤ 9 → ufGet ⟨1,2,3,4,5,6,7,8,9⟩ k ≠ 0) ∧
      (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
        act a = some va → act b = some vb →
        (ufGet ⟨1,2,3,4,5,6,7,8,9⟩ a = ufGet ⟨1,2,3,4,5,6,7,8,9⟩ b ↔ (subGraphK S c 0).Reachable va vb)) := by
    constructor
    · intro k hk1 hk9; interval_cases k <;> decide
    · intro a b va vb ha1 ha9 hb1 hb9 hawa hbwb
      have huf_id : ∀ k, 1 ≤ k → k ≤ 9 → ufGet ⟨1,2,3,4,5,6,7,8,9⟩ k = k := by
        intro k hk1 hk9; interval_cases k <;> rfl
      rw [huf_id a ha1 ha9, huf_id b hb1 hb9]
      by_cases ha3 : a ≤ 3 <;> by_cases hb3 : b ≤ 3
      · have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        dsimp only [act, ufAct] at hawa hbwb
        simp only [ha0, ↓reduceIte, ha3, hb0, hb3] at hawa hbwb
        split_ifs at hawa with hexa <;> simp at hawa
        split_ifs at hbwb with hexb <;> simp at hbwb
        subst hawa; subst hbwb
        have hspec_a := Classical.choose_spec hexa
        have hspec_b := Classical.choose_spec hexb
        have handa := Bool.and_eq_true_iff.mp ((hmask _).symm.trans hspec_a.1)
        have handb := Bool.and_eq_true_iff.mp ((hmask _).symm.trans hspec_b.1)
        have hc0 : 0 < c := of_decide_eq_true handa.1
        rw [subGraph0_reachable_iff S c (Finset.mem_filter.mpr ⟨inS_mem handa.2, Nat.sub_lt hc0 zero_lt_one⟩)
            (Finset.mem_filter.mpr ⟨inS_mem handb.2, Nat.sub_lt hc0 zero_lt_one⟩)]
        have hcomp_eq := hcomp _ _ handa.2 handb.2 hc0
        rw [hspec_a.2, hspec_b.2] at hcomp_eq
        exact hcomp_eq
      · have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        dsimp only [act, ufAct] at hawa hbwb
        simp only [ha0, ↓reduceIte, ha3, hb0, hb3, hb9, ↓reduceDIte] at hawa hbwb
        split_ifs at hawa with hexa <;> simp at hawa
        split_ifs at hbwb with hinb <;> simp at hbwb
        subst hawa; subst hbwb
        constructor
        · intro hab; omega
        · rintro ⟨w⟩
          exfalso
          have hc_lt : ∀ {u v : V} (p : (subGraphK S c 0).Walk u v), u.1.2.1 < c → v.1.2.1 < c := by
            intro u v p hu
            induction p with
            | nil => exact hu
            | cons hadj q ih =>
                rename_i x y _
                have htag := Nat.le_zero.mp hadj.2
                have hyc : y.1.2.1 < c := by
                  by_contra hge; unfold edgeTag at htag; split_ifs at htag <;> omega
                exact ih hyc
          have hspec_a := Classical.choose_spec hexa
          have hc0 : 0 < c := of_decide_eq_true (Bool.and_eq_true_iff.mp ((hmask _).symm.trans hspec_a.1)).1
          have := hc_lt w (by dsimp; exact Nat.sub_lt hc0 zero_lt_one)
          dsimp at this; omega
      · have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        dsimp only [act, ufAct] at hawa hbwb
        simp only [ha0, ↓reduceIte, ha3, ha9, ↓reduceDIte, hb0, hb3] at hawa hbwb
        split_ifs at hawa with hina <;> simp at hawa
        split_ifs at hbwb with hexb <;> simp at hbwb
        subst hawa; subst hbwb
        constructor
        · intro hab; omega
        · rintro ⟨w⟩
          exfalso
          have hc_lt : ∀ {u v : V} (p : (subGraphK S c 0).Walk u v), u.1.2.1 < c → v.1.2.1 < c := by
            intro u v p hu
            induction p with
            | nil => exact hu
            | cons hadj q ih =>
                rename_i x y _
                have htag := Nat.le_zero.mp hadj.2
                have hyc : y.1.2.1 < c := by
                  by_contra hge; unfold edgeTag at htag; split_ifs at htag <;> omega
                exact ih hyc
          have hspec_b := Classical.choose_spec hexb
          have hc0 : 0 < c := of_decide_eq_true (Bool.and_eq_true_iff.mp ((hmask _).symm.trans hspec_b.1)).1
          have := hc_lt w.reverse (by dsimp; exact Nat.sub_lt hc0 zero_lt_one)
          dsimp at this; omega
      · have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        dsimp only [act, ufAct] at hawa hbwb
        simp only [ha0, ↓reduceIte, ha3, ha9, ↓reduceDIte, hb0, hb3, hb9] at hawa hbwb
        split_ifs at hawa with hina <;> simp at hawa
        split_ifs at hbwb with hinb <;> simp at hbwb
        subst hawa; subst hbwb
        constructor
        · intro hab; subst hab; exact Reachable.refl _
        · rintro ⟨w⟩
          have hnil : ∀ {u v : V} (p : (subGraphK S c 0).Walk u v), u.1.2.1 = c → u = v := by
            intro u v p hu
            induction p with
            | nil => rfl
            | cons hadj _ _ =>
                exfalso
                have htag := Nat.le_zero.mp hadj.2
                unfold edgeTag at htag
                split_ifs at htag <;> omega
          have hveq := hnil w rfl
          have hr : a - 4 = b - 4 := congr_arg (fun z : V => z.1.1.1) hveq
          omega
  have h_horiz : ∀ (r : Fin 6) (u : UF)
      (hinv : (∀ k, 1 ≤ k → k ≤ 9 → ufGet u k ≠ 0) ∧
        (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
          act a = some va → act b = some vb → (ufGet u a = ufGet u b ↔ (subGraphK S c r.1).Reachable va vb))),
      ∃ u', ufEdge (stMask s r && inS S r c) (stComp s r) (4 + r.1) (some u) = some u' ∧
        (∀ k, 1 ≤ k → k ≤ 9 → ufGet u' k ≠ 0) ∧
        (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
          act a = some va → act b = some vb → (ufGet u' a = ufGet u' b ↔ (subGraphK S c (r.1 + 1)).Reachable va vb)) := by
    intro r u hinv
    have hr6 : r.1 < 6 := r.isLt
    refine ufEdge_step hS_acyc (subGraphK_le_H S c r.1) hinv ?_ ?_
    · intro hcond
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hmr, hinr⟩
      have hand := Bool.and_eq_true_iff.mp ((hmask r).symm.trans hmr)
      have hc0 : 0 < c := of_decide_eq_true hand.1
      have hin_prev : inS S r (c - 1) = true := hand.2
      obtain ⟨va', hai, hva'⟩ := hact_old r hmr
      have hc1 : c - 1 < n := inS_lt hin_prev
      let va : V := ⟨(r, ⟨c - 1, hc1⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin_prev, Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) (Nat.lt_succ_self c)⟩)⟩
      let vb : V := ⟨(r, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hinr, Nat.lt_succ_self c⟩)⟩
      have hvb_act : act (4 + r.1) = some vb := by
        dsimp only [act, ufAct]
        simp [show 4 + r.1 ≠ 0 by omega, show ¬ (4 + r.1 ≤ 3) by omega, show 4 + r.1 ≤ 9 by omega, hinr, vb]
      have hreach_va : (subGraphK S c r.1).Reachable va va' :=
        hva'.mono (subGraphK_mono S c (Nat.zero_le r.1))
      obtain ⟨hmc, hcmask, _, _, _⟩ := isCanonComp_props hcanon
      have hne0 : stComp s r ≠ 0 := by have := hcmask r; simp [hmr] at this; exact this
      have hle3 : stComp s r ≤ 3 := by
        have hrc : stComp s r ≤ maxC s := by fin_cases r <;> simp [stComp, maxC] <;> omega
        omega
      have hc1_eq : (c - 1) + 1 = c := Nat.sub_add_cancel hc0
      have hadjH : H.Adj va vb := by
        change (grid n).Adj (r, ⟨c - 1, hc1⟩) (r, ⟨c, hc⟩)
        rw [grid_adj_iff]; right; exact ⟨Or.inl hc1_eq, rfl⟩
      have htag : edgeTag c va.1 vb.1 = r.1 + 1 :=
        edgeTag_horiz_eq c hc1_eq rfl rfl
      have hnadj : ¬ (subGraphK S c r.1).Adj va vb := by
        intro h; have := h.2; rw [htag] at this; omega
      refine ⟨va, va', vb, vb, hai, hvb_act, hreach_va, Reachable.refl _,
        Nat.pos_of_ne_zero hne0, by omega, by omega, by omega, hadjH, hnadj, ?_⟩
      intro x y
      simp only [subGraphK]
      constructor
      · rintro ⟨hxy, htag_le⟩
        by_cases hlt : edgeTag c x.1 y.1 ≤ r.1
        · exact Or.inl ⟨hxy, hlt⟩
        · right
          have heq_tag : edgeTag c x.1 y.1 = r.1 + 1 := by omega
          obtain ⟨hcol_eq, hxr, hyr⟩ := edgeTag_horiz_tag_iff c r heq_tag
          rcases hcol_eq with ⟨hxc, hyc⟩ | ⟨hyc, hxc⟩
          · left
            refine ⟨Subtype.ext (Prod.ext hxr (Fin.ext (by dsimp [va]; omega))),
                    Subtype.ext (Prod.ext hyr (Fin.ext hyc))⟩
          · right
            refine ⟨Subtype.ext (Prod.ext hxr (Fin.ext hxc)),
                    Subtype.ext (Prod.ext hyr (Fin.ext (by dsimp [va]; omega)))⟩
      · rintro (⟨hxy, hlt⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, Nat.le_succ_of_le hlt⟩
        · exact ⟨hadjH, by rw [htag]⟩
        · exact ⟨hadjH.symm, by rw [edgeTag_symm, htag]⟩
    · intro hcond
      ext x y
      simp only [subGraphK]
      constructor
      · rintro ⟨hxy, hle⟩
        refine ⟨hxy, ?_⟩
        by_cases heq : edgeTag c x.1 y.1 = r.1 + 1
        · exfalso
          obtain ⟨hcol_eq, hxr, hyr⟩ := edgeTag_horiz_tag_iff c r heq
          have hc0 : 0 < c := by rcases hcol_eq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hc1 : c - 1 < n := Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) hc
          have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).1
          have hyS := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1
          have hmr : stMask s r = true := by
            rw [hmask r]; simp only [hc0, decide_true, Bool.true_and]
            rcases hcol_eq with ⟨hxc, _⟩ | ⟨_, hxc⟩
            · have hxc' : c - 1 = x.1.2.1 := by omega
              have hpt : (r, ⟨c - 1, hc1⟩) = x.1 := Prod.ext hxr.symm (Fin.ext hxc')
              exact mem_inS hc1 (hpt ▸ hxS)
            · have hxc' : c - 1 = y.1.2.1 := by omega
              have hpt : (r, ⟨c - 1, hc1⟩) = y.1 := Prod.ext hyr.symm (Fin.ext hxc')
              exact mem_inS hc1 (hpt ▸ hyS)
          have hinr : inS S r c = true := by
            rcases hcol_eq with ⟨_, hyc⟩ | ⟨_, hxc⟩
            · have hpt : (r, ⟨c, hc⟩) = y.1 := Prod.ext hyr.symm (Fin.ext hyc.symm)
              exact mem_inS hc (hpt ▸ hyS)
            · have hpt : (r, ⟨c, hc⟩) = x.1 := Prod.ext hxr.symm (Fin.ext hxc.symm)
              exact mem_inS hc (hpt ▸ hxS)
          simp [hmr, hinr] at hcond
        · omega
      · rintro ⟨hxy, hlt⟩; exact ⟨hxy, Nat.le_succ_of_le hlt⟩
  have h_vert : ∀ (r : Nat) (hr : r < 5) (u : UF)
      (hinv : (∀ k, 1 ≤ k → k ≤ 9 → ufGet u k ≠ 0) ∧
        (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
          act a = some va → act b = some vb → (ufGet u a = ufGet u b ↔ (subGraphK S c (6 + r)).Reachable va vb))),
      ∃ u', ufEdge (inS S ⟨r, by omega⟩ c && inS S ⟨r + 1, by omega⟩ c) (4 + r) (5 + r) (some u) = some u' ∧
        (∀ k, 1 ≤ k → k ≤ 9 → ufGet u' k ≠ 0) ∧
        (∀ a b va vb, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 →
          act a = some va → act b = some vb → (ufGet u' a = ufGet u' b ↔ (subGraphK S c (7 + r)).Reachable va vb)) := by
    intro r hr u hinv
    refine ufEdge_step hS_acyc (subGraphK_le_H S c (6 + r)) hinv ?_ ?_
    · intro hcond
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hin1, hin2⟩
      let r1 : Fin 6 := ⟨r, by omega⟩
      let r2 : Fin 6 := ⟨r + 1, by omega⟩
      let va : V := ⟨(r1, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin1, Nat.lt_succ_self c⟩)⟩
      let vb : V := ⟨(r2, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin2, Nat.lt_succ_self c⟩)⟩
      have hva_act : act (4 + r) = some va := by
        dsimp only [act, ufAct]
        simp only [show 4 + r ≠ 0 by omega, ↓reduceIte, show ¬ (4 + r ≤ 3) by omega, ↓reduceDIte,
          show 4 + r ≤ 9 by omega]
        have hidx : (⟨4 + r - 4, by omega⟩ : Fin 6) = r1 := Fin.ext (by simp [r1])
        split_ifs with hin
        · exact congrArg some (Subtype.ext (Prod.ext hidx rfl))
        · exfalso; exact hin (by rw [hidx]; exact hin1)
      have hvb_act : act (5 + r) = some vb := by
        dsimp only [act, ufAct]
        simp only [show 5 + r ≠ 0 by omega, ↓reduceIte, show ¬ (5 + r ≤ 3) by omega, ↓reduceDIte,
          show 5 + r ≤ 9 by omega]
        have hidx : (⟨5 + r - 4, by omega⟩ : Fin 6) = r2 := Fin.ext (by simp [r2]; omega)
        split_ifs with hin
        · exact congrArg some (Subtype.ext (Prod.ext hidx rfl))
        · exfalso; exact hin (by rw [hidx]; exact hin2)
      have hadjH : H.Adj va vb := by
        change (grid n).Adj (r1, ⟨c, hc⟩) (r2, ⟨c, hc⟩)
        rw [grid_adj_iff]; left; exact ⟨Or.inl (by simp [r1, r2]), rfl⟩
      have htag : edgeTag c va.1 vb.1 = 7 + r :=
        edgeTag_vert_eq c rfl rfl (rfl : r + 1 = r + 1)
      have hnadj : ¬ (subGraphK S c (6 + r)).Adj va vb := by
        intro h; have := h.2; rw [htag] at this; omega
      refine ⟨va, va, vb, vb, hva_act, hvb_act, Reachable.refl _, Reachable.refl _,
        by omega, by omega, by omega, by omega, hadjH, hnadj, ?_⟩
      intro x y
      simp only [subGraphK]
      constructor
      · rintro ⟨hxy, htag_le⟩
        by_cases hlt : edgeTag c x.1 y.1 ≤ 6 + r
        · exact Or.inl ⟨hxy, hlt⟩
        · right
          have heq_tag : edgeTag c x.1 y.1 = 7 + r := by omega
          rcases edgeTag_vert_tag_iff c r hr heq_tag with ⟨hxc, hyc, hxr, hyr⟩ | ⟨hxc, hyc, hyr, hxr⟩
          · left
            refine ⟨Subtype.ext (Prod.ext (Fin.ext hxr) (Fin.ext hxc)),
                    Subtype.ext (Prod.ext (Fin.ext hyr) (Fin.ext hyc))⟩
          · right
            refine ⟨Subtype.ext (Prod.ext (Fin.ext hxr) (Fin.ext hxc)),
                    Subtype.ext (Prod.ext (Fin.ext hyr) (Fin.ext hyc))⟩
      · rintro (⟨hxy, hlt⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, by omega⟩
        · exact ⟨hadjH, by rw [htag]⟩
        · exact ⟨hadjH.symm, by rw [edgeTag_symm, htag]⟩
    · intro hcond
      ext x y
      simp only [subGraphK]
      constructor
      · rintro ⟨hxy, hle⟩
        refine ⟨hxy, ?_⟩
        by_cases heq : edgeTag c x.1 y.1 = 7 + r
        · exfalso
          have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).1
          have hyS := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1
          rcases edgeTag_vert_tag_iff c r hr heq with ⟨hxc, hyc, hxr, hyr⟩ | ⟨hxc, hyc, hyr, hxr⟩
          · have hpt1 : ((⟨r, by omega⟩ : Fin 6), ⟨c, hc⟩) = x.1 :=
              Prod.ext (Fin.ext hxr.symm) (Fin.ext hxc.symm)
            have hpt2 : ((⟨r + 1, by omega⟩ : Fin 6), ⟨c, hc⟩) = y.1 :=
              Prod.ext (Fin.ext hyr.symm) (Fin.ext hyc.symm)
            have h1in : inS S ⟨r, by omega⟩ c = true := mem_inS hc (hpt1 ▸ hxS)
            have h2in : inS S ⟨r + 1, by omega⟩ c = true := mem_inS hc (hpt2 ▸ hyS)
            simp [h1in, h2in] at hcond
          · have hpt1 : ((⟨r, by omega⟩ : Fin 6), ⟨c, hc⟩) = y.1 :=
              Prod.ext (Fin.ext hyr.symm) (Fin.ext hyc.symm)
            have hpt2 : ((⟨r + 1, by omega⟩ : Fin 6), ⟨c, hc⟩) = x.1 :=
              Prod.ext (Fin.ext hxr.symm) (Fin.ext hxc.symm)
            have h1in : inS S ⟨r, by omega⟩ c = true := mem_inS hc (hpt1 ▸ hyS)
            have h2in : inS S ⟨r + 1, by omega⟩ c = true := mem_inS hc (hpt2 ▸ hxS)
            simp [h1in, h2in] at hcond
        · omega
      · rintro ⟨hxy, hlt⟩; exact ⟨hxy, by omega⟩
  obtain ⟨u1, hu1, hinv1⟩ := h_horiz 0 ⟨1,2,3,4,5,6,7,8,9⟩ hinv0
  obtain ⟨u2, hu2, hinv2⟩ := h_horiz 1 u1 hinv1
  obtain ⟨u3, hu3, hinv3⟩ := h_horiz 2 u2 hinv2
  obtain ⟨u4, hu4, hinv4⟩ := h_horiz 3 u3 hinv3
  obtain ⟨u5, hu5, hinv5⟩ := h_horiz 4 u4 hinv4
  obtain ⟨u6, hu6, hinv6⟩ := h_horiz 5 u5 hinv5
  obtain ⟨u7, hu7, hinv7⟩ := h_vert 0 (by omega) u6 hinv6
  obtain ⟨u8, hu8, hinv8⟩ := h_vert 1 (by omega) u7 hinv7
  obtain ⟨u9, hu9, hinv9⟩ := h_vert 2 (by omega) u8 hinv8
  obtain ⟨u10, hu10, hinv10⟩ := h_vert 3 (by omega) u9 hinv9
  obtain ⟨u11, hu11, hinv11⟩ := h_vert 4 (by omega) u10 hinv10
  refine ⟨u11, ?_, hinv11.1, hinv11.2⟩
  have hu1' : ufEdge (s.m0 && inS S 0 c) s.c0 4 (some ⟨1,2,3,4,5,6,7,8,9⟩) = some u1 := hu1
  have hu2' : ufEdge (s.m1 && inS S 1 c) s.c1 5 (some u1) = some u2 := hu2
  have hu3' : ufEdge (s.m2 && inS S 2 c) s.c2 6 (some u2) = some u3 := hu3
  have hu4' : ufEdge (s.m3 && inS S 3 c) s.c3 7 (some u3) = some u4 := hu4
  have hu5' : ufEdge (s.m4 && inS S 4 c) s.c4 8 (some u4) = some u5 := hu5
  have hu6' : ufEdge (s.m5 && inS S 5 c) s.c5 9 (some u5) = some u6 := hu6
  have hu7' : ufEdge (inS S 0 c && inS S 1 c) 4 5 (some u6) = some u7 := hu7
  have hu8' : ufEdge (inS S 1 c && inS S 2 c) 5 6 (some u7) = some u8 := hu8
  have hu9' : ufEdge (inS S 2 c && inS S 3 c) 6 7 (some u8) = some u9 := hu9
  have hu10' : ufEdge (inS S 3 c && inS S 4 c) 7 8 (some u9) = some u10 := hu10
  have hu11' : ufEdge (inS S 4 c && inS S 5 c) 8 9 (some u10) = some u11 := hu11
  rw [hu1', hu2', hu3', hu4', hu5', hu6', hu7', hu8', hu9', hu10', hu11']

private lemma stepFull_sound {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S)
    {c : ℕ} {s : St} {p : Int} (hm : Matches S c s) (hlu : stLookup fullBST s = some p)
    (hc : c < n) :
    ∃ s', stepFull s (colCode S c) = some s' ∧ Matches S (c + 1) s' := by
  rcases hm with ⟨hcanon, hst, hen, hmask, hdeg, hcomp⟩
  have hS_acyc : ((grid n).induce (prefS S (c + 1) : Set (Fin 6 × Fin n))).IsAcyclic :=
    induce_subset_acyclic (Finset.filter_subset _ _) (snake_acyclic hs)
  by_cases hs_en : s.en = true
  · have hen_prop : (prefS S c).Nonempty ∧ (c = 0 ∨ ∀ r : Fin 6, inS S r (c - 1) = false) := by
      simpa [hs_en] using hen.symm
    have hc0 : 0 < c := by
      by_contra h0
      have heq : c = 0 := Nat.eq_zero_of_not_pos h0
      subst heq
      obtain ⟨v, hv⟩ := hen_prop.1
      rw [prefS, Finset.mem_filter] at hv
      omega
    have hem_prev : ∀ r : Fin 6, inS S r (c - 1) = false := by
      rcases hen_prop.2 with h0 | h; omega; exact h
    have hp_prev : (prefS S (c - 1)).Nonempty := by
      obtain ⟨v, hv⟩ := hen_prop.1
      rw [prefS, Finset.mem_filter] at hv
      refine ⟨v, Finset.mem_filter.mpr ⟨hv.1, ?_⟩⟩
      by_contra hge
      have hvc : v.2.1 = c - 1 := by omega
      have hlt : c - 1 < n := by omega
      have hin := hem_prev v.1
      simp only [inS, hlt, ↓reduceDIte, decide_eq_false_iff_not] at hin
      apply hin
      convert hv.1 using 2; ext; exact hvc.symm
    have hall : ∀ v ∈ S, v.2.1 < c - 1 := prefS_empty_col_all hs hp_prev hem_prev
    have hcur_em : ∀ r : Fin 6, inS S r c = false := by
      intro r
      simp only [inS, hc, ↓reduceDIte, decide_eq_false_iff_not]
      intro hmem
      have := hall _ hmem
      simp at this
      omega
    have hcode : colCode S c = 0 := (colCode_eq_zero_iff S c).mpr hcur_em
    refine ⟨endSt, ?_, ?_⟩
    · simp [stepFull, hs_en, hcode]
    · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
      · have hne : (prefS S (c + 1)).Nonempty := by
          obtain ⟨v, hv⟩ := hen_prop.1
          rw [prefS, Finset.mem_filter] at hv
          exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, Nat.lt_succ_of_lt hv.2⟩⟩
        simp [endSt, hne]
      · have hne : (prefS S (c + 1)).Nonempty := by
          obtain ⟨v, hv⟩ := hen_prop.1
          rw [prefS, Finset.mem_filter] at hv
          exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, Nat.lt_succ_of_lt hv.2⟩⟩
        simp [endSt, hne, hcur_em]
      · intro r; fin_cases r <;> simp [stMask, endSt, hcur_em]
      · intro r
        simp only [stDeg, endSt, Nat.pos_of_ne_zero (Nat.succ_ne_zero c), Nat.add_sub_cancel, hc, and_self, ↓reduceDIte]
        split_ifs with hmem
        · exfalso; have := hall _ hmem; dsimp at this; omega
        · fin_cases r <;> rfl
      · intro r₁ r₂ h1 _ _
        simp [hcur_em r₁] at h1
  · have hs_enf : s.en = false := Bool.eq_false_iff.mpr hs_en
    by_cases hcode : colCode S c = 0
    · have hcur_em : ∀ r : Fin 6, inS S r c = false := (colCode_eq_zero_iff S c).mp hcode
      by_cases hs_st : s.st = false
      · have hpref_em : ¬ (prefS S c).Nonempty := by
          intro hne
          have : s.st = true := by simpa using hst.trans (decide_eq_true hne)
          simp_all
        have hpref1_em : ¬ (prefS S (c + 1)).Nonempty := by
          intro ⟨v, hv⟩
          rw [prefS, Finset.mem_filter] at hv
          by_cases hlt : v.2.1 < c
          · exact hpref_em ⟨v, Finset.mem_filter.mpr ⟨hv.1, hlt⟩⟩
          · have hvc : v.2.1 = c := by omega
            have hin := hcur_em v.1
            simp only [inS, hc, ↓reduceDIte, decide_eq_false_iff_not] at hin
            apply hin
            convert hv.1 using 2; ext; exact hvc.symm
        refine ⟨s, ?_, ?_⟩
        · simp [stepFull, hs_enf, hcode, hs_st]
        · refine ⟨hcanon, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hs_st, hpref1_em]
          · simp [hs_enf, hpref1_em]
          · intro r
            have hm0 := hmask r
            have hfalse : stMask s r = false := by
              by_cases hc0 : 0 < c
              · simp only [hc0, decide_true, Bool.true_and] at hm0
                rw [hm0]
                by_contra ht
                have ht' := Bool.eq_true_of_not_eq_false ht
                exact hpref_em ⟨(r, ⟨c - 1, inS_lt ht'⟩), Finset.mem_filter.mpr ⟨inS_mem ht', Nat.sub_lt hc0 zero_lt_one⟩⟩
              · simp [hc0] at hm0; exact hm0
            simp [hfalse, hcur_em r]
          · intro r
            have hnot1 : (r, ⟨c, hc⟩) ∉ S := fun hmem => by
              have := hcur_em r; simp [inS, hc, hmem] at this
            have hd := hdeg r
            have hs0 : stDeg s r = 0 := by
              split_ifs at hd with hm1 hm2
              · exfalso
                exact hpref_em ⟨(r, ⟨c - 1, hm1.2⟩), Finset.mem_filter.mpr ⟨hm2, Nat.sub_lt hm1.1 zero_lt_one⟩⟩
              · exact hd
              · exact hd
            simp only [Nat.pos_of_ne_zero (Nat.succ_ne_zero c), Nat.add_sub_cancel, hc, and_self, ↓reduceDIte]
            split_ifs with hmem
            · exact absurd hmem hnot1
            · exact hs0
          · intro r₁ r₂ h1 _ _
            simp [hcur_em r₁] at h1
      · have hs_stt : s.st = true := Bool.eq_true_of_not_eq_false hs_st
        have hpref_ne : (prefS S c).Nonempty := by
          simpa [hs_stt] using hst.symm
        have hall : ∀ v ∈ S, v.2.1 < c := prefS_empty_col_all hs hpref_ne hcur_em
        have hc0 : 0 < c := by
          obtain ⟨v, hv⟩ := hpref_ne
          rw [prefS, Finset.mem_filter] at hv; omega
        have hpref_eq : prefS S c = S := by
          ext v; simp only [prefS, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hall v h⟩⟩
        have hmc1 : maxC s ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ maxC s := by omega
          obtain ⟨_, _, hc1, hc2, _⟩ := isCanonComp_props hcanon
          obtain ⟨r1, hm1, hcomp1⟩ := hc1 (by omega)
          obtain ⟨r2, hm2, hcomp2⟩ := hc2 hge2
          have hin1 : inS S r1 (c - 1) = true := by
            have := hmask r1; simp [hc0, hm1] at this; exact this
          have hin2 : inS S r2 (c - 1) = true := by
            have := hmask r2; simp [hc0, hm2] at this; exact this
          have hreach : ((grid n).induce (prefS S c : Set (Fin 6 × Fin n))).Reachable
              ⟨(r1, ⟨c - 1, inS_lt hin1⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin1, Nat.sub_lt hc0 zero_lt_one⟩)⟩
              ⟨(r2, ⟨c - 1, inS_lt hin2⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin2, Nat.sub_lt hc0 zero_lt_one⟩)⟩ := by
            convert hs.2.1
              ⟨(r1, ⟨c - 1, inS_lt hin1⟩), inS_mem hin1⟩
              ⟨(r2, ⟨c - 1, inS_lt hin2⟩), inS_mem hin2⟩
          have heq := (hcomp r1 r2 hin1 hin2 hc0).mpr hreach
          omega
        refine ⟨endSt, ?_, ?_⟩
        · simp [stepFull, hs_enf, hcode, hs_stt, hmc1]
        · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
          · have hne : (prefS S (c + 1)).Nonempty := by
              obtain ⟨v, hv⟩ := hpref_ne
              rw [prefS, Finset.mem_filter] at hv
              exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, Nat.lt_succ_of_lt hv.2⟩⟩
            simp [endSt, hne]
          · have hne : (prefS S (c + 1)).Nonempty := by
              obtain ⟨v, hv⟩ := hpref_ne
              rw [prefS, Finset.mem_filter] at hv
              exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, Nat.lt_succ_of_lt hv.2⟩⟩
            simp [endSt, hne, hcur_em]
          · intro r; fin_cases r <;> simp [stMask, endSt, hcur_em]
          · intro r
            simp only [stDeg, endSt, Nat.pos_of_ne_zero (Nat.succ_ne_zero c), Nat.add_sub_cancel, hc, and_self, ↓reduceDIte]
            split_ifs with hmem
            · exfalso; have := hall _ hmem; dsimp at this; omega
            · fin_cases r <;> rfl
          · intro r₁ r₂ h1 _ _
            simp [hcur_em r₁] at h1
    · -- Nonempty column `c`: full UF + canonicalization transition
      have hc_ne : ∃ r : Fin 6, inS S r c = true := by
        by_contra hall_f
        push_neg at hall_f
        have hall_f' : ∀ r : Fin 6, inS S r c = false := fun r => Bool.eq_false_iff.mpr (hall_f r)
        exact hcode ((colCode_eq_zero_iff S c).mpr hall_f')
      have hnot_gap : (s.st && !(s.m0 || s.m1 || s.m2 || s.m3 || s.m4 || s.m5)) = false := by
        by_cases hs_st : s.st = true
        · simp only [hs_st, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true]
          have hpref_ne : (prefS S c).Nonempty := by simpa [hs_st] using hst.symm
          have hc0 : 0 < c := by
            obtain ⟨v, hv⟩ := hpref_ne
            rw [prefS, Finset.mem_filter] at hv; omega
          by_contra hall_m
          have hm_f : ∀ r : Fin 6, stMask s r = false := by
            intro r; fin_cases r <;> simp_all [stMask]
          have hin_f : ∀ r : Fin 6, inS S r (c - 1) = false := by
            intro r; have := hmask r; simp [hc0, hm_f r] at this; exact this
          have hp_prev : (prefS S (c - 1)).Nonempty := by
            obtain ⟨v, hv⟩ := hpref_ne
            rw [prefS, Finset.mem_filter] at hv
            refine ⟨v, Finset.mem_filter.mpr ⟨hv.1, ?_⟩⟩
            by_contra hge
            have hvc : v.2.1 = c - 1 := by omega
            have hin := hin_f v.1
            simp only [inS, show c - 1 < n by omega, ↓reduceDIte, decide_eq_false_iff_not] at hin
            apply hin; convert hv.1 using 2; ext; exact hvc.symm
          have hall := prefS_empty_col_all hs hp_prev hin_f
          obtain ⟨r0, hr0⟩ := hc_ne
          have := hall _ (inS_mem hr0)
          simp at this; omega
        · simp [Bool.eq_false_iff.mpr hs_st]
      have hmcol := mkCol_colCode S c
      have hold_deg_ok : ∀ r : Fin 6, ¬ (stMask s r = true ∧ stDeg s r + b2n (inS S r c) > 2) := by
        intro r ⟨hmr, hgt⟩
        have hc0 : 0 < c := by
          have := hmask r; simp [hmr] at this; exact this.1
        have hinr : inS S r (c - 1) = true := by
          have := hmask r; simp [hmr] at this; exact this.2
        have hmS : (r, ⟨c - 1, Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) hc⟩) ∈ S := inS_mem hinr
        have hc1 : c - 1 < n := Nat.lt_trans (Nat.sub_lt hc0 zero_lt_one) hc
        have hdr : stDeg s r = ((prefS S c).filter (fun w => (grid n).Adj (r, ⟨c - 1, hc1⟩) w)).card := by
          have := hdeg r
          simp only [hc0, hc1, and_self, ↓reduceDIte] at this
          split_ifs at this with hmem
          · exact this
          · exact absurd hmS hmem
        have hsucc := old_deg_succ S c hc0 hc r
        rw [← hdr] at hsucc
        let F : Finset (Fin 6 × Fin n) := S.filter (fun w => (grid n).Adj (r, ⟨c - 1, hc1⟩) w)
        have hsub : (prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c - 1, hc1⟩) w) ⊆ F :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hdeg_s := hs.2.2.1 (r, ⟨c - 1, hc1⟩) hmS
        have hset : (F : Set (Fin 6 × Fin n)) = {w | w ∈ S ∧ (grid n).Adj (r, ⟨c - 1, hc1⟩) w} := by
          ext w; simp [F]
        have hcard_F : F.card ≤ 2 := by
          rw [← Set.ncard_coe_finset F, hset]
          exact hdeg_s
        have hcard_le := le_trans (Finset.card_le_card hsub) hcard_F
        omega
      have hold_bool_f :
          ((s.m0 && s.d0 + b2n (inS S 0 c) > 2) || (s.m1 && s.d1 + b2n (inS S 1 c) > 2) ||
           (s.m2 && s.d2 + b2n (inS S 2 c) > 2) || (s.m3 && s.d3 + b2n (inS S 3 c) > 2) ||
           (s.m4 && s.d4 + b2n (inS S 4 c) > 2) || (s.m5 && s.d5 + b2n (inS S 5 c) > 2)) = false := by
        have aux : ∀ r : Fin 6, (stMask s r && decide (stDeg s r + b2n (inS S r c) > 2)) = false := by
          intro r
          cases h : stMask s r with
          | false => simp
          | true =>
              simp only [Bool.true_and, decide_eq_false_iff_not, not_lt]
              exact Nat.le_of_not_lt (fun g => hold_deg_ok r ⟨h, g⟩)
        simpa only [Bool.or_eq_false_eq_eq_false_and_eq_false] using
          ⟨⟨⟨⟨⟨aux 0, aux 1⟩, aux 2⟩, aux 3⟩, aux 4⟩, aux 5⟩
      -- New column degrees
      let nd (r : Fin 6) : Nat :=
        if inS S r c then
          b2n (stMask s r) +
          (if h0 : 0 < r.1 then b2n (inS S ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt h0 zero_lt_one) r.isLt⟩ c) else 0) +
          (if h5 : r.1 < 5 then b2n (inS S ⟨r.1 + 1, Nat.succ_lt_succ h5⟩ c) else 0)
        else 0
      have hnd_eq : ∀ r : Fin 6, nd r =
          if inS S r c then ((prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c, hc⟩) w)).card else 0 := by
        intro r
        dsimp only [nd]
        by_cases hin : inS S r c = true
        · rw [if_pos hin, if_pos hin, new_deg_succ S c hc r, ← hmask r]
        · rw [if_neg hin, if_neg hin]
      have hnd_le2 : ∀ r : Fin 6, nd r ≤ 2 := by
        intro r
        rw [hnd_eq r]
        by_cases hin : inS S r c = true
        · rw [if_pos hin]
          have hmS : (r, ⟨c, hc⟩) ∈ S := inS_mem hin
          let F : Finset (Fin 6 × Fin n) := S.filter (fun w => (grid n).Adj (r, ⟨c, hc⟩) w)
          have hsub : (prefS S (c + 1)).filter (fun w => (grid n).Adj (r, ⟨c, hc⟩) w) ⊆ F :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          have hdeg_s := hs.2.2.1 (r, ⟨c, hc⟩) hmS
          have hset : (F : Set (Fin 6 × Fin n)) = {w | w ∈ S ∧ (grid n).Adj (r, ⟨c, hc⟩) w} := by
            ext w; simp [F]
          have hcard_F : F.card ≤ 2 := by
            rw [← Set.ncard_coe_finset F, hset]
            exact hdeg_s
          exact le_trans (Finset.card_le_card hsub) hcard_F
        · rw [if_neg hin]; omega
      -- Now run the 11-step UF chain
      obtain ⟨u11, huf11_eq, hinv11_ne, hinv11_eq⟩ := stepFull_sound_nonempty_uf hs hc ⟨hcanon, hst, hen, hmask, hdeg, hcomp⟩
      -- Survival check: every active old component reaches column `c`
      have hhasNew : ∀ k : Nat, 1 ≤ k → k ≤ maxC s →
          ((inS S 0 c && u11.l0 == ufGet u11 k) || (inS S 1 c && u11.l1 == ufGet u11 k) ||
           (inS S 2 c && u11.l2 == ufGet u11 k) || (inS S 3 c && u11.l3 == ufGet u11 k) ||
           (inS S 4 c && u11.l4 == ufGet u11 k) || (inS S 5 c && u11.l5 == ufGet u11 k)) = true := by
        intro k hk1 hk_max
        obtain ⟨hmc, _, hc1, hc2, hc3⟩ := isCanonComp_props hcanon
        have hex : ∃ r : Fin 6, stMask s r = true ∧ stComp s r = k := by
          have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk3 with rfl | rfl | rfl
          · exact hc1 hk_max
          · exact hc2 hk_max
          · exact hc3 hk_max
        have hact_k : ∃ va, ufAct S c hc s hmask k = some va ∧ va.1 ∈ prefS S c := by
          dsimp only [ufAct]
          have hk0 : k ≠ 0 := by omega
          have hk3 : k ≤ 3 := by omega
          simp only [hk0, ↓reduceIte, hk3, hex, ↓reduceDIte]
          refine ⟨_, rfl, ?_⟩
          have hspec := Classical.choose_spec hex
          have hand := Bool.and_eq_true_iff.mp ((hmask _).symm.trans hspec.1)
          have hc0 : 0 < c := of_decide_eq_true hand.1
          exact Finset.mem_filter.mpr ⟨inS_mem hand.2, Nat.sub_lt hc0 zero_lt_one⟩
        obtain ⟨va, hva, hva_pref⟩ := hact_k
        obtain ⟨rn, hrn, hreach⟩ := comp_reaches_col hs hc hc_ne hva_pref
        have hvb_act : ufAct S c hc s hmask (4 + rn.1) = some ⟨(rn, ⟨c, hc⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hrn, Nat.lt_succ_self c⟩)⟩ := by
          dsimp only [ufAct]
          have := rn.isLt
          simp [show 4 + rn.1 ≠ 0 by omega, show ¬ (4 + rn.1 ≤ 3) by omega, show 4 + rn.1 ≤ 9 by omega, hrn]
        rw [← subGraphK_eleven S c] at hreach
        have heq := (hinv11_eq k (4 + rn.1) va _ hk1 (by omega) (by omega) (by omega) hva hvb_act).mpr hreach
        have hget : ufGet u11 (4 + rn.1) = ufGet u11 k := heq.symm
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        fin_cases rn
        · left; left; left; left; left; exact ⟨hrn, by simpa [ufGet] using hget⟩
        · left; left; left; left; right; exact ⟨hrn, by simpa [ufGet] using hget⟩
        · left; left; left; right; exact ⟨hrn, by simpa [ufGet] using hget⟩
        · left; left; right; exact ⟨hrn, by simpa [ufGet] using hget⟩
        · left; right; exact ⟨hrn, by simpa [ufGet] using hget⟩
        · right; exact ⟨hrn, by simpa [ufGet] using hget⟩
      have hsurv_f :
          ((maxC s ≥ 1 && !(
            (inS S 0 c && u11.l0 == u11.o1) || (inS S 1 c && u11.l1 == u11.o1) ||
            (inS S 2 c && u11.l2 == u11.o1) || (inS S 3 c && u11.l3 == u11.o1) ||
            (inS S 4 c && u11.l4 == u11.o1) || (inS S 5 c && u11.l5 == u11.o1))) ||
           (maxC s ≥ 2 && !(
            (inS S 0 c && u11.l0 == u11.o2) || (inS S 1 c && u11.l1 == u11.o2) ||
            (inS S 2 c && u11.l2 == u11.o2) || (inS S 3 c && u11.l3 == u11.o2) ||
            (inS S 4 c && u11.l4 == u11.o2) || (inS S 5 c && u11.l5 == u11.o2))) ||
           (maxC s ≥ 3 && !(
            (inS S 0 c && u11.l0 == u11.o3) || (inS S 1 c && u11.l1 == u11.o3) ||
            (inS S 2 c && u11.l2 == u11.o3) || (inS S 3 c && u11.l3 == u11.o3) ||
            (inS S 4 c && u11.l4 == u11.o3) || (inS S 5 c && u11.l5 == u11.o3)))) = false := by
        have aux : ∀ k : Nat, 1 ≤ k → k ≤ 3 →
            (decide (k ≤ maxC s) && !(
              (inS S 0 c && u11.l0 == ufGet u11 k) || (inS S 1 c && u11.l1 == ufGet u11 k) ||
              (inS S 2 c && u11.l2 == ufGet u11 k) || (inS S 3 c && u11.l3 == ufGet u11 k) ||
              (inS S 4 c && u11.l4 == ufGet u11 k) || (inS S 5 c && u11.l5 == ufGet u11 k))) = false := by
          intro k hk1 _
          cases h : decide (k ≤ maxC s) with
          | false => simp
          | true =>
              simp only [Bool.true_and, Bool.not_eq_false']
              exact hhasNew k hk1 (of_decide_eq_true h)
        simpa only [Bool.or_eq_false_eq_eq_false_and_eq_false, ufGet] using
          ⟨⟨aux 1 (by omega) (by omega), aux 2 (by omega) (by omega)⟩, aux 3 (by omega) (by omega)⟩
      -- Assemble s'
      let n0 := inS S 0 c; let n1 := inS S 1 c; let n2 := inS S 2 c
      let n3 := inS S 3 c; let n4 := inS S 4 c; let n5 := inS S 5 c
      let nd0 := if n0 then b2n s.m0 + b2n n1 else 0
      let nd1 := if n1 then b2n s.m1 + b2n n0 + b2n n2 else 0
      let nd2 := if n2 then b2n s.m2 + b2n n1 + b2n n3 else 0
      let nd3 := if n3 then b2n s.m3 + b2n n2 + b2n n4 else 0
      let nd4 := if n4 then b2n s.m4 + b2n n3 + b2n n5 else 0
      let nd5 := if n5 then b2n s.m5 + b2n n4 else 0
      have hnd_match : ∀ r : Fin 6, (match r with | 0 => nd0 | 1 => nd1 | 2 => nd2 | 3 => nd3 | 4 => nd4 | 5 => nd5) = nd r := by
        intro r; fin_cases r <;> simp [nd0, nd1, nd2, nd3, nd4, nd5, nd, stMask, n0, n1, n2, n3, n4, n5, add_assoc]
      have hnd_bool_f : (nd0 > 2 || nd1 > 2 || nd2 > 2 || nd3 > 2 || nd4 > 2 || nd5 > 2) = false := by
        simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, decide_eq_false_iff_not, not_lt]
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simpa [← hnd_match 0] using hnd_le2 0
        · simpa [← hnd_match 1] using hnd_le2 1
        · simpa [← hnd_match 2] using hnd_le2 2
        · simpa [← hnd_match 3] using hnd_le2 3
        · simpa [← hnd_match 4] using hnd_le2 4
        · simpa [← hnd_match 5] using hnd_le2 5
      let p0 := stepLab [] n0 u11.l0 1
      let a0 := [(n0, u11.l0, p0.1)]
      let p1 := stepLab a0 n1 u11.l1 p0.2
      let a1 := a0 ++ [(n1, u11.l1, p1.1)]
      let p2 := stepLab a1 n2 u11.l2 p1.2
      let a2 := a1 ++ [(n2, u11.l2, p2.1)]
      let p3 := stepLab a2 n3 u11.l3 p2.2
      let a3 := a2 ++ [(n3, u11.l3, p3.1)]
      let p4 := stepLab a3 n4 u11.l4 p3.2
      let a4 := a3 ++ [(n4, u11.l4, p4.1)]
      let p5 := stepLab a4 n5 u11.l5 p4.2
      let s' : St := ⟨n0,n1,n2,n3,n4,n5,nd0,nd1,nd2,nd3,nd4,nd5,p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,true,false⟩
      have hstep_eq : stepFull s (colCode S c) = some s' := by
        have hcode_b : (colCode S c == 0) = false := by simp [hcode]
        have hnd_bool_f' :
            (decide ((if inS S 0 c = true then b2n s.m0 + b2n (inS S 1 c) else 0) > 2) ||
             decide ((if inS S 1 c = true then b2n s.m1 + b2n (inS S 0 c) + b2n (inS S 2 c) else 0) > 2) ||
             decide ((if inS S 2 c = true then b2n s.m2 + b2n (inS S 1 c) + b2n (inS S 3 c) else 0) > 2) ||
             decide ((if inS S 3 c = true then b2n s.m3 + b2n (inS S 2 c) + b2n (inS S 4 c) else 0) > 2) ||
             decide ((if inS S 4 c = true then b2n s.m4 + b2n (inS S 3 c) + b2n (inS S 5 c) else 0) > 2) ||
             decide ((if inS S 5 c = true then b2n s.m5 + b2n (inS S 4 c) else 0) > 2)) = false := hnd_bool_f
        unfold stepFull
        simp only [hs_enf, Bool.false_eq_true, ↓reduceIte, hcode_b, hnot_gap, hmcol]
        rw [hold_bool_f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnd_bool_f']
        simp only [Bool.false_eq_true, ↓reduceIte, huf11_eq]
        rw [hsurv_f]
        rfl
      have hlu' : ∃ np, stLookup fullBST s' = some np ∧ _ :=
        (checkRow_sound hlu).2.2 (colCode S c) (colCode_mem_cols64 S c) s' hstep_eq
      obtain ⟨np, hnp, _⟩ := hlu'
      have hcanon' : isCanonComp s' = true := (checkRow_sound hnp).1
      refine ⟨s', hstep_eq, hcanon', ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨r0_ne, hr0_ne⟩ := hc_ne
        have hne1 : (prefS S (c + 1)).Nonempty :=
          ⟨(r0_ne, ⟨c, hc⟩), Finset.mem_filter.mpr ⟨inS_mem hr0_ne, Nat.lt_succ_self c⟩⟩
        simp [s', hne1]
      · obtain ⟨r0_ne, hr0_ne⟩ := hc_ne
        have hne1 : (prefS S (c + 1)).Nonempty :=
          ⟨(r0_ne, ⟨c, hc⟩), Finset.mem_filter.mpr ⟨inS_mem hr0_ne, Nat.lt_succ_self c⟩⟩
        have hnot_em : ¬ (c + 1 = 0 ∨ ∀ r : Fin 6, inS S r c = false) := by
          rintro (h0 | hem)
          · omega
          · have := hem r0_ne; simp [hr0_ne] at this
        simp [s', hne1, hnot_em]
        exact ⟨r0_ne, hr0_ne⟩
      · intro r; fin_cases r <;> simp [stMask, s', n0, n1, n2, n3, n4, n5]
      · intro r
        simp only [Nat.pos_of_ne_zero (Nat.succ_ne_zero c), Nat.add_sub_cancel, hc, and_self, ↓reduceDIte]
        split_ifs with hmem
        · have hin : inS S r c = true := mem_inS hc hmem
          have h1 := hnd_match r
          have h2 := hnd_eq r
          simp only [hin, ↓reduceIte] at h2
          rw [h2] at h1
          fin_cases r <;> exact h1
        · have hin : inS S r c = false := by simp [inS, hc, hmem]
          have h1 := hnd_match r
          have h2 := hnd_eq r
          simp only [hin, Bool.false_eq_true, ↓reduceIte] at h2
          rw [h2] at h1
          fin_cases r <;> exact h1
      · intro r₁ r₂ h1 h2 _
        simp only [Nat.add_sub_cancel] at h1 h2 ⊢
        have hcan := canon_labels_eq n0 n1 n2 n3 n4 n5 u11.l0 u11.l1 u11.l2 u11.l3 u11.l4 u11.l5 r₁ r₂
        have hc_r : ∀ r : Fin 6, stComp s' r =
            (match r with | 0 => p0.1 | 1 => p1.1 | 2 => p2.1 | 3 => p3.1 | 4 => p4.1 | 5 => p5.1) := by
          intro r; fin_cases r <;> rfl
        have hu_r : ∀ r : Fin 6, ufGet u11 (4 + r.1) =
            (match r with | 0 => u11.l0 | 1 => u11.l1 | 2 => u11.l2 | 3 => u11.l3 | 4 => u11.l4 | 5 => u11.l5) := by
          intro r; fin_cases r <;> rfl
        have hl_eq : stComp s' r₁ = stComp s' r₂ ↔ ufGet u11 (4 + r₁.1) = ufGet u11 (4 + r₂.1) := by
          have hce := hcan (by fin_cases r₁ <;> exact h1) (by fin_cases r₂ <;> exact h2)
          rw [hc_r r₁, hc_r r₂, hu_r r₁, hu_r r₂]
          exact hce
        rw [hl_eq]
        have ha1 : ufAct S c hc s hmask (4 + r₁.1) = some ⟨(r₁, ⟨c, inS_lt h1⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem h1, Nat.lt_succ_self c⟩)⟩ := by
          dsimp only [ufAct]
          have h4 : 4 + r₁.1 ≠ 0 := by omega
          have h3 : ¬ (4 + r₁.1 ≤ 3) := by omega
          have h9 : 4 + r₁.1 ≤ 9 := by have := r₁.isLt; omega
          simp only [h4, ↓reduceIte, h3, h9, ↓reduceDIte]
          have hidx : (⟨4 + r₁.1 - 4, by omega⟩ : Fin 6) = r₁ := Fin.ext (by simp)
          split_ifs with hin
          · exact congrArg some (Subtype.ext (Prod.ext hidx rfl))
          · exfalso; exact hin (by rw [hidx]; exact h1)
        have ha2 : ufAct S c hc s hmask (4 + r₂.1) = some ⟨(r₂, ⟨c, inS_lt h2⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem h2, Nat.lt_succ_self c⟩)⟩ := by
          dsimp only [ufAct]
          have h4 : 4 + r₂.1 ≠ 0 := by omega
          have h3 : ¬ (4 + r₂.1 ≤ 3) := by omega
          have h9 : 4 + r₂.1 ≤ 9 := by have := r₂.isLt; omega
          simp only [h4, ↓reduceIte, h3, h9, ↓reduceDIte]
          have hidx : (⟨4 + r₂.1 - 4, by omega⟩ : Fin 6) = r₂ := Fin.ext (by simp)
          split_ifs with hin
          · exact congrArg some (Subtype.ext (Prod.ext hidx rfl))
          · exfalso; exact hin (by rw [hidx]; exact h2)
        rw [hinv11_eq (4 + r₁.1) (4 + r₂.1) _ _ (by omega) (by omega) (by omega) (by omega) ha1 ha2]
        rw [← subGraphK_eleven S c]

private lemma upper_bound {n : ℕ} {S : Finset (Fin 6 × Fin n)} (hs : IsSnake n S) :
    4 * S.card ≤ 15 * n + 11 := by
  have hpref : ∀ c ≤ n, ∃ s p, stLookup fullBST s = some p ∧ Matches S c s ∧
      4 * ((prefS S c).card : Int) - 15 * (c : Int) ≤ p := by
    intro c hc
    induction c with
    | zero =>
        refine ⟨initSt, 0, init_ok, matches_init S, ?_⟩
        simp [prefS]
    | succ c ih =>
        obtain ⟨s, p, hlu, hm, hpot⟩ := ih (Nat.le_of_lt hc)
        obtain ⟨s', hstep, hm'⟩ := stepFull_sound hs hm hlu hc
        obtain ⟨p', hlu', hstep_p⟩ := (checkRow_sound hlu).2.2 (colCode S c) (colCode_mem_cols64 S c) s' hstep
        refine ⟨s', p', hlu', hm', ?_⟩
        have hpop := popCol_colCode S c hc
        have hcard := prefS_succ S c
        omega
  obtain ⟨s, p, hlu, hm, hpot⟩ := hpref n (le_refl n)
  have hvalid : isValidEnd s = true := by
    unfold isValidEnd
    by_cases hen : s.en = true
    · rw [hen]; rfl
    · have henf : s.en = false := Bool.eq_false_iff.mpr hen
      simp only [henf, Bool.false_or, decide_eq_true_eq]
      by_contra hgt
      have hge2 : 2 ≤ maxC s := Nat.lt_of_not_ge hgt
      obtain ⟨_, _, hc1, hc2, _⟩ := isCanonComp_props hm.1
      obtain ⟨r1, hm1, hcomp1⟩ := hc1 (by omega)
      obtain ⟨r2, hm2, hcomp2⟩ := hc2 hge2
      have hn0 : 0 < n := by
        have := hm.2.2.2.1 r1; simp [hm1] at this; exact this.1
      have hin1 : inS S r1 (n - 1) = true := by
        have := hm.2.2.2.1 r1; simp [hn0, hm1] at this; exact this
      have hin2 : inS S r2 (n - 1) = true := by
        have := hm.2.2.2.1 r2; simp [hn0, hm2] at this; exact this
      have hpref_n : prefS S n = S := by
        ext v; simp [prefS, v.2.isLt]
      have hreach : ((grid n).induce (prefS S n : Set (Fin 6 × Fin n))).Reachable
          ⟨(r1, ⟨n - 1, inS_lt hin1⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin1, Nat.sub_lt hn0 zero_lt_one⟩)⟩
          ⟨(r2, ⟨n - 1, inS_lt hin2⟩), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨inS_mem hin2, Nat.sub_lt hn0 zero_lt_one⟩)⟩ := by
        convert hs.2.1
          ⟨(r1, ⟨n - 1, inS_lt hin1⟩), inS_mem hin1⟩
          ⟨(r2, ⟨n - 1, inS_lt hin2⟩), inS_mem hin2⟩
      have heq := (hm.2.2.2.2.2 r1 r2 hin1 hin2 hn0).mpr hreach
      omega
  have hp_le := (checkRow_sound hlu).2.1 hvalid
  have hpref_n : prefS S n = S := by ext v; simp [prefS, v.2.isLt]
  rw [hpref_n] at hpot
  omega

end UpperBound

/-! ### Periodic lower bound construction -/

private def gAdjB (a b : ℕ × ℕ) : Bool :=
  ((a.1 + 1 == b.1 || b.1 + 1 == a.1) && a.2 == b.2) ||
  ((a.2 + 1 == b.2 || b.2 + 1 == a.2) && a.1 == b.1)

private def hasNoChordsB : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: t => (t.tail.all fun b => !gAdjB a b) && hasNoChordsB t

private def isChainB : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => gAdjB a b && isChainB (b :: t)

private def isGoodPathB (n : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ P.length) &&
  decide P.Nodup &&
  P.all (fun p => decide (p.1 < 6) && decide (p.2 < n)) &&
  isChainB P &&
  hasNoChordsB P &&
  (P.head? == some (1, 0))

private structure GoodPath (n : ℕ) (P : List (ℕ × ℕ)) : Prop where
  (len_ge : 2 ≤ P.length)
  (nodup : P.Nodup)
  (bounds : ∀ p ∈ P, p.1 < 6 ∧ p.2 < n)
  (chain : P.IsChain (fun a b => gAdjB a b = true))
  (no_chord : ∀ i j, (hi : i < P.length) → (hj : j < P.length) → i + 1 < j → gAdjB P[i] P[j] = false)
  (head_eq : P.head? = some (1, 0))

private lemma hasNoChordsB_spec (P : List (ℕ × ℕ)) (h : hasNoChordsB P = true) :
    ∀ i j, (hi : i < P.length) → (hj : j < P.length) → i + 1 < j → gAdjB P[i] P[j] = false := by
  induction P with
  | nil => intro i _ hi; simp at hi
  | cons a t ih =>
      simp only [hasNoChordsB, Bool.and_eq_true] at h
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              cases j' with
              | zero => omega
              | succ j'' =>
                  have ht_len : j'' + 1 < t.length := by simpa using hj
                  have hmem : t[j'' + 1] ∈ t.tail := by
                    cases t with
                    | nil => simp at ht_len
                    | cons b t' =>
                        simp only [List.tail_cons, List.getElem_cons_succ]
                        exact List.getElem_mem _
                  have hok := List.all_eq_true.mp h.1 _ hmem
                  simpa using hok
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact ih h.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

private lemma isChainB_spec (P : List (ℕ × ℕ)) (h : isChainB P = true) :
    P.IsChain (fun a b => gAdjB a b = true) := by
  induction P with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
      cases t with
      | nil => exact List.IsChain.singleton a
      | cons b t' =>
          simp only [isChainB, Bool.and_eq_true] at h
          exact List.IsChain.cons_cons h.1 (ih h.2)

private lemma goodPath_of_bool {n : ℕ} {P : List (ℕ × ℕ)} (h : isGoodPathB n P = true) :
    GoodPath n P := by
  unfold isGoodPathB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlen, hnd⟩, hbd⟩, hch⟩, hnc⟩, hhd⟩
  refine ⟨hlen, hnd, ?_, isChainB_spec P hch, hasNoChordsB_spec P hnc, hhd⟩
  intro p hp
  have := List.all_eq_true.mp hbd p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

private lemma gAdjB_symm (a b : ℕ × ℕ) : gAdjB a b = gAdjB b a := by
  rw [Bool.eq_iff_iff]
  unfold gAdjB
  cases a; cases b
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

private lemma gAdjB_flip_shift (a b : ℕ × ℕ) (ha : a.1 < 6) (hb : b.1 < 6) :
    gAdjB (5 - a.1, a.2 + 4) (5 - b.1, b.2 + 4) = gAdjB a b := by
  rw [Bool.eq_iff_iff]
  unfold gAdjB
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

private def M4Path : List (ℕ × ℕ) := [(1, 0), (0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (3, 1), (3, 0), (4, 0), (5, 0), (5, 1), (5, 2), (4, 2), (4, 3)]
private def T7Path : List (ℕ × ℕ) := [(1, 0), (0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (3, 1), (3, 0), (4, 0), (5, 0), (5, 1), (5, 2), (4, 2), (4, 3), (3, 3), (3, 4), (2, 4), (1, 4), (0, 4), (0, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (4, 5), (5, 5), (5, 4)]
private def T8Path : List (ℕ × ℕ) := [(1, 0), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (3, 7), (4, 7), (4, 6), (5, 6), (5, 5), (5, 4), (4, 4), (4, 3), (4, 2), (5, 2), (5, 1), (5, 0), (4, 0), (3, 0), (3, 1), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 5)]
private def T9Path : List (ℕ × ℕ) := [(1, 0), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (2, 3), (2, 2), (2, 1), (3, 1), (3, 0), (4, 0), (5, 0), (5, 1), (5, 2), (4, 2), (4, 3), (4, 4), (5, 4), (5, 5), (5, 6), (5, 7), (4, 7), (4, 8), (3, 8), (2, 8), (1, 8), (0, 8), (0, 7), (0, 6), (1, 6), (2, 6), (3, 6), (3, 5)]
private def T10Path : List (ℕ × ℕ) := [(1, 0), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (3, 7), (3, 6), (3, 5), (2, 5), (2, 4), (2, 3), (2, 2), (2, 1), (3, 1), (3, 0), (4, 0), (5, 0), (5, 1), (5, 2), (4, 2), (4, 3), (4, 4), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (4, 8), (4, 9), (3, 9), (2, 9), (1, 9), (0, 9), (0, 8)]

private lemma M4_good : isGoodPathB 4 M4Path = true := by decide +kernel
private lemma M4_len : M4Path.length = 15 := by decide
private lemma M4_last : M4Path.getLast? = some (4, 3) := by decide
private lemma M4_cols : ∀ i : ℕ, i < 14 → (h : i < M4Path.length) → M4Path[i].2 ≤ 2 := by decide +kernel
private lemma M4_14 : M4Path[14]'(by decide) = (4, 3) := by decide

private lemma T7_good : GoodPath 7 T7Path := goodPath_of_bool (by decide +kernel)
private lemma T8_good : GoodPath 8 T8Path := goodPath_of_bool (by decide +kernel)
private lemma T9_good : GoodPath 9 T9Path := goodPath_of_bool (by decide +kernel)
private lemma T10_good : GoodPath 10 T10Path := goodPath_of_bool (by decide +kernel)

private lemma T7_len : T7Path.length = 29 := by decide
private lemma T8_len : T8Path.length = 32 := by decide
private lemma T9_len : T9Path.length = 36 := by decide
private lemma T10_len : T10Path.length = 40 := by decide

private def flipShift (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  M4Path ++ P.map (fun p => (5 - p.1, p.2 + 4))

private lemma glueM4 {n : ℕ} {P : List (ℕ × ℕ)} (hP : GoodPath n P) :
    GoodPath (n + 4) (flipShift P) := by
  let Q := P.map (fun p => (5 - p.1, p.2 + 4))
  have hM4 := goodPath_of_bool M4_good
  have hQ_len : Q.length = P.length := List.length_map _
  have hQ_nd : Q.Nodup := by
    refine hP.nodup.map_on ?_
    intro a ha b hb heq
    have ha1 := (hP.bounds a ha).1
    have hb1 := (hP.bounds b hb).1
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  have hQ_hd : Q.head? = some (4, 4) := by
    cases hP_eq : P with
    | nil => have := hP.len_ge; rw [hP_eq] at this; simp at this
    | cons a t =>
        have hhd := hP.head_eq
        rw [hP_eq, List.head?_cons, Option.some.injEq] at hhd
        simp [Q, hP_eq, hhd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [flipShift, M4_len]; omega
  · dsimp only [flipShift]
    rw [List.nodup_append]
    refine ⟨hM4.nodup, hQ_nd, ?_⟩
    intro a ha b hb heq
    subst heq
    have ha_bd := (hM4.bounds a ha).2
    rw [List.mem_map] at hb
    obtain ⟨c, _, hcb⟩ := hb
    rw [← hcb] at ha_bd
    simp at ha_bd
  · intro p hp
    rw [flipShift, List.mem_append] at hp
    rcases hp with hp | hp
    · have := hM4.bounds p hp; exact ⟨this.1, by omega⟩
    · rw [List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      have := hP.bounds c hc
      exact ⟨by omega, by omega⟩
  · have hQ_ch : Q.IsChain (fun a b => gAdjB a b = true) := by
      have aux : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1 < 6) → L.IsChain (fun a b => gAdjB a b = true) →
          (L.map (fun p => (5 - p.1, p.2 + 4))).IsChain (fun a b => gAdjB a b = true) := by
        intro L hbd hch
        induction hch with
        | nil => exact List.IsChain.nil
        | singleton a => exact List.IsChain.singleton _
        | @cons_cons a b t hab hrest ih =>
            refine List.IsChain.cons_cons ?_ (ih (fun x hx => hbd x (List.mem_cons_of_mem _ hx)))
            rw [gAdjB_flip_shift _ _ (hbd a (by simp)) (hbd b (by simp))]
            exact hab
      exact aux P (fun x hx => (hP.bounds x hx).1) hP.chain
    dsimp only [flipShift]
    rw [List.isChain_append]
    refine ⟨hM4.chain, hQ_ch, ?_⟩
    intro a ha b hb
    rw [Option.mem_def, M4_last, Option.some.injEq] at ha
    rw [Option.mem_def, hQ_hd, Option.some.injEq] at hb
    subst ha; subst hb
    decide
  · unfold flipShift
    intro i j hi hj hij
    have hM4L : M4Path.length = 15 := M4_len
    rw [List.length_append, hM4L, List.length_map] at hi hj
    by_cases hi15 : i < 15 <;> by_cases hj15 : j < 15
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hM4.no_chord i j (by rw [M4_len]; omega) (by rw [M4_len]; omega) hij
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by rw [M4_len]; omega)]
      simp only [M4_len]
      let k := j - 15
      have hk_lt : k < P.length := by omega
      have hPk_bd := hP.bounds P[k] (List.getElem_mem hk_lt)
      rw [List.getElem_map]
      change gAdjB M4Path[i] (5 - P[k].1, P[k].2 + 4) = false
      by_cases hi14 : i < 14
      · have hi2 := M4_cols i hi14 (by rw [M4_len]; omega)
        unfold gAdjB
        simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, Bool.and_eq_false_eq_eq_false_or_eq_false,
          beq_eq_false_iff_ne]
        constructor
        · right; omega
        · left; constructor <;> omega
      · have hi_eq : i = 14 := by omega
        subst hi_eq
        change gAdjB (M4Path[14]'(by decide)) (5 - P[k].1, P[k].2 + 4) = false
        rw [M4_14]
        have hk_pos : 0 < k := by omega
        have hP0 : P[0]'(by omega) = (1, 0) := by
          have := hP.head_eq
          cases P with
          | nil => simp at hk_lt
          | cons a t => simpa using this
        have hPk_ne : P[k] ≠ (1, 0) := by
          rw [← hP0]
          exact fun e => by
            have heq := Fin.ext_iff.mp ((List.Nodup.get_inj_iff hP.nodup).mp e)
            dsimp only at heq
            omega
        unfold gAdjB
        simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, Bool.and_eq_false_eq_eq_false_or_eq_false,
          beq_eq_false_iff_ne]
        constructor
        · right; omega
        · by_cases hrow : P[k].1 = 1
          · left; constructor <;> (by_contra heq; apply hPk_ne; exact Prod.ext hrow (by omega))
          · right; omega
    · omega
    · rw [List.getElem_append_right (by rw [M4_len]; omega),
          List.getElem_append_right (by rw [M4_len]; omega)]
      simp only [M4_len, Q, List.getElem_map]
      have ha1 := (hP.bounds P[i - 15] (List.getElem_mem (by omega))).1
      have hb1 := (hP.bounds P[j - 15] (List.getElem_mem (by omega))).1
      rw [gAdjB_flip_shift _ _ ha1 hb1]
      exact hP.no_chord (i - 15) (j - 15) (by omega) (by omega) (by omega)
  · rw [flipShift, List.head?_append]
    have hM4_hd : M4Path.head? = some (1, 0) := hM4.head_eq
    simp [hM4_hd]

section LowerBound
open Classical

private lemma goodPath_isSnake {n : ℕ} {P : List (ℕ × ℕ)} (hP : GoodPath n P) :
    ∃ S : Finset (Fin 6 × Fin n), IsSnake n S ∧ S.card = P.length := by
  let Pf : List (Fin 6 × Fin n) := P.attach.map (fun ⟨p, hp⟩ => (⟨p.1, (hP.bounds p hp).1⟩, ⟨p.2, (hP.bounds p hp).2⟩))
  have hPf_len : Pf.length = P.length := by simp [Pf]
  have hPf_nd : Pf.Nodup := by
    refine hP.nodup.attach.map_on ?_
    rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at heq ⊢
    exact Prod.ext heq.1 heq.2
  have hPf_get : ∀ i (hi : i < P.length),
      Pf[i]'(by omega) = (⟨P[i].1, (hP.bounds P[i] (List.getElem_mem hi)).1⟩,
        ⟨P[i].2, (hP.bounds P[i] (List.getElem_mem hi)).2⟩) := by
    intro i hi; simp [Pf]
  have hPf_adj : ∀ i (hi : i + 1 < P.length), (grid n).Adj (Pf[i]'(by omega)) (Pf[i + 1]'(by omega)) := by
    intro i hi
    rw [hPf_get i (by omega), hPf_get (i + 1) hi, grid_adj_iff]
    have hch := List.isChain_iff_getElem.mp hP.chain i hi
    unfold gAdjB at hch
    simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff] using hch
  have hPf_no_chord : ∀ i j (hi : i < P.length) (hj : j < P.length),
      (grid n).Adj (Pf[i]'(by omega)) (Pf[j]'(by omega)) → j = i + 1 ∨ i = j + 1 := by
    intro i j hi hj hadj
    have hadj' := hadj
    rw [hPf_get i hi, hPf_get j hj, grid_adj_iff] at hadj'
    have hg : gAdjB P[i] P[j] = true := by
      unfold gAdjB
      simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff] using hadj'
    by_cases hlt : i + 1 < j
    · exfalso; have := hP.no_chord i j hi hj hlt; simp_all
    · by_cases hgt : j + 1 < i
      · exfalso; have := hP.no_chord j i hj hi hgt; rw [gAdjB_symm] at this; simp_all
      · by_cases heq : i = j
        · subst heq
          exact False.elim ((grid n).loopless.irrefl _ hadj)
        · omega
  let S : Finset (Fin 6 × Fin n) := Pf.toFinset
  have hS_card : S.card = P.length := by
    rw [List.toFinset_card_of_nodup hPf_nd, hPf_len]
  have hP_ge : 2 ≤ P.length := hP.len_ge
  refine ⟨S, ⟨?_, ?_, ?_, ?_⟩, hS_card⟩
  · obtain ⟨v, hv⟩ : ∃ v, v ∈ Pf := by
      have h0 : 0 < Pf.length := by omega
      exact ⟨Pf[0], List.getElem_mem h0⟩
    exact ⟨v, List.mem_toFinset.mpr hv⟩
  · have hreach_idx : ∀ i j (hi : i < P.length) (hj : j < P.length),
        ((grid n).induce (S : Set (Fin 6 × Fin n))).Reachable
          ⟨Pf[i]'(by omega), Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩
          ⟨Pf[j]'(by omega), Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩ := by
      have hstep_r : ∀ k i (hk : i + k < P.length),
          ((grid n).induce (S : Set (Fin 6 × Fin n))).Reachable
            ⟨Pf[i]'(by omega), Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩
            ⟨Pf[i + k]'(by omega), Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩ := by
        intro k
        induction k with
        | zero => intro i _; exact Reachable.refl _
        | succ k ih =>
            intro i hk
            have hadj := hPf_adj (i + k) hk
            exact (ih i (by omega)).trans (Adj.reachable hadj)
      intro i j hi hj
      by_cases hij : i ≤ j
      · convert hstep_r (j - i) i (by omega) using 2 <;> simp [Nat.add_sub_of_le hij]
      · convert (hstep_r (i - j) j (by omega)).symm using 2 <;> simp [Nat.add_sub_of_le (Nat.le_of_not_ge hij)]
    refine { preconnected := fun u v => ?_, nonempty := ⟨⟨Pf[0], Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩⟩ }
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp u.2)
    obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp v.2)
    have hu_eq : u = ⟨Pf[i]'hi, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hi))⟩ :=
      Subtype.ext hui.symm
    have hv_eq : v = ⟨Pf[j]'hj, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hj))⟩ :=
      Subtype.ext hvj.symm
    rw [hu_eq, hv_eq]
    exact hreach_idx i j (by omega) (by omega)
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    have hhi : i < P.length := by omega
    let nbrSet : Finset (Fin 6 × Fin n) := S.filter (fun w => (grid n).Adj Pf[i] w)
    let cand : Finset (Fin 6 × Fin n) :=
      (if h1 : 0 < i then {Pf[i - 1]'(by omega)} else ∅) ∪
      (if h2 : i + 1 < Pf.length then {Pf[i + 1]} else ∅)
    have hsub : nbrSet ⊆ cand := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw.1)
      have hhj : j < P.length := by omega
      rcases hPf_no_chord i j hhi hhj hw.2 with rfl | h_eq
      · simp [cand, hj]
      · simp only [Finset.mem_union, cand]
        left
        have hi0 : 0 < i := by omega
        have hj_eq : j = i - 1 := by omega
        subst hj_eq
        simp [hi0]
    have hcard_cand : cand.card ≤ 2 := by
      dsimp only [cand]
      refine le_trans (Finset.card_union_le _ _) ?_
      split_ifs <;> simp
    have hle := le_trans (Finset.card_le_card hsub) hcard_cand
    rw [← Set.ncard_coe_finset] at hle
    have hset : (nbrSet : Set (Fin 6 × Fin n)) = {w | w ∈ S ∧ (grid n).Adj Pf[i] w} := by
      ext w; simp [nbrSet]
    rwa [hset] at hle
  · have h0 : 0 < Pf.length := by omega
    refine ⟨Pf[0], List.mem_toFinset.mpr (List.getElem_mem h0), ?_⟩
    let nbrSet : Finset (Fin 6 × Fin n) := S.filter (fun w => (grid n).Adj Pf[0] w)
    have h1 : 1 < Pf.length := by omega
    have hsub : nbrSet ⊆ {Pf[1]} := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw.1)
      rcases hPf_no_chord 0 j (by omega) (by omega) hw.2 with rfl | h_eq
      · simp
      · omega
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_singleton _).le
    rw [← Set.ncard_coe_finset] at hle
    have hset : (nbrSet : Set (Fin 6 × Fin n)) = {w | w ∈ S ∧ (grid n).Adj Pf[0] w} := by
      ext w; simp [nbrSet]
    rwa [hset] at hle

end LowerBound

private def iterGlue (k : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.iterate flipShift k P

private lemma iterGlue_good {m : ℕ} {P : List (ℕ × ℕ)} (hP : GoodPath m P) (k : ℕ) :
    GoodPath (m + 4 * k) (iterGlue k P) := by
  induction k with
  | zero => simpa [iterGlue] using hP
  | succ k ih =>
      unfold iterGlue at ih ⊢
      rw [Function.iterate_succ_apply']
      convert glueM4 ih using 1
      ring

private lemma iterGlue_len (k : ℕ) (P : List (ℕ × ℕ)) :
    (iterGlue k P).length = P.length + 15 * k := by
  induction k with
  | zero => simp [iterGlue]
  | succ k ih =>
      rw [iterGlue, Function.iterate_succ_apply']
      simp only [flipShift, List.length_append, List.length_map, M4_len]
      rw [← iterGlue, ih]
      ring

private lemma lower_bound {n : ℕ} (hn : 6 < n) :
    ∃ S : Finset (Fin 6 × Fin n), IsSnake n S ∧ S.card = (15 * n + 11) / 4 := by
  let q := (n - 7) / 4
  let r := (n - 7) % 4
  have hdiv : n = (7 + r) + 4 * q := by omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with h | h | h | h
  · have hm : n = 7 + 4 * q := by omega
    have hg := iterGlue_good T7_good q
    rw [← hm] at hg
    obtain ⟨S, hS, hcard⟩ := goodPath_isSnake hg
    refine ⟨S, hS, ?_⟩
    rw [hcard, iterGlue_len, T7_len]
    omega
  · have hm : n = 8 + 4 * q := by omega
    have hg := iterGlue_good T8_good q
    rw [← hm] at hg
    obtain ⟨S, hS, hcard⟩ := goodPath_isSnake hg
    refine ⟨S, hS, ?_⟩
    rw [hcard, iterGlue_len, T8_len]
    omega
  · have hm : n = 9 + 4 * q := by omega
    have hg := iterGlue_good T9_good q
    rw [← hm] at hg
    obtain ⟨S, hS, hcard⟩ := goodPath_isSnake hg
    refine ⟨S, hS, ?_⟩
    rw [hcard, iterGlue_len, T9_len]
    omega
  · have hm : n = 10 + 4 * q := by omega
    have hg := iterGlue_good T10_good q
    rw [← hm] at hg
    obtain ⟨S, hS, hcard⟩ := goodPath_isSnake hg
    refine ⟨S, hS, ?_⟩
    rw [hcard, iterGlue_len, T10_len]
    omega

/-! ### Main theorem -/

private theorem main_proof : ∀ n : ℕ, 6 < n →
    (a n : ℚ) = 2 + 15 * (n : ℚ) / 4 + ((n % 4 : ℕ) : ℚ) / 4 := by
  intro n hn
  obtain ⟨S0, hS0, hcard0⟩ := lower_bound hn
  have hle_sup : (15 * n + 11) / 4 ≤ a n := by
    refine le_csSup ?_ ⟨S0, hS0, hcard0⟩
    refine ⟨(15 * n + 11) / 4, ?_⟩
    rintro k ⟨S, hS, rfl⟩
    have hub := upper_bound hS
    omega
  have hsup_le : a n ≤ (15 * n + 11) / 4 := by
    refine csSup_le ⟨S0.card, S0, hS0, rfl⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    have hub := upper_bound hS
    omega
  have ha_eq : a n = (15 * n + 11) / 4 := le_antisymm hsup_le hle_sup
  have hq : (15 * n + 11) / 4 = 15 * (n / 4) + 4 * (n % 4) + 2 := by omega
  rw [ha_eq, hq]
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hdivq : (n : ℚ) = 4 * ((n / 4 : ℕ) : ℚ) + ((n % 4 : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  push_cast
  rw [hdivq]
  ring

end OeisA397757Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a397757.main :=
  OeisA397757Proof.main_proof
