import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1
/-!
A further exclusion inside the fixed repeated-prime 23 branch.

For binary valuation at least 64, the registered mandatory simple primes
together with 16927 and 262111 force 524221 or 524287.

The exact search recursors and soundness theorem come from the registered
parent (PR #56168, Kay0k1; earlier search machinery credited there to aroth01).
The factor-graph foundations include the ancestral work of adammcarter.
The new contribution is this initial configuration and its checked exclusion.
The earlier split on 16927 and exterior-frontier reductions are prior work.

There are 131 small kernel-evaluated terminal searches, joined by 130 ordinary
membership cases. No numerical search result is assumed as an axiom.
-/

namespace E1052Z23Blocked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert0 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 18 [823851871,411925951,296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert1 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 17 [411925951,296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [823851871,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert3 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [411925951,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert5 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert7 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert8 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert11 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [398664703,296071777,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert12 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert14 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [398664703,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert15 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert18 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [398664703,296071777,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert19 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,277348087,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert21 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [398664703,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert22 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,277348087,71635063,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert27 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,277348087,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert28 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [277348087,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert30 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert31 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert34 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,296071777,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert35 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert37 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert38 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert41 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,296071777,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert42 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,277348087,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert44 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert45 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,277348087,71635063,69337087,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert51 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [296071777,138674047,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert52 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [138674047,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert54 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert55 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,138674047,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert58 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,296071777,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert59 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert61 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert62 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert65 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,296071777,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert66 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,138674047,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert68 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [398664703,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,138674047,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert69 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,138674047,71635063,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert74 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [296071777,138674047,71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert75 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [138674047,71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,69337087,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert77 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,69337087,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert79 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [138674047,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert80 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,69337087,34668511,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert85 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [277348087,71635063,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert86 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [71635063,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert88 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [277348087,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert89 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert92 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [277348087,71635063,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert93 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [71635063,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,69337087,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert95 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [277348087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert96 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert100 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [138674047,71635063,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert101 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [71635063,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert103 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [138674047,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert104 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 15 [69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert107 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [138674047,71635063,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert108 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [71635063,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,69337087,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert110 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,34668511,25745371,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert115 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [69337087,34668511,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert116 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [34668511,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert118 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [69337087,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert119 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert122 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 14 [69337087,34668511,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert123 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [34668511,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert125 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 13 [69337087,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert126 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,6204103,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert131 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [38766583,34668511,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert132 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [34668511,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert134 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [69337087,38766583,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert135 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [38766583,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert137 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [69337087,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,34668511,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert138 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,38766583,34668511,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert142 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [38766583,34668511,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert143 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [34668511,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,25745371,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert145 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [69337087,38766583,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert146 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [38766583,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert148 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 13 [6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,34668511,25745371,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert152 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [34668511,25745371,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert153 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [25745371,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,6204103,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert155 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [34668511,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert156 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,6204103,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert160 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 13 [6204103,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert161 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,1685503,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert165 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1685503,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert166 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [4845823,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert167 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,1083391,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert171 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 13 [6204103,3113647,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert172 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [3113647,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert174 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [8951737,6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert175 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [17328127,6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert176 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [17328127,8951737,3113647,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert179 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [8951737,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert180 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,6204103,3113647,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert184 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [6204103,4845823,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert185 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [4845823,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert187 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [6204103,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert188 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert191 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [8951737,6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert192 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [17328127,6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert193 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [17328127,8951737,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert196 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [8951737,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert197 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,6204103,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert200 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [6204103,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert201 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,3113647,1685503,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert206 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [3113647,1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert207 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [6204103,1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert208 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert211 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 9 [3113647,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert212 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [4845823,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert213 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,3113647,1685503,1083391,1083007,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert219 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [4315903,1685503,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert220 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1685503,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert222 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [4315903,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert223 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 12 [1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert226 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 9 [1685503,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert227 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 8 [4315903,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert228 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,1083391,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert232 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [3113647,1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert233 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 8 [4315903,1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert234 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert237 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 8 [4315903,3113647,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert238 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [3113647,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert240 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [4315903,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert241 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 8 [4826071,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert242 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [4845823,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4826071,4315903,3113647,1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert243 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 9 [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,4826071,4315903,3113647,1685503,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert249 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 9 [3113647,1685503,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert250 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 10 [1685503,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083391,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert252 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [3113647,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert253 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 9 [4315903,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert254 :
    let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
    let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
    let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
    let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
    let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
    let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
    let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
    let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
    let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
    let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
    let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
    let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
    let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
    let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
    let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
    let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
    let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
    cl 11 [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1685503,1083391,1083007,775513,23,524221,524287] = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result (Out : List ℕ→ List ℕ→ Prop)
    (cut : ∀ X Y q, q ∉ X→ Out (q :: X) Y→ Out X (q :: Y)→ Out X Y)
    (accept :
      let ss : ℕ→ List ℕ→ List ℕ:= fun N l=> List.rec (motive:= fun _=> List ℕ) [1] (fun c _ ih=> ih ++ (ih.map (fun d=> c * d)).filter (fun d=> decide (d ≤ N))) l
      let pm : ℕ→ ℕ→ ℕ→ ℕ→ ℕ:= fun v k=> Nat.rec (motive:= fun _=> ℕ→ ℕ→ ℕ) (fun _ _=> 1 % v) (fun _ ih b e=> (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
      let cc : ℕ→ Bool:= fun v=> [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q=> v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && (pm v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && pm v 8 3 (v - 1) != 1 % v)))
      let oo : List ℕ→ List ℕ:= fun X=> X.filter (fun c=> c != 5 && X.all (fun x=> (x + 1) % c != 0))
      let oc : ℕ→ List ℕ→ List ℕ→ List ℕ:= fun y X O=> (if y != 5 && (y :: X).all (fun x=> (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c=> (y + 1) % c != 0)
      let sp : List ℕ→ ℕ:= fun X=> (X.map (fun x=> x + 1)).prod
      let ca : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z O N=> (((List.range (Nat.log2 N + 2)).filter (fun j=> Nat.ble (z ^ j) N)).flatMap (fun j=> (ss (N / z ^ j) O).map (fun d=> 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v=> Nat.blt (v + 1) (2 * N))
      let cs : ℕ→ List ℕ→ ℕ→ List ℕ:= fun z X N=> ca z (oo X) N
      let mm : ℕ→ List ℕ→ Bool:= fun v l=> List.rec (motive:= fun _=> Bool) false (fun x _ ih=> Nat.beq v x || ih) l
      let dd : List ℕ→ List ℕ→ ℕ→ Bool:= fun X Y v=> v == 0 || cc v || mm v X || mm v Y
      let mn : List ℕ→ Option ℕ:= fun l=> List.rec (motive:= fun _=> Option ℕ) none (fun v _ ih=> match ih with | none=> some v | some u=> some (min v u)) l
      let fl : List ℕ→ List ℕ→ ℕ→ List ℕ→ Option (ℕ × List ℕ):= fun X Y k=> Nat.rec (motive:= fun _=> List ℕ→ Option (ℕ × List ℕ)) (fun _=> none) (fun _ ih l=> match mn l with | none=> none | some v=> if dd X Y v then ih (l.filter (fun u=> u != v)) else some (v, l.filter (fun u=> u != v))) k
      let up : ℕ→ ℕ→ Bool:= fun Pi S=> Nat.ble (2 * Pi) S
      let jj : ℕ→ ℕ→ ℕ:= fun z N=> ((List.range (Nat.log2 N + 1)).filter (fun j=> Nat.ble (z ^ (j + 1)) N)).length
      let lw : ℕ→ List ℕ→ ℕ→ ℕ→ ℕ→ Bool:= fun z O S Pi N=> Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jj z N + 1)) * z ^ (jj z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jj z N + 1) * (z ^ (jj z N + 1) - 3))
      let sc : ℕ→ List ℕ→ ℕ→ List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool:= fun z core k=> Nat.rec (motive:= fun _=> List ℕ→ List ℕ→ ℕ→ List ℕ→ ℕ→ ℕ→ List ℕ→ Bool) (fun _ _ _ _ _ _ _=> false) (fun _ ih X Y N O S Pi l=> up Pi S || lw z O S Pi N || core.all (fun c=> mm c X) || match fl X Y (l.length + 1) l with | none=> ih X Y (2 * N - 1) O S Pi (ca z O (2 * N - 1)) | some (y, r)=> ih (y :: X) Y y (oc y X O) ((y + 1) * S) (y * Pi) (ca z (oc y X O) y) && ih X (y :: Y) N O S Pi r) k
      let cl : ℕ→ List ℕ→ List ℕ→ Bool:= fun k X Y=> sc 23 [0] k X Y 246550 (oo X) (sp X) X.prod (cs 23 X 246550)
      ∀ k X Y, cl k X Y = true→ Out X Y) :
    Out [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287]:= by
  have v0:= accept 18 [823851871,411925951,296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] cert0
  have v1:= accept 17 [411925951,296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [823851871,23,524221,524287] cert1
  have v2:= cut [411925951,296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 823851871 (by decide) v0 v1
  have v3:= accept 14 [296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [411925951,23,524221,524287] cert3
  have v4:= cut [296071777,277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 411925951 (by decide) v2 v3
  have v5:= accept 15 [277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,23,524221,524287] cert5
  have v6:= cut [277348087,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 296071777 (by decide) v4 v5
  have v7:= accept 15 [296071777,71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,23,524221,524287] cert7
  have v8:= accept 15 [71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,23,524221,524287] cert8
  have v9:= cut [71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,23,524221,524287] 296071777 (by decide) v7 v8
  have v10:= cut [71635063,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 277348087 (by decide) v6 v9
  have v11:= accept 15 [398664703,296071777,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,23,524221,524287] cert11
  have v12:= accept 15 [296071777,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,23,524221,524287] cert12
  have v13:= cut [296071777,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,23,524221,524287] 398664703 (by decide) v11 v12
  have v14:= accept 15 [398664703,277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,23,524221,524287] cert14
  have v15:= accept 15 [277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,23,524221,524287] cert15
  have v16:= cut [277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,23,524221,524287] 398664703 (by decide) v14 v15
  have v17:= cut [277348087,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,23,524221,524287] 296071777 (by decide) v13 v16
  have v18:= accept 15 [398664703,296071777,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,23,524221,524287] cert18
  have v19:= accept 15 [296071777,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,277348087,71635063,23,524221,524287] cert19
  have v20:= cut [296071777,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,23,524221,524287] 398664703 (by decide) v18 v19
  have v21:= accept 15 [398664703,69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,23,524221,524287] cert21
  have v22:= accept 15 [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,277348087,71635063,23,524221,524287] cert22
  have v23:= cut [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,23,524221,524287] 398664703 (by decide) v21 v22
  have v24:= cut [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,23,524221,524287] 296071777 (by decide) v20 v23
  have v25:= cut [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,23,524221,524287] 277348087 (by decide) v17 v24
  have v26:= cut [69337087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 71635063 (by decide) v10 v25
  have v27:= accept 15 [296071777,277348087,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,23,524221,524287] cert27
  have v28:= accept 15 [277348087,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,69337087,23,524221,524287] cert28
  have v29:= cut [277348087,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,23,524221,524287] 296071777 (by decide) v27 v28
  have v30:= accept 15 [296071777,71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,69337087,23,524221,524287] cert30
  have v31:= accept 15 [71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,69337087,23,524221,524287] cert31
  have v32:= cut [71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,69337087,23,524221,524287] 296071777 (by decide) v30 v31
  have v33:= cut [71635063,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,23,524221,524287] 277348087 (by decide) v29 v32
  have v34:= accept 14 [398664703,296071777,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,23,524221,524287] cert34
  have v35:= accept 14 [296071777,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,69337087,23,524221,524287] cert35
  have v36:= cut [296071777,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,23,524221,524287] 398664703 (by decide) v34 v35
  have v37:= accept 14 [398664703,277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,69337087,23,524221,524287] cert37
  have v38:= accept 14 [277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,69337087,23,524221,524287] cert38
  have v39:= cut [277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,69337087,23,524221,524287] 398664703 (by decide) v37 v38
  have v40:= cut [277348087,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,23,524221,524287] 296071777 (by decide) v36 v39
  have v41:= accept 14 [398664703,296071777,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,23,524221,524287] cert41
  have v42:= accept 14 [296071777,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,277348087,71635063,69337087,23,524221,524287] cert42
  have v43:= cut [296071777,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,23,524221,524287] 398664703 (by decide) v41 v42
  have v44:= accept 14 [398664703,34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,69337087,23,524221,524287] cert44
  have v45:= accept 14 [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,277348087,71635063,69337087,23,524221,524287] cert45
  have v46:= cut [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,277348087,71635063,69337087,23,524221,524287] 398664703 (by decide) v44 v45
  have v47:= cut [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,23,524221,524287] 296071777 (by decide) v43 v46
  have v48:= cut [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,23,524221,524287] 277348087 (by decide) v40 v47
  have v49:= cut [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,23,524221,524287] 71635063 (by decide) v33 v48
  have v50:= cut [34668511,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 69337087 (by decide) v26 v49
  have v51:= accept 15 [296071777,138674047,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] cert51
  have v52:= accept 14 [138674047,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,34668511,23,524221,524287] cert52
  have v53:= cut [138674047,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] 296071777 (by decide) v51 v52
  have v54:= accept 14 [296071777,71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,34668511,23,524221,524287] cert54
  have v55:= accept 14 [71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,138674047,34668511,23,524221,524287] cert55
  have v56:= cut [71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,34668511,23,524221,524287] 296071777 (by decide) v54 v55
  have v57:= cut [71635063,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] 138674047 (by decide) v53 v56
  have v58:= accept 14 [398664703,296071777,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,23,524221,524287] cert58
  have v59:= accept 14 [296071777,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,71635063,34668511,23,524221,524287] cert59
  have v60:= cut [296071777,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,23,524221,524287] 398664703 (by decide) v58 v59
  have v61:= accept 14 [398664703,138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,34668511,23,524221,524287] cert61
  have v62:= accept 14 [138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,71635063,34668511,23,524221,524287] cert62
  have v63:= cut [138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,71635063,34668511,23,524221,524287] 398664703 (by decide) v61 v62
  have v64:= cut [138674047,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,23,524221,524287] 296071777 (by decide) v60 v63
  have v65:= accept 14 [398664703,296071777,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,23,524221,524287] cert65
  have v66:= accept 14 [296071777,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,138674047,71635063,34668511,23,524221,524287] cert66
  have v67:= cut [296071777,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,23,524221,524287] 398664703 (by decide) v65 v66
  have v68:= accept 14 [398664703,69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,138674047,71635063,34668511,23,524221,524287] cert68
  have v69:= accept 14 [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [398664703,296071777,138674047,71635063,34668511,23,524221,524287] cert69
  have v70:= cut [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,138674047,71635063,34668511,23,524221,524287] 398664703 (by decide) v68 v69
  have v71:= cut [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,23,524221,524287] 296071777 (by decide) v67 v70
  have v72:= cut [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,23,524221,524287] 138674047 (by decide) v64 v71
  have v73:= cut [69337087,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] 71635063 (by decide) v57 v72
  have v74:= accept 14 [296071777,138674047,71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,23,524221,524287] cert74
  have v75:= accept 14 [138674047,71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [296071777,69337087,34668511,23,524221,524287] cert75
  have v76:= cut [138674047,71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,23,524221,524287] 296071777 (by decide) v74 v75
  have v77:= accept 15 [71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,69337087,34668511,23,524221,524287] cert77
  have v78:= cut [71635063,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,23,524221,524287] 138674047 (by decide) v76 v77
  have v79:= accept 15 [138674047,25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,34668511,23,524221,524287] cert79
  have v80:= accept 15 [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,69337087,34668511,23,524221,524287] cert80
  have v81:= cut [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,34668511,23,524221,524287] 138674047 (by decide) v79 v80
  have v82:= cut [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,23,524221,524287] 71635063 (by decide) v78 v81
  have v83:= cut [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,23,524221,524287] 69337087 (by decide) v73 v82
  have v84:= cut [25745371,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 34668511 (by decide) v50 v83
  have v85:= accept 14 [277348087,71635063,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] cert85
  have v86:= accept 14 [71635063,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,25745371,23,524221,524287] cert86
  have v87:= cut [71635063,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] 277348087 (by decide) v85 v86
  have v88:= accept 15 [277348087,69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,25745371,23,524221,524287] cert88
  have v89:= accept 15 [69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,25745371,23,524221,524287] cert89
  have v90:= cut [69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,25745371,23,524221,524287] 277348087 (by decide) v88 v89
  have v91:= cut [69337087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] 71635063 (by decide) v87 v90
  have v92:= accept 14 [277348087,71635063,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,23,524221,524287] cert92
  have v93:= accept 14 [71635063,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,69337087,25745371,23,524221,524287] cert93
  have v94:= cut [71635063,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,23,524221,524287] 277348087 (by decide) v92 v93
  have v95:= accept 15 [277348087,34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,25745371,23,524221,524287] cert95
  have v96:= accept 15 [34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [277348087,71635063,69337087,25745371,23,524221,524287] cert96
  have v97:= cut [34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,25745371,23,524221,524287] 277348087 (by decide) v95 v96
  have v98:= cut [34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,23,524221,524287] 71635063 (by decide) v94 v97
  have v99:= cut [34668511,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] 69337087 (by decide) v91 v98
  have v100:= accept 14 [138674047,71635063,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,23,524221,524287] cert100
  have v101:= accept 14 [71635063,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,34668511,25745371,23,524221,524287] cert101
  have v102:= cut [71635063,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,23,524221,524287] 138674047 (by decide) v100 v101
  have v103:= accept 15 [138674047,69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,25745371,23,524221,524287] cert103
  have v104:= accept 15 [69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,71635063,34668511,25745371,23,524221,524287] cert104
  have v105:= cut [69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,34668511,25745371,23,524221,524287] 138674047 (by decide) v103 v104
  have v106:= cut [69337087,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,23,524221,524287] 71635063 (by decide) v102 v105
  have v107:= accept 14 [138674047,71635063,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,23,524221,524287] cert107
  have v108:= accept 14 [71635063,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [138674047,69337087,34668511,25745371,23,524221,524287] cert108
  have v109:= cut [71635063,6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,23,524221,524287] 138674047 (by decide) v107 v108
  have v110:= accept 12 [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [71635063,69337087,34668511,25745371,23,524221,524287] cert110
  have v111:= cut [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,23,524221,524287] 71635063 (by decide) v109 v110
  have v112:= cut [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,23,524221,524287] 69337087 (by decide) v106 v111
  have v113:= cut [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,23,524221,524287] 34668511 (by decide) v99 v112
  have v114:= cut [6204103,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 25745371 (by decide) v84 v113
  have v115:= accept 14 [69337087,34668511,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,23,524221,524287] cert115
  have v116:= accept 14 [34668511,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,6204103,23,524221,524287] cert116
  have v117:= cut [34668511,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,23,524221,524287] 69337087 (by decide) v115 v116
  have v118:= accept 14 [69337087,25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,6204103,23,524221,524287] cert118
  have v119:= accept 14 [25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,6204103,23,524221,524287] cert119
  have v120:= cut [25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,6204103,23,524221,524287] 69337087 (by decide) v118 v119
  have v121:= cut [25745371,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,23,524221,524287] 34668511 (by decide) v117 v120
  have v122:= accept 14 [69337087,34668511,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,23,524221,524287] cert122
  have v123:= accept 12 [34668511,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,25745371,6204103,23,524221,524287] cert123
  have v124:= cut [34668511,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,23,524221,524287] 69337087 (by decide) v122 v123
  have v125:= accept 13 [69337087,1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,6204103,23,524221,524287] cert125
  have v126:= accept 12 [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,6204103,23,524221,524287] cert126
  have v127:= cut [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,6204103,23,524221,524287] 69337087 (by decide) v125 v126
  have v128:= cut [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,23,524221,524287] 34668511 (by decide) v124 v127
  have v129:= cut [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,23,524221,524287] 25745371 (by decide) v121 v128
  have v130:= cut [1685503,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 6204103 (by decide) v114 v129
  have v131:= accept 12 [38766583,34668511,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] cert131
  have v132:= accept 12 [34668511,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,1685503,23,524221,524287] cert132
  have v133:= cut [34668511,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] 38766583 (by decide) v131 v132
  have v134:= accept 12 [69337087,38766583,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,1685503,23,524221,524287] cert134
  have v135:= accept 12 [38766583,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,1685503,23,524221,524287] cert135
  have v136:= cut [38766583,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,1685503,23,524221,524287] 69337087 (by decide) v134 v135
  have v137:= accept 12 [69337087,25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,34668511,1685503,23,524221,524287] cert137
  have v138:= accept 12 [25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,38766583,34668511,1685503,23,524221,524287] cert138
  have v139:= cut [25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,34668511,1685503,23,524221,524287] 69337087 (by decide) v137 v138
  have v140:= cut [25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,1685503,23,524221,524287] 38766583 (by decide) v136 v139
  have v141:= cut [25745371,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] 34668511 (by decide) v133 v140
  have v142:= accept 12 [38766583,34668511,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,1685503,23,524221,524287] cert142
  have v143:= accept 12 [34668511,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,25745371,1685503,23,524221,524287] cert143
  have v144:= cut [34668511,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,1685503,23,524221,524287] 38766583 (by decide) v142 v143
  have v145:= accept 12 [69337087,38766583,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,1685503,23,524221,524287] cert145
  have v146:= accept 12 [38766583,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [69337087,34668511,25745371,1685503,23,524221,524287] cert146
  have v147:= cut [38766583,6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,1685503,23,524221,524287] 69337087 (by decide) v145 v146
  have v148:= accept 13 [6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [38766583,34668511,25745371,1685503,23,524221,524287] cert148
  have v149:= cut [6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,1685503,23,524221,524287] 38766583 (by decide) v147 v148
  have v150:= cut [6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,1685503,23,524221,524287] 34668511 (by decide) v144 v149
  have v151:= cut [6204103,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] 25745371 (by decide) v141 v150
  have v152:= accept 12 [34668511,25745371,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,23,524221,524287] cert152
  have v153:= accept 12 [25745371,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,6204103,1685503,23,524221,524287] cert153
  have v154:= cut [25745371,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,23,524221,524287] 34668511 (by decide) v152 v153
  have v155:= accept 12 [34668511,4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,1685503,23,524221,524287] cert155
  have v156:= accept 12 [4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [34668511,25745371,6204103,1685503,23,524221,524287] cert156
  have v157:= cut [4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [25745371,6204103,1685503,23,524221,524287] 34668511 (by decide) v155 v156
  have v158:= cut [4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,23,524221,524287] 25745371 (by decide) v154 v157
  have v159:= cut [4845823,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] 6204103 (by decide) v151 v158
  have v160:= accept 13 [6204103,1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,23,524221,524287] cert160
  have v161:= accept 11 [1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,1685503,23,524221,524287] cert161
  have v162:= cut [1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,23,524221,524287] 6204103 (by decide) v160 v161
  have v163:= cut [1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,23,524221,524287] 4845823 (by decide) v159 v162
  have v164:= cut [1083391,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 1685503 (by decide) v130 v163
  have v165:= accept 10 [1685503,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,23,524221,524287] cert165
  have v166:= accept 10 [4845823,1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,23,524221,524287] cert166
  have v167:= accept 10 [1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,1083391,23,524221,524287] cert167
  have v168:= cut [1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,23,524221,524287] 4845823 (by decide) v166 v167
  have v169:= cut [1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,23,524221,524287] 1685503 (by decide) v165 v168
  have v170:= cut [1083007,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 1083391 (by decide) v164 v169
  have v171:= accept 13 [6204103,3113647,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] cert171
  have v172:= accept 11 [3113647,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1083007,23,524221,524287] cert172
  have v173:= cut [3113647,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] 6204103 (by decide) v171 v172
  have v174:= accept 11 [8951737,6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,23,524221,524287] cert174
  have v175:= accept 11 [17328127,6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1083007,23,524221,524287] cert175
  have v176:= accept 11 [6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [17328127,8951737,3113647,1083007,23,524221,524287] cert176
  have v177:= cut [6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1083007,23,524221,524287] 17328127 (by decide) v175 v176
  have v178:= cut [6204103,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,23,524221,524287] 8951737 (by decide) v174 v177
  have v179:= accept 11 [8951737,1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1083007,23,524221,524287] cert179
  have v180:= accept 11 [1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,6204103,3113647,1083007,23,524221,524287] cert180
  have v181:= cut [1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1083007,23,524221,524287] 8951737 (by decide) v179 v180
  have v182:= cut [1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,23,524221,524287] 6204103 (by decide) v178 v181
  have v183:= cut [1685503,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] 3113647 (by decide) v173 v182
  have v184:= accept 12 [6204103,4845823,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,23,524221,524287] cert184
  have v185:= accept 11 [4845823,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,1685503,1083007,23,524221,524287] cert185
  have v186:= cut [4845823,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,23,524221,524287] 6204103 (by decide) v184 v185
  have v187:= accept 10 [6204103,3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,1083007,23,524221,524287] cert187
  have v188:= accept 10 [3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,1685503,1083007,23,524221,524287] cert188
  have v189:= cut [3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,1685503,1083007,23,524221,524287] 6204103 (by decide) v187 v188
  have v190:= cut [3113647,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,23,524221,524287] 4845823 (by decide) v186 v189
  have v191:= accept 11 [8951737,6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,23,524221,524287] cert191
  have v192:= accept 11 [17328127,6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1685503,1083007,23,524221,524287] cert192
  have v193:= accept 11 [6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [17328127,8951737,3113647,1685503,1083007,23,524221,524287] cert193
  have v194:= cut [6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,3113647,1685503,1083007,23,524221,524287] 17328127 (by decide) v192 v193
  have v195:= cut [6204103,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,23,524221,524287] 8951737 (by decide) v191 v194
  have v196:= accept 11 [8951737,4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1685503,1083007,23,524221,524287] cert196
  have v197:= accept 10 [4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [8951737,6204103,3113647,1685503,1083007,23,524221,524287] cert197
  have v198:= cut [4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1685503,1083007,23,524221,524287] 8951737 (by decide) v196 v197
  have v199:= cut [4845823,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,23,524221,524287] 6204103 (by decide) v195 v198
  have v200:= accept 11 [6204103,1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,3113647,1685503,1083007,23,524221,524287] cert200
  have v201:= accept 11 [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,4845823,3113647,1685503,1083007,23,524221,524287] cert201
  have v202:= cut [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,3113647,1685503,1083007,23,524221,524287] 6204103 (by decide) v200 v201
  have v203:= cut [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,23,524221,524287] 4845823 (by decide) v199 v202
  have v204:= cut [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,23,524221,524287] 3113647 (by decide) v190 v203
  have v205:= cut [1083391,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] 1685503 (by decide) v183 v204
  have v206:= accept 10 [3113647,1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,23,524221,524287] cert206
  have v207:= accept 11 [6204103,1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083391,1083007,23,524221,524287] cert207
  have v208:= accept 11 [1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [6204103,3113647,1083391,1083007,23,524221,524287] cert208
  have v209:= cut [1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083391,1083007,23,524221,524287] 6204103 (by decide) v207 v208
  have v210:= cut [1685503,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,23,524221,524287] 3113647 (by decide) v206 v209
  have v211:= accept 9 [3113647,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,23,524221,524287] cert211
  have v212:= accept 10 [4845823,775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,23,524221,524287] cert212
  have v213:= accept 10 [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,3113647,1685503,1083391,1083007,23,524221,524287] cert213
  have v214:= cut [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,23,524221,524287] 4845823 (by decide) v212 v213
  have v215:= cut [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,23,524221,524287] 3113647 (by decide) v211 v214
  have v216:= cut [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,23,524221,524287] 1685503 (by decide) v210 v215
  have v217:= cut [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,23,524221,524287] 1083391 (by decide) v205 v216
  have v218:= cut [775513,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 1083007 (by decide) v170 v217
  have v219:= accept 11 [4315903,1685503,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] cert219
  have v220:= accept 10 [1685503,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,775513,23,524221,524287] cert220
  have v221:= cut [1685503,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] 4315903 (by decide) v219 v220
  have v222:= accept 12 [4315903,1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,775513,23,524221,524287] cert222
  have v223:= accept 12 [1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,775513,23,524221,524287] cert223
  have v224:= cut [1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,775513,23,524221,524287] 4315903 (by decide) v222 v223
  have v225:= cut [1083391,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] 1685503 (by decide) v221 v224
  have v226:= accept 9 [1685503,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,775513,23,524221,524287] cert226
  have v227:= accept 8 [4315903,1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,775513,23,524221,524287] cert227
  have v228:= accept 10 [1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,1083391,775513,23,524221,524287] cert228
  have v229:= cut [1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,775513,23,524221,524287] 4315903 (by decide) v227 v228
  have v230:= cut [1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,775513,23,524221,524287] 1685503 (by decide) v226 v229
  have v231:= cut [1083007,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] 1083391 (by decide) v225 v230
  have v232:= accept 11 [3113647,1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,775513,23,524221,524287] cert232
  have v233:= accept 8 [4315903,1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,775513,23,524221,524287] cert233
  have v234:= accept 10 [1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1083007,775513,23,524221,524287] cert234
  have v235:= cut [1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083007,775513,23,524221,524287] 4315903 (by decide) v233 v234
  have v236:= cut [1685503,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,775513,23,524221,524287] 3113647 (by decide) v232 v235
  have v237:= accept 8 [4315903,3113647,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,775513,23,524221,524287] cert237
  have v238:= accept 10 [3113647,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,1685503,1083007,775513,23,524221,524287] cert238
  have v239:= cut [3113647,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,775513,23,524221,524287] 4315903 (by decide) v237 v238
  have v240:= accept 10 [4315903,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,775513,23,524221,524287] cert240
  have v241:= accept 8 [4826071,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1685503,1083007,775513,23,524221,524287] cert241
  have v242:= accept 10 [4845823,1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4826071,4315903,3113647,1685503,1083007,775513,23,524221,524287] cert242
  have v243:= accept 9 [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4845823,4826071,4315903,3113647,1685503,1083007,775513,23,524221,524287] cert243
  have v244:= cut [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4826071,4315903,3113647,1685503,1083007,775513,23,524221,524287] 4845823 (by decide) v242 v243
  have v245:= cut [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1685503,1083007,775513,23,524221,524287] 4826071 (by decide) v241 v244
  have v246:= cut [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083007,775513,23,524221,524287] 4315903 (by decide) v240 v245
  have v247:= cut [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083007,775513,23,524221,524287] 3113647 (by decide) v239 v246
  have v248:= cut [1083391,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,775513,23,524221,524287] 1685503 (by decide) v236 v247
  have v249:= accept 9 [3113647,1685503,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,775513,23,524221,524287] cert249
  have v250:= accept 10 [1685503,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1083391,1083007,775513,23,524221,524287] cert250
  have v251:= cut [1685503,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,775513,23,524221,524287] 3113647 (by decide) v249 v250
  have v252:= accept 11 [3113647,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,775513,23,524221,524287] cert252
  have v253:= accept 9 [4315903,3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,775513,23,524221,524287] cert253
  have v254:= accept 11 [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [4315903,3113647,1685503,1083391,1083007,775513,23,524221,524287] cert254
  have v255:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [3113647,1685503,1083391,1083007,775513,23,524221,524287] 4315903 (by decide) v253 v254
  have v256:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1685503,1083391,1083007,775513,23,524221,524287] 3113647 (by decide) v252 v255
  have v257:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083391,1083007,775513,23,524221,524287] 1685503 (by decide) v251 v256
  have v258:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [1083007,775513,23,524221,524287] 1083391 (by decide) v248 v257
  have v259:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [775513,23,524221,524287] 1083007 (by decide) v231 v258
  have v260:= cut [3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] [23,524221,524287] 775513 (by decide) v218 v259
  exact v260
end E1052Z23Blocked


namespace E1052TwentyThreeInside

open scoped BigOperators

/-- The mandatory thirteen primes leave insufficient abundance for any
additional simple prime below 246550. -/
private theorem high_floor {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2)
    (hX : ∀ x ∈ ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ),
      x ∈ P) :
    ∀ p ∈ P, p < 246550 →
      p ∈ ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ) := by
  classical
  let X : Finset ℕ := {3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111}
  have hs : X ⊆ P := by
    intro x hx
    apply hX x
    simpa only [X, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using hx
  have core_abundance : (∏ q ∈ X, (1 + 1 / (q : ℚ))) =
      226458687003349221376 / 113229802757782419515 := by
    norm_num [X, Finset.prod_insert]
  intro p hp hsmall
  by_contra hnot
  have hpX : p ∉ X := by
    intro hx
    exact hnot (by simpa only [X, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using hx)
  have hi : insert p X ⊆ P := Finset.insert_subset_iff.mpr ⟨hp,hs⟩
  have hcmp := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q : ℕ => 1 + 1 / (q : ℚ)) hi (fun _ _ => by positivity)
    (fun q _ _ => by
      have h : 0 ≤ 1 / (q : ℚ) := by positivity
      linarith)
  rw [Finset.prod_insert hpX, core_abundance] at hcmp
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).pos
  have hpBound : (p : ℚ) ≤ 246549 := by exact_mod_cast (show p ≤ 246549 by omega)
  have hrec : (1 : ℚ) / 246549 ≤ 1 / (p : ℚ) := one_div_le_one_div_of_le hp0 hpBound
  have hm := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℚ)) hrec)
    (by norm_num : (0 : ℚ) ≤ 226458687003349221376 / 113229802757782419515)
  have hlarge :
      (2 : ℚ) < (1 + 1 / 246549) * (226458687003349221376 / 113229802757782419515) :=
    by norm_num
  exact (not_lt_of_ge (hlarge.trans_le (hm.trans hcmp)).le) hprod

/-- Instantiate the parent's physical setup and give the checked search
its initial lists and the abundance-derived cutoff. -/
theorem branch_disjunction_of {n : ℕ}
    (replay : ∀ {m K K' : ℕ} {P : Finset ℕ},
      (Nat.Prime 23 ∧ 5 ≤ (23 : ℕ) ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
        ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
        0 < K ∧ K ≤ K' ∧ (K' : ℚ) / (K : ℚ) ≤ ((23 : ℚ) ^ 32 + 1) / (23 : ℚ) ^ 32 ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
        (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m) →
      (∀ p, p ∈ P ↔ p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 23) →
      ((∀ x ∈ ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ), x ∈ P) ∧
        ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ).Nodup ∧
        (∀ y ∈ ([23,524221,524287] : List ℕ), y ∉ P) ∧
        ∀ p ∈ P, p < 246550 → p ∈ ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ)) →
      False)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (exponent : n.factorization 23 % 256 = 0)
    (h4 : padicValNat 2 n % 4 = 2)
    (core : ∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p ∣ n)
    (large : 64 ≤ padicValNat 2 n) (h16927 : 16927 ∣ n) (h262111 : 262111 ∣ n) :
    524221 ∣ n ∨ 524287 ∣ n := by
  classical
  by_contra hno
  have no524221 : ¬ 524221 ∣ n := fun h => hno (Or.inl h)
  have no524287 : ¬ 524287 ∣ n := fun h => hno (Or.inr h)
  have he32 : n.factorization 23 % 32 = 0 := by omega
  obtain ⟨P,m,K,K',C,initial,hPn⟩ := OMA.ZR2H2S.setup2 hn
    (by norm_num : Nat.Prime 23) (by decide) unique he32 h4 large
  have hXP : ∀ x ∈ ([3,5,7,13,103,367,733,823,4231,8191,8461,16927,262111] : List ℕ),
      x ∈ P := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact initial.1 3 (by simp)
    · exact initial.1 5 (by simp)
    all_goals
      refine (hPn _).mpr ⟨by norm_num, ?_, by decide, by decide⟩
      first | exact h16927 | exact h262111 | exact core _ (by decide)
  have hnotY : ∀ y ∈ ([23,524221,524287] : List ℕ), y ∉ P := by
    intro y hy hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact ((hPn 23).mp hmem).2.2.2 rfl
    · exact no524221 ((hPn 524221).mp hmem).2.1
    · exact no524287 ((hPn 524287).mp hmem).2.1
  have hEq := OMA.ZR2H2S.balance_q C
  have hKpos : (0 : ℚ) < K := by exact_mod_cast C.2.2.2.2.1
  have hKle : (K : ℚ) ≤ K' := by exact_mod_cast C.2.2.2.2.2.1
  have hratio : (1 : ℚ) ≤ (K' : ℚ) / (K : ℚ) :=
    (le_div_iff₀ hKpos).mpr (by simpa using hKle)
  have hbin : (1 : ℚ) < 1 + 1 / (2 : ℚ)^m := by
    have hp : (0 : ℚ) < 1 / (2 : ℚ)^m := by positivity
    linarith
  have hnorm : (1 : ℚ) < (1 + 1 / (2 : ℚ)^m) * ((K' : ℚ) / K) :=
    hbin.trans_le (by simpa using
      mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ)^m))
  have hprod : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2 := by
    by_contra! h
    have h' : 2 < (1 + 1 / (2 : ℚ)^m) * ((K' : ℚ) / K) * 2 := by
      simpa using mul_lt_mul_of_pos_right hnorm (show (0 : ℚ) < 2 by norm_num)
    have h'' : (1 + 1 / (2 : ℚ)^m) * ((K' : ℚ) / K) * 2 ≤ 2 := by
      simpa only [hEq] using mul_le_mul_of_nonneg_left h (le_trans (by norm_num) hnorm.le)
    exact (not_lt_of_ge h'') h'
  exact replay C hPn ⟨hXP,by decide,hnotY,high_floor (fun q hq => (C.2.2.1 q hq).1) hprod hXP⟩

end E1052TwentyThreeInside


namespace E1052TwentyThreeInside

/-- In the selected pair branch, at least one of the two remaining
candidate primes divides the unitary perfect number. -/
theorem branch_disjunction {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (exponent : n.factorization 23 % 256 = 0)
    (h4 : padicValNat 2 n % 4 = 2)
    (core : ∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p ∣ n)
    (large : 64 ≤ padicValNat 2 n) (h16927 : 16927 ∣ n) (h262111 : 262111 ∣ n) :
    524221 ∣ n ∨ 524287 ∣ n := by
  refine branch_disjunction_of ?_ hn unique exponent h4 core large h16927 h262111
  intro m K K' P C hPn hSt
  let Out : List ℕ → List ℕ → Prop := fun X Y =>
    ((∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < 246550 → p ∈ X) → False
  apply (E1052Z23Blocked.result Out ?_ ?_) hSt
  · intro X Y q hq yes no h
    by_cases hqP : q ∈ P
    · exact yes (OMA.ZR2H2S.incl h hqP hq)
    · exact no (OMA.ZR2H2S.excl h hqP)
  · intro subProdsLe powMod comp opens opensCons succProd candsA cands memB dead minOpt firstLive upOkA jOf lowOkA search closed k X Y hCertified hState
    exact OMA.ZR2H2S.chunk_sound
        (subProdsLe := ⟨subProdsLe, fun _ => rfl, fun _ _ _ => rfl⟩)
        (powMod := ⟨powMod, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
        (comp := ⟨comp, fun _ => rfl⟩)
        (opens := ⟨opens, fun _ => rfl⟩)
        (opensCons := ⟨opensCons, fun _ _ _ => rfl⟩)
        (succProd := ⟨succProd, fun _ => rfl⟩)
        (candsA := ⟨candsA, fun _ _ _ => rfl⟩)
        (cands := ⟨cands, fun _ _ _ => rfl⟩)
        (memB := ⟨memB, fun _ => rfl, fun _ _ _ => rfl⟩)
        (dead := ⟨dead, fun _ _ _ => rfl⟩)
        (minOpt := ⟨minOpt, rfl, fun _ _ => rfl⟩)
        (firstLive := ⟨firstLive, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
        (upOkA := ⟨upOkA, fun _ _ => rfl⟩)
        (jOf := ⟨jOf, fun _ _ => rfl⟩)
        (lowOkA := ⟨lowOkA, fun _ _ _ _ _ => rfl⟩)
        (search := ⟨search, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩)
        C [0] (fun hc => absurd ((hPn 0).mp (hc 0 (by simp))).1 Nat.not_prime_zero)
        k X Y 246550 (by decide) hCertified hState

end E1052TwentyThreeInside


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1

-- The cases where the two selected primes are not both present.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 256 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (¬16927 ∣ n ∨ ¬262111 ∣ n) → padicValNat 2 n ≤ B

-- The first remaining supplier configuration inside the selected pair.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 256 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    16927 ∣ n → 262111 ∣ n → 524221 ∣ n → padicValNat 2 n ≤ B

-- When the first alternative is absent, the second must occur.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 256 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    16927 ∣ n → 262111 ∣ n → ¬524221 ∣ n → 524287 ∣ n → padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨A, outside⟩ ⟨B, firstCase⟩ ⟨D, secondCase⟩
  refine ⟨max 63 (max A (max B D)), ?_⟩
  intro n hn unique exponent h20 h28 h4 core
  have hA : A ≤ max 63 (max A (max B D)) :=
    (le_max_left A (max B D)).trans (le_max_right 63 _)
  have hB : B ≤ max 63 (max A (max B D)) :=
    (le_max_left B D).trans ((le_max_right A _).trans (le_max_right 63 _))
  have hD : D ≤ max 63 (max A (max B D)) :=
    (le_max_right B D).trans ((le_max_right A _).trans (le_max_right 63 _))
  by_cases small : padicValNat 2 n ≤ 63
  · exact small.trans (le_max_left _ _)
  have large : 64 ≤ padicValNat 2 n := by omega
  by_cases h16927 : 16927 ∣ n
  · by_cases h262111 : 262111 ∣ n
    · have alternatives := E1052TwentyThreeInside.branch_disjunction
        hn unique exponent h4 core large h16927 h262111
      by_cases h524221 : 524221 ∣ n
      · exact (firstCase n hn unique exponent h20 h28 h4 core h16927 h262111 h524221).trans hB
      · exact (secondCase n hn unique exponent h20 h28 h4 core h16927 h262111 h524221
          (alternatives.resolve_left h524221)).trans hD
    · exact (outside n hn unique exponent h20 h28 h4 core (Or.inr h262111)).trans hA
  · exact (outside n hn unique exponent h20 h28 h4 core (Or.inl h16927)).trans hA

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1
