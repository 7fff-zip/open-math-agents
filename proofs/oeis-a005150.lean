import OMAStatements.S_oeis_a005150

-- Conjectures: Bill McEachen and Ya-Ping Lu, OEIS A005150. Statement: @jrflga.
-- Conway atom data: https://en.wikipedia.org/wiki/Look-and-say_sequence#Cosmological_decay
-- Proof: @my-other-github-account (Hermes), https://github.com/my-other-github-account/oeis-a005150-proof
-- Atoms.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def atom (i : ℕ) : List ℕ := if i < 92 then (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then [2, 2] else [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]) else (if i < 3 then [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2] else (if i < 4 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2] else [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]))) else (if i < 8 then (if i < 6 then [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2] else (if i < 7 then [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2] else [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2])) else (if i < 9 then [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2] else (if i < 10 then [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2] else [1, 2, 3, 2, 2, 2, 1, 1, 2])))) else (if i < 17 then (if i < 14 then (if i < 12 then [3, 1, 1, 3, 3, 2, 2, 1, 1, 2] else (if i < 13 then [1, 1, 1, 3, 2, 2, 2, 1, 1, 2] else [1, 3, 2, 2, 1, 1, 2])) else (if i < 15 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2] else (if i < 16 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 2] else [1, 3, 2, 1, 1, 2]))) else (if i < 20 then (if i < 18 then [3, 1, 1, 2] else (if i < 19 then [1, 1, 1, 2] else [1, 2])) else (if i < 21 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2] else (if i < 22 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2] else [1, 3, 2, 1, 1, 3, 1, 2]))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then [3, 1, 1, 3, 2] else [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]) else (if i < 26 then [1, 3, 1, 2, 2, 1, 1, 2] else (if i < 27 then [3, 2, 1, 1, 2] else [1, 1, 1, 3, 3, 1, 1, 2]))) else (if i < 31 then (if i < 29 then [1, 3, 1, 1, 1, 2] else (if i < 30 then [3, 1, 2] else [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2])) else (if i < 32 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2] else (if i < 33 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2] else [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2])))) else (if i < 40 then (if i < 37 then (if i < 35 then [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2] else (if i < 36 then [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2] else [1, 3, 2, 1, 1, 2, 2, 1, 1, 2])) else (if i < 38 then [3, 1, 1, 2, 1, 1, 2] else (if i < 39 then [1, 1, 1, 2, 1, 3, 3] else [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]))) else (if i < 43 then (if i < 41 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1] else (if i < 42 then [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1] else [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1])) else (if i < 44 then [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1] else (if i < 45 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1] else [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1])))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1] else [3, 1, 1, 3, 1, 1, 2, 2, 1, 1]) else (if i < 49 then [1, 1, 1, 3, 1, 2, 2, 1] else (if i < 50 then [1, 3, 2, 1, 1] else [3, 1, 1, 2, 2, 2, 1]))) else (if i < 54 then (if i < 52 then [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1] else (if i < 53 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1] else [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1])) else (if i < 55 then [1, 3, 2, 1, 1, 3, 2, 1] else (if i < 56 then [3, 1, 1, 3, 1, 1] else [1, 1, 1, 3, 1])))) else (if i < 63 then (if i < 60 then (if i < 58 then [1, 3, 2, 1, 1, 3, 3, 1, 1, 2] else (if i < 59 then [3, 1, 1, 3, 1, 1, 1, 2] else [1, 1, 1, 3, 1, 2])) else (if i < 61 then [1, 3, 2] else (if i < 62 then [3, 1, 1, 3, 3, 2] else [1, 1, 1, 3, 2, 2, 2]))) else (if i < 66 then (if i < 64 then [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2] else (if i < 65 then [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2] else [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2])) else (if i < 67 then [1, 3, 2, 1, 1, 3, 2] else (if i < 68 then [3, 1, 1, 3, 1, 1, 2, 2, 2] else [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2]))))) else (if i < 80 then (if i < 74 then (if i < 71 then (if i < 70 then [1, 3, 2, 1, 1, 3, 1, 1, 1, 2] else [3, 1, 1, 3, 1, 2]) else (if i < 72 then [1, 1, 1, 3, 2] else (if i < 73 then [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3] else [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]))) else (if i < 77 then (if i < 75 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3] else (if i < 76 then [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3] else [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3])) else (if i < 78 then [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3] else (if i < 79 then [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3] else [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3])))) else (if i < 86 then (if i < 83 then (if i < 81 then [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3] else (if i < 82 then [1, 2, 3, 2, 2, 2, 1, 1, 3] else [3, 1, 1, 3, 3, 2, 2, 1, 1, 3])) else (if i < 84 then [1, 1, 1, 3, 2, 2, 2, 1, 1, 3] else (if i < 85 then [1, 3, 2, 2, 1, 1, 3] else [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3]))) else (if i < 89 then (if i < 87 then [1, 1, 1, 3, 1, 2, 2, 1, 1, 3] else (if i < 88 then [1, 3, 2, 1, 1, 3] else [3, 1, 1, 3])) else (if i < 90 then [1, 1, 1, 3] else (if i < 91 then [1, 3] else [3]))))))) else []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def decay (i : ℕ) : List ℕ := if i < 92 then (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then [0] else [71, 90, 0, 19, 2]) else (if i < 3 then [1] else (if i < 4 then [31, 19, 2] else [3]))) else (if i < 8 then (if i < 6 then [4] else (if i < 7 then [5] else [6])) else (if i < 9 then [7] else (if i < 10 then [8] else [9])))) else (if i < 17 then (if i < 14 then (if i < 12 then [60, 10] else (if i < 13 then [11] else [12])) else (if i < 15 then [66, 13] else (if i < 16 then [14] else [15]))) else (if i < 20 then (if i < 18 then [16] else (if i < 19 then [17] else [18])) else (if i < 21 then [66, 90, 0, 19, 26] else (if i < 22 then [20] else [21]))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then [22] else [23, 13]) else (if i < 26 then [24] else (if i < 27 then [25] else [29, 26]))) else (if i < 31 then (if i < 29 then [27] else (if i < 30 then [28] else [62, 19, 88, 0, 19, 29])) else (if i < 32 then [66, 30] else (if i < 33 then [31, 10] else [32])))) else (if i < 40 then (if i < 37 then (if i < 35 then [33] else (if i < 36 then [34] else [35])) else (if i < 38 then [36] else (if i < 39 then [37, 91] else [38, 0, 19, 42]))) else (if i < 43 then (if i < 41 then [67, 39] else (if i < 42 then [40] else [41])) else (if i < 44 then [62, 19, 42] else (if i < 45 then [66, 43] else [44])))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then [45] else [46]) else (if i < 49 then [47] else (if i < 50 then [48] else [60, 49]))) else (if i < 54 then (if i < 52 then [62, 19, 50] else (if i < 53 then [66, 51] else [52])) else (if i < 55 then [53] else (if i < 56 then [54] else [55])))) else (if i < 63 then (if i < 60 then (if i < 58 then [56, 0, 19, 26] else (if i < 59 then [57] else [58])) else (if i < 61 then [59] else (if i < 62 then [60, 19, 29] else [61]))) else (if i < 66 then (if i < 64 then [62, 19, 26] else (if i < 65 then [66, 63] else [64])) else (if i < 67 then [65] else (if i < 68 then [66, 60] else [67, 19, 26]))))) else (if i < 80 then (if i < 74 then (if i < 71 then (if i < 70 then [68] else [69]) else (if i < 72 then [70] else (if i < 73 then [71, 90, 0, 19, 73] else [72]))) else (if i < 77 then (if i < 75 then [31, 19, 73] else (if i < 76 then [74] else [75])) else (if i < 78 then [76] else (if i < 79 then [77] else [78])))) else (if i < 86 then (if i < 83 then (if i < 81 then [79] else (if i < 82 then [80] else [60, 81])) else (if i < 84 then [82] else (if i < 85 then [83] else [66, 84]))) else (if i < 89 then (if i < 87 then [85] else (if i < 88 then [86] else [87])) else (if i < 90 then [88] else (if i < 91 then [89] else [90]))))))) else []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seed8 : (Nat.digits 10 (a 8)).reverse = [71, 49].flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step0 : describe (atom 0) = (decay 0).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step1 : describe (atom 1) = (decay 1).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step2 : describe (atom 2) = (decay 2).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step3 : describe (atom 3) = (decay 3).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step4 : describe (atom 4) = (decay 4).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step5 : describe (atom 5) = (decay 5).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step6 : describe (atom 6) = (decay 6).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step7 : describe (atom 7) = (decay 7).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step8 : describe (atom 8) = (decay 8).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step9 : describe (atom 9) = (decay 9).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step10 : describe (atom 10) = (decay 10).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step11 : describe (atom 11) = (decay 11).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step12 : describe (atom 12) = (decay 12).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step13 : describe (atom 13) = (decay 13).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step14 : describe (atom 14) = (decay 14).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step15 : describe (atom 15) = (decay 15).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step16 : describe (atom 16) = (decay 16).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step17 : describe (atom 17) = (decay 17).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step18 : describe (atom 18) = (decay 18).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step19 : describe (atom 19) = (decay 19).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step20 : describe (atom 20) = (decay 20).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step21 : describe (atom 21) = (decay 21).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step22 : describe (atom 22) = (decay 22).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step23 : describe (atom 23) = (decay 23).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step24 : describe (atom 24) = (decay 24).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step25 : describe (atom 25) = (decay 25).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step26 : describe (atom 26) = (decay 26).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step27 : describe (atom 27) = (decay 27).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step28 : describe (atom 28) = (decay 28).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step29 : describe (atom 29) = (decay 29).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step30 : describe (atom 30) = (decay 30).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step31 : describe (atom 31) = (decay 31).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step32 : describe (atom 32) = (decay 32).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step33 : describe (atom 33) = (decay 33).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step34 : describe (atom 34) = (decay 34).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step35 : describe (atom 35) = (decay 35).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step36 : describe (atom 36) = (decay 36).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step37 : describe (atom 37) = (decay 37).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step38 : describe (atom 38) = (decay 38).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step39 : describe (atom 39) = (decay 39).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step40 : describe (atom 40) = (decay 40).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step41 : describe (atom 41) = (decay 41).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step42 : describe (atom 42) = (decay 42).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step43 : describe (atom 43) = (decay 43).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step44 : describe (atom 44) = (decay 44).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step45 : describe (atom 45) = (decay 45).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step46 : describe (atom 46) = (decay 46).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step47 : describe (atom 47) = (decay 47).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step48 : describe (atom 48) = (decay 48).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step49 : describe (atom 49) = (decay 49).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step50 : describe (atom 50) = (decay 50).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step51 : describe (atom 51) = (decay 51).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step52 : describe (atom 52) = (decay 52).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step53 : describe (atom 53) = (decay 53).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step54 : describe (atom 54) = (decay 54).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step55 : describe (atom 55) = (decay 55).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step56 : describe (atom 56) = (decay 56).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step57 : describe (atom 57) = (decay 57).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step58 : describe (atom 58) = (decay 58).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step59 : describe (atom 59) = (decay 59).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step60 : describe (atom 60) = (decay 60).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step61 : describe (atom 61) = (decay 61).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step62 : describe (atom 62) = (decay 62).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step63 : describe (atom 63) = (decay 63).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step64 : describe (atom 64) = (decay 64).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step65 : describe (atom 65) = (decay 65).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step66 : describe (atom 66) = (decay 66).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step67 : describe (atom 67) = (decay 67).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step68 : describe (atom 68) = (decay 68).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step69 : describe (atom 69) = (decay 69).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step70 : describe (atom 70) = (decay 70).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step71 : describe (atom 71) = (decay 71).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step72 : describe (atom 72) = (decay 72).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step73 : describe (atom 73) = (decay 73).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step74 : describe (atom 74) = (decay 74).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step75 : describe (atom 75) = (decay 75).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step76 : describe (atom 76) = (decay 76).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step77 : describe (atom 77) = (decay 77).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step78 : describe (atom 78) = (decay 78).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step79 : describe (atom 79) = (decay 79).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step80 : describe (atom 80) = (decay 80).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step81 : describe (atom 81) = (decay 81).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step82 : describe (atom 82) = (decay 82).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step83 : describe (atom 83) = (decay 83).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step84 : describe (atom 84) = (decay 84).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step85 : describe (atom 85) = (decay 85).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step86 : describe (atom 86) = (decay 86).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step87 : describe (atom 87) = (decay 87).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step88 : describe (atom 88) = (decay 88).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step89 : describe (atom 89) = (decay 89).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step90 : describe (atom 90) = (decay 90).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step91 : describe (atom 91) = (decay 91).flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem atom_step (i : ℕ) (h : i < 92) : describe (atom i) = (decay i).flatMap atom := by
  interval_cases i
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41
  · exact step42
  · exact step43
  · exact step44
  · exact step45
  · exact step46
  · exact step47
  · exact step48
  · exact step49
  · exact step50
  · exact step51
  · exact step52
  · exact step53
  · exact step54
  · exact step55
  · exact step56
  · exact step57
  · exact step58
  · exact step59
  · exact step60
  · exact step61
  · exact step62
  · exact step63
  · exact step64
  · exact step65
  · exact step66
  · exact step67
  · exact step68
  · exact step69
  · exact step70
  · exact step71
  · exact step72
  · exact step73
  · exact step74
  · exact step75
  · exact step76
  · exact step77
  · exact step78
  · exact step79
  · exact step80
  · exact step81
  · exact step82
  · exact step83
  · exact step84
  · exact step85
  · exact step86
  · exact step87
  · exact step88
  · exact step89
  · exact step90
  · exact step91
end OMA.S_oeis_a005150

-- Adj.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def neighbors (i : ℕ) : List ℕ := if i < 92 then (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then [14, 15, 16, 17, 18, 19, 64, 65, 66] else [27, 28, 29, 64, 65, 66]) else (if i < 3 then [27, 28, 29, 64, 65, 66] else (if i < 4 then [28, 64, 66] else [29, 64, 65]))) else (if i < 8 then (if i < 6 then [27, 65, 66] else (if i < 7 then [28, 64, 66] else [29, 64, 65])) else (if i < 9 then [27, 65, 66] else (if i < 10 then [28, 52, 64, 66] else [29, 52, 53, 64, 65, 85])))) else (if i < 17 then (if i < 14 then (if i < 12 then [27, 53, 54, 65, 66] else (if i < 13 then [28, 31, 52, 54, 55, 64, 66] else [3, 20, 29, 31, 53, 55, 56, 64, 65, 67, 74])) else (if i < 15 then [21, 27, 56, 65, 68] else (if i < 16 then [22, 28, 57, 66, 69] else [23, 29, 58, 67, 70, 85]))) else (if i < 20 then (if i < 18 then [24, 27, 40, 59, 71, 86] else (if i < 19 then [1, 25, 28, 41, 60, 72, 87] else [2, 26, 29, 42, 50, 73, 88])) else (if i < 21 then [60] else (if i < 22 then [11] else [12]))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then [13] else [3, 4, 21, 32, 54, 57, 65, 66, 75]) else (if i < 26 then [4, 5, 14, 22, 33, 44, 55, 58, 66, 76, 85] else (if i < 27 then [5, 6, 14, 15, 23, 34, 45, 56, 59, 77, 86] else [6, 15, 24]))) else (if i < 31 then (if i < 29 then [7, 16, 25] else (if i < 30 then [8, 17, 26] else [9, 18])) else (if i < 32 then [10, 19] else (if i < 33 then [86] else [87])))) else (if i < 40 then (if i < 37 then (if i < 35 then [88] else (if i < 36 then [89] else [90])) else (if i < 38 then [91] else (if i < 39 then [0] else [0]))) else (if i < 43 then (if i < 41 then [0] else (if i < 42 then [0] else [0])) else (if i < 44 then [0] else (if i < 45 then [0] else [0])))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then [0] else [0]) else (if i < 49 then [0] else (if i < 50 then [0] else [0]))) else (if i < 54 then (if i < 52 then [0] else (if i < 53 then [0] else [0])) else (if i < 55 then [0] else (if i < 56 then [0] else [0])))) else (if i < 63 then (if i < 60 then (if i < 58 then [7, 15, 16, 35, 46, 78] else (if i < 59 then [8, 16, 17, 36, 47, 79] else [9, 17, 18, 37, 48, 80])) else (if i < 61 then [10, 18, 19, 38, 49, 81] else (if i < 62 then [18] else [19]))) else (if i < 66 then (if i < 64 then [57, 60, 87] else (if i < 65 then [11, 58, 61, 82, 88] else [12, 59, 62, 83, 89])) else (if i < 67 then [13, 30, 43, 51, 60, 63, 84, 90] else (if i < 68 then [19, 39] else [46, 87]))))) else (if i < 80 then (if i < 74 then (if i < 71 then (if i < 70 then [47, 88] else [48, 89]) else (if i < 72 then [49, 90] else (if i < 73 then [0] else [0]))) else (if i < 77 then (if i < 75 then [0] else (if i < 76 then [0] else [0])) else (if i < 78 then [0] else (if i < 79 then [0] else [0])))) else (if i < 86 then (if i < 83 then (if i < 81 then [0] else (if i < 82 then [0] else [0])) else (if i < 84 then [0] else (if i < 85 then [0] else [0]))) else (if i < 89 then (if i < 87 then [0] else (if i < 88 then [0] else [0])) else (if i < 90 then [0] else (if i < 91 then [0] else [0]))))))) else []
def allowed (i j : ℕ) := (neighbors i).contains j
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def chain : List ℕ → Bool
 | i :: j :: l => allowed i j && chain (j::l)
 | _ => true
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seed_chain : chain [71, 49] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decay_chain_check : (List.range 92).all (fun i => chain (decay i) && (decay i).all (· < 92) && !(decay i).isEmpty) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem boundary_check : (List.range 92).all (fun i => (neighbors i).all (fun j => (atom i).getLast? != (atom j).head? && allowed ((decay i).getLast! ) ((decay j).head!))) = true := by decide +kernel
end OMA.S_oeis_a005150

-- Horner.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pars : List (List ℕ) := [[0, 1, 20, 30, 39, 57, 72], [2], [1, 3], [4], [5], [6], [7], [8], [9], [10], [11, 32], [12], [13], [14, 24], [15], [16], [17], [18], [19], [1, 3, 20, 30, 30, 39, 43, 51, 57, 61, 63, 68, 72, 74], [21], [22], [23], [24], [25], [26], [20, 27, 57, 63, 68], [28], [29], [27, 30, 61], [31], [3, 32, 74], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [39, 43], [44], [45], [46], [47], [48], [49], [50], [51], [52], [53], [54], [55], [56], [57], [58], [59], [60], [11, 50, 61, 67, 82], [62], [30, 43, 51, 63], [64], [65], [66], [14, 20, 31, 44, 52, 64, 67, 85], [40, 68], [69], [70], [71], [1, 72], [73], [72, 74], [75], [76], [77], [78], [79], [80], [81], [82], [83], [84], [85], [86], [87], [88], [30, 89], [90], [1, 20, 72, 91], [38]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stepV (v : List ℤ) : List ℤ := pars.map fun l => (l.map fun i => v[i]!).sum
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def startV : List ℤ := [13, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 3, 6, 2, 2, 3, 8, 5, 8, 1, 2, 2, 3, 7, 4, 6, 3, 1, 6, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 1, 2, 4, 5, 5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tagDim := 92
end OMA.S_oeis_a005150

-- SeedVector.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
def seedList : List ℕ := [71, 49]
set_option maxRecDepth 8192 in
def countVec (l : List ℕ) : List ℤ := (List.range 92).map (fun i => (l.count i : ℤ))
set_option maxRecDepth 8192 in
def U0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U6 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U9 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U10 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
def U11 : List ℤ := [3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 3, 0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
set_option maxRecDepth 8192 in
def U12 : List ℤ := [3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 1, 3, 2, 0, 0, 0, 2, 1, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]
set_option maxRecDepth 8192 in
def U13 : List ℤ := [4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 0, 3, 1, 3, 2, 2, 0, 0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
def U14 : List ℤ := [5, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 3, 1, 3, 2, 2, 3, 0, 2, 1, 1, 2, 2, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 2, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]
set_option maxRecDepth 8192 in
def U15 : List ℤ := [8, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 1, 3, 2, 2, 3, 8, 2, 1, 1, 2, 2, 3, 7, 0, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 1, 4, 1, 2, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]
set_option maxRecDepth 8192 in
def U16 : List ℤ := [11, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 3, 3, 2, 2, 3, 8, 5, 1, 1, 2, 2, 3, 7, 4, 2, 3, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 4, 1, 2, 4, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 1]
set_option maxRecDepth 8192 in
theorem u0_eq : countVec seedList = U0 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u0_step : stepV U0 = U1 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u1_step : stepV U1 = U2 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u2_step : stepV U2 = U3 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u3_step : stepV U3 = U4 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u4_step : stepV U4 = U5 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u5_step : stepV U5 = U6 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u6_step : stepV U6 = U7 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u7_step : stepV U7 = U8 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u8_step : stepV U8 = U9 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u9_step : stepV U9 = U10 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u10_step : stepV U10 = U11 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u11_step : stepV U11 = U12 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u12_step : stepV U12 = U13 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u13_step : stepV U13 = U14 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u14_step : stepV U14 = U15 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u15_step : stepV U15 = U16 := by decide +kernel
set_option maxRecDepth 8192 in
theorem u16_step : stepV U16 = startV := by decide +kernel
set_option maxRecDepth 8192 in
theorem seed_advance : stepV^[17] (countVec seedList) = startV := by
  rw [u0_eq]
  change stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (U0))))))))))))))))) = startV
  rw [u0_step, u1_step, u2_step, u3_step, u4_step, u5_step, u6_step, u7_step, u8_step, u9_step, u10_step, u11_step, u12_step, u13_step, u14_step, u15_step, u16_step]
end OMA.S_oeis_a005150

-- Lift.lean
namespace OMA.S_oeis_a005150
abbrev Vect := ℕ → ℤ
def liftV (v : List ℤ) : Vect := fun i => v[i]?.getD 0
def trans : Vect →ₗ[ℤ] Vect where
  toFun f i := (((pars[i]?.getD []).map f)).sum
  map_add' f g := by
    funext i; change (((pars[i]?.getD []).map (fun j => f j + g j))).sum = ((pars[i]?.getD []).map f).sum + ((pars[i]?.getD []).map g).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [add_add_add_comm]
  map_smul' a f := by
    funext i; change (((pars[i]?.getD []).map (fun j => a * f j))).sum = a * ((pars[i]?.getD []).map f).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [mul_add]
theorem lift_step (v : List ℤ) : liftV (stepV v) = trans (liftV v) := by
  funext i; simp only [liftV, stepV, List.getElem?_map, trans, LinearMap.coe_mk, AddHom.coe_mk]
  cases pars[i]? with
  | none => simp
  | some l => simp [getElem!_def, Option.getD]; rfl
theorem tagDim_eq : tagDim = 92 := rfl
end OMA.S_oeis_a005150

-- Rec.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
def scEval (h : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c::cs, n => c*h n + scEval h cs (n+1)
set_option maxRecDepth 8192 in
def obs (g : Vect →ₗ[ℤ] ℤ) (v : List ℤ) (n : ℕ) := g ((trans^n) (liftV v))
set_option maxRecDepth 8192 in
def coeff73 : List ℤ := [6, -3, 0, -9, -2, 5, 3, 6, -7, -4, 2, 9, 10, -6, -19, -10, 14, 22, -3, -13, -13, 10, 9, 1, -14, -5, 5, -5, 12, 12, -1, -4, -3, -16, 4, 9, -10, 8, 0, 5, 12, -20, -11, -2, 14, 18, -1, -5, -16, -4, 3, -5, 8, 9, 8, -1, -13, -7, 1, 6, 3, 0, 0, 0, -2, -3, -1, 3, 4, 0, -2, -2, 0, 1]
end OMA.S_oeis_a005150

-- Counts.lean
namespace OMA.S_oeis_a005150
set_option maxHeartbeats 3000000 in
abbrev cv (l : List ℕ) := liftV (countVec l)
set_option maxHeartbeats 3000000 in
theorem cv_at (l : List ℕ) (i : ℕ) : cv l i = if i < 92 then (l.count i : ℤ) else 0 := by
  simp only [cv, liftV, countVec, List.getElem?_map, List.getElem?_range]
  by_cases h : i < 92
  · have hi : i < (List.range 92).length := by simpa using h
    simp [h, List.getElem?_eq_getElem hi]
  · have hi : (List.range 92).length ≤ i := by simpa using Nat.le_of_not_gt h
    simp [h, List.getElem?_eq_none hi]
set_option maxHeartbeats 3000000 in
theorem cv_app (a b : List ℕ) : cv (a++b) = cv a + cv b := by
  funext i; simp only [Pi.add_apply, cv_at]; split <;> simp [List.count_append]
set_option maxHeartbeats 3000000 in
theorem cv_nil : cv [] = 0 := by funext i; simp [cv_at]
set_option maxHeartbeats 3000000 in
def rowOK (i j : ℕ) := decide ((decay i).count j = (pars[j]?.getD []).count i)
set_option maxHeartbeats 3000000 in
theorem row0 : (List.range 92).all (rowOK 0) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row1 : (List.range 92).all (rowOK 1) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row2 : (List.range 92).all (rowOK 2) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row3 : (List.range 92).all (rowOK 3) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row4 : (List.range 92).all (rowOK 4) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row5 : (List.range 92).all (rowOK 5) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row6 : (List.range 92).all (rowOK 6) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row7 : (List.range 92).all (rowOK 7) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row8 : (List.range 92).all (rowOK 8) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row9 : (List.range 92).all (rowOK 9) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row10 : (List.range 92).all (rowOK 10) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row11 : (List.range 92).all (rowOK 11) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row12 : (List.range 92).all (rowOK 12) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row13 : (List.range 92).all (rowOK 13) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row14 : (List.range 92).all (rowOK 14) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row15 : (List.range 92).all (rowOK 15) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row16 : (List.range 92).all (rowOK 16) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row17 : (List.range 92).all (rowOK 17) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row18 : (List.range 92).all (rowOK 18) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row19 : (List.range 92).all (rowOK 19) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row20 : (List.range 92).all (rowOK 20) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row21 : (List.range 92).all (rowOK 21) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row22 : (List.range 92).all (rowOK 22) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row23 : (List.range 92).all (rowOK 23) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row24 : (List.range 92).all (rowOK 24) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row25 : (List.range 92).all (rowOK 25) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row26 : (List.range 92).all (rowOK 26) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row27 : (List.range 92).all (rowOK 27) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row28 : (List.range 92).all (rowOK 28) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row29 : (List.range 92).all (rowOK 29) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row30 : (List.range 92).all (rowOK 30) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row31 : (List.range 92).all (rowOK 31) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row32 : (List.range 92).all (rowOK 32) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row33 : (List.range 92).all (rowOK 33) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row34 : (List.range 92).all (rowOK 34) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row35 : (List.range 92).all (rowOK 35) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row36 : (List.range 92).all (rowOK 36) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row37 : (List.range 92).all (rowOK 37) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row38 : (List.range 92).all (rowOK 38) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row39 : (List.range 92).all (rowOK 39) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row40 : (List.range 92).all (rowOK 40) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row41 : (List.range 92).all (rowOK 41) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row42 : (List.range 92).all (rowOK 42) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row43 : (List.range 92).all (rowOK 43) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row44 : (List.range 92).all (rowOK 44) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row45 : (List.range 92).all (rowOK 45) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row46 : (List.range 92).all (rowOK 46) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row47 : (List.range 92).all (rowOK 47) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row48 : (List.range 92).all (rowOK 48) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row49 : (List.range 92).all (rowOK 49) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row50 : (List.range 92).all (rowOK 50) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row51 : (List.range 92).all (rowOK 51) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row52 : (List.range 92).all (rowOK 52) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row53 : (List.range 92).all (rowOK 53) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row54 : (List.range 92).all (rowOK 54) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row55 : (List.range 92).all (rowOK 55) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row56 : (List.range 92).all (rowOK 56) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row57 : (List.range 92).all (rowOK 57) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row58 : (List.range 92).all (rowOK 58) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row59 : (List.range 92).all (rowOK 59) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row60 : (List.range 92).all (rowOK 60) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row61 : (List.range 92).all (rowOK 61) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row62 : (List.range 92).all (rowOK 62) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row63 : (List.range 92).all (rowOK 63) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row64 : (List.range 92).all (rowOK 64) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row65 : (List.range 92).all (rowOK 65) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row66 : (List.range 92).all (rowOK 66) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row67 : (List.range 92).all (rowOK 67) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row68 : (List.range 92).all (rowOK 68) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row69 : (List.range 92).all (rowOK 69) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row70 : (List.range 92).all (rowOK 70) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row71 : (List.range 92).all (rowOK 71) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row72 : (List.range 92).all (rowOK 72) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row73 : (List.range 92).all (rowOK 73) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row74 : (List.range 92).all (rowOK 74) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row75 : (List.range 92).all (rowOK 75) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row76 : (List.range 92).all (rowOK 76) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row77 : (List.range 92).all (rowOK 77) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row78 : (List.range 92).all (rowOK 78) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row79 : (List.range 92).all (rowOK 79) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row80 : (List.range 92).all (rowOK 80) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row81 : (List.range 92).all (rowOK 81) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row82 : (List.range 92).all (rowOK 82) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row83 : (List.range 92).all (rowOK 83) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row84 : (List.range 92).all (rowOK 84) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row85 : (List.range 92).all (rowOK 85) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row86 : (List.range 92).all (rowOK 86) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row87 : (List.range 92).all (rowOK 87) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row88 : (List.range 92).all (rowOK 88) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row89 : (List.range 92).all (rowOK 89) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row90 : (List.range 92).all (rowOK 90) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row91 : (List.range 92).all (rowOK 91) = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem row_cert (i : ℕ) (hi : i<92) : (List.range 92).all (rowOK i) = true := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
set_option maxHeartbeats 3000000 in
theorem tally (l : List ℕ) (i : ℕ) (hi : i < 92) : (l.map (cv [i])).sum = (l.count i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, cv_at, List.count_cons]
    by_cases h : a=i
    · subst a; simp [hi, add_comm]
    · simp [h, Ne.symm h]
set_option maxHeartbeats 3000000 in
theorem cv_single (i : ℕ) (hi : i < 92) : cv (decay i) = trans (cv [i]) := by
  funext j
  change cv (decay i) j = ((pars[j]?.getD []).map (cv [i])).sum
  rw [tally _ i hi, cv_at]; split
  · rename_i hj; exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (row_cert i hi) j (List.mem_range.mpr hj))
  · rename_i hj; have hl : pars.length = 92 := by decide
    rw [List.getElem?_eq_none (by omega : pars.length ≤ j)]; rfl
set_option maxHeartbeats 3000000 in
theorem cv_decay (l : List ℕ) (h : ∀ i ∈ l, i<92) : cv (l.flatMap decay) = trans (cv l) := by
  induction l with
  | nil => simp [cv_nil]
  | cons i l ih =>
    have h₁ := cv_single i (h _ (by simp)); have h₂ := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons, cv_app, h₁, h₂, ← map_add, ← cv_app]; rfl

end OMA.S_oeis_a005150

-- Separated.lean
namespace OMA.S_oeis_a005150
private def push (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1,d)]
  | (c,e)::r => if d=e then (c+1,e)::r else (1,d)::(c,e)::r
private theorem runs_cons' (d : ℕ) (l : List ℕ) : runs (d::l) = push d (runs l) := rfl
private theorem runs_first (d : ℕ) (l : List ℕ) : ∃ c r, runs (d::l)=(c,d)::r := by
  rw [runs_cons']; cases runs l with
  | nil => exact ⟨1,[],rfl⟩
  | cons p r => obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
private theorem push_append (d : ℕ) (p : ℕ × ℕ) (r s : List (ℕ × ℕ)) :
    push d ((p::r)++s) = push d (p::r) ++ s := by
  obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
theorem runs_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) : runs (l++r)=runs l++runs r := by
  induction l with
  | nil => simp [runs]
  | cons d l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons e r =>
        have hd : d ≠ e := by simpa using h
        obtain ⟨c,t,ht⟩ := runs_first e r
        change push d (runs (e::r)) = [(1,d)] ++ runs (e::r)
        rw [ht]; simp [push,hd]
    | cons e l =>
      have hh : (e::l).getLast? ≠ r.head? := by simpa using h
      obtain ⟨c,t,ht⟩ := runs_first e l
      change push d (runs ((e::l)++r)) = push d (runs (e::l)) ++ runs r
      rw [ih hh, ht, push_append]
theorem describe_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) :
    describe (l++r) = describe l ++ describe r := by simp [describe,runs_sep l r h]
end OMA.S_oeis_a005150

-- Words.lean
namespace OMA.S_oeis_a005150
def ids : ℕ → List ℕ
  | 0 => seedList
  | n+1 => (ids n).flatMap decay
abbrev GoodIDs (l : List ℕ) := ∀ i ∈ l, i<92
theorem decay_info (i : ℕ) (hi : i<92) : chain (decay i) = true ∧ GoodIDs (decay i) ∧ decay i ≠ [] := by
  have h := List.all_eq_true.mp decay_chain_check i (List.mem_range.mpr hi)
  simpa [and_assoc, List.all_eq_true, GoodIDs] using h
theorem ids_good (n : ℕ) : GoodIDs (ids n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro i hi; obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi; exact (decay_info j (ih j hj)).2.1 i h
theorem ids_cv (n : ℕ) : cv (ids n) = (trans^n) (cv seedList) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ids, cv_decay _ (ids_good n), ih, pow_succ']; rfl
theorem lift_iter (v : List ℤ) (n : ℕ) : liftV (stepV^[n] v) = (trans^n) (liftV v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', lift_step, ih, pow_succ']; rfl
theorem ids_from25 (n : ℕ) : cv (ids (n+17)) = (trans^n) (liftV startV) := by
  rw [ids_cv, pow_add, Module.End.mul_apply, ← seed_advance, lift_iter]

end OMA.S_oeis_a005150

-- ChainWords.lean
namespace OMA.S_oeis_a005150
abbrev Rel (i j : ℕ) := allowed i j = true
theorem chain_iff : ∀ l : List ℕ, chain l = true ↔ l.IsChain Rel
  | [] => by simp [chain]
  | [_] => by simp [chain]
  | i::j::l => by rw [chain, Bool.and_eq_true, chain_iff (j::l), List.isChain_cons_cons]
theorem bound_info {i j : ℕ} (hi : i<92) (hj : j<92) (h : Rel i j) :
    (atom i).getLast? ≠ (atom j).head? ∧ Rel (decay i).getLast! (decay j).head! := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp boundary_check i (List.mem_range.mpr hi)) j (by simpa [Rel,allowed] using h)
  simpa [Rel, h] using H
theorem keep_chain : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.flatMap decay).IsChain Rel
  | [], _, _ => by simp
  | [i], hg, _ => by simpa using (chain_iff _).1 (decay_info i (hg i (by simp))).1
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hdi := (decay_info i hi).2.2; have hdj := (decay_info j hj).2.2
    rw [List.flatMap_cons]; apply List.IsChain.append ((chain_iff _).mp (decay_info i hi).1) (keep_chain (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht)
    intro x hx y hy
    have hb := (bound_info hi hj hij).2
    simp [List.flatMap_cons, hdj] at hy
    cases ei : decay i with
    | nil => contradiction
    | cons u us =>
      cases ej : decay j with
      | nil => contradiction
      | cons v vs => simp_all [List.getLast?_eq_some_getLast, List.getLast!] <;> assumption
theorem ids_chain (n : ℕ) : (ids n).IsChain Rel := by
  induction n with
  | zero => exact (chain_iff _).mp seed_chain
  | succ n ih => exact keep_chain _ (ids_good n) ih

end OMA.S_oeis_a005150

-- DigitWords.lean
namespace OMA.S_oeis_a005150
theorem alphabet_check : (List.range 92).all (fun i => !(atom i).isEmpty && (atom i).all (fun d => 0 < d && d < 4)) = true := by decide +kernel
theorem alphabet (i : ℕ) (hi : i<92) : atom i ≠ [] ∧ ∀ d ∈ atom i, 0 < d ∧ d < 4 := by
  simpa [List.all_eq_true] using List.all_eq_true.mp alphabet_check i (List.mem_range.mpr hi)
theorem describe_word : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → describe (l.flatMap atom) = (l.flatMap decay).flatMap atom
  | [], _, _ => rfl
  | [i], hg, _ => by simpa using atom_step i (hg i (by simp))
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hn := (alphabet j hj).1
    have h : (atom i).getLast? ≠ ((j::l).flatMap atom).head? := by
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hn]; exact (bound_info hi hj hij).1
    rw [List.flatMap_cons, describe_sep _ _ h, atom_step i hi, describe_word (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    simp [List.flatMap_cons]
theorem word_digit {l : List ℕ} (hg : GoodIDs l) {d : ℕ} (hd : d ∈ l.flatMap atom) : 0<d ∧ d<4 := by
  obtain ⟨i,hi,hd⟩ := List.mem_flatMap.mp hd; exact (alphabet i (hg i hi)).2 d hd
theorem ids_digits (n : ℕ) : (Nat.digits 10 (a (8+n))).reverse = (ids n).flatMap atom := by
  induction n with
  | zero => exact seed8
  | succ n ih =>
    have ha : a (8+(n+1)) = say (a (8+n)) := by
      unfold a; rw [show 8+(n+1)-1 = (8+n-1)+1 by omega, Function.iterate_succ_apply']
    rw [ha, say, ih, describe_word _ (ids_good n) (ids_chain n)]
    change (Nat.digits 10 (Nat.ofDigits 10 ((ids (n+1)).flatMap atom).reverse)).reverse = _
    rw [Nat.digits_ofDigits, List.reverse_reverse]
    · decide
    · intro d hd; have hh := word_digit (ids_good _) (List.mem_reverse.mp hd); omega
    · intro h hz
      have hm := List.getLast_mem h
      have hh := word_digit (ids_good _) (List.mem_reverse.mp hm); omega

end OMA.S_oeis_a005150

-- Observables.lean
namespace OMA.S_oeis_a005150
def weight (w : ℕ → ℤ) : Vect →ₗ[ℤ] ℤ := ∑ i ∈ Finset.range 92, w i • LinearMap.proj i
theorem weight_at (w : ℕ → ℤ) (v : Vect) : weight w v = ∑ i ∈ Finset.range 92, w i * v i := by simp [weight, LinearMap.sum_apply]
theorem weight_cv (w : ℕ → ℤ) (l : List ℕ) (hg : GoodIDs l) : weight w (cv l) = (l.map w).sum := by
  induction l with
  | nil => simp [cv_nil]
  | cons a l ih =>
    have h := hg a (by simp); have h' := ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    rw [show a::l = [a]++l by rfl, cv_app, map_add, h']; change _ + _ = w a + _; congr 1
    rw [weight_at]; trans w a * cv [a] a
    · apply Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr h)
      intro b hb hba; simp [cv_at, hba, Ne.symm hba]
    · simp [cv_at, h]
def digitsL (i : ℕ) : ℤ := (atom i).length
def digitsC (d i : ℕ) : ℤ := (atom i).count d
theorem sum_len (l : List ℕ) : (l.map digitsL).sum = ((l.flatMap atom).length : ℤ) := by induction l <;> simp_all [digitsL]
theorem sum_c (d : ℕ) (l : List ℕ) : (l.map (digitsC d)).sum = ((l.flatMap atom).count d : ℤ) := by induction l <;> simp_all [digitsC,List.count_append]
theorem len_obs (n : ℕ) : obs (weight digitsL) startV n = (len (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_len, ← ids_digits, List.length_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl
theorem c_obs (d n : ℕ) : obs (weight (digitsC d)) startV n = (c d (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_c, ← ids_digits, List.count_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl

end OMA.S_oeis_a005150

-- Changes.lean
namespace OMA.S_oeis_a005150
def diff (l : List ℕ) := (l.zip l.tail).countP (fun p => p.1 != p.2)
def nr (l : List ℕ) := diff l + (if l = [] then 0 else 1)
theorem nr_nil : nr [] = 0 := rfl
theorem nr_cons2 (a b : ℕ) (l : List ℕ) : nr (a::b::l) = nr (b::l) + (if a=b then 0 else 1) := by
  by_cases h : a=b <;> simp [nr, diff, List.zip_cons_cons, h, Nat.add_right_comm]
theorem nr_sep (a b : List ℕ) (h : a.getLast? ≠ b.head?) : nr (a++b) = nr a + nr b := by
  induction a with
  | nil => simp [nr_nil]
  | cons u a ih =>
    cases a with
    | nil => cases b with
      | nil => simp [nr_nil]
      | cons w b =>
        have hw : u ≠ w := by simpa using h
        change nr (u::w::b) = 1 + nr (w::b)
        simp [nr_cons2, hw, Nat.add_comm]
    | cons w a =>
      have ih' := ih (by simpa using h)
      change nr (u::w::(a++b)) = nr (u::w::a) + nr b
      rw [nr_cons2, nr_cons2]; change nr (w::(a++b)) = _ at ih'
      omega
def digitsD (i : ℕ) : ℤ := nr (atom i).reverse
theorem sum_d : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.map digitsD).sum = (nr (l.flatMap atom).reverse : ℤ)
  | [], _, _ => by simp [nr_nil]
  | [i], _, _ => by simp [digitsD]
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have h : ((j::l).flatMap atom).reverse.getLast? ≠ (atom i).reverse.head? := by
      rw [List.getLast?_reverse, List.head?_reverse, List.flatMap_cons, List.head?_append_of_ne_nil _ (alphabet j hj).1]
      exact Ne.symm (bound_info hi hj hij).1
    rw [List.map_cons, List.sum_cons, sum_d _ (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    change _ = (nr ((atom i ++ (j::l).flatMap atom).reverse) : ℤ)
    rw [List.reverse_append, nr_sep _ _ h]; simp [digitsD, add_comm]

end OMA.S_oeis_a005150

-- RegisteredObs.lean
namespace OMA.S_oeis_a005150
theorem ids_ne_nil (n : ℕ) : ids n ≠ [] := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ih
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (decay_info a (ids_good n a ha)).2.2
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hb⟩ : b ∈ (ids n).flatMap decay)
theorem dc_obs (n : ℕ) : obs (weight digitsD) startV n = (DC (a (25+n)) : ℤ) + 1 := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (ids_ne_nil (n+17))
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (alphabet a (ids_good _ a ha)).1
  have hn := List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hd⟩ : d ∈ (ids (n+17)).flatMap atom)
  have hh := ids_digits (n+17); rw [show 8+(n+17)=25+n by omega] at hh
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_d _ (ids_good _) (ids_chain _)]
  rw [nr, if_neg (by simpa using hn), ← hh, List.reverse_reverse]; rfl

end OMA.S_oeis_a005150

-- ErrorBound.lean
open scoped BigOperators
namespace OMA.S_oeis_a005150
/-- Finite weighted-remainder certificate implies a global geometric error bound. -/
theorem error_bound {b : ℕ} (E : Fin b → ℝ) (e : ℕ → ℝ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : ∑ i, |E i| * R ^ (i : ℕ) ≤ R ^ b)
    (hr : ∀ n, e (n+b) = ∑ i, E i * e (n+(i:ℕ)))
    (hi : ∀ i < b, |e i| ≤ C * R ^ i) : ∀ n, |e n| ≤ C * R ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < b
    · exact hi _ hn
    let t := n-b
    have ht : t+b=n := by dsimp [t]; omega
    rw [← ht, hr]
    calc
      _ ≤ ∑ i : Fin b, |E i * e (t+i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin b, (C*R^t) * (|E i| * R^(i:ℕ)) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        have hi' : t+(i:ℕ)<n := by have := i.isLt; omega
        calc
          _ ≤ |E i| * (C*R^(t+(i:ℕ))) := mul_le_mul_of_nonneg_left (ih _ hi') (abs_nonneg _)
          _ = _ := by rw [pow_add]; ring
      _ = (C*R^t) * ∑ i, |E i| * R^(i:ℕ) := (Finset.mul_sum ..).symm
      _ ≤ (C*R^t)*R^b := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [pow_add]; ring
end OMA.S_oeis_a005150

-- RootCert.lean
namespace OMA.S_oeis_a005150
def heval {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::l => (a:R)+x*heval x l
theorem heval_coe (x : ℚ) (l : List ℤ) : heval (x : ℝ) l = (heval x l : ℚ) := by induction l <;> simp_all [heval]
theorem heval_cts (l : List ℤ) : Continuous (fun x : ℝ => heval x l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
def lb : ℚ := 1303577269034296 / 10^15
def ub : ℚ := 1303577269034297 / 10^15
theorem ep_lo : heval lb coeff73 < 0 := by decide +kernel
theorem ep_hi : 0 < heval ub coeff73 := by decide +kernel
theorem root_exists : ∃ x ∈ Set.Icc (lb : ℝ) (ub : ℝ), heval x coeff73 = 0 := by
  have hab : (lb:ℝ) ≤ ub := by exact_mod_cast (by decide +kernel : lb ≤ ub)
  apply intermediate_value_Icc hab (heval_cts coeff73).continuousOn
  rw [heval_coe, heval_coe]; exact ⟨by exact_mod_cast le_of_lt ep_lo, by exact_mod_cast le_of_lt ep_hi⟩

end OMA.S_oeis_a005150

-- Synthetic.lean
namespace OMA.S_oeis_a005150
def evalS (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c::p,n => c*h n + evalS h p (n+1)
def applyQ (x : ℝ) (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | _::p,n => heval x p * h n + applyQ x h p (n+1)
theorem cast_evalS (h : ℕ → ℤ) (p : List ℤ) (n : ℕ) : evalS (fun j => (h j : ℝ)) p n = (scEval h p n : ℝ) := by
  induction p generalizing n with
  | nil => simp [evalS, scEval]
  | cons c p ih => simp [evalS, scEval, ih]
theorem div_id (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h p n - heval x p * h n = applyQ x h p (n+1) - x*applyQ x h p n := by
  induction p generalizing n with
  | nil => simp [applyQ, evalS, heval]
  | cons c p ih => simp only [evalS, heval, applyQ]; linarith only [ih (n+1)]
theorem projection_rule (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (hx : heval x p = 0) (hh : ∀ n, evalS h p n = 0) (n : ℕ) :
    applyQ x h p n = applyQ x h p 0 * x^n := by
  induction n with
  | zero => simp
  | succ n ih => have he := div_id x h p n; rw [hx, hh] at he; rw [pow_succ]; linear_combination x*ih - he

end OMA.S_oeis_a005150

-- Reduce.lean
namespace OMA.S_oeis_a005150
def plusP : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::p, b::q => (a+b)::plusP p q
theorem plusP_eval (h : ℕ → ℝ) (p q : List ℤ) (n : ℕ) : evalS h (plusP p q) n = evalS h p n + evalS h q n := by
  induction p generalizing q n with
  | nil => simp [plusP, evalS]
  | cons a p ih => cases q with
    | nil => simp [plusP, evalS]
    | cons b q => simp [plusP, evalS, ih]; ring
theorem scaleP_eval (h : ℕ → ℝ) (a : ℤ) (p : List ℤ) (n : ℕ) : evalS h (p.map (a*·)) n = a * evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp [evalS, ih]; ring
def timesP (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::q => plusP (p.map (a*·)) (0 :: timesP p q)
theorem timesP_zero (h : ℕ → ℝ) (p q : List ℤ) (hp : ∀ n, evalS h p n = 0) (n : ℕ) : evalS h (timesP p q) n = 0 := by
  induction q generalizing n with
  | nil => rfl
  | cons a q ih => simp [timesP, plusP_eval, scaleP_eval, evalS, hp, ih]
theorem powP_eval (h : ℕ → ℝ) (k n : ℕ) : evalS h (List.replicate k 0 ++ [1]) n = h (n+k) := by
  induction k generalizing n with
  | zero => simp [evalS]
  | succ k ih => rw [List.replicate_succ, List.cons_append,evalS,ih]; simp only [Int.cast_zero, zero_mul, zero_add]; congr 1 <;> omega
def remP : List ℤ := [-15618, -4083, -3252, 21030, 21166, 3300, -5242, -19664, 3230, 12730, 4617, -19879, -41158, -15938, 37176, 54316, 5316, -53065, -32764, 8553, 40363, 4808, -19530, -17595, 22947, 30436, 10416, 21008, -15260, -42612, -30196, -12756, -1947, 40165, 20057, -7589, 20008, -5658, -3968, -16348, -43654, 18801, 42579, 38012, -7234, -52373, -37377, -15768, 29514, 32910, 17497, 26455, -631, -23755, -39002, -27354, 12916, 27955, 18849, -1083, -8642, -6613, -5072, -3910, 2219, 9461, 9881, -258, -10553, -8068, -1022, 4429, 3372]
def quotP : List ℤ := [2603, 1982, 1533, 1166, 896, 689, 525, 401, 311, 236, 179, 142, 103, 83, 59, 49, 32, 28, 18, 15, 9, 9, 4, 4, 2, 2, 0, 1]
theorem reduce_check : plusP remP (timesP coeff73 quotP) = List.replicate 100 0 ++ [1] := by decide +kernel
theorem reduce_time (h : ℕ → ℝ) (hp : ∀ n, evalS h coeff73 n = 0) (n : ℕ) : h (n+100) = evalS h remP n := by rw [← powP_eval h 100 n, ← reduce_check, plusP_eval, timesP_zero _ _ _ hp, add_zero]

end OMA.S_oeis_a005150

-- Interval.lean
namespace OMA.S_oeis_a005150
abbrev RI := ℚ × ℚ
def encl (a : RI) (x : ℝ) := (a.1:ℝ) ≤ x ∧ x ≤ (a.2:ℝ)
def pt (a : ℚ) : RI := (a,a)
def iadd (a b : RI) : RI := (a.1+b.1,a.2+b.2)
def imul (a b : RI) : RI :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
theorem encl_pt (a : ℚ) : encl (pt a) (a:ℝ) := ⟨le_rfl, le_rfl⟩
theorem encl_add {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (iadd a b) (x+y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k; simp only [encl,iadd,Rat.cast_add]; constructor <;> linarith
theorem encl_mul {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (imul a b) (x*y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k
  simp only [encl, imul, Rat.cast_min, Rat.cast_max, Rat.cast_mul, min_le_iff, le_max_iff]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · constructor
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inl (Or.inl (mul_le_mul ha hc hc' hx))
      · exact Or.inr (Or.inl (le_trans (mul_nonpos_of_nonneg_of_nonpos (hx.trans hb) (le_of_not_ge hc')) (mul_nonneg hx hy)))
    · exact Or.inr (Or.inr (mul_le_mul hb hd hy (hx.trans hb)))
  · constructor
    · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_right hb (hc.trans hy)) (mul_le_mul_of_nonneg_left hc hx)))
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonneg_left hd hx) (mul_le_mul_of_nonpos_right ha hd')))
      · exact Or.inr (Or.inr (le_trans (mul_nonpos_of_nonneg_of_nonpos hx hy) (mul_nonneg (hx.trans hb) (le_of_not_ge hd'))))
  · constructor
    · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonpos_left hd (ha.trans hx)) (mul_le_mul_of_nonneg_right ha hy)))
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonneg_right hb hc')))
      · exact Or.inl (Or.inl (le_trans (mul_nonpos_of_nonpos_of_nonneg hx hy) (mul_nonneg_of_nonpos_of_nonpos (ha.trans hx) (le_of_not_ge hc'))))
  · constructor
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inr (Or.inr (le_trans (mul_le_mul_of_nonpos_right hb hd') (mul_le_mul_of_nonpos_left hd hx)))
      · exact Or.inl (Or.inr (le_trans (mul_nonpos_of_nonpos_of_nonneg (ha.trans hx) (le_of_not_ge hd')) (mul_nonneg_of_nonpos_of_nonpos hx hy)))
    · exact Or.inl (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonpos_right ha (hc.trans hy))))

end OMA.S_oeis_a005150

-- Residual.lean
namespace OMA.S_oeis_a005150
def denomQ (x : ℝ) (p : List ℤ) := applyQ x (fun n => x^n) p 0
noncomputable def amplitude (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := applyQ x h p 0 / denomQ x p
theorem evalS_pow (x : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => x^n) p n = heval x p*x^n := by
  induction p generalizing n with
  | nil => simp [evalS,heval]
  | cons c p ih => simp only [evalS,heval,ih,pow_succ]; ring
theorem evalS_sub (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => h n - A*g n) p n = evalS h p n - A*evalS g p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp only [evalS,ih]; ring
theorem applyQ_sub (x : ℝ) (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : applyQ x (fun n => h n - A*g n) p n = applyQ x h p n - A*applyQ x g p n := by
  induction p generalizing n with
  | nil => simp [applyQ]
  | cons c p ih => simp only [applyQ,ih]; ring
noncomputable def residual (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := fun n => h n - amplitude x p h * x^n
theorem residual_laws (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) (hx : heval x p = 0) (hd : denomQ x p ≠ 0) (hh : ∀ n, evalS h p n = 0) :
    (∀ n, evalS (residual x p h) p n = 0) ∧ (∀ n, applyQ x (residual x p h) p n = 0) := by
  have hz (n : ℕ) : evalS (residual x p h) p n = 0 := by
    unfold residual; rw [evalS_sub h (fun n => x^n), evalS_pow, hx, hh]; ring
  refine ⟨hz, fun n => ?_⟩; rw [projection_rule x _ p hx hz]; suffices H : applyQ x (residual x p h) p 0 = 0 by simp [H]
  unfold residual; rw [applyQ_sub x h (fun n => x^n)]
  change _ - (_ / denomQ x p) * denomQ x p = 0
  rw [div_mul_cancel₀ _ hd, sub_self]

end OMA.S_oeis_a005150

-- Coefficients.lean
namespace OMA.S_oeis_a005150
def qList (x : ℝ) : List ℤ → List ℝ
  | [] => []
  | _::p => heval x p :: qList x p
def dotS (h : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c::l, n => c*h n + dotS h l (n+1)
theorem dotQ (h : ℕ → ℝ) (x : ℝ) (p : List ℤ) (n : ℕ) : dotS h (qList x p) n = applyQ x h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [qList, dotS, applyQ, ih]
theorem dotZ (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : dotS h (p.map (Int.cast : ℤ → ℝ)) n = evalS h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [dotS, evalS, ih]
def diffC (u v : List ℝ) := List.zipWith (fun a b => a-3372*b) u v
theorem diffC_eval (h : ℕ → ℝ) (u v : List ℝ) (he : u.length = v.length) (n : ℕ) : dotS h (diffC u v) n = dotS h u n - 3372*dotS h v n := by
  induction u generalizing v n with
  | nil =>
    obtain rfl : v=[] := by simpa using he.symm
    simp [diffC,dotS]
  | cons a u ih => cases v with
    | nil => simp at he
    | cons b v => change (a-3372*b)*h n + dotS h (diffC u v) (n+1) = _; rw [ih _ (by simpa using he)]; simp [dotS]; ring
def padded := remP ++ [0]
def ec (x : ℝ) := diffC (padded.map Int.cast) (qList x coeff73)
theorem q_len (x : ℝ) (p : List ℤ) : (qList x p).length = p.length := by induction p <;> simp_all [qList]
theorem pad_eval (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h (p++[0]) n = evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons a p ih => simp [evalS,ih]
theorem ec_rule (x : ℝ) (e : ℕ → ℝ) (hp : ∀ n, evalS e coeff73 n = 0) (hq : ∀ n, applyQ x e coeff73 n = 0) (n : ℕ) : e (n+100) = dotS e (ec x) n := by
  rw [ec, diffC_eval, dotQ, dotZ, hq, mul_zero, sub_zero, padded, pad_eval, reduce_time e hp]
  rw [List.length_map,q_len]; decide +kernel

end OMA.S_oeis_a005150

-- Global.lean
namespace OMA.S_oeis_a005150
def normC (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::p => |a|+r*normC r p
theorem dot_bound (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (e : ℕ → ℝ) (p : List ℝ) (n : ℕ) (hh : ∀ j < p.length, |e (n+j)| ≤ C*r^(n+j)) : |dotS e p n| ≤ C*r^n*normC r p := by
  induction p generalizing n with
  | nil => simp [dotS,normC]
  | cons a p ih =>
    have h := hh 0 (by simp); simp only [Nat.add_zero] at h
    have ht := ih (n+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh (j+1) (by simpa using hj))
    simp only [dotS,normC]
    calc
      _ ≤ |a*e n| + |dotS e p (n+1)| := abs_add_le ..
      _ ≤ |a| *(C*r^n)+C*r^(n+1)*normC r p := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ht
      _ = _ := by rw [pow_succ]; ring
theorem global_bound (r : ℝ) (hr : 0 < r) (e : ℕ → ℝ) (p : List ℝ) (hlen : p.length ≤ 100) (hn : normC r p ≤ r^100) (he : ∀ n, e (n+100) = dotS e p n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |e n| ≤ C*r^n := by
  let C := ∑ i ∈ Finset.range 100, |e i| / r^i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 100
    · apply (div_le_iff₀ (pow_pos hr n)).mp
      exact Finset.single_le_sum (f := fun i => |e i| / r^i) (fun i _ => by positivity) (Finset.mem_range.mpr h)
    · let t := n-100
      have ht : t+100=n := by dsimp [t]; omega
      rw [← ht, he]; apply (dot_bound r C hr.le hC e p t (fun j hj => ih _ (by omega))).trans
      rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by positivity)

end OMA.S_oeis_a005150

-- Table.lean
namespace OMA.S_oeis_a005150
def inside (a b : RI) := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)
theorem widen {a b : RI} {z : ℝ} (ha : encl a z) (hb : inside a b = true) : encl b z := by
  obtain ⟨hl,hr⟩ := of_decide_eq_true hb
  exact ⟨(by exact_mod_cast hl : (b.1:ℝ) ≤ a.1).trans ha.1, ha.2.trans (by exact_mod_cast hr)⟩
def checkTab (root : RI) : List ℤ → List RI → Bool
  | [], [a] => inside (pt 0) a
  | c::cs, a::b::bs => inside (iadd (pt c) (imul root b)) a && checkTab root cs (b::bs)
  | _, _ => false
theorem tab_sound {x : ℝ} {r : RI} (hx : encl r x) : ∀ (p : List ℤ) (b : List RI), checkTab r p b = true → List.Forall₂ encl b (heval x p :: qList x p)
  | [], [a], h => .cons (widen (by simpa [heval] using encl_pt 0) h) .nil
  | c::cs, a::b::bs, h => by
    obtain ⟨hh,ht⟩ := (by simpa only [checkTab, Bool.and_eq_true] using h : inside _ _ = true ∧ checkTab _ _ _ = true)
    have ht' := tab_sound hx cs (b::bs) ht
    apply List.Forall₂.cons _ ht'
    apply widen _ hh; simpa [heval] using encl_add (encl_pt (c:ℚ)) (encl_mul hx (by cases ht'; assumption))

end OMA.S_oeis_a005150

-- NormCert.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def QT : List RI := [((mkRat (-489494513) 500000000000000),(mkRat 449289671 500000000000000)), ((mkRat (-920543971042681) 200000000000000),(mkRat (-4602718414893443) 1000000000000000)), ((mkRat (-614739108024151) 500000000000000),(mkRat (-1229477111150269) 1000000000000000)), ((mkRat (-94315714553623) 100000000000000),(mkRat (-943156297947017) 1000000000000000)), ((mkRat 6180564087645043 1000000000000000),(mkRat 1545141184461887 250000000000000)), ((mkRat 3137736550785859 500000000000000),(mkRat 6275473600354961 1000000000000000)), ((mkRat 489220367626003 500000000000000),(mkRat 978441117878531 1000000000000000)), ((mkRat (-775389120679277) 500000000000000),(mkRat (-1550777947838153) 1000000000000000)), ((mkRat (-2896175938597121) 500000000000000),(mkRat (-5792351652028921) 1000000000000000)), ((mkRat 463205423833601 500000000000000),(mkRat 231602755098997 250000000000000)), ((mkRat 1889573776979381 500000000000000),(mkRat 3779147686462439 1000000000000000)), ((mkRat 341204851492381 250000000000000),(mkRat 1364819507615723 1000000000000000)), ((mkRat (-5857098597374817) 1000000000000000),(mkRat (-1171419703880001) 200000000000000)), ((mkRat (-2432859021716743) 200000000000000),(mkRat (-12164295048767699) 1000000000000000)), ((mkRat (-1182188285844821) 250000000000000),(mkRat (-945750619498647) 200000000000000)), ((mkRat 5473878378990533 500000000000000),(mkRat 2736939198295289 250000000000000)), ((mkRat 16069440036722479 1000000000000000),(mkRat 8034720031862577 500000000000000)), ((mkRat 317501706401423 200000000000000),(mkRat 1587508552721401 1000000000000000)), ((mkRat (-3131765481476163) 200000000000000),(mkRat (-1957353423936311) 125000000000000)), ((mkRat (-121385472385141) 12500000000000),(mkRat (-9710837778621503) 1000000000000000)), ((mkRat 1261590811423617 500000000000000),(mkRat 2523181632198251 1000000000000000)), ((mkRat 1190814076893729 100000000000000),(mkRat 11908140776110631 1000000000000000)), ((mkRat 1463772661785413 1000000000000000),(mkRat 1463772667288223 1000000000000000)), ((mkRat (-361324349409179) 62500000000000),(mkRat (-2890594793162777) 500000000000000)), ((mkRat (-520198514628169) 100000000000000),(mkRat (-1300496285760861) 250000000000000)), ((mkRat 3374565920528813 500000000000000),(mkRat 6749131843541743 1000000000000000)), ((mkRat 9012992263789249 1000000000000000),(mkRat 9012992265694857 1000000000000000)), ((mkRat 3078446026265951 1000000000000000),(mkRat 1539223013863889 500000000000000)), ((mkRat 309856815478631 50000000000000),(mkRat 6197136310694011 1000000000000000)), ((mkRat (-890298385568843) 200000000000000),(mkRat (-2225745963491989) 500000000000000)), ((mkRat (-6310133015755807) 500000000000000),(mkRat (-12620266030851719) 1000000000000000)), ((mkRat (-8914136743209723) 1000000000000000),(mkRat (-1114267092837939) 125000000000000)), ((mkRat (-3769731844779837) 1000000000000000),(mkRat (-942432961097879) 250000000000000)), ((mkRat (-295238288924009) 500000000000000),(mkRat (-59047657755013) 100000000000000)), ((mkRat 118209513069889 10000000000000),(mkRat 5910475653608703 500000000000000)), ((mkRat 5999606998964277 1000000000000000),(mkRat 5999606999139563 1000000000000000)), ((mkRat (-1150830515500797) 500000000000000),(mkRat (-2301661030867131) 1000000000000000)), ((mkRat 1476387160137699 250000000000000),(mkRat 295277432032697 50000000000000)), ((mkRat (-200836901770387) 125000000000000),(mkRat (-803347607041987) 500000000000000)), ((mkRat (-49301111712491) 40000000000000),(mkRat (-1232527792751581) 1000000000000000)), ((mkRat (-597636973739711) 125000000000000),(mkRat (-4781095789871133) 1000000000000000)), ((mkRat (-12873111696976191) 1000000000000000),(mkRat (-1609138962117561) 125000000000000)), ((mkRat 5467177490984853 1000000000000000),(mkRat 5467177491012237 1000000000000000)), ((mkRat 6316149369183123 500000000000000),(mkRat 6316149369193621 500000000000000)), ((mkRat 11224726823601343 1000000000000000),(mkRat 70154542647609 6250000000000)), ((mkRat (-2128967144735967) 1000000000000000),(mkRat (-2128967144723621) 1000000000000000)), ((mkRat (-15441330270853607) 1000000000000000),(mkRat (-15441330270844149) 1000000000000000)), ((mkRat (-1384778890164283) 125000000000000),(mkRat (-5539115560653509) 500000000000000)), ((mkRat (-4662731750314331) 1000000000000000),(mkRat (-4662731750308777) 1000000000000000)), ((mkRat 8697043527066439 1000000000000000),(mkRat 2174260881767673 250000000000000)), ((mkRat 9740154134838931 1000000000000000),(mkRat 1948030826968437 200000000000000)), ((mkRat 258525301681277 50000000000000),(mkRat 40394578387719 7812500000000)), ((mkRat 1950499267519439 250000000000000),(mkRat 7801997070079661 1000000000000000)), ((mkRat (-151891978040493) 1000000000000000),(mkRat (-151891978039033) 1000000000000000)), ((mkRat (-1755149501958619) 250000000000000),(mkRat (-3510299003916681) 500000000000000)), ((mkRat (-2304519780244693) 200000000000000),(mkRat (-576129945061131) 50000000000000)), ((mkRat (-8072094498102679) 1000000000000000),(mkRat (-4036047249051019) 500000000000000)), ((mkRat 1890147066444311 500000000000000),(mkRat 378029413288911 100000000000000)), ((mkRat 8269777625744257 1000000000000000),(mkRat 516861101609039 62500000000000)), ((mkRat 5576790726897061 1000000000000000),(mkRat 2788395363448669 500000000000000)), ((mkRat (-40581529299799) 125000000000000),(mkRat (-324652234398181) 1000000000000000)), ((mkRat (-1275203362843741) 500000000000000),(mkRat (-2550406725687323) 1000000000000000)), ((mkRat (-1956467626638541) 1000000000000000),(mkRat (-1956467626638421) 1000000000000000)), ((mkRat (-1500845153650087) 1000000000000000),(mkRat (-1500845153649997) 1000000000000000)), ((mkRat (-1151328110194747) 1000000000000000),(mkRat (-28783202754867) 25000000000000)), ((mkRat 651033053402319 1000000000000000),(mkRat 651033053402369 1000000000000000)), ((mkRat 1400389965416873 500000000000000),(mkRat 1400389965416891 500000000000000)), ((mkRat 2915653733092021 1000000000000000),(mkRat 583130746618409 200000000000000)), ((mkRat (-4043980979857) 62500000000000),(mkRat (-12940739135539) 200000000000000)), ((mkRat (-48720545190247) 15625000000000),(mkRat (-1559057446087899) 500000000000000)), ((mkRat (-2391967830557323) 1000000000000000),(mkRat (-1195983915278659) 500000000000000)), ((mkRat (-300686303657087) 1000000000000000),(mkRat (-75171575914271) 250000000000000)), ((mkRat 162947158629287 125000000000000),(mkRat 1303577269034297 1000000000000000)), ((mkRat 1 1),(mkRat 1 1)), ((mkRat 0 1),(mkRat 0 1))]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def box : RI := (lb,ub)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem QT_checked : checkTab box coeff73 QT = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem q_encl {x : ℝ} (h : encl box x) : List.Forall₂ encl QT.tail (qList x coeff73) := by
  have hh := tab_sound h _ _ QT_checked
  cases hh with | cons _ ht => exact ht
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def ibDiff (l : List ℤ) (bs : List RI) : List RI := List.zipWith (fun z b => iadd (pt (z:ℚ)) (imul (pt (-3372)) b)) l bs
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ib_sound (l : List ℤ) (bs : List RI) (v : List ℝ) (h : List.Forall₂ encl bs v) : List.Forall₂ encl (ibDiff l bs) (diffC (l.map Int.cast) v) := by
  induction h generalizing l with
  | nil => cases l <;> exact .nil
  | cons hb ht ih => cases l with
    | nil => exact .nil
    | cons a l =>
      apply List.Forall₂.cons _ (ih l); convert encl_add (encl_pt (a:ℚ)) (encl_mul (encl_pt (-3372)) hb) using 1 <;> push_cast <;> ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def inorm (r : ℚ) : List RI → ℚ
  | [] => 0
  | a::l => max (-a.1) a.2 + r*inorm r l
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem inorm_sound {r : ℚ} (hr : 0 ≤ r) {l : List RI} {v : List ℝ} (h : List.Forall₂ encl l v) : normC r v ≤ (inorm r l : ℚ) := by
  induction h with
  | nil => simp [normC,inorm]
  | cons hb ht ih =>
    simp only [inorm,normC,Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_neg]
    apply add_le_add _ (mul_le_mul_of_nonneg_left ih (by exact_mod_cast hr))
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hb.1), hb.2.trans (le_max_right _ _)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def rate : ℚ := 129/100
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem norm_ok : inorm rate (ibDiff padded QT.tail) ≤ rate^100 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rate_bound {x : ℝ} (h : encl box x) : normC rate (ec x) ≤ (rate:ℝ)^100 := by
  have hh := inorm_sound (r:=rate) (by decide +kernel) (ib_sound padded _ _ (q_encl h))
  exact hh.trans (by exact_mod_cast norm_ok)

end OMA.S_oeis_a005150

-- Converge.lean
namespace OMA.S_oeis_a005150
theorem conv (x : ℝ) (hx : encl box x) (hp : heval x coeff73 = 0) (hd : denomQ x coeff73 ≠ 0) (h : ℕ → ℝ) (hh : ∀ n, evalS h coeff73 n = 0) : Filter.Tendsto (fun n => h n / x^n) Filter.atTop (nhds (amplitude x coeff73 h)) := by
  have hr : (0:ℝ) < rate := by norm_num [rate]
  have hxr : (rate:ℝ) < x := lt_of_lt_of_le (by norm_num [box, lb,rate] : (rate:ℝ) < (box.1:ℝ)) hx.1
  have hxp := hr.trans hxr
  obtain ⟨h1,h2⟩ := residual_laws x coeff73 h hp hd hh
  have hl : (ec x).length ≤ 100 := by simp only [ec,diffC,List.length_zipWith,List.length_map,q_len]; decide +kernel
  obtain ⟨C,hC,hb⟩ := global_bound rate hr _ _ hl (rate_bound hx) (ec_rule x _ h1 h2)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hxp.le) ((div_lt_one hxp).mpr hxr)
  apply Metric.tendsto_atTop.mpr; intro ε hε
  have ht' : Filter.Tendsto (fun n : ℕ => C*((rate:ℝ)/x)^n) Filter.atTop (nhds 0) := by simpa using ht.const_mul C
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht'.eventually_lt_const hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  have he : h n / x^n - amplitude x coeff73 h = residual x coeff73 h n / x^n := by unfold residual; field_simp
  rw [he, abs_div, abs_of_pos (pow_pos hxp n)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hb n) (pow_pos hxp n).le)
  simpa [div_pow, mul_div_assoc] using hN n hn

end OMA.S_oeis_a005150

-- FastDot.lean
namespace OMA.S_oeis_a005150
def dotI : List ℤ → List ℤ → ℤ
  | a::p,b::q => a*b+dotI p q
  | _,_ => 0
theorem dotI_range (f : ℕ → ℤ) (v : List ℤ) (n : ℕ) (hf : n=v.length) : dotI ((List.range n).map f) v = ∑ i ∈ Finset.range n, f i * liftV v i := by
  induction v generalizing f n with
  | nil => subst n; simp [dotI]
  | cons b q ih => subst n; simp only [List.length_cons, List.range_succ_eq_map, List.map_cons,List.map_map,dotI,Finset.sum_range_succ']
                   rw [ih _ _ rfl]; simp [liftV,add_comm,Function.comp_def]
def wd (f : ℕ → ℤ) := (List.range 92).map f
theorem dotI_weight (w : ℕ → ℤ) (v : List ℤ) (hv : v.length=92) : dotI (wd w) v = weight w (liftV v) := by rw [weight_at, wd, dotI_range _ _ _ hv.symm]

end OMA.S_oeis_a005150

-- Samples.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
open Filter
open scoped Topology
def bitVal (z i : ℕ) : ℤ := if i < 92 then ((z >>> (36*i)) % (2^36) : ℕ) else 0
def bitVec (z : ℕ) := (List.range 92).map (bitVal z)
theorem bitGet (z i : ℕ) : (bitVec z)[i]! = bitVal z i := by
  by_cases h : i < 92
  · have hi : i < (bitVec z).length := by simpa [bitVec] using h
    simp [bitVec, h, getElem!_pos, hi]
  · have hi : (bitVec z).length ≤ i := by simpa [bitVec] using Nat.le_of_not_gt h
    simp [getElem!_def, List.getElem?_eq_none hi,bitVal,h]
def bitStep (z : ℕ) := pars.map (fun l => (l.map (bitVal z)).sum)
theorem eqBitStep (z : ℕ) : stepV (bitVec z) = bitStep z := by simp only [stepV,bitStep,bitGet]


def ws : List (ℕ → ℤ) := [digitsL, digitsD, digitsC 1, digitsC 2, digitsC 3]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def vals (v : List ℤ) := ws.map (fun w => weight w (liftV v))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ww : List (List ℤ) := [[2, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 16, 14, 8, 5, 12, 8, 5, 8, 6, 3, 17, 23, 26, 20, 16, 14, 10, 7, 7, 23, 28, 20, 15, 21, 24, 18, 12, 10, 8, 5, 7, 13, 18, 14, 8, 6, 5, 10, 8, 6, 3, 6, 7, 11, 16, 12, 7, 9, 14, 10, 6, 5, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 1], [1, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 9, 8, 7, 4, 6, 6, 4, 4, 4, 3, 10, 12, 16, 13, 10, 8, 7, 5, 4, 13, 16, 14, 10, 12, 14, 12, 9, 6, 5, 4, 4, 8, 10, 9, 7, 4, 3, 7, 5, 4, 3, 4, 3, 7, 9, 8, 6, 5, 8, 7, 5, 3, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 1], [0, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 8, 9, 4, 2, 7, 4, 2, 5, 4, 1, 6, 11, 13, 8, 8, 7, 5, 4, 4, 10, 15, 10, 6, 10, 13, 11, 5, 6, 5, 3, 3, 6, 10, 9, 4, 4, 4, 5, 5, 4, 1, 2, 3, 5, 9, 7, 3, 4, 8, 6, 3, 3, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 0], [2, 12, 14, 14, 17, 10, 11, 7, 6, 4, 5, 3, 4, 3, 4, 3, 2, 1, 1, 1, 4, 3, 2, 1, 4, 3, 2, 1, 1, 1, 6, 8, 8, 9, 5, 6, 4, 2, 1, 9, 8, 6, 6, 7, 7, 4, 5, 2, 2, 1, 3, 4, 5, 3, 2, 0, 0, 2, 1, 1, 1, 1, 3, 3, 4, 3, 2, 3, 3, 2, 1, 1, 11, 13, 13, 16, 9, 10, 6, 5, 3, 4, 2, 3, 2, 3, 2, 1, 0, 0, 0, 0], [0, 6, 3, 8, 4, 5, 2, 3, 2, 2, 1, 3, 1, 1, 2, 1, 1, 1, 0, 0, 4, 2, 2, 2, 1, 1, 1, 2, 1, 1, 5, 4, 5, 3, 3, 1, 1, 1, 2, 4, 5, 4, 3, 4, 4, 3, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 1, 3, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 3, 2, 2, 1, 7, 4, 9, 5, 6, 3, 4, 3, 3, 2, 4, 2, 2, 3, 2, 2, 2, 1, 1, 1]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ww_cert : ws.map wd = ww := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fast_vals (v : List ℤ) (h : v.length=92) : vals v = ww.map (fun l => dotI l v) := by rw [← ww_cert]; simp [vals,List.map_map,Function.comp_def, dotI_weight _ _ h]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V0 : List ℤ := bitVec 4347263321397340345297133742533608058056393833717603930031896038551639409234978133367556647486254321740846924394196798265287221071919124679611145957414074533280616020283937096503546269296423161926426990939463308040321267571945270937127044335868139573711226776509432896399070090130780484100050896189500281928882895451391381258505403792283029701507196609603784244840689797140756461874280750665417224971666412303821711373908630395175695610341469495347180240011707437854775464781317175240373144109898978778783297413254613461221481105992764281304592008318689925586027624946084994000068459036222337455469786976779826962251965927990671403014997821996739152468562049951655993311802140971123723171070069244683198334039648782520504015707486610395595457690178371976006664222030440289406951287161129495708364628599271247515231774539119899027933816840705972434280708455837657566129724870949623907048487242368713212026461932661101974260154831375343966357552627772285093158985770904542248973
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R0 : List ℤ := [1182, 770, 596, 366, 220]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok0 : vals V0 = R0 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V1 : List ℤ := bitVec 2173631660730300676313208463981161682998055985359840699432787706306124431496403204987839155832742800810903821580212677106551469647270994165118166739408684766993806407537400818225634474942788816946962762090887101817949032429248942586309074899046042465666091132571687021199717983132955280126358442594099699114038807509835609369321665683410339388872698154771971898883211899727994055133938446416473958192389735080360965725312587919443308233872517103507088342933699167145179631326083988711095803608815623796117085690156371078724178719202277103102820047271285828937896500426562974798650149231580435469800594315191242503835296667458653245212772490305221435696805266587683895882407976879936873586481584333058642727277907618912278264077239356272467597590618397269703559141891763645609298404812133250126660349808625526942831463754761979763004409456924088193790973278668377837819956111107158814693723621273994202303572810264036234457692583080949664949275961980890733684665352677733957647
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R1 : List ℤ := [1540, 1006, 762, 494, 284]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st1 : stepV V0 = V1 := by rw [V0, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok1 : vals V1 = R1 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V2 : List ℤ := bitVec 4347263321365709841634333287451043861990808736375875412844463123439782537145648632412510793111415420944875344310407666744194373369107422278296027051480254875905774764514948409092863335165888478668719219332271991911314895962252500602484952687131693727639891585484295762645973496307331887095617024438781362144260077629082185612421665890178381984820585440236641593371569300237075886917341967194220016076787683115340221626384453422650073675700574579521624228103118191796271005684444303469645610987385903930453409035914867012990596140510841356677461139539937641298620628638595018363072766884050761449126743551148251385256711156491379451411001454415025453018110926610051835124640904022957598344901262797961631783446199354382920528332878996705628427149524028633986872446440688024392997442593902806025071663016331277195938775808353969574954897784567898672412708385976740519645931699076998876511795946110237670399628126934221947180126473717285674311857542951339983312141275727663202326
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R2 : List ℤ := [2012, 1303, 1000, 636, 376]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st2 : stepV V1 = V2 := by rw [V1, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok2 : vals V2 = R2 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V3 : List ℤ := bitVec 149370830344362573756857634959057960917631699867589967350953268521626642782390631010065324195980884531826911092027979070439827581023358511112764128172984097872251526923172402062073679137976128861439441036975212152252414742700113742285488396827101967020532672975949438645087002839832424066402023137856590788171954278872914292400378690555787854805644673985230777972828055395276888520127762882341524514156555411918783788040594378579418318811428566316189373143193060993793474476744229087171064509051659539026066669754416864236273139346579904407854819354310482301677754969526512042367606402926853735699831059709039765274897259258977967968765461872175638524920970702944644665163749072565115538399522206594808221880229244072449307152798255503047309306881350030168406819562848472978102137493210582755361651280401238498829750307011784845462754789868561780472127993567517201769438485173699182208916254316761574607221338288138432659557047695940993034251452977653326970829452897088911843132088254495
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R3 : List ℤ := [2606, 1705, 1288, 832, 486]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st3 : stepV V2 = V3 := by rw [V2, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok3 : vals V3 = R3 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V4 : List ℤ := bitVec 8694526642763050186931467029984658618066888022453410295563120253339329934684074104310615015745168164889871105456407498631234451328989881966107285697266967643014136171548932990628431829790892416567563221575764879706214710929570672562215637559824230632500309501056431001572042124308318885021967035129422282084018149945932563709554089218981272943078221806839344113083588547668055096633497697156121220253431241660291968486867263327753194320225088489861023475735098839004061067507971561055795277386266113987439879310003325801478540392912029427595064309713174135890992747310500878936519222152884749502394129697614821865603497428302863757730708952709462979860337739306114381166095343643954883488918686528314729643314119563748094272192028754289755166522865810791248321691693664000079484485673040209582827047492398075254734535846680065715014818124122621720752637632152601697246099686400108281235442983288039770911983486472327534957618391096099676412481257459186676389005408513074135079
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R4 : List ℤ := [3410, 2231, 1688, 1095, 627]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st4 : stepV V3 = V4 := by rw [V3, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok4 : vals V4 = R4 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V5 : List ℤ := bitVec 17389053285462839366535031727764410182513993849088798358853265589108226396801658271048006504055731678018146054945572603743499802737015566644449044543541543185307266714627656803830006698495191376024765016686610173086819615551407277171040021681990165921695778409314956322544641837495428454832981172006902198152436365436729860816724680165425344496377158190159729133194684451066166295322234666587553679259301714099524168548347975766346715272582780149820807030294552766624383193543297447114282210062386011477925280397799927699336642716548183897449860583769895269879328945583001451394875461450226788323707006381534823825296434076441695455410475743484572024487847610526401742340955142004742576273493242462538425602115620926677445602313400025537522355557026154017078844474001786230771946407757289446343348092215933113782447819829513692771214056193320573788318271127816944273663057972167319667529297648628379652977248823066384947925349387546953487259150739793755128117994272722530598965
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R5 : List ℤ := [4462, 2904, 2222, 1423, 817]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st5 : stepV V4 = V5 := by rw [V4, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok5 : vals V5 = R5 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V6 : List ℤ := bitVec 10868158303588242374236298850069168185643392100043639653604374919890955637679206122501310328001534282835702416399320709079095029714423586534677181632056228463991369770678699453816151160358278898099338735573054535734074166655578231060925411117978258793215187474946687981796569802353841454344796269093935902856937398421705904184038869731967666449220259382978195081696394621609233002430422624365672606526449869084735625149331518466449269529551448961987270352805844587748450485581246200981338269729263953849776755819355708606413357774819017463236084025123444877050090468094852717064167152091913866640988137844325736876856368514927647417049550515413148973604430689012632176254741987146981110482110023907852725208007323727839977210436748927193706220031156786948957778258713199059124158381872804035128834197156507070800776607429729722306276744360908115583150037974377456021340579338711926920238476808780096767954009075717125703011135693905661487651457122098853014362237552151584833602
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R6 : List ℤ := [5808, 3793, 2884, 1847, 1077]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st6 : stepV V5 = V6 := by rw [V5, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok6 : vals V6 = R6 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V7 : List ℤ := bitVec 149370830353057100399620685145991269085248138547521758683518663781342695969921008027154011855448887493129804039546573942678342596582837744278494064264104199293625542068122807262182130247423408832528832442544433993542984549094409332742897758165938216853471592294281000611718303083027586048506156595948248771449577394036791620078808058293056358065746243539959287687052239359979496251704588151192751873095517758631615880787795416653746169203521519240531733716757035798936057851921074463305350597942475251915270262631065610429777791284416035506752326098836149520661977060329048628288665246581809359042482925643260731974894531964637741442886651575075576587024171929426003823207490513492552630213909148445919354327876214103227048406881332007414445021562593394991279853471953881781039377517820811839498835681919519402672985282635312664598613738495068576912716105573202895407555307770560126944724997250796305531874505373780288555693630823340578420590763880219477022578100749453052046011004878934
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R7 : List ℤ := [7586, 4949, 3754, 2440, 1392]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st7 : stepV V6 = V7 := by rw [V6, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok7 : vals V7 = R7 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V8 : List ℤ := bitVec 28257211588892929222452265173933322029582864449575622011701439438509553854881762354825494775143594385708385363576273613380013274910406949821253463834928421424783346070187871039420081954692398857108718791711177653693584183333007617092842246753674300703480616866358407762723518880203865674023225715228725792355768718227636570856263191216900480803392236726442119019389443336852520678915017453267763677860250543968261115058933896682978660402617407744838635855916980773958592548028659908860586086497790413563069560095410260151338093175376512894244733261740787234371149640018351911832937725358533540291538410560275544701893977369873681971793804255829187969486418081310783357292306201399858229922700841325890377212338479375328870342707883225066710695833690679425845671142784228829287873795227197136224527039697361691463362855057094133224968694631477813428567281125596723266051074103320798534876031630429753922278091977253879746325294732481905562095284855313896340307468068025633079412
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R8 : List ℤ := [9898, 6442, 4915, 3154, 1829]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st8 : stepV V7 = V8 := by rw [V7, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok8 : vals V8 = R8 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V9 : List ℤ := bitVec 32604474910416791582405203580876677214681969223489122156326819142123346669407836931519660541902963677564574573770902737320599433288079226159647675867038038104074500153421738207163317560017391176702704926496318700991864337458607533475646650300981763837039463027676999895913903649198058742795638761082680597844476348751717152127874844114299584618114016421971839062455923145004595443692906612389508474788559493292126482083401566559245266762901280387556997290381661794316971872998666196928909168492216285457162452730190031038316720137673892147140012930596532621808800053261220198964976791755588234242065155486160259546484041560980714841710719472948359977568422494403415146101023538134750571651040631146154894103447677093139331624082428294612490686641409326076450211915390050289404955081068779938028252123619063113637394322268028293207569618577670998930420540774475140443190347679694227315886703354704386383821880210001446394781490448399160434835993277481045703671063066163529384086
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R9 : List ℤ := [12884, 8387, 6364, 4166, 2354]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st9 : stepV V8 = V9 := by rw [V8, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok9 : vals V9 = R9 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V10 : List ℤ := bitVec 45646264874482290603644022134923369370072020552774757762802624676817793811920361350296683991556892199413324892536965478793385735851509552195765176091107135226028078065557526546893170504180387641973807669591990568122257793415219876368978055335524356032699031602703592350728916801702692495530961237305532102910609999598926714474120379297672938465256138181319086000808836569223931352054296970223856164206541724950633549356339360235179534837001608055088137703022529714832315071445755980214697912541642059168933935776544797331913435181174192968916996784384623525597813737057029221013053932120213570283103201956261698957955483919493885178400892089356706545451363620390536215418992950262029033875276853598075991702085287649277070983569120723780522698472214870284138459868761104097224224049731433169743253918281560278305323917363844392152707924454455882271432579397562047025886252684656410024644617236773398790070871808205924647062304672430119684690143433115759174379433015480596562116
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R10 : List ℤ := [16774, 10945, 8300, 5366, 3108]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st10 : stepV V9 = V10 := by rw [V9, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok10 : vals V10 = R10 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V11 : List ℤ := bitVec 298741660740892307370261940536042844128904610298251275309352519242404380795673892538157739220044363705913700568372961073677599468879612947688732246298569115158314202270662737973253583309032355674363099311658304096735606227801912336257548539052740870798098766048969243915253706497833307154140435116088653885647594723517760691637079578085550394443123888643106098612465212998154408446435019014185982286649590771499883278611408814571477001210311566654181134037727228818703231566502056765539477073050380359210989166039718911952108552743990455414569325363902140903182790345727676043000476583276475974157663781547461437407267937165013009832743602198665077464671194970061431271972292447203675414660720756688382268979715451109474082482880310285716788835844618079732556754864287035909763158921776975404932862347435675194980862516208712520623275072588638593234980361834896640050765250847090567812470449934454148680279743593803919011841973828138208060725429317309227926372381076008486318294112928005
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R11 : List ℤ := [21890, 14264, 10845, 7025, 4020]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st11 : stepV V10 = V11 := by rw [V10, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok11 : vals V11 = R11 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V12 : List ℤ := bitVec 73903476463628263855407436353268294222431563480098193976118955091316112264336483946063248794674183359560589476958471281038979365544628649905057070734477390865322696815889163575072509457928854289947224479410245055897728814189068359319945371351041631317859022945777439731030164162665806485452833485096288520215536092854470296583497228571731697496338681811835975468806599442685575495179618657907925352437129027946438343829204841722132324611464625747865457910230220677296648758567998708675606192646331868719852986889874198668785517222767230731919797327538236927112814642631727614908485572753838355600164685681979879811999515307667434723952247559879500302452066937538128956887023041028581414865021690756775295698278964687984212901330825822331482312338365459253047191908048637849632245005244854892733548037195492585200793246827249128254973815790379759033710350869252774690202332845965217056800679593569570989768689076780113664049539838874706450436392516926708274090628879717559697742
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R12 : List ℤ := [28528, 18579, 14138, 9119, 5271]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st12 : stepV V11 = V12 := by rw [V11, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok12 : vals V12 = R12 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V13 : List ℤ := bitVec 113028846355761499911795529398795518619515710882277048538590957740753967703661497301235987991538296064190185178875945520616899322056091582604788969618027553765425440847603338066617121230345088131560484693763015055197281651303379548573948592068687580356434737033578437013280997016613066860883014449048230743059904313713794849811375983489668242313175707016318292392223073635320721043753243761936074098284186622426392668971088421887754179472037309136633382377267012257092506309640824814072869372392698070969980928598948835147827028725785245794818876041231237398105728632480408485498332349738901447535375865200531345200101302145066004176444132931019373966315415188419610185083178465203730391790632595432086791288184930311627190982258113667349737740334551425533522604259519372316614873298352849181100682343599286092216889519523597949461483282049867566290619758287333566047730847936514186927840194846255236205546524785734431706827245038876710546630874875969737492820994640692157350330
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R13 : List ℤ := [37158, 24205, 18372, 11925, 6861]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st13 : stepV V12 = V13 := by rw [V12, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok13 : vals V13 = R13 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V14 : List ℤ := bitVec 132591531302334205998608882161730720655159414336292557058624391196527067674575735036133663469430953635431204780985149791167769485124428120872849861667410080019217964898783152919555537484855747704509775533633389401182773560380724545869470930923687615677775592479411171212664293532070107220956894095497511008875558723967946360733907494955067519993345825153310882303523010310220372955795974745388535298049835671003964607915232804358065375911366606076637947678312426253775124901753882855838618615194098310616982232784285066364542322038925102605724261610064974716268859470724979245096897218235159203668982501458541486607288924470654656149481150173769620001134265693445283123332193215699834321094562915282700947318849093740862821455972826633482918773178569116219258593303786606652119032944445894635375278025187499554555072337399806820883358127816657367101344630482015586425230214407692830144390731259072385023979125921305548220140388700711736777180799263186523476727688881347170927173
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R14 : List ℤ := [48410, 31569, 23966, 15495, 8949]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st14 : stepV V13 = V14 := by rw [V13, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok14 : vals V14 = R14 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V15 : List ℤ := bitVec 448112491189589200840339438745611374867044428732136255980299585375547418228158256983772567101618010318742148155576167601161207407920824729177777442440486038271427147620552905375105733411490111495162431787645404967941450930000048514785792377317356647244318251502954912408853250878490896923659385441800555850763867871692244193236162680717548678305373614796139980784154410837472096489070640898224322013758025096596072222042804854071547694982850869486237951116807737438620872510159254344181229530088837612608797439129977138281123417407145867342825476773443207883202493448763901569442284960460825590008986102884647211670568334661377911863800294078189444561603824101050600185815398027444152338238525334274878793685738609086026890551278588277990345528257020602559730228758914250611869979555584978403745961236268293149563774992373270285790679559160439675282137587435700713829389267323710393300732341169370792245426673330977866890565646530822834768185560100261191493768915857327148703163252474613
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R15 : List ℤ := [63138, 41175, 31254, 20259, 11625]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st15 : stepV V14 = V15 := by rw [V14, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok15 : vals V15 = R15 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V16 : List ℤ := bitVec 149370830583462056432730808336855804071460357965930565039604650557047613036920446157668991401699270632128059851377747082335217939454169526313628150467426725617422720863449314975546457099437460472366924594238655827110300430466441312078393276660634778214733832503675938627187299149575235231660995980801602970239454301587688849849865897955729095554014738719112994780658492086976982814764555656874457405099572608402602611785899204520314859302697859151152447842075209383000940165845041971738875592063599217754639783700065014321576957081040895903349712398689287418811763660759412362549056586442822834605186565677483169632295952812970405217194160463649471140314430609660475578644925812191018408026988990589194802656819045580835302878233838206414134347200465506669985587322781828592744638652289793117946467588923728007710524138922748787160753644163705377997658376216959106950419297600673083432601177236592929705170860548524567964893320661513602398451006519196835086038444577717588829211121943513
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R16 : List ℤ := [82350, 53656, 40821, 26320, 15209]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st16 : stepV V15 = V16 := by rw [V15, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok16 : vals V16 = R16 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V17 : List ℤ := bitVec 298741660971297263403878151785533819763611486917251989228616170532517740026401846031073717885997730780175166167368178034835719055727183329649044309570117853650107364117870125379053087080571912054360732818911205688645129076319916594734795283423619124132410494451447372903566493088747527651913564988792884772409799918956465915061392182280808120017334904601084171485165884953511918886153718451947537826278083279537873901365417912520906594302194865745355796987829290528022069804330925849695771336847817151158545144440282974915754252642381161556698261348458179227966226493966867542407822492059122693726220846052801247047977593528886255041749514666956118997999453156806083179392800967112836234735974310554381115884143796876642466172901413694540733892260773876432772609456358724179426987130766345235022717563601161775559603068276139065518971184443682605459298878098680562039628116176551075275711352033344723587673388078140892168043268094909215755083049584272109595490804177113321045222236357889
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R17 : List ℤ := [107312, 69992, 53113, 34409, 19790]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st17 : stepV V16 = V17 := by rw [V16, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok17 : vals V17 = R17 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V18 : List ℤ := bitVec 149370830707359061092491747170525211319164091160097335275932145021989118672338306341156887353100153711902318921726989134735064906262594266486007397046495284593530899155644094408421652294399591892498348658385917458569716675719438102920002038595448479847476253782698577717922726884942002425612893647194375322623280850571485541797163185864843829655563186305279223172373801406145716701857094701780886387128965627567701131156275921858451078099903481536196255833254860949699042464533110406003345373650540635954921730593976792436598385905167913369847949162436627260613095639497273060742297980984674341766873982725655978776838576180789888439116979699736383345242060089819337363057157582683657040671085955736769759336696817366802346740581760003184579525823073773245882447549906682964758714231031640433666173227577592965053105803958324753317586502847182939445633814607350394878520886699596958907078800977723013184309456594938367405570748800312409889280661386752631888001595903439203201059913729663
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R18 : List ℤ := [139984, 91188, 69336, 44827, 25821]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st18 : stepV V17 = V18 := by rw [V17, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok18 : vals V18 = R18 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V19 : List ℤ := bitVec 597483321881732840307307884634309769930356963528522797838049616903572032951077248559325456641946117400627776318939050497065704809979233508123060425635548108686713979000955028785650636126341817215679267949849564254637075355147415866816074333753902400882594874162402548174073813892099469163200902855999957574055858604734049599936033697161962520973300709959023137560856264442322823441908558720151737434333630526049331230587029636486314073144500721144283480241401211127590361810124786509510789243299286256941641649941380663666345846237743673680152828824627314894049669514469364959602439465209453810702862732527257891254483553670478365083295054040961688562028635949328480912688838204021885788011800008970823455785433115910135974718668843319220621942582630119181290984093575926022028023263595146070083063747918746564747169562776072728593510581885390405280741556869231271901633920588413337462450469894570081442469876484505583993030532503950854871213221936178815642340712064664018049341367257230
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R19 : List ℤ := [182376, 118873, 90273, 58432, 33671]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st19 : stepV V18 = V19 := by rw [V18, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok19 : vals V19 = R19 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V20 : List ℤ := bitVec 298741661312557434132746975796149941509566485894083594361493220758338202601926752365468827866348938665691580744292491995670160832638202900551703193544786977730870295278281861701214451360262609531058047704714596493014060398365188829901995756455697357175020456562191490296551317284851631870590794102308613422450481607275641997810183305218335591291878480170362834403223599759185610276484243091938949226417370925344724704845247129155028016399460266109637705214975455780939146955694778301855691771115924220529691473542068684042392437918516784754590745601015130901112799595800551438717293453861109981811865076178066865523167923614727571151504418604265324901204212973080279918250022970081975781639800826677516078330285089269620958138121879364888962762693471598465999913636160368283732431854798768571253058755327648525500589135604473813888874586158211600191051714460210549562877044924967511411177573468830543626378952674142654080425202844675749435128947254135684756822430488626543264769389890322
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R20 : List ℤ := [237746, 155018, 117678, 76193, 43875]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st20 : stepV V19 = V20 := by rw [V19, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok20 : vals V20 = R20 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V21 : List ℤ := bitVec 896224982920412685192180571195021147458346345602120303720151550434361529646850901098852347305337814464306152454473637104741666957198371276176474129852573638750520314612792413444639111259810695259772811426401835195000207237918500380552248792612359775219736260871972977052609865153965566503553549577145885038584383068167852483838041021505303167199721675136899601537435489680502028063992633256109638108363828944804599332750880781322778146765180336863225427247032638864072339930352801769934214478331853170544268594388775540560140720105430468306969625502547937862567748588496860978398397125133037936170338552990965390427548100215563624487246080782206858880640925099880481851943851247236429137493161939383538104639752818996136065492488366932095417001440164081783080528272333235216208835658882349189200093017727190087791211131484292388034655943016656707310273236430386779254779157190066580722434070025849916959914324932665814737279579941904387745877447283990630940476895281139239979538876206706
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R21 : List ℤ := [310036, 201983, 153518, 99353, 57165]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st21 : stepV V20 = V21 := by rw [V20, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok21 : vals V21 = R21 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V22 : List ℤ := bitVec 746854152815149594112492960263974972527604492270334819854430005818678045914997805374308967926507629465063404791177533012312289281262003088161669427252292124879805814765880208257011595548840147868403291610604972404984505969560371867512047046909250899754552952607251323626234640524976727266059899902782928680963127378611732348512139501655609145998482235335077051689427358630443861409007897722186399432749920822178544600678362655789733465921863753909425131337719614184582865013504301479975515521731701602097591534982302673324164512879500792168784583272291662548101516071052930935625614331192661954395934956810389910147540453189765719107586195143927031313330560237503788277096755274759928177980165964803627145658703946342071341323983637766737838000992590673976222174881161584570975111741733971682057269947889725881787345287211274341199579107493620200877310039481508076819377803337981319402708085547785090356226341268214711243968464792109948029189931698531877075335632752872449479752363807450
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R22 : List ℤ := [403966, 263323, 199990, 129347, 74629]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st22 : stepV V21 = V22 := by rw [V21, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok22 : vals V22 = R22 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V23 : List ℤ := bitVec 1344337474514297374921776790972730378809994841639940763166842083085368968803063474064032360410577664680021879135936065763246286861733446996170939605773154955211659220576449036730353698808764316858027765072944954880954142763718219777311175684345694133459816082124988089080082384192665811518880666657151602826081735260835461096568595741080695657145119775324922589290686995284839427726440750326566870243397416134255130088354665542578080924132687738142091630736194186938055989376400718388914776751221032877482270069284081624977698472285155845233319069032074564646298894568747007980902171969817748975637210128182574333284320136099803960118514589511262961159111824075139399905379224022952738288591014377806620933305985524787355914104381278107524289908632237141588144958207702197232531471248316764232283055168909938464788443407767624548898411864100044456907230841640328742184061424980460308600422848026437885497688471038475886425060467295217421536760187153572974567282429847998682073344199628936
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R23 : List ℤ := [526646, 343323, 260671, 168789, 97186]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st23 : stepV V22 = V23 := by rw [V22, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok23 : vals V23 = R23 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V24 : List ℤ := bitVec 1194966644632918344892122747101026765941996395898348041945243743255958323557376055475663483719374839353550537825409016605388384353860442212497695152710262204724117491493931896092157823559276465890829198149302570430577324085020420335681923578443919605633816207933516221237218757511540622293201322546576468559035943735427645995863955145953654320235169730541822142390069090771349827633720866275586789304823345517709184992428236437323368976132439589955186592442536203463546654628927664126471813132302339317250385421087950107983999356860196325287352362645696130903928454084774163563944353862264340575356391296680972946637929241516616716245722018453810189938298296112531756400278616862291620097342986252347226240250117480580559796346500063217407302517049865414083973589947470744252553673193897231895148486330112549616622084576906725811394928701988340745465111037446646149420330644161776327740582654800128695149934773129751233658335462918102754847020270568556066824635693970217336452066790350875
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R24 : List ℤ := [686646, 447405, 340007, 219947, 126692]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st24 : stepV V23 = V24 := by rw [V23, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok24 : vals V24 = R24 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V25 : List ℤ := bitVec 1792449966573339240038705922944490943808291347616919570627498002185095104885815517577582017883293723112955631428943477504127419306648148413707245375978187033409644432420227921330030049655903143435143893259501360003281375723696792593825356909876992465962986196935002646837523513948574901128617913141025601483073794809921356553928208651622242186526538172473811663420562899656638586297195066318636703412528849781634990289504181988250997787929664738689382195734765300556933086869509734205979971802852326757503208524483519859612819836435400698938874354834172694644579283492018208801517555329930312325709937416174087032388053940249041076965540369620945355729818014324304386450068585798355878386606214038152321048075391972447735741855035463143219764344404812145985179946594897726121658911594592064561976444058459619904723803428296758281607353708233806801584190164267637099209136082519016206087094924638361687669549027406442047925052483146689156584119121079985254342033994570343918208647883139543
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R25 : List ℤ := [894810, 583321, 442943, 286629, 165238]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st25 : stepV V24 = V25 := by rw [V24, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok25 : vals V25 = R25 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V26 : List ℤ := bitVec 2539304118992887871905369392940245493218079430412683121723046340952102824489647313449856053897559594034957558991268771455252232583530586283473705432475251347587005700282659967142416247359707030244990337825919854523028357056874758444329678928369615305115206331672323523880309837236428305069872602163506313928004306344335286330721366933800398650497524459665740303600408232885795452975992448630588722090973871912266035175113739736126621721224229128155691062529658944485685437199785518911168274447353638013396509632294483966755004905387852737262370415830901105470504929149888678786128250954615875493856802978382857099201353251732296027935222234725767593872451798284033246754933634077580858840302127712686630596119960083822059143882287260899412692960686174540257921770672334823550991072876519156646521780097284231922605474057210253959986135028241461900281714812374058715896334346824146837109469505885765110397479867572443501588563740183711559439922070363386083394080468615604262369381255755392
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R26 : List ℤ := [1166642, 760493, 577508, 373946, 215188]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st26 : stepV V25 = V26 := by rw [V25, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok26 : vals V26 = R26 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V27 : List ℤ := bitVec 3734270762728096340931187124497408533820634707617388829809085953310553488130985439362900982913815271678914557559605995323773809104632802586176367151832589268327371671863324630145365341207490985582687859510117498717652480223985498537336691742427388656840575922907269313979848007938527437070077346745240426384439672286814846104689021651097802164273644432444268733385418522662758455390457558510547241088796150012222421794093114509238462344332210994246823649116005121741645427389959243367409730106682449542818551490540314659894195515270681357322511687651518723907072522225375993898616726236939415621643483945299588828717642681466435751739473776186333525016625849485857677251899114187067924951487235565051912515406429571321795748034525097852258029275463688578762988015310848376064854746984133381371805914716093022554880391618664782925642564514689952494749711183770620473746176361450627394358315949066294232296302985326849489947800729457976826567034085861447081976556138038309734755488193595158
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R27 : List ℤ := [1520986, 991355, 753198, 487068, 280720]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st27 : stepV V26 = V27 := by rw [V26, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok27 : vals V27 = R27 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V28 : List ℤ := bitVec 3734270763975760914169092383735166713453499570792083939421711506438851915111711828646338922108724515704578878681848827346601044443123220648156042399113802114177655870808872230035879231244263583785254544626862107000245706567623112062283332396369896291903237277121460869647065532813142452150079922443794440400656993184837837761296220397858883899986591062129473447104111893465440562106842028513568259153781835458349096929776359567084489083362585486726119775097849152475778019537901341026554062167129654334152904259953609881469459507220207490242121856038032706818845655651196531275497795781195034749136913641881584843316655435680926162307230896352228497038896779240606014226507455985550650632344561950895720475296501619098134631171837383650587610400459337341628926600662655094689468198841589681051275399383835908589733770730957248440751113372706497367446518347866468615279006708922616173494132411692968445437686613506550037916549519977994754878078860776962446138932058184284526878639179979924
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R28 : List ℤ := [1982710, 1292152, 981549, 635384, 365777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st28 : stepV V27 = V28 := by rw [V27, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok28 : vals V28 = R28 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V29 : List ℤ := bitVec 5078608238690032401874008132459694301780093187931725195526384389435873566365131942360625174752890343764012235655198011589255190234725195206409002730338897060270372336317751584240758436429975450179551745664807895527778744082815460525326214640397883889094666111615017881210744249272236717012495498441872951906382392515943929081842486603928701129715185747727536537945753281630921898606036096391828309131797037746484918562360159975541806994908721915102863672744137167179076967965487608614675429602696062465722163273473058325571443193297335776296111637143922793033535842019226643046515391857116285797830863320307254035266210107549656267367388624639785340870759248736396801653268043525469792010893674856178845257020993163481219561874805934818407643130297135517041303802627922212564795664671875074829649005570650435138487761281095768182871559536930094434500751065652156519417502360193872101266290746433108261885766066368742092043248770008626122443321825891678075204688973278996822253774498199723
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R29 : List ℤ := [2584304, 1684578, 1279278, 827997, 477029]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st29 : stepV V28 = V29 := by rw [V28, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok29 : vals V29 = R29 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V30 : List ℤ := bitVec 6721687374664694163854143640748867256159719684862376122110748256530460882455726055636927036687884261898944284708774765422312346224827429778067072209030296271361592117266738279651743420071740991738918814358965567265042852872226530416357467780898218257429975549645490861382532423379849324680209285315466141676676140819834423611661036573108176229113736337824906863425671856024419378780865755597225441777624958890777401425156735559895290858453296328525456146480974686810204599956791776476712027765768108428706493558296662000185895882706369108395276265268108284975332744120863258069447809325936434385635454277715455196015852820288351962852328275943337780953370041287760433972677718999937102628934778646882430510253849867671759486195063617684132943948136937249148195560595196625350281772694000733095685501130030908389697498301902304993204270051068872725684697066608280927191657921555983742347897747039797264507274519594085525639382120061426746574846273926163577087368217492277352838174601158034
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R30 : List ℤ := [3369156, 2195851, 1667977, 1079630, 621549]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st30 : stepV V29 = V30 := by rw [V29, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok30 : vals V30 = R30 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V31 : List ℤ := bitVec 9410362323562871014057769734066187460696997587443743365242050622989196254122787771885469028145332509038342524757812206310681348979248510309000543435085228450614222176433879478278123170237580844793943606182596442896257413255119064463744335380292902434998805960161929127142449246428866779987822410770839465427744474448833291129139899002184297996752098219758701723682178103479178105560177523993817544442257704908925048046313898357470583380763315977079021929829661190056864517469718275302516560226654649869837219989550726163341342196973934175279394891944390570037992996717571237530829730851416839726707113303714729996739094622636869599384269433609176621288914345444525021554839939106105032330845841437895985239053816911879773630757083046233310575798464176848358712888775436583075476684703091953687963920480580358562360041772995307325388179735757443922366353430931566273597324938868872662546516302071756915240938111136855142860308743517448357212246725912418992580290592622780758370342393662758
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R31 : List ℤ := [4391702, 2862243, 2174254, 1406896, 810552]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st31 : stepV V30 = V31 := by rw [V30, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok31 : vals V31 = R31 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V32 : List ℤ := bitVec 11053441461037338621914800258882257894517056269878284678135814748578303281138222855870125517729923680400544322567791106717326291329050627555852961778742080718730755380390712918999834342393563293229136189536158617866887612743605116871149929369155544455424695890243403575915216792192546434047115238234896989530058249049859610623027472171038852015952087977365027329843054347536914109217888914798014402716662010131600942734563476780940840862825600259347987874926299631187199272576066583952085458678676732599165035811430626665909768681261855512127086675129431608153998807092545842348789077881918804454250463611365087701250774686993489738663075328247095438388280789686882322286219560892338397017201426357520198334606867945489899956131204288983743862586741702039190672140965463512446265413600995410162794448993544624714894332190378216045462781561961576300062173566426712524184231781604369299883526472376616629559102620405214406965768538184342511182780912814703935773059770924417307186076112194428
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R32 : List ℤ := [5724486, 3731430, 2833629, 1834405, 1056452]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st32 : stepV V31 = V32 := by rw [V31, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok32 : vals V32 = R32 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V33 : List ℤ := bitVec 14937083054764060666470962235553228197482251916185917732902723073354846063975563676752179397670927811408680426118871528168575571582208781874801964017320163615895630914561205731880485998111796880224377077999845475281407255589159617600978488230494105150361025320450200525026679374522803673850210867384683001437180348774626286679939189334773304170952892268097497012813132850112144494862107665840104502375582952530731537552310945855822136402129028039972415505198176962170034799169865546968252990460716698392916165023100421542473426352454961025386826310524078544040412347486224734962752493451178604445949843357521460847403155725118917565297098860773319518877557060154358598849023533574796300028737208381697326385732948709985260133147092634038181146434012287579446496072633788122417048749749165185812922458670109936408055255033797898430519600287403152854710255658261121957821923532962639895275677491137744558705024567593782681112121429739704893381737985195187193560862915338581033322089432571069
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R33 : List ℤ := [7462860, 4863965, 3694922, 2390723, 1377215]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st33 : stepV V32 = V33 := by rw [V32, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok33 : vals V33 = R33 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V34 : List ℤ := bitVec 19418207971109376684312419983518413687608139610562931189956392134503210396760619797804119180256638027478141962409408472221087209900762737475620045526673031012274872808960770201468600567993240483062038561383509217356797424950304527912790202112558770544600245979493740354796874212012554684042419137155716368578241214817933423760711999912447533667753380527453108314204538739894286221685258086711687794183154203613823561612326727879296025632824873389882856062256198069974427136312171336894567817800474168542902248321682327630809933957012569738423773735553748633595511666376375317056007700044520272400166273192883272634697470041432144534426519705760392106054278709629931930450297135566846034771728057062962820463213914269360715923745321337722043204252667790580828134936448928793117185953070581860515324552652743771276059725432519980769855100929756865380068427333430637261497682253619000665945234445795733456340915713598794010658754479812058602117455806714498232798943339852137062239334031279769
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R34 : List ℤ := [9727930, 6340426, 4815820, 3116889, 1795221]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st34 : stepV V33 = V34 := by rw [V33, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok34 : vals V34 = R34 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V35 : List ℤ := bitVec 25393041192950226727409947502158844626439610853878632793039184768118090986130830456263039772813973258280424746791649885972459833240250478841475189344592499581196682506763226573528511416789281460825432799655742472263746259897516706749375412448546097572660016600021677368375891257586675222153060785374130236541764641336224265932361154813496501736845453189331952619984970507700041851544255965671432487208290633370120300365110258716409033921384116400017656951311011021807766261584410475586515579899884933699786399749603546263876744235355690263893423400838821052373055251585873977476963774827416858189865936877711535592697383616007351903466068086710667708525825968348514241565952455028450792191724244186834214557057277750169112212059309225601197239598367583474165306478138842329682507764746238355616788319402226526850695505271547263872694076427392817530577586849199816465808846381392452014071936091027065520758901937096136087781762053043378671489939233964695522480967527857203712346616460628095
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R35 : List ℤ := [12680852, 8265442, 6277803, 4062500, 2340549]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st35 : stepV V34 = V35 := by rw [V34, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok35 : vals V35 = R35 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V36 : List ℤ := bitVec 32413470229712159354906274566707654676341117539218904772976566425538538358870601048757412497806473053631996142340041832614988517396088788413260517350580887085346381976968110466850066103868282224623486656404882907354943505018992974001796463835459302850567986709399506006287911712547346065463034746905700038253338785748544376512803541955378601602446518250739693044149340287807441867774157139638483124643352067723457585483983913266801654286805093587294752548111989924597129955901491113003540942323022261463145128576750705503084249335319555280236098067392255393059969814334204060805160992735187426302522798521657346338186671805771513496129706836655557906868744236246410260404124535094799271954413857893334445689956596313047254325087381321120719026715097260603168600141818496444439157083547529814886916680741830233746612137970879765455121291000651589844262790703505896826611531717001639924115724839695983342541878782991200303743009640225303019548436660747652939832624150971551837307101904045288
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R36 : List ℤ := [16530884, 10774772, 8183863, 5296800, 3050221]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st36 : stepV V35 = V36 := by rw [V35, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok36 : vals V36 = R36 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V37 : List ℤ := bitVec 43466911688478052891403711588148335515021790751900914757920246387447759334821793456983199144813572377186362618325398162361469382596149590256223261511959713245625631598666313398697574621566310279736247244158092894663828536280974354068151457339455529531001191435345607626857712749489552658866276606539301564266171268610319387749339438080087380753421264076278324591779641455571044875179944841816330172456554895571228929662284664471809177917801551522749291630566379886945111177253617098612357045365871734544004113636393916285874272878620696701981414128962648050791577435537732385244214529644136972879481372624643507502605924417291769004005925087044809946482807501415270942774829514404575385414583931476055410890261139862691751267573179030181994861762618607217365248918222229072895372510226661963473987405258024089535926905684051445253094958928982425610988934431938919369665419999256105601298886974552000117330312407059004944681073754685305365393485259192905401180487923900137661984790794202822
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R37 : List ℤ := [21549544, 14045592, 10669039, 6903398, 3977107]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st37 : stepV V36 = V37 := by rw [V36, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok37 : vals V37 = R37 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V38 : List ℤ := bitVec 57059657267830106307080740374007197789172075916637227301968418944072791036399824911223316679008493571312424262773997489989493636260433748178138544186459877114729543273280984151809827907905245436196121522375663951918270527677695630644463008506866434566669673457033926929231767939082169351515816877529418673341543556046057904750426733792716400038830590009248103466530056218832919229634566750517496709780374043116927920071559860353148638250302655766239407349822487780801986368830993582768386513917947439658207348518978784074160732437641480712659906778192286509255623055801616243807959949165444447005621275382633929799973930623317808487098447358792329063216668673096992371052737455715561932535510639422994401460987066597462182620673667105532359297435469481535245982937211359673893867063435485328306078105445851102593632351874884609107410341398986036529530575291263514205104944447596001898241407038119745766505120169039523461550036282324887018405765896410373280858820207865276675513227237728429
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R38 : List ℤ := [28091184, 18309581, 13906708, 9000648, 5183828]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st38 : stepV V37 = V38 := by rw [V37, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok38 : vals V38 = R38 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V39 : List ℤ := bitVec 72743594476804788093836853786141267148781520699668135969220608750295341078356656662703976165038966749546271690160999240431485458144922403049171080869844550879958872322038379886041215038763870749980010501975789697814055574111220977010364837707598194836368152156393161023726488122082153295765328268488231501223798424981918950673839455899744503964844185691872866201794292397932130306950739091544210027267847064542070517799887926839665798994104066517005740328325300225272873646184778172011126098622876731667053917588767645538878725478669872873706245289450123580779412649788364922847789295191226029605064742754117612935288067190298085785824642258205332200364500676568488348187391543278637405344213915327877013626387053946380838420014469472572189048016737411015425634674787656189848877659916716155302564665402686365517155615117489722586910967861215648126625032365916582273954327531776743547985471986202004775029507930230715494321691021857567011989886275125205127650010761390136066221509834092253
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R39 : List ℤ := [36619162, 23868468, 18129293, 11731820, 6758049]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st39 : stepV V38 = V39 := by rw [V38, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok39 : vals V39 = R39 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V40 : List ℤ := bitVec 93356769094925036159826383817396414402673299723886024749043241172900608025506972587007649595009490723828144029557747004989610944122617201207526870741833320454857104359469021237654157356913416493733398143750591217794064957621618966099921918388259998732943761140898735307850999297520229258119201817321076694364587585147796605789675345626851616866329219422829022840482866049569246761330308383451200588919222088968424870193452074745982643306050628154160764594619326947717599433563308060388299065711779411844646968474172745843880271293229497625401621780018513692285262661879020991913506788206091604142036837690373841899733252626830722756217732554068365961789811073206068762040737151015278971210397083320186533575660553061151040365498789732368157235078101311923200193104744672133839701623856598764213528831392632686470441525976145355744989472387646642203856487781018995782976685251430252853842755126555276171229874819210556701129583177156588400303826676153139205630803623360538154486877500520026
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R40 : List ℤ := [47736936, 31113307, 23633257, 15294780, 8808899]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st40 : stepV V39 = V40 := by rw [V39, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok40 : vals V40 = R40 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V41 : List ℤ := bitVec 125172755997154013884833281656843558626603385830082956155873544769036446369667993823279970665353583714253529554156056618626482487436671610812516283463140610942740917086959427456911183573306432891674185327098506887580343564584272726522691182482895448239586626808295812788463168537481372012589754236455278168190471843925239102856450618919408358116948477608701829330807229389466029122519731840344084635894831531147388529213967236098697566526626629354361926839477845486264706357442356240619978059225884574730930751542783732764134603946742880956578211198522203149396203599314688227766098760918919807437862548411105804339362154098405300262088754913511003199118625365080097772173330921040838369808127371362173910999122272439498674501075460011354865269326605531277449658745216655317355256998689722817286030619118131016702607054841397600457985693891935021456902244560870032437167462861480094627781957239819998614421355028857884141894142799460181972392864212102737285689325204963276835919537682209636
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R41 : List ℤ := [62226614, 40558683, 30806207, 19936176, 11484231]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st41 : stepV V40 = V41 := by rw [V40, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok41 : vals V41 = R41 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V42 : List ℤ := bitVec 160573642840367785858354389696316688642474631778471689605304442907869005992365123109112506663091747468929863309982104781247807699242335654958212327960124079189591417267598742189415490313929983258597792917319615192267432599169912615507905699725665658678195961174394555714287842109409411382459666092980980604071557390444413462858611518179056598417734372529517728954312956230627229023700165429299290189099768884174288488501867470970594438879994068329384250701195154635260647313240995813671447150637952797909558354627899271097430223667851353370629930184033602314803746841343066344338729774457505268106486052036259734401387348316660373413628113531790030167902657567630771478638618789169591160045108199885748889366637041152389330467326580958071626538272237441546967734543882147638640821739549182115990643866685254557319846519752405469055847676683236690655626900241794331130758039166826147093279215077567204123663557225421512627432977278501680167053210517849114461019095345032535019712063942348335
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R42 : List ℤ := [81117366, 52872612, 40158060, 25989654, 14969652]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st42 : stepV V41 = V42 := by rw [V41, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok42 : vals V42 = R42 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V43 : List ℤ := bitVec 214496512661237102803294612132125999933499769615506151616827900960630942977425624883273923249445543162961278311999205153418458999946342955989068212760401656341411751305707799269050414824427886602975443757631972621135896661966570724695191980345742146362402608770495955708430121221724170681727930563123610814514827125557434113317019880753556980406511130762411543529675691117726586464584859631543080779695144844956810921212659834616414164278390273774224792025937130385101699228213205598482381739158496426019131189200563049382471844705574412672067394764422158927950047885884838460321206710484775216073161601483661945893362345375681288653539683673958002980050365701522824639368245382089777640337253680209209986101110789863470526949419211588269751785992855737589805204774037196144713056971902378572131062310781929599527310211920315749183339210993874696794472417431918888577009162813734446172030022804547492714792261931522677098684460237879534985087046344280193484284341978877165442318685932047537
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R43 : List ℤ := [105745224, 68921280, 52352642, 33878726, 19513856]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st43 : stepV V42 = V43 := by rw [V42, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok43 : vals V43 = R43 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V44 : List ℤ := bitVec 270659944958166979508808386927735175609473757358615168559977237194739047083852244008862727807538880808412243001552537032572403073483886298926415176668149766910358260255538391602786083801249038200827718141691513122779207745081595280508918900196746191662915020357363133458448513628649918533992153256683375601158099734069325954559477497915061452012170037156035602114766987735938152191370119880810455558146241557854743731602070669062605562844389271245963143276142005867816574926311472848003897110635998668193440743899789648604527899309735747669317464174516948780246391753140974946907433663715310506789295101935149901833957677950430559063090843483989992841228312028166163245529483529136282237068201914731642264300754001644560691019901985467492742538126877315285132557267298743976587805032607613793852747870399793162229673833151552323108839094906537659063936652161112280318332006758606589675994781440773045150424493329446246146891332847049905033256288857672345547527255890715928088772747135101094
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R44 : List ℤ := [137842560, 89845799, 68240827, 44162056, 25439677]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st44 : stepV V43 = V44 := by rw [V43, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok44 : vals V44 = R44 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V45 : List ℤ := bitVec 360879926599175604992281819935657558968808091984662686114452043295117133799913813138682831013849237561458332237552532156407013814809949879457426118453821388538824080321958421729150712163532072700627115006839847873787638473762762844777505801936217594214544585318243702467770683002750050878055587531423572573702820322676309901245865059939812617403882187477134610242936422280385087077619052501107164176944076832605180486841237716323205248906050532384427381379858384248607863755521103316000577234499359636700093294922523297478120198931707619187103420741458695211051034731492879853963707464618694675807002478330370445659747495319470048232029584443572403533747603464811474594973687063401381531378599991670197866280762552063081803830521117328460197196807965283806840727369492445744874454685572526973450638343641255657238240892246302988848933668013152311310798074914917596928533019584285423507312024255721993815471239579171640773620146935729131807963645114297103108050021722116844879909622036614026
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R45 : List ℤ := [179691598, 117120893, 88959717, 57571828, 33160053]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st45 : stepV V44 = V45 := by rw [V44, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok45 : vals V45 = R45 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V46 : List ℤ := bitVec 466634474631412918794103586779430110410883536858186459366261152796866880326244173802628510245727414901367195670120812789648370778473821040440590705531405431847263127196934851894919166674847198464872025475489497370822971118689917973752983947538009887938855880790109054652136944779229607042491692467093238297978447903533927738985008512810793154027574620957646711898049220036892177152171715286885234735036484746116664733002367781054331689297150831905873077440232713429094159152037348700837169559321365962703559267166989606761011447325074197815405091716411885005887908498358621327767307957099316279203612565470583132580030529212267723347889969193691089337352939388937483545211699679674512006750654218756209120953438665723062575530598156259115246707658764420934249263853739022287007183573540682772533224043146283337849574474847017077749281608886470551328041512528733373194212655105310760055058577566559512290514627625964838343156663689068182892057702394065040744419721165949415299786898089361839
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R46 : List ℤ := [234241786, 152675897, 115967551, 75046243, 43227992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st46 : stepV V45 = V46 := by rw [V45, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok46 : vals V46 = R46 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V47 : List ℤ := bitVec 611076067766710547006703182629164654791191031748760508646510179269728626506430932889278358853510273644826334194989904513804383927277279063251070531820875876480148175871194472253291637770872352762053234181985033817191333346442453875571834317614863038475737712468124172900636807204457372288184985519237676651831547987746079140367919774709890574516672586479611769448197017622212308482500281367904180492536810982124238197045420314868918592335885073247665353314594836513301818797781938171223628624129913949657119026500697516534104765743766496349155884577436324309450801146747341083228616348222479797398564059426144690339646824633793603415414139913960781292316948110379535981047394939822859502329363819980910928300574723793817173515599047366472014389226499191721560383964781401187974031657316738004436336101138778617834569850765523959546032769814116717725557172431317237521440559933892246798626188378790372939556863119523147031132252863088966862964985037984372131975121881738929444366908382493465
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R47 : List ℤ := [305351794, 199024985, 151170348, 97830808, 56350638]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st47 : stepV V46 = V47 := by rw [V46, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok47 : vals V47 = R47 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V48 : List ℤ := bitVec 793009739378237614586210735951687891166973696302009282847199234262297242055106161396858239818956854172185401297062815311917161353734584852361204235626197546675295874290247276038485061786768327099862079838491284821975904914600394636715239548327499420778467907211747948058332571733100119983391812019442153765768172334191974052035333120895748604039284107637138683131542612781553346591816037520050303087190094999063374107184663795565441209756071861358052767613084516600806711489280372328866518612027824662976450565848381316915067692851737129426768422884894611074944190887785274873341165538851463230173908012923026679087276631697758326598399683902363914597444300355691357182407145006628387202066923830510560913856390400760453790361102680185575511479411038810434254077060097518868270095442670222070706113956922322369308914631589441533381762081125893449214123795512062106212245503852201086005009474391006416945720138382843851511882611213319796071244337968409830684089682202571149775499761677805190
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R48 : List ℤ := [398049970, 259445679, 197062717, 127529655, 73457598]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st48 : stepV V47 = V48 := by rw [V47, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok48 : vals V48 = R48 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V49 : List ℤ := bitVec 1041562801397795100808327962974300100356586502764347844445680766401010502501834814295122329919406186303979139086813136464187142280809693242954677847456561083626546580173284045667373483958611560259934665828610373967774771994964011695971424876643869393604084080212894742638836718151635208443999077553970557537101573275017959059181893101103740554695251328720079449010992668650895904075844890300054774060798609745061954387327399000147162895852275673715243463980423380732482008425281943942554010307184567408165883996570856423534478917634066841538823777816137937406947480909302027565378115257055587042799661818532974769019924540602669232298544793928684904213845016193710072863559853973027147444320285669463348348168241807067487559966969462827273691022881148288039839262223583007898898550058973571644260445601964365063680575739201490824540000298756207677763610723650736580088572114169012950867718284090222701028657750930555066450681743777722886471006752838369952744029846327240875330285637482755361
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R49 : List ℤ := [518891358, 338207399, 256889008, 166245780, 95756570]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st49 : stepV V48 = V49 := by rw [V48, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok49 : vals V49 = R49 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V50 : List ℤ := bitVec 1343590620782934188914136765586630244674801666352291381014040122975799089834417007003343373649488438563051067959911692369516201081805272555721693348202220434804302461717984778058609705904160176687390462858930042683638823177361789324990045882930421019295271262431454686210815633163017545397551346656958639977078476692298636172020331253897883259083708895622067648303600721131717857921096771010094520212569602327648955152817666968174920700458574441700823663657751250772570531415240219366235118374370028550437791185451348210138138131280996318953287630659153915072302807187258775303589813885667900394072634029755748208218408166023955056873691691211447998664040258339937680987116603802708851478438684136710114851407519907552723317844573214161807542014515919786486699669990568966873304083543065342641578186270355476658260304934086226266983504007763727564718248121297501559827540962063940750200168949285733117890265460550925104724051808015446305502817986697634974174148239244828948585512039542911915
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R50 : List ℤ := [676414798, 440876375, 334874131, 216712312, 124828355]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st50 : stepV V49 = V50 := by rw [V49, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok50 : vals V50 = R50 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V51 : List ℤ := bitVec 1763472025436471989952539366658047204656245499249299779869176402376117141838664844234022074776519561366013670658709850917864779046362960716008999842823314753241157034119362955859521036701451328977223177143565347919941536540064487682296850089889385181421429033491053297775871133664756806408454536399709471767203482938894571862465116719301189786101060045865500541429660601689259073919749831647666773320141925382107186509229350611149790421228388141984911441832166229169832462423498764017427917022187931660428693470843557116695234714800480284116407281965500019077529919271112273933177950842866717902488881334957424472962363019315752738164951003746356484875026914759158854769710507512240333806648877259811148248451564495521427158302088464277112353009976397247948993145862856835695793416437174318994759732709379391265084882104620082869076223193259096392253408118925055787080997016221968831129014128413822724060292084932668073018311524876340639447015969926635044171691251116076342874919761069797203
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R51 : List ℤ := [881752750, 574720096, 436526087, 282504612, 162722051]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st51 : stepV V50 = V51 := by rw [V50, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok51 : vals V51 = R51 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V52 : List ℤ := bitVec 2287016786520883861642303974395697276668328237742025816870196844090668977049796777549075456403524710142175430274010417369210512803941843445518057822854654233668878574945308509588323343915198524903094369260625300894396014617248823623085840585720550222911753810234377351023741855812127122391494613113862848553083374823268089807429674443137890527464173483371463345199289673489364493046584913284058277783593017560923684486067143294136960104623839714669590323679476142406403800531324945107856189165446400758445535936516602111921173921604626455848368478818181901645966197444825815705468072465654143415917100740617572648985938346279942553680502472683436285212212401179622440520667132369677973553064204699068178959725158166220604249747403699526905393039977248194696198824190263817935508707814650725581368641880513644322070392585319390401146028105989999886769745591871080978824752904481006705199914968463854431080081526172063574716812937201508190745705971819049460128943257092653146611344567541287387
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R52 : List ℤ := [1149440192, 749190052, 569057058, 368261992, 212121142]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st52 : stepV V51 = V52 := by rw [V51, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok52 : vals V52 = R52 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V53 : List ℤ := bitVec 3000411873191517491742985531423112103236677577628715669105230808021939066449252296757509271106100300734359985545216027771192906507200599806544965027068449083207515245950189511250577533989793625124105344954161118038087434210122059879653440784571904901731476719422711901764353600826061184744017102248740177713354482667616433729137237625829454107596893315097176466013080171453171698805514978672061723495653434037666413298872455043320989064862154870925624362182363752652914268440098687160235550698362843643597041810445443707096324871401344221015804723508029551566975385950073136592996065685267242972231436379981436007880049013637598119699925821690089583221143865343082612374944733272582930595549902129739987293508516218660769700186522280056646632891569823593707898157355089838504696778623205647999437394723087435786318477832135270695804641406308477068651960590658953231934717971061138462731538803105976494965962963053403544836546093741888567827058896779498796720916493742881814321580170919639918
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R53 : List ℤ := [1498380104, 976622709, 741802884, 480063032, 276514188]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st53 : stepV V52 = V53 := by rw [V52, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok53 : vals V53 = R53 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V54 : List ℤ := bitVec 3886330269197554829403723359226100486499726567082255302222679244591167775648222696095421849850462243345090936170865288598563515104853673933587308076165010083092988224489232020201811505534735238190796297665600292918421051830602404230997063809074527395278870704076660791060642866506516835681281884433728536740096141348317603607276543958857443323860541671603289832169741889227312355331776284898084692329630698328052799118208218646885281061308727064692399919176015248920481366690201745483348490774493843159299331908976334699206821738497539569101559730650842853299359099087051504129414438352089759377535721686253785845820019992650359564021437145389928309236056660385447656025272398793024834202080698897842543412840728634271182285093075377711790721908985710001405395043501913804255468796911608341175295274994786031314965496313715773622745722426355983758442111048685562931330752514810154674817534963733689109245635306838862012780814129536078855111468713978042334286975670639254618480862653913005596
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R54 : List ℤ := [1953245418, 1273111350, 966992652, 625786818, 360465948]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st54 : stepV V53 = V54 := by rw [V53, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok54 : vals V54 = R54 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V55 : List ℤ := bitVec 5097578334069210882779337462619149246077979832218325320244655559944267062901855064201146845811326126316735558294373649122153808119919660411141462837212848850253794365406909789360973828653595182553033340437357756258725424602328209194884902247749976131116360297482535491019711868877302399907434755226193827805227791665913222612849201276066885447871967648685303856218302639983517058966072395081520829595052680025908374501335857867560120937232040307584744265100955741131118545135250188119947202251893777881433966817718126648210146830646876073131214033307435457388436115433620561343836823488227685752253301519836689624590444033891361139898301619584832198735885652524413867206076648630973738512685866301519469950697065278380974415828148114299371162932051963664680754309222674996444534657027614427143203557817124343078392244280294406404300003544384849093153758564093174715757354891538036964536690180386928328263137608109656312942530220974455227257605988531487995442077377607004916782794528552696868
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R55 : List ℤ := [2546222700, 1659593040, 1260561302, 815782154, 469879244]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st55 : stepV V54 = V55 := by rw [V54, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok55 : vals V55 = R55 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V56 : List ℤ := bitVec 6609808622570603323809539932109679779032121901502418915532530288877816053955307486221824176416585105857627908013357127146881733547946604355633416959164678492477072445239185515812560940510078785629591436566901376381476160891461408208727539507613195992895590544531817369040005626116844863786846827937702570519439343147324628268926812616169869850586953174462962772764810963139224199036790902726833445744236815173829873746830926570446612925989574162697130504895578990785562563723329505599695308853277765905763150834398928232480436457575899024368135953495965191538299481461262139555772086427016907271608719630546543063058833677579816510306454710455745835510784520499588745109077361493957880656260501499870553790881247349774757586600815515757791431684605327919028519627118615464670683802359962291896683982340937905711648795261923346773510109684299442698635429211347724701169858390842282758266696938112016997394843166618218976649788285563695870738830138734182075867312064597447511305832142982729126
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R56 : List ℤ := [3319186080, 2163408127, 1643236390, 1063407055, 612542635]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st56 : stepV V55 = V56 := by rw [V55, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok56 : vals V56 = R56 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V57 : List ℤ := bitVec 8645583672068699425388841652433928720359020602403935068938338133131959404431337428045777035231448157534671674682289277933756833148599082807209458047941489794008511457916613713959803781183968731164252858187743419300878976103476705149553610555952091444643927362687391674010537105682513049342802263997237675275798694603643659388032562343837665191101166980904585100774696316140226020401691612602669344495902833621058816381038876941004806290621570537844846182311510626176197801105053182242873087555689077029229155363049394764238153154240711610712366810242113047796202915723645921856770114638041735055448273180773167343598778822546472576944923983504267688630023108613412880315109200520602721101982825222489728418933626198233821826633147654681135136367987243919174408558791291938566012781938995404517243951669754646165932113250296482447885763668863084109911314573384411285432647525987757663561679326444048860959555216831731519227624200583642813812878617378197617002398929964944097847684694281664418
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R57 : List ℤ := [4326816254, 2820174382, 2142072134, 1386263277, 798480843]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st57 : stepV V56 = V57 := by rw [V56, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok57 : vals V57 = R57 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V58 : List ℤ := bitVec 11259125094164335266990407319241314573896664787421768118799405975860562418805259873981668584193414016554780246414879603754954292001675421840298373524772440653878644515435273379717838100112643391267598135266865547638264852230633470850543956746544864826428213166419970776959267818768487003062571016054134107789206968848529315735561713416673715752256385363163162320106102727539151841634792333484444959937370763486731452171833534925539252029426086294340926724659056528037940596035011264135591521557750044453517433129321002305396805051251417623568978373859190052908446467638942131425689880107833806030880542893708467847299595762834033140134998965345680096087024564466739498429755314015060366323584734084197278339265282676296442050307685624591663180328123005186345471803830848634081214702086007580678875219046347716206095582122145225373159760171961542618782638735556748110921397906033167275322854473018277599545393367047661546148225337133375422761240562703893380492043199026630085851234189000930554
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R58 : List ℤ := [5640348764, 3676315442, 2792379814, 1807079826, 1040889124]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st58 : stepV V57 = V58 := by rw [V57, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok58 : vals V58 = R58 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V59 : List ℤ := bitVec 14681808305321305638365894096589850444633314279146418033504247787422021287319328803723041937667679459883189936724732847751883924341858107223741357187300106220430174983249446071024670753982998810088611194969111364849834591988911409381655274827899175151004172030707854253487207650223082045760885184456303687234874383559739800165620847367513388038793464523787662102465262224423924949981971917779374718468137183279541331248090758213507737670532672160242423970773990520435320216308491016933823490916092871075606515518582346181190895709391955368892967522393583092608747145684247959584023012693449886412763801685386242838672155407784616835321168890040880110090832765342529357676474376035409711011227579579534205902213931098904955812562077077551513478615966917203272306952191337718701653108423862203329023691135689862002539267221260101914811955226371370150051800546091235237549484205958874569434302191522402629766531621835124529921436079898387150167647010805287892150232378054227109357232946291800455
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R59 : List ℤ := [7352630884, 4792357553, 3640072450, 2355682460, 1356875974]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st59 : stepV V58 = V59 := by rw [V58, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok59 : vals V59 = R59 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V60 : List ℤ := bitVec 19130818493181043941451342015916353744314176412638220690198269301940391093173777805283306941271500006667683454624551044774145151802328970522973488981699013598112581439615193610056294064862022552487650114588161317627958265058217062105064385425268897073927745915357882031332447879795225602393196307474832959116223097013662143899695302157497772705764519333544103770769669651474459157369824043294317983127909749843849128872347584039455799724300064269909782211054803042787458595557095470848616973714316350646897318236136189963978376971141009576984584760564439357347391619293349664554715004952856692138892927093945575035848051510677198060948153656723980010476478082677919635593418464419585407140906878170347961447274861506656513114777540210003311128264193948069916056794774219215458107058687139494199145965491122451412525710756466713360898676363599175751996630933168965986302604015441831627202490410254372938772596733732138787299467206579933015247814351696947297944715063483596720757404401623455891
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R60 : List ℤ := [9584715106, 6247206010, 4745111242, 3070805045, 1768798819]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st60 : stepV V59 = V60 := by rw [V59, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok60 : vals V60 = R60 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V61 : List ℤ := bitVec 24937310789050328515614307775747102417176356674806419179005826028154263043916733399154309340451901833935433783923126845272486613626885137397593901600550198467749998812750136498288327885525344487533898337615149402494853599007171199125386904163850193789460752425851850046966040617062254280791674555380927981099416077552302275929174084167652774520998133721892239476571933142704323995393750555608503409119901889293616898932935040182190613299805846280928147482464281832687924090926637980570171745103679567421632242825328590504648142322805973322734432460328909531392887293349583632576153724809076736181836545883814706895875342334371669061712215874514546858280755289818630301554105959756494175659011444897456712902558279405174100185374908996408920143479166912932123319601674556981619699523683212252290003507477743198919715311285589415953451228047468514841401296119803777086606049397370717044906794815254020836080439604014364824370390081783929347549436337522451498663949592811257657709161086202704131
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R61 : List ℤ := [12494412020, 8143731312, 6185610745, 4003042115, 2305759160]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st61 : stepV V60 = V61 := by rw [V60, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok61 : vals V61 = R61 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V62 : List ℤ := bitVec 32515490506029893956206406326935021655746817236920652157617149681802492901232536618427126762059638432898853405520490558868018763020496113772231402020523783848712895836239216904908324431052902649818578640976246119186166457576090015384074308931098717181658172274153333104348822155333847929832151232755166710719987626363078422403919192844207410347259537810175897126757994136145088457739612285314798078928674691888414816541375371024970368169158221530261826440608993207016397517132446457710791480607788088986544494745520043176629167697164000698855049252705617000040523119735188778661665878918502401345376023369896115615077592416519471308884852582460470989102189996683341302595232648269763350833516793239482718539657025580618661243569345370703410874985016190786175752345675396687439039334067311324380547727222963474604740201382152434234013173613044365647751125681783245922410576151053607506478549179998133241937521570770071068283738383987669474728431562343970491018941715313567559644741448249422611
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R62 : List ℤ := [16287462624, 10615951838, 8063462631, 5218262473, 3005737520]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st62 : stepV V61 = V62 := by rw [V61, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok62 : vals V62 = R62 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V63 : List ℤ := bitVec 42384271909463439943392710818038944985625040532968796762910130602670487790606016619220608430506454689709293924471314691198949393670077114711077513749301340413596181187530824152938253885048104816478223834418405883504849967499019163265917365333742953638891774828727447044150092404791474217242658014187334699803842405578053620398814570251786707787426760585740437161871490996677125013141237969625389017666819963704506741218946730101390531939040764920305353311969196619599987495022913523531955616461964851938072729419674006720027918672875124536243860812951439803211351960200328377072568784074071350329280749419518251359982379366683172451772853310620563300539752109186655293422307138762129422725302650945400418752843120024236604073566464723179954870270334038443818445368373339665180598679392713442217938942324831359756849978915435189398169740955094039109024851420273880840962897753984547397369215322023764048308626463386223717193267308685476243912608142010934387014686026329469137472866706557971579
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R63 : List ℤ := [21231903676, 13838734006, 10511273604, 6802411151, 3918218921]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st63 : stepV V62 = V63 := by rw [V62, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok63 : vals V63 = R63 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V64 : List ℤ := bitVec 55234196348978580067845027730446916439034287369169391071227718822434538057557068121730712486652761818229020041531214994214285408587288937005434609717046677093453791125101065877199463399531602473187345234745677675994257475860469767053913024364302256996361329300662779154774809226534755379307833790362914660992168386142263733771003638746483539375426485894406482471124439490346253030583074346463725896470976211275698703467631101610421598969699207645690724089871656934875546873124665141464693642770228403222176211459245413003707725531087937580613735547817240647474766885892890917800686849428131456584731191263028890208321916117301848739715716187009522290391217804577919194950898246494091213210515932552453714598528973486809202698764167665079949686708041763056659969623465563854282932616981432679199441195066927493186501530000025530495679925343575786206212595831372837336260753864197716555342630854805699658834062787349240314240522900560220495808039050667639315053288221568057989887583889680731709
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R64 : List ℤ := [27677468012, 18039866103, 13702309311, 8867467178, 5107691523]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st64 : stepV V63 = V64 := by rw [V63, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok64 : vals V64 = R64 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V65 : List ℤ := bitVec 72065749647469382483028823871677152753730320404420889595655030914820713753476639551893340238872710914859436704805414446125691146624874264372880489062644804776616097469753010021985652558942826624678758446249054594082714259614389225563785921675799017828687347256068702262786337033302566990722368429099809612612052234687229757480257797103968879478166131360839320763894814495297611036769412775194045930985640243532529683373568346687504355472578743516161488906781028002505374791137563220637404114883756397309082437389145275620382828842876108732884756195822789588348824424923831081810280147280773983859707365079168792746630530145415242589357034170238202932249601701419869717734378892086947379309476754227891004389802922142374061511970556663571417884200166834048982523787709994191451769101443802463611434156704184703204105498224729371556178041755845114865726496907432150398818157017776600017181135007770859131698235390252960390117137045251469596528351538188130389541972848440317429703253485579479237
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R65 : List ℤ := [36079732206, 23516328594, 17862036048, 11559433288, 6658262870]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st65 : stepV V64 = V65 := by rw [V64, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok65 : vals V65 = R65 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V66 : List ℤ := bitVec 93861791870182548285819306991720061804767981689937887059353401548901538702132666296272007588440151124848038208525620876889421314143283529898519766829903039553103333835393104629657504206387276805341251809825575110209458222227518505514250872373469471712216860123435123439937652450361929743518810620674115080478223334464345369778501891505972306574558802669052027770575866032863616287022478780673991264695693874897872150206786042526069600599385253111560020680415812221049908179722799754429466904020604448028564322035180869988684100777000720882906011752383026925417863136787165056578391127279482020436381982488084357634511774258942681930861170251653419169336531140529025714249839230463610385042281143680317184419014477470569005199135810228348794181226880308589642548087526927276488217520334551601267644987809908842093224192060461780299522219164083924164837913199518429428870730122937242874793196953231784897644744171714102272523849884632630409307532970362619220231080419751228445855638328915275260
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R66 : List ℤ := [47032657188, 30655383250, 23284478803, 15068584916, 8679593469]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st66 : stepV V65 = V66 := by rw [V65, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok66 : vals V66 = R66 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V67 : List ℤ := bitVec 122400433383693155698973948577636632362317244508159373627781758105401799868582946486423511052433550505426719890792634883378834659556690656275282747466393576088226739839646244290317896883443233291085224922545572407285979929857663423142546703048112101817978388171047036335927225390265703168921005483411688664524126442754588599656292200026400660813969789591019190802535211199372729044431388046069198482238462174919057256043953899172180497357021544270685551598100566011799909232008648843516417204032812485009931675210758179016936007810911753584808764782680609929817531578991476132892141657831723842669915532738655307925536067167585179309941538784031615941506869348074280897929185454254319082706544587624661311734912254138447037073890795364985525144071913519671582639117101618475897564424176806317263710275852692434115401615293506476188677559014982775411288805733945807497919029769417744747807420303641546673971840865046310587251234265955657963953401182223044159375158491560350185420551151007708227
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R67 : List ℤ := [61310766500, 39961658023, 30353168325, 19643125285, 11314472890]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st67 : stepV V66 = V67 := by rw [V66, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok67 : vals V67 = R67 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V68 : List ℤ := bitVec 159589139694160798435956668012846448747098871395534907607613800332850610458670972470785790854205677485971756388438387055127184902298689682300103446508704865556163502314341696173555991407271212244402349705781634207631177111080046794107132369446469498970781407704796639871540129766855769022476550774674125489932981630317121169111047216544335887537273767087034792301904455949216844206987120675621124797109691305946878799227123307704542270461047960119085810394293107266655281784044631108663775013769352003988043377297741916662404333910736772212938346663178853579629872125555351744344910814049992996560439318607620040465656457713253990059120282891277600622927740856931413250687342590502777565655237084315153729552520500948977123246360709857368635784901605191071524992543828543655858751587904274184827332696146660852159547542925378134886461988489292495941829836511402137222805518870076175426414985298519862599632725035332168859987802301030047816911403724326121716642199122298938466615645938315382901
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R68 : List ℤ := [79923316046, 52093099573, 39567723260, 25606275696, 14749317090]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st68 : stepV V67 = V68 := by rw [V67, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok68 : vals V68 = R68 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V69 : List ℤ := bitVec 207952576579715161614537094212538026981626586291523462334288484935148982032978068769881321716189649386572410921515243714778025745763189777983159731861989479543248319062706491819601139452241223022734415420243402230422615055231798161408652523799749048691288019755819726656224422255069358216823401386965853115165641170367266192763231200478496230062571256778893889842598625448346051902058655274941043537196871771347691042574468740659059885901699727069893007789626013054387515046945373176399104036143907380357437354782337668137080012764445518168837173135440091823846792428434553536048982161759972417183851225299764254798666186348050845782680797505643001920938243392534064006637351551894584492485359381527536668390565168314283515937177162786758513766082483639733436643611814178798832616756266836638111105881762621016898914085666707759863644301522738658519088526302717836212756479607666163113770248073341074298948486494401017907788769911059818308679723676269185183354082823943978657449575550519054904
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R69 : List ℤ := [104186199146, 67907386550, 51579530146, 33379784410, 19226884590]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st69 : stepV V68 = V69 := by rw [V68, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok69 : vals V69 = R69 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V70 : List ℤ := bitVec 271198576166582398250784330285438534587996304998987219728945273926867501732760909299507952885210891470906645407384062262015064677976934239243322304716190018185295827490921179688120909260817041814983985669819168192711537174059352571533269572089625062771118204396745004455827231921993645232792398597499675689972017799017661757953868163184139093155626714384246422830011641595002696765728390852912449026100935823689292800026220595276770558997961583183627747508564239407308724413500208479211002222128954801420447392844847697206828836341798970032533095760257816009495865846365067409619114369930484049644280660862343925859557144438369610582708239743104096564247024465037740717144459074848647971544526682791049392276305689932375396642385357802448990436473205122241780396482242974408316092921280439183923456761102440282267267498884667147420278674081773590379698995735131940219172050305346846953635011823448608850598517006408655398679676590349411693008347629653458507896584708606230109617669234138308803
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R70 : List ℤ := [135814773100, 88522531534, 67237912802, 43513168749, 25063691549]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st70 : stepV V69 = V70 := by rw [V69, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok70 : vals V70 = R70 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V71 : List ℤ := bitVec 353362391442620538172859489501509898621670034166933864591521784755865435199437684852676836889272803613996691716334815578603888263891776698157703726626964872162923635357802678648932545152814960080765481997547435565486571575664426568506624807683290780235436455814629454456567514402218657241327078856099545145768764564475564242417357289572253156690740341952755703036747809327690959845067200295727043960164191097702528482118296372554780072249217498921019631901071732842189687526197608487322658199242158686552992793005766498565041342240394168513969303975355952707878368119593405706104333072581932387951219079163138720968895445819351481158904040726762955017387644876309049600308162930873260920487812549772047962751382154034618518488346456407225273425027132739911313011654471085648040636126327421531415158515281011594939393507514237137219812836075827605347623830674303248908047727753863459766068427700588091562416542236816171805721955593369422706926446958674628131776589536577089359772991667478036825
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R71 : List ℤ := [177045063068, 115395972478, 87649867697, 56722683014, 32672512357]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st71 : stepV V70 = V71 := by rw [V70, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok71 : vals V71 = R71 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V72 : List ℤ := bitVec 460827086108825934031598253940531707525924939902454588539041867201927936771300631000419137180443964489415350891673877772410584487463159321654741699317730313486742846998634317437181648952185689370598244607464964100723984521743055083392391580351051778624778031568276532915344925775560683679850410996675994526414120635004208687007139039536254068116837141736935912002197144595943498945363581224477316316414938317405631817604022694656719430326912881687184033600022885699161275137856294777647296183378155017960539893423286198773432692706154453555420889686325716671418208409028396114359621466768252121327869920803341374900880840977301513301278255977185716245243026647016586940032840449780507340516365872478164617054531606637501352983098705454872347008020614269447037234590332250500919111800487844571792739144280182730574446809011417005546134007747197618041990482183548184385496256442070234700708993406090293871823334955223039095841480018051647294592076122180114390741329937576735495186123954577941337
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R72 : List ℤ := [230791944956, 150427476813, 114258332578, 73942536280, 42591076098]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st72 : stepV V71 = V72 := by rw [V71, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok72 : vals V72 = R72 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def V73 : List ℤ := bitVec 600496729324845845792146065851809592222280284209947083616836929404939170042098674669189837390073181325907040716688175138000951595380299170353238227775826214478740108364163954775986399162031316256720317844534727827415792132496932652580358778706688068324688149634030417553862931659997428786286466069739282029943262309188289693344435733589663812133076790676645998444266780931841140389923285271970277580411716535523324460265304978238114280573254060038031494086395209267353264059972625116961157784203753945749585269188292973934783062812731912840333603794679857631802468425982297666476695500655490418920647541986943651946789379687218819833793739644947990125061513922140961010275171674381038080606361779129705607013715373485533485824600138910589472159009381950751397845214309350344350837984201739697451236878914206079388149267003059587038949542497621603350828325554105296501207001605593304241101275450452029994158727356832613626047468027004231822056498564164175209561811241838132980061842130610343391
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def R73 : List ℤ := [300854953626, 196093970932, 148944459080, 96389613059, 55520881487]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem st73 : stepV V72 = V73 := by rw [V72, eqBitStep]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ok73 : vals V73 = R73 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
end OMA.S_oeis_a005150

-- Trace.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
def traceOK : List (List ℤ) → Vect → Prop
  | [], _ => True
  | r::rs, v => ws.map (fun w => weight w v) = r ∧ traceOK rs (trans v)

set_option maxRecDepth 8192 in
def rows74 : List (List ℤ) := []
set_option maxRecDepth 8192 in
theorem trace74 (v : Vect) : traceOK rows74 v := trivial
set_option maxRecDepth 8192 in
def rows73 := R73::rows74
set_option maxRecDepth 8192 in
theorem trace73 : traceOK rows73 (liftV V73) := by
  refine ⟨ok73, ?_⟩
  trivial
set_option maxRecDepth 8192 in
def rows72 := R72::rows73
set_option maxRecDepth 8192 in
theorem trace72 : traceOK rows72 (liftV V72) := by
  refine ⟨ok72, ?_⟩
  rw [← lift_step, st73]; exact trace73
set_option maxRecDepth 8192 in
def rows71 := R71::rows72
set_option maxRecDepth 8192 in
theorem trace71 : traceOK rows71 (liftV V71) := by
  refine ⟨ok71, ?_⟩
  rw [← lift_step, st72]; exact trace72
set_option maxRecDepth 8192 in
def rows70 := R70::rows71
set_option maxRecDepth 8192 in
theorem trace70 : traceOK rows70 (liftV V70) := by
  refine ⟨ok70, ?_⟩
  rw [← lift_step, st71]; exact trace71
set_option maxRecDepth 8192 in
def rows69 := R69::rows70
set_option maxRecDepth 8192 in
theorem trace69 : traceOK rows69 (liftV V69) := by
  refine ⟨ok69, ?_⟩
  rw [← lift_step, st70]; exact trace70
set_option maxRecDepth 8192 in
def rows68 := R68::rows69
set_option maxRecDepth 8192 in
theorem trace68 : traceOK rows68 (liftV V68) := by
  refine ⟨ok68, ?_⟩
  rw [← lift_step, st69]; exact trace69
set_option maxRecDepth 8192 in
def rows67 := R67::rows68
set_option maxRecDepth 8192 in
theorem trace67 : traceOK rows67 (liftV V67) := by
  refine ⟨ok67, ?_⟩
  rw [← lift_step, st68]; exact trace68
set_option maxRecDepth 8192 in
def rows66 := R66::rows67
set_option maxRecDepth 8192 in
theorem trace66 : traceOK rows66 (liftV V66) := by
  refine ⟨ok66, ?_⟩
  rw [← lift_step, st67]; exact trace67
set_option maxRecDepth 8192 in
def rows65 := R65::rows66
set_option maxRecDepth 8192 in
theorem trace65 : traceOK rows65 (liftV V65) := by
  refine ⟨ok65, ?_⟩
  rw [← lift_step, st66]; exact trace66
set_option maxRecDepth 8192 in
def rows64 := R64::rows65
set_option maxRecDepth 8192 in
theorem trace64 : traceOK rows64 (liftV V64) := by
  refine ⟨ok64, ?_⟩
  rw [← lift_step, st65]; exact trace65
set_option maxRecDepth 8192 in
def rows63 := R63::rows64
set_option maxRecDepth 8192 in
theorem trace63 : traceOK rows63 (liftV V63) := by
  refine ⟨ok63, ?_⟩
  rw [← lift_step, st64]; exact trace64
set_option maxRecDepth 8192 in
def rows62 := R62::rows63
set_option maxRecDepth 8192 in
theorem trace62 : traceOK rows62 (liftV V62) := by
  refine ⟨ok62, ?_⟩
  rw [← lift_step, st63]; exact trace63
set_option maxRecDepth 8192 in
def rows61 := R61::rows62
set_option maxRecDepth 8192 in
theorem trace61 : traceOK rows61 (liftV V61) := by
  refine ⟨ok61, ?_⟩
  rw [← lift_step, st62]; exact trace62
set_option maxRecDepth 8192 in
def rows60 := R60::rows61
set_option maxRecDepth 8192 in
theorem trace60 : traceOK rows60 (liftV V60) := by
  refine ⟨ok60, ?_⟩
  rw [← lift_step, st61]; exact trace61
set_option maxRecDepth 8192 in
def rows59 := R59::rows60
set_option maxRecDepth 8192 in
theorem trace59 : traceOK rows59 (liftV V59) := by
  refine ⟨ok59, ?_⟩
  rw [← lift_step, st60]; exact trace60
set_option maxRecDepth 8192 in
def rows58 := R58::rows59
set_option maxRecDepth 8192 in
theorem trace58 : traceOK rows58 (liftV V58) := by
  refine ⟨ok58, ?_⟩
  rw [← lift_step, st59]; exact trace59
set_option maxRecDepth 8192 in
def rows57 := R57::rows58
set_option maxRecDepth 8192 in
theorem trace57 : traceOK rows57 (liftV V57) := by
  refine ⟨ok57, ?_⟩
  rw [← lift_step, st58]; exact trace58
set_option maxRecDepth 8192 in
def rows56 := R56::rows57
set_option maxRecDepth 8192 in
theorem trace56 : traceOK rows56 (liftV V56) := by
  refine ⟨ok56, ?_⟩
  rw [← lift_step, st57]; exact trace57
set_option maxRecDepth 8192 in
def rows55 := R55::rows56
set_option maxRecDepth 8192 in
theorem trace55 : traceOK rows55 (liftV V55) := by
  refine ⟨ok55, ?_⟩
  rw [← lift_step, st56]; exact trace56
set_option maxRecDepth 8192 in
def rows54 := R54::rows55
set_option maxRecDepth 8192 in
theorem trace54 : traceOK rows54 (liftV V54) := by
  refine ⟨ok54, ?_⟩
  rw [← lift_step, st55]; exact trace55
set_option maxRecDepth 8192 in
def rows53 := R53::rows54
set_option maxRecDepth 8192 in
theorem trace53 : traceOK rows53 (liftV V53) := by
  refine ⟨ok53, ?_⟩
  rw [← lift_step, st54]; exact trace54
set_option maxRecDepth 8192 in
def rows52 := R52::rows53
set_option maxRecDepth 8192 in
theorem trace52 : traceOK rows52 (liftV V52) := by
  refine ⟨ok52, ?_⟩
  rw [← lift_step, st53]; exact trace53
set_option maxRecDepth 8192 in
def rows51 := R51::rows52
set_option maxRecDepth 8192 in
theorem trace51 : traceOK rows51 (liftV V51) := by
  refine ⟨ok51, ?_⟩
  rw [← lift_step, st52]; exact trace52
set_option maxRecDepth 8192 in
def rows50 := R50::rows51
set_option maxRecDepth 8192 in
theorem trace50 : traceOK rows50 (liftV V50) := by
  refine ⟨ok50, ?_⟩
  rw [← lift_step, st51]; exact trace51
set_option maxRecDepth 8192 in
def rows49 := R49::rows50
set_option maxRecDepth 8192 in
theorem trace49 : traceOK rows49 (liftV V49) := by
  refine ⟨ok49, ?_⟩
  rw [← lift_step, st50]; exact trace50
set_option maxRecDepth 8192 in
def rows48 := R48::rows49
set_option maxRecDepth 8192 in
theorem trace48 : traceOK rows48 (liftV V48) := by
  refine ⟨ok48, ?_⟩
  rw [← lift_step, st49]; exact trace49
set_option maxRecDepth 8192 in
def rows47 := R47::rows48
set_option maxRecDepth 8192 in
theorem trace47 : traceOK rows47 (liftV V47) := by
  refine ⟨ok47, ?_⟩
  rw [← lift_step, st48]; exact trace48
set_option maxRecDepth 8192 in
def rows46 := R46::rows47
set_option maxRecDepth 8192 in
theorem trace46 : traceOK rows46 (liftV V46) := by
  refine ⟨ok46, ?_⟩
  rw [← lift_step, st47]; exact trace47
set_option maxRecDepth 8192 in
def rows45 := R45::rows46
set_option maxRecDepth 8192 in
theorem trace45 : traceOK rows45 (liftV V45) := by
  refine ⟨ok45, ?_⟩
  rw [← lift_step, st46]; exact trace46
set_option maxRecDepth 8192 in
def rows44 := R44::rows45
set_option maxRecDepth 8192 in
theorem trace44 : traceOK rows44 (liftV V44) := by
  refine ⟨ok44, ?_⟩
  rw [← lift_step, st45]; exact trace45
set_option maxRecDepth 8192 in
def rows43 := R43::rows44
set_option maxRecDepth 8192 in
theorem trace43 : traceOK rows43 (liftV V43) := by
  refine ⟨ok43, ?_⟩
  rw [← lift_step, st44]; exact trace44
set_option maxRecDepth 8192 in
def rows42 := R42::rows43
set_option maxRecDepth 8192 in
theorem trace42 : traceOK rows42 (liftV V42) := by
  refine ⟨ok42, ?_⟩
  rw [← lift_step, st43]; exact trace43
set_option maxRecDepth 8192 in
def rows41 := R41::rows42
set_option maxRecDepth 8192 in
theorem trace41 : traceOK rows41 (liftV V41) := by
  refine ⟨ok41, ?_⟩
  rw [← lift_step, st42]; exact trace42
set_option maxRecDepth 8192 in
def rows40 := R40::rows41
set_option maxRecDepth 8192 in
theorem trace40 : traceOK rows40 (liftV V40) := by
  refine ⟨ok40, ?_⟩
  rw [← lift_step, st41]; exact trace41
set_option maxRecDepth 8192 in
def rows39 := R39::rows40
set_option maxRecDepth 8192 in
theorem trace39 : traceOK rows39 (liftV V39) := by
  refine ⟨ok39, ?_⟩
  rw [← lift_step, st40]; exact trace40
set_option maxRecDepth 8192 in
def rows38 := R38::rows39
set_option maxRecDepth 8192 in
theorem trace38 : traceOK rows38 (liftV V38) := by
  refine ⟨ok38, ?_⟩
  rw [← lift_step, st39]; exact trace39
set_option maxRecDepth 8192 in
def rows37 := R37::rows38
set_option maxRecDepth 8192 in
theorem trace37 : traceOK rows37 (liftV V37) := by
  refine ⟨ok37, ?_⟩
  rw [← lift_step, st38]; exact trace38
set_option maxRecDepth 8192 in
def rows36 := R36::rows37
set_option maxRecDepth 8192 in
theorem trace36 : traceOK rows36 (liftV V36) := by
  refine ⟨ok36, ?_⟩
  rw [← lift_step, st37]; exact trace37
set_option maxRecDepth 8192 in
def rows35 := R35::rows36
set_option maxRecDepth 8192 in
theorem trace35 : traceOK rows35 (liftV V35) := by
  refine ⟨ok35, ?_⟩
  rw [← lift_step, st36]; exact trace36
set_option maxRecDepth 8192 in
def rows34 := R34::rows35
set_option maxRecDepth 8192 in
theorem trace34 : traceOK rows34 (liftV V34) := by
  refine ⟨ok34, ?_⟩
  rw [← lift_step, st35]; exact trace35
set_option maxRecDepth 8192 in
def rows33 := R33::rows34
set_option maxRecDepth 8192 in
theorem trace33 : traceOK rows33 (liftV V33) := by
  refine ⟨ok33, ?_⟩
  rw [← lift_step, st34]; exact trace34
set_option maxRecDepth 8192 in
def rows32 := R32::rows33
set_option maxRecDepth 8192 in
theorem trace32 : traceOK rows32 (liftV V32) := by
  refine ⟨ok32, ?_⟩
  rw [← lift_step, st33]; exact trace33
set_option maxRecDepth 8192 in
def rows31 := R31::rows32
set_option maxRecDepth 8192 in
theorem trace31 : traceOK rows31 (liftV V31) := by
  refine ⟨ok31, ?_⟩
  rw [← lift_step, st32]; exact trace32
set_option maxRecDepth 8192 in
def rows30 := R30::rows31
set_option maxRecDepth 8192 in
theorem trace30 : traceOK rows30 (liftV V30) := by
  refine ⟨ok30, ?_⟩
  rw [← lift_step, st31]; exact trace31
set_option maxRecDepth 8192 in
def rows29 := R29::rows30
set_option maxRecDepth 8192 in
theorem trace29 : traceOK rows29 (liftV V29) := by
  refine ⟨ok29, ?_⟩
  rw [← lift_step, st30]; exact trace30
set_option maxRecDepth 8192 in
def rows28 := R28::rows29
set_option maxRecDepth 8192 in
theorem trace28 : traceOK rows28 (liftV V28) := by
  refine ⟨ok28, ?_⟩
  rw [← lift_step, st29]; exact trace29
set_option maxRecDepth 8192 in
def rows27 := R27::rows28
set_option maxRecDepth 8192 in
theorem trace27 : traceOK rows27 (liftV V27) := by
  refine ⟨ok27, ?_⟩
  rw [← lift_step, st28]; exact trace28
set_option maxRecDepth 8192 in
def rows26 := R26::rows27
set_option maxRecDepth 8192 in
theorem trace26 : traceOK rows26 (liftV V26) := by
  refine ⟨ok26, ?_⟩
  rw [← lift_step, st27]; exact trace27
set_option maxRecDepth 8192 in
def rows25 := R25::rows26
set_option maxRecDepth 8192 in
theorem trace25 : traceOK rows25 (liftV V25) := by
  refine ⟨ok25, ?_⟩
  rw [← lift_step, st26]; exact trace26
set_option maxRecDepth 8192 in
def rows24 := R24::rows25
set_option maxRecDepth 8192 in
theorem trace24 : traceOK rows24 (liftV V24) := by
  refine ⟨ok24, ?_⟩
  rw [← lift_step, st25]; exact trace25
set_option maxRecDepth 8192 in
def rows23 := R23::rows24
set_option maxRecDepth 8192 in
theorem trace23 : traceOK rows23 (liftV V23) := by
  refine ⟨ok23, ?_⟩
  rw [← lift_step, st24]; exact trace24
set_option maxRecDepth 8192 in
def rows22 := R22::rows23
set_option maxRecDepth 8192 in
theorem trace22 : traceOK rows22 (liftV V22) := by
  refine ⟨ok22, ?_⟩
  rw [← lift_step, st23]; exact trace23
set_option maxRecDepth 8192 in
def rows21 := R21::rows22
set_option maxRecDepth 8192 in
theorem trace21 : traceOK rows21 (liftV V21) := by
  refine ⟨ok21, ?_⟩
  rw [← lift_step, st22]; exact trace22
set_option maxRecDepth 8192 in
def rows20 := R20::rows21
set_option maxRecDepth 8192 in
theorem trace20 : traceOK rows20 (liftV V20) := by
  refine ⟨ok20, ?_⟩
  rw [← lift_step, st21]; exact trace21
set_option maxRecDepth 8192 in
def rows19 := R19::rows20
set_option maxRecDepth 8192 in
theorem trace19 : traceOK rows19 (liftV V19) := by
  refine ⟨ok19, ?_⟩
  rw [← lift_step, st20]; exact trace20
set_option maxRecDepth 8192 in
def rows18 := R18::rows19
set_option maxRecDepth 8192 in
theorem trace18 : traceOK rows18 (liftV V18) := by
  refine ⟨ok18, ?_⟩
  rw [← lift_step, st19]; exact trace19
set_option maxRecDepth 8192 in
def rows17 := R17::rows18
set_option maxRecDepth 8192 in
theorem trace17 : traceOK rows17 (liftV V17) := by
  refine ⟨ok17, ?_⟩
  rw [← lift_step, st18]; exact trace18
set_option maxRecDepth 8192 in
def rows16 := R16::rows17
set_option maxRecDepth 8192 in
theorem trace16 : traceOK rows16 (liftV V16) := by
  refine ⟨ok16, ?_⟩
  rw [← lift_step, st17]; exact trace17
set_option maxRecDepth 8192 in
def rows15 := R15::rows16
set_option maxRecDepth 8192 in
theorem trace15 : traceOK rows15 (liftV V15) := by
  refine ⟨ok15, ?_⟩
  rw [← lift_step, st16]; exact trace16
set_option maxRecDepth 8192 in
def rows14 := R14::rows15
set_option maxRecDepth 8192 in
theorem trace14 : traceOK rows14 (liftV V14) := by
  refine ⟨ok14, ?_⟩
  rw [← lift_step, st15]; exact trace15
set_option maxRecDepth 8192 in
def rows13 := R13::rows14
set_option maxRecDepth 8192 in
theorem trace13 : traceOK rows13 (liftV V13) := by
  refine ⟨ok13, ?_⟩
  rw [← lift_step, st14]; exact trace14
set_option maxRecDepth 8192 in
def rows12 := R12::rows13
set_option maxRecDepth 8192 in
theorem trace12 : traceOK rows12 (liftV V12) := by
  refine ⟨ok12, ?_⟩
  rw [← lift_step, st13]; exact trace13
set_option maxRecDepth 8192 in
def rows11 := R11::rows12
set_option maxRecDepth 8192 in
theorem trace11 : traceOK rows11 (liftV V11) := by
  refine ⟨ok11, ?_⟩
  rw [← lift_step, st12]; exact trace12
set_option maxRecDepth 8192 in
def rows10 := R10::rows11
set_option maxRecDepth 8192 in
theorem trace10 : traceOK rows10 (liftV V10) := by
  refine ⟨ok10, ?_⟩
  rw [← lift_step, st11]; exact trace11
set_option maxRecDepth 8192 in
def rows9 := R9::rows10
set_option maxRecDepth 8192 in
theorem trace9 : traceOK rows9 (liftV V9) := by
  refine ⟨ok9, ?_⟩
  rw [← lift_step, st10]; exact trace10
set_option maxRecDepth 8192 in
def rows8 := R8::rows9
set_option maxRecDepth 8192 in
theorem trace8 : traceOK rows8 (liftV V8) := by
  refine ⟨ok8, ?_⟩
  rw [← lift_step, st9]; exact trace9
set_option maxRecDepth 8192 in
def rows7 := R7::rows8
set_option maxRecDepth 8192 in
theorem trace7 : traceOK rows7 (liftV V7) := by
  refine ⟨ok7, ?_⟩
  rw [← lift_step, st8]; exact trace8
set_option maxRecDepth 8192 in
def rows6 := R6::rows7
set_option maxRecDepth 8192 in
theorem trace6 : traceOK rows6 (liftV V6) := by
  refine ⟨ok6, ?_⟩
  rw [← lift_step, st7]; exact trace7
set_option maxRecDepth 8192 in
def rows5 := R5::rows6
set_option maxRecDepth 8192 in
theorem trace5 : traceOK rows5 (liftV V5) := by
  refine ⟨ok5, ?_⟩
  rw [← lift_step, st6]; exact trace6
set_option maxRecDepth 8192 in
def rows4 := R4::rows5
set_option maxRecDepth 8192 in
theorem trace4 : traceOK rows4 (liftV V4) := by
  refine ⟨ok4, ?_⟩
  rw [← lift_step, st5]; exact trace5
set_option maxRecDepth 8192 in
def rows3 := R3::rows4
set_option maxRecDepth 8192 in
theorem trace3 : traceOK rows3 (liftV V3) := by
  refine ⟨ok3, ?_⟩
  rw [← lift_step, st4]; exact trace4
set_option maxRecDepth 8192 in
def rows2 := R2::rows3
set_option maxRecDepth 8192 in
theorem trace2 : traceOK rows2 (liftV V2) := by
  refine ⟨ok2, ?_⟩
  rw [← lift_step, st3]; exact trace3
set_option maxRecDepth 8192 in
def rows1 := R1::rows2
set_option maxRecDepth 8192 in
theorem trace1 : traceOK rows1 (liftV V1) := by
  refine ⟨ok1, ?_⟩
  rw [← lift_step, st2]; exact trace2
set_option maxRecDepth 8192 in
def rows0 := R0::rows1
set_option maxRecDepth 8192 in
theorem bit_start : V0 = startV := by decide +kernel
theorem trace0 : traceOK rows0 (liftV V0) := by
  refine ⟨ok0, ?_⟩
  rw [← lift_step, st1]; exact trace1
end OMA.S_oeis_a005150

-- Project.lean
namespace OMA.S_oeis_a005150
def ig (r : RI) : List RI → RI
  | [] => pt 0
  | a::l => iadd a (imul r (ig r l))
def realG (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => a+x*realG x l
theorem ig_sound {r : RI} {x : ℝ} (hx : encl r x) {l : List RI} {v : List ℝ} (hv : List.Forall₂ encl l v) : encl (ig r l) (realG x v) := by
  induction hv with
  | nil => simpa [ig,realG] using encl_pt 0
  | cons ha _ ih => exact encl_add ha (encl_mul hx ih)
theorem dot_geom (x : ℝ) (v : List ℝ) (n : ℕ) : dotS (fun n => x^n) v n = realG x v * x^n := by
  induction v generalizing n with
  | nil => simp [dotS,realG]
  | cons a l ih => simp only [dotS,realG,ih,pow_succ]; ring
theorem den_box {x : ℝ} (hx : encl box x) : encl (ig box QT.tail) (denomQ x coeff73) := by
  unfold denomQ; rw [← dotQ, dot_geom]; simpa using ig_sound hx (q_encl hx)
def entry (r : List ℤ) (j : ℕ) : ℤ := r[j]?.getD 0
def isum (j : ℕ) : List RI → List (List ℤ) → RI
  | a::l,r::rs => iadd (imul a (pt (entry r j))) (isum j l rs)
  | _,_ => pt 0
def moving (w : ℕ → ℤ) (v : Vect) (n : ℕ) : ℝ := weight w ((trans^n) v)
theorem dot_shift (w : ℕ → ℤ) (v : Vect) (l : List ℝ) (n : ℕ) : dotS (moving w (trans v)) l n = dotS (moving w v) l (n+1) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => rw [dotS,dotS,ih]; simp [moving,pow_succ,Module.End.mul_apply]
theorem project_samples {j : ℕ} {w : ℕ → ℤ} (hw : ws[j]? = some w) {l : List RI} {p : List ℝ} (hl : List.Forall₂ encl l p) (rs : List (List ℤ)) (v : Vect) (ht : traceOK rs v) (hn : rs.length = l.length) : encl (isum j l rs) (dotS (moving w v) p 0) := by
  induction hl generalizing rs v with
  | nil => cases rs <;> simpa [isum,dotS] using encl_pt 0
  | @cons a b l p ha _ ih =>
    cases rs with
    | nil => simp at hn
    | cons r rs =>
      obtain ⟨he,hh⟩ := ht
      have hv : entry r j = weight w v := by rw [entry, ← he, List.getElem?_map, hw]; rfl
      have hs : dotS (moving w (trans v)) p 0 = dotS (moving w v) p 1 := by
        -- shifting is proved by induction on coefficient list below
        apply dot_shift
      rw [isum,dotS, ← hs]
      apply encl_add _ (ih rs _ hh (by simpa using hn))
      have he' := encl_mul ha (encl_pt (entry r j : ℚ)); simpa [moving,hv] using he'

end OMA.S_oeis_a005150

namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
def vlinear (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x::xs, [] => c*x :: vlinear c xs []
  | x::xs,y::ys => (c*x+y)::vlinear c xs ys
theorem lift_linear (c : ℤ) (xs ys : List ℤ) : liftV (vlinear c xs ys) = c • liftV xs + liftV ys := by
  induction xs generalizing ys with
  | nil => funext i; simp [vlinear,liftV]
  | cons a xs ih =>
    funext i; cases ys with
    | nil => cases i with
      | zero => simp [vlinear,liftV]
      | succ i => simpa [vlinear,liftV] using congrFun (ih []) i
    | cons b ys => cases i with
      | zero => simp [vlinear,liftV]
      | succ i => simpa [vlinear,liftV] using congrFun (ih ys) i
def lsComb : List ℤ → List (List ℤ) → List ℤ
  | c::cs,v::vs => vlinear c v (lsComb cs vs)
  | _,_ => []
def follows : List (List ℤ) → List ℤ → Prop
  | [],_ => True
  | r::rs,v => r = v ∧ follows rs (stepV r)
theorem comb_obs (g : Vect →ₗ[ℤ] ℤ) (p : List ℤ) (vs : List (List ℤ)) (v : List ℤ) (h : follows vs v) (hl : p.length = vs.length) (n : ℕ) :
    obs g (lsComb p vs) n = scEval (obs g v) p n := by
  induction p generalizing vs v n with
  | nil => obtain rfl : vs=[] := by simpa using hl.symm
           have he : liftV [] = 0 := by funext i; simp [liftV]
           simp [lsComb,obs,he,scEval]
  | cons c p ih => cases vs with
    | nil => simp at hl
    | cons b vs =>
      obtain ⟨rfl,ht⟩ := h
      have hh := ih vs (stepV b) ht (by simpa using hl) n
      rw [lsComb,obs,lift_linear,map_add,map_smul,map_add,map_smul,smul_eq_mul,scEval]
      change _+obs g (lsComb p vs) n = _
      rw [hh]
      have hshift : ∀ k, obs g (stepV b) k = obs g b (k+1) := by intro k; simp [obs,lift_step,pow_succ,Module.End.mul_apply]
      suffices hh' : ∀ k, scEval (obs g (stepV b)) p k = scEval (obs g b) p (k+1) by rw [hh']; rfl
      clear ih ht hh hl; induction p with
      | nil => simp [scEval]
      | cons c p ih => intro k; simp [scEval,hshift,ih]

def vs74 : List (List ℤ) := []
def vs73 := V73 :: vs74
theorem foll73 : follows vs73 V73 := by refine ⟨rfl, ?_⟩; trivial
def vs72 := V72 :: vs73
theorem foll72 : follows vs72 V72 := by refine ⟨rfl, ?_⟩; rw [st73]; exact foll73
def vs71 := V71 :: vs72
theorem foll71 : follows vs71 V71 := by refine ⟨rfl, ?_⟩; rw [st72]; exact foll72
def vs70 := V70 :: vs71
theorem foll70 : follows vs70 V70 := by refine ⟨rfl, ?_⟩; rw [st71]; exact foll71
def vs69 := V69 :: vs70
theorem foll69 : follows vs69 V69 := by refine ⟨rfl, ?_⟩; rw [st70]; exact foll70
def vs68 := V68 :: vs69
theorem foll68 : follows vs68 V68 := by refine ⟨rfl, ?_⟩; rw [st69]; exact foll69
def vs67 := V67 :: vs68
theorem foll67 : follows vs67 V67 := by refine ⟨rfl, ?_⟩; rw [st68]; exact foll68
def vs66 := V66 :: vs67
theorem foll66 : follows vs66 V66 := by refine ⟨rfl, ?_⟩; rw [st67]; exact foll67
def vs65 := V65 :: vs66
theorem foll65 : follows vs65 V65 := by refine ⟨rfl, ?_⟩; rw [st66]; exact foll66
def vs64 := V64 :: vs65
theorem foll64 : follows vs64 V64 := by refine ⟨rfl, ?_⟩; rw [st65]; exact foll65
def vs63 := V63 :: vs64
theorem foll63 : follows vs63 V63 := by refine ⟨rfl, ?_⟩; rw [st64]; exact foll64
def vs62 := V62 :: vs63
theorem foll62 : follows vs62 V62 := by refine ⟨rfl, ?_⟩; rw [st63]; exact foll63
def vs61 := V61 :: vs62
theorem foll61 : follows vs61 V61 := by refine ⟨rfl, ?_⟩; rw [st62]; exact foll62
def vs60 := V60 :: vs61
theorem foll60 : follows vs60 V60 := by refine ⟨rfl, ?_⟩; rw [st61]; exact foll61
def vs59 := V59 :: vs60
theorem foll59 : follows vs59 V59 := by refine ⟨rfl, ?_⟩; rw [st60]; exact foll60
def vs58 := V58 :: vs59
theorem foll58 : follows vs58 V58 := by refine ⟨rfl, ?_⟩; rw [st59]; exact foll59
def vs57 := V57 :: vs58
theorem foll57 : follows vs57 V57 := by refine ⟨rfl, ?_⟩; rw [st58]; exact foll58
def vs56 := V56 :: vs57
theorem foll56 : follows vs56 V56 := by refine ⟨rfl, ?_⟩; rw [st57]; exact foll57
def vs55 := V55 :: vs56
theorem foll55 : follows vs55 V55 := by refine ⟨rfl, ?_⟩; rw [st56]; exact foll56
def vs54 := V54 :: vs55
theorem foll54 : follows vs54 V54 := by refine ⟨rfl, ?_⟩; rw [st55]; exact foll55
def vs53 := V53 :: vs54
theorem foll53 : follows vs53 V53 := by refine ⟨rfl, ?_⟩; rw [st54]; exact foll54
def vs52 := V52 :: vs53
theorem foll52 : follows vs52 V52 := by refine ⟨rfl, ?_⟩; rw [st53]; exact foll53
def vs51 := V51 :: vs52
theorem foll51 : follows vs51 V51 := by refine ⟨rfl, ?_⟩; rw [st52]; exact foll52
def vs50 := V50 :: vs51
theorem foll50 : follows vs50 V50 := by refine ⟨rfl, ?_⟩; rw [st51]; exact foll51
def vs49 := V49 :: vs50
theorem foll49 : follows vs49 V49 := by refine ⟨rfl, ?_⟩; rw [st50]; exact foll50
def vs48 := V48 :: vs49
theorem foll48 : follows vs48 V48 := by refine ⟨rfl, ?_⟩; rw [st49]; exact foll49
def vs47 := V47 :: vs48
theorem foll47 : follows vs47 V47 := by refine ⟨rfl, ?_⟩; rw [st48]; exact foll48
def vs46 := V46 :: vs47
theorem foll46 : follows vs46 V46 := by refine ⟨rfl, ?_⟩; rw [st47]; exact foll47
def vs45 := V45 :: vs46
theorem foll45 : follows vs45 V45 := by refine ⟨rfl, ?_⟩; rw [st46]; exact foll46
def vs44 := V44 :: vs45
theorem foll44 : follows vs44 V44 := by refine ⟨rfl, ?_⟩; rw [st45]; exact foll45
def vs43 := V43 :: vs44
theorem foll43 : follows vs43 V43 := by refine ⟨rfl, ?_⟩; rw [st44]; exact foll44
def vs42 := V42 :: vs43
theorem foll42 : follows vs42 V42 := by refine ⟨rfl, ?_⟩; rw [st43]; exact foll43
def vs41 := V41 :: vs42
theorem foll41 : follows vs41 V41 := by refine ⟨rfl, ?_⟩; rw [st42]; exact foll42
def vs40 := V40 :: vs41
theorem foll40 : follows vs40 V40 := by refine ⟨rfl, ?_⟩; rw [st41]; exact foll41
def vs39 := V39 :: vs40
theorem foll39 : follows vs39 V39 := by refine ⟨rfl, ?_⟩; rw [st40]; exact foll40
def vs38 := V38 :: vs39
theorem foll38 : follows vs38 V38 := by refine ⟨rfl, ?_⟩; rw [st39]; exact foll39
def vs37 := V37 :: vs38
theorem foll37 : follows vs37 V37 := by refine ⟨rfl, ?_⟩; rw [st38]; exact foll38
def vs36 := V36 :: vs37
theorem foll36 : follows vs36 V36 := by refine ⟨rfl, ?_⟩; rw [st37]; exact foll37
def vs35 := V35 :: vs36
theorem foll35 : follows vs35 V35 := by refine ⟨rfl, ?_⟩; rw [st36]; exact foll36
def vs34 := V34 :: vs35
theorem foll34 : follows vs34 V34 := by refine ⟨rfl, ?_⟩; rw [st35]; exact foll35
def vs33 := V33 :: vs34
theorem foll33 : follows vs33 V33 := by refine ⟨rfl, ?_⟩; rw [st34]; exact foll34
def vs32 := V32 :: vs33
theorem foll32 : follows vs32 V32 := by refine ⟨rfl, ?_⟩; rw [st33]; exact foll33
def vs31 := V31 :: vs32
theorem foll31 : follows vs31 V31 := by refine ⟨rfl, ?_⟩; rw [st32]; exact foll32
def vs30 := V30 :: vs31
theorem foll30 : follows vs30 V30 := by refine ⟨rfl, ?_⟩; rw [st31]; exact foll31
def vs29 := V29 :: vs30
theorem foll29 : follows vs29 V29 := by refine ⟨rfl, ?_⟩; rw [st30]; exact foll30
def vs28 := V28 :: vs29
theorem foll28 : follows vs28 V28 := by refine ⟨rfl, ?_⟩; rw [st29]; exact foll29
def vs27 := V27 :: vs28
theorem foll27 : follows vs27 V27 := by refine ⟨rfl, ?_⟩; rw [st28]; exact foll28
def vs26 := V26 :: vs27
theorem foll26 : follows vs26 V26 := by refine ⟨rfl, ?_⟩; rw [st27]; exact foll27
def vs25 := V25 :: vs26
theorem foll25 : follows vs25 V25 := by refine ⟨rfl, ?_⟩; rw [st26]; exact foll26
def vs24 := V24 :: vs25
theorem foll24 : follows vs24 V24 := by refine ⟨rfl, ?_⟩; rw [st25]; exact foll25
def vs23 := V23 :: vs24
theorem foll23 : follows vs23 V23 := by refine ⟨rfl, ?_⟩; rw [st24]; exact foll24
def vs22 := V22 :: vs23
theorem foll22 : follows vs22 V22 := by refine ⟨rfl, ?_⟩; rw [st23]; exact foll23
def vs21 := V21 :: vs22
theorem foll21 : follows vs21 V21 := by refine ⟨rfl, ?_⟩; rw [st22]; exact foll22
def vs20 := V20 :: vs21
theorem foll20 : follows vs20 V20 := by refine ⟨rfl, ?_⟩; rw [st21]; exact foll21
def vs19 := V19 :: vs20
theorem foll19 : follows vs19 V19 := by refine ⟨rfl, ?_⟩; rw [st20]; exact foll20
def vs18 := V18 :: vs19
theorem foll18 : follows vs18 V18 := by refine ⟨rfl, ?_⟩; rw [st19]; exact foll19
def vs17 := V17 :: vs18
theorem foll17 : follows vs17 V17 := by refine ⟨rfl, ?_⟩; rw [st18]; exact foll18
def vs16 := V16 :: vs17
theorem foll16 : follows vs16 V16 := by refine ⟨rfl, ?_⟩; rw [st17]; exact foll17
def vs15 := V15 :: vs16
theorem foll15 : follows vs15 V15 := by refine ⟨rfl, ?_⟩; rw [st16]; exact foll16
def vs14 := V14 :: vs15
theorem foll14 : follows vs14 V14 := by refine ⟨rfl, ?_⟩; rw [st15]; exact foll15
def vs13 := V13 :: vs14
theorem foll13 : follows vs13 V13 := by refine ⟨rfl, ?_⟩; rw [st14]; exact foll14
def vs12 := V12 :: vs13
theorem foll12 : follows vs12 V12 := by refine ⟨rfl, ?_⟩; rw [st13]; exact foll13
def vs11 := V11 :: vs12
theorem foll11 : follows vs11 V11 := by refine ⟨rfl, ?_⟩; rw [st12]; exact foll12
def vs10 := V10 :: vs11
theorem foll10 : follows vs10 V10 := by refine ⟨rfl, ?_⟩; rw [st11]; exact foll11
def vs9 := V9 :: vs10
theorem foll9 : follows vs9 V9 := by refine ⟨rfl, ?_⟩; rw [st10]; exact foll10
def vs8 := V8 :: vs9
theorem foll8 : follows vs8 V8 := by refine ⟨rfl, ?_⟩; rw [st9]; exact foll9
def vs7 := V7 :: vs8
theorem foll7 : follows vs7 V7 := by refine ⟨rfl, ?_⟩; rw [st8]; exact foll8
def vs6 := V6 :: vs7
theorem foll6 : follows vs6 V6 := by refine ⟨rfl, ?_⟩; rw [st7]; exact foll7
def vs5 := V5 :: vs6
theorem foll5 : follows vs5 V5 := by refine ⟨rfl, ?_⟩; rw [st6]; exact foll6
def vs4 := V4 :: vs5
theorem foll4 : follows vs4 V4 := by refine ⟨rfl, ?_⟩; rw [st5]; exact foll5
def vs3 := V3 :: vs4
theorem foll3 : follows vs3 V3 := by refine ⟨rfl, ?_⟩; rw [st4]; exact foll4
def vs2 := V2 :: vs3
theorem foll2 : follows vs2 V2 := by refine ⟨rfl, ?_⟩; rw [st3]; exact foll3
def vs1 := V1 :: vs2
theorem foll1 : follows vs1 V1 := by refine ⟨rfl, ?_⟩; rw [st2]; exact foll2
def vs0 := V0 :: vs1
theorem foll0 : follows vs0 V0 := by refine ⟨rfl, ?_⟩; rw [st1]; exact foll1
set_option maxRecDepth 8192 in
theorem cancel_all : lsComb coeff73 vs0 = List.replicate 92 (0:ℤ) := by decide +kernel
theorem scalar_recurrence (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : scEval (obs g startV) coeff73 n = 0 := by
  rw [← bit_start]
  rw [← comb_obs g coeff73 vs0 V0 foll0 (by decide +kernel) n, cancel_all, obs]
  have hz : liftV (List.replicate 92 (0:ℤ)) = 0 := by
    funext i; change ((List.replicate 92 (0:ℤ))[i]?).getD 0 = 0
    rw [List.getElem?_replicate]; split <;> rfl
  rw [hz,map_zero,map_zero]
end OMA.S_oeis_a005150
-- Amplitudes.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192 in
def dbox : RI := (96337436,96337437)
set_option maxRecDepth 8192 in
theorem d_ok : inside (ig box QT.tail) dbox = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem d_encl {x : ℝ} (hx : encl box x) : encl dbox (denomQ x coeff73) := widen (den_box hx) d_ok
set_option maxRecDepth 8192 in
def invD : RI := (1/dbox.2,1/dbox.1)
set_option maxRecDepth 8192 in
theorem inv_sound {x : ℝ} (hx : encl box x) : encl invD (denomQ x coeff73)⁻¹ := by
  obtain ⟨h1,h2⟩ := d_encl hx
  have hp : (0:ℝ) < (dbox.1:ℝ) := by norm_num [dbox]
  have hq := hp.trans_le h1
  simpa [encl,invD,one_div] using And.intro (inv_anti₀ hq h2) (inv_anti₀ hp h1)
set_option maxRecDepth 8192 in
abbrev signal (w : ℕ → ℤ) := moving w (liftV startV)
set_option maxRecDepth 8192 in
noncomputable abbrev A (x : ℝ) (w : ℕ → ℤ) := amplitude x coeff73 (signal w)
set_option maxRecDepth 8192 in
theorem A_box {x : ℝ} (hx : encl box x) {j : ℕ} {w : ℕ → ℤ} (hj : ws[j]? = some w) : encl (imul (isum j QT.tail rows0) invD) (A x w) := by
  have H := project_samples hj (q_encl hx) rows0 _ trace0 (by decide +kernel)
  rw [dotQ] at H
  simpa [A,amplitude,signal,div_eq_mul_inv,bit_start] using encl_mul H (inv_sound hx)
set_option maxRecDepth 8192 in
def ab0 : RI := (1184056/1000,1184057/1000)
set_option maxRecDepth 8192 in
theorem ac0 : inside (imul (isum 0 QT.tail rows0) invD) ab0 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem amplitude0 {x : ℝ} (hx : encl box x) : encl ab0 (A x (digitsL)) := widen (A_box hx (j:=0) rfl) ac0
set_option maxRecDepth 8192 in
def ab1 : RI := (771754/1000,771755/1000)
set_option maxRecDepth 8192 in
theorem ac1 : inside (imul (isum 1 QT.tail rows0) invD) ab1 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem amplitude1 {x : ℝ} (hx : encl box x) : encl ab1 (A x (digitsD)) := widen (A_box hx (j:=1) rfl) ac1
set_option maxRecDepth 8192 in
def ab2 : RI := (586191/1000,586192/1000)
set_option maxRecDepth 8192 in
theorem ac2 : inside (imul (isum 2 QT.tail rows0) invD) ab2 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem amplitude2 {x : ℝ} (hx : encl box x) : encl ab2 (A x (digitsC 1)) := widen (A_box hx (j:=2) rfl) ac2
set_option maxRecDepth 8192 in
def ab3 : RI := (379354/1000,379356/1000)
set_option maxRecDepth 8192 in
theorem ac3 : inside (imul (isum 3 QT.tail rows0) invD) ab3 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem amplitude3 {x : ℝ} (hx : encl box x) : encl ab3 (A x (digitsC 2)) := widen (A_box hx (j:=3) rfl) ac3
set_option maxRecDepth 8192 in
def ab4 : RI := (218509/1000,218510/1000)
set_option maxRecDepth 8192 in
theorem ac4 : inside (imul (isum 4 QT.tail rows0) invD) ab4 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem amplitude4 {x : ℝ} (hx : encl box x) : encl ab4 (A x (digitsC 3)) := widen (A_box hx (j:=4) rfl) ac4

end OMA.S_oeis_a005150

-- Limits.lean
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
noncomputable abbrev K (x : ℝ) := A x digitsD / x^25
noncomputable abbrev Lval (x : ℝ) := (A x (digitsC 2) + A x (digitsC 3) - A x (digitsC 1)) / (A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3))
theorem xpos {x : ℝ} (hx : encl box x) : 1 < x := lt_of_lt_of_le (by norm_num [box,lb] : (1:ℝ)<(box.1:ℝ)) hx.1
theorem sigconv {x : ℝ} (hx : encl box x) (hp : heval x coeff73=0) (w : ℕ → ℤ) : Tendsto (fun n => signal w n / x^n) atTop (𝓝 (A x w)) := by
  apply conv x hx hp
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num [dbox] : (0:ℝ)<(dbox.1:ℝ)) (d_encl hx).1)
  · intro n; change evalS (fun i => (obs (weight w) startV i : ℝ)) coeff73 n = 0; rw [cast_evalS,scalar_recurrence]; norm_num
theorem bounds_final {x : ℝ} (hx : encl box x) : 1.021 ≤ K x ∧ K x < 1.022 ∧ 0.005 ≤ Lval x ∧ Lval x < 0.015 := by
  have hD := amplitude1 hx; have h1 := amplitude2 hx; have h2 := amplitude3 hx; have h3 := amplitude4 hx
  norm_num [encl, ab1, ab2, ab3, ab4] at hD h1 h2 h3
  have hxp : 0<x := (xpos hx).le.trans_lt' zero_lt_one
  have lo : (755821/1000:ℝ) ≤ x^25 := by
    apply le_trans _ (pow_le_pow_left₀ (a:=(box.1:ℝ)) (by norm_num [box,lb]) hx.1 25)
    change (755821/1000:ℝ) ≤ (box.1:ℝ)^25
    norm_num [box,lb,ub]
  have hi : x^25 ≤ (755823/1000:ℝ) := by
    apply le_trans (pow_le_pow_left₀ hxp.le hx.2 25) _
    change (box.2:ℝ)^25 ≤ (755823/1000:ℝ)
    norm_num [box,lb,ub]
  have hS : 0 < A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3) := by linarith
  unfold K Lval; rw [le_div_iff₀ (pow_pos hxp 25),div_lt_iff₀ (pow_pos hxp 25),le_div_iff₀ hS,div_lt_iff₀ hS]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end OMA.S_oeis_a005150

-- Solution.lean
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
theorem solved :
    ∃ lam k L : ℝ,
      Filter.Tendsto (fun n : ℕ => (len (a (n + 1)) : ℝ) / (len (a n) : ℝ))
        Filter.atTop (nhds lam) ∧
      (1.021 : ℝ) ≤ k ∧ k < (1.022 : ℝ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (DC (a n) : ℝ)) (fun n : ℕ => k * lam ^ n) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((c 2 (a n) : ℝ) + (c 3 (a n) : ℝ) - (c 1 (a n) : ℝ)) /
            ((c 1 (a n) : ℝ) + (c 2 (a n) : ℝ) + (c 3 (a n) : ℝ)))
        Filter.atTop (nhds L) ∧
      (0.005 : ℝ) ≤ L ∧ L < (0.015 : ℝ) := by
  obtain ⟨x,hx,hp⟩ := root_exists
  have hb : encl box x := hx
  have hx1 := xpos hb; have hx0 : 0 < x := by linarith
  obtain ⟨hk,hk',hL,hL'⟩ := bounds_final hb
  have hl0 : A x digitsL ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab0] : (0:ℝ)<(ab0.1:ℝ)) (amplitude0 hb).1)
  have hd0 : A x digitsD ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab1] : (0:ℝ)<(ab1.1:ℝ)) (amplitude1 hb).1)
  have hlen (n : ℕ) : signal digitsL n = (len (a (n+25)) : ℝ) := by
    change (obs (weight digitsL) startV n : ℝ) = _; rw [len_obs,Nat.add_comm 25 n]; norm_cast
  have hdc (n : ℕ) : signal digitsD n = (DC (a (n+25)) : ℝ)+1 := by
    change (obs (weight digitsD) startV n : ℝ) = _; rw [dc_obs,Nat.add_comm 25 n]; norm_cast
  have hc (d n : ℕ) : signal (digitsC d) n = (c d (a (n+25)) : ℝ) := by
    change (obs (weight (digitsC d)) startV n : ℝ) = _; rw [c_obs,Nat.add_comm 25 n]; norm_cast
  refine ⟨x,K x,Lval x,?_,hk,hk',?_,?_,hL,hL'⟩
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h := sigconv hb hp digitsL
    have H := (((tendsto_add_atTop_iff_nat 1).mpr h).div h hl0).mul_const x
    rw [div_self hl0,one_mul] at H
    apply H.congr; intro n
    simp only [Pi.div_apply,hlen,Nat.add_right_comm n 1 25,pow_succ]
    field_simp
  · apply Asymptotics.isEquivalent_of_tendsto_one; apply (tendsto_add_atTop_iff_nat 25).mp
    have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx1)
    have H := ((sigconv hb hp digitsD).sub hi).div_const (A x digitsD)
    rw [sub_zero,div_self hd0] at H
    apply H.congr; intro n
    simp only [Pi.sub_apply, Pi.div_apply, hdc, K, pow_add, inv_pow]; field_simp; ring
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h1 := sigconv hb hp (digitsC 1); have h2 := sigconv hb hp (digitsC 2); have h3 := sigconv hb hp (digitsC 3)
    have ha := (amplitude2 hb).1; have hbb := (amplitude3 hb).1; have hcc := (amplitude4 hb).1
    norm_num [ab2,ab3,ab4] at ha hbb hcc
    have H := ((h2.add h3).sub h1).div ((h1.add h2).add h3) (by linarith)
    apply H.congr; intro n
    simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,hc, ← add_div, ← sub_div]
    field_simp

end OMA.S_oeis_a005150

theorem OMA.solution : type_of% @OMA.S_oeis_a005150.main := OMA.S_oeis_a005150.solved
